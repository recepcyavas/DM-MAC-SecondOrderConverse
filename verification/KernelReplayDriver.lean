import Lean4Lean.Replay

open Lean
open System

private def projectPrefix := `DMMACProof

structure ProjectModule where
  name : Name
  contents : ModuleData
  path : FilePath

structure Plan where
  seen : NameSet := {}
  active : NameSet := {}
  ordered : Array ProjectModule := #[]
  external : Array Import := #[]

abbrev Gather := StateRefT Plan IO

private unsafe def readOwnModule (dir : FilePath) (name : Name) : IO ProjectModule := do
  let path := (dir / FilePath.mk (name.toString.replace "." "/")).withExtension "olean"
  unless ← path.pathExists do throw (IO.userError s!"missing expected project object: {path}")
  let mut paths := #[path]
  let server := OLeanLevel.server.adjustFileName path
  if ← server.pathExists then
    paths := paths.push server
    let priv := OLeanLevel.private.adjustFileName path
    if ← priv.pathExists then paths := paths.push priv
  -- Same public/server/private-part selection as upstream replayFromImports.
  -- Project regions stay mapped until process exit to back the newly checked constants.
  let parts ← readModuleDataParts paths
  let some (data, _) := parts.back? | throw (IO.userError s!"empty module: {path}")
  unless data.constNames.size == data.constants.size do
    throw (IO.userError s!"name/constant arrays differ in {name}")
  return ⟨name,data,path⟩

private unsafe def visit (dir : FilePath) (name : Name) : Gather Unit := do
  if (← get).seen.contains name then return
  unless projectPrefix.isPrefixOf name do throw (IO.userError s!"out-of-project root: {name}")
  if (← get).active.contains name then throw (IO.userError s!"cyclic project dependency: {name}")
  modify fun s => {s with active := s.active.insert name}
  let m ← readOwnModule dir name
  for imp in m.contents.imports do
    if projectPrefix.isPrefixOf imp.module then visit dir imp.module
    else unless (← get).external.contains imp do
      modify fun s => {s with external := s.external.push imp}
  modify fun s => {s with
    seen := s.seen.insert name
    active := s.active.erase name
    ordered := s.ordered.push m}

unsafe def main (args : List String) : IO UInt32 := do
  let dir :: roots := args | throw (IO.userError "expected an official project olean directory and one or more module roots")
  if roots.isEmpty then throw (IO.userError "empty root list")
  initSearchPath (← findSysroot)
  let t0 ← IO.monoNanosNow
  let (_, plan) ← ((roots.forM fun n => visit (FilePath.mk dir) n.toName) : Gather Unit).run {}
  IO.println s!"plan: {plan.ordered.size} project modules; {plan.external.size} direct external import records"
  (← IO.getStdout).flush
  let (_, imports) ← (importModulesCore plan.external).run
  let mut env ← match Kernel.Environment.finalizeImport imports plan.external `LocalBatchExternal 0 with
    | .ok env => pure env
    | .error e => throw (IO.userError (← (e.toMessageData {}).toString))
  for n in env.header.moduleNames do
    if projectPrefix.isPrefixOf n then throw (IO.userError s!"project module in trusted base: {n}")
  let t1 ← IO.monoNanosNow
  IO.println s!"base: {env.header.moduleNames.size} external modules; {t1-t0} ns planning/import"
  (← IO.getStdout).flush
  let mut added := 0
  let mut stored := 0
  let mut skipped := 0
  let mut axioms := 0
  let mut sharedTheorems := 0
  for m in plan.ordered do
    let mut constants : Std.HashMap Name ConstantInfo := {}
    let mut seenHere : NameSet := {}
    let mut excluded := 0
    for n in m.contents.constNames, ci in m.contents.constants do
      if n != ci.name then throw (IO.userError s!"name mismatch in {m.name}: {n} / {ci.name}")
      if seenHere.contains n then throw (IO.userError s!"duplicate within {m.name}: {n}")
      seenHere := seenHere.insert n
      if let some prior := env.constants.find? n then
        -- The elaborator can materialize the same equation theorem in multiple files.
        -- Preserve the existing declaration and kernel-check the incoming type and proof
        -- verbatim. Only the new declaration's name changes to avoid a name collision.
        let .thmInfo incoming := ci | throw (IO.userError s!"non-theorem collision {m.name}: {n}")
        let .thmInfo old := prior | throw (IO.userError s!"declaration kind mismatch {m.name}: {n}")
        unless incoming.type == old.type && incoming.levelParams == old.levelParams do
          throw (IO.userError s!"theorem signature mismatch {m.name}: {n}")
        if ci.getUsedConstants.contains n then throw (IO.userError s!"self reference in duplicate theorem {n}")
        let aliasName := Name.num `LocalBatchReplaySharedTheorem sharedTheorems
        if env.constants.contains aliasName || constants.contains aliasName then
          throw (IO.userError s!"duplicate theorem alias collision {aliasName}")
        constants := constants.insert aliasName (.thmInfo {incoming with name := aliasName})
        sharedTheorems := sharedTheorems + 1
        IO.println s!"shared-theorem-rechecked: {m.name} {n} as {aliasName}; sameProof={incoming.value == old.value}"
      else
        constants := constants.insert n ci
      if ci.isUnsafe || ci.isPartial then
        excluded := excluded+1
        IO.println s!"upstream-excluded: {m.name} {n}"
      if ci matches .axiomInfo _ then
        axioms := axioms+1
        IO.println s!"project-axiom: {m.name} {n}"
      if ci.getUsedConstants.contains `sorryAx then
        throw (IO.userError s!"project declaration uses sorryAx: {m.name} {n}")
    let tm ← IO.monoNanosNow
    let (count, next) ← try Lean4Lean.Replay.replay {newConstants := constants} env
      catch e => throw (IO.userError s!"replay of {m.name} failed: {e}")
    env := next
    for (n,ci) in constants do
      if !ci.isUnsafe && !ci.isPartial && !env.constants.contains n then
        throw (IO.userError s!"missing checked constant after replay of {m.name}: {n}")
    stored := stored+m.contents.constants.size
    skipped := skipped+excluded
    added := added+count
    let te ← IO.monoNanosNow
    IO.println s!"checked-module {m.name} stored={m.contents.constants.size} excluded={excluded} added={count} ns={te-tm}"
    (← IO.getStdout).flush
  let t2 ← IO.monoNanosNow
  IO.println s!"success: modules={plan.ordered.size} stored={stored} excludedUnsafeOrPartial={skipped} added={added} projectAxioms={axioms} sharedTheoremsRechecked={sharedTheorems} replayNs={t2-t1} totalNs={t2-t0}"
  return 0

