import DMMACProof
import Lean.Util.CollectAxioms

/-! Run with `lake env lean Verify.lean` after building the library.
The audit visits every declaration owned by an imported project module,
including private auxiliary lemmas. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [
    `propext, `Classical.choice, `Quot.sound,
    `DMMAC.Literature.scarlettLocal, `DMMAC.Literature.scarlettSumFace,
    `DMMAC.Literature.tanSelection, `DMMAC.Literature.vershyninSubgaussian,
    `DMMAC.Literature.scalarHansonWrightMGF, `DMMAC.Literature.vanHandelComparison,
    `DMMAC.Literature.huaDensityCoupling, `DMMAC.Literature.caffarelliTransport,
    `DMMAC.Literature.gaussianLipschitzConcentration, `DMMAC.Literature.chenCumulants,
    `DMMAC.Literature.hillionJohnsonThree,
    `DMMAC.Literature.mityaginOn, `DMMAC.Literature.mityaginRegularPartial,
    `DMMAC.Literature.measurableMaximumCompact, `DMMAC.Literature.kroneckerRank,
    `DMMAC.Literature.hornCanonical, `DMMAC.Literature.deTeranDopico,
    `DMMAC.Literature.parametricRegularValue, `DMMAC.Literature.hardtBoxProjection]
  let mut count : Nat := 0
  let mut modules : NameSet := {}
  let mut seen : NameSet := {}
  for file in ← (System.FilePath.mk "DMMACProof").readDir do
    if file.path.extension == some "lean" then
      let some stem := file.path.fileStem | throwError "Missing module name for {file.path}"
      let mod := Name.str `DMMACProof stem
      unless env.header.moduleNames.contains mod do
        throwError "Source module {mod} is missing from the root imports"
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`DMMACProof).isPrefixOf mod do continue
    count := count + 1
    modules := modules.insert mod
    let axs ← Lean.collectAxioms name
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unreviewed axiom {ax} in {name} (module {mod})"
      seen := seen.insert ax
  if count == 0 then throwError "No project declarations found"
  logInfo m!"Audited {count} declarations in {modules.toList.length} modules. Transitive axioms: {seen.toList}"

#print axioms DMMAC.Submission.weightedSumRate_secondOrder_achievability
#print axioms DMMAC.Submission.weightedSumRate_secondOrder_converse
#print axioms DMMAC.Submission.weightedSumRate_secondOrder_expansion
#print axioms DMMAC.BinaryAdditive.binaryAdditive_converse_hypotheses
#print axioms DMMAC.Submission.iid_coefficient_le_constantComposition_eq_iff
#print axioms DMMAC.Submission.exists_retained_rectangle
#print axioms DMMAC.Submission.dependentInputs_strict_secondOrder_gain
#print axioms DMMAC.Submission.generalizedAdder_secondOrder_expansion
#print axioms DMMAC.Submission.adderExamples_fullSupport_and_expansion
#print axioms DMMAC.Submission.scalar_bound_at_optimizer
#print axioms DMMAC.AsymmetricExample.strict_for_every_error
#print axioms DMMAC.Submission.CellIntegral.exists_cell_pair_with_weak_limit
#print axioms DMMAC.Submission.generalizedAdder_fixedFloor_bounds
#print axioms DMMAC.Genericity.sharpAlphabet
#print axioms DMMAC.Genericity.almostEvery_channel_satisfies_converse_hypotheses

