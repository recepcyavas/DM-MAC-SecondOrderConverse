# Verification record for DM-MAC v9.0.4

This archived record uses the declaration names in the [pre-rename source tree](https://github.com/recepcyavas/DM-MAC-SecondOrderConverse/tree/ce075dd2816b7345532e190decf78ec458372203). The [rename map](rename-map.json) gives the current names.

The complete local project passed Lean 4.36.0 on Windows. The project contains 398 library modules, the root import file and the audit file. These 400 Lean sources have 52,555 lines including comments and blank lines. The source inventory in `Verify.lean` confirms that the root imports every project module.

| Check | Result | Elapsed |
| --- | --- | --- |
| Build the complete local root with the pinned dependency cache | Passed, 19,282 Lake jobs | 42 min 45 s |
| Repeat the normal `lake build` command | Passed, 19,283 Lake jobs | 45 s |
| Run `lake env lean Verify.lean` | Passed, 5,407 declarations in 398 modules | 46 s |
| Earlier 318-module release build and audit on Windows | Passed, 3,670 declarations in 318 modules | 23 min 34 s build, 24 s audit |
| Earlier 318-module release build and audit on Linux | Passed, 3,670 declarations in 318 modules | 31 min 42 s build, 9 s audit |

Build times depend on the machine and its cache. The Linux run used a fresh checkout and downloaded mathlib's compiled cache before timing the proof build. The Windows runs used local dependency caches. The release proof sources are identical at the commit tested on both systems. [Verified private commit](https://github.com/recepcyavas/DM-MAC-SecondOrderConverse/commit/74299875cf2fa9c8ba353e06ae2440186c2ac53e) · [Successful Linux run](https://github.com/recepcyavas/DM-MAC-SecondOrderConverse/actions/runs/48571588946)

## Proofs and trust

Each paper theorem has an application-level declaration with the mathematical hypotheses in its type. The local axiom audit checked all project declarations imported into the Lean environment, including their dependencies. It found the three standard foundational axioms and 19 explicitly named literature inputs across the full local tree. It found zero dependencies on `sorryAx` and zero unreviewed axioms. The individual theorem reports and complete list are preserved in [axioms.txt](axioms.txt). The build produced ordinary linter and deprecation warnings. [Integrated build log](integrated-build.log) · [Default build log](default-build.log)

Theorem 2 invokes the manuscript's Gaussian-integral cell selection, including the scalar endpoint at unit weight. Theorem 3's operational proof uses a mixture-smoothed reference for the Gaussian approximation and final testing. A separate Lean theorem proves the fixed-floor divergence and density estimates of v9.0.4 through restoration of the original reference. [Converse](../DMMACProof/SubmissionConverse.lean) · [Cell selection](../DMMACProof/SubmissionCellIntegral.lean) · [Fixed-floor estimates](../DMMACProof/SubmissionAdderFloorApplication.lean)

The sharp-alphabet theorem fixes the weight before the exceptional set of channels. It handles unused input symbols, the sharp output-alphabet size, and both rates positive. Its dimension argument establishes the bound on the real channel projection needed for the stated conclusion. The corresponding paper sentence for arbitrary finite nonempty input alphabets is `DMMAC.Genericity.paperRemark`. [Local theorem and statement](../DMMACProof/SubmissionAlphabetThreshold.lean)

## Additional kernel replay

The stored project declarations were also replayed with the Lean implementation of the kernel in lean4lean, using revision `23fd0341e823a332ce5df21a1897c8afcbf34471` and the same Lean toolchain. The replay imports the external library environment once and checks the project modules in dependency order. Shared equation theorems are checked again under fresh names after their types and universe parameters are compared. The upstream replay skips unsafe and partial implementation declarations. The full local run skipped two generated constructor-index helpers and one generated recursion helper, identified in the log. The private release run had zero such exclusions. The file hashes before and after both runs agreed. [Checker project](https://github.com/digama0/lean4lean/tree/23fd0341e823a332ce5df21a1897c8afcbf34471) · [Executed driver source](KernelReplayDriver.lean)

| Replay | Modules including root | Stored constants | Result |
| --- | ---: | ---: | --- |
| Complete local tree | 399 | 5,476 | Passed |
| Earlier 318-module release | 319 | 3,723 | Passed |

The replay counts include generated constants and the root module. The two audit methods report their own counts. [Local replay log](local-kernel-replay.log) · [Private-release replay log](private-release-kernel-replay.log)

## Frozen inputs

The final clean v9.0.4 TeX source has SHA-256 `3c8ef876cca241de3b0beeb319d8629da81ffa5fc69e3919e3a027ca1f8b8cdb`. The clean source was replaced during verification. Its 23 labeled theorem, corollary, proposition and lemma statements and its two definitions were compared against the retained earlier source. Their mathematical statements coincide. The final source, compiler and library versions, project source hashes, and replay receipts are identified in [manifest.json](manifest.json).

The independent numerical reproduction of the asymmetric example gives an optimizing second-input probability of 0.244114245991. At error probabilities 0.1 and 0.9 it reproduces the four coefficients rounded in the manuscript. The numerical integration is separate from the Lean proof of strict inequality for every admissible error probability. [Calculation](../checks/asymmetric_coefficients.py) · [Lean proof](../DMMACProof/SubmissionAsymmetricExample.lean)

