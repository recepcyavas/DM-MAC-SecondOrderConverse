# DM-MAC Second-Order Converse

This repository accompanies version 9.0.4 of *Second-Order Asymptotics of the Maximum Weighted Sum Rate for Discrete Memoryless Multiple-Access Channels* by Recep Can Yavas and Vincent Y. F. Tan. It contains the Lean 4 proofs of the paper’s achievability and converse bounds, the matching expansion, the dependent-input construction, and the generalized-adder result.

## Check the proofs

Install Git and [elan, the Lean toolchain manager](https://github.com/leanprover/elan). Use a GitHub account with read access to clone this private repository. From a terminal, run

```sh
git clone https://github.com/recepcyavas/DM-MAC-SecondOrderConverse.git
cd DM-MAC-SecondOrderConverse
lake exe cache get
lake build
lake env lean Verify.lean
```

The same commands work in PowerShell. Elan reads [lean-toolchain](lean-toolchain) and installs the specified compiler when needed. The first command inside the checkout downloads compiled mathlib dependencies. Lake reads [lake-manifest.json](lake-manifest.json) to fetch the exact package revisions. Subsequent builds reuse files in `.lake/`. A successful build ends with `Build completed successfully`.

[Verify.lean](Verify.lean) checks the transitive axioms of every declaration from a project module imported by [DMMACProof.lean](DMMACProof.lean). It exits with an error for an axiom outside its explicit list, including Lean’s placeholder axiom `sorryAx`. It also prints separate axiom reports for the main theorems and examples.

To check the main converse alone, run

```sh
lake build +DMMACProof.SubmissionConverse
```

## Proof declarations

The Lean names describe the mathematical results and stay the same when the paper is renumbered. The first column gives the numbering in manuscript v9.0.4. For existing imports and downstream proofs, the [rename map](verification/rename-map.json) lists each former module or declaration name alongside its replacement.

| v9.0.4 result | Lean declaration | File |
| --- | --- | --- |
| Theorem 1, achievability | `DMMAC.Submission.weightedSumRate_secondOrder_achievability` | [SubmissionCodingLiterature.lean](DMMACProof/SubmissionCodingLiterature.lean) |
| Theorem 2, converse for every weight in (0,1] | `DMMAC.Submission.weightedSumRate_secondOrder_converse` | [SubmissionConverse.lean](DMMACProof/SubmissionConverse.lean) |
| Corollary 1, matching second-order expansion | `DMMAC.Submission.weightedSumRate_secondOrder_expansion` | [SubmissionConverse.lean](DMMACProof/SubmissionConverse.lean) |
| Proposition 1, binary additive-noise example | `DMMAC.BinaryAdditive.binaryAdditive_converse_hypotheses` | [SubmissionBinary.lean](DMMACProof/SubmissionBinary.lean) |
| Proposition 2, i.i.d. versus constant-composition coding and equality conditions | `DMMAC.Submission.iid_coefficient_le_constantComposition_eq_iff` | [SubmissionIID.lean](DMMACProof/SubmissionIID.lean) |
| Proposition 3, selection of message subsets | `DMMAC.Submission.exists_retained_rectangle` | [SubmissionCodingLiterature.lean](DMMACProof/SubmissionCodingLiterature.lean) |
| Proposition 4, dependence across channel uses | `DMMAC.Submission.dependentInputs_strict_secondOrder_gain` | [SubmissionAdder.lean](DMMACProof/SubmissionAdder.lean) |
| Theorem 3 and Proposition 5, generalized adders and both channel examples | `DMMAC.Submission.generalizedAdder_secondOrder_expansion`, `DMMAC.Submission.adderExamples_fullSupport_and_expansion` | [SubmissionAdder.lean](DMMACProof/SubmissionAdder.lean) |

The code uses positive blocklengths `n = k + 1`, natural logarithms, deterministic encoders and decoder, and average error under independent uniform messages. The theorem declarations specify their hypotheses on the channel, maximizing input distribution, weight and error probability. The equality in Corollary 1 means that after subtracting the first- and second-order terms, the remaining term is little-o of the square root of the blocklength.

Theorem 2 uses the Gaussian integral in Lemma 12 to select one pair of cells for all characteristic-function arguments. The scalar upper bound and its strictness at positive-definite dispersion are proved in Section II-D. For the asymmetric channel following Proposition 2, Lean verifies the optimizer, the channel conditions and strict inequality for every admissible error probability. [Cell selection](DMMACProof/SubmissionCellIntegral.lean) · [Scalar bound](DMMACProof/SubmissionScalarBound.lean) · [Asymmetric example](DMMACProof/SubmissionAsymmetricExample.lean)

For Section V, the fixed-floor reference estimates include the divergence of the original retained output law. The operational proof of Theorem 3 uses a mixture-smoothed reference in the Gaussian approximation and final testing step. [Fixed-floor bounds](DMMACProof/SubmissionAdderFloorApplication.lean) · [Generalized-adder expansion](DMMACProof/GeneralizedAdderExpansion.lean)

To reproduce the four decimal approximations for the asymmetric example, run `python checks/asymmetric_coefficients.py` with Python 3. The script uses the Python standard library and compares two quadrature orders. [Numerical calculation](checks/asymmetric_coefficients.py)

The renamed proofs passed the Windows and Linux builds. The axiom audit checked 5,407 declarations in 398 modules. All 34 renamed declarations retain their elaborated types (up to renaming and bound-variable labels), universe parameters, and transitive axioms. [Current axiom report](verification/renamed-axioms.txt) · [Linux build and audit](https://github.com/recepcyavas/DM-MAC-SecondOrderConverse/actions/runs/48592086027)

## Lebesgue-almost-everywhere result after Theorem 2

For each fixed weight $0<\alpha\leq 1$, suppose $|\mathcal Y|\geq |\mathcal X_1|+|\mathcal X_2|-1$. Outside a Lebesgue-null set of channel matrices, every maximizing product input that gives both users positive corner rates is the unique maximizer. The channel is strictly positive and satisfies the information-gap, stacked-rank, and two-use identifiability conditions of Theorem 2. Lebesgue measure is taken in the free coordinates of the stochastic rows. The exceptional set may depend on the weight and is chosen before the input distribution or its support.

The declaration `DMMAC.Genericity.almostEvery_channel_satisfies_converse_hypotheses` states the manuscript remark. `DMMAC.Genericity.sharpAlphabet` proves the theorem from the separate sharp-alphabet note, and `below_threshold_rank_impossible` proves necessity of the alphabet threshold for the stacked rank. The proof covers boundary input distributions. [Lean statements and proof](DMMACProof/SubmissionAlphabetThreshold.lean)

| Component | Lean source |
| --- | --- |
| Uniqueness of the channel-dependent optimizer | [SubmissionGenericUniqueness.lean](DMMACProof/SubmissionGenericUniqueness.lean) |
| One-use rank, including unused input symbols | [SubmissionGenericOneUse.lean](DMMACProof/SubmissionGenericOneUse.lean) |
| Two binary inputs and three outputs | [SubmissionBinaryRank.lean](DMMACProof/SubmissionBinaryRank.lean) |
| Two-use recovery and the dimension estimate | [SubmissionTwoUseGenericity.lean](DMMACProof/SubmissionTwoUseGenericity.lean) and [SubmissionIncidenceAssembly.lean](DMMACProof/SubmissionIncidenceAssembly.lean) |

To compile the almost-everywhere theorem and all its dependencies, run

```sh
lake build +DMMACProof.SubmissionAlphabetThreshold
```

The full source set passed the Windows build and axiom audit for **5,407 declarations in 398 modules**. The audit prints the literature assumptions for both `sharpAlphabet` and `almostEvery_channel_satisfies_converse_hypotheses`. The verification record distinguishes this full-source check from the earlier 318-module release checks. [Pre-rename verification record](verification/RESULTS.md) · [Axiom inventory](verification/axioms.txt)

## Dependencies

| Component | Pinned version | Role |
| --- | --- | --- |
| [Lean](https://github.com/leanprover/lean4/releases/tag/v4.36.0) and Lake | Lean 4.36.0 | Compiler, kernel and build system |
| [InfoTheoryLib](https://github.com/matteonerini/infotheorylib/tree/954e935d696f66d5402fc0fcf6126829d8da4dff) | `954e935d696f66d5402fc0fcf6126829d8da4dff` | Finite probability, entropy, mutual information and the MAC coding model |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | Measure theory, Gaussian laws, linear algebra, calculus and asymptotics |

The Lake manifest also pins the transitive packages required by these libraries.

## Results used from the literature

The formalization accepts the cited published and arXiv results as named mathematical axioms. Their statements live in the `DMMAC.Literature` namespace. Their original proofs are not repeated in Lean. The local proofs supply the hypotheses at each application and derive the paper’s conclusions from them. For example, the use of the constant-composition inner bound checks the active constraints at the chosen rate pair and converts the individual-user offsets into user-1 and sum-rate offsets.

| Input | Source and location |
| --- | --- |
| Constant-composition inner bounds | Scarlett, Martinez and Guillén i Fàbregas, Theorem 1 and equations (20)–(21). [Paper](https://arxiv.org/abs/1303.6167) |
| Rectangle selection | Tan, Proposition 10(i). [Paper](https://arxiv.org/abs/2609.18013v1) |
| Subgaussian bounds and the scalar Hanson–Wright estimate | Vershynin, *High-Dimensional Probability*, second edition, Proposition 2.6.1 and the proof of Theorem 6.2.2. [Author’s book page](https://www.math.uci.edu/~rvershyn/papers/HDP-book/HDP-book.html) |
| Gaussian comparison and coupling | Van Handel, Theorem 1.1, and Hua, Song and Tudose, Proposition 3.3. [Comparison](https://arxiv.org/abs/2512.18588), [coupling](https://arxiv.org/abs/2605.10908) |
| Gaussian contraction, concentration and cumulants | Caffarelli, *Monotonicity Properties of Optimal Transportation and the FKG and Related Inequalities*, Theorem 11. Boucheron, Lugosi and Massart, *Concentration Inequalities*, Theorem 5.5. Chen, Chewi, Lu and Zhang, Lemma C.4. [Concentration](https://academic.oup.com/book/26549), [cumulants](https://arxiv.org/abs/2609.06906v2) |
| Concavity of the entropy of a Bernoulli sum | Hillion and Johnson, Theorem 1.2, specialized to three Bernoulli variables with one parameter fixed. [Paper](https://arxiv.org/abs/1503.01570) |

The precise Lean interfaces are in [SubmissionCodingLiterature.lean](DMMACProof/SubmissionCodingLiterature.lean), [SubmissionConverseLiterature.lean](DMMACProof/SubmissionConverseLiterature.lean), and [SubmissionAdderOptimizer.lean](DMMACProof/SubmissionAdderOptimizer.lean).

