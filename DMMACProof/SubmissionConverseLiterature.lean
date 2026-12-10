import DMMACProof.LinearCellBounds
import DMMACProof.BlockQuadraticMGF
import DMMACProof.BilinearGaussianCouplingCumulants

/-!
# Probability results cited in v9.0.4

These declarations are the external inputs for the partition and Gaussian
approximation arguments. Their types specify the hypotheses at the level of
a finite law, a scalar quadratic form, or a Gaussian measure. The MAC
application is proved separately in `PartAFinal` and `ConversePartsABC`.
-/

namespace DMMAC.Literature

universe u v

/-- Vershynin, *High-Dimensional Probability*, second edition, Proposition
2.6.1 (i), (ii) and (iv). The finite uniform law is centered. Take the
second moment in (ii) and a common absolute constant for (ii) and (iv). -/
axiom vershyninSubgaussian : VershyninSubgaussian.{u}

/-- Vershynin, *High-Dimensional Probability*, second edition, proof of
Theorem 6.2.2, Step 2, immediately after (6.12). Bounded centered scalar
coordinates have uniformly bounded subgaussian norm. The diagonal is zero. -/
axiom scalarHansonWrightMGF : ScalarHansonWrightMGF.{u}

/-- Van Handel, *On the subgaussian comparison theorem*, arXiv:2512.18588v1,
Theorem 1.1, specialized to finite support and Gaussian-integrable convex tests. -/
axiom vanHandelComparison : VanHandelGaussianComparison.{u,v}

/-- Hua, Song and Tudose, *On Talagrand's Convexity Conjecture*,
arXiv:2605.10908v2, Proposition 3.3. The reference is standard Gaussian and
the convex-order slack is one half. The exponential formula in the proposition
gives strictly positive row densities with convex negative logarithms. -/
axiom huaDensityCoupling : HuaGaussianDensityCoupling.{u,v}

/-- Caffarelli, *Monotonicity Properties of Optimal Transportation and the
FKG and Related Inequalities* (2000), Theorem 11. The transport Hessian has
spectrum in [0,1], yielding both operator-norm inequalities in the type. -/
axiom caffarelliTransport : CaffarelliGaussianTransport.{u}

/-- Boucheron, Lugosi and Massart, *Concentration Inequalities* (2013),
Theorem 5.5. The centered Lipschitz observable has log-MGF bounded by
λ²L²/2 under the standard Gaussian measure. -/
axiom gaussianLipschitzConcentration : GaussianLipschitzConcentration.{u}

/-- Chen, Chewi, Lu and Zhang, *Smoothed Picard Hamiltonian Monte Carlo*,
arXiv:2609.06906v2, Appendix C.2 and Lemma C.4, (C.9). The directional
cumulant is the contraction of the joint cumulant tensor with copies of
the direction. The derivative tolerance is one. -/
axiom chenCumulants : ChenGaussianCumulantBound.{u}

end DMMAC.Literature

