module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guodong Sun, Samir M. Perlaza, Philippe
   Mary, Jean-Marie Gorce, "Optimization of Sparse VLSF Codes for Short-Packet Transmission via
   Saddlepoint Methods", arXiv:2604.16049 (v1), https://arxiv.org/abs/2604.16049v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Saddlepoint Approximations and Central Taylor Stabilization

This module formalizes Section II-B (`2_preliminary.tex`, lines 91–123, Eq. (11)–(12)) and
Section III-C (`3_optimization.tex`, lines 93–127, Eq. (21)–(23)) of Guodong Sun, Samir M.
Perlaza, Philippe Mary, and Jean-Marie Gorce, *"Optimization of Sparse VLSF Codes for
Short-Packet Transmission via Saddlepoint Methods"* (`arXiv:2604.16049v1`).

## Main declarations

1. **Cumulant generating functions of i.i.d. sums and the saddlepoint equation** (Section II-B,
   lines 94–98):
   - Additivity and linear scaling $K_{S_n}(s) = n K_Z(s)$ for the sum $S_n = \sum_{i < n} Z_i$ of
     $n$ independent and identically distributed single-letter information densities via
     `ProbabilityTheory.cgf` (`cgf_iid_sum_eq_nsmul`,
     `cgf_iid_sum_eq_nsmul_of_mem_integrableExpSet`, `cgf_iid_fun_sum_eq_nsmul`).
   - Derivative scaling `deriv_nsmul_cgf`, the saddlepoint condition `IsSaddlepoint`
     ($K'(\hat{s}) = \gamma$), `isSaddlepoint_nsmul_iff`, and identification of
     $K'(0) = \mathbb{E}[X]$, $K''(0) = \mathrm{Var}(X)$, and $K'''(0) = \mu_3(X)$ via
     `deriv_cgf_zero_eq_expectation`, `deriv_cgf_zero_eq_cumulant_one`,
     `iteratedDeriv_two_cgf_zero_eq_variance`, `iteratedDeriv_three_cgf_zero_eq_centralMoment`,
     and `isSaddlepoint_zero_iff_eq_expectation`.
2. **Standard normal density $\phi$, cumulative distribution $\Phi$, sign function, and
   Lugannani-Rice / lattice saddlepoint approximations** (Section II-B, lines 99–122,
   Eq. (11)–(12)):
   - `stdNormalPDF` and `stdNormalCDF` built on `ProbabilityTheory.gaussianPDFReal 0 1` and
     `ProbabilityTheory.gaussianReal 0 1`, together with closed forms, positivity, symmetries,
     strict monotonicity, fundamental theorem of calculus (`hasDerivAt_stdNormalCDF`), and
     $C^\infty$ smoothness (`contDiff_stdNormalPDF`, `contDiff_stdNormalCDF`).
   - Real sign function `realSign` and transformed saddlepoint variables `saddlepointW` ($\hat{w}$),
     `saddlepointUCont` ($\hat{u}$), and `saddlepointUDisc` ($\bar{u}$).
   - Continuous Lugannani-Rice saddlepoint approximation `lugannaniRiceApprox` (Eq. (11)) and
     discrete lattice saddlepoint approximation with continuity correction
     `discreteSaddlepointApprox` (Eq. (12)), together with $C^\infty$ smoothness with respect to
     $\hat{s}$ away from $0$ (`contDiffAt_lugannaniRiceApprox`,
     `contDiffAt_discreteSaddlepointApprox`).
3. **Central instability analysis and second-order Taylor regularization** (Section III-C,
   lines 93–127, Eq. (21)–(23)):
   - Second-order CGF Taylor polynomial `cgfTaylorQuad` (Eq. (21)), asymptotic $o(s^2)$ remainder
     `cgf_sub_cgfTaylorQuad_isLittleO`, limit form `tendsto_cgf_sub_cgfTaylorQuad_div_sq`, and
     exact third-order Lagrange remainder `exists_cgf_sub_cgfTaylorQuad_eq_lagrange`.
   - Linearized saddlepoint `linearizedSaddlepoint`, Legendre transform identity
     `legendreDual_cgfTaylorQuad_linearizedSaddlepoint`, exact reduction
     $\hat{w} = (\gamma - \mu)/\sigma$ (Eq. (22),
     `saddlepointW_cgfTaylorQuad_linearizedSaddlepoint`), equality $\hat{w} = \hat{u}$, and exact
     collapse of the Lugannani-Rice approximation for a quadratic CGF to
     $\Phi((\gamma - \mu)/\sigma)$ (`lugannaniRiceApprox_cgfTaylorQuad_linearizedSaddlepoint`).
   - Piecewise stabilized discrete CDF approximation `stabilizedDiscreteCDF` (Eq. (23)) and its
     central, tail, mean, and central-smoothness theorems
     (`contDiffAt_stabilizedDiscreteCDF_central`).

## Source correspondence

- Section II-B (`2_preliminary.tex`, lines 91–123, Eq. (11)–(12)).
- Section III-C (`3_optimization.tex`, lines 93–127, Eq. (21)–(23)).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2604_16049

/-! ### Section II-B (lines 94–98): CGF of i.i.d. sums and the saddlepoint equation -/

section CGFAndSaddlepointEquation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **CGF scaling law for an i.i.d. sum** (Section II-B, line 96): for $n$ independent, identically
distributed real random variables $Z_0, \dots, Z_{n-1}$ on $(\Omega, \mu)$ with exponential
integrability at $s$, the cumulant generating function of $S_n = \sum_{i \in \mathrm{range}\,n} Z_i$
satisfies $K_{S_n}(s) = n K_{Z_0}(s)$. -/
theorem cgf_iid_sum_eq_nsmul {Z : ℕ → Ω → ℝ} {n : ℕ} {s : ℝ}
    (h_indep : iIndepFun Z μ) (h_meas : ∀ i, Measurable (Z i))
    (h_ident : ∀ i ∈ Finset.range n, IdentDistrib (Z i) (Z 0) μ μ)
    (h_int : ∀ i ∈ Finset.range n, Integrable (fun ω => Real.exp (s * Z i ω)) μ) :
    cgf (∑ i ∈ Finset.range n, Z i) μ s = (n : ℝ) * cgf (Z 0) μ s := by
  rw [h_indep.cgf_sum h_meas h_int]
  have h_eq : ∀ i ∈ Finset.range n, cgf (Z i) μ s = cgf (Z 0) μ s := fun i hi => by
    simp only [cgf, mgf_congr_of_identDistrib (Z i) (Z 0) (h_ident i hi) s]
  rw [Finset.sum_congr rfl h_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Variant of `cgf_iid_sum_eq_nsmul` assuming exponential integrability only for $Z_0$,
propagating integrability to each $Z_i$ via identical distribution. -/
theorem cgf_iid_sum_eq_nsmul_of_mem_integrableExpSet {Z : ℕ → Ω → ℝ} {n : ℕ} {s : ℝ}
    (h_indep : iIndepFun Z μ) (h_meas : ∀ i, Measurable (Z i))
    (h_ident : ∀ i ∈ Finset.range n, IdentDistrib (Z i) (Z 0) μ μ)
    (hs : s ∈ integrableExpSet (Z 0) μ) :
    cgf (∑ i ∈ Finset.range n, Z i) μ s = (n : ℝ) * cgf (Z 0) μ s := by
  refine cgf_iid_sum_eq_nsmul h_indep h_meas h_ident fun i hi => ?_
  have hexp : IdentDistrib (fun ω => Real.exp (s * Z i ω))
      (fun ω => Real.exp (s * Z 0 ω)) μ μ :=
    (h_ident i hi).comp (measurable_const_mul s).exp
  exact hexp.integrable_iff.mpr hs

/-- Pointwise-sum form of `cgf_iid_sum_eq_nsmul`. -/
theorem cgf_iid_fun_sum_eq_nsmul {Z : ℕ → Ω → ℝ} {n : ℕ} {s : ℝ}
    (h_indep : iIndepFun Z μ) (h_meas : ∀ i, Measurable (Z i))
    (h_ident : ∀ i ∈ Finset.range n, IdentDistrib (Z i) (Z 0) μ μ)
    (h_int : ∀ i ∈ Finset.range n, Integrable (fun ω => Real.exp (s * Z i ω)) μ) :
    cgf (fun ω => ∑ i ∈ Finset.range n, Z i ω) μ s = (n : ℝ) * cgf (Z 0) μ s := by
  have hfn : (fun ω => ∑ i ∈ Finset.range n, Z i ω) = ∑ i ∈ Finset.range n, Z i := by
    ext ω; simp
  rw [hfn]
  exact cgf_iid_sum_eq_nsmul h_indep h_meas h_ident h_int

/-- The saddlepoint equation $K'(\hat{s}) = \gamma$ (Section II-B, line 97). -/
def IsSaddlepoint (K : ℝ → ℝ) (γ shat : ℝ) : Prop :=
  deriv K shat = γ

/-- Unfolding characterization of `IsSaddlepoint`. -/
@[simp]
theorem isSaddlepoint_iff (K : ℝ → ℝ) (γ shat : ℝ) :
    IsSaddlepoint K γ shat ↔ deriv K shat = γ :=
  Iff.rfl

/-- Derivative scaling for the i.i.d. sum CGF $K_{S_n}(s) = n K_Z(s)$:
$\frac{d}{ds}(n K_Z(s))\big|_{s=\hat{s}} = n K_Z'(\hat{s})$. -/
theorem deriv_nsmul_cgf (K_Z : ℝ → ℝ) (n : ℕ) (shat : ℝ) :
    deriv (fun s => (n : ℝ) * K_Z s) shat = (n : ℝ) * deriv K_Z shat :=
  deriv_const_mul_field (n : ℝ)

/-- For $n \neq 0$, $\hat{s}$ solves the blocklength-$n$ saddlepoint equation
$(n K_Z)'(\hat{s}) = \gamma$ if and only if it solves the single-letter saddlepoint equation
$K_Z'(\hat{s}) = \gamma / n$. -/
theorem isSaddlepoint_nsmul_iff {K_Z : ℝ → ℝ} {n : ℕ} (hn : n ≠ 0) (γ shat : ℝ) :
    IsSaddlepoint (fun s => (n : ℝ) * K_Z s) γ shat ↔
      IsSaddlepoint K_Z (γ / (n : ℝ)) shat := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [IsSaddlepoint, deriv_nsmul_cgf]
  constructor
  · intro h
    rw [← h, mul_div_cancel_left₀ _ hn']
  · intro h
    rw [h, mul_div_cancel₀ _ hn']

/-- Connection to `ProbabilityTheory.deriv_cgf_zero` and
`ProbabilityTheory.cumulant_one_eq_integral`: on a probability space, when $0$ lies in the interior
of `integrableExpSet X μ`, $K'(0) = \mathbb{E}[X]$. -/
theorem deriv_cgf_zero_eq_expectation [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X μ)) :
    deriv (cgf X μ) 0 = μ[X] := by
  rw [deriv_cgf_zero hX, probReal_univ, div_one]

/-- First derivative of the CGF at $0$ coincides with the first cumulant $\kappa_1(X; \mu)$. -/
theorem deriv_cgf_zero_eq_cumulant_one [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X μ)) :
    deriv (cgf X μ) 0 = cumulant X 1 μ := by
  rw [deriv_cgf_zero_eq_expectation hX, cumulant_one_eq_integral hX]

/-- Connection to `ProbabilityTheory.cumulant_two_eq_variance`: on a probability space, when $0$
lies in the interior of `integrableExpSet X μ`, $K''(0) = \mathrm{Var}(X)$. -/
theorem iteratedDeriv_two_cgf_zero_eq_variance [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X μ)) :
    iteratedDeriv 2 (cgf X μ) 0 = variance X μ := by
  rw [← cumulant_def, cumulant_two_eq_variance hX]

/-- Connection to `ProbabilityTheory.cumulant_three_eq_centralMoment`: on a probability space, when
$0$ lies in the interior of `integrableExpSet X μ`, $K'''(0) = \mu_3(X; \mu)$. -/
theorem iteratedDeriv_three_cgf_zero_eq_centralMoment [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X μ)) :
    iteratedDeriv 3 (cgf X μ) 0 = centralMoment X 3 μ := by
  rw [← cumulant_def, cumulant_three_eq_centralMoment hX]

/-- At the mean threshold $\gamma = \mathbb{E}[X]$, $\hat{s} = 0$ solves $K'(\hat{s}) = \gamma$. -/
theorem isSaddlepoint_zero_iff_eq_expectation [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X μ)) (γ : ℝ) :
    IsSaddlepoint (cgf X μ) γ 0 ↔ γ = μ[X] := by
  rw [IsSaddlepoint, deriv_cgf_zero_eq_expectation hX, eq_comm]

end CGFAndSaddlepointEquation

/-! ### Section II-B (lines 99–122): Standard normal PDF/CDF, sign function, and Eq. (11)–(12) -/

section StandardNormalAndSaddlepointFormulas

/-- The standard normal probability density function $\phi(x) = \frac{1}{\sqrt{2\pi}} e^{-x^2/2}$,
defined via the canonical `ProbabilityTheory.gaussianPDFReal 0 1`. -/
def stdNormalPDF (x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 x

/-- Explicit formula $\phi(x) = (\sqrt{2\pi})^{-1} \exp(-x^2 / 2)$. -/
theorem stdNormalPDF_eq (x : ℝ) :
    stdNormalPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  rw [stdNormalPDF, TauCeti.Probability.gaussianPDFReal_zero_one, neg_div]

/-- The standard normal density $\phi(x)$ is strictly positive for all $x \in \mathbb{R}$. -/
theorem stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero

/-- The standard normal density $\phi(x)$ is nonnegative for all $x \in \mathbb{R}$. -/
theorem stdNormalPDF_nonneg (x : ℝ) : 0 ≤ stdNormalPDF x :=
  (stdNormalPDF_pos x).le

/-- The standard normal density $\phi(x)$ is non-vanishing for all $x \in \mathbb{R}$. -/
theorem stdNormalPDF_ne_zero (x : ℝ) : stdNormalPDF x ≠ 0 :=
  (stdNormalPDF_pos x).ne'

/-- Even symmetry of the standard normal density: $\phi(-x) = \phi(x)$. -/
@[simp]
theorem stdNormalPDF_even (x : ℝ) : stdNormalPDF (-x) = stdNormalPDF x :=
  TauCeti.Probability.gaussianPDFReal_zero_neg 1 x

/-- Derivative of the standard normal density: $\phi'(x) = -x\,\phi(x)$. -/
theorem hasDerivAt_stdNormalPDF (x : ℝ) :
    HasDerivAt stdNormalPDF (-x * stdNormalPDF x) x := by
  change HasDerivAt (ProbabilityTheory.gaussianPDFReal 0 1)
    (-x * ProbabilityTheory.gaussianPDFReal 0 1 x) x
  convert TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x using 1
  simp

/-- The standard normal density $\phi$ is $C^\infty$ (and real-analytic) on $\mathbb{R}$. -/
theorem contDiff_stdNormalPDF {n : WithTop ℕ∞} : ContDiff ℝ n stdNormalPDF := by
  rw [funext stdNormalPDF_eq]
  fun_prop

/-- The standard normal cumulative distribution function
$\Phi(x) = \mathcal{N}(0, 1)((-\infty, x])$, defined on `ProbabilityTheory.gaussianReal 0 1`. -/
def stdNormalCDF (x : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x)

/-- Identification of `stdNormalCDF` with `ProbabilityTheory.cdf (gaussianReal 0 1)`. -/
theorem stdNormalCDF_eq_cdf (x : ℝ) :
    stdNormalCDF x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x :=
  (ProbabilityTheory.cdf_eq_real (ProbabilityTheory.gaussianReal 0 1) x).symm

/-- Integral representation of the standard normal CDF:
$\Phi(x) = \int_{(-\infty, x]} \phi(t)\,dt$. -/
theorem stdNormalCDF_eq_integral (x : ℝ) :
    stdNormalCDF x = ∫ t in Set.Iic x, stdNormalPDF t := by
  rw [stdNormalCDF, MeasureTheory.measureReal_def,
    ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg measurableSet_Iic fun t _ =>
      ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t)]
  rfl

/-- Strict positivity of the standard normal CDF: $0 < \Phi(x)$. -/
theorem stdNormalCDF_pos (x : ℝ) : 0 < stdNormalCDF x := by
  rw [stdNormalCDF_eq_cdf]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

/-- Nonnegativity of the standard normal CDF: $0 \le \Phi(x)$. -/
theorem stdNormalCDF_nonneg (x : ℝ) : 0 ≤ stdNormalCDF x :=
  (stdNormalCDF_pos x).le

/-- Strict upper bound of the standard normal CDF: $\Phi(x) < 1$. -/
theorem stdNormalCDF_lt_one (x : ℝ) : stdNormalCDF x < 1 := by
  rw [stdNormalCDF_eq_cdf]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- Upper bound of the standard normal CDF: $\Phi(x) \le 1$. -/
theorem stdNormalCDF_le_one (x : ℝ) : stdNormalCDF x ≤ 1 :=
  (stdNormalCDF_lt_one x).le

/-- Value of the standard normal CDF at the origin: $\Phi(0) = 1 / 2$. -/
@[simp]
theorem stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  rw [stdNormalCDF_eq_cdf]
  exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- Reflection symmetry of the standard normal CDF: $\Phi(-x) = 1 - \Phi(x)$. -/
theorem stdNormalCDF_neg (x : ℝ) : stdNormalCDF (-x) = 1 - stdNormalCDF x := by
  rw [stdNormalCDF_eq_cdf, stdNormalCDF_eq_cdf]
  exact TauCeti.Probability.cdf_gaussianReal_zero_one_neg x

/-- The standard normal CDF $\Phi$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_stdNormalCDF : StrictMono stdNormalCDF := by
  rw [funext stdNormalCDF_eq_cdf]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- The standard normal CDF $\Phi$ is monotone on $\mathbb{R}$. -/
theorem monotone_stdNormalCDF : Monotone stdNormalCDF :=
  strictMono_stdNormalCDF.monotone

/-- Fundamental theorem of calculus for the standard normal CDF: $\Phi'(x) = \phi(x)$. -/
theorem hasDerivAt_stdNormalCDF (x : ℝ) :
    HasDerivAt stdNormalCDF (stdNormalPDF x) x := by
  rw [funext stdNormalCDF_eq_cdf]
  exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

/-- The derivative of $\Phi$ is $\phi$. -/
@[simp]
theorem deriv_stdNormalCDF : deriv stdNormalCDF = stdNormalPDF :=
  funext fun x => (hasDerivAt_stdNormalCDF x).deriv

/-- The standard normal CDF $\Phi$ is differentiable on $\mathbb{R}$. -/
theorem differentiable_stdNormalCDF : Differentiable ℝ stdNormalCDF :=
  fun x => (hasDerivAt_stdNormalCDF x).differentiableAt

/-- The standard normal CDF $\Phi$ is $C^\infty$ smooth on $\mathbb{R}$. -/
theorem contDiff_stdNormalCDF : ContDiff ℝ (⊤ : ℕ∞) stdNormalCDF := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨differentiable_stdNormalCDF, by rw [deriv_stdNormalCDF]; exact contDiff_stdNormalPDF⟩

/-- Real sign function $\mathrm{sgn}(s) \in \{-1, 0, 1\}$ (Section II-B, line 108). -/
def realSign (s : ℝ) : ℝ :=
  if 0 < s then 1 else if s < 0 then -1 else 0

/-- For $s > 0$, $\mathrm{sgn}(s) = 1$. -/
theorem realSign_of_pos {s : ℝ} (hs : 0 < s) : realSign s = 1 :=
  ite_eq_left hs

/-- For $s < 0$, $\mathrm{sgn}(s) = -1$. -/
theorem realSign_of_neg {s : ℝ} (hs : s < 0) : realSign s = -1 := by
  rw [realSign, ite_eq_right (not_lt_of_gt hs), ite_eq_left hs]

/-- At $s = 0$, $\mathrm{sgn}(0) = 0$. -/
@[simp]
theorem realSign_zero : realSign 0 = 0 := by
  simp [realSign]

/-- Odd symmetry of `realSign`: $\mathrm{sgn}(-s) = -\mathrm{sgn}(s)$. -/
@[simp]
theorem realSign_neg (s : ℝ) : realSign (-s) = -realSign s := by
  rcases lt_trichotomy 0 s with hpos | rfl | hneg
  · rw [realSign_of_pos hpos, realSign_of_neg (neg_lt_zero.mpr hpos)]
  · simp
  · rw [realSign_of_neg hneg, realSign_of_pos (neg_pos.mpr hneg), neg_neg]

/-- For $s \neq 0$, $\mathrm{sgn}(s)^2 = 1$. -/
theorem realSign_sq_of_ne_zero {s : ℝ} (hs : s ≠ 0) : realSign s ^ 2 = 1 := by
  rcases lt_trichotomy 0 s with hpos | rfl | hneg
  · rw [realSign_of_pos hpos]; norm_num
  · exact (hs rfl).elim
  · rw [realSign_of_neg hneg]; norm_num

/-- For $s \neq 0$, $\mathrm{sgn}(s) \neq 0$. -/
theorem realSign_ne_zero {s : ℝ} (hs : s ≠ 0) : realSign s ≠ 0 := by
  intro h
  have hsq := realSign_sq_of_ne_zero hs
  rw [h, sq, zero_mul] at hsq
  exact zero_ne_one hsq

/-- Decomposition identity $\mathrm{sgn}(s)\,|s| = s$ for every $s \in \mathbb{R}$. -/
@[simp]
theorem realSign_mul_abs (s : ℝ) : realSign s * |s| = s := by
  rcases lt_trichotomy 0 s with hpos | rfl | hneg
  · rw [realSign_of_pos hpos, abs_of_pos hpos, one_mul]
  · simp
  · rw [realSign_of_neg hneg, abs_of_neg hneg]; ring

/-- Scaling invariance of `realSign` under division by a positive real:
$\mathrm{sgn}(a / c) = \mathrm{sgn}(a)$ for $c > 0$. -/
theorem realSign_div_pos {a c : ℝ} (hc : 0 < c) : realSign (a / c) = realSign a := by
  rcases lt_trichotomy 0 a with hpos | rfl | hneg
  · rw [realSign_of_pos (div_pos hpos hc), realSign_of_pos hpos]
  · simp
  · rw [realSign_of_neg (div_neg_of_neg_of_pos hneg hc), realSign_of_neg hneg]

/-- Away from $0$, `realSign` is locally constant on a neighborhood of $s$. -/
theorem realSign_eventuallyEq_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    realSign =ᶠ[𝓝 s] fun _ => realSign s := by
  rcases lt_trichotomy 0 s with hpos | rfl | hneg
  · filter_upwards [isOpen_Ioi.mem_nhds hpos] with t ht
    rw [realSign_of_pos ht, realSign_of_pos hpos]
  · exact (hs rfl).elim
  · filter_upwards [isOpen_Iio.mem_nhds hneg] with t ht
    rw [realSign_of_neg ht, realSign_of_neg hneg]

/-- Away from $0$, `realSign` is $C^\infty$ smooth at $s$. -/
theorem contDiffAt_realSign {s : ℝ} (hs : s ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n realSign s :=
  (contDiffAt_const (c := realSign s)).congr_of_eventuallyEq
    (realSign_eventuallyEq_of_ne_zero hs)

/-- The Lugannani-Rice signed Legendre variable
$\hat{w} = \mathrm{sgn}(\hat{s})\sqrt{2(\hat{s}\gamma - K(\hat{s}))}$
(Section II-B, line 108). -/
def saddlepointW (K : ℝ → ℝ) (γ shat : ℝ) : ℝ :=
  realSign shat * Real.sqrt (2 * (shat * γ - K shat))

/-- The continuous Lugannani-Rice curvature variable
$\hat{u} = \hat{s}\sqrt{K''(\hat{s})}$ (Section II-B, line 108). -/
def saddlepointUCont (K'' : ℝ → ℝ) (shat : ℝ) : ℝ :=
  shat * Real.sqrt (K'' shat)

/-- The discrete lattice curvature correction variable
$\bar{u} = (1 - e^{-\hat{s}})\sqrt{K''(\hat{s})}$ (Section II-B, line 119). -/
def saddlepointUDisc (K'' : ℝ → ℝ) (shat : ℝ) : ℝ :=
  (1 - Real.exp (-shat)) * Real.sqrt (K'' shat)

/-- For $\hat{s} \neq 0$ and $\hat{s}\gamma - K(\hat{s}) \ge 0$, the square of $\hat{w}$ recovers
twice the Legendre transform: $\hat{w}^2 = 2(\hat{s}\gamma - K(\hat{s}))$. -/
theorem saddlepointW_sq {K : ℝ → ℝ} {γ shat : ℝ} (hshat : shat ≠ 0)
    (hleg : 0 ≤ shat * γ - K shat) :
    saddlepointW K γ shat ^ 2 = 2 * (shat * γ - K shat) := by
  rw [saddlepointW, mul_pow, realSign_sq_of_ne_zero hshat, one_mul,
    Real.sq_sqrt (mul_nonneg zero_le_two hleg)]

/-- When $\hat{s} \neq 0$ and $\hat{s}\gamma - K(\hat{s}) > 0$, $\hat{w} \neq 0$. -/
theorem saddlepointW_ne_zero {K : ℝ → ℝ} {γ shat : ℝ} (hshat : shat ≠ 0)
    (hleg : 0 < shat * γ - K shat) :
    saddlepointW K γ shat ≠ 0 :=
  mul_ne_zero (realSign_ne_zero hshat)
    (Real.sqrt_pos.mpr (mul_pos two_pos hleg)).ne'

/-- When $\hat{s} \neq 0$ and $K''(\hat{s}) > 0$, $\hat{u} \neq 0$. -/
theorem saddlepointUCont_ne_zero {K'' : ℝ → ℝ} {shat : ℝ} (hshat : shat ≠ 0)
    (hK'' : 0 < K'' shat) :
    saddlepointUCont K'' shat ≠ 0 :=
  mul_ne_zero hshat (Real.sqrt_pos.mpr hK'').ne'

/-- When $\hat{s} \neq 0$ and $K''(\hat{s}) > 0$, $\bar{u} \neq 0$. -/
theorem saddlepointUDisc_ne_zero {K'' : ℝ → ℝ} {shat : ℝ} (hshat : shat ≠ 0)
    (hK'' : 0 < K'' shat) :
    saddlepointUDisc K'' shat ≠ 0 := by
  refine mul_ne_zero ?_ (Real.sqrt_pos.mpr hK'').ne'
  rw [sub_ne_zero, ne_comm]
  intro h
  apply hshat
  have hlog := congr_arg Real.log h
  simpa using hlog

/-- The away-from-mean Lugannani-Rice main term
$\Phi(w) + \phi(w)(1/w - 1/u)$ (Section II-B, Eq. (11) and Eq. (12)). -/
def lugannaniRiceMainTerm (w u : ℝ) : ℝ :=
  stdNormalCDF w + stdNormalPDF w * (1 / w - 1 / u)

/-- The at-the-mean ($\gamma = \mathbb{E}[S_n]$) continuation value of the continuous
Lugannani-Rice approximation:
$\frac{1}{2} + \frac{K'''(0)}{6\sqrt{2\pi}\,K''(0)^{3/2}}$ (Section II-B, Eq. (11)). -/
def lugannaniRiceMeanTerm (K2_zero K3_zero : ℝ) : ℝ :=
  1 / 2 + K3_zero / (6 * Real.sqrt (2 * Real.pi) * K2_zero ^ ((3 : ℝ) / 2))

/-- The continuous Lugannani-Rice saddlepoint approximation (Section II-B, Eq. (11)). -/
def lugannaniRiceApprox (K K'' : ℝ → ℝ) (mean K2_zero K3_zero γ shat : ℝ) : ℝ :=
  if γ ≠ mean then
    lugannaniRiceMainTerm (saddlepointW K γ shat) (saddlepointUCont K'' shat)
  else
    lugannaniRiceMeanTerm K2_zero K3_zero

/-- The at-the-mean ($k = \mathbb{E}[S_n]$) continuation value of the discrete lattice saddlepoint
approximation with first-order continuity correction:
$\frac{1}{2} + \frac{1}{\sqrt{2\pi}}\left(\frac{K'''(0)}{6 K''(0)^{3/2}} -
\frac{1}{2\sqrt{K''(0)}}\right)$ (Section II-B, Eq. (12)). -/
def discreteSaddlepointMeanTerm (K2_zero K3_zero : ℝ) : ℝ :=
  1 / 2 + (1 / Real.sqrt (2 * Real.pi)) *
    (K3_zero / (6 * K2_zero ^ ((3 : ℝ) / 2)) - 1 / (2 * Real.sqrt K2_zero))

/-- The discrete lattice saddlepoint approximation with continuity correction (Section II-B,
Eq. (12)). -/
def discreteSaddlepointApprox (K K'' : ℝ → ℝ) (mean K2_zero K3_zero k shat : ℝ) : ℝ :=
  if k ≠ mean then
    lugannaniRiceMainTerm (saddlepointW K k shat) (saddlepointUDisc K'' shat)
  else
    discreteSaddlepointMeanTerm K2_zero K3_zero

/-- Away from the mean ($\gamma \neq \mathbb{E}[S_n]$), `lugannaniRiceApprox` evaluates to the main
Lugannani-Rice term with $(\hat{w}, \hat{u})$. -/
theorem lugannaniRiceApprox_of_ne (K K'' : ℝ → ℝ) (mean K2_zero K3_zero γ shat : ℝ)
    (hγ : γ ≠ mean) :
    lugannaniRiceApprox K K'' mean K2_zero K3_zero γ shat =
      lugannaniRiceMainTerm (saddlepointW K γ shat) (saddlepointUCont K'' shat) :=
  ite_eq_left hγ

/-- At the mean ($\gamma = \mathbb{E}[S_n]$), `lugannaniRiceApprox` evaluates to
`lugannaniRiceMeanTerm`. -/
@[simp]
theorem lugannaniRiceApprox_of_eq (K K'' : ℝ → ℝ) (mean K2_zero K3_zero shat : ℝ) :
    lugannaniRiceApprox K K'' mean K2_zero K3_zero mean shat =
      lugannaniRiceMeanTerm K2_zero K3_zero :=
  ite_eq_right (not_ne_iff.mpr rfl)

/-- Away from the mean ($k \neq \mathbb{E}[S_n]$), `discreteSaddlepointApprox` evaluates to the
main Lugannani-Rice term with $(\hat{w}, \bar{u})$. -/
theorem discreteSaddlepointApprox_of_ne (K K'' : ℝ → ℝ) (mean K2_zero K3_zero k shat : ℝ)
    (hk : k ≠ mean) :
    discreteSaddlepointApprox K K'' mean K2_zero K3_zero k shat =
      lugannaniRiceMainTerm (saddlepointW K k shat) (saddlepointUDisc K'' shat) :=
  ite_eq_left hk

/-- At the mean ($k = \mathbb{E}[S_n]$), `discreteSaddlepointApprox` evaluates to
`discreteSaddlepointMeanTerm`. -/
@[simp]
theorem discreteSaddlepointApprox_of_eq (K K'' : ℝ → ℝ) (mean K2_zero K3_zero shat : ℝ) :
    discreteSaddlepointApprox K K'' mean K2_zero K3_zero mean shat =
      discreteSaddlepointMeanTerm K2_zero K3_zero :=
  ite_eq_right (not_ne_iff.mpr rfl)

/-- When the third cumulant vanishes ($K'''(0) = 0$), the continuous Lugannani-Rice mean term
equals $1/2$. -/
@[simp]
theorem lugannaniRiceMeanTerm_zero_right (K2_zero : ℝ) :
    lugannaniRiceMeanTerm K2_zero 0 = 1 / 2 := by
  simp [lugannaniRiceMeanTerm]

/-- Exact relationship between the discrete and continuous at-the-mean saddlepoint formulas: the
discrete mean term equals the continuous mean term minus the lattice continuity correction
$\frac{1}{2\sqrt{2\pi}\sqrt{K''(0)}}$. -/
theorem discreteSaddlepointMeanTerm_eq_sub (K2_zero K3_zero : ℝ) :
    discreteSaddlepointMeanTerm K2_zero K3_zero =
      lugannaniRiceMeanTerm K2_zero K3_zero -
        1 / (2 * Real.sqrt (2 * Real.pi) * Real.sqrt K2_zero) := by
  unfold discreteSaddlepointMeanTerm lugannaniRiceMeanTerm
  ring

/-- **Smoothness of the Lugannani-Rice main term** (Section II-B, lines 121–122): at any pair
$(w, u)$ with $w \neq 0$ and $u \neq 0$, `(w, u) ↦ lugannaniRiceMainTerm w u` is $C^\infty$. -/
theorem contDiffAt_lugannaniRiceMainTerm {p : ℝ × ℝ} (hw : p.1 ≠ 0) (hu : p.2 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => lugannaniRiceMainTerm q.1 q.2) p := by
  unfold lugannaniRiceMainTerm
  have hcdf : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => stdNormalCDF q.1) p :=
    contDiff_stdNormalCDF.contDiffAt.comp p contDiffAt_fst
  have hpdf : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => stdNormalPDF q.1) p :=
    contDiff_stdNormalPDF.contDiffAt.comp p contDiffAt_fst
  have hinv1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => 1 / q.1) p :=
    contDiffAt_const.div contDiffAt_fst hw
  have hinv2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => 1 / q.2) p :=
    contDiffAt_const.div contDiffAt_snd hu
  exact hcdf.add (hpdf.mul (hinv1.sub hinv2))

/-- **Smoothness of $\hat{w}(\hat{s})$** (Section II-B, lines 121–122): when $\hat{s} \neq 0$,
$\hat{s}\gamma - K(\hat{s}) > 0$, and $K$ is $C^\infty$ at $\hat{s}$, the function
`saddlepointW K γ` is $C^\infty$ at $\hat{s}$. -/
theorem contDiffAt_saddlepointW {K : ℝ → ℝ} {γ shat : ℝ} (hshat : shat ≠ 0)
    (hleg : 0 < shat * γ - K shat) (hK : ContDiffAt ℝ (⊤ : ℕ∞) K shat) :
    ContDiffAt ℝ (⊤ : ℕ∞) (saddlepointW K γ) shat := by
  unfold saddlepointW
  have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => 2 * (s * γ - K s)) shat :=
    contDiffAt_const.mul ((contDiffAt_id.mul contDiffAt_const).sub hK)
  have hpos : 2 * (shat * γ - K shat) ≠ 0 := (mul_pos two_pos hleg).ne'
  exact (contDiffAt_realSign hshat).mul (harg.sqrt hpos)

/-- **Smoothness of $\hat{u}(\hat{s})$** (Section II-B, lines 121–122): when $K''(\hat{s}) > 0$ and
$K''$ is $C^\infty$ at $\hat{s}$, `saddlepointUCont K''` is $C^\infty$ at $\hat{s}$. -/
theorem contDiffAt_saddlepointUCont {K'' : ℝ → ℝ} {shat : ℝ}
    (hK''_pos : 0 < K'' shat) (hK'' : ContDiffAt ℝ (⊤ : ℕ∞) K'' shat) :
    ContDiffAt ℝ (⊤ : ℕ∞) (saddlepointUCont K'') shat := by
  unfold saddlepointUCont
  exact contDiffAt_id.mul (hK''.sqrt hK''_pos.ne')

/-- **Smoothness of $\bar{u}(\hat{s})$** (Section II-B, lines 121–122): when $K''(\hat{s}) > 0$ and
$K''$ is $C^\infty$ at $\hat{s}$, `saddlepointUDisc K''` is $C^\infty$ at $\hat{s}$. -/
theorem contDiffAt_saddlepointUDisc {K'' : ℝ → ℝ} {shat : ℝ}
    (hK''_pos : 0 < K'' shat) (hK'' : ContDiffAt ℝ (⊤ : ℕ∞) K'' shat) :
    ContDiffAt ℝ (⊤ : ℕ∞) (saddlepointUDisc K'') shat := by
  unfold saddlepointUDisc
  have hexp : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => 1 - Real.exp (-s)) shat := by fun_prop
  exact hexp.mul (hK''.sqrt hK''_pos.ne')

/-- **Smoothness of the continuous Lugannani-Rice approximation with respect to $\hat{s}$**
(Section II-B, lines 121–122): when $\gamma \neq \mathbb{E}[S_n]$, $\hat{s} \neq 0$,
$\hat{s}\gamma - K(\hat{s}) > 0$, and $K''(\hat{s}) > 0$ with $K, K''$ smooth at $\hat{s}$,
`lugannaniRiceApprox K K'' mean K2_zero K3_zero γ` is $C^\infty$ at $\hat{s}$. -/
theorem contDiffAt_lugannaniRiceApprox {K K'' : ℝ → ℝ} {mean K2_zero K3_zero γ shat : ℝ}
    (hγ : γ ≠ mean) (hshat : shat ≠ 0) (hleg : 0 < shat * γ - K shat)
    (hK''_pos : 0 < K'' shat) (hK : ContDiffAt ℝ (⊤ : ℕ∞) K shat)
    (hK'' : ContDiffAt ℝ (⊤ : ℕ∞) K'' shat) :
    ContDiffAt ℝ (⊤ : ℕ∞) (lugannaniRiceApprox K K'' mean K2_zero K3_zero γ) shat := by
  have hfn : lugannaniRiceApprox K K'' mean K2_zero K3_zero γ =
      fun s => lugannaniRiceMainTerm (saddlepointW K γ s) (saddlepointUCont K'' s) := by
    ext s; exact lugannaniRiceApprox_of_ne K K'' mean K2_zero K3_zero γ s hγ
  rw [hfn]
  have hw := contDiffAt_saddlepointW hshat hleg hK
  have hu := contDiffAt_saddlepointUCont hK''_pos hK''
  exact (contDiffAt_lugannaniRiceMainTerm (saddlepointW_ne_zero hshat hleg)
    (saddlepointUCont_ne_zero hshat hK''_pos)).comp shat (hw.prodMk hu)

/-- **Smoothness of the discrete lattice saddlepoint approximation with respect to $\hat{s}$**
(Section II-B, lines 121–122): when $k \neq \mathbb{E}[S_n]$, $\hat{s} \neq 0$,
$\hat{s}k - K(\hat{s}) > 0$, and $K''(\hat{s}) > 0$ with $K, K''$ smooth at $\hat{s}$,
`discreteSaddlepointApprox K K'' mean K2_zero K3_zero k` is $C^\infty$ at $\hat{s}$. -/
theorem contDiffAt_discreteSaddlepointApprox {K K'' : ℝ → ℝ} {mean K2_zero K3_zero k shat : ℝ}
    (hk : k ≠ mean) (hshat : shat ≠ 0) (hleg : 0 < shat * k - K shat)
    (hK''_pos : 0 < K'' shat) (hK : ContDiffAt ℝ (⊤ : ℕ∞) K shat)
    (hK'' : ContDiffAt ℝ (⊤ : ℕ∞) K'' shat) :
    ContDiffAt ℝ (⊤ : ℕ∞) (discreteSaddlepointApprox K K'' mean K2_zero K3_zero k) shat := by
  have hfn : discreteSaddlepointApprox K K'' mean K2_zero K3_zero k =
      fun s => lugannaniRiceMainTerm (saddlepointW K k s) (saddlepointUDisc K'' s) := by
    ext s; exact discreteSaddlepointApprox_of_ne K K'' mean K2_zero K3_zero k s hk
  rw [hfn]
  have hw := contDiffAt_saddlepointW hshat hleg hK
  have hu := contDiffAt_saddlepointUDisc hK''_pos hK''
  exact (contDiffAt_lugannaniRiceMainTerm (saddlepointW_ne_zero hshat hleg)
    (saddlepointUDisc_ne_zero hshat hK''_pos)).comp shat (hw.prodMk hu)

end StandardNormalAndSaddlepointFormulas

/-! ### Section III-C (lines 93–127): Central instability and second-order Taylor regularization -/

section CentralInstabilityRegularization

/-- Second-order Taylor polynomial of a CGF $K(s)$ around $s = 0$ with mean $\mu = K'(0)$ and
variance $\sigma^2 = K''(0)$:
$K_{\mathrm{quad}}(s) = \mu s + \frac{1}{2}\sigma^2 s^2$ (Section III-C, Eq. (21)). -/
def cgfTaylorQuad (μ σ : ℝ) (s : ℝ) : ℝ :=
  μ * s + (1 / 2) * σ ^ 2 * s ^ 2

/-- Value of the quadratic CGF approximation at $s = 0$: $K_{\mathrm{quad}}(0) = 0$. -/
@[simp]
theorem cgfTaylorQuad_zero (μ σ : ℝ) : cgfTaylorQuad μ σ 0 = 0 := by
  simp [cgfTaylorQuad]

/-- Derivative of `cgfTaylorQuad μ σ` at $s$: $K_{\mathrm{quad}}'(s) = \mu + \sigma^2 s$
(Section III-C, line 106). -/
theorem hasDerivAt_cgfTaylorQuad (μ σ s : ℝ) :
    HasDerivAt (cgfTaylorQuad μ σ) (μ + σ ^ 2 * s) s := by
  unfold cgfTaylorQuad
  have h1 : HasDerivAt (fun x : ℝ => μ * x) (μ * 1) s := (hasDerivAt_id' s).const_mul μ
  have h2 : HasDerivAt (fun x : ℝ => (1 / 2) * σ ^ 2 * x ^ 2)
      ((1 / 2) * σ ^ 2 * (2 * s ^ (2 - 1) * 1)) s :=
    ((hasDerivAt_id' s).pow 2).const_mul ((1 / 2) * σ ^ 2)
  convert h1.add h2 using 1
  ring

/-- First derivative formula `deriv (cgfTaylorQuad μ σ) s = μ + σ ^ 2 * s`. -/
@[simp]
theorem deriv_cgfTaylorQuad (μ σ s : ℝ) :
    deriv (cgfTaylorQuad μ σ) s = μ + σ ^ 2 * s :=
  (hasDerivAt_cgfTaylorQuad μ σ s).deriv

/-- First derivative of `cgfTaylorQuad μ σ` at $0$ equals $\mu$. -/
theorem deriv_cgfTaylorQuad_zero (μ σ : ℝ) :
    deriv (cgfTaylorQuad μ σ) 0 = μ := by
  simp

/-- Second iterated derivative of `cgfTaylorQuad μ σ` at any point $s \in \mathbb{R}$ equals
$\sigma^2$. -/
@[simp]
theorem iteratedDeriv_two_cgfTaylorQuad_apply (μ σ s : ℝ) :
    iteratedDeriv 2 (cgfTaylorQuad μ σ) s = σ ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_cgfTaylorQuad μ σ)]
  have hd : HasDerivAt (fun t : ℝ => μ + σ ^ 2 * t) (σ ^ 2 * 1) s :=
    ((hasDerivAt_id' s).const_mul (σ ^ 2)).const_add μ
  simp [hd.deriv]

/-- Second iterated derivative of `cgfTaylorQuad μ σ` at $0$ equals $\sigma^2$. -/
theorem iteratedDeriv_two_cgfTaylorQuad (μ σ : ℝ) :
    iteratedDeriv 2 (cgfTaylorQuad μ σ) 0 = σ ^ 2 :=
  iteratedDeriv_two_cgfTaylorQuad_apply μ σ 0

/-- For any function $K : \mathbb{R} \to \mathbb{R}$ with $K(0) = 0$, $K'(0) = \mu$, and
$K''(0) = \sigma^2$, the second-order Taylor polynomial `taylorWithinEval K 2 Set.univ 0` at $0$
is identically `cgfTaylorQuad μ σ`. -/
theorem taylorWithinEval_two_eq_cgfTaylorQuad {K : ℝ → ℝ} {μ σ : ℝ}
    (hK0 : K 0 = 0) (hK1 : deriv K 0 = μ) (hK2 : iteratedDeriv 2 K 0 = σ ^ 2) (s : ℝ) :
    taylorWithinEval K 2 Set.univ 0 s = cgfTaylorQuad μ σ s := by
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [iteratedDerivWithin_univ, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    Nat.cast_zero, zero_add, sub_zero, pow_one, smul_eq_mul, iteratedDeriv_one, hK0, hK1, hK2,
    cgfTaylorQuad]
  ring

/-- **Second-order Taylor approximation of the CGF around $0$** (Section III-C, Eq. (21)): for any
$C^2$ (in particular $C^3$) CGF $K$ with $K(0) = 0$, $K'(0) = \mu$, and $K''(0) = \sigma^2$, the
remainder $K(s) - (\mu s + \frac{1}{2}\sigma^2 s^2)$ is $o(s^2)$ as $s \to 0$. -/
theorem cgf_sub_cgfTaylorQuad_isLittleO {K : ℝ → ℝ} {μ σ : ℝ}
    (hK : ContDiff ℝ 2 K) (hK0 : K 0 = 0) (hK1 : deriv K 0 = μ)
    (hK2 : iteratedDeriv 2 K 0 = σ ^ 2) :
    (fun s => K s - cgfTaylorQuad μ σ s) =o[𝓝 0] (fun s => s ^ 2) := by
  have ho := taylor_isLittleO_univ (x₀ := 0) (n := 2) hK
  simpa only [taylorWithinEval_two_eq_cgfTaylorQuad hK0 hK1 hK2, sub_zero] using ho

/-- Limit formulation of Eq. (21):
$\lim_{s \to 0} \frac{K(s) - (\mu s + \frac{1}{2}\sigma^2 s^2)}{s^2} = 0$. -/
theorem tendsto_cgf_sub_cgfTaylorQuad_div_sq {K : ℝ → ℝ} {μ σ : ℝ}
    (hK : ContDiff ℝ 2 K) (hK0 : K 0 = 0) (hK1 : deriv K 0 = μ)
    (hK2 : iteratedDeriv 2 K 0 = σ ^ 2) :
    Tendsto (fun s => (K s - cgfTaylorQuad μ σ s) / s ^ 2) (𝓝 0) (𝓝 0) := by
  have ht := Real.taylor_tendsto (f := K) (x₀ := 0) (n := 2) convex_univ (mem_univ 0)
    hK.contDiffOn
  simpa only [nhdsWithin_univ, taylorWithinEval_two_eq_cgfTaylorQuad hK0 hK1 hK2,
    sub_zero] using ht

/-- **Exact third-order Lagrange remainder for Eq. (21)**: for any $C^3$ CGF $K$ with $K(0) = 0$,
$K'(0) = \mu$, and $K''(0) = \sigma^2$, and any $s \neq 0$, there exists $\xi$ strictly between
$0$ and $s$ such that
$K(s) - \left(\mu s + \frac{1}{2}\sigma^2 s^2\right) = \frac{K'''(\xi)}{6} s^3$. -/
theorem exists_cgf_sub_cgfTaylorQuad_eq_lagrange {K : ℝ → ℝ} {μ σ s : ℝ}
    (hK : ContDiff ℝ 3 K) (hK0 : K 0 = 0) (hK1 : deriv K 0 = μ)
    (hK2 : iteratedDeriv 2 K 0 = σ ^ 2) (hs : s ≠ 0) :
    ∃ ξ ∈ Set.uIoo 0 s,
      K s - cgfTaylorQuad μ σ s = iteratedDeriv 3 K ξ * s ^ 3 / 6 := by
  have h0s : (0 : ℝ) ≠ s := hs.symm
  have hu : UniqueDiffOn ℝ (Set.uIcc 0 s) := uniqueDiffOn_uIcc h0s
  have hK1_within : iteratedDerivWithin 1 K (Set.uIcc 0 s) 0 = μ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu
      ((hK.of_le (by decide : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt) Set.left_mem_uIcc,
      iteratedDeriv_one, hK1]
  have hK2_within : iteratedDerivWithin 2 K (Set.uIcc 0 s) 0 = σ ^ 2 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu
      ((hK.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt) Set.left_mem_uIcc, hK2]
  have htay : taylorWithinEval K 2 (Set.uIcc 0 s) 0 s = cgfTaylorQuad μ σ s := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, Nat.cast_zero, zero_add,
      sub_zero, pow_one, smul_eq_mul, hK0, hK1_within, hK2_within, cgfTaylorQuad]
    ring
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := K) (x₀ := 0) (x := s)
    (n := 2) h0s hK.contDiffOn
  refine ⟨ξ, hξ, ?_⟩
  rw [htay, sub_zero] at hrem
  have hfac : ((2 + 1).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rwa [hfac] at hrem

/-- The linearized saddlepoint $\hat{s}_{\mathrm{lin}} = \frac{\gamma - \mu}{\sigma^2}$ obtained by
solving the linearized saddlepoint equation $\mu + \sigma^2 \hat{s} = \gamma$ (Section III-C,
line 106). -/
def linearizedSaddlepoint (μ σ γ : ℝ) : ℝ :=
  (γ - μ) / σ ^ 2

/-- For $\sigma \neq 0$, `linearizedSaddlepoint μ σ γ` satisfies the quadratic CGF saddlepoint
equation $K_{\mathrm{quad}}'(\hat{s}) = \gamma$. -/
theorem deriv_cgfTaylorQuad_linearizedSaddlepoint {μ σ : ℝ} (hσ : σ ≠ 0) (γ : ℝ) :
    deriv (cgfTaylorQuad μ σ) (linearizedSaddlepoint μ σ γ) = γ := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [deriv_cgfTaylorQuad, linearizedSaddlepoint, mul_div_cancel₀ _ hσ2, add_sub_cancel]

/-- For $\sigma \neq 0$, $\hat{s}$ is a saddlepoint of `cgfTaylorQuad μ σ` at threshold $\gamma$ if
and only if $\hat{s} = \frac{\gamma - \mu}{\sigma^2}$. -/
theorem isSaddlepoint_cgfTaylorQuad_iff {μ σ : ℝ} (hσ : σ ≠ 0) (γ s : ℝ) :
    IsSaddlepoint (cgfTaylorQuad μ σ) γ s ↔ s = linearizedSaddlepoint μ σ γ := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [IsSaddlepoint, deriv_cgfTaylorQuad, linearizedSaddlepoint, eq_div_iff hσ2]
  constructor <;> intro h <;> linarith

/-- Legendre transform of the quadratic CGF evaluated at the linearized saddlepoint:
$\hat{s}_{\mathrm{lin}}\,\gamma - K_{\mathrm{quad}}(\hat{s}_{\mathrm{lin}}) =
\frac{(\gamma - \mu)^2}{2\sigma^2}$. -/
theorem legendreDual_cgfTaylorQuad_linearizedSaddlepoint {μ σ : ℝ} (hσ : σ ≠ 0) (γ : ℝ) :
    linearizedSaddlepoint μ σ γ * γ -
      cgfTaylorQuad μ σ (linearizedSaddlepoint μ σ γ) =
        (γ - μ) ^ 2 / (2 * σ ^ 2) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  unfold linearizedSaddlepoint cgfTaylorQuad
  field_simp [hσ2]
  ring

/-- **Equation (22)** (Section III-C, lines 107–113): for $\sigma > 0$ and any threshold
$\gamma \in \mathbb{R}$, substituting the second-order CGF Taylor polynomial
$K_{\mathrm{quad}}(s) = \mu s + \frac{1}{2}\sigma^2 s^2$ and the linearized saddlepoint
$\hat{s} = \frac{\gamma - \mu}{\sigma^2}$ into $\hat{w}$ yields the exact standardized deviation
$\hat{w} = \frac{\gamma - \mu}{\sigma}$. -/
theorem saddlepointW_cgfTaylorQuad_linearizedSaddlepoint {μ σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    saddlepointW (cgfTaylorQuad μ σ) γ (linearizedSaddlepoint μ σ γ) = (γ - μ) / σ := by
  unfold saddlepointW
  rw [legendreDual_cgfTaylorQuad_linearizedSaddlepoint hσ.ne']
  have hsq : 2 * ((γ - μ) ^ 2 / (2 * σ ^ 2)) = ((γ - μ) / σ) ^ 2 := by
    have hσ' : σ ≠ 0 := hσ.ne'
    field_simp [hσ']
  have hsign : realSign (linearizedSaddlepoint μ σ γ) = realSign ((γ - μ) / σ) := by
    have hlin : linearizedSaddlepoint μ σ γ = ((γ - μ) / σ) / σ := by
      unfold linearizedSaddlepoint
      rw [div_div, sq]
    rw [hlin, realSign_div_pos hσ]
  rw [hsq, Real.sqrt_sq_eq_abs, hsign, realSign_mul_abs]

/-- Unsigned square-root form of Eq. (22):
$\sqrt{2(\hat{s}_{\mathrm{lin}}\gamma - K_{\mathrm{quad}}(\hat{s}_{\mathrm{lin}}))} =
\left|\frac{\gamma - \mu}{\sigma}\right|$. -/
theorem sqrt_two_mul_legendreDual_cgfTaylorQuad {μ σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Real.sqrt (2 * (linearizedSaddlepoint μ σ γ * γ -
      cgfTaylorQuad μ σ (linearizedSaddlepoint μ σ γ))) = |(γ - μ) / σ| := by
  rw [legendreDual_cgfTaylorQuad_linearizedSaddlepoint hσ.ne']
  have hsq : 2 * ((γ - μ) ^ 2 / (2 * σ ^ 2)) = ((γ - μ) / σ) ^ 2 := by
    have hσ' : σ ≠ 0 := hσ.ne'
    field_simp [hσ']
  rw [hsq, Real.sqrt_sq_eq_abs]

/-- For $\sigma > 0$, the continuous curvature variable $\hat{u} = \hat{s}\sqrt{K''(\hat{s})}$
evaluated on the quadratic CGF $K_{\mathrm{quad}}$ at $\hat{s}_{\mathrm{lin}}$ also equals
$\frac{\gamma - \mu}{\sigma}$. -/
theorem saddlepointUCont_cgfTaylorQuad_linearizedSaddlepoint {μ σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    saddlepointUCont (iteratedDeriv 2 (cgfTaylorQuad μ σ)) (linearizedSaddlepoint μ σ γ) =
      (γ - μ) / σ := by
  unfold saddlepointUCont linearizedSaddlepoint
  rw [iteratedDeriv_two_cgfTaylorQuad_apply, Real.sqrt_sq hσ.le]
  have hσ' : σ ≠ 0 := hσ.ne'
  field_simp [hσ']

/-- Under the second-order quadratic CGF approximation, $\hat{w}$ and $\hat{u}$ coincide
identically, so the singular correction difference $\frac{1}{\hat{w}} - \frac{1}{\hat{u}}$ vanishes
and `lugannaniRiceMainTerm` collapses to $\Phi\left(\frac{\gamma - \mu}{\sigma}\right)$. -/
theorem lugannaniRiceMainTerm_cgfTaylorQuad_linearizedSaddlepoint {μ σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    lugannaniRiceMainTerm
      (saddlepointW (cgfTaylorQuad μ σ) γ (linearizedSaddlepoint μ σ γ))
      (saddlepointUCont (iteratedDeriv 2 (cgfTaylorQuad μ σ)) (linearizedSaddlepoint μ σ γ)) =
        stdNormalCDF ((γ - μ) / σ) := by
  rw [saddlepointW_cgfTaylorQuad_linearizedSaddlepoint hσ,
    saddlepointUCont_cgfTaylorQuad_linearizedSaddlepoint hσ]
  simp [lugannaniRiceMainTerm]

/-- For the quadratic (Gaussian) CGF $K_{\mathrm{quad}}$ (with $K'''(0) = 0$), the full continuous
Lugannani-Rice saddlepoint approximation collapses identically to the Gaussian CDF
$\Phi\left(\frac{\gamma - \mu}{\sigma}\right)$ for every $\gamma \in \mathbb{R}$ (both for
$\gamma \neq \mu$ and at $\gamma = \mu$). -/
theorem lugannaniRiceApprox_cgfTaylorQuad_linearizedSaddlepoint {μ σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    lugannaniRiceApprox (cgfTaylorQuad μ σ) (iteratedDeriv 2 (cgfTaylorQuad μ σ))
      μ (σ ^ 2) 0 γ (linearizedSaddlepoint μ σ γ) = stdNormalCDF ((γ - μ) / σ) := by
  by_cases hγ : γ = μ
  · subst hγ
    rw [lugannaniRiceApprox_of_eq, lugannaniRiceMeanTerm_zero_right, sub_self, zero_div,
      stdNormalCDF_zero]
  · rw [lugannaniRiceApprox_of_ne _ _ _ _ _ _ _ hγ,
      lugannaniRiceMainTerm_cgfTaylorQuad_linearizedSaddlepoint hσ]

/-- **Piecewise stabilized discrete CDF approximation** (Section III-C, Eq. (23)): replaces the
ill-conditioned discrete saddlepoint formula in the central window
$\left|\frac{\gamma - \mu}{\sigma}\right| \le \epsilon_s$ by the Gaussian normal approximation
$\Phi\left(\frac{\gamma - \mu}{\sigma}\right)$, while retaining the full discrete saddlepoint
approximation Eq. (12) in the tails $\left|\frac{\gamma - \mu}{\sigma}\right| > \epsilon_s$. -/
def stabilizedDiscreteCDF (K K'' : ℝ → ℝ) (μ σ K3_zero ε_s γ k shat : ℝ) : ℝ :=
  if |(γ - μ) / σ| ≤ ε_s then
    stdNormalCDF ((γ - μ) / σ)
  else
    discreteSaddlepointApprox K K'' μ (σ ^ 2) K3_zero k shat

/-- In the central region $\left|\frac{\gamma - \mu}{\sigma}\right| \le \epsilon_s$,
`stabilizedDiscreteCDF` evaluates to the Gaussian CDF $\Phi\left(\frac{\gamma - \mu}{\sigma}\right)$
(Section III-C, Eq. (23), first branch). -/
theorem stabilizedDiscreteCDF_of_le (K K'' : ℝ → ℝ) (μ σ K3_zero ε_s γ k shat : ℝ)
    (h : |(γ - μ) / σ| ≤ ε_s) :
    stabilizedDiscreteCDF K K'' μ σ K3_zero ε_s γ k shat = stdNormalCDF ((γ - μ) / σ) :=
  ite_eq_left h

/-- In the tail region $\left|\frac{\gamma - \mu}{\sigma}\right| > \epsilon_s$,
`stabilizedDiscreteCDF` evaluates to the full discrete saddlepoint approximation
`discreteSaddlepointApprox` (Section III-C, Eq. (23), second branch). -/
theorem stabilizedDiscreteCDF_of_gt (K K'' : ℝ → ℝ) (μ σ K3_zero ε_s γ k shat : ℝ)
    (h : ε_s < |(γ - μ) / σ|) :
    stabilizedDiscreteCDF K K'' μ σ K3_zero ε_s γ k shat =
      discreteSaddlepointApprox K K'' μ (σ ^ 2) K3_zero k shat :=
  ite_eq_right (not_le_of_gt h)

/-- At the mean threshold $\gamma = \mu$ for any nonnegative stabilization threshold
$\epsilon_s \ge 0$, `stabilizedDiscreteCDF` evaluates to $\Phi(0) = 1 / 2$. -/
theorem stabilizedDiscreteCDF_at_mean (K K'' : ℝ → ℝ) (μ σ K3_zero ε_s k shat : ℝ)
    (hε : 0 ≤ ε_s) :
    stabilizedDiscreteCDF K K'' μ σ K3_zero ε_s μ k shat = 1 / 2 := by
  have h0 : |(μ - μ) / σ| ≤ ε_s := by simpa using hε
  rw [stabilizedDiscreteCDF_of_le _ _ _ _ _ _ _ _ _ h0, sub_self, zero_div, stdNormalCDF_zero]

/-- At any threshold $\gamma$ strictly inside the central window
$\left|\frac{\gamma - \mu}{\sigma}\right| < \epsilon_s$, the stabilized CDF is $C^\infty$ smooth
with respect to $\gamma$ without any division by $\hat{w}$ or $\bar{u}$. -/
theorem contDiffAt_stabilizedDiscreteCDF_central (K K'' : ℝ → ℝ)
    (μ σ K3_zero ε_s : ℝ) {γ : ℝ} (k : ℝ → ℝ) (shat : ℝ → ℝ)
    (hγ : |(γ - μ) / σ| < ε_s) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun g => stabilizedDiscreteCDF K K'' μ σ K3_zero ε_s g (k g) (shat g)) γ := by
  have hopen : IsOpen {g : ℝ | |(g - μ) / σ| < ε_s} :=
    isOpen_lt (by fun_prop) continuous_const
  have hev : (fun g => stabilizedDiscreteCDF K K'' μ σ K3_zero ε_s g (k g) (shat g)) =ᶠ[𝓝 γ]
      fun g => stdNormalCDF ((g - μ) / σ) := by
    filter_upwards [hopen.mem_nhds hγ] with g hg
    exact stabilizedDiscreteCDF_of_le K K'' μ σ K3_zero ε_s g (k g) (shat g) (le_of_lt hg)
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun g : ℝ => stdNormalCDF ((g - μ) / σ)) :=
    contDiff_stdNormalCDF.comp (by fun_prop)
  exact hsmooth.contDiffAt.congr_of_eventuallyEq hev

end CentralInstabilityRegularization

end Papers.arxiv_2604_16049
