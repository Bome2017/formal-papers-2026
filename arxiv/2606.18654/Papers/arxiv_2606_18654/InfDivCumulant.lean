module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximillian Newman, "Rigidity of infinite
   exchangeable sequences with Gaussian marginals", arXiv:2606.18654,
   https://arxiv.org/abs/2606.18654. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_18654/README.md.
-/

public import PaperLib.Probability.Distributions.InfinitelyDivisible.Basic
public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.Moments.FourthMomentDeviation
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Fourth Cumulants and Gaussian Rigidity of Infinitely Divisible Laws

This module formalizes the fourth-cumulant calculus on $L^4$ probability measures on $\mathbb{R}$
and the fourth-cumulant non-negativity and Gaussian rigidity of infinitely divisible laws used to
establish two-point Gaussian rigidity under almost sure infinite divisibility in Maximillian Newman,
*Rigidity of infinite exchangeable sequences with Gaussian marginals* (`arXiv:2606.18654`), proved
under standard Lean axioms.

Because infinitely divisible probability measures with finite fourth moment need not possess finite
exponential moments in a neighborhood of the origin, we define the fourth cumulant
$\kappa_4(\mu) = \mu_4(\mathrm{id}; \mu) - 3\,\mathrm{Var}_\mu(\mathrm{id})^2$ directly on
arbitrary measures on $\mathbb{R}$, prove its agreement with `ProbabilityTheory.cumulant` whenever
$0$ lies in the interior of `ProbabilityTheory.integrableExpSet`, identify it with the fourth
logarithmic derivative at $0$ of the characteristic function `MeasureTheory.charFun` for every
$L^4$ probability measure, and establish convolution additivity, fourth-moment inheritance by
positive convolution roots, fourth-cumulant non-negativity, and Gaussian characterization at
$\kappa_4(\mu) = 0$.

## Main declarations

* `Papers.arxiv_2606_18654.memLp_id_four_iff_integrable_pow_four`: equivalence between
  `MemLp id 4 μ` and `Integrable (fun x : ℝ ↦ x ^ 4) μ` for any measure $\mu$ on $\mathbb{R}$.
* `Papers.arxiv_2606_18654.fourthCumulant`: the fourth cumulant
  $\kappa_4(\mu) = \mu_4(\mathrm{id}; \mu) - 3\,\mathrm{Var}_\mu(\mathrm{id})^2$ of a measure on
  $\mathbb{R}$, with affine semi-invariance (`fourthCumulant_map_add_const`,
  `fourthCumulant_map_sub_const`, `fourthCumulant_map_neg`, `fourthCumulant_map_const_mul`),
  Gaussian vanishing (`fourthCumulant_gaussianReal`, `fourthCumulant_of_isGaussian`), MGF cumulant
  agreement (`fourthCumulant_eq_cumulant`), characteristic-function logarithmic derivative formula
  (`iteratedDeriv_four_log_charFun_zero`), and $L^4$ convolution additivity (`fourthCumulant_conv`,
  `fourthCumulant_convolutionPower`).
* `Papers.arxiv_2606_18654.integral_prod_sub_pow_four_eq`,
  `Papers.arxiv_2606_18654.integral_sub_pow_four_eq_var_add_fourthCumulant`: expression of the
  fourth moment $\mathbb{E}[(Y_1 - Y_2)^4]$ of independent identically distributed $L^4$ random
  variables as $12\,\mathrm{Var}(\lambda)^2 + 2\,\kappa_4(\lambda)$.
* `Papers.arxiv_2606_18654.memLp_four_of_convolutionPower`: inheritance of finite fourth moments
  from positive convolution powers $\nu^{\ast n}$ ($n > 0$) to the probability root $\nu$.
* `Papers.arxiv_2606_18654.fourthCumulant_nonneg_of_isInfinitelyDivisible`,
  `Papers.arxiv_2606_18654.fourthCumulant_eq_zero_iff_isGaussian`,
  `Papers.arxiv_2606_18654.exists_gaussianReal_of_fourthCumulant_eq_zero`: non-negativity
  $\kappa_4(\lambda) \ge 0$ and Gaussian rigidity ($\kappa_4(\lambda) = 0 \iff \lambda$ is
  Gaussian) for infinitely divisible $L^4$ probability laws on $\mathbb{R}$, together with the
  non-Gaussian compound Poisson positivity witness `fourthCumulant_compoundPoisson_dirac_one_pos`.

## Source correspondence

* `main.tex`, Section 3:
  * Lemma 3.1 (, lines 414–441):
    `iteratedDeriv_four_log_charFun_zero`, `memLp_four_of_convolutionPower`,
    `fourthCumulant_nonneg_of_isInfinitelyDivisible`,
    `eq_gaussianReal_of_fourthCumulant_eq_zero`,
    `exists_gaussianReal_of_fourthCumulant_eq_zero`,
    `fourthCumulant_eq_zero_iff_exists_gaussianReal`,
    `fourthCumulant_eq_zero_iff_isGaussian`.
  * Lemma 3.2 (, lines 443–455):
    `fourthCumulant_conv`, `fourthCumulant_map_neg`, `integral_prod_sub_sq_eq`,
    `integral_prod_sub_pow_four_eq`, `integrable_sub_pow_four_of_hasLaw`,
    `integral_sub_pow_four_eq_var_add_fourthCumulant`,
    `integral_sub_pow_four_eq_var_add_fourthCumulant_of_integrable`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2606_18654

/-! ### Fourth-moment $L^4$ characterization and `fourthCumulant` API -/

/-- For any measure $\mu$ on $\mathbb{R}$, membership of the identity map in $L^4(\mu)$ is
equivalent to Bochner integrability of $x \mapsto x^4$. -/
theorem memLp_id_four_iff_integrable_pow_four (μ : Measure ℝ) :
    MemLp id 4 μ ↔ Integrable (fun x : ℝ ↦ x ^ 4) μ := by
  rw [← memLp_one_iff_integrable]
  have h4 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have h4t : (4 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  convert (memLp_norm_rpow_iff (μ := μ) aestronglyMeasurable_id h4 h4t).symm using 2
  · ext x
    have hpow : |x| ^ (4 : ℝ) = x ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
      calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
        _ = (x ^ 2) ^ 2 := by rw [hsq]
        _ = x ^ 4 := by ring
    simpa [Real.norm_eq_abs] using hpow.symm
  · rw [div_eq_mul_inv, ENNReal.mul_inv_cancel h4 h4t]

/-- The fourth cumulant
$\kappa_4(\mu) = \mu_4(\mathrm{id}; \mu) - 3\,\mathrm{Var}_\mu(\mathrm{id})^2$ of a measure $\mu$
on $\mathbb{R}$, defined via the fourth central moment and variance so that it applies to all
probability measures with finite fourth moment without requiring exponential integrability. -/
noncomputable def fourthCumulant (μ : Measure ℝ) : ℝ :=
  centralMoment id 4 μ - 3 * Var[id; μ] ^ 2

/-- Definitional unfolding of `fourthCumulant` in terms of `centralMoment` and `variance`. -/
theorem fourthCumulant_def (μ : Measure ℝ) :
    fourthCumulant μ = centralMoment id 4 μ - 3 * Var[id; μ] ^ 2 := by
  rfl

/-- The fourth cumulant of the zero measure vanishes. -/
@[simp, grind =]
theorem fourthCumulant_zero_measure : fourthCumulant (0 : Measure ℝ) = 0 := by
  simp [fourthCumulant]

/-- The fourth cumulant of any Dirac point mass on $\mathbb{R}$ vanishes. -/
@[simp, grind =]
theorem fourthCumulant_dirac (x : ℝ) : fourthCumulant (Measure.dirac x) = 0 := by
  simp [fourthCumulant, centralMoment]

/-- Whenever $0$ belongs to the interior of `integrableExpSet id μ` for a probability measure $\mu$
on $\mathbb{R}$, `fourthCumulant μ` agrees with the MGF-based fourth cumulant
`ProbabilityTheory.cumulant id 4 μ`. -/
theorem fourthCumulant_eq_cumulant {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ)) :
    fourthCumulant μ = cumulant id 4 μ := by
  rw [fourthCumulant_def, cumulant_four_eq_centralMoment hμ,
    centralMoment_two_eq_variance aemeasurable_id]

/-- Every real Gaussian distribution $\mathcal{N}(m, v)$ (including degenerate point masses at
$v = 0$) has vanishing fourth cumulant. -/
@[simp, grind =]
theorem fourthCumulant_gaussianReal (m : ℝ) (v : ℝ≥0) :
    fourthCumulant (gaussianReal m v) = 0 := by
  rw [fourthCumulant_eq_cumulant (by simp)]
  exact cumulant_id_gaussianReal_of_three_le m v (by decide)

/-- Every Gaussian measure on $\mathbb{R}$ has vanishing fourth cumulant. -/
theorem fourthCumulant_of_isGaussian (μ : Measure ℝ) [IsGaussian μ] :
    fourthCumulant μ = 0 := by
  rw [IsGaussian.eq_gaussianReal μ inferInstance, fourthCumulant_gaussianReal]

/-- For a centered probability measure $\mu$ on $\mathbb{R}$ ($\int x\,d\mu = 0$), the fourth
cumulant equals $\int x^4\,d\mu - 3\left(\int x^2\,d\mu\right)^2$. -/
theorem fourthCumulant_of_integral_eq_zero {μ : Measure ℝ} (hm : ∫ x, x ∂μ = 0) :
    fourthCumulant μ = (∫ x, x ^ 4 ∂μ) - 3 * (∫ x, x ^ 2 ∂μ) ^ 2 := by
  rw [fourthCumulant_def, variance_of_integral_eq_zero aemeasurable_id (by simpa using hm)]
  simp [centralMoment, hm]

/-- Translation semi-invariance of `fourthCumulant`: shifting an $L^4$ probability measure by a
deterministic constant $c \in \mathbb{R}$ leaves its fourth cumulant unchanged. -/
theorem fourthCumulant_map_add_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 4 μ) (c : ℝ) :
    fourthCumulant (μ.map (· + c)) = fourthCumulant μ := by
  have hint1 : Integrable (fun x : ℝ ↦ x) μ := integrable_of_memLp_four hμ
  have hmean : (μ.map (· + c))[id] = μ[id] + c := by
    rw [integral_map (by fun_prop) aestronglyMeasurable_id]
    simpa using integral_add hint1 (integrable_const c)
  have hc4 : centralMoment id 4 (μ.map (· + c)) = centralMoment id 4 μ := by
    simp only [centralMoment, hmean]
    rw [integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.pow_apply, Pi.sub_apply, id_eq]
    ring
  have hvar : Var[id; μ.map (· + c)] = Var[id; μ] := by
    rw [variance_id_map (by fun_prop)]
    exact variance_add_const aestronglyMeasurable_id c
  rw [fourthCumulant_def, fourthCumulant_def, hc4, hvar]

/-- Subtracting a deterministic constant $c \in \mathbb{R}$ from an $L^4$ probability measure
leaves its fourth cumulant unchanged. -/
theorem fourthCumulant_map_sub_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 4 μ) (c : ℝ) :
    fourthCumulant (μ.map (· - c)) = fourthCumulant μ := by
  simpa only [sub_eq_add_neg] using fourthCumulant_map_add_const hμ (-c)

/-- Homogeneous degree-$4$ scaling of `fourthCumulant` under multiplication by
$a \in \mathbb{R}$. -/
theorem fourthCumulant_map_const_mul (μ : Measure ℝ) (a : ℝ) :
    fourthCumulant (μ.map (a * ·)) = a ^ 4 * fourthCumulant μ := by
  have hmean : (μ.map (a * ·))[id] = a * μ[id] := by
    rw [integral_map (by fun_prop) aestronglyMeasurable_id]
    exact integral_const_mul a (fun x : ℝ ↦ x)
  have hc4 : centralMoment id 4 (μ.map (a * ·)) = a ^ 4 * centralMoment id 4 μ := by
    have hc4_lhs : centralMoment id 4 (μ.map (a * ·)) =
        ∫ y, (y - a * μ[id]) ^ 4 ∂(μ.map (a * ·)) := by
      simp only [centralMoment, hmean]
      rfl
    have hc4_rhs : centralMoment id 4 μ = ∫ x, (x - μ[id]) ^ 4 ∂μ := rfl
    rw [hc4_lhs, hc4_rhs,
      integral_map (φ := (a * ·)) (f := fun y : ℝ ↦ (y - a * μ[id]) ^ 4)
        (by fun_prop) (by fun_prop)]
    have hpt : (fun x : ℝ ↦ (a * x - a * μ[id]) ^ 4) =
        fun x ↦ a ^ 4 * (x - μ[id]) ^ 4 := by
      ext x
      ring
    rw [hpt, integral_const_mul]
  have hvar : Var[id; μ.map (a * ·)] = a ^ 2 * Var[id; μ] := by
    rw [variance_id_map (by fun_prop)]
    exact variance_const_mul a id μ
  rw [fourthCumulant_def, fourthCumulant_def, hc4, hvar]
  ring

/-- Reflection invariance of `fourthCumulant`: negating a measure on $\mathbb{R}$ preserves its
fourth cumulant. -/
theorem fourthCumulant_map_neg (μ : Measure ℝ) :
    fourthCumulant (μ.map Neg.neg) = fourthCumulant μ := by
  have hneg : (Neg.neg : ℝ → ℝ) = ((-1 : ℝ) * ·) := funext fun x ↦ by ring
  rw [hneg, fourthCumulant_map_const_mul]
  norm_num

/-! ### Fourth logarithmic derivative of the characteristic function -/

private lemma fourthCumulant_eq_raw_moments {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 4 μ) :
    fourthCumulant μ =
      (∫ x, x ^ 4 ∂μ) - 4 * (∫ x, x ∂μ) * (∫ x, x ^ 3 ∂μ) - 3 * (∫ x, x ^ 2 ∂μ) ^ 2 +
        12 * (∫ x, x ∂μ) ^ 2 * (∫ x, x ^ 2 ∂μ) - 6 * (∫ x, x ∂μ) ^ 4 := by
  have h1 : Integrable (fun x : ℝ ↦ x) μ := integrable_of_memLp_four hμ
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := integrable_sq_of_memLp_four hμ
  have h3 : Integrable (fun x : ℝ ↦ x ^ 3) μ := integrable_pow_three_of_memLp_four hμ
  have h4 : Integrable (fun x : ℝ ↦ x ^ 4) μ := integrable_pow_four_of_memLp_four hμ
  set m : ℝ := ∫ x, x ∂μ
  have hvar : Var[id; μ] = (∫ x, x ^ 2 ∂μ) - m ^ 2 := by
    simpa [m] using variance_eq_sub (hμ.mono_exponent (by norm_num))
  have hc4 : centralMoment id 4 μ =
      (∫ x, x ^ 4 ∂μ) - 4 * m * (∫ x, x ^ 3 ∂μ) + 6 * m ^ 2 * (∫ x, x ^ 2 ∂μ) - 3 * m ^ 4 := by
    have hc4_def : centralMoment id 4 μ = ∫ x, (x - m) ^ 4 ∂μ := rfl
    have hpt : (fun x : ℝ ↦ (x - m) ^ 4) =
        fun x ↦ (x ^ 4 - 4 * m * x ^ 3) + (6 * m ^ 2 * x ^ 2 - 4 * m ^ 3 * x + m ^ 4) := by
      ext x
      ring
    have hintL : Integrable (fun x : ℝ ↦ x ^ 4 - 4 * m * x ^ 3) μ :=
      h4.sub (h3.const_mul _)
    have hintM : Integrable (fun x : ℝ ↦ 6 * m ^ 2 * x ^ 2 - 4 * m ^ 3 * x) μ :=
      (h2.const_mul _).sub (h1.const_mul _)
    have hintR : Integrable (fun x : ℝ ↦ 6 * m ^ 2 * x ^ 2 - 4 * m ^ 3 * x + m ^ 4) μ :=
      hintM.add (integrable_const _)
    rw [hc4_def, hpt, integral_add hintL hintR, integral_sub h4 (h3.const_mul _),
      integral_add hintM (integrable_const _), integral_sub (h2.const_mul _) (h1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ x, x ^ 4 ∂μ) - 4 * m * (∫ x, x ^ 3 ∂μ) +
      (6 * m ^ 2 * (∫ x, x ^ 2 ∂μ) - 4 * m ^ 3 * m + m ^ 4) = _
    ring
  rw [fourthCumulant_def, hc4, hvar]
  ring

/-- **Characteristic-function fourth cumulant identity**: for every probability measure $\mu$ on
$\mathbb{R}$ with finite fourth moment, the fourth iterated derivative at $0$ of
$t \mapsto \log(\hat{\mu}(t))$ equals $\kappa_4(\mu)$. -/
theorem iteratedDeriv_four_log_charFun_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 4 μ) :
    iteratedDeriv 4 (fun t : ℝ ↦ Complex.log (charFun μ t)) 0 = (fourthCumulant μ : ℂ) := by
  let ψ : ℝ → ℂ := charFun μ
  let g : ℝ → ℂ := fun t ↦ Complex.log (ψ t)
  have hψ : ContDiff ℝ 4 ψ := contDiff_charFun hμ
  have hψ0 : ψ 0 = 1 := by simp [ψ]
  have hslit : ∀ᶠ t : ℝ in 𝓝 0, ψ t ∈ Complex.slitPlane :=
    continuous_charFun.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
  have hdg_eq : deriv g =ᶠ[𝓝 0] fun t ↦ deriv ψ t * (ψ t)⁻¹ := by
    filter_upwards [hslit] with t ht
    have hdψ : HasDerivAt ψ (deriv ψ t) t :=
      ((hψ.of_le (by decide : (1 : WithTop ℕ∞) ≤ 4)).differentiable one_ne_zero t).hasDerivAt
    rw [(hdψ.clog_real ht).deriv, div_eq_mul_inv]
  have hdψ_smooth : ContDiff ℝ 3 (deriv ψ) := by
    have h4 : ContDiff ℝ ((3 : ℕ) + 1) ψ := hψ
    exact (contDiff_succ_iff_deriv.mp h4).2.2
  have hdg_contDiff : ContDiffAt ℝ 3 (deriv g) 0 := by
    have hquot : ContDiffAt ℝ 3 (fun t ↦ deriv ψ t * (ψ t)⁻¹) 0 :=
      hdψ_smooth.contDiffAt.mul ((hψ.contDiffAt.of_le (by decide)).inv (by simp [hψ0]))
    exact hquot.congr_of_eventuallyEq hdg_eq
  have hprod_eq : deriv ψ =ᶠ[𝓝 0] fun t ↦ deriv g t * ψ t := by
    filter_upwards [hslit, hdg_eq] with t ht hdt
    rw [hdt, inv_mul_cancel_right₀ (Complex.slitPlane_ne_zero ht)]
  have hleib (k : ℕ) (hk : k ≤ 3) :
      iteratedDeriv (k + 1) ψ 0 =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℂ) * iteratedDeriv j (deriv g) 0 * iteratedDeriv (k - j) ψ 0 := by
    have hkc : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
    have hkc4 : (k : WithTop ℕ∞) ≤ 4 := by exact_mod_cast (by omega : k ≤ 4)
    rw [iteratedDeriv_succ', hprod_eq.iteratedDeriv_eq k,
      iteratedDeriv_fun_mul (hdg_contDiff.of_le hkc) (hψ.contDiffAt.of_le hkc4)]
  set r₁ : ℝ := ∫ x, x ∂μ
  set r₂ : ℝ := ∫ x, x ^ 2 ∂μ
  set r₃ : ℝ := ∫ x, x ^ 3 ∂μ
  set r₄ : ℝ := ∫ x, x ^ 4 ∂μ
  have hm0 : iteratedDeriv 0 ψ 0 = 1 := by simp [hψ0]
  have hm1 : iteratedDeriv 1 ψ 0 = Complex.I * (r₁ : ℂ) := by
    simpa [ψ, r₁] using iteratedDeriv_charFun_zero (n := 1) (hμ.mono_exponent (by norm_num))
  have hm2 : iteratedDeriv 2 ψ 0 = -(r₂ : ℂ) := by
    have h := iteratedDeriv_charFun_zero (n := 2) (hμ.mono_exponent (by norm_num))
    simpa [ψ, r₂, Complex.I_sq] using h
  have hm3 : iteratedDeriv 3 ψ 0 = -Complex.I * (r₃ : ℂ) := by
    have h := iteratedDeriv_charFun_zero (n := 3) (hμ.mono_exponent (by norm_num))
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      rw [pow_succ, Complex.I_sq]
      ring
    simpa [ψ, r₃, hI3] using h
  have hm4 : iteratedDeriv 4 ψ 0 = (r₄ : ℂ) := by
    have h := iteratedDeriv_charFun_zero (n := 4) hμ
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
      norm_num
    simpa [ψ, r₄, hI4] using h
  have eq0 := hleib 0 (by decide)
  have eq1 := hleib 1 (by decide)
  have eq2 := hleib 2 (by decide)
  have eq3 := hleib 3 (by decide)
  rw [Finset.sum_range_one] at eq0
  rw [Finset.sum_range_succ, Finset.sum_range_one] at eq1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at eq2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at eq3
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, Nat.choose_self, tsub_self,
    show (Nat.choose 2 1 : ℂ) = 2 by norm_num, show (Nat.choose 3 1 : ℂ) = 3 by norm_num,
    show (Nat.choose 3 2 : ℂ) = 3 by norm_num, show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl,
    hm0, hm1, hm2, hm3, hm4, one_mul, mul_one] at eq0 eq1 eq2 eq3
  have hd0 : iteratedDeriv 0 (deriv g) 0 = Complex.I * (r₁ : ℂ) := eq0.symm
  have hd1 : iteratedDeriv 1 (deriv g) 0 = -(r₂ : ℂ) + (r₁ : ℂ) ^ 2 := by
    rw [hd0] at eq1
    have hsq : (Complex.I * (r₁ : ℂ)) * (Complex.I * (r₁ : ℂ)) = -(r₁ : ℂ) ^ 2 := by
      calc (Complex.I * (r₁ : ℂ)) * (Complex.I * (r₁ : ℂ))
        _ = Complex.I ^ 2 * (r₁ : ℂ) ^ 2 := by ring
        _ = -(r₁ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    rw [hsq] at eq1
    linear_combination -eq1
  have hd2 : iteratedDeriv 2 (deriv g) 0 =
      Complex.I * (-(r₃ : ℂ) + 3 * (r₁ : ℂ) * (r₂ : ℂ) - 2 * (r₁ : ℂ) ^ 3) := by
    rw [hd0, hd1] at eq2
    linear_combination -eq2
  have hd3 : iteratedDeriv 3 (deriv g) 0 =
      (r₄ : ℂ) - 4 * (r₁ : ℂ) * (r₃ : ℂ) - 3 * (r₂ : ℂ) ^ 2 +
        12 * (r₁ : ℂ) ^ 2 * (r₂ : ℂ) - 6 * (r₁ : ℂ) ^ 4 := by
    have hrhs : iteratedDeriv 0 (deriv g) 0 * (-Complex.I * (r₃ : ℂ)) +
        3 * iteratedDeriv 1 (deriv g) 0 * -(r₂ : ℂ) +
        3 * iteratedDeriv 2 (deriv g) 0 * (Complex.I * (r₁ : ℂ)) =
        4 * (r₁ : ℂ) * (r₃ : ℂ) + 3 * (r₂ : ℂ) ^ 2 -
          12 * (r₁ : ℂ) ^ 2 * (r₂ : ℂ) + 6 * (r₁ : ℂ) ^ 4 := by
      rw [hd0, hd1, hd2]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hrhs] at eq3
    linear_combination -eq3
  change iteratedDeriv 4 g 0 = (fourthCumulant μ : ℂ)
  rw [iteratedDeriv_succ', hd3, fourthCumulant_eq_raw_moments hμ]
  dsimp [r₁, r₂, r₃, r₄]
  push_cast
  ring

/-! ### Convolution additivity of moments, variance, and fourth cumulants in $L^4$ -/

/-- Additive convolution of two $L^4$ probability measures on $\mathbb{R}$ remains in $L^4$. -/
theorem memLp_four_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 4 μ) (hν : MemLp id 4 ν) :
    MemLp id 4 (μ ∗ ν) := by
  rw [Measure.conv, memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable]
  exact (hμ.comp_fst ν).add (hν.comp_snd μ)

/-- Expectation is additive under convolution of integrable probability measures on
$\mathbb{R}$. -/
theorem integral_id_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    ∫ x, x ∂(μ ∗ ν) = (∫ x, x ∂μ) + (∫ x, x ∂ν) := by
  rw [Measure.conv,
    integral_map measurable_add.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) _)]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1) (μ.prod ν) := hμ.comp_fst ν
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2) (μ.prod ν) := hν.comp_snd μ
  rw [integral_add h1 h2, integral_fun_fst (fun x : ℝ ↦ x), integral_fun_snd (fun y : ℝ ↦ y),
    probReal_univ, probReal_univ, one_smul, one_smul]

/-- Variance is additive under convolution of $L^2$ probability measures on $\mathbb{R}$. -/
theorem variance_id_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    Var[id; μ ∗ ν] = Var[id; μ] + Var[id; ν] := by
  have hconv_lp : MemLp id 2 (μ ∗ ν) := by
    rw [Measure.conv, memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable]
    exact (hμ.comp_fst ν).add (hν.comp_snd μ)
  have h1μ : Integrable id μ := hμ.integrable one_le_two
  have h1ν : Integrable id ν := hν.integrable one_le_two
  have h2μ : Integrable (fun x : ℝ ↦ x ^ 2) μ := hμ.integrable_sq
  have h2ν : Integrable (fun y : ℝ ↦ y ^ 2) ν := hν.integrable_sq
  have hm : (μ ∗ ν)[id] = μ[id] + ν[id] := integral_id_conv h1μ h1ν
  have hsq : ∫ z, z ^ 2 ∂(μ ∗ ν) =
      (∫ x, x ^ 2 ∂μ) + 2 * (μ[id] * ν[id]) + (∫ y, y ^ 2 ∂ν) := by
    rw [Measure.conv,
      integral_map measurable_add.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun z : ℝ ↦ z ^ 2) _)]
    have i20 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (μ.prod ν) := h2μ.comp_fst ν
    have i11 : Integrable (fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2)) (μ.prod ν) :=
      (h1μ.smul_prod h1ν).const_mul 2
    have i20_11 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 + 2 * (p.1 * p.2)) (μ.prod ν) :=
      i20.add i11
    have i02 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (μ.prod ν) := h2ν.comp_snd μ
    have hpt : (fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ 2) =
        fun p : ℝ × ℝ ↦ (p.1 ^ 2 + 2 * (p.1 * p.2)) + p.2 ^ 2 := by
      ext p
      ring
    rw [hpt, integral_add i20_11 i02, integral_add i20 i11, integral_const_mul,
      integral_prod_mul (L := ℝ) (fun x : ℝ ↦ x) (fun y : ℝ ↦ y),
      integral_fun_fst (fun x : ℝ ↦ x ^ 2), integral_fun_snd (fun y : ℝ ↦ y ^ 2),
      probReal_univ, probReal_univ, one_smul, one_smul]
    rfl
  rw [variance_eq_sub hconv_lp, variance_eq_sub hμ, variance_eq_sub hν, hm]
  change (∫ z, z ^ 2 ∂(μ ∗ ν)) - (μ[id] + ν[id]) ^ 2 =
    ((∫ x, x ^ 2 ∂μ) - μ[id] ^ 2) + ((∫ y, y ^ 2 ∂ν) - ν[id] ^ 2)
  rw [hsq]
  ring

/-- **Additivity of the fourth cumulant under convolution**: for any two $L^4$ probability measures
$\mu, \nu$ on $\mathbb{R}$, $\kappa_4(\mu \ast \nu) = \kappa_4(\mu) + \kappa_4(\nu)$. -/
theorem fourthCumulant_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 4 μ) (hν : MemLp id 4 ν) :
    fourthCumulant (μ ∗ ν) = fourthCumulant μ + fourthCumulant ν := by
  set mμ : ℝ := μ[id]
  set mν : ℝ := ν[id]
  have hμ1_int : Integrable (fun x : ℝ ↦ x) μ := integrable_of_memLp_four hμ
  have hν1_int : Integrable (fun y : ℝ ↦ y) ν := integrable_of_memLp_four hν
  have hm_conv : (μ ∗ ν)[id] = mμ + mν :=
    integral_id_conv (integrable_of_memLp_four hμ) (integrable_of_memLp_four hν)
  let X : ℝ → ℝ := fun x ↦ x - mμ
  let Y : ℝ → ℝ := fun y ↦ y - mν
  have hX_lp : MemLp X 4 μ := hμ.sub (memLp_const mμ)
  have hY_lp : MemLp Y 4 ν := hν.sub (memLp_const mν)
  have hX1 : ∫ x, X x ∂μ = 0 := by
    dsimp [X]
    rw [integral_sub hμ1_int (integrable_const mμ), integral_const, probReal_univ, one_smul]
    exact sub_self mμ
  have hY1 : ∫ y, Y y ∂ν = 0 := by
    dsimp [Y]
    rw [integral_sub hν1_int (integrable_const mν), integral_const, probReal_univ, one_smul]
    exact sub_self mν
  have i40 : Integrable (fun p : ℝ × ℝ ↦ X p.1 ^ 4) (μ.prod ν) :=
    integrable_pow_four_of_memLp_four (hX_lp.comp_fst ν)
  have i04 : Integrable (fun p : ℝ × ℝ ↦ Y p.2 ^ 4) (μ.prod ν) :=
    integrable_pow_four_of_memLp_four (hY_lp.comp_snd μ)
  have i31 : Integrable (fun p : ℝ × ℝ ↦ 4 * (X p.1 ^ 3 * Y p.2)) (μ.prod ν) :=
    ((integrable_pow_three_of_memLp_four hX_lp).smul_prod
      (integrable_of_memLp_four hY_lp)).const_mul 4
  have i22 : Integrable (fun p : ℝ × ℝ ↦ 6 * (X p.1 ^ 2 * Y p.2 ^ 2)) (μ.prod ν) :=
    ((integrable_sq_of_memLp_four hX_lp).smul_prod (integrable_sq_of_memLp_four hY_lp)).const_mul 6
  have i13 : Integrable (fun p : ℝ × ℝ ↦ 4 * (X p.1 * Y p.2 ^ 3)) (μ.prod ν) :=
    ((integrable_of_memLp_four hX_lp).smul_prod
      (integrable_pow_three_of_memLp_four hY_lp)).const_mul 4
  have i_a : Integrable (fun p : ℝ × ℝ ↦ X p.1 ^ 4 + 4 * (X p.1 ^ 3 * Y p.2)) (μ.prod ν) :=
    i40.add i31
  have i_b : Integrable (fun p : ℝ × ℝ ↦
      6 * (X p.1 ^ 2 * Y p.2 ^ 2) + 4 * (X p.1 * Y p.2 ^ 3)) (μ.prod ν) :=
    i22.add i13
  have i_ab : Integrable (fun p : ℝ × ℝ ↦
      (X p.1 ^ 4 + 4 * (X p.1 ^ 3 * Y p.2)) +
        (6 * (X p.1 ^ 2 * Y p.2 ^ 2) + 4 * (X p.1 * Y p.2 ^ 3))) (μ.prod ν) :=
    i_a.add i_b
  have hc4 : centralMoment id 4 (μ ∗ ν) =
      centralMoment id 4 μ + 6 * Var[id; μ] * Var[id; ν] + centralMoment id 4 ν := by
    have hc4_lhs : centralMoment id 4 (μ ∗ ν) = ∫ z, (z - (mμ + mν)) ^ 4 ∂(μ ∗ ν) := by
      simp only [centralMoment, hm_conv]
      rfl
    rw [hc4_lhs, Measure.conv,
      integral_map measurable_add.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun z : ℝ ↦ (z - (mμ + mν)) ^ 4) _)]
    have hpt : (fun p : ℝ × ℝ ↦ (p.1 + p.2 - (mμ + mν)) ^ 4) =
        fun p : ℝ × ℝ ↦ ((X p.1 ^ 4 + 4 * (X p.1 ^ 3 * Y p.2)) +
          (6 * (X p.1 ^ 2 * Y p.2 ^ 2) + 4 * (X p.1 * Y p.2 ^ 3))) + Y p.2 ^ 4 := by
      ext p
      dsimp [X, Y]
      ring
    have hcmμ : ∫ x, X x ^ 4 ∂μ = centralMoment id 4 μ := rfl
    have hcmν : ∫ y, Y y ^ 4 ∂ν = centralMoment id 4 ν := rfl
    have hvμ : ∫ x, X x ^ 2 ∂μ = Var[id; μ] := (variance_eq_integral aemeasurable_id).symm
    have hvν : ∫ y, Y y ^ 2 ∂ν = Var[id; ν] := (variance_eq_integral aemeasurable_id).symm
    rw [hpt, integral_add i_ab i04, integral_add i_a i_b, integral_add i40 i31,
      integral_add i22 i13, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_prod_mul (L := ℝ) (fun x ↦ X x ^ 3) Y,
      integral_prod_mul (L := ℝ) (fun x ↦ X x ^ 2) (fun y ↦ Y y ^ 2),
      integral_prod_mul (L := ℝ) X (fun y ↦ Y y ^ 3), hX1, hY1,
      integral_fun_fst (fun x ↦ X x ^ 4), integral_fun_snd (fun y ↦ Y y ^ 4),
      probReal_univ, probReal_univ, one_smul, one_smul, hcmμ, hcmν, hvμ, hvν]
    ring
  have hvar : Var[id; μ ∗ ν] = Var[id; μ] + Var[id; ν] :=
    variance_id_conv (hμ.mono_exponent (by norm_num)) (hν.mono_exponent (by norm_num))
  rw [fourthCumulant_def, fourthCumulant_def, fourthCumulant_def, hc4, hvar]
  ring

private lemma integrable_id_convolutionPower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable id ν) (n : ℕ) :
    Integrable id (ν.convolutionPower n) := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero]
    exact integrable_dirac (by simp)
  | succ n ih =>
    rw [Measure.convolutionPower_succ, Measure.conv,
      integrable_map_measure aestronglyMeasurable_id measurable_add.aemeasurable]
    exact (ih.comp_fst ν).add (hν.comp_snd _)

private lemma memLp_two_convolutionPower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (n : ℕ) :
    MemLp id 2 (ν.convolutionPower n) := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    exact integrable_dirac (by simp)
  | succ n ih =>
    rw [Measure.convolutionPower_succ, Measure.conv,
      memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable]
    exact (ih.comp_fst ν).add (hν.comp_snd _)

/-- Every convolution power $\nu^{\ast n}$ of an $L^4$ probability measure $\nu$ on $\mathbb{R}$
belongs to $L^4$. -/
theorem memLp_four_convolutionPower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 4 ν) (n : ℕ) :
    MemLp id 4 (ν.convolutionPower n) := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, memLp_id_four_iff_integrable_pow_four]
    exact integrable_dirac (by simp)
  | succ n ih =>
    rw [Measure.convolutionPower_succ]
    exact memLp_four_conv ih hν

/-- Expectation scales linearly with $n$ across convolution powers $\nu^{\ast n}$. -/
theorem integral_id_convolutionPower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable id ν) (n : ℕ) :
    ∫ x, x ∂(ν.convolutionPower n) = n * ∫ x, x ∂ν := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ,
      integral_id_conv (integrable_id_convolutionPower hν n) hν, ih]
    push_cast
    ring

/-- Variance scales linearly with $n$ across convolution powers $\nu^{\ast n}$ of an $L^2$
probability measure. -/
theorem variance_id_convolutionPower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (n : ℕ) :
    Var[id; ν.convolutionPower n] = n * Var[id; ν] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ,
      variance_id_conv (memLp_two_convolutionPower hν n) hν, ih]
    push_cast
    ring

/-- **Linear scaling of the fourth cumulant under convolution powers**: for an $L^4$ probability
measure $\nu$ on $\mathbb{R}$ and $n \in \mathbb{N}$,
$\kappa_4(\nu^{\ast n}) = n\,\kappa_4(\nu)$. -/
theorem fourthCumulant_convolutionPower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 4 ν) (n : ℕ) :
    fourthCumulant (ν.convolutionPower n) = n * fourthCumulant ν := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ, fourthCumulant_conv (memLp_four_convolutionPower hν n) hν,
      ih]
    push_cast
    ring

/-! ### Fourth moment of pairwise differences of i.i.d. $L^4$ variables -/

private lemma map_sub_prod_eq_conv_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2) = μ ∗ μ.map Neg.neg := by
  have hcomp : (fun p : ℝ × ℝ ↦ p.1 - p.2) =
      (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map id Neg.neg := by
    ext p
    simp [sub_eq_add_neg]
  calc (μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2)
    _ = ((μ.prod μ).map (Prod.map id Neg.neg)).map (fun q : ℝ × ℝ ↦ q.1 + q.2) := by
      rw [Measure.map_map measurable_add (measurable_id.prodMap measurable_neg), hcomp]
    _ = ((μ.map id).prod (μ.map Neg.neg)).map (fun q : ℝ × ℝ ↦ q.1 + q.2) := by
      rw [Measure.map_prod_map μ μ measurable_id measurable_neg]
    _ = μ ∗ μ.map Neg.neg := by
      rw [Measure.map_id, Measure.conv]

/-- For any $L^2$ probability measure $\mu$ on $\mathbb{R}$, the expected squared difference under
$\mu \otimes \mu$ equals $2\,\mathrm{Var}_\mu(\mathrm{id})$. -/
theorem integral_prod_sub_sq_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(μ.prod μ) = 2 * Var[id; μ] := by
  let η : Measure ℝ := μ ∗ μ.map Neg.neg
  have hneg_prob : IsProbabilityMeasure (μ.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hneg_lp : MemLp id 2 (μ.map Neg.neg) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id measurable_neg.aemeasurable]
    exact hμ.neg
  have hη_mean : ∫ z, z ∂η = 0 := by
    rw [integral_id_conv (hμ.integrable one_le_two) (hneg_lp.integrable one_le_two),
      integral_map measurable_neg.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun z : ℝ ↦ z) _),
      integral_neg, add_neg_cancel]
  have hη_var : Var[id; η] = 2 * Var[id; μ] := by
    rw [variance_id_conv hμ hneg_lp, variance_id_map measurable_neg.aemeasurable,
      show Var[Neg.neg; μ] = Var[id; μ] from variance_fun_neg, two_mul]
  have hmap : ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(μ.prod μ) = ∫ z, z ^ 2 ∂η := by
    have heq := map_sub_prod_eq_conv_map_neg μ
    dsimp only [η]
    rw [← heq,
      integral_map (φ := fun p : ℝ × ℝ ↦ p.1 - p.2) (f := fun z : ℝ ↦ z ^ 2)
        (by fun_prop) (by fun_prop)]
  have hη_sq : ∫ z, z ^ 2 ∂η = Var[id; η] := by
    simpa using (variance_of_integral_eq_zero aemeasurable_id (by simpa using hη_mean)).symm
  rw [hmap, hη_sq, hη_var]

/-- **Product-measure fourth-moment cumulant identity**: for any $L^4$ probability measure $\mu$ on
$\mathbb{R}$,
$\int_{\mathbb{R} \times \mathbb{R}} (x - y)^4\,d(\mu \otimes \mu)(x, y)
= 12\,\mathrm{Var}_\mu(\mathrm{id})^2 + 2\,\kappa_4(\mu)$. -/
theorem integral_prod_sub_pow_four_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 4 μ) :
    ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 4 ∂(μ.prod μ) =
      12 * Var[id; μ] ^ 2 + 2 * fourthCumulant μ := by
  let η : Measure ℝ := μ ∗ μ.map Neg.neg
  have hneg_prob : IsProbabilityMeasure (μ.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hneg_lp : MemLp id 4 (μ.map Neg.neg) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id measurable_neg.aemeasurable]
    exact hμ.neg
  have hη_mean : ∫ z, z ∂η = 0 := by
    rw [integral_id_conv (integrable_of_memLp_four hμ) (integrable_of_memLp_four hneg_lp),
      integral_map measurable_neg.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun z : ℝ ↦ z) _),
      integral_neg, add_neg_cancel]
  have hη_var : Var[id; η] = 2 * Var[id; μ] := by
    rw [variance_id_conv (hμ.mono_exponent (by norm_num)) (hneg_lp.mono_exponent (by norm_num)),
      variance_id_map measurable_neg.aemeasurable,
      show Var[Neg.neg; μ] = Var[id; μ] from variance_fun_neg, two_mul]
  have hη_k4 : fourthCumulant η = 2 * fourthCumulant μ := by
    rw [fourthCumulant_conv hμ hneg_lp, fourthCumulant_map_neg, two_mul]
  have hmap : ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 4 ∂(μ.prod μ) = ∫ z, z ^ 4 ∂η := by
    have heq := map_sub_prod_eq_conv_map_neg μ
    dsimp only [η]
    rw [← heq,
      integral_map (φ := fun p : ℝ × ℝ ↦ p.1 - p.2) (f := fun z : ℝ ↦ z ^ 4)
        (by fun_prop) (by fun_prop)]
  have hη_eq := fourthCumulant_of_integral_eq_zero hη_mean
  have hη_sq : ∫ z, z ^ 2 ∂η = Var[id; η] := by
    simpa using (variance_of_integral_eq_zero aemeasurable_id (by simpa using hη_mean)).symm
  rw [hmap]
  linarith [
    show (2 * Var[id; μ]) ^ 2 = 4 * Var[id; μ] ^ 2 by ring,
    show Var[id; η] ^ 2 = (2 * Var[id; μ]) ^ 2 by rw [hη_var],
    show (∫ z, z ^ 2 ∂η) ^ 2 = Var[id; η] ^ 2 by rw [hη_sq]]

/-- If $Y_1, Y_2$ have $L^4$ law $\mu$ on a probability space $(\Omega, P)$, then $(Y_1 - Y_2)^4$
is $P$-integrable. -/
theorem integrable_sub_pow_four_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} (hμ : MemLp id 4 μ)
    {Y₁ Y₂ : Ω → ℝ} (hY₁ : HasLaw Y₁ μ P) (hY₂ : HasLaw Y₂ μ P) :
    Integrable (fun ω ↦ (Y₁ ω - Y₂ ω) ^ 4) P :=
  integrable_pow_four_of_memLp_four ((hY₁.memLp hμ).sub (hY₂.memLp hμ))

/-- **Fourth moment of the difference of i.i.d. $L^4$ random variables**: if $Y_1$ and $Y_2$ are
independent random variables on $(\Omega, P)$ with common $L^4$ probability law $\mu$, then
$\mathbb{E}[(Y_1 - Y_2)^4] = 12\,\mathrm{Var}_\mu(\mathrm{id})^2 + 2\,\kappa_4(\mu)$. -/
theorem integral_sub_pow_four_eq_var_add_fourthCumulant {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 4 μ) {Y₁ Y₂ : Ω → ℝ} (h_indep : Y₁ ⟂ᵢ[P] Y₂)
    (hY₁ : HasLaw Y₁ μ P) (hY₂ : HasLaw Y₂ μ P) :
    ∫ ω, (Y₁ ω - Y₂ ω) ^ 4 ∂P = 12 * Var[id; μ] ^ 2 + 2 * fourthCumulant μ := by
  have hpair : HasLaw (fun ω ↦ (Y₁ ω, Y₂ ω)) (μ.prod μ) P :=
    (indepFun_iff_hasLaw_prodMk_prod hY₁ hY₂).mp h_indep
  have hcomp := hpair.integral_comp (f := fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 4) (by fun_prop)
  simpa only [Function.comp_def, integral_prod_sub_pow_four_eq hμ] using hcomp

/-- Convenience wrapper for `integral_sub_pow_four_eq_var_add_fourthCumulant` assuming Bochner
integrability $\int x^4\,d\mu < \infty$ directly, yielding both $P$-integrability of
$(Y_1 - Y_2)^4$ and the variance–cumulant identity. -/
theorem integral_sub_pow_four_eq_var_add_fourthCumulant_of_integrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable (fun x : ℝ ↦ x ^ 4) μ)
    {Y₁ Y₂ : Ω → ℝ} (h_indep : Y₁ ⟂ᵢ[P] Y₂) (hY₁ : HasLaw Y₁ μ P) (hY₂ : HasLaw Y₂ μ P) :
    Integrable (fun ω ↦ (Y₁ ω - Y₂ ω) ^ 4) P ∧
      ∫ ω, (Y₁ ω - Y₂ ω) ^ 4 ∂P = 12 * Var[id; μ] ^ 2 + 2 * fourthCumulant μ := by
  have hlp : MemLp id 4 μ := (memLp_id_four_iff_integrable_pow_four μ).mpr hμ
  exact ⟨integrable_sub_pow_four_of_hasLaw hlp hY₁ hY₂,
    integral_sub_pow_four_eq_var_add_fourthCumulant hlp h_indep hY₁ hY₂⟩

/-! ### Fourth-moment inheritance by positive convolution roots -/

private lemma sub_pow_four_le_eight_mul_add_pow_four (s b M : ℝ) (hb : b ∈ Set.Icc (-M) M) :
    (s - b) ^ 4 ≤ 8 * (s ^ 4 + M ^ 4) := by
  have hb2 : b ^ 2 ≤ M ^ 2 := by
    nlinarith [hb.1, hb.2]
  have hb4 : b ^ 4 ≤ M ^ 4 := by
    have h0 : 0 ≤ b ^ 2 := sq_nonneg b
    nlinarith [sq_nonneg (M ^ 2 - b ^ 2)]
  have hsb2 : (s - b) ^ 2 ≤ 2 * (s ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (s + b)]
  have hsb4 : (s - b) ^ 4 ≤ 4 * (s ^ 2 + b ^ 2) ^ 2 := by
    have hnn : 0 ≤ (s - b) ^ 2 := sq_nonneg (s - b)
    nlinarith [mul_self_le_mul_self hnn hsb2]
  have hsum4 : (s ^ 2 + b ^ 2) ^ 2 ≤ 2 * (s ^ 4 + b ^ 4) := by
    nlinarith [sq_nonneg (s ^ 2 - b ^ 2)]
  linarith

/-- **Inheritance of finite fourth moments by convolution roots**: if $\nu$ is a probability measure
on $\mathbb{R}$, $0 < n$, and the convolution power $\nu^{\ast n}$ has finite fourth moment, then
$\nu$ itself has finite fourth moment. -/
theorem memLp_four_of_convolutionPower {ν : Measure ℝ} [IsProbabilityMeasure ν] {n : ℕ}
    (hn : 0 < n) (hpow : MemLp id 4 (ν.convolutionPower n)) :
    MemLp id 4 ν := by
  rw [memLp_id_four_iff_integrable_pow_four] at hpow ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Measure.convolutionPower_succ'] at hpow
  let μ : Measure ℝ := ν.convolutionPower k
  have hmono : Monotone (fun m : ℕ ↦ Set.Icc (-(m : ℝ)) (m : ℝ)) := by
    intro a b hab x hx
    have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hunion : (⋃ m : ℕ, Set.Icc (-(m : ℝ)) (m : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
    obtain ⟨m, hm⟩ := exists_nat_ge |x|
    exact ⟨m, (abs_le.mp hm).1, (abs_le.mp hm).2⟩
  have htend : Tendsto (fun m : ℕ ↦ μ (Set.Icc (-(m : ℝ)) (m : ℝ))) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rwa [hunion, measure_univ] at h
  have hgt : ∀ᶠ m : ℕ in atTop, (1 / 2 : ℝ≥0∞) < μ (Set.Icc (-(m : ℝ)) (m : ℝ)) :=
    htend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))
  obtain ⟨m, hm⟩ := hgt.exists
  let M : ℝ := (m : ℝ)
  let B : Set ℝ := Set.Icc (-M) M
  have hB_meas : MeasurableSet B := measurableSet_Icc
  have hB_half : (1 / 2 : ℝ≥0∞) ≤ μ B := hm.le
  have hdom_conv : Integrable (fun z : ℝ ↦ 8 * (z ^ 4 + M ^ 4)) (ν ∗ μ) :=
    (hpow.add (integrable_const (M ^ 4))).const_mul 8
  have hdom_prod : Integrable (fun p : ℝ × ℝ ↦ 8 * ((p.1 + p.2) ^ 4 + M ^ 4)) (ν.prod μ) :=
    (integrable_map_measure (by fun_prop) measurable_add.aemeasurable).mp hdom_conv
  have hdom_lt_top :
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (8 * ((p.1 + p.2) ^ 4 + M ^ 4)) ∂(ν.prod μ)) < ⊤ := by
    have hfin := hdom_prod.hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    refine lt_of_le_of_lt (lintegral_mono fun p ↦ ?_) hfin
    rw [Real.eNorm_of_nonneg (by positivity)]
  have htonelli :
      (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂ν) * μ B =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (p.1 ^ 4) * B.indicator 1 p.2 ∂(ν.prod μ) := by
    have hf : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ 4) * B.indicator 1 p.2) :=
      (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const 4)).mul
        ((measurable_one.indicator hB_meas).comp measurable_snd)
    rw [lintegral_prod _ hf.aemeasurable]
    simp_rw [lintegral_const_mul _ (measurable_one.indicator hB_meas),
      lintegral_indicator_one hB_meas]
    rw [lintegral_mul_const (μ B) (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ 4)) (by fun_prop)]
  have hpt : ∀ p : ℝ × ℝ,
      ENNReal.ofReal (p.1 ^ 4) * B.indicator 1 p.2 ≤
        ENNReal.ofReal (8 * ((p.1 + p.2) ^ 4 + M ^ 4)) := by
    intro p
    by_cases hp : p.2 ∈ B
    · rw [Set.indicator_of_mem hp, Pi.one_apply, mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub := sub_pow_four_le_eight_mul_add_pow_four (p.1 + p.2) p.2 M hp
      simpa only [add_sub_cancel_right] using hsub
    · rw [Set.indicator_of_notMem hp, mul_zero]
      exact bot_le
  have hprod_lt : (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂ν) * (1 / 2 : ℝ≥0∞) < ⊤ := by
    calc (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂ν) * (1 / 2 : ℝ≥0∞)
      _ ≤ (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂ν) * μ B := mul_le_mul_right hB_half _
      _ = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (p.1 ^ 4) * B.indicator 1 p.2 ∂(ν.prod μ) := htonelli
      _ ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (8 * ((p.1 + p.2) ^ 4 + M ^ 4)) ∂(ν.prod μ) :=
        lintegral_mono hpt
      _ < ⊤ := hdom_lt_top
  have hnu_lt : (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂ν) < ⊤ := by
    by_contra htop
    rw [top_unique (not_lt.mp htop), ENNReal.top_mul (by norm_num)] at hprod_lt
    exact lt_irrefl _ hprod_lt
  refine ⟨by fun_prop, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hnu_lt
  rw [Real.eNorm_of_nonneg (by positivity)]

/-! ### Non-negativity and Gaussian rigidity of infinitely divisible $L^4$ laws -/

/-- **Fourth-cumulant non-negativity for infinitely divisible laws**: every infinitely divisible
probability measure $\mu$ on $\mathbb{R}$ with finite fourth moment satisfies
$0 \le \kappa_4(\mu)$. -/
theorem fourthCumulant_nonneg_of_isInfinitelyDivisible {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) (hL4 : MemLp id 4 μ) :
    0 ≤ fourthCumulant μ := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hbound : ∀ n : ℕ, -(3 * Var[id; μ] ^ 2 / (n + 1 : ℝ)) ≤ fourthCumulant μ := by
    intro n
    have hn : 0 < n + 1 := Nat.succ_pos n
    have hnr : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    obtain ⟨ν, hν_prob, hν_pow⟩ := hμ.exists_convolutionPower hn
    have hν4 : MemLp id 4 ν := memLp_four_of_convolutionPower hn (hν_pow ▸ hL4)
    have hvar : Var[id; μ] = (n + 1 : ℝ) * Var[id; ν] := by
      rw [← hν_pow, variance_id_convolutionPower (hν4.mono_exponent (by norm_num)) (n + 1)]
      push_cast
      rfl
    have hk4 : fourthCumulant μ = (n + 1 : ℝ) * fourthCumulant ν := by
      rw [← hν_pow, fourthCumulant_convolutionPower hν4 (n + 1)]
      push_cast
      rfl
    have hc4_nn : 0 ≤ centralMoment id 4 ν := by
      refine integral_nonneg fun x ↦ ?_
      simp only [Pi.pow_apply, Pi.sub_apply, id_eq]
      positivity
    have hvar_div : Var[id; ν] = Var[id; μ] / (n + 1 : ℝ) := by
      rw [hvar, mul_div_cancel_left₀ _ hnr.ne']
    rw [hk4, fourthCumulant_def, hvar_div]
    have halg : (n + 1 : ℝ) * (centralMoment id 4 ν - 3 * (Var[id; μ] / (n + 1 : ℝ)) ^ 2) =
        (n + 1 : ℝ) * centralMoment id 4 ν - 3 * Var[id; μ] ^ 2 / (n + 1 : ℝ) := by
      field_simp [hnr.ne']
    rw [halg]
    have hprod_nn : 0 ≤ (n + 1 : ℝ) * centralMoment id 4 ν := mul_nonneg hnr.le hc4_nn
    linarith
  have htend : Tendsto (fun n : ℕ ↦ -(3 * Var[id; μ] ^ 2 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ 3 * Var[id; μ] ^ 2 / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using hdiv.neg
  exact le_of_tendsto' htend hbound

private lemma abs_cos_sub_quad_le_cube (u : ℝ) :
    |Real.cos u - (1 - u ^ 2 / 2)| ≤ |u| ^ 3 / 2 := by
  have hge : 0 ≤ Real.cos u - (1 - u ^ 2 / 2) :=
    sub_nonneg.mpr Real.one_sub_sq_div_two_le_cos
  rw [abs_of_nonneg hge]
  by_cases hu : |u| ≤ 1
  · let v : ℝ := |u| / 2
    have hv_nn : 0 ≤ v := by positivity
    have hv_le : v ≤ 1 / 2 := by dsimp [v]; linarith
    have hcos : Real.cos u = 1 - 2 * Real.sin v ^ 2 := by
      have habs : Real.cos u = Real.cos (2 * v) := by
        rw [← Real.cos_abs u]
        dsimp [v]
        ring_nf
      rw [habs, Real.cos_two_mul, Real.cos_sq']
      ring
    have hu2 : u ^ 2 = 4 * v ^ 2 := by
      have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      rw [hsq]
      dsimp [v]
      ring
    have hdiff : Real.cos u - (1 - u ^ 2 / 2) = 2 * (v - Real.sin v) * (v + Real.sin v) := by
      rw [hcos, hu2]
      ring
    have h1_nn : 0 ≤ v - Real.sin v := sub_nonneg.mpr (Real.sin_le hv_nn)
    have h1_ub : v - Real.sin v ≤ v ^ 3 / 6 := by linarith [Real.sin_ge_sub_cube hv_nn]
    have h2_nn : 0 ≤ v + Real.sin v := by
      have hsin_ge : -v ≤ Real.sin v := by
        have habs_sin := Real.abs_sin_le_abs (x := v)
        rw [abs_of_nonneg hv_nn] at habs_sin
        exact (abs_le.mp habs_sin).1
      linarith
    have h2_ub : v + Real.sin v ≤ 1 := by linarith [Real.sin_le hv_nn]
    have hprod : 2 * (v - Real.sin v) * (v + Real.sin v) ≤ 2 * (v ^ 3 / 6) * 1 := by
      nlinarith
    have hv3 : 2 * (v ^ 3 / 6) * 1 ≤ |u| ^ 3 / 2 := by
      dsimp [v]
      have hnn3 : 0 ≤ |u| ^ 3 := by positivity
      linarith
    linarith
  · push Not at hu
    have hcos_le : Real.cos u ≤ 1 := Real.cos_le_one u
    have hu_sq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    have hpow : |u| ^ 2 ≤ |u| ^ 3 := by
      have hpos : 0 ≤ |u| ^ 2 := sq_nonneg |u|
      nlinarith
    linarith

private lemma norm_exp_mul_I_sub_quad_le_cube (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - ((u ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      |u| ^ 3 := by
  have hsplit :
      Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - ((u ^ 2 / 2 : ℝ) : ℂ)) =
        ((Real.cos u - (1 - u ^ 2 / 2) : ℝ) : ℂ) +
          ((Real.sin u - u : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I]
    push_cast
    ring
  rw [hsplit]
  calc ‖((Real.cos u - (1 - u ^ 2 / 2) : ℝ) : ℂ) + ((Real.sin u - u : ℝ) : ℂ) * Complex.I‖
    _ ≤ ‖((Real.cos u - (1 - u ^ 2 / 2) : ℝ) : ℂ)‖ +
          ‖((Real.sin u - u : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |Real.cos u - (1 - u ^ 2 / 2)| + |Real.sin u - u| := by
      rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |u| ^ 3 / 2 + |u| ^ 3 / 6 := by
      have hsin : |Real.sin u - u| ≤ |u| ^ 3 / 6 := by
        rw [abs_sub_comm]
        exact Real.abs_sub_sin_le u
      exact add_le_add (abs_cos_sub_quad_le_cube u) hsin
    _ ≤ |u| ^ 3 := by
      have hnn : 0 ≤ |u| ^ 3 := by positivity
      linarith

private lemma norm_charFun_sub_quad_le_of_centered {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : MemLp id 4 ρ) (hmean : ∫ x, x ∂ρ = 0) (t : ℝ) :
    ‖charFun ρ t - (1 - (((∫ x, x ^ 2 ∂ρ) * t ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      |t| ^ 3 * ∫ x, |x| ^ 3 ∂ρ := by
  have h1 : Integrable (fun x : ℝ ↦ x) ρ := integrable_of_memLp_four hρ
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) ρ := integrable_sq_of_memLp_four hρ
  have h3_abs : Integrable (fun x : ℝ ↦ |x| ^ 3) ρ := by
    have hlp3 : MemLp id 3 ρ := hρ.mono_exponent (by norm_num)
    simpa [Real.norm_eq_abs] using hlp3.integrable_norm_pow (by positivity)
  let sqReal : ℝ → ℝ := fun x ↦ x ^ 2
  let q : ℝ → ℂ := fun x ↦
    1 + ((t * x : ℝ) : ℂ) * Complex.I - ((((t * x) ^ 2 / 2 : ℝ)) : ℂ)
  have hq_eq : q = fun x : ℝ ↦
      (1 : ℂ) + ((t : ℂ) * Complex.I) * (x : ℂ) -
        (((t ^ 2 / 2 : ℝ) : ℂ)) * ((sqReal x : ℝ) : ℂ) := by
    ext x
    dsimp [q, sqReal]
    push_cast
    ring
  have h1c : Integrable (fun x : ℝ ↦ (x : ℂ)) ρ := Complex.ofRealCLM.integrable_comp h1
  have h2c : Integrable (fun x : ℝ ↦ ((sqReal x : ℝ) : ℂ)) ρ :=
    Complex.ofRealCLM.integrable_comp h2
  have hlin_int : Integrable (fun x : ℝ ↦ (1 : ℂ) + ((t : ℂ) * Complex.I) * (x : ℂ)) ρ :=
    (integrable_const (1 : ℂ)).add (h1c.const_mul _)
  have hquad_int : Integrable (fun x : ℝ ↦ (((t ^ 2 / 2 : ℝ) : ℂ)) * ((sqReal x : ℝ) : ℂ)) ρ :=
    h2c.const_mul _
  have hq_int : Integrable q ρ := by
    rw [hq_eq]
    exact hlin_int.sub hquad_int
  have h1c_val : ∫ x : ℝ, (x : ℂ) ∂ρ = ((∫ x, x ∂ρ : ℝ) : ℂ) := integral_complex_ofReal
  have h2c_val : ∫ x : ℝ, ((sqReal x : ℝ) : ℂ) ∂ρ = ((∫ x, sqReal x ∂ρ : ℝ) : ℂ) :=
    integral_complex_ofReal
  have hq_val : ∫ x, q x ∂ρ = 1 - (((∫ x, x ^ 2 ∂ρ) * t ^ 2 / 2 : ℝ) : ℂ) := by
    rw [hq_eq]
    dsimp only
    rw [integral_sub hlin_int hquad_int,
      integral_add (integrable_const (1 : ℂ)) (h1c.const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
      h1c_val, h2c_val, hmean]
    dsimp [sqReal]
    push_cast
    ring
  let e : ℝ → ℂ := fun x ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
  have hexp_int : Integrable e ρ := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x ↦ ?_)
    dsimp [e]
    rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply_real]
  change ‖(∫ x, e x ∂ρ) - _‖ ≤ _
  rw [← hq_val, ← integral_sub hexp_int hq_int]
  calc ‖∫ x, (e x - q x) ∂ρ‖
    _ ≤ ∫ x, ‖e x - q x‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, |t| ^ 3 * |x| ^ 3 ∂ρ := by
      refine integral_mono (hexp_int.sub hq_int).norm (h3_abs.const_mul (|t| ^ 3)) fun x ↦ ?_
      have he : e x = Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) := by
        dsimp [e]
        push_cast
        rfl
      rw [he]
      dsimp only [q]
      have hb := norm_exp_mul_I_sub_quad_le_cube (t * x)
      have hrhs : |t * x| ^ 3 = |t| ^ 3 * |x| ^ 3 := by rw [abs_mul, mul_pow]
      rwa [hrhs] at hb
    _ = |t| ^ 3 * ∫ x, |x| ^ 3 ∂ρ := integral_const_mul _ _

/-- **Explicit Gaussian realization at vanishing fourth cumulant**: if $\mu$ is an infinitely
divisible $L^4$ probability measure on $\mathbb{R}$ with $\kappa_4(\mu) = 0$, then
$\mu = \mathcal{N}(\mathbb{E}_\mu[\mathrm{id}], \mathrm{Var}_\mu(\mathrm{id}))$. -/
theorem eq_gaussianReal_of_fourthCumulant_eq_zero {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) (hL4 : MemLp id 4 μ) (hk4 : fourthCumulant μ = 0) :
    μ = gaussianReal (∫ x, x ∂μ) (Var[id; μ]).toNNReal := by
  classical
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  set m : ℝ := ∫ x, x ∂μ
  set σ2 : ℝ := Var[id; μ]
  have hσ2_nn : 0 ≤ σ2 := variance_nonneg id μ
  let rootRaw : ℕ → Measure ℝ := fun n ↦
    if hn : 0 < n then (hμ.exists_convolutionPower hn).choose else Measure.dirac 0
  let ρ : ℕ → Measure ℝ := fun n ↦ (rootRaw n).map (· + -(∫ x, x ∂rootRaw n))
  have hρ_prob : ∀ n : ℕ, IsProbabilityMeasure (ρ n) := by
    intro n
    by_cases hn : 0 < n
    · have _ : IsProbabilityMeasure (rootRaw n) := by
        simpa [rootRaw, hn] using (hμ.exists_convolutionPower hn).choose_spec.1
      exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    · have h0 : rootRaw n = Measure.dirac 0 := by simp [rootRaw, hn]
      dsimp [ρ]
      rw [h0]
      exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hρ_props : ∀ {n : ℕ}, 0 < n →
      MemLp id 4 (ρ n) ∧
        (∫ x, x ∂ρ n = 0) ∧
        (∫ x, x ^ 2 ∂ρ n = σ2 / (n : ℝ)) ∧
        (∫ x, x ^ 4 ∂ρ n = 3 * σ2 ^ 2 / (n : ℝ) ^ 2) ∧
        (∀ t : ℝ, charFun (ρ n) t ^ n = charFun (μ.map (· + -m)) t) := by
    intro n hn
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have _ : IsProbabilityMeasure (rootRaw n) := by
      simpa [rootRaw, hn] using (hμ.exists_convolutionPower hn).choose_spec.1
    have hpow : (rootRaw n).convolutionPower n = μ := by
      simpa [rootRaw, hn] using (hμ.exists_convolutionPower hn).choose_spec.2
    have hnu4 : MemLp id 4 (rootRaw n) := memLp_four_of_convolutionPower hn (hpow ▸ hL4)
    set c : ℝ := ∫ x, x ∂rootRaw n
    have hnc : (n : ℝ) * c = m := by
      have h := integral_id_convolutionPower (integrable_of_memLp_four hnu4) n
      rw [hpow] at h
      exact h.symm
    have hvar_nu : Var[id; rootRaw n] = σ2 / (n : ℝ) := by
      have h := variance_id_convolutionPower (hnu4.mono_exponent (by norm_num)) n
      rw [hpow] at h
      exact eq_div_of_mul_eq hnr.ne' (by linarith)
    have hc4_nu : centralMoment id 4 (rootRaw n) = 3 * σ2 ^ 2 / (n : ℝ) ^ 2 := by
      have h := fourthCumulant_convolutionPower hnu4 n
      rw [hpow, hk4] at h
      have hk4_nu : fourthCumulant (rootRaw n) = 0 :=
        (mul_eq_zero.mp h.symm).resolve_left hnr.ne'
      rw [fourthCumulant_def, hvar_nu] at hk4_nu
      have h3 : 3 * (σ2 / (n : ℝ)) ^ 2 = 3 * σ2 ^ 2 / (n : ℝ) ^ 2 := by ring
      linarith
    have hρ4 : MemLp id 4 (ρ n) := by
      dsimp [ρ]
      rw [memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
      exact hnu4.add (memLp_const (-c))
    have hnu1_int : Integrable (fun x : ℝ ↦ x) (rootRaw n) := integrable_of_memLp_four hnu4
    have hρ1 : ∫ x, x ∂ρ n = 0 := by
      dsimp [ρ]
      rw [integral_map (φ := (· + -c)) (f := fun x : ℝ ↦ x) (by fun_prop) (by fun_prop),
        integral_add hnu1_int (integrable_const (-c)),
        integral_const, probReal_univ, one_smul]
      exact add_neg_cancel c
    have hρ2 : ∫ x, x ^ 2 ∂ρ n = σ2 / (n : ℝ) := by
      have hvar_int : Var[id; rootRaw n] = ∫ x, (x - c) ^ 2 ∂rootRaw n :=
        variance_eq_integral aemeasurable_id
      rw [← hvar_nu, hvar_int]
      dsimp [ρ]
      rw [integral_map (φ := (· + -c)) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop) (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      ring
    have hρ4_mom : ∫ x, x ^ 4 ∂ρ n = 3 * σ2 ^ 2 / (n : ℝ) ^ 2 := by
      rw [← hc4_nu]
      have hc4_rhs : centralMoment id 4 (rootRaw n) = ∫ x, (x - c) ^ 4 ∂rootRaw n := rfl
      rw [hc4_rhs]
      dsimp [ρ]
      rw [integral_map (φ := (· + -c)) (f := fun x : ℝ ↦ x ^ 4) (by fun_prop) (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      ring
    have hρ_char : ∀ t : ℝ, charFun (ρ n) t ^ n = charFun (μ.map (· + -m)) t := by
      intro t
      dsimp [ρ]
      rw [charFun_map_add_const (-c) t, mul_pow, ← Measure.charFun_convolutionPower, hpow,
        ← Complex.exp_nat_mul, charFun_map_add_const (-m) t]
      congr 2
      simp only [RCLike.inner_apply, conj_trivial, ← hnc]
      push_cast
      ring
    exact ⟨hρ4, hρ1, hρ2, hρ4_mom, hρ_char⟩
  have h3_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ x, |x| ^ 3 ∂ρ n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let ε : ℝ := δ / (σ2 + 1)
    have hσ2_pos : 0 < σ2 + 1 := by linarith
    have hε_pos : 0 < ε := div_pos hδ hσ2_pos
    obtain ⟨N, hN⟩ := exists_nat_gt (3 * σ2 ^ 2 / (ε * δ))
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    obtain ⟨hρ4, _, hρ2, hρ4_mom, _⟩ := hρ_props hn_pos
    have h2_int : Integrable (fun x : ℝ ↦ x ^ 2) (ρ n) := integrable_sq_of_memLp_four hρ4
    have h4_int : Integrable (fun x : ℝ ↦ x ^ 4) (ρ n) := integrable_pow_four_of_memLp_four hρ4
    have h3_int : Integrable (fun x : ℝ ↦ |x| ^ 3) (ρ n) := by
      have hlp3 : MemLp id 3 (ρ n) := hρ4.mono_exponent (by norm_num)
      simpa [Real.norm_eq_abs] using hlp3.integrable_norm_pow (by positivity)
    have hamgm : ∀ x : ℝ, |x| ^ 3 ≤ (ε / 2) * x ^ 2 + (1 / (2 * ε)) * x ^ 4 := by
      intro x
      have hsq : 0 ≤ (ε * |x| - x ^ 2) ^ 2 := sq_nonneg _
      have habs2 : |x| ^ 2 = x ^ 2 := sq_abs x
      have hmul : |x| ^ 3 * (2 * ε) ≤ ε ^ 2 * x ^ 2 + x ^ 4 := by
        have hcube : |x| ^ 3 = |x| * x ^ 2 := by rw [pow_succ', habs2]
        nlinarith [hsq, hcube]
      have hdiv := (le_div_iff₀ (by positivity : 0 < 2 * ε)).mpr hmul
      have hrhs : (ε ^ 2 * x ^ 2 + x ^ 4) / (2 * ε) =
          (ε / 2) * x ^ 2 + (1 / (2 * ε)) * x ^ 4 := by
        field_simp [hε_pos.ne']
      linarith
    have hint_le : ∫ x, |x| ^ 3 ∂ρ n ≤
        (ε / 2) * (σ2 / (n : ℝ)) + (1 / (2 * ε)) * (3 * σ2 ^ 2 / (n : ℝ) ^ 2) := by
      calc ∫ x, |x| ^ 3 ∂ρ n
        _ ≤ ∫ x, ((ε / 2) * x ^ 2 + (1 / (2 * ε)) * x ^ 4) ∂ρ n :=
          integral_mono h3_int ((h2_int.const_mul _).add (h4_int.const_mul _)) hamgm
        _ = (ε / 2) * (∫ x, x ^ 2 ∂ρ n) + (1 / (2 * ε)) * (∫ x, x ^ 4 ∂ρ n) := by
          rw [integral_add (h2_int.const_mul _) (h4_int.const_mul _),
            integral_const_mul, integral_const_mul]
        _ = (ε / 2) * (σ2 / (n : ℝ)) + (1 / (2 * ε)) * (3 * σ2 ^ 2 / (n : ℝ) ^ 2) := by
          rw [hρ2, hρ4_mom]
    have hmul_n : (n : ℝ) * ∫ x, |x| ^ 3 ∂ρ n ≤
        (ε / 2) * σ2 + 3 * σ2 ^ 2 / (2 * ε * (n : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hint_le hnr.le
      have hrhs : (n : ℝ) * ((ε / 2) * (σ2 / (n : ℝ)) +
          (1 / (2 * ε)) * (3 * σ2 ^ 2 / (n : ℝ) ^ 2)) =
          (ε / 2) * σ2 + 3 * σ2 ^ 2 / (2 * ε * (n : ℝ)) := by
        field_simp [hnr.ne', hε_pos.ne']
      linarith
    have hnn_int : 0 ≤ (n : ℝ) * ∫ x, |x| ^ 3 ∂ρ n :=
      mul_nonneg hnr.le (integral_nonneg fun x ↦ by positivity)
    have hterm1 : (ε / 2) * σ2 ≤ δ / 2 := by
      have h1 : (ε / 2) * σ2 ≤ (ε / 2) * (σ2 + 1) := by nlinarith
      have h2 : (ε / 2) * (σ2 + 1) = δ / 2 := by
        dsimp [ε]
        field_simp [hσ2_pos.ne']
      linarith
    have hterm2 : 3 * σ2 ^ 2 / (2 * ε * (n : ℝ)) < δ / 2 := by
      have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left N 1) hn)
      have hlt : 3 * σ2 ^ 2 < (N : ℝ) * (ε * δ) :=
        (div_lt_iff₀ (mul_pos hε_pos hδ)).mp hN
      have hlt' : 3 * σ2 ^ 2 < (δ / 2) * (2 * ε * (n : ℝ)) := by
        calc 3 * σ2 ^ 2 < (N : ℝ) * (ε * δ) := hlt
          _ ≤ (n : ℝ) * (ε * δ) := mul_le_mul_of_nonneg_right hNn (by positivity)
          _ = (δ / 2) * (2 * ε * (n : ℝ)) := by ring
      exact (div_lt_iff₀ (by positivity)).mpr hlt'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_int]
    linarith
  have hchar_centered : ∀ t : ℝ,
      charFun (μ.map (· + -m)) t = Complex.exp ((-(σ2 * t ^ 2 / 2) : ℝ) : ℂ) := by
    intro t
    let g : ℕ → ℂ := fun n ↦ charFun (ρ n) t - 1
    let z : ℂ := ((-(σ2 * t ^ 2 / 2) : ℝ) : ℂ)
    have hg_lim : Tendsto (fun n : ℕ ↦ (n : ℂ) * g n) atTop (𝓝 z) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hmaj : Tendsto (fun n : ℕ ↦ |t| ^ 3 * ((n : ℝ) * ∫ x, |x| ^ 3 ∂ρ n)) atTop (𝓝 0) := by
        simpa using h3_tendsto.const_mul (|t| ^ 3)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
      filter_upwards [eventually_gt_atTop 0] with n hn
      obtain ⟨hρ4, hρ1, hρ2, _, _⟩ := hρ_props hn
      have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hrew : (n : ℂ) * g n - z =
          (n : ℂ) * (charFun (ρ n) t - (1 - (((∫ x, x ^ 2 ∂ρ n) * t ^ 2 / 2 : ℝ) : ℂ))) := by
        dsimp [g, z]
        rw [hρ2]
        push_cast
        field_simp [hnc]
        ring
      rw [hrew, norm_mul, Complex.norm_natCast]
      have hb := norm_charFun_sub_quad_le_of_centered hρ4 hρ1 t
      have hm := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)
      linarith
    have hexp_lim : Tendsto (fun n : ℕ ↦ (1 + g n) ^ n) atTop (𝓝 (Complex.exp z)) :=
      Complex.tendsto_one_add_pow_exp_of_tendsto hg_lim
    have hconst_lim : Tendsto (fun n : ℕ ↦ (1 + g n) ^ n) atTop
        (𝓝 (charFun (μ.map (· + -m)) t)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      dsimp [g]
      rw [add_sub_cancel]
      exact ((hρ_props hn).2.2.2.2 t).symm
    exact tendsto_nhds_unique hconst_lim hexp_lim
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hshift := hchar_centered t
  rw [charFun_map_add_const (-m) t] at hshift
  have hexp_cancel : charFun μ t =
      Complex.exp ((-(σ2 * t ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (-((⟪-m, t⟫ : ℝ) * Complex.I)) := by
    calc charFun μ t
      _ = (charFun μ t * Complex.exp ((⟪-m, t⟫ : ℝ) * Complex.I)) *
            Complex.exp (-((⟪-m, t⟫ : ℝ) * Complex.I)) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = _ := by rw [hshift]
  rw [hexp_cancel, ← Complex.exp_add, charFun_gaussianReal]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial, Real.coe_toNNReal _ hσ2_nn]
  push_cast
  ring

/-- Every infinitely divisible $L^4$ probability measure $\mu$ on $\mathbb{R}$ with
$\kappa_4(\mu) = 0$ is a real Gaussian distribution `gaussianReal m v` for some $m \in \mathbb{R}$
and $v \in \mathbb{R}_{\ge 0}$. -/
theorem exists_gaussianReal_of_fourthCumulant_eq_zero {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) (hL4 : MemLp id 4 μ) (hk4 : fourthCumulant μ = 0) :
    ∃ (m : ℝ) (v : ℝ≥0), μ = gaussianReal m v :=
  ⟨∫ x, x ∂μ, (Var[id; μ]).toNNReal, eq_gaussianReal_of_fourthCumulant_eq_zero hμ hL4 hk4⟩

/-- For an infinitely divisible $L^4$ probability measure $\mu$ on $\mathbb{R}$, the fourth
cumulant vanishes if and only if $\mu = \mathcal{N}(m, v)$ for some $m \in \mathbb{R}$ and
$v \in \mathbb{R}_{\ge 0}$. -/
theorem fourthCumulant_eq_zero_iff_exists_gaussianReal {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) (hL4 : MemLp id 4 μ) :
    fourthCumulant μ = 0 ↔ ∃ (m : ℝ) (v : ℝ≥0), μ = gaussianReal m v := by
  refine ⟨exists_gaussianReal_of_fourthCumulant_eq_zero hμ hL4, ?_⟩
  rintro ⟨m, v, rfl⟩
  exact fourthCumulant_gaussianReal m v

/-- **Fourth-cumulant Gaussian characterization for infinitely divisible laws**: for an infinitely
divisible $L^4$ probability measure $\mu$ on $\mathbb{R}$, $\kappa_4(\mu) = 0$ if and only if $\mu$
is a (possibly degenerate) Gaussian law. -/
theorem fourthCumulant_eq_zero_iff_isGaussian {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) (hL4 : MemLp id 4 μ) :
    fourthCumulant μ = 0 ↔ IsGaussian μ := by
  refine ⟨fun hk4 ↦ ?_, fun _ ↦ fourthCumulant_of_isGaussian μ⟩
  rw [eq_gaussianReal_of_fourthCumulant_eq_zero hμ hL4 hk4]
  infer_instance

/-! ### Non-Gaussian infinitely divisible and non-infinitely-divisible benchmark witnesses -/

/-- The compound Poisson law `compoundPoissonMeasure r (Measure.dirac 1)` (the real-valued Poisson
law of rate $r$) has fourth cumulant equal to $r$. -/
@[simp]
theorem fourthCumulant_compoundPoisson_dirac_one (r : ℝ≥0) :
    fourthCumulant (compoundPoissonMeasure r (Measure.dirac 1)) = (r : ℝ) := by
  have hmap : compoundPoissonMeasure r (Measure.dirac 1) = Po(ℝ, r) := by
    simpa only [nsmul_eq_mul, mul_one] using compoundPoissonMeasure_dirac r (1 : ℝ)
  rw [hmap]
  have hint : (0 : ℝ) ∈ interior (integrableExpSet id Po(ℝ, r)) := by
    have heq : integrableExpSet id Po(ℝ, r) = Set.univ :=
      integrableExpSet_id_map_cast_poissonMeasure r
    simp [heq]
  rw [fourthCumulant_eq_cumulant hint, cumulant_def]
  have hcgf : cgf id Po(ℝ, r) = fun t ↦ (r : ℝ) * (Real.exp t - 1) :=
    cgf_id_map_cast_poissonMeasure r
  have hderiv4 : iteratedDeriv 4 (fun t : ℝ ↦ (r : ℝ) * (Real.exp t - 1)) 0 = (r : ℝ) := by
    have hexp : (fun t : ℝ ↦ (r : ℝ) * (Real.exp t - 1)) =
        fun t : ℝ ↦ -(r : ℝ) + (r : ℝ) * Real.exp t := by
      ext t
      ring
    rw [hexp, iteratedDeriv_const_add (by decide), iteratedDeriv_const_mul_field,
      iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero, mul_one]
  rw [hcgf, hderiv4]

/-- **Non-Gaussian infinitely divisible benchmark witness**: the unit-rate Poisson law
`compoundPoissonMeasure 1 (Measure.dirac 1)` is infinitely divisible, belongs to $L^4$, has
strictly positive fourth cumulant $\kappa_4 = 1 > 0$, and is therefore non-Gaussian. -/
theorem fourthCumulant_compoundPoisson_dirac_one_pos :
    let μ : Measure ℝ := compoundPoissonMeasure 1 (Measure.dirac 1)
    IsInfinitelyDivisible μ ∧ MemLp id 4 μ ∧ 0 < fourthCumulant μ ∧ ¬ IsGaussian μ := by
  intro μ
  have hid : IsInfinitelyDivisible μ :=
    isInfinitelyDivisible_compoundPoissonMeasure 1 (Measure.dirac 1)
  have hlp : MemLp id 4 μ := by
    have hmap : μ = Po(ℝ, 1) := by
      simpa only [μ, nsmul_eq_mul, mul_one] using compoundPoissonMeasure_dirac (1 : ℝ≥0) (1 : ℝ)
    rw [hmap]
    exact memLp_id_map_cast_poissonMeasure 1 4
  have hk4 : fourthCumulant μ = 1 := by
    simp [μ]
  have hpos : 0 < fourthCumulant μ := by linarith
  have hng : ¬ IsGaussian μ := by
    rw [← fourthCumulant_eq_zero_iff_isGaussian hid hlp]
    linarith
  exact ⟨hid, hlp, hpos, hng⟩

/-- **Sharpness of infinite divisibility for fourth-cumulant non-negativity**: the symmetric
Rademacher probability measure $\frac{1}{2}(\delta_{-1} + \delta_1)$ belongs to $L^4$ yet has
strictly negative fourth cumulant $\kappa_4 = -2 < 0$, hence is not infinitely divisible. -/
theorem fourthCumulant_rademacherMeasure_neg :
    IsProbabilityMeasure rademacherMeasure ∧
      MemLp id 4 rademacherMeasure ∧
      fourthCumulant rademacherMeasure = -2 ∧
      ¬ IsInfinitelyDivisible rademacherMeasure := by
  have hprob : IsProbabilityMeasure rademacherMeasure := inferInstance
  have hint : (0 : ℝ) ∈ interior (integrableExpSet id rademacherMeasure) :=
    zero_mem_interior_integrableExpSet_rademacherMeasure
  have hlp : MemLp id 4 rademacherMeasure :=
    memLp_of_mem_interior_integrableExpSet hint 4
  have hk4 : fourthCumulant rademacherMeasure = -2 := by
    rw [fourthCumulant_eq_cumulant hint, cumulant_id_rademacherMeasure_four]
  have hnid : ¬ IsInfinitelyDivisible rademacherMeasure := fun hid ↦ by
    have hnn := fourthCumulant_nonneg_of_isInfinitelyDivisible hid hlp
    linarith
  exact ⟨hprob, hlp, hk4, hnid⟩

end Papers.arxiv_2606_18654
