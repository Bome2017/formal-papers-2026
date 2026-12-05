module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, "A Critical-Scale
   Extension of Zhizhiashvili's Theorem for Rectangular Fourier Series", arXiv:2606.21637,
   https://arxiv.org/abs/2606.21637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.KaczmarzKojima
public import Papers.arxiv_2606_21637.DifferenceToProduct
public import Papers.arxiv_2606_21637.EndpointClasses

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Main Endpoint Theorems, Corollaries, and Strict Gap Witness

This module assembles the main results of Ushangi Goginava, *A Critical-Scale Extension of
Zhizhiashvili's Theorem for Rectangular Fourier Series* (`arXiv:2606.21637`,
`MRL_Zhizhiashvili_endpoint.tex`):

* `Papers.arxiv_2606_21637.kaczmarz_kojima_product_log`: Theorem 2.1 (`\label{thm:KK}`,
  lines 152–158), specialized to `TwoPiTorus d` from the unconditionally proved
  `AddCircle.kaczmarz_kojima_ae_tendsto_rectPartialSum`.
* `Papers.arxiv_2606_21637.endpoint_zhizhiashvili_dini`: Theorem 1.1 (`\label{thm:main}`,
  lines 107–118), the endpoint Zhizhiashvili–Dini criterion for almost-everywhere Pringsheim
  convergence of rectangular Fourier partial sums (plus `endpoint_zhizhiashvili_dini_of_lintegral`
  using the extended-real integral formulation `\int_0^\eta \cdots < \infty`).
* `Papers.arxiv_2606_21637.double_log_endpoint`: Corollary 1.2 (`\label{cor:double-log}`,
  lines 122–132), almost-everywhere Pringsheim convergence for the double-logarithmic critical
  smoothness class.
* `Papers.arxiv_2606_21637.recover_zhizhiashvili`: Corollary 4.1 (`\label{cor:recover-zh}`,
  lines 258–260), recovery of Zhizhiashvili's classical $L^2$ logarithmic modulus theorem.
* `Papers.arxiv_2606_21637.exists_endpoint_gap_function` and
  `Papers.arxiv_2606_21637.exists_zhizhiashvili_witness`: formalization of the concluding
  Remark (lines 270–272) showing strict inclusion of Zhizhiashvili's class inside the critical
  double-logarithmic / endpoint Dini class via a genuine continuous `L²(𝕋^d)` witness, together
  with joint non-vacuity of all standing hypotheses.

All proofs rest on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_21637

open AddCircle Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

local instance instFactTwoPiPosMain : Fact (0 < 2 * Real.pi) :=
  ⟨by positivity⟩

/-! ### 1. Kaczmarz–Kojima Product-Logarithmic Convergence Theorem -/

/-- **Theorem 2.1** of Goginava (`arXiv:2606.21637`,
`MRL_Zhizhiashvili_endpoint.tex`, lines 152–158):
for any `d : ℕ` (in particular `d ≥ 2`) and `F ∈ L²(𝕋^d)`, if
`∑_{k ∈ ℤ^d} |F̂(k)|^2 ∏_{j=1}^d log(|k_j| + 2) < ∞`, then the rectangular Fourier partial sums
`S_n F(x)` converge to `F(x)` for almost every `x ∈ 𝕋^d` in the Pringsheim sense
(`Filter.atTop` on `Fin d → ℕ`, equivalent to `min_{1 ≤ j ≤ d} n_j → ∞` by
`AddCircle.tendsto_atTop_pi_nat_iff_min_ge`). -/
theorem kaczmarz_kojima_product_log {d : ℕ} {F : TwoPiTorus d → ℂ}
    (hF : MemLp F 2 (haarTwoPiTorus d))
    (hlog : Summable fun k : Fin d → ℤ ↦
      ‖mFourierCoeff F k‖ ^ 2 * ∏ j : Fin d, Real.log (|(k j : ℝ)| + 2)) :
    ∀ᵐ x ∂(haarTwoPiTorus d),
      Filter.Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n F x) Filter.atTop (𝓝 (F x)) := by
  rw [haarTwoPiTorus_def] at hF ⊢
  exact AddCircle.kaczmarz_kojima_ae_tendsto_rectPartialSum (T := 2 * Real.pi) hF hlog

/-! ### 2. Endpoint Zhizhiashvili–Dini Criterion -/

private lemma dini_integrand_nonneg {d : ℕ} {g : ℝ → ℝ} {η : ℝ} (hη1 : η < 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) η) :
    0 ≤ g t ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2.trans hη1
  have hdiv : 1 < Real.exp 1 / t :=
    (one_lt_div ht0).mpr (ht1.trans (by linarith [Real.add_one_le_exp (1 : ℝ)]))
  have hlog : 0 < Real.log (Real.exp 1 / t) := Real.log_pos hdiv
  positivity

private lemma measurable_log_exp_div_pow (d : ℕ) :
    Measurable (fun t : ℝ ↦ (Real.log (Real.exp 1 / t)) ^ (d - 1)) :=
  (Real.measurable_log.comp
    ((measurable_const (a := Real.exp 1)).div measurable_id)).pow_const (d - 1)

private lemma coordDiff_dini_of_modulus_dini {d : ℕ} {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) {η : ℝ} (hη1 : η < 1)
    (hdini : IntegrableOn (fun t : ℝ ↦
      l2Modulus f t ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)
      (Set.Ioo 0 η) volume) (j : Fin d) :
    IntegrableOn (fun t : ℝ ↦
      l2TorusNorm (coordDiff j t f) ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)
      (Set.Ioo 0 η) volume := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦
        l2TorusNorm (coordDiff j t f) ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)
      (volume.restrict (Set.Ioo 0 η)) := by
    have h1 : Measurable (fun t : ℝ ↦ l2TorusNorm (coordDiff j t f) ^ 2) :=
      ((continuous_l2TorusNorm_coordDiff j hf).pow 2).measurable
    exact ((h1.mul (measurable_log_exp_div_pow d)).div measurable_id).aestronglyMeasurable
  refine hdini.mono' hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2.trans hη1
  have hdiv : 1 < Real.exp 1 / t :=
    (one_lt_div ht0).mpr (ht1.trans (by linarith [Real.add_one_le_exp (1 : ℝ)]))
  have hlog : 0 ≤ Real.log (Real.exp 1 / t) := (Real.log_pos hdiv).le
  rw [Real.norm_of_nonneg
    (dini_integrand_nonneg (g := fun s ↦ l2TorusNorm (coordDiff j s f)) hη1 ht)]
  have hsq : l2TorusNorm (coordDiff j t f) ^ 2 ≤ l2Modulus f t ^ 2 :=
    sq_l2TorusNorm_coordDiff_le_sq_l2Modulus j ht0.le hf
  gcongr

/-- **Theorem 1.1 (`\label{thm:main}`, Endpoint Zhizhiashvili–Dini criterion)** of Goginava
(`arXiv:2606.21637`, `MRL_Zhizhiashvili_endpoint.tex`, lines 107–118):
Let `d ≥ 2` and `f ∈ L²(𝕋^d)`. Suppose that, for some `η ∈ (0, 1)`,
`∫_0^η ω_2(f, t)^2 (log(e / t))^{d - 1} dt / t < ∞`.
Then `S_n f(x) → f(x)` for almost every `x ∈ 𝕋^d` in the Pringsheim sense. -/
theorem endpoint_zhizhiashvili_dini {d : ℕ} (hd : 2 ≤ d) {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hdini : IntegrableOn (fun t : ℝ ↦
      l2Modulus f t ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)
      (Set.Ioo 0 η) volume) :
    ∀ᵐ x ∂(haarTwoPiTorus d),
      Filter.Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n f x) Filter.atTop (𝓝 (f x)) := by
  have hcoord : ∀ j : Fin d, IntegrableOn (fun t : ℝ ↦
      l2TorusNorm (coordDiff j t f) ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)
      (Set.Ioo 0 η) volume :=
    coordDiff_dini_of_modulus_dini hf hη1 hdini
  have hprod := summable_prod_log_of_coord_dini hd hf hη0 hη1 hcoord
  exact kaczmarz_kojima_product_log hf hprod

/-- Equivalence between Bochner `IntegrableOn` and finite Lebesgue integral `∫⁻ ... < ∞` for the
nonnegative endpoint Dini integrand on `(0, η)` (`0 < η < 1`). -/
theorem integrableOn_dini_iff_lintegral_lt_top {d : ℕ} {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) {η : ℝ} (hη1 : η < 1) :
    IntegrableOn (fun t : ℝ ↦
      l2Modulus f t ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)
      (Set.Ioo 0 η) volume ↔
      (∫⁻ t in Set.Ioo (0 : ℝ) η, ENNReal.ofReal
        (l2Modulus f t ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)) < ∞ := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      l2Modulus f t ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)
      (volume.restrict (Set.Ioo 0 η)) := by
    have h1 : Measurable (fun t : ℝ ↦ l2Modulus f t ^ 2) := (measurable_l2Modulus hf).pow_const 2
    exact ((h1.mul (measurable_log_exp_div_pow d)).div measurable_id).aestronglyMeasurable
  have heq : (∫⁻ t in Set.Ioo (0 : ℝ) η,
      ‖l2Modulus f t ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t‖ₑ) =
      ∫⁻ t in Set.Ioo (0 : ℝ) η, ENNReal.ofReal
        (l2Modulus f t ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (dini_integrand_nonneg (g := l2Modulus f) hη1 ht)]
  constructor
  · intro hint
    rw [← heq]
    exact hint.hasFiniteIntegral
  · intro hlt
    exact ⟨hmeas, by rwa [HasFiniteIntegral, heq]⟩

/-- Extended-real integral formulation of **Theorem 1.1** using
`∫⁻ t in Ioo 0 η, ENNReal.ofReal (...) < ∞`. -/
theorem endpoint_zhizhiashvili_dini_of_lintegral {d : ℕ} (hd : 2 ≤ d) {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hdini : (∫⁻ t in Set.Ioo (0 : ℝ) η, ENNReal.ofReal
      (l2Modulus f t ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)) < ∞) :
    ∀ᵐ x ∂(haarTwoPiTorus d),
      Filter.Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n f x) Filter.atTop (𝓝 (f x)) :=
  endpoint_zhizhiashvili_dini hd hf hη0 hη1
    ((integrableOn_dini_iff_lintegral_lt_top hf hη1).mpr hdini)

/-! ### 3. Corollaries: Double-Logarithmic Endpoint Class and Recovery of Zhizhiashvili -/

/-- **Corollary 1.2 (`\label{cor:double-log}`, Double-logarithmic endpoint class)** of Goginava
(`arXiv:2606.21637`, `MRL_Zhizhiashvili_endpoint.tex`, lines 122–132):
Let `d ≥ 2`, `f ∈ L²(𝕋^d)`, and `γ > 0`. If
`ω_2(f, δ) = O((log(e / δ))^{-d/2} (log log(e^e / δ))^{-1/2 - γ})` as `δ → 0+`,
then `S_n f(x) → f(x)` for almost every `x ∈ 𝕋^d` in the Pringsheim sense. -/
theorem double_log_endpoint {d : ℕ} (hd : 2 ≤ d) {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) {γ : ℝ} (hγ : 0 < γ)
    (hdl : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (l2Modulus f)
      (fun δ : ℝ ↦
        (Real.log (Real.exp 1 / δ)) ^ (-((d : ℝ) / 2)) *
          (Real.log (Real.log (Real.exp (Real.exp 1) / δ))) ^ (-(1 / 2 : ℝ) - γ))) :
    ∀ᵐ x ∂(haarTwoPiTorus d),
      Filter.Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n f x) Filter.atTop (𝓝 (f x)) := by
  obtain ⟨η, ⟨hη0, hη1⟩, hdini⟩ := double_log_implies_dini hd hf hγ hdl
  exact endpoint_zhizhiashvili_dini hd hf hη0 hη1 hdini

/-- **Corollary 4.1 (`\label{cor:recover-zh}`, Recovery of Zhizhiashvili's $L^2$ theorem)** of
Goginava (`arXiv:2606.21637`, `MRL_Zhizhiashvili_endpoint.tex`, lines 258–260):
Let `d ≥ 2` and `f ∈ L²(𝕋^d)`. If `ω_2(f, δ) = O((log(1 / δ))^{-β})` as `δ → 0+` for some
`β > d / 2`, then `S_n f(x) → f(x)` for almost every `x ∈ 𝕋^d` in the Pringsheim sense. -/
theorem recover_zhizhiashvili {d : ℕ} (hd : 2 ≤ d) {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) {β : ℝ} (hβ : (d : ℝ) / 2 < β)
    (hzh : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (l2Modulus f)
      (fun δ : ℝ ↦ (Real.log (1 / δ)) ^ (-β))) :
    ∀ᵐ x ∂(haarTwoPiTorus d),
      Filter.Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n f x) Filter.atTop (𝓝 (f x)) := by
  obtain ⟨η, ⟨hη0, hη1⟩, hdini⟩ := zhizhiashvili_implies_dini hd hf hβ hzh
  exact endpoint_zhizhiashvili_dini hd hf hη0 hη1 hdini

/-! ### 4. Concluding Remark (Strict Endpoint Gain) and Joint Non-Vacuity Witnesses -/

/-- **Concluding Remark (Strict endpoint gain & joint non-vacuity)**
(`MRL_Zhizhiashvili_endpoint.tex`, lines 134–138 and 270–272): for every `d ≥ 2` and `γ > 0`,
there exists a continuous (hence `L²`) function `f : TwoPiTorus d → ℂ`
(namely `endpointGapWitness d γ`) that:
1. satisfies the double-logarithmic critical modulus condition (`\eqref{eq:double-log-assumption}`),
2. satisfies the endpoint Dini condition (`\eqref{eq:main-dini}`) for some `η ∈ (0, 1)`,
3. has almost-everywhere Pringsheim-convergent rectangular Fourier partial sums, and
4. fails Zhizhiashvili's classical condition (`\eqref{eq:zhizhiashvili-classical}`) for every
   `β > d / 2`. -/
theorem exists_endpoint_gap_function {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ f : TwoPiTorus d → ℂ,
      Continuous f ∧
      MemLp f 2 (haarTwoPiTorus d) ∧
      Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (l2Modulus f)
        (fun δ : ℝ ↦
          (Real.log (Real.exp 1 / δ)) ^ (-((d : ℝ) / 2)) *
            (Real.log (Real.log (Real.exp (Real.exp 1) / δ))) ^ (-(1 / 2 : ℝ) - γ)) ∧
      (∃ η ∈ Set.Ioo (0 : ℝ) 1,
        IntegrableOn (fun t : ℝ ↦
          l2Modulus f t ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)
          (Set.Ioo 0 η) volume) ∧
      (∀ᵐ x ∂(haarTwoPiTorus d),
        Filter.Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n f x) Filter.atTop (𝓝 (f x))) ∧
      (∀ β : ℝ, (d : ℝ) / 2 < β →
        ¬ Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (l2Modulus f)
          (fun δ : ℝ ↦ (Real.log (1 / δ)) ^ (-β))) := by
  let f := endpointGapWitness d γ
  have hcont : Continuous f := continuous_endpointGapWitness hd hγ
  have hmem : MemLp f 2 (haarTwoPiTorus d) := memLp_two_endpointGapWitness hd hγ
  have hdl := isBigO_l2Modulus_endpointGapWitness hd hγ
  have hdini := double_log_implies_dini hd hmem hγ hdl
  have hae := double_log_endpoint hd hmem hγ hdl
  have hnotzh : ∀ β : ℝ, (d : ℝ) / 2 < β →
      ¬ Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (l2Modulus f)
        (fun δ : ℝ ↦ (Real.log (1 / δ)) ^ (-β)) :=
    fun _ hβ ↦ not_isBigO_l2Modulus_endpointGapWitness_zhizhiashvili hd hγ hβ
  exact ⟨f, hcont, hmem, hdl, hdini, hae, hnotzh⟩

/-- Non-degenerate trigonometric non-vacuity witness for Corollary 4.1 (`recover_zhizhiashvili`):
for every `d ≥ 2` and `β > d / 2`, the nonconstant character `x ↦ e^{i x_0}` lies in `L²(𝕋^d)`,
satisfies Zhizhiashvili's classical logarithmic modulus hypothesis, and has almost-everywhere
Pringsheim-convergent rectangular Fourier partial sums. -/
theorem exists_zhizhiashvili_witness {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : (d : ℝ) / 2 < β) :
    ∃ f : TwoPiTorus d → ℂ,
      (∃ x y : TwoPiTorus d, f x ≠ f y) ∧
      MemLp f 2 (haarTwoPiTorus d) ∧
      Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (l2Modulus f)
        (fun δ : ℝ ↦ (Real.log (1 / δ)) ^ (-β)) ∧
      (∀ᵐ x ∂(haarTwoPiTorus d),
        Filter.Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n f x) Filter.atTop (𝓝 (f x))) := by
  let j₀ : Fin d := ⟨0, by omega⟩
  let k₀ : Fin d → ℤ := Pi.single j₀ 1
  let f : TwoPiTorus d → ℂ := fun x ↦ mFourier k₀ x
  have hf_nonconst : ∃ x y : TwoPiTorus d, f x ≠ f y := by
    refine ⟨0, coordShift j₀ Real.pi, ?_⟩
    have h0 : f 0 = 1 := by simp [f, mFourier_apply]
    have hpi : f (coordShift j₀ Real.pi) = -1 := by
      have hprod : mFourier k₀ (coordShift j₀ Real.pi) =
          fourier (1 : ℤ) (Real.pi : AddCircle (2 * Real.pi)) := by
        rw [mFourier_apply, Finset.prod_eq_single j₀]
        · simp [k₀]
        · intro i _ hij; simp [k₀, Pi.single_eq_of_ne hij]
        · intro hj; exact absurd (Finset.mem_univ j₀) hj
      rw [show f (coordShift j₀ Real.pi) = mFourier k₀ (coordShift j₀ Real.pi) from rfl, hprod,
        fourier_coe_two_pi]
      simpa [mul_comm] using Complex.exp_pi_mul_I
    rw [h0, hpi]; norm_num
  have hf_mem : MemLp f 2 (haarTwoPiTorus d) :=
    (by dsimp only [f]; fun_prop : Continuous f).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hmod_le (δ : ℝ) (hδ : 0 < δ) : l2Modulus f δ ≤ δ := by
    rw [l2Modulus_of_nonneg f hδ.le]
    refine csSup_le ⟨0, 0, by simp [hδ.le], by simp [l2TorusNorm_def]⟩ ?_
    rintro _ ⟨h, hh_le, rfl⟩
    have hdiff_eq (x : TwoPiTorus d) : f (x + h) - f x = (mFourier k₀ h - 1) * f x := by
      have hadd : mFourier k₀ (x + h) = mFourier k₀ x * mFourier k₀ h := by
        simp only [mFourier_apply, Pi.add_apply, fourier_apply, smul_add, toCircle_add,
          Circle.coe_mul, Finset.prod_mul_distrib]
      dsimp only [f]; rw [hadd]; ring
    have hnorm_sq : l2TorusNorm (fun x ↦ f (x + h) - f x) ^ 2 = ‖mFourier k₀ h - 1‖ ^ 2 := by
      rw [l2TorusNorm_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      simp_rw [hdiff_eq, norm_mul, mul_pow, show ∀ x : TwoPiTorus d, ‖f x‖ = 1 from fun x ↦ by
        simp [f, mFourier_apply, norm_prod], one_pow, mul_one, integral_const, probReal_univ,
        one_smul]
    have hnorm_eq : l2TorusNorm (fun x ↦ f (x + h) - f x) = ‖mFourier k₀ h - 1‖ := by
      have h1 := congrArg Real.sqrt hnorm_sq
      rwa [Real.sqrt_sq (l2TorusNorm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
    have hm_eq : mFourier k₀ h = fourier (1 : ℤ) (h j₀) := by
      rw [mFourier_apply, Finset.prod_eq_single j₀]
      · simp [k₀]
      · intro i _ hij; simp [k₀, Pi.single_eq_of_ne hij]
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
    obtain ⟨u, hu_coe, hu_abs, _⟩ := exists_coe_eq_and_abs_eq_norm (T := 2 * Real.pi) (h j₀)
    have htrig : ‖fourier (1 : ℤ) (h j₀) - 1‖ ≤ |u| := by
      rw [← hu_coe, fourier_coe_two_pi]
      have hsq : ‖Complex.exp (Complex.I * (1 : ℤ) * (u : ℂ)) - 1‖ ^ 2 ≤ |u| ^ 2 := by
        have hce : Complex.exp (Complex.I * (1 : ℤ) * (u : ℂ)) - 1 =
            ((Real.cos u - 1 : ℝ) : ℂ) + (Real.sin u : ℂ) * Complex.I := by
          rw [Int.cast_one, mul_one, mul_comm Complex.I (u : ℂ), Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
        have hnsq : ‖Complex.exp (Complex.I * (1 : ℤ) * (u : ℂ)) - 1‖ ^ 2 =
            2 - 2 * Real.cos u := by
          rw [hce, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
          linarith [Real.cos_sq_add_sin_sq u, sq (Real.cos u - 1)]
        have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
          have h2m : Real.cos u = Real.cos (u / 2) ^ 2 - Real.sin (u / 2) ^ 2 := by
            simpa [mul_div_cancel₀ u (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cos_two_mul' (u / 2)
          linarith [Real.cos_sq_add_sin_sq (u / 2)]
        have hsin : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
        have hsin_sq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
          rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
          exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
        rw [hnsq, hcos, sq_abs]
        linarith
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (abs_nonneg _)] at h1
    have hhj_le : ‖h j₀‖ ≤ torusShiftNorm h := by
      rw [torusShiftNorm_def, ← Real.sqrt_sq (norm_nonneg (h j₀))]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (f := fun j : Fin d ↦ ‖h j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ j₀))
    dsimp only
    rw [hnorm_eq, hm_eq]
    exact htrig.trans (hu_abs.le.trans (hhj_le.trans hh_le))
  have hzh : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (l2Modulus f)
      (fun δ : ℝ ↦ (Real.log (1 / δ)) ^ (-β)) := by
    have hβ_pos : 0 < β := lt_trans (by positivity) hβ
    have hlog_ev : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ (1 / β) := by
      have h := isLittleO_log_rpow_atTop (inv_pos.mpr hβ_pos)
      rw [Asymptotics.isLittleO_iff] at h
      refine ((h (by norm_num : (0 : ℝ) < 1)).and (eventually_ge_atTop (0 : ℝ))).mono
        fun x ⟨hx, hx0⟩ ↦ ?_
      rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _),
        ← one_div] at hx
      exact (le_abs_self _).trans hx
    have hinv_tendsto : Filter.Tendsto (fun δ : ℝ ↦ 1 / δ) (𝓝[>] (0 : ℝ)) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    have hev1 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), Real.log (1 / δ) ≤ (1 / δ) ^ (1 / β) :=
      hinv_tendsto.eventually hlog_ev
    have hev2 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, (hev1.and hev2).mono fun δ ⟨hlog_le, hδ0, hδhalf⟩ ↦ ?_⟩
    have h1d_gt : 1 < 1 / δ := (one_lt_div hδ0).mpr (by linarith)
    have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos h1d_gt
    have hpow_le : (Real.log (1 / δ)) ^ β ≤ 1 / δ := by
      calc (Real.log (1 / δ)) ^ β
          ≤ ((1 / δ) ^ (1 / β)) ^ β := Real.rpow_le_rpow hlog_pos.le hlog_le hβ_pos.le
        _ = (1 / δ) ^ ((1 / β) * β) := (Real.rpow_mul (by positivity) _ _).symm
        _ = 1 / δ := by rw [one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
    have hδ_le : δ ≤ (Real.log (1 / δ)) ^ (-β) := by
      rw [Real.rpow_neg hlog_pos.le, ← one_div]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos β)).mpr
        (by rw [mul_comm]; exact (le_div_iff₀ hδ0).mp hpow_le)
    rw [one_mul, Real.norm_of_nonneg (l2Modulus_nonneg f δ),
      Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _)]
    exact (hmod_le δ hδ0).trans hδ_le
  exact ⟨f, hf_nonconst, hf_mem, hzh, recover_zhizhiashvili hd hf_mem hβ hzh⟩

end Papers.arxiv_2606_21637
