module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, Đorđije Vujadinović,
   "Toeplitz operators on pluriharmonic Fock spaces", arXiv:2605.23256,
   https://arxiv.org/abs/2605.23256. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23256.PointEval
public import Papers.arxiv_2605_23256.PluriharmonicProj

import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Interval

/-!
# $p$-Carleson and Vanishing $p$-Carleson Measures for Pluriharmonic Fock Spaces

Characterization of $p$-Carleson and vanishing $p$-Carleson measures on $\mathbb{C}^n$.

## Main declarations

* `IsCarlesonMeasure`, `isCarlesonMeasure_def`, `isCarlesonMeasure_iff_integral`,
  `integrable_weighted_rpow_of_isCarlesonMeasure`: $p$-Carleson measures and finite integrals.
* `testKernel`, `differentiable_testKernel`, `isPluriharmonic_testKernel`,
  `eLpNorm_testKernel_eq_one`, `norm_testKernel_mul_weight`, `tendstoUniformlyOn_testKernel`:
  normalized Fock test functions.
* `latticePoint`, `exists_dist_latticePoint_le`, `iUnion_ball_latticePoint_eq_univ`,
  `exists_bounded_overlap_latticePoint`, `tendsto_cocompact_latticePoint`: lattice coverings.
* `measure_ball_le_of_carleson_const`, `isCarlesonMeasure_iff_bddAbove_ball`,
  `isCarlesonMeasure_iff_bddAbove_measureReal_ball`: Carleson ball characterization.
* `IsVanishingCarlesonMeasure`, `isVanishingCarlesonMeasure_def`,
  `IsVanishingCarlesonMeasure.isCarlesonMeasure`, `tendsto_integral_of_isVanishingCarlesonMeasure`,
  `tendsto_ball_cocompact_of_isVanishingCarlesonMeasure`,
  `isVanishingCarlesonMeasure_iff_tendsto_cocompact`,
  `isVanishingCarlesonMeasure_iff_tendsto_cocompact_measureReal`: vanishing Carleson measures.
* `exists_locallyFinite_lattice_zero_not_carleson_dim2`,
  `isCarlesonMeasure_iff_lattice_dim_le_one`, `isVanishingCarlesonMeasure_iff_lattice_dim_le_one`,
  `isCarlesonMeasure_iff_lattice_of_step_lt`, `isVanishingCarlesonMeasure_iff_lattice_of_step_lt`,
  `isCarlesonMeasure_iff_lattice_bddAbove_of_step_lt`,
  `isVanishingCarlesonMeasure_iff_lattice_measureReal_of_step_lt`,
  `isCarlesonMeasure_iff_lattice_of_lt_div_sqrt`,
  `isVanishingCarlesonMeasure_iff_lattice_of_lt_div_sqrt`: `n = 2` counterexample and sharp
  repairs (`n ≤ 1` and `0 < δ < 2 * r / √(2n)`).

## Source correspondence

From `Pluriharmonic-Fock-spaces.tex` (`arXiv:2605.23256`,
Subsection 2.4, L259–372): `tm:characterization-of-Carleson-measures`,
`thm:vanishing-Fock-Carleson-measures`, and the Lattice Corollary.

## Formalization Notes

The Lattice Corollary (`L366–372`) claims lattice characterization on `r ℤ^{2n}` for all `n`.
Since the covering radius of `r ℤ^{2n}` is `r √(2n) / 2 ≥ r` for `n ≥ 2`, a locally finite
measure supported at half-integer shifts in `ℂ²` vanishes on all unit `ℤ⁴`-balls yet is not
`p`-Carleson (`exists_locallyFinite_lattice_zero_not_carleson_dim2`). Sharp repairs hold for
`n ≤ 1` and for step `0 < δ < 2 * r / √(2n)` (or `n = 0`).
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate

namespace Papers.arxiv_2605_23256

/-! ### 1. $p$-Carleson Measures and Normalized Fock Test Functions -/

/-- A nonnegative Borel measure `μ` on `ℂⁿ` is a **`p`-Carleson measure** for `PH^p_α(ℂⁿ)`
if there exists `C > 0` controlling the weighted `L^p(μ)` norm by `C * ‖f‖_{p,α}`. -/
@[expose] def IsCarlesonMeasure (α p : ℝ) (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℂ (Fin n) → ℂ,
    IsPluriharmonic f → MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n) →
    (∫⁻ z, ENNReal.ofReal ((‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n)

/-- Unfolding formula for `IsCarlesonMeasure`. -/
theorem isCarlesonMeasure_def (α p : ℝ) (n : ℕ) (μ : Measure (EuclideanSpace ℂ (Fin n))) :
    IsCarlesonMeasure α p n μ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℂ (Fin n) → ℂ,
        IsPluriharmonic f → MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n) →
        (∫⁻ z, ENNReal.ofReal ((‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ) ^ (1 / p) ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) := Iff.rfl

private lemma continuous_weighted_rpow {α p : ℝ} (hp : 0 < p) {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : Continuous f) :
    Continuous fun z ↦ (‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p :=
  (hf.norm.mul (Real.continuous_exp.comp
    ((continuous_norm.pow 2).neg.div_const (2 * α)))).rpow_const fun _ ↦ Or.inr hp.le

/-- Weighted `p`-integrability against `μ` for pluriharmonic `f ∈ L^p_α` (`0 < p`). -/
theorem integrable_weighted_rpow_of_isCarlesonMeasure {α p : ℝ} (hp : 0 < p) {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsCarlesonMeasure α p n μ)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : IsPluriharmonic f)
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    Integrable (fun z ↦ (‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) μ := by
  obtain ⟨C, -, hC⟩ := hμ
  have hlt_pow := (hC f hf hm).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.eLpNorm_lt_top)
  have hlt : (∫⁻ z, ENNReal.ofReal ((‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ) < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hlt_pow; exact lt_irrefl ⊤ hlt_pow
  refine ⟨(continuous_weighted_rpow hp hf.continuous).aestronglyMeasurable, ?_⟩
  simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) p)] using hlt

/-- Finite `ℝ`-valued integral characterization of `IsCarlesonMeasure` (`0 < p`). -/
theorem isCarlesonMeasure_iff_integral {α p : ℝ} (hp : 0 < p) {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} :
    IsCarlesonMeasure α p n μ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℂ (Fin n) → ℂ,
        IsPluriharmonic f → MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n) →
        Integrable (fun z ↦ (‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) μ ∧
          (∫ z, (‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p ∂μ) ^ (1 / p) ≤
            C * (eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n)).toReal := by
  have hbr : ∀ {C : ℝ} {f : EuclideanSpace ℂ (Fin n) → ℂ}, 0 ≤ C →
      MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n) →
      Integrable (fun z ↦ (‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) μ →
      ((∫ z, (‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p ∂μ) ^ (1 / p) ≤
        C * (eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n)).toReal ↔
      (∫⁻ z, ENNReal.ofReal ((‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ) ^ (1 / p) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n)) := by
    intro C f hC hm hint
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity),
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
      ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hm.eLpNorm_lt_top.ne]
  refine ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun f hf hm ↦ ?_⟩, fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun f hf hm ↦ ?_⟩⟩
  · have hint := integrable_weighted_rpow_of_isCarlesonMeasure hp ⟨C, hC, h⟩ hf hm
    exact ⟨hint, (hbr hC.le hm hint).mpr (h f hf hm)⟩
  · exact (hbr hC.le hm (h f hf hm).1).mp (h f hf hm).2

/-- Normalized Fock test kernel `z ↦ exp (⟪a, z⟫_ℂ / α - ‖a‖ ^ 2 / (2 * α))`. -/
@[expose] def testKernel (α : ℝ) {n : ℕ} (a z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  Complex.exp (⟪a, z⟫_ℂ / (α : ℂ) - ((‖a‖ ^ 2 / (2 * α) : ℝ) : ℂ))

/-- `testKernel α a` is entire (`Differentiable ℂ`) on `EuclideanSpace ℂ (Fin n)`. -/
theorem differentiable_testKernel (α : ℝ) {n : ℕ} (a : EuclideanSpace ℂ (Fin n)) :
    Differentiable ℂ (testKernel α a) := by
  have h : testKernel α a = fun z ↦
      Complex.exp ((innerSL ℂ a) z * ((α : ℂ)⁻¹) - ((‖a‖ ^ 2 / (2 * α) : ℝ) : ℂ)) := by
    ext z; simp [testKernel, div_eq_mul_inv]
  rw [h]; exact (((innerSL ℂ a).differentiable.mul_const _).sub (differentiable_const _)).cexp

/-- `testKernel α a` is pluriharmonic on `EuclideanSpace ℂ (Fin n)`. -/
theorem isPluriharmonic_testKernel (α : ℝ) {n : ℕ} (a : EuclideanSpace ℂ (Fin n)) :
    IsPluriharmonic (testKernel α a) :=
  isPluriharmonic_of_differentiable (differentiable_testKernel α a)

/-- Exact Gaussian-weighted modulus of `testKernel α a`. -/
theorem norm_testKernel_mul_weight (α : ℝ) {n : ℕ} (a z : EuclideanSpace ℂ (Fin n)) :
    ‖testKernel α a z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α)) = Real.exp (-‖z - a‖ ^ 2 / (2 * α)) := by
  rw [testKernel, Complex.norm_exp, ← Real.exp_add]; congr 1
  have hre : (⟪a, z⟫_ℂ / (α : ℂ) - ((‖a‖ ^ 2 / (2 * α) : ℝ) : ℂ)).re =
      (⟪a, z⟫_ℂ).re / α - ‖a‖ ^ 2 / (2 * α) := by
    rw [Complex.sub_re, Complex.div_ofReal_re, Complex.ofReal_re]
  have hsq : ‖z - a‖ ^ 2 = ‖z‖ ^ 2 - 2 * (⟪a, z⟫_ℂ).re + ‖a‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ) z a, ← inner_conj_symm a z, RCLike.re_to_complex, Complex.conj_re]
  rw [hre, hsq]; by_cases hα : α = 0 <;> simp [hα]; field_simp [hα]; ring

private lemma exp_mul_measure_ball_le_testKernel_lintegral {α p r : ℝ} (hα : 0 < α) (hp : 0 < p)
    (hr : 0 < r) {n : ℕ} (a : EuclideanSpace ℂ (Fin n)) (μ : Measure (EuclideanSpace ℂ (Fin n))) :
    ENNReal.ofReal (Real.exp (-p * r ^ 2 / (2 * α))) * μ (ball a r) ≤
      ∫⁻ z, ENNReal.ofReal ((‖testKernel α a z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ := by
  rw [← setLIntegral_const]
  refine (setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  rw [norm_testKernel_mul_weight, ← Real.exp_mul]
  have hza : ‖z - a‖ ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hr, ← dist_eq_norm]; exact (mem_ball.mp hz).le)
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  rw [show (-‖z - a‖ ^ 2 / (2 * α)) * p = -p * ‖z - a‖ ^ 2 / (2 * α) by ring]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- Every `testKernel α a` has unit norm in `L^p_α(ℂⁿ)` (`0 < α`, `0 < p`). -/
theorem eLpNorm_testKernel_eq_one {α p : ℝ} (hα : 0 < α) (hp : 0 < p) {n : ℕ}
    (a : EuclideanSpace ℂ (Fin n)) :
    eLpNorm (testKernel α a) (ENNReal.ofReal p) (gaussianMeasure α p n) = 1 := by
  have hmeas : AEStronglyMeasurable (testKernel α a) (gaussianMeasure α p n) :=
    (differentiable_testKernel α a).continuous.aestronglyMeasurable
  have hpow : eLpNorm (testKernel α a) (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p = 1 := by
    rw [eLpNorm_rpow_gaussianMeasure_eq_lintegral hα hp hmeas]
    have heq : (fun z : EuclideanSpace ℂ (Fin n) ↦
        ENNReal.ofReal (‖testKernel α a z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α)))) =
        fun z ↦ ENNReal.ofReal (Real.exp (-p * ‖z + (-a)‖ ^ 2 / (2 * α))) := by
      ext z; rw [← norm_mul_gaussianWeight_rpow, norm_testKernel_mul_weight, ← Real.exp_mul,
        ← sub_eq_add_neg]; exact congrArg (fun t ↦ ENNReal.ofReal (Real.exp t)) (by ring)
    rw [heq, lintegral_add_right_eq_self (fun w : EuclideanSpace ℂ (Fin n) ↦
        ENNReal.ofReal (Real.exp (-p * ‖w‖ ^ 2 / (2 * α)))) (-a),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hdens : (fun w : EuclideanSpace ℂ (Fin n) ↦
        ENNReal.ofReal ((p / (2 * Real.pi * α)) ^ n) *
          ENNReal.ofReal (Real.exp (-p * ‖w‖ ^ 2 / (2 * α)))) = gaussianDensity α p n := by
      ext w; rw [← ENNReal.ofReal_mul (by positivity), gaussianDensity_apply]
    rw [hdens, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← gaussianMeasure_def, gaussianMeasure_univ hα hp n]
  have hr := congrArg (fun x : ℝ≥0∞ ↦ x ^ (1 / p)) hpow
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one, ENNReal.one_rpow] at hr

/-- Every `testKernel α a` lies in `L^p(gaussianMeasure α p n)` (`0 < α`, `0 < p`). -/
theorem memLp_testKernel {α p : ℝ} (hα : 0 < α) (hp : 0 < p) {n : ℕ}
    (a : EuclideanSpace ℂ (Fin n)) :
    MemLp (testKernel α a) (ENNReal.ofReal p) (gaussianMeasure α p n) := by
  rw [MemLp, eLpNorm_testKernel_eq_one hα hp a]; exact ENNReal.one_lt_top

/-- Whenever `‖a m‖ → ∞`, `testKernel α (a m) → 0` uniformly on every compact `K ⊆ ℂⁿ`. -/
theorem tendstoUniformlyOn_testKernel {α : ℝ} (hα : 0 < α) {n : ℕ}
    {a : ℕ → EuclideanSpace ℂ (Fin n)} (ha : Tendsto (fun m ↦ ‖a m‖) atTop atTop)
    {K : Set (EuclideanSpace ℂ (Fin n))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun m ↦ testKernel α (a m)) (fun _ ↦ 0) atTop K := by
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall 0; set R : ℝ := max R₀ 0
  have hKR : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz ↦
    (mem_closedBall_zero_iff.mp (hKR₀ hz)).trans (le_max_left _ _)
  have hsub : Tendsto (fun m ↦ ‖a m‖ - R) atTop atTop := tendsto_atTop_atTop.mpr fun B ↦ by
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp ha) (B + R)
    exact ⟨N, fun m hm ↦ by linarith [hN m hm]⟩
  have hdiv : Tendsto (fun m ↦ (‖a m‖ - R) ^ 2 / (2 * α)) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp hsub).atTop_div_const (by positivity)
  have htend_exp : Tendsto (fun m ↦ Real.exp (R ^ 2 / (2 * α) - (‖a m‖ - R) ^ 2 / (2 * α)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun M ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp hdiv) (R ^ 2 / (2 * α) - M))
      exact eventually_atTop.mpr ⟨N, fun m hm ↦ by linarith [hN m hm]⟩)
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [htend_exp.eventually (gt_mem_nhds hε)] with m hm z hz
  rw [dist_zero_left, testKernel, Complex.norm_exp]
  have hcs : (⟪a m, z⟫_ℂ).re ≤ ‖a m‖ * R := (Complex.re_le_norm _).trans
    ((norm_inner_le_norm (a m) z).trans (mul_le_mul_of_nonneg_left (hKR z hz) (norm_nonneg _)))
  have hre : (⟪a m, z⟫_ℂ / (α : ℂ) - ((‖a m‖ ^ 2 / (2 * α) : ℝ) : ℂ)).re ≤
      R ^ 2 / (2 * α) - (‖a m‖ - R) ^ 2 / (2 * α) := by
    rw [Complex.sub_re, Complex.div_ofReal_re, Complex.ofReal_re]
    refine (sub_le_sub_right (div_le_div_of_nonneg_right hcs hα.le) _).trans_eq ?_
    field_simp [hα.ne']; ring
  exact (Real.exp_le_exp.mpr hre).trans_lt hm

/-! ### 2. Rectangular Lattice Coverings, Bounded Overlap, and Cocompactness -/

/-- Rectangular lattice point in `EuclideanSpace ℂ (Fin n)` of step `δ`. -/
@[expose] def latticePoint (n : ℕ) (δ : ℝ) (k : Fin n → ℤ × ℤ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ ⟨δ * (k j).1, δ * (k j).2⟩)

@[simp] theorem latticePoint_re (n : ℕ) (δ : ℝ) (k : Fin n → ℤ × ℤ) (j : Fin n) :
    (latticePoint n δ k j).re = δ * (k j).1 := rfl

@[simp] theorem latticePoint_im (n : ℕ) (δ : ℝ) (k : Fin n → ℤ × ℤ) (j : Fin n) :
    (latticePoint n δ k j).im = δ * (k j).2 := rfl

/-- Every `z ∈ ℂⁿ` lies within distance `δ * √(2n) / 2` of some step-`δ` lattice point. -/
theorem exists_dist_latticePoint_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (z : EuclideanSpace ℂ (Fin n)) :
    ∃ k : Fin n → ℤ × ℤ, dist z (latticePoint n δ k) ≤ δ * Real.sqrt (2 * n) / 2 := by
  let k : Fin n → ℤ × ℤ := fun j ↦ (round ((z j).re / δ), round ((z j).im / δ))
  refine ⟨k, le_of_sq_le_sq ?_ (by positivity)⟩
  have hhalf : ∀ (u : ℝ) (m : ℤ), |u / δ - m| ≤ 1 / 2 → (u - δ * m) ^ 2 ≤ δ ^ 2 / 4 :=
    fun u m h1 ↦ by
      have h2 : (u / δ - m) ^ 2 ≤ (1 / 2) ^ 2 :=
        sq_le_sq.mpr (h1.trans_eq (abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).symm)
      rw [show u - δ * m = δ * (u / δ - m) by field_simp [hδ.ne'], mul_pow]; nlinarith [sq_nonneg δ]
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  calc (∑ j : Fin n, ‖(z - latticePoint n δ k) j‖ ^ 2)
      ≤ ∑ _j : Fin n, (δ ^ 2 / 2) := Finset.sum_le_sum fun j _ ↦ by
        have hre := hhalf (z j).re (k j).1 (abs_sub_round _)
        have him := hhalf (z j).im (k j).2 (abs_sub_round _)
        rw [PiLp.sub_apply, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, Complex.sub_re,
          Complex.sub_im, latticePoint_re, latticePoint_im]; linarith
    _ = (δ * Real.sqrt (2 * n) / 2) ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow, mul_pow,
          Real.sq_sqrt (by positivity)]; ring

/-- Covering property of step-`δ` lattice balls `B(z_k, r)` when `n = 0` or `δ * √(2n) / 2 < r`. -/
theorem iUnion_ball_latticePoint_eq_univ {n : ℕ} {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hstep : n = 0 ∨ δ * Real.sqrt (2 * n) / 2 < r) :
    ⋃ k : Fin n → ℤ × ℤ, ball (latticePoint n δ k) r = univ := by
  refine eq_univ_iff_forall.mpr fun z ↦ mem_iUnion.mpr ?_
  obtain ⟨k, hk⟩ := exists_dist_latticePoint_le hδ z; refine ⟨k, mem_ball.mpr ?_⟩
  rcases hstep with rfl | hlt
  · simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero, zero_div] at hk; exact hk.trans_lt hr
  · exact hk.trans_lt hlt

private def latticeBallCoverFinset (n : ℕ) (δ R : ℝ) (w : EuclideanSpace ℂ (Fin n)) :
    Finset (Fin n → ℤ × ℤ) :=
  let K : ℕ := Nat.ceil (R / δ)
  Fintype.piFinset fun j ↦
    Finset.Icc (⌊(w j).re / δ⌋ - (K : ℤ)) (⌊(w j).re / δ⌋ + (K : ℤ)) ×ˢ
      Finset.Icc (⌊(w j).im / δ⌋ - (K : ℤ)) (⌊(w j).im / δ⌋ + (K : ℤ))

private lemma mem_latticeBallCoverFinset_of_mem_ball {n : ℕ} {δ R : ℝ} (hδ : 0 < δ)
    {w : EuclideanSpace ℂ (Fin n)} {k : Fin n → ℤ × ℤ} (hw : w ∈ ball (latticePoint n δ k) R) :
    k ∈ latticeBallCoverFinset n δ R w := by
  rw [latticeBallCoverFinset, Fintype.mem_piFinset]; intro j
  have hdist : ‖w j - latticePoint n δ k j‖ < R :=
    (PiLp.norm_apply_le (w - latticePoint n δ k) j).trans_lt
      (by simpa [mem_ball, dist_eq_norm] using hw)
  have hmem : ∀ (u : ℝ) (m : ℤ), |u - δ * m| < R →
      m ∈ Finset.Icc (⌊u / δ⌋ - (Nat.ceil (R / δ) : ℤ)) (⌊u / δ⌋ + (Nat.ceil (R / δ) : ℤ)) :=
    fun u m hu ↦ by
      have hm : |u / δ - m| < (Nat.ceil (R / δ) : ℝ) := by
        rw [show u / δ - m = (u - δ * m) / δ by field_simp [hδ.ne'], abs_div, abs_of_pos hδ]
        exact ((div_lt_div_iff_of_pos_right hδ).mpr hu).trans_le (Nat.le_ceil _)
      rw [abs_sub_lt_iff] at hm
      have hlo : (⌊u / δ⌋ - (Nat.ceil (R / δ) : ℤ) : ℤ) < m := by
        rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith [Int.floor_le (u / δ)]
      have hhi : m < ⌊u / δ⌋ + (Nat.ceil (R / δ) : ℤ) + 1 := by
        rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith [Int.lt_floor_add_one (u / δ)]
      exact Finset.mem_Icc.mpr ⟨hlo.le, by omega⟩
  exact Finset.mem_product.mpr
    ⟨hmem _ _ ((Complex.abs_re_le_norm (w j - latticePoint n δ k j)).trans_lt hdist),
     hmem _ _ ((Complex.abs_im_le_norm (w j - latticePoint n δ k j)).trans_lt hdist)⟩

/-- Finiteness of the set of lattice points whose `R`-ball contains `w` (`0 < δ`). -/
theorem finite_mem_ball_latticePoint {n : ℕ} {δ R : ℝ} (hδ : 0 < δ)
    (w : EuclideanSpace ℂ (Fin n)) :
    {k : Fin n → ℤ × ℤ | w ∈ ball (latticePoint n δ k) R}.Finite :=
  (latticeBallCoverFinset n δ R w).finite_toSet.subset fun _ hk ↦
    mem_latticeBallCoverFinset_of_mem_ball hδ hk

/-- Explicit uniform overlap bound on the number of lattice `R`-balls containing any `w ∈ ℂⁿ`. -/
theorem ncard_mem_ball_latticePoint_le {n : ℕ} {δ R : ℝ} (hδ : 0 < δ)
    (w : EuclideanSpace ℂ (Fin n)) :
    {k : Fin n → ℤ × ℤ | w ∈ ball (latticePoint n δ k) R}.ncard ≤
      ((2 * Nat.ceil (R / δ) + 1) ^ 2) ^ n := by
  refine (Set.ncard_le_ncard (fun _ hk ↦ mem_latticeBallCoverFinset_of_mem_ball hδ hk)
    (latticeBallCoverFinset n δ R w).finite_toSet).trans ?_
  rw [Set.ncard_coe_finset, latticeBallCoverFinset, Fintype.card_piFinset]
  have hcard : ∀ (a : ℤ) (K : ℕ), (Finset.Icc (a - (K : ℤ)) (a + (K : ℤ))).card = 2 * K + 1 :=
    fun a K ↦ by rw [Int.card_Icc, show a + K + 1 - (a - K) = ((2 * K + 1 : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  simp_rw [Finset.card_product, hcard, ← sq, Finset.prod_const, Finset.card_fin, le_rfl]

/-- Bounded overlap property for the `2 * r`-balls centered on `latticePoint n δ`. -/
theorem exists_bounded_overlap_latticePoint (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    ∃ M : ℕ, 0 < M ∧
      (∀ w : EuclideanSpace ℂ (Fin n),
        {k : Fin n → ℤ × ℤ | w ∈ ball (latticePoint n δ k) (2 * r)}.Finite) ∧
      (∀ w : EuclideanSpace ℂ (Fin n),
        {k : Fin n → ℤ × ℤ | w ∈ ball (latticePoint n δ k) (2 * r)}.ncard ≤ M) :=
  ⟨((2 * Nat.ceil (2 * r / δ) + 1) ^ 2) ^ n, by positivity,
    fun w ↦ finite_mem_ball_latticePoint hδ w, fun w ↦ ncard_mem_ball_latticePoint_le hδ w⟩

private lemma tsum_setLIntegral_ball_latticePoint_le {n : ℕ} {δ R : ℝ} (hδ : 0 < δ)
    (M : ℕ) (hM : ∀ w : EuclideanSpace ℂ (Fin n),
      {k : Fin n → ℤ × ℤ | w ∈ ball (latticePoint n δ k) R}.ncard ≤ M)
    (S : Set (Fin n → ℤ × ℤ)) {F : EuclideanSpace ℂ (Fin n) → ℝ≥0∞} (hF : Measurable F) :
    (∑' k : S, ∫⁻ w in ball (latticePoint n δ k.1) R, F w) ≤ (M : ℝ≥0∞) * ∫⁻ w, F w := by
  have h_ind : ∀ k : S, (∫⁻ w in ball (latticePoint n δ k.1) R, F w) =
      ∫⁻ w, (ball (latticePoint n δ k.1) R).indicator F w :=
    fun k ↦ (lintegral_indicator measurableSet_ball F).symm
  simp_rw [h_ind]
  rw [← lintegral_tsum fun k ↦ (hF.indicator measurableSet_ball).aemeasurable,
    ← lintegral_const_mul _ hF]
  refine lintegral_mono fun w ↦ ?_
  have hTfin := finite_mem_ball_latticePoint hδ w (R := R)
  let T_sub : Set S := {k : S | w ∈ ball (latticePoint n δ k.1) R}
  have hT_sub_fin : T_sub.Finite := hTfin.preimage Subtype.coe_injective.injOn
  have hT_sub_ncard : T_sub.ncard ≤ M :=
    (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h ↦ h)
      Subtype.coe_injective.injOn hTfin).trans (hM w)
  have hsum_eq : (∑' k : S, (ball (latticePoint n δ k.1) R).indicator F w) =
      ∑ k ∈ hT_sub_fin.toFinset, F w := by
    rw [tsum_eq_sum (s := hT_sub_fin.toFinset)]
    · exact Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem
        (s := ball (latticePoint n δ k.1) R) (hT_sub_fin.mem_toFinset.mp hk) F
    · exact fun k hk ↦ Set.indicator_of_notMem
        (s := ball (latticePoint n δ k.1) R) (mt hT_sub_fin.mem_toFinset.mpr hk) F
  rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hT_sub_fin]; gcongr

/-- Along `cofinite`, the step-`δ` lattice points `latticePoint n δ k` tend to `cocompact`. -/
theorem tendsto_cocompact_latticePoint (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (latticePoint n δ) cofinite (cocompact (EuclideanSpace ℂ (Fin n))) := by
  rw [← Metric.cobounded_eq_cocompact,
    (Metric.hasBasis_cobounded_compl_closedBall 0).tendsto_right_iff]
  intro R _; rw [Filter.eventually_cofinite]
  refine (finite_mem_ball_latticePoint hδ (0 : EuclideanSpace ℂ (Fin n)) (R := max R 0 + 1)).subset
    fun k hk ↦ ?_
  simp only [mem_ofPred_eq, mem_compl_iff, not_not, mem_closedBall_zero_iff] at hk
  simpa only [mem_ofPred_eq, mem_ball, dist_zero_left] using
    hk.trans_lt (lt_add_of_le_of_pos (le_max_left R 0) one_pos)

/-! ### 3. Characterization of $p$-Carleson Measures (`tm:characterization-of-Carleson-measures`) -/

private lemma add_conj_weighted_rpow_le {p : ℝ} (hp : 0 < p) (a b : ℂ) (w : ℝ) (hw : 0 ≤ w) :
    ENNReal.ofReal ((‖a + conj b‖ * w) ^ p) ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
      (ENNReal.ofReal ((‖a‖ * w) ^ p) + ENNReal.ofReal ((‖b‖ * w) ^ p)) := by
  have htri : ‖a + conj b‖ * w ≤ 2 * max (‖a‖ * w) (‖b‖ * w) := by
    have hle := mul_le_mul_of_nonneg_right (norm_add_le a (conj b)) hw
    rw [Complex.norm_conj, add_mul] at hle
    linarith [le_max_left (‖a‖ * w) (‖b‖ * w), le_max_right (‖a‖ * w) (‖b‖ * w)]
  have hrpow : (‖a + conj b‖ * w) ^ p ≤ (2 : ℝ) ^ p * ((‖a‖ * w) ^ p + (‖b‖ * w) ^ p) := by
    refine (Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) hw) htri hp.le).trans ?_
    rw [Real.mul_rpow zero_le_two (le_max_iff.mpr (Or.inl (mul_nonneg (norm_nonneg _) hw)))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total (‖a‖ * w) (‖b‖ * w) with h1 | h1
    · rw [max_eq_right h1]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h1]; exact le_add_of_nonneg_right (by positivity)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hrpow

private lemma setLIntegral_isPluriharmonic_le {α p K_h : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (hK_h : 0 ≤ K_h) {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))}
    {s : Set (EuclideanSpace ℂ (Fin n))} (hs : MeasurableSet s)
    (hholo : ∀ u : EuclideanSpace ℂ (Fin n) → ℂ, Differentiable ℂ u →
      (∫⁻ z in s, ENNReal.ofReal ((‖u z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ) ≤
        ENNReal.ofReal K_h * eLpNorm u (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : IsPluriharmonic f)
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    (∫⁻ z in s, ENNReal.ofReal ((‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p * K_h * (((2 : ℝ) ^ n) ^ p + ((2 : ℝ) ^ n + 1) ^ p)) *
        eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨g, h, hg, hh, hh0, hf_fun⟩ := isPluriharmonic_iff_exists_entire.mp hf
  have hf_eq : ∀ z, f z = g z + conj (h z) := fun z ↦ by rw [hf_fun]
  have hmg : Measurable fun z ↦ ENNReal.ofReal ((‖g z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) :=
    ENNReal.continuous_ofReal.measurable.comp
      (continuous_weighted_rpow (α := α) hp0 hg.continuous).measurable
  have hg_pow := ENNReal.rpow_le_rpow
    (eLpNorm_holo_le_of_isPluriharmonic hα hp hg hh hh0 hf_eq hm) hp0.le
  have hh_pow := ENNReal.rpow_le_rpow
    (eLpNorm_antiHolo_le_of_isPluriharmonic hα hp hg hh hh0 hf_eq hm) hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
    at hg_pow hh_pow
  calc (∫⁻ z in s, ENNReal.ofReal ((‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ)
      ≤ ∫⁻ z in s, ENNReal.ofReal ((2 : ℝ) ^ p) *
          (ENNReal.ofReal ((‖g z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) +
            ENNReal.ofReal ((‖h z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p)) ∂μ :=
          setLIntegral_mono' hs fun z _ ↦ by
            rw [hf_eq z]; exact add_conj_weighted_rpow_le hp0 _ _ _ (Real.exp_nonneg _)
    _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
          ((∫⁻ z in s, ENNReal.ofReal ((‖g z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ) +
            (∫⁻ z in s, ENNReal.ofReal ((‖h z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmg]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
          (ENNReal.ofReal K_h * eLpNorm g (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p +
            ENNReal.ofReal K_h * eLpNorm h (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p) := by
          gcongr; exacts [hholo g hg, hholo h hh]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal K_h *
          (ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) *
              eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p +
            ENNReal.ofReal (((2 : ℝ) ^ n + 1) ^ p) *
              eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p) := by
          rw [← mul_add, ← mul_assoc]; gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ p * K_h * (((2 : ℝ) ^ n) ^ p + ((2 : ℝ) ^ n + 1) ^ p)) *
          eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

private lemma exists_ball_le_iff_bddAbove_measureReal {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {ι : Type*} (s : ι → Set X) (hs : ∀ i, μ (s i) ≠ ∞) :
    (∃ C : ℝ, 0 < C ∧ ∀ i, μ (s i) ≤ ENNReal.ofReal C) ↔
      BddAbove (Set.range fun i ↦ μ.real (s i)) := by
  refine ⟨fun ⟨C, hCpos, hC⟩ ↦ ⟨C, ?_⟩,
      fun ⟨B, hB⟩ ↦ ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun i ↦ ?_⟩⟩
  · rintro _ ⟨i, rfl⟩; dsimp only; rw [measureReal_def, ← ENNReal.toReal_ofReal hCpos.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC i)
  · rw [← ofReal_measureReal (hs i)]
    exact ENNReal.ofReal_le_ofReal ((hB ⟨i, rfl⟩).trans (le_max_left _ _))

private lemma step_lt_of_sqrt_add_one (n : ℕ) {r : ℝ} (hr : 0 < r) :
    let δ : ℝ := r / Real.sqrt (2 * n + 1); 0 < δ ∧ (n = 0 ∨ δ * Real.sqrt (2 * n) / 2 < r) := by
  intro δ; refine ⟨div_pos hr (Real.sqrt_pos.mpr (by positivity)), ?_⟩
  rcases eq_or_ne n 0 with rfl | _
  · exact Or.inl rfl
  · right; have hsq := Real.sqrt_lt_sqrt (by positivity) (by linarith : 2 * (n : ℝ) < 2 * n + 1)
    have h1 : δ * Real.sqrt (2 * n) < r := by
      dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      exact mul_lt_mul_of_pos_left hsq hr
    linarith

/-- Explicit ball-measure bound for any `p`-Carleson measure (`0 < α`, `0 < p`). -/
theorem measure_ball_le_of_carleson_const {α p C : ℝ} (hα : 0 < α) (hp : 0 < p) (hC : 0 < C)
    {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))}
    (hcar : ∀ f : EuclideanSpace ℂ (Fin n) → ℂ, IsPluriharmonic f →
      MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n) →
      (∫⁻ z, ENNReal.ofReal ((‖f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ) ^ (1 / p) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n))
    (a : EuclideanSpace ℂ (Fin n)) (r : ℝ) :
    μ (ball a r) ≤ ENNReal.ofReal (C ^ p * Real.exp (p * r ^ 2 / (2 * α))) := by
  have htest := hcar (testKernel α a) (isPluriharmonic_testKernel α a) (memLp_testKernel hα hp a)
  rw [eLpNorm_testKernel_eq_one hα hp a, mul_one] at htest
  have hpow : (∫⁻ z, ENNReal.ofReal ((‖testKernel α a z‖ *
      Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ) ≤ ENNReal.ofReal (C ^ p) := by
    have hr := ENNReal.rpow_le_rpow htest hp.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hC.le hp.le] at hr
  rcases le_or_gt r 0 with hr0 | hr0
  · rw [ball_eq_empty.mpr hr0, measure_empty]; exact bot_le
  have hmul : ENNReal.ofReal (Real.exp (p * r ^ 2 / (2 * α))) *
      (ENNReal.ofReal (Real.exp (-p * r ^ 2 / (2 * α))) * μ (ball a r)) ≤
      ENNReal.ofReal (Real.exp (p * r ^ 2 / (2 * α))) * ENNReal.ofReal (C ^ p) := by
    gcongr; exact (exp_mul_measure_ball_le_testKernel_lintegral hα hp hr0 a μ).trans hpow
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    show p * r ^ 2 / (2 * α) + -p * r ^ 2 / (2 * α) = 0 by ring, Real.exp_zero,
    ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    mul_comm (Real.exp _)] at hmul

private lemma tsum_setLIntegral_ball_holo_le {α p r C : ℝ} (hα : 0 < α) (hp : 0 < p) (hr : 0 < r)
    (hC : 0 ≤ C) {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {μ : Measure (EuclideanSpace ℂ (Fin n))}
    (S : Set (Fin n → ℤ × ℤ)) (hS : ∀ k ∈ S, μ (ball (latticePoint n δ k) r) ≤ ENNReal.ofReal C)
    (M : ℕ) (hM : ∀ w : EuclideanSpace ℂ (Fin n),
      {k : Fin n → ℤ × ℤ | w ∈ ball (latticePoint n δ k) (2 * r)}.ncard ≤ M)
    {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg : Differentiable ℂ g) :
    (∑' k : S, ∫⁻ z in ball (latticePoint n δ k.1) r,
        ENNReal.ofReal ((‖g z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ) ≤
      ENNReal.ofReal (C * (pointEvalEntireConst n p α r / r ^ (2 * n)) * M *
          (2 * Real.pi * α / p) ^ n) *
        eLpNorm g (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p := by
  let F : EuclideanSpace ℂ (Fin n) → ℝ≥0∞ :=
    fun w ↦ ENNReal.ofReal (‖g w‖ ^ p * Real.exp (-p * ‖w‖ ^ 2 / (2 * α)))
  have hFeq : F = fun z ↦ ENNReal.ofReal ((‖g z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) := by
    ext z; dsimp [F]; rw [norm_mul_gaussianWeight_rpow]
  have hF_meas : Measurable F := by
    rw [hFeq]; exact ENNReal.continuous_ofReal.measurable.comp
      (continuous_weighted_rpow (α := α) hp hg.continuous).measurable
  simp_rw [← hFeq]
  let K_pe : ℝ := pointEvalEntireConst n p α r / r ^ (2 * n)
  have hK_pe_nn : 0 ≤ K_pe := div_nonneg (pointEvalEntireConst_pos n p α r).le (pow_nonneg hr.le _)
  have hterm : ∀ k : S, (∫⁻ z in ball (latticePoint n δ k.1) r, F z ∂μ) ≤
      ENNReal.ofReal C * ENNReal.ofReal K_pe * ∫⁻ w in ball (latticePoint n δ k.1) (2 * r), F w :=
    fun k ↦ by
      have hint_ball := integrableOn_weighted_rpow_ball_of_continuousOn α hp
        (latticePoint n δ k.1) (2 * r) hg.continuous.continuousOn
      have hpt : ∀ z ∈ ball (latticePoint n δ k.1) r,
          F z ≤ ENNReal.ofReal K_pe *
            ∫⁻ w in ball (latticePoint n δ k.1) (2 * r), F w := fun z hz ↦ by
        have hsub : ball z r ⊆ ball (latticePoint n δ k.1) (2 * r) := fun w hw ↦ by
          rw [mem_ball] at hw hz ⊢; linarith [dist_triangle w z (latticePoint n δ k.1)]
        have hpe := pointEval_entire_ball_le hp hα hr hr le_rfl z hg
        rw [norm_mul_gaussianWeight_rpow] at hpe
        have hint_le := setIntegral_mono_set hint_ball (ae_of_all _ fun _ ↦
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _)) hsub.eventuallySubset
        have hof := ENNReal.ofReal_le_ofReal
          (hpe.trans (mul_le_mul_of_nonneg_left hint_le hK_pe_nn))
        rwa [ENNReal.ofReal_mul hK_pe_nn,
          ofReal_setIntegral_ball_weighted_rpow_eq_setLIntegral α hp _ _
            hg.continuous.continuousOn] at hof
      refine (setLIntegral_mono' measurableSet_ball hpt).trans ?_
      rw [setLIntegral_const]
      exact (mul_le_mul_of_nonneg_left (hS k.1 k.2) bot_le).trans_eq (by ring)
  have hsum : (∑' k : S, ∫⁻ z in ball (latticePoint n δ k.1) r, F z ∂μ) ≤
      (ENNReal.ofReal C * ENNReal.ofReal K_pe) *
        ∑' k : S, ∫⁻ w in ball (latticePoint n δ k.1) (2 * r), F w := by
    rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum hterm
  have hvol := tsum_setLIntegral_ball_latticePoint_le hδ M hM S hF_meas
  have hglob :=
    setLIntegral_weighted_rpow_le_eLpNorm_rpow hα hp univ hg.continuous.aestronglyMeasurable
  rw [Measure.restrict_univ] at hglob
  calc (∑' k : S, ∫⁻ z in ball (latticePoint n δ k.1) r, F z ∂μ)
      ≤ (ENNReal.ofReal C * ENNReal.ofReal K_pe) * ((M : ℝ≥0∞) *
          (ENNReal.ofReal ((2 * Real.pi * α / p) ^ n) *
            eLpNorm g (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p)) :=
          hsum.trans (by gcongr; exact hvol.trans (by gcongr))
    _ = ((ENNReal.ofReal C * ENNReal.ofReal K_pe * (M : ℝ≥0∞)) *
          ENNReal.ofReal ((2 * Real.pi * α / p) ^ n)) *
          eLpNorm g (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p := by ring
    _ = ENNReal.ofReal (C * K_pe * M * (2 * Real.pi * α / p) ^ n) *
          eLpNorm g (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hC,
            ← ENNReal.ofReal_mul (mul_nonneg hC hK_pe_nn), ← ENNReal.ofReal_mul (by positivity)]

private lemma carleson_bound_of_lattice_bdd {α p r δ C : ℝ} {n : ℕ} (hα : 0 < α) (hp : 1 ≤ p)
    (hr : 0 < r) (hδ : 0 < δ) (hstep : n = 0 ∨ δ * Real.sqrt (2 * n) / 2 < r) (hC : 0 < C)
    {μ : Measure (EuclideanSpace ℂ (Fin n))}
    (hlat : ∀ k : Fin n → ℤ × ℤ, μ (ball (latticePoint n δ k) r) ≤ ENNReal.ofReal C) :
    IsCarlesonMeasure α p n μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨M, -, -, hM⟩ := exists_bounded_overlap_latticePoint n hδ r
  let K_h : ℝ := C * (pointEvalEntireConst n p α r / r ^ (2 * n)) * M * (2 * Real.pi * α / p) ^ n
  have hK_h_nn : 0 ≤ K_h := by have := pointEvalEntireConst_pos n p α r; positivity
  have hholo : ∀ u : EuclideanSpace ℂ (Fin n) → ℂ, Differentiable ℂ u →
      (∫⁻ z in univ, ENNReal.ofReal ((‖u z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ) ≤
        ENNReal.ofReal K_h *
          eLpNorm u (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p := fun u hu ↦ by
    have huniv : univ = ⋃ k : (univ : Set (Fin n → ℤ × ℤ)), ball (latticePoint n δ k.1) r := by
      rw [← iUnion_ball_latticePoint_eq_univ hδ hr hstep, iUnion_coe_set]; ext z; simp
    have hl : (∫⁻ z in univ, ENNReal.ofReal ((‖u z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ) ≤
        ∑' k : (univ : Set (Fin n → ℤ × ℤ)),
          ∫⁻ z in ball (latticePoint n δ k.1) r,
            ENNReal.ofReal ((‖u z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ := by
      conv_lhs => rw [huniv]
      exact lintegral_iUnion_le (fun k : (univ : Set (Fin n → ℤ × ℤ)) ↦
        ball (latticePoint n δ k.1) r) _
    exact hl.trans
      (tsum_setLIntegral_ball_holo_le hα hp0 hr hC.le hδ univ (fun k _ ↦ hlat k) M hM hu)
  let K_tot : ℝ := (2 : ℝ) ^ p * K_h * (((2 : ℝ) ^ n) ^ p + ((2 : ℝ) ^ n + 1) ^ p)
  refine ⟨max (K_tot ^ (1 / p)) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun f hf hm ↦ ?_⟩
  have hlint := setLIntegral_isPluriharmonic_le hα hp hK_h_nn MeasurableSet.univ hholo hf hm
  rw [Measure.restrict_univ] at hlint
  have hrpow := ENNReal.rpow_le_rpow hlint (one_div_nonneg.mpr hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp0.le)] at hrpow
  exact hrpow.trans (by gcongr; exact le_max_left _ _)

/-- **Lattice characterization of `p`-Carleson measures** for step `0 < δ` satisfying
`n = 0 ∨ δ * √(2n) / 2 < r` (`1 ≤ p`, `0 < α`, `0 < r`). -/
theorem isCarlesonMeasure_iff_lattice_of_step_lt {α p r δ : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (hr : 0 < r) (hδ : 0 < δ) {n : ℕ} (hstep : n = 0 ∨ δ * Real.sqrt (2 * n) / 2 < r)
    {μ : Measure (EuclideanSpace ℂ (Fin n))} :
    IsCarlesonMeasure α p n μ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ k : Fin n → ℤ × ℤ, μ (ball (latticePoint n δ k) r) ≤ ENNReal.ofReal C :=
  ⟨fun ⟨C, hCpos, hC⟩ ↦ ⟨C ^ p * Real.exp (p * r ^ 2 / (2 * α)), by positivity, fun k ↦
    measure_ball_le_of_carleson_const hα (zero_lt_one.trans_le hp) hCpos hC (latticePoint n δ k) r⟩,
    fun ⟨_, hCpos, hC⟩ ↦ carleson_bound_of_lattice_bdd hα hp hr hδ hstep hCpos hC⟩

/-- **Carleson characterization (`tm:characterization-of-Carleson-measures`)**: for `p ≥ 1`,
`α > 0`, `r > 0`, `μ` is a `p`-Carleson measure iff `μ (ball a r)` is uniformly bounded over
`a ∈ ℂⁿ`. -/
theorem isCarlesonMeasure_iff_bddAbove_ball {α p r : ℝ} (hα : 0 < α) (hp : 1 ≤ p) (hr : 0 < r)
    {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))} :
    IsCarlesonMeasure α p n μ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ a : EuclideanSpace ℂ (Fin n), μ (ball a r) ≤ ENNReal.ofReal C := by
  refine ⟨fun ⟨C, hCpos, hC⟩ ↦ ⟨C ^ p * Real.exp (p * r ^ 2 / (2 * α)), by positivity, fun a ↦
      measure_ball_le_of_carleson_const hα (zero_lt_one.trans_le hp) hCpos hC a r⟩, ?_⟩
  rintro ⟨_, hCpos, hC⟩; obtain ⟨hδ, hstep⟩ := step_lt_of_sqrt_add_one n hr
  exact carleson_bound_of_lattice_bdd hα hp hr hδ hstep hCpos (fun k ↦ hC _)

/-- Finite `ℝ`-valued `BddAbove` characterization of `p`-Carleson measures for locally finite
Borel measures (`tm:characterization-of-Carleson-measures`). -/
theorem isCarlesonMeasure_iff_bddAbove_measureReal_ball {α p r : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (hr : 0 < r) {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))} [IsLocallyFiniteMeasure μ] :
    IsCarlesonMeasure α p n μ ↔
      BddAbove (Set.range fun a : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball a r)) := by
  rw [isCarlesonMeasure_iff_bddAbove_ball hα hp hr]
  exact exists_ball_le_iff_bddAbove_measureReal μ (fun a ↦ ball a r) fun a ↦
    ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall a r).measure_lt_top).ne

/-! ### 4. Vanishing $p$-Carleson Measures (`thm:vanishing-Fock-Carleson-measures`) -/

/-- A nonnegative Borel measure `μ` on `ℂⁿ` is a **vanishing `p`-Carleson measure** if every
pluriharmonic sequence bounded in `L^p_α(ℂⁿ)` converging uniformly to `0` on compacta satisfies
`∫ |f_m(z) exp (-‖z‖^2/(2α))|^p dμ → 0`. -/
@[expose] def IsVanishingCarlesonMeasure (α p : ℝ) (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) : Prop :=
  ∀ f : ℕ → EuclideanSpace ℂ (Fin n) → ℂ,
    (∀ m, IsPluriharmonic (f m)) →
    (∀ m, MemLp (f m) (ENNReal.ofReal p) (gaussianMeasure α p n)) →
    (∃ B : ℝ, ∀ m, eLpNorm (f m) (ENNReal.ofReal p) (gaussianMeasure α p n) ≤ ENNReal.ofReal B) →
    (∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K → TendstoUniformlyOn f (fun _ ↦ 0) atTop K) →
    Tendsto (fun m ↦ ∫⁻ z, ENNReal.ofReal ((‖f m z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ)
      atTop (𝓝 0)

/-- Unfolding formula for `IsVanishingCarlesonMeasure`. -/
theorem isVanishingCarlesonMeasure_def (α p : ℝ) (n : ℕ) (μ : Measure (EuclideanSpace ℂ (Fin n))) :
    IsVanishingCarlesonMeasure α p n μ ↔
      ∀ f : ℕ → EuclideanSpace ℂ (Fin n) → ℂ,
        (∀ m, IsPluriharmonic (f m)) →
        (∀ m, MemLp (f m) (ENNReal.ofReal p) (gaussianMeasure α p n)) →
        (∃ B : ℝ, ∀ m,
          eLpNorm (f m) (ENNReal.ofReal p) (gaussianMeasure α p n) ≤ ENNReal.ofReal B) →
        (∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K →
          TendstoUniformlyOn f (fun _ ↦ 0) atTop K) →
        Tendsto (fun m ↦ ∫⁻ z, ENNReal.ofReal ((‖f m z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ)
          atTop (𝓝 0) := Iff.rfl

/-- Every vanishing `p`-Carleson measure is finite on compact sets (`0 < α`, `0 < p`). -/
theorem isFiniteMeasureOnCompacts_of_isVanishingCarlesonMeasure {α p : ℝ} (hα : 0 < α)
    (hp : 0 < p) {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))}
    (hμ : IsVanishingCarlesonMeasure α p n μ) : IsFiniteMeasureOnCompacts μ := by
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall 0; set R : ℝ := max R₀ 0
  let f : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun m _ ↦ (((1 : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ)
  have hconst : ∀ z : ℂ, eLpNorm (fun _ : EuclideanSpace ℂ (Fin n) ↦ z)
      (ENNReal.ofReal p) (gaussianMeasure α p n) = ‖z‖ₑ := fun z ↦ by
    rw [eLpNorm_const' _ (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
      gaussianMeasure_univ hα hp n, ENNReal.one_rpow, mul_one]
  have hf_bdd : ∃ B : ℝ, ∀ m, eLpNorm (f m) (ENNReal.ofReal p) (gaussianMeasure α p n) ≤
      ENNReal.ofReal B := ⟨1, fun m ↦ by
    rw [hconst, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ (by linarith) (by positivity))⟩
  have hf_unif : ∀ K' : Set (EuclideanSpace ℂ (Fin n)), IsCompact K' →
      TendstoUniformlyOn f (fun _ ↦ 0) atTop K' := fun K' _ ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0)).eventually (gt_mem_nhds hε)]
      with m hm z _; rwa [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have htend := hμ f (fun m ↦ isPluriharmonic_of_differentiable (differentiable_const _))
    (fun m ↦ by rw [MemLp, hconst]; exact eNorm_lt_top) hf_bdd hf_unif
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
  let c : ℝ := ((1 / ((m : ℝ) + 1)) * Real.exp (-R ^ 2 / (2 * α))) ^ p
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (mul_pos (by positivity) (Real.exp_pos _)) _
  have hlow : ENNReal.ofReal c * μ K ≤
      ∫⁻ z, ENNReal.ofReal ((‖f m z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' hK.isClosed.measurableSet fun z hz ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    have hzR : ‖z‖ ≤ R := (mem_closedBall_zero_iff.mp (hKR₀ hz)).trans (le_max_left _ _)
    have hexp : Real.exp (-R ^ 2 / (2 * α)) ≤ Real.exp (-‖z‖ ^ 2 / (2 * α)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (sq_le_sq.mpr
        (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (le_max_right R₀ 0)]; exact hzR)))
        (by positivity))
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hp.le)
    rw [show ‖f m z‖ = 1 / ((m : ℝ) + 1) by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hlt1 : ENNReal.ofReal c * μ K < 1 := hlow.trans_lt hm
  rw [lt_top_iff_ne_top]; intro hKtop
  have hctop : ENNReal.ofReal c ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; exact not_le_of_gt hc_pos
  rw [hKtop, ENNReal.mul_top hctop] at hlt1; exact lt_irrefl ⊤ (lt_trans hlt1 ENNReal.one_lt_top)

/-- **Necessary cocompact decay (`→` direction of `thm:vanishing-Fock-Carleson-measures`)**
without assuming `[IsLocallyFiniteMeasure μ]`. -/
theorem tendsto_ball_cocompact_of_isVanishingCarlesonMeasure {α p r : ℝ} (hα : 0 < α)
    (hp : 0 < p) {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))}
    (hμ : IsVanishingCarlesonMeasure α p n μ) :
    Tendsto (fun z ↦ μ (ball z r)) (cocompact (EuclideanSpace ℂ (Fin n))) (𝓝 0) := by
  by_contra hnot
  rw [← Metric.cobounded_eq_cocompact,
    (Metric.hasBasis_cobounded_compl_closedBall 0).tendsto_iff ENNReal.nhds_zero_basis] at hnot
  push Not at hnot; obtain ⟨ε, hε, hmem⟩ := hnot
  have hex : ∀ m : ℕ, ∃ z : EuclideanSpace ℂ (Fin n), (m : ℝ) < ‖z‖ ∧ ε ≤ μ (ball z r) := fun m ↦ by
    obtain ⟨z, hz1, hz2⟩ := hmem (m : ℝ) trivial
    exact ⟨z, by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hz1, le_of_not_gt hz2⟩
  choose a ha_norm ha_meas using hex
  have ha_top : Tendsto (fun m ↦ ‖a m‖) atTop atTop := tendsto_atTop_atTop.mpr fun B ↦
    ⟨Nat.ceil (max B 0) + 1, fun m hm ↦ by
      have hm' : (Nat.ceil (max B 0) : ℝ) + 1 ≤ m := by exact_mod_cast hm
      linarith [le_max_left B 0, Nat.le_ceil (max B 0), ha_norm m]⟩
  have htend := hμ (fun m ↦ testKernel α (a m)) (fun m ↦ isPluriharmonic_testKernel α (a m))
    (fun m ↦ memLp_testKernel hα hp (a m))
    ⟨1, fun m ↦ by rw [eLpNorm_testKernel_eq_one hα hp (a m), ENNReal.ofReal_one]⟩
    (fun _ hK ↦ tendstoUniformlyOn_testKernel hα ha_top hK)
  rcases le_or_gt r 0 with hr0 | hr0
  · have he := ha_meas 0; rw [ball_eq_empty.mpr hr0, measure_empty] at he; exact not_lt_of_ge he hε
  let δ₀ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-p * r ^ 2 / (2 * α))) * ε
  have hδ₀ : 0 < δ₀ := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hε.ne'
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hδ₀)).exists
  exact lt_irrefl _ (((mul_le_mul_right (ha_meas m) _).trans
    (exp_mul_measure_ball_le_testKernel_lintegral hα hp hr0 (a m) μ)).trans_lt hm)

/-- Every vanishing `p`-Carleson measure is a `p`-Carleson measure (`0 < α`, `1 ≤ p`). -/
theorem IsVanishingCarlesonMeasure.isCarlesonMeasure {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsVanishingCarlesonMeasure α p n μ) :
    IsCarlesonMeasure α p n μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfin := isFiniteMeasureOnCompacts_of_isVanishingCarlesonMeasure hα hp0 hμ
  have htend := tendsto_ball_cocompact_of_isVanishingCarlesonMeasure (r := 1) hα hp0 hμ
  rw [← Metric.cobounded_eq_cocompact,
    (Metric.hasBasis_cobounded_compl_closedBall 0).tendsto_iff ENNReal.nhds_zero_basis] at htend
  obtain ⟨R, _, hR⟩ := htend 1 zero_lt_one
  have hK : μ (closedBall (0 : EuclideanSpace ℂ (Fin n)) (max R 0 + 1)) < ⊤ :=
    hfin.lt_top_of_isCompact (isCompact_closedBall _ _)
  refine (isCarlesonMeasure_iff_bddAbove_ball hα hp one_pos).mpr
    ⟨max (μ.real (closedBall 0 (max R 0 + 1))) 1,
      lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun a ↦ ?_⟩
  by_cases ha : a ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) (max R 0)
  · have hsub : ball a 1 ⊆ closedBall (0 : EuclideanSpace ℂ (Fin n)) (max R 0 + 1) := fun z hz ↦ by
      rw [mem_closedBall_zero_iff, ← sub_add_cancel z a]
      have h1 : ‖z - a‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
      exact (norm_add_le _ _).trans (by linarith [mem_closedBall_zero_iff.mp ha])
    refine (measure_mono hsub).trans ?_; rw [← ofReal_measureReal hK.ne]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · exact (hR a fun hm ↦ ha (closedBall_subset_closedBall (le_max_left R 0) hm)).le.trans
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _))

/-- Finite `ℝ`-valued integral convergence for a vanishing `p`-Carleson measure (`0 < α`,
`1 ≤ p`). -/
theorem tendsto_integral_of_isVanishingCarlesonMeasure {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsVanishingCarlesonMeasure α p n μ)
    {f : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} (hf : ∀ m, IsPluriharmonic (f m))
    (hm : ∀ m, MemLp (f m) (ENNReal.ofReal p) (gaussianMeasure α p n))
    (hbdd : ∃ B : ℝ, ∀ m,
      eLpNorm (f m) (ENNReal.ofReal p) (gaussianMeasure α p n) ≤ ENNReal.ofReal B)
    (hunif : ∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K →
      TendstoUniformlyOn f (fun _ ↦ 0) atTop K) :
    Tendsto (fun m ↦ ∫ z, (‖f m z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p ∂μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp; have hcar := hμ.isCarlesonMeasure hα hp
  have heq : ∀ m, ∫ z, (‖f m z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p ∂μ =
      (∫⁻ z, ENNReal.ofReal ((‖f m z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ).toReal := fun m ↦ by
    have hint := integrable_weighted_rpow_of_isCarlesonMeasure hp0 hcar (hf m) (hm m)
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity),
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
  simp_rw [heq]
  exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hμ f hf hm hbdd hunif)).trans (by simp)

private lemma vanishing_of_lattice_tendsto {α p r δ : ℝ} (hα : 0 < α) (hp : 1 ≤ p) (hr : 0 < r)
    (hδ : 0 < δ) {n : ℕ} (hstep : n = 0 ∨ δ * Real.sqrt (2 * n) / 2 < r)
    {μ : Measure (EuclideanSpace ℂ (Fin n))} [IsLocallyFiniteMeasure μ]
    (hlat : Tendsto (fun k : Fin n → ℤ × ℤ ↦ μ (ball (latticePoint n δ k) r)) cofinite (𝓝 0)) :
    IsVanishingCarlesonMeasure α p n μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨M, -, -, hM⟩ := exists_bounded_overlap_latticePoint n hδ r
  intro f hf_ph hf_lp ⟨B₀, hB₀⟩ hf_unif
  set B : ℝ := max B₀ 0
  let C_holo : ℝ := (pointEvalEntireConst n p α r / r ^ (2 * n)) * M * (2 * Real.pi * α / p) ^ n
  have hC_holo_nn : 0 ≤ C_holo := by
    have := pointEvalEntireConst_pos n p α r; dsimp [C_holo]; positivity
  let C_tot : ℝ := (2 : ℝ) ^ p * C_holo * ((((2 : ℝ) ^ n) ^ p + ((2 : ℝ) ^ n + 1) ^ p) * B ^ p)
  rw [ENNReal.tendsto_atTop_zero]; intro ε hε
  obtain ⟨ε₀, hε₀_pos, hε₀_lt⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal ε₀ < ε := by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
    · refine ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' htop), ?_⟩
      conv_rhs => rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.ne' htop)).mpr
        (half_lt_self (ENNReal.toReal_pos hε.ne' htop))
  let η : ℝ := (ε₀ / 2) / (C_tot + 1)
  have hη : 0 < η := div_pos (half_pos hε₀_pos) (by dsimp [C_tot]; positivity)
  have hS_fin : {k : Fin n → ℤ × ℤ |
      ¬ μ (ball (latticePoint n δ k) r) < ENNReal.ofReal η}.Finite := by
    simpa only [Filter.eventually_cofinite] using
      hlat.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  let S_fin := hS_fin.toFinset
  let K₀ : Set (EuclideanSpace ℂ (Fin n)) := closedBall 0 (∑ k ∈ S_fin, ‖latticePoint n δ k‖ + r)
  have hK₀_comp : IsCompact K₀ := isCompact_closedBall _ _
  have hK₀_fin : μ K₀ < ⊤ := hK₀_comp.measure_lt_top
  let S_tail : Set (Fin n → ℤ × ℤ) := {k | k ∉ S_fin}
  have hS_tail : ∀ k ∈ S_tail, μ (ball (latticePoint n δ k) r) ≤ ENNReal.ofReal η := fun k hk ↦
    le_of_not_gt fun hlt ↦ hk (hS_fin.mem_toFinset.mpr (not_lt.mpr hlt.le))
  have hcover : univ ⊆ K₀ ∪ ⋃ k : S_tail, ball (latticePoint n δ k.1) r := fun z _ ↦ by
    obtain ⟨k, hk⟩ := mem_iUnion.mp
      (by rw [iUnion_ball_latticePoint_eq_univ hδ hr hstep]; exact mem_univ z)
    by_cases hkf : k ∈ S_fin
    · refine Or.inl ?_; rw [mem_closedBall_zero_iff, ← sub_add_cancel z (latticePoint n δ k)]
      have h1 : ‖z - latticePoint n δ k‖ < r := by simpa [mem_ball, dist_eq_norm] using hk
      have hsum_le := Finset.single_le_sum (s := S_fin) (f := fun k ↦ ‖latticePoint n δ k‖)
        (fun _ _ ↦ norm_nonneg _) hkf
      exact (norm_add_le _ _).trans (by linarith)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k, hkf⟩, hk⟩)
  let δ_K : ℝ := ((ε₀ / 2) / (μ.real K₀ + 1)) ^ (1 / p)
  have hδ_K : 0 < δ_K := Real.rpow_pos_of_pos (div_pos (half_pos hε₀_pos) (by positivity)) _
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp (hf_unif K₀ hK₀_comp)) δ_K hδ_K)
  refine ⟨N₀, fun m hm ↦ ?_⟩
  have hhead : (∫⁻ z in K₀, ENNReal.ofReal ((‖f m z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ) ≤
      ENNReal.ofReal (ε₀ / 2) := by
    refine (setLIntegral_mono' hK₀_comp.isClosed.measurableSet
        (g := fun _ ↦ ENNReal.ofReal (δ_K ^ p)) fun z hz ↦ ?_).trans ?_
    · have hfz : ‖f m z‖ < δ_K := by simpa [dist_zero_left] using hN₀ m hm z hz
      have hexp : Real.exp (-‖z‖ ^ 2 / (2 * α)) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
        ((mul_le_of_le_one_right (norm_nonneg _) hexp).trans hfz.le) hp0.le)
    · rw [setLIntegral_const, ← ofReal_measureReal hK₀_fin.ne, ← ENNReal.ofReal_mul (by positivity),
        show δ_K ^ p = (ε₀ / 2) / (μ.real K₀ + 1) by
          dsimp [δ_K]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiv : μ.real K₀ / (μ.real K₀ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc ((ε₀ / 2) / (μ.real K₀ + 1)) * μ.real K₀
          = (ε₀ / 2) * (μ.real K₀ / (μ.real K₀ + 1)) := by ring
        _ ≤ (ε₀ / 2) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = ε₀ / 2 := mul_one _
  have htail_holo : ∀ u : EuclideanSpace ℂ (Fin n) → ℂ, Differentiable ℂ u →
      (∫⁻ z in ⋃ k : S_tail, ball (latticePoint n δ k.1) r,
          ENNReal.ofReal ((‖u z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ) ≤
        ENNReal.ofReal (η * C_holo) * eLpNorm u (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p :=
    fun u hu ↦ (lintegral_iUnion_le _ _).trans (by
      simpa only [C_holo, mul_assoc] using
        tsum_setLIntegral_ball_holo_le hα hp0 hr hη.le hδ S_tail hS_tail M hM hu)
  have htail_f : (∫⁻ z in ⋃ k : S_tail, ball (latticePoint n δ k.1) r,
      ENNReal.ofReal ((‖f m z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ) ≤
      ENNReal.ofReal (ε₀ / 2) := by
    have hBpow : eLpNorm (f m) (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p ≤
        ENNReal.ofReal (B ^ p) := by
      have h1 := ENNReal.rpow_le_rpow
        ((hB₀ m).trans (ENNReal.ofReal_le_ofReal (le_max_left B₀ 0))) hp0.le
      rwa [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le] at h1
    have h1 := setLIntegral_isPluriharmonic_le hα hp (mul_nonneg hη.le hC_holo_nn)
      (MeasurableSet.iUnion fun _ ↦ measurableSet_ball) htail_holo (hf_ph m) (hf_lp m)
    have h2 : ENNReal.ofReal ((2 : ℝ) ^ p * (η * C_holo) *
        (((2 : ℝ) ^ n) ^ p + ((2 : ℝ) ^ n + 1) ^ p)) *
        eLpNorm (f m) (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p ≤
        ENNReal.ofReal ((2 : ℝ) ^ p * (η * C_holo) *
          (((2 : ℝ) ^ n) ^ p + ((2 : ℝ) ^ n + 1) ^ p)) * ENNReal.ofReal (B ^ p) := by gcongr
    refine (h1.trans h2).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (2 : ℝ) ^ p * (η * C_holo) * (((2 : ℝ) ^ n) ^ p + ((2 : ℝ) ^ n + 1) ^ p) * B ^ p =
        η * C_tot by dsimp [C_tot]; ring]
    have hc1 : C_tot / (C_tot + 1) ≤ 1 :=
      (div_le_one (by dsimp [C_tot]; positivity)).mpr (by linarith)
    calc η * C_tot = (ε₀ / 2) * (C_tot / (C_tot + 1)) := by dsimp [η]; ring
      _ ≤ (ε₀ / 2) * 1 := mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = ε₀ / 2 := mul_one _
  calc (∫⁻ z, ENNReal.ofReal ((‖f m z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ)
      ≤ (∫⁻ z in K₀, ENNReal.ofReal ((‖f m z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ) +
          (∫⁻ z in ⋃ k : S_tail, ball (latticePoint n δ k.1) r,
            ENNReal.ofReal ((‖f m z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ) := by
          rw [← setLIntegral_univ]
          exact (lintegral_mono_set hcover).trans (lintegral_union_le _ _ _)
    _ ≤ ENNReal.ofReal (ε₀ / 2) + ENNReal.ofReal (ε₀ / 2) := add_le_add hhead htail_f
    _ = ENNReal.ofReal ε₀ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    _ ≤ ε := hε₀_lt.le

/-- **Lattice characterization of vanishing `p`-Carleson measures** for step `0 < δ` satisfying
`n = 0 ∨ δ * √(2n) / 2 < r` (`1 ≤ p`, `0 < α`, `0 < r`, `[IsLocallyFiniteMeasure μ]`). -/
theorem isVanishingCarlesonMeasure_iff_lattice_of_step_lt {α p r δ : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (hr : 0 < r) (hδ : 0 < δ) {n : ℕ} (hstep : n = 0 ∨ δ * Real.sqrt (2 * n) / 2 < r)
    {μ : Measure (EuclideanSpace ℂ (Fin n))} [IsLocallyFiniteMeasure μ] :
    IsVanishingCarlesonMeasure α p n μ ↔
      Tendsto (fun k : Fin n → ℤ × ℤ ↦ μ (ball (latticePoint n δ k) r)) cofinite (𝓝 0) :=
  ⟨fun hμ ↦ (tendsto_ball_cocompact_of_isVanishingCarlesonMeasure hα
      (zero_lt_one.trans_le hp) hμ).comp (tendsto_cocompact_latticePoint n hδ),
    vanishing_of_lattice_tendsto hα hp hr hδ hstep⟩

/-- **Vanishing Carleson characterization (`thm:vanishing-Fock-Carleson-measures`)**: for `p ≥ 1`,
`α > 0`, `r > 0`, and a locally finite positive Borel measure `μ` on `ℂⁿ`, `μ` is vanishing
`p`-Carleson iff `μ (ball z r) → 0` as `z → ∞` (`cocompact`). -/
theorem isVanishingCarlesonMeasure_iff_tendsto_cocompact {α p r : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (hr : 0 < r) {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))} [IsLocallyFiniteMeasure μ] :
    IsVanishingCarlesonMeasure α p n μ ↔
      Tendsto (fun z ↦ μ (ball z r)) (cocompact (EuclideanSpace ℂ (Fin n))) (𝓝 0) := by
  refine ⟨tendsto_ball_cocompact_of_isVanishingCarlesonMeasure hα (zero_lt_one.trans_le hp), ?_⟩
  intro htend; obtain ⟨hδ, hstep⟩ := step_lt_of_sqrt_add_one n hr
  exact vanishing_of_lattice_tendsto hα hp hr hδ hstep
    (htend.comp (tendsto_cocompact_latticePoint n hδ))

/-- Finite `ℝ`-valued `μ.real (ball z r) → 0` characterization of vanishing `p`-Carleson measures
(`thm:vanishing-Fock-Carleson-measures`). -/
theorem isVanishingCarlesonMeasure_iff_tendsto_cocompact_measureReal {α p r : ℝ} (hα : 0 < α)
    (hp : 1 ≤ p) (hr : 0 < r) {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))}
    [IsLocallyFiniteMeasure μ] :
    IsVanishingCarlesonMeasure α p n μ ↔
      Tendsto (fun z ↦ μ.real (ball z r)) (cocompact (EuclideanSpace ℂ (Fin n))) (𝓝 0) := by
  rw [isVanishingCarlesonMeasure_iff_tendsto_cocompact hα hp hr]
  exact (ENNReal.tendsto_toReal_zero_iff fun z ↦ ((measure_mono ball_subset_closedBall).trans_lt
    (isCompact_closedBall z r).measure_lt_top).ne).symm

/-! ### 5. Lattice Corollary Counterexample (`n = 2, r = 1`) and Sharp Repairs -/

private def dim2HalfPoint (m : ℕ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![((m : ℝ) + 1 / 2 : ℝ) + (1 / 2 : ℝ) * Complex.I,
    (1 / 2 : ℝ) + (1 / 2 : ℝ) * Complex.I]

private lemma dim2HalfPoint_not_mem_ball (m : ℕ) (k : Fin 2 → ℤ × ℤ) :
    dim2HalfPoint m ∉ ball (latticePoint 2 1 k) 1 := by
  have hhalf : ∀ (q c : ℤ), (1 / 4 : ℝ) ≤ (((q : ℝ) + 1 / 2) - (c : ℝ)) ^ 2 := fun q c ↦ by
    have hd : (1 / 2 : ℝ) ≤ |(((q - c : ℤ) : ℝ) + 1 / 2)| := by
      rcases le_or_gt 0 (q - c) with hq | hq
      · have hq' : (0 : ℝ) ≤ ((q - c : ℤ) : ℝ) := by exact_mod_cast hq
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hq' : ((q - c : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hq
        rw [abs_of_nonpos (by linarith)]; linarith
    rw [show ((q : ℝ) + 1 / 2) - (c : ℝ) = ((q - c : ℤ) : ℝ) + 1 / 2 by push_cast; ring]
    nlinarith [sq_abs (((q - c : ℤ) : ℝ) + 1 / 2)]
  have hsq : 1 ≤ dist (dim2HalfPoint m) (latticePoint 2 1 k) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Complex.sq_norm, Complex.normSq_apply, ← sq, Complex.sub_re,
      Complex.sub_im]
    linarith [show (1 / 4 : ℝ) ≤ ((dim2HalfPoint m 0).re - (latticePoint 2 1 k 0).re) ^ 2 by
        simpa [dim2HalfPoint, latticePoint_re] using hhalf (m : ℤ) (k 0).1,
      show (1 / 4 : ℝ) ≤ ((dim2HalfPoint m 0).im - (latticePoint 2 1 k 0).im) ^ 2 by
        simpa [dim2HalfPoint, latticePoint_im] using hhalf 0 (k 0).2,
      show (1 / 4 : ℝ) ≤ ((dim2HalfPoint m 1).re - (latticePoint 2 1 k 1).re) ^ 2 by
        simpa [dim2HalfPoint, latticePoint_re] using hhalf 0 (k 1).1,
      show (1 / 4 : ℝ) ≤ ((dim2HalfPoint m 1).im - (latticePoint 2 1 k 1).im) ^ 2 by
        simpa [dim2HalfPoint, latticePoint_im] using hhalf 0 (k 1).2]
  rw [mem_ball]; intro hlt
  nlinarith [hsq, hlt, dist_nonneg (x := dim2HalfPoint m) (y := latticePoint 2 1 k)]

private lemma isFiniteMeasureOnCompacts_dirac_sum (w : ℕ → ℝ≥0∞) (hw : ∀ m, w m < ⊤) :
    IsFiniteMeasureOnCompacts (Measure.sum fun m : ℕ ↦ w m • Measure.dirac (dim2HalfPoint m)) := by
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0; let N : ℕ := Nat.ceil (max R 0) + 1
  have hzero : ∀ m ≥ N, Measure.dirac (dim2HalfPoint m) K = 0 := fun m hm ↦ by
    have hnot : dim2HalfPoint m ∉ K := fun hmem ↦ by
      have hnorm : ‖dim2HalfPoint m‖ ≤ R := mem_closedBall_zero_iff.mp (hKR hmem)
      have hre_le := (Complex.abs_re_le_norm (dim2HalfPoint m 0)).trans
        (PiLp.norm_apply_le (dim2HalfPoint m) 0)
      have hm_le : (Nat.ceil (max R 0) : ℝ) + 1 ≤ m := by exact_mod_cast hm
      rw [show (dim2HalfPoint m 0).re = (m : ℝ) + 1 / 2 by simp [dim2HalfPoint],
        abs_of_nonneg (by positivity)] at hre_le
      linarith [le_max_left R 0, Nat.le_ceil (max R 0)]
    rw [Measure.dirac_apply' _ hK.isClosed.measurableSet, Set.indicator_of_notMem hnot]
  rw [Measure.sum_apply _ hK.isClosed.measurableSet, tsum_eq_sum (s := Finset.range N)]
  · exact ENNReal.sum_lt_top.mpr fun m _ ↦ by
      rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (hw m) (measure_lt_top _ _)
  · intro m hm; rw [Finset.mem_range, not_lt] at hm; simp [hzero m hm]

/-- **Counterexample to the Lattice Corollary (`L366–372`) for `n = 2, r = 1`**: the locally
finite positive Borel measure `μ = ∑' m, (m + 1) • δ_{a_m}` with
`a_m = ((m + 1/2) + (1/2)i, 1/2 + (1/2)i)` assigns `0` to every open unit ball centered on `ℤ⁴`
(hence `{μ(B(z_k, 1))}` lies in both `ℓ^∞` and `c₀`), yet `μ` is neither a `p`-Carleson measure
nor a vanishing `p`-Carleson measure. -/
theorem exists_locallyFinite_lattice_zero_not_carleson_dim2 {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) :
    ∃ μ : Measure (EuclideanSpace ℂ (Fin 2)),
      IsFiniteMeasureOnCompacts μ ∧ IsLocallyFiniteMeasure μ ∧
      (∀ k : Fin 2 → ℤ × ℤ, μ (ball (latticePoint 2 1 k) 1) = 0) ∧
      ¬ IsCarlesonMeasure α p 2 μ ∧ ¬ IsVanishingCarlesonMeasure α p 2 μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let μ : Measure (EuclideanSpace ℂ (Fin 2)) :=
    Measure.sum fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ≥0∞) • Measure.dirac (dim2HalfPoint m)
  have hfin := isFiniteMeasureOnCompacts_dirac_sum _ fun m ↦ ENNReal.natCast_lt_top (m + 1)
  have hloc : IsLocallyFiniteMeasure μ := by
    let _ : IsFiniteMeasureOnCompacts μ := hfin; infer_instance
  have hball : ∀ k : Fin 2 → ℤ × ℤ, μ (ball (latticePoint 2 1 k) 1) = 0 := fun k ↦ by
    rw [Measure.sum_apply _ measurableSet_ball, tsum_eq_zero_iff]; intro m
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_ball,
      Set.indicator_of_notMem (dim2HalfPoint_not_mem_ball m k), mul_zero]
  have hnot_car : ¬ IsCarlesonMeasure α p 2 μ := by
    rintro ⟨C, hCpos, hC⟩
    have htend : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (1 / p)) atTop atTop :=
      (tendsto_rpow_atTop (one_div_pos.mpr hp0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨m, hm⟩ := (htend.eventually (eventually_gt_atTop C)).exists
    have hlow : ((m + 1 : ℕ) : ℝ≥0∞) ≤ ∫⁻ z, ENNReal.ofReal ((‖testKernel α (dim2HalfPoint m) z‖ *
        Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p) ∂μ := by
      rw [lintegral_sum_measure]; refine (le_tsum _ m).trans_eq' ?_
      simp [lintegral_smul_measure, lintegral_dirac, norm_testKernel_mul_weight]
    have htest := hC (testKernel α (dim2HalfPoint m))
      (isPluriharmonic_testKernel α (dim2HalfPoint m)) (memLp_testKernel hα hp0 (dim2HalfPoint m))
    rw [eLpNorm_testKernel_eq_one hα hp0 (dim2HalfPoint m), mul_one] at htest
    have hpow := (ENNReal.rpow_le_rpow hlow (one_div_nonneg.mpr hp0.le)).trans htest
    rw [← ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hpow
    exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff hCpos.le).mp hpow) hm
  exact ⟨μ, hfin, hloc, hball, hnot_car, fun hvan ↦ hnot_car (hvan.isCarlesonMeasure hα hp)⟩

private lemma step_lt_dim_le_one {n : ℕ} (hn : n ≤ 1) {r : ℝ} (hr : 0 < r) :
    n = 0 ∨ r * Real.sqrt (2 * n) / 2 < r := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact Or.inl rfl
  · right; have hsq2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    nlinarith [show Real.sqrt (2 * ((1 : ℕ) : ℝ)) = Real.sqrt 2 by norm_num]

private lemma step_lt_of_lt_div_sqrt {n : ℕ} (hn : 0 < n) {r δ : ℝ}
    (hδr : δ < 2 * r / Real.sqrt (2 * n)) : n = 0 ∨ δ * Real.sqrt (2 * n) / 2 < r := by
  right; linarith [(lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp hδr]

/-- **Sharp Repair 1 (`p`-Carleson lattice criterion for `n ≤ 1`)**: `r ℤ^{2n}` suffices. -/
theorem isCarlesonMeasure_iff_lattice_dim_le_one {α p r : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (hr : 0 < r) {n : ℕ} (hn : n ≤ 1) {μ : Measure (EuclideanSpace ℂ (Fin n))} :
    IsCarlesonMeasure α p n μ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ k : Fin n → ℤ × ℤ, μ (ball (latticePoint n r k) r) ≤ ENNReal.ofReal C :=
  isCarlesonMeasure_iff_lattice_of_step_lt hα hp hr hr (step_lt_dim_le_one hn hr)

/-- **Sharp Repair 1 (vanishing `p`-Carleson lattice criterion for `n ≤ 1`)**. -/
theorem isVanishingCarlesonMeasure_iff_lattice_dim_le_one {α p r : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (hr : 0 < r) {n : ℕ} (hn : n ≤ 1) {μ : Measure (EuclideanSpace ℂ (Fin n))}
    [IsLocallyFiniteMeasure μ] :
    IsVanishingCarlesonMeasure α p n μ ↔
      Tendsto (fun k : Fin n → ℤ × ℤ ↦ μ (ball (latticePoint n r k) r)) cofinite (𝓝 0) :=
  isVanishingCarlesonMeasure_iff_lattice_of_step_lt hα hp hr hr (step_lt_dim_le_one hn hr)

/-- **Sharp Repair 2 (`BddAbove` `ℓ^∞` form for general `n` and step `0 < δ`)** whenever
`n = 0 ∨ δ * √(2n) / 2 < r` (`[IsLocallyFiniteMeasure μ]`). -/
theorem isCarlesonMeasure_iff_lattice_bddAbove_of_step_lt {α p r δ : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (hr : 0 < r) (hδ : 0 < δ) {n : ℕ} (hstep : n = 0 ∨ δ * Real.sqrt (2 * n) / 2 < r)
    {μ : Measure (EuclideanSpace ℂ (Fin n))} [IsLocallyFiniteMeasure μ] :
    IsCarlesonMeasure α p n μ ↔
      BddAbove (Set.range fun k : Fin n → ℤ × ℤ ↦ μ.real (ball (latticePoint n δ k) r)) := by
  rw [isCarlesonMeasure_iff_lattice_of_step_lt hα hp hr hδ hstep]
  exact exists_ball_le_iff_bddAbove_measureReal μ (fun k ↦ ball (latticePoint n δ k) r) fun k ↦
    ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne

/-- **Sharp Repair 2 (`c₀` `μ.real` form for general `n` and step `0 < δ`)** whenever
`n = 0 ∨ δ * √(2n) / 2 < r` (`[IsLocallyFiniteMeasure μ]`). -/
theorem isVanishingCarlesonMeasure_iff_lattice_measureReal_of_step_lt {α p r δ : ℝ} (hα : 0 < α)
    (hp : 1 ≤ p) (hr : 0 < r) (hδ : 0 < δ) {n : ℕ}
    (hstep : n = 0 ∨ δ * Real.sqrt (2 * n) / 2 < r) {μ : Measure (EuclideanSpace ℂ (Fin n))}
    [IsLocallyFiniteMeasure μ] :
    IsVanishingCarlesonMeasure α p n μ ↔
      Tendsto (fun k : Fin n → ℤ × ℤ ↦ μ.real (ball (latticePoint n δ k) r)) cofinite (𝓝 0) := by
  rw [isVanishingCarlesonMeasure_iff_lattice_of_step_lt hα hp hr hδ hstep]
  exact (ENNReal.tendsto_toReal_zero_iff fun k ↦ ((measure_mono ball_subset_closedBall).trans_lt
    (isCompact_closedBall _ _).measure_lt_top).ne).symm

/-- **Sharp Repair 2 (`p`-Carleson lattice criterion for `n > 0`, `0 < δ < 2 * r / √(2n)`)**. -/
theorem isCarlesonMeasure_iff_lattice_of_lt_div_sqrt {α p : ℝ} (r δ : ℝ) (hα : 0 < α)
    (hp : 1 ≤ p) (hr : 0 < r) (hδ : 0 < δ) {n : ℕ} (hn : 0 < n)
    (hδr : δ < 2 * r / Real.sqrt (2 * n)) {μ : Measure (EuclideanSpace ℂ (Fin n))} :
    IsCarlesonMeasure α p n μ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ k : Fin n → ℤ × ℤ, μ (ball (latticePoint n δ k) r) ≤ ENNReal.ofReal C :=
  isCarlesonMeasure_iff_lattice_of_step_lt hα hp hr hδ (step_lt_of_lt_div_sqrt hn hδr)

/-- **Sharp Repair 2 (vanishing `p`-Carleson lattice criterion for `n > 0`,
`0 < δ < 2 * r / √(2n)`)** under `[IsLocallyFiniteMeasure μ]`. -/
theorem isVanishingCarlesonMeasure_iff_lattice_of_lt_div_sqrt {α p : ℝ} (r δ : ℝ) (hα : 0 < α)
    (hp : 1 ≤ p) (hr : 0 < r) (hδ : 0 < δ) {n : ℕ} (hn : 0 < n)
    (hδr : δ < 2 * r / Real.sqrt (2 * n)) {μ : Measure (EuclideanSpace ℂ (Fin n))}
    [IsLocallyFiniteMeasure μ] :
    IsVanishingCarlesonMeasure α p n μ ↔
      Tendsto (fun k : Fin n → ℤ × ℤ ↦ μ (ball (latticePoint n δ k) r)) cofinite (𝓝 0) :=
  isVanishingCarlesonMeasure_iff_lattice_of_step_lt hα hp hr hδ (step_lt_of_lt_div_sqrt hn hδr)

end Papers.arxiv_2605_23256
