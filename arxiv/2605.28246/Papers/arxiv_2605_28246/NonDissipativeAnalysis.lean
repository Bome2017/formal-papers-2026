module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Aarif A, Soumya Chakrabarti,
   "Conformal Symmetry and Non-Singular Scalar field Collapse", arXiv:2605.28246 (v1),
   https://arxiv.org/abs/2605.28246. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28246.SchwarzschildMatching

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Analysis of the Non-Dissipative Conformally Flat Scalar Collapse Solution

Formalizes Sections 2.2, 2.3, and 2.4 of `main.tex` (`A₁(t, r) =
γ₀ ((t - t₀)² - r²)` and `Y₁(t, r) = A₁(t, r)⁻¹`):

1. Exact non-dissipative conformal factor `nonDissipativeFactor`, scale factor
   `nonDissipativeScaleFactor`, counterexample for `t₀ > r_b`, and sharp repair
   (`t₀ < -r_b`) proving `A₁ > 0`, `Y₁ > 0`, strict decrease, and `Y₁ → 0`.
2. Exact finite comoving proper-time integrals (`comovingProperTime_interval`,
   `comovingProperTime_finite_pos`, `comovingProperTime_finite_center`), disproving the paper's
   claim that collapse takes infinite proper time.
3. Shifted Minkowski inversion `minkowskiInversion`, proving `radialTimeMetric U
   (nonDissipativeFactor γ₀ t₀)` is locally isometric to `westCoastMinkowskiMetric4`, hence
   Riemann-flat, Ricci-flat (disproving `R_{μν} ≠ 0`), scalar-flat, Einstein-flat, and
   `T^{(m)} + T^{(φ)} = 0`.
4. Scalar wave equation (`rk4waveequation_iff`) and trace constraint (`traceConstraint_*`).
5. Imperfect-fluid and geometric energy conditions (`SatisfiesNEC`, `SatisfiesWEC`, `SatisfiesSEC`),
   disproof & sharp repair of the paper's SEC trace sign typo, effective `ρ` and `p`,
   unconditional fluid NEC violation vs. scalar NEC satisfaction, and SEC band equivalence.
6. Joint non-vacuity witness `nonDissipative_joint_witness`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function LinearMap.BilinForm Manifold
open MeasureTheory Metric Set TauCeti TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2605_28246

section LocalNotation

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
local notation "T4" => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

/-! ### 1. Exact Non-Dissipative Conformal Factor, Scale Factor, and Evolution -/

section FactorAndEvolution

/-- Exact non-dissipative conformal factor `A₁(t, r) = γ₀ ((t - t₀)² - r²)` (`main.tex:206`). -/
def nonDissipativeFactor (γ₀ t₀ t r : ℝ) : ℝ := γ₀ * ((t - t₀) ^ 2 - r ^ 2)

lemma nonDissipativeFactor_def (γ₀ t₀ t r : ℝ) :
    nonDissipativeFactor γ₀ t₀ t r = γ₀ * ((t - t₀) ^ 2 - r ^ 2) := by
  unfold nonDissipativeFactor; rfl

@[simp] lemma nonDissipativeFactor_apply (γ₀ t₀ t r : ℝ) :
    nonDissipativeFactor γ₀ t₀ t r = γ₀ * ((t - t₀) ^ 2 - r ^ 2) := by
  unfold nonDissipativeFactor; rfl

lemma contDiff_nonDissipativeFactor (γ₀ t₀ : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (nonDissipativeFactor γ₀ t₀)) := by
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ γ₀ * ((p.1 - t₀) ^ 2 - p.2 ^ 2))
  exact contDiff_const.mul (((contDiff_fst.sub contDiff_const).pow 2).sub (contDiff_snd.pow 2))

/-- Non-dissipative scale factor `Y₁(t, r) = A₁(t, r)⁻¹` (`main.tex:172`). -/
def nonDissipativeScaleFactor (γ₀ t₀ t r : ℝ) : ℝ := (nonDissipativeFactor γ₀ t₀ t r)⁻¹

lemma nonDissipativeScaleFactor_def (γ₀ t₀ t r : ℝ) :
    nonDissipativeScaleFactor γ₀ t₀ t r = (nonDissipativeFactor γ₀ t₀ t r)⁻¹ := by
  unfold nonDissipativeScaleFactor; rfl

@[simp] lemma nonDissipativeScaleFactor_apply (γ₀ t₀ t r : ℝ) :
    nonDissipativeScaleFactor γ₀ t₀ t r = (nonDissipativeFactor γ₀ t₀ t r)⁻¹ := by
  unfold nonDissipativeScaleFactor; rfl

/-- Initial scale factor `Y₁(0, r_b) = (γ₀ (t₀² - r_b²))⁻¹` (`main.tex:176`). -/
theorem nonDissipativeScaleFactor_initial (γ₀ t₀ r_b : ℝ) :
    nonDissipativeScaleFactor γ₀ t₀ 0 r_b = (γ₀ * (t₀ ^ 2 - r_b ^ 2))⁻¹ := by
  rw [nonDissipativeScaleFactor_def, nonDissipativeFactor_def]
  ring

/-- **Counterexample (`main.tex:178`)**: choosing `t₀ > r_b > 0` (so `t₀² > r_b²`) does
not ensure `A₁(t, r_b) > 0` for `t ≥ 0`: at `t = t₀ - r_b > 0`, `A₁` vanishes, and at
`t = t₀ > 0`, both `A₁` and `Y₁` become strictly negative (instantiated at `γ₀ = 1, r_b = 1,
t₀ = 2`). -/
theorem nonDissipative_t0_pos_counterexample :
    (∀ {γ₀ r_b t₀ : ℝ}, 0 < γ₀ → 0 < r_b → r_b < t₀ →
      r_b ^ 2 < t₀ ^ 2 ∧
        (0 < t₀ - r_b ∧ nonDissipativeFactor γ₀ t₀ (t₀ - r_b) r_b = 0) ∧
        (0 < t₀ ∧ nonDissipativeFactor γ₀ t₀ t₀ r_b < 0 ∧
          nonDissipativeScaleFactor γ₀ t₀ t₀ r_b < 0)) ∧
      (nonDissipativeFactor 1 2 (2 - 1) 1 = 0 ∧
        nonDissipativeFactor 1 2 2 1 < 0 ∧
        nonDissipativeScaleFactor 1 2 2 1 < 0) := by
  refine ⟨fun {γ₀ r_b t₀} hγ₀ hr hrt ↦ ?_, ?_⟩
  · have hsq : r_b ^ 2 < t₀ ^ 2 := by nlinarith
    have ha0 : nonDissipativeFactor γ₀ t₀ (t₀ - r_b) r_b = 0 := by
      rw [nonDissipativeFactor_def]; ring
    have haneg : nonDissipativeFactor γ₀ t₀ t₀ r_b < 0 := by
      rw [nonDissipativeFactor_def]
      nlinarith [sq_pos_of_pos hr]
    exact ⟨hsq, ⟨sub_pos.mpr hrt, ha0⟩, hr.trans hrt, haneg, inv_lt_zero.mpr haneg⟩
  · norm_num [nonDissipativeFactor_def, nonDissipativeScaleFactor_def]

private lemma nonDissipativeFactor_pos_of_lt_neg {γ₀ r_b t₀ t r : ℝ} (hγ₀ : 0 < γ₀)
    (ht₀ : t₀ < -r_b) (hr0 : 0 ≤ r) (hrr : r ≤ r_b) (ht : 0 ≤ t) :
    0 < nonDissipativeFactor γ₀ t₀ t r := by
  have h1 : r < t - t₀ := by linarith
  have h2 : -r ≤ t - t₀ := by linarith
  rw [nonDissipativeFactor_def]
  exact mul_pos hγ₀ (by nlinarith)

private lemma hasDerivAt_nonDissipativeFactor_t (γ₀ t₀ t r : ℝ) :
    HasDerivAt (fun s ↦ nonDissipativeFactor γ₀ t₀ s r) (2 * γ₀ * (t - t₀)) t := by
  have h : (fun s ↦ nonDissipativeFactor γ₀ t₀ s r) = fun s ↦ γ₀ * ((s - t₀) ^ 2 - r ^ 2) :=
    funext fun s ↦ nonDissipativeFactor_def γ₀ t₀ s r
  rw [h]
  exact (((((hasDerivAt_id t).sub_const t₀).fun_pow 2).sub_const (r ^ 2)).const_mul
    γ₀).congr_deriv (by simp; ring)

private lemma hasDerivAt_nonDissipativeScaleFactor {γ₀ t₀ t r : ℝ}
    (ha : nonDissipativeFactor γ₀ t₀ t r ≠ 0) :
    HasDerivAt (fun s ↦ nonDissipativeScaleFactor γ₀ t₀ s r)
      (-(2 * γ₀ * (t - t₀)) / nonDissipativeFactor γ₀ t₀ t r ^ 2) t := by
  have h : (fun s ↦ nonDissipativeScaleFactor γ₀ t₀ s r) =
      fun s ↦ (nonDissipativeFactor γ₀ t₀ s r)⁻¹ :=
    funext fun s ↦ nonDissipativeScaleFactor_def γ₀ t₀ s r
  rw [h]
  exact (hasDerivAt_nonDissipativeFactor_t γ₀ t₀ t r).inv ha

/-- **Sharp repair (`main.tex:178, 183`)**: for `0 < γ₀`, `0 ≤ r_b`, and `t₀ < -r_b`, on
every shell `r ∈ [0, r_b]` and for all `t ≥ 0`:
1. `A₁(t, r) > 0` and `Y₁(t, r) > 0`;
2. `t ↦ Y₁(t, r)` has strictly negative derivative and is strictly decreasing on `[0, ∞)`;
3. `Y₁(t, r) → 0` and areal radius `r * Y₁(t, r) → 0` as `t → ∞`. -/
theorem nonDissipativeScaleFactor_pos_strictAnti_tendsto {γ₀ r_b t₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hrb : 0 ≤ r_b) (ht₀ : t₀ < -r_b) {r : ℝ} (hr : r ∈ Icc 0 r_b) :
    (∀ t ∈ Ici (0 : ℝ),
      0 < nonDissipativeFactor γ₀ t₀ t r ∧ 0 < nonDissipativeScaleFactor γ₀ t₀ t r) ∧
      (∀ t ∈ Ici (0 : ℝ),
        deriv (fun s ↦ nonDissipativeScaleFactor γ₀ t₀ s r) t < 0) ∧
      StrictAntiOn (fun t ↦ nonDissipativeScaleFactor γ₀ t₀ t r) (Ici 0) ∧
      Tendsto (fun t ↦ nonDissipativeScaleFactor γ₀ t₀ t r) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ r * nonDissipativeScaleFactor γ₀ t₀ t r) atTop (𝓝 0) := by
  rcases hr with ⟨hr0, hrr⟩
  have hpos : ∀ t ∈ Ici (0 : ℝ),
      0 < nonDissipativeFactor γ₀ t₀ t r ∧ 0 < nonDissipativeScaleFactor γ₀ t₀ t r := fun t ht ↦ by
    have ha := nonDissipativeFactor_pos_of_lt_neg hγ₀ ht₀ hr0 hrr ht
    exact ⟨ha, inv_pos.mpr ha⟩
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      deriv (fun s ↦ nonDissipativeScaleFactor γ₀ t₀ s r) t < 0 := fun t ht ↦ by
    have ha := (hpos t ht).1
    rw [(hasDerivAt_nonDissipativeScaleFactor ha.ne').deriv]
    have htm : 0 < t - t₀ := by linarith [mem_Ici.mp ht]
    exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos ha)
  have hanti : StrictAntiOn (fun t ↦ nonDissipativeScaleFactor γ₀ t₀ t r) (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ fun t ht ↦
      hderiv t (interior_subset ht)
    refine ContinuousOn.inv₀ ?_ fun t ht ↦ (hpos t ht).1.ne'
    exact ((continuous_const.mul (((continuous_id.sub continuous_const).pow 2).sub
      continuous_const)) : Continuous (fun t : ℝ ↦ nonDissipativeFactor γ₀ t₀ t r)).continuousOn
  have htend : Tendsto (fun t ↦ nonDissipativeScaleFactor γ₀ t₀ t r) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    have hsub : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
    have hdiff : Tendsto (fun t : ℝ ↦ (t - t₀) ^ 2 - r ^ 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-(r ^ 2))
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub)
    simpa [nonDissipativeFactor_def] using hdiff.const_mul_atTop hγ₀
  exact ⟨hpos, hderiv, hanti, htend, by simpa using htend.const_mul r⟩

end FactorAndEvolution

/-! ### 2. Disproof of Infinite Comoving Proper Time -/

section ProperTime

private lemma hasDerivAt_inv_nonDissipative_pos {γ₀ t₀ r t : ℝ} (hr : 0 < r) (ht₀ : t₀ < -r)
    (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ (2 * γ₀ * r)⁻¹ * Real.log ((s - t₀ - r) / (s - t₀ + r)))
      (nonDissipativeFactor γ₀ t₀ t r)⁻¹ t := by
  have h1 : 0 < t - t₀ - r := by linarith
  have h2 : 0 < t - t₀ + r := by linarith
  have hd1 : HasDerivAt (fun s ↦ s - t₀ - r) 1 t := ((hasDerivAt_id t).sub_const t₀).sub_const r
  have hd2 : HasDerivAt (fun s ↦ s - t₀ + r) 1 t := ((hasDerivAt_id t).sub_const t₀).add_const r
  have hlog : HasDerivAt (fun s ↦ Real.log ((s - t₀ - r) / (s - t₀ + r)))
      (((1 * (t - t₀ + r) - (t - t₀ - r) * 1) / (t - t₀ + r) ^ 2) /
        ((t - t₀ - r) / (t - t₀ + r))) t :=
    (hd1.fun_div hd2 h2.ne').log (div_pos h1 h2).ne'
  refine (hlog.const_mul (2 * γ₀ * r)⁻¹).congr_deriv ?_
  have hdiff : (t - t₀) ^ 2 - r ^ 2 ≠ 0 := by nlinarith
  rw [nonDissipativeFactor_def]
  field_simp [hr.ne', h1.ne', h2.ne', hdiff]
  ring

private lemma improper_integral_Ici_of_hasDerivAt {f F : ℝ → ℝ} {τ : ℝ}
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (f t) t)
    (hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t) (htend_F : Tendsto F atTop (𝓝 0))
    (h0 : -F 0 = τ) (hτ_pos : 0 < τ) :
    IntegrableOn f (Ici 0) volume ∧
      (∫ t in Ici (0 : ℝ), f t = τ) ∧
      0 < τ ∧
      (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (f t)) < ⊤ ∧
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 τ) := by
  have hint_Ioi : IntegrableOn f (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend_F
  have hint_Ici : IntegrableOn f (Ici 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint_Ioi
  have hint_eq : ∫ t in Ici (0 : ℝ), f t = τ := by
    rw [integral_Ici_eq_integral_Ioi,
      integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend_F, zero_sub, h0]
  have htend_int : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 τ) := by
    rw [← hint_eq, integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id
  exact ⟨hint_Ici, hint_eq, hτ_pos, hint_Ici.setLIntegral_lt_top, htend_int⟩

/-- Exact finite comoving proper-time integral on `[0, T]` for `γ₀ > 0`, `r > 0`, `t₀ < -r`:
`∫₀^T A₁(t, r)⁻¹ dt = (2 γ₀ r)⁻¹ log (((T - t₀ - r) / (T - t₀ + r)) * ((-t₀ + r) / (-t₀ - r)))`.
-/
theorem comovingProperTime_interval {γ₀ t₀ r T : ℝ} (hγ₀ : 0 < γ₀) (hr : 0 < r)
    (ht₀ : t₀ < -r) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, (nonDissipativeFactor γ₀ t₀ t r)⁻¹ =
      (2 * γ₀ * r)⁻¹ *
        Real.log (((T - t₀ - r) / (T - t₀ + r)) * ((-t₀ + r) / (-t₀ - r))) := by
  have hderiv : ∀ t ∈ uIcc 0 T,
      HasDerivAt (fun s ↦ (2 * γ₀ * r)⁻¹ * Real.log ((s - t₀ - r) / (s - t₀ + r)))
        (nonDissipativeFactor γ₀ t₀ t r)⁻¹ t := fun t ht ↦ by
    rw [uIcc_of_le hT] at ht
    exact hasDerivAt_inv_nonDissipative_pos hr ht₀ ht.1
  have hint : IntervalIntegrable (fun t ↦ (nonDissipativeFactor γ₀ t₀ t r)⁻¹) volume 0 T := by
    refine ContinuousOn.intervalIntegrable_of_Icc hT (ContinuousOn.inv₀ ?_ fun t ht ↦ ?_)
    · exact ((continuous_const.mul (((continuous_id.sub continuous_const).pow 2).sub
        continuous_const)) : Continuous (fun t : ℝ ↦ nonDissipativeFactor γ₀ t₀ t r)).continuousOn
    · exact (nonDissipativeFactor_pos_of_lt_neg hγ₀ ht₀ hr.le le_rfl ht.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hT1 : 0 < T - t₀ - r := by linarith
  have hT2 : 0 < T - t₀ + r := by linarith
  have h01 : 0 < -t₀ - r := by linarith
  have h02 : 0 < -t₀ + r := by linarith
  have hz1 : (0 : ℝ) - t₀ - r = -t₀ - r := by ring
  have hz2 : (0 : ℝ) - t₀ + r = -t₀ + r := by ring
  rw [hz1, hz2, ← mul_sub, ← Real.log_div (div_pos hT1 hT2).ne' (div_pos h01 h02).ne',
    div_div_eq_mul_div, mul_div_assoc']

/-- **Disproof of infinite comoving proper time (`main.tex:34, 178, 505`)**:
for any `γ₀ > 0`, `r > 0`, and `t₀ < -r`, `t ↦ A₁(t, r)⁻¹` is Lebesgue integrable on `[0, ∞)`
with exact finite positive proper time `(2 γ₀ r)⁻¹ log ((-t₀ + r) / (-t₀ - r)) < ∞`. -/
theorem comovingProperTime_finite_pos {γ₀ t₀ r : ℝ} (hγ₀ : 0 < γ₀) (hr : 0 < r)
    (ht₀ : t₀ < -r) :
    let τ_max := (2 * γ₀ * r)⁻¹ * Real.log ((-t₀ + r) / (-t₀ - r))
    IntegrableOn (fun t ↦ (nonDissipativeFactor γ₀ t₀ t r)⁻¹) (Ici 0) volume ∧
      (∫ t in Ici (0 : ℝ), (nonDissipativeFactor γ₀ t₀ t r)⁻¹ = τ_max) ∧
      0 < τ_max ∧
      (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (nonDissipativeFactor γ₀ t₀ t r)⁻¹) < ⊤ ∧
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (nonDissipativeFactor γ₀ t₀ t r)⁻¹)
        atTop (𝓝 τ_max) := by
  intro τ_max
  let F : ℝ → ℝ := fun s ↦ (2 * γ₀ * r)⁻¹ * Real.log ((s - t₀ - r) / (s - t₀ + r))
  have htend_ratio : Tendsto (fun t : ℝ ↦ (t - t₀ - r) / (t - t₀ + r)) atTop (𝓝 1) := by
    have heq : (fun t : ℝ ↦ (t - t₀ - r) / (t - t₀ + r)) =ᶠ[atTop]
        fun t : ℝ ↦ 1 + (-(2 * r)) * (t + (-t₀ + r))⁻¹ := by
      filter_upwards [eventually_gt_atTop (t₀ - r)] with t ht
      have hpos : t + (-t₀ + r) ≠ 0 := by linarith
      rw [show t - t₀ + r = t + (-t₀ + r) by ring]
      field_simp [hpos]; ring
    refine Tendsto.congr' heq.symm ?_
    have hinv := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (-t₀ + r) tendsto_id)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (-(2 * r)))
  have htend_F : Tendsto F atTop (𝓝 0) := by
    have hlog : Tendsto (fun t : ℝ ↦ Real.log ((t - t₀ - r) / (t - t₀ + r))) atTop (𝓝 0) := by
      simpa using htend_ratio.log one_ne_zero
    simpa [F] using hlog.const_mul (2 * γ₀ * r)⁻¹
  have h0 : -F 0 = τ_max := by
    dsimp only [F, τ_max]
    have hz1 : (0 : ℝ) - t₀ - r = -t₀ - r := by ring
    have hz2 : (0 : ℝ) - t₀ + r = -t₀ + r := by ring
    rw [hz1, hz2, ← mul_neg, ← Real.log_inv ((-t₀ - r) / (-t₀ + r)), inv_div]
  have hτ_pos : 0 < τ_max := by
    have h01 : 0 < -t₀ - r := by linarith
    exact mul_pos (inv_pos.mpr (by positivity))
      (Real.log_pos ((one_lt_div h01).mpr (by linarith)))
  exact improper_integral_Ici_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_inv_nonDissipative_pos hr ht₀ (mem_Ici.mp ht))
    (fun t ht ↦ (inv_pos.mpr (nonDissipativeFactor_pos_of_lt_neg hγ₀ ht₀ hr.le le_rfl
      (mem_Ioi.mp ht).le)).le)
    htend_F h0 hτ_pos

/-- **Center (`r = 0`) comoving proper-time integral**: for `γ₀ > 0` and `t₀ < 0`,
`∫_[0, ∞) A₁(t, 0)⁻¹ dt = (γ₀ * (-t₀))⁻¹ < ∞`. -/
theorem comovingProperTime_finite_center {γ₀ t₀ : ℝ} (hγ₀ : 0 < γ₀) (ht₀ : t₀ < 0) :
    let τ_center := (γ₀ * (-t₀))⁻¹
    IntegrableOn (fun t ↦ (nonDissipativeFactor γ₀ t₀ t 0)⁻¹) (Ici 0) volume ∧
      (∫ t in Ici (0 : ℝ), (nonDissipativeFactor γ₀ t₀ t 0)⁻¹ = τ_center) ∧
      0 < τ_center ∧
      (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (nonDissipativeFactor γ₀ t₀ t 0)⁻¹) < ⊤ ∧
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (nonDissipativeFactor γ₀ t₀ t 0)⁻¹)
        atTop (𝓝 τ_center) := by
  intro τ_center
  let F : ℝ → ℝ := fun s ↦ -(γ₀ * (s - t₀))⁻¹
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (nonDissipativeFactor γ₀ t₀ t 0)⁻¹ t := by
    intro t ht
    have hpos : t - t₀ ≠ 0 := by linarith [mem_Ici.mp ht]
    have hinv : HasDerivAt (fun s ↦ -(s - t₀)⁻¹) (((t - t₀) ^ 2)⁻¹) t :=
      (((hasDerivAt_id t).sub_const t₀).inv hpos).neg.congr_deriv (by simp; ring)
    have h0 : HasDerivAt (fun s ↦ γ₀⁻¹ * -(s - t₀)⁻¹)
        (nonDissipativeFactor γ₀ t₀ t 0)⁻¹ t := by
      refine (hinv.const_mul γ₀⁻¹).congr_deriv ?_
      rw [nonDissipativeFactor_def]; field_simp [hγ₀.ne', hpos]; ring
    refine h0.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    dsimp only [F]; rw [mul_inv, mul_neg]
  have htend_F : Tendsto F atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
    rw [show F = fun t : ℝ ↦ (-γ₀⁻¹) * (t + (-t₀))⁻¹ by
      ext t; dsimp only [F]; rw [mul_inv, ← sub_eq_add_neg]; ring]
    simpa using hinv.const_mul (-γ₀⁻¹)
  exact improper_integral_Ici_of_hasDerivAt hderiv
    (fun t ht ↦ (inv_pos.mpr (nonDissipativeFactor_pos_of_lt_neg hγ₀ (by linarith : t₀ < -(0 : ℝ))
      le_rfl le_rfl (mem_Ioi.mp ht).le)).le)
    htend_F (by dsimp only [F, τ_center]; ring) (inv_pos.mpr (mul_pos hγ₀ (neg_pos.mpr ht₀)))

/-- **Disproof (`main.tex:34, 178, 505`)**: for every `γ₀ > 0`, `r > 0`, and `t₀ < -r`,
the comoving proper time along `(r, θ, φ) = const` does not diverge to `⊤`. -/
theorem comovingProperTime_infinite_refuted {γ₀ t₀ r : ℝ} (hγ₀ : 0 < γ₀) (hr : 0 < r)
    (ht₀ : t₀ < -r) :
    ¬ (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (nonDissipativeFactor γ₀ t₀ t r)⁻¹ = ⊤) :=
  (comovingProperTime_finite_pos hγ₀ hr ht₀).2.2.2.1.ne

end ProperTime

/-! ### 3. Minkowski Inversion Local Isometry & Disproof of `R_{μν} ≠ 0` -/

section MinkowskiInversion

/-- Explicit spherical-to-Cartesian coordinate embedding on `SphericalDom`:
`(t, r, θ, φ) ↦ (t, r sinθ cosφ, r sinθ sinφ, r cosθ)`. -/
def sphericalCartesian (x : SphericalDom) : E4 :=
  mkSphericalPt (x.1 0) (x.1 1 * Real.sin (x.1 2) * Real.cos (x.1 3))
    (x.1 1 * Real.sin (x.1 2) * Real.sin (x.1 3)) (x.1 1 * Real.cos (x.1 2))

lemma sphericalCartesian_def (x : SphericalDom) :
    sphericalCartesian x =
      mkSphericalPt (x.1 0) (x.1 1 * Real.sin (x.1 2) * Real.cos (x.1 3))
        (x.1 1 * Real.sin (x.1 2) * Real.sin (x.1 3)) (x.1 1 * Real.cos (x.1 2)) := by
  unfold sphericalCartesian; rfl

@[simp] lemma sphericalCartesian_apply (x : SphericalDom) :
    sphericalCartesian x =
      mkSphericalPt (x.1 0) (x.1 1 * Real.sin (x.1 2) * Real.cos (x.1 3))
        (x.1 1 * Real.sin (x.1 2) * Real.sin (x.1 3)) (x.1 1 * Real.cos (x.1 2)) := by
  unfold sphericalCartesian; rfl

private def sphericalCartesianAmbient (y : E4) : E4 :=
  mkSphericalPt (y 0) (y 1 * Real.sin (y 2) * Real.cos (y 3))
    (y 1 * Real.sin (y 2) * Real.sin (y 3)) (y 1 * Real.cos (y 2))

private lemma hasFDerivAt_sphericalCartesianAmbient (y : E4) :
    HasFDerivAt sphericalCartesianAmbient (sphericalToCartesianJac y) y := by
  have hp (i : Fin 4) : HasFDerivAt (fun z : E4 ↦ z i) (EuclideanSpace.proj (𝕜 := ℝ) i) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hs2 := (Real.hasDerivAt_sin (y 2)).comp_hasFDerivAt y (hp 2)
  have hc2 := (Real.hasDerivAt_cos (y 2)).comp_hasFDerivAt y (hp 2)
  have hs3 := (Real.hasDerivAt_sin (y 3)).comp_hasFDerivAt y (hp 3)
  have hc3 := (Real.hasDerivAt_cos (y 3)).comp_hasFDerivAt y (hp 3)
  have hpi : HasFDerivAt
      (fun z : E4 ↦ ![z 0, z 1 * Real.sin (z 2) * Real.cos (z 3),
        z 1 * Real.sin (z 2) * Real.sin (z 3), z 1 * Real.cos (z 2)])
      (ContinuousLinearMap.pi fun i : Fin 4 ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp (sphericalToCartesianJac y)) y := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · exact (hp 0).congr_fderiv (by ext v; simp [EuclideanSpace.proj])
    · exact (((hp 1).mul hs2).mul hc3).congr_fderiv (by ext v; simp [EuclideanSpace.proj]; ring)
    · exact (((hp 1).mul hs2).mul hs3).congr_fderiv (by ext v; simp [EuclideanSpace.proj]; ring)
    · exact ((hp 1).mul hc2).congr_fderiv (by ext v; simp [EuclideanSpace.proj]; ring)
  have hcle := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp y hpi
  have hfun : sphericalCartesianAmbient =
      ⇑(EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap ∘
        fun z (i : Fin 4) ↦ ![z 0, z 1 * Real.sin (z 2) * Real.cos (z 3),
          z 1 * Real.sin (z 2) * Real.sin (z 3), z 1 * Real.cos (z 2)] i := by
    ext z i
    simp [sphericalCartesianAmbient, mkSphericalPt_def]
  rw [hfun]
  exact hcle.congr_fderiv (by ext v i; simp [EuclideanSpace.proj])

private lemma mfderiv_sphericalCartesian (x : SphericalDom) (v : T4 x) :
    NormedSpace.fromTangentSpace (sphericalCartesian x)
      (mfderiv I4 I4 sphericalCartesian x v) =
      sphericalToCartesianJac x.1 (toSphericalVec x v) := by
  have hcomp : sphericalCartesian = sphericalCartesianAmbient ∘ Subtype.val := rfl
  have hamb : MDifferentiableAt I4 I4 sphericalCartesianAmbient x.1 :=
    (hasFDerivAt_sphericalCartesianAmbient x.1).differentiableAt.mdifferentiableAt
  have hsub : MDifferentiableAt I4 I4 (Subtype.val : SphericalDom → E4) x :=
    (contMDiff_subtype_val (I := I4) (U := SphericalDom) (n := ∞)).mdifferentiableAt (by simp)
  rw [hcomp, mfderiv_comp_apply x hamb hsub v, mfderiv_subtype_val]
  have hmf : mfderiv I4 I4 sphericalCartesianAmbient x.1 =
      (NormedSpace.fromTangentSpace (sphericalCartesianAmbient x.1)).symm.toContinuousLinearMap.comp
        ((sphericalToCartesianJac x.1).comp
          (NormedSpace.fromTangentSpace x.1).toContinuousLinearMap) := by
    ext w
    rw [mfderiv_eq_fderiv, (hasFDerivAt_sphericalCartesianAmbient x.1).fderiv]
  rw [hmf]
  change NormedSpace.fromTangentSpace (sphericalCartesianAmbient x.1)
    ((NormedSpace.fromTangentSpace (sphericalCartesianAmbient x.1)).symm
      (sphericalToCartesianJac x.1 (NormedSpace.fromTangentSpace x.1
        (tangentSpaceOpenEquiv (I := I4) x v)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, toSphericalVec_apply]

/-- `sphericalCartesian` is a local isometry from `(SphericalDom, sphericalMinkowskiMetric)` into
flat west-coast 4D Minkowski space `(ℝ⁴, westCoastMinkowskiMetric4)`. -/
theorem isLocalIsometry_sphericalCartesian_westCoast :
    sphericalMinkowskiMetric.IsLocalIsometry westCoastMinkowskiMetric4 sphericalCartesian := by
  have hcont : ContMDiff I4 I4 ∞ sphericalCartesian := by
    have hF : ContDiff ℝ ∞ sphericalCartesianAmbient := by
      have heq : sphericalCartesianAmbient = fun y : E4 ↦
          (EuclideanSpace.equiv (Fin 4) ℝ).symm ![y 0, y 1 * Real.sin (y 2) * Real.cos (y 3),
            y 1 * Real.sin (y 2) * Real.sin (y 3), y 1 * Real.cos (y 2)] := by
        ext y i; simp [sphericalCartesianAmbient, mkSphericalPt_def]
      rw [heq]
      refine ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp ?_)
      rw [contDiff_pi]
      intro i; fin_cases i <;> dsimp
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.mul
          (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)).mul
          (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff))
      · exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.mul
          (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)).mul
          (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff))
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.mul
          (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff))
    have hcomp : sphericalCartesian = sphericalCartesianAmbient ∘ Subtype.val := rfl
    rw [hcomp]
    exact hF.contMDiff.comp (contMDiff_subtype_val (I := I4) (U := SphericalDom))
  refine ⟨hcont, fun x ↦ ?_, fun x v w ↦ ?_⟩
  · obtain ⟨e, he⟩ := isLocalIsometry_sphericalToCartesian.isInvertible_mfderiv x
    let eJ : E4 ≃L[ℝ] E4 :=
      (toSphericalVec x).symm.trans
        (e.trans (NormedSpace.fromTangentSpace (sphericalToCartesian x)))
    refine ⟨(toSphericalVec x).trans
      (eJ.trans (NormedSpace.fromTangentSpace (sphericalCartesian x)).symm), ?_⟩
    ext v
    apply (NormedSpace.fromTangentSpace (sphericalCartesian x)).injective
    have hev : e v = mfderiv I4 I4 sphericalToCartesian x v := by
      simpa using DFunLike.congr_fun he v
    have hjac : eJ (toSphericalVec x v) = sphericalToCartesianJac x.1 (toSphericalVec x v) := by
      simp only [eJ, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply,
        hev]
      exact mfderiv_sphericalToCartesian x v
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.apply_symm_apply, hjac]
    exact (mfderiv_sphericalCartesian x v).symm
  · rw [westCoastMinkowskiMetric4_apply, mfderiv_sphericalCartesian, mfderiv_sphericalCartesian]
    have hiso := isLocalIsometry_sphericalToCartesian.apply_mfderiv x v w
    rw [westCoastMinkowskiMetric4_apply, mfderiv_sphericalToCartesian,
      mfderiv_sphericalToCartesian] at hiso
    exact hiso

/-- Shifted Minkowski inversion on `ℝ⁴`:
`x ↦ (γ₀ * ((x₀ - t₀)² - x₁² - x₂² - x₃²))⁻¹ • (x - t₀ • e₀)` (`main.tex:206`). -/
def minkowskiInversion (γ₀ t₀ : ℝ) (x : E4) : E4 :=
  (γ₀ * ((x 0 - t₀) ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2))⁻¹ • (x - t₀ • coordVec 0)

lemma minkowskiInversion_def (γ₀ t₀ : ℝ) (x : E4) :
    minkowskiInversion γ₀ t₀ x =
      (γ₀ * ((x 0 - t₀) ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2))⁻¹ • (x - t₀ • coordVec 0) := by
  unfold minkowskiInversion; rfl

@[simp] lemma minkowskiInversion_apply (γ₀ t₀ : ℝ) (x : E4) :
    minkowskiInversion γ₀ t₀ x =
      (γ₀ * ((x 0 - t₀) ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2))⁻¹ • (x - t₀ • coordVec 0) := by
  unfold minkowskiInversion; rfl

private def minkowskiQuad (t₀ : ℝ) (x : E4) : ℝ :=
  (x 0 - t₀) ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2

private lemma minkowskiQuad_sphericalCartesian (t₀ : ℝ) (x : SphericalDom) :
    minkowskiQuad t₀ (sphericalCartesian x) = (x.1 0 - t₀) ^ 2 - x.1 1 ^ 2 := by
  simp only [minkowskiQuad, sphericalCartesian_apply, mkSphericalPt_zero, mkSphericalPt_one,
    mkSphericalPt_two, mkSphericalPt_three]
  linear_combination
    -(x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2) * Real.sin_sq_add_cos_sq (x.1 3) -
      x.1 1 ^ 2 * Real.sin_sq_add_cos_sq (x.1 2)

private lemma hasFDerivAt_minkowskiInversion {γ₀ t₀ : ℝ} {x : E4}
    (hx : γ₀ * minkowskiQuad t₀ x ≠ 0) :
    let q := γ₀ * minkowskiQuad t₀ x
    let dq := (γ₀ • ((2 * (x 0 - t₀)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) -
      (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) -
      (2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) -
      (2 * x 3) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)))
    HasFDerivAt (minkowskiInversion γ₀ t₀)
      (q⁻¹ • ContinuousLinearMap.id ℝ E4 +
        (-(q ^ 2)⁻¹ • dq).smulRight (x - t₀ • coordVec 0)) x := by
  intro q dq
  have hp (i : Fin 4) : HasFDerivAt (fun z : E4 ↦ z i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hquad_fd : HasFDerivAt (minkowskiQuad t₀)
      ((2 * (x 0 - t₀)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) -
        (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) -
        (2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) -
        (2 * x 3) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) x := by
    refine ((((((hp 0).sub_const t₀).pow 2).sub ((hp 1).pow 2)).sub ((hp 2).pow 2)).sub
      ((hp 3).pow 2)).congr_fderiv ?_
    ext v
    simp only [_root_.sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      EuclideanSpace.proj, PiLp.proj_apply]
    ring
  have hinv : HasFDerivAt (fun z : E4 ↦ (γ₀ * minkowskiQuad t₀ z)⁻¹) (-(q ^ 2)⁻¹ • dq) x := by
    refine ((hasFDerivAt_inv hx).comp x (hquad_fd.const_mul γ₀)).congr_fderiv ?_
    ext v
    simp [q, dq, ContinuousLinearMap.toSpanSingleton_apply]
    ring
  have hfun : minkowskiInversion γ₀ t₀ =
      (fun z : E4 ↦ (γ₀ * minkowskiQuad t₀ z)⁻¹) • (fun z : E4 ↦ z - t₀ • coordVec 0) := by
    ext z i; simp [minkowskiQuad]
  rw [hfun]
  exact hinv.smul (hasFDerivAt_sub_const (t₀ • coordVec 0))

private lemma contMDiffAt_minkowskiInversion {γ₀ t₀ : ℝ} {x : E4}
    (hx : γ₀ * minkowskiQuad t₀ x ≠ 0) :
    ContMDiffAt I4 I4 ∞ (minkowskiInversion γ₀ t₀) x := by
  rw [contMDiffAt_iff_contDiffAt]
  have h0 : ContDiffAt ℝ ∞ (fun z : E4 ↦ z 0 - t₀) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.sub contDiff_const).contDiffAt
  have hq : ContDiffAt ℝ ∞ (fun z : E4 ↦ γ₀ * minkowskiQuad t₀ z) x :=
    contDiffAt_const.mul ((((h0.pow 2).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2).contDiffAt).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.pow 2).contDiffAt).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2).contDiffAt)
  have hfun : minkowskiInversion γ₀ t₀ =
      (fun z : E4 ↦ (γ₀ * minkowskiQuad t₀ z)⁻¹) • (fun z : E4 ↦ z - t₀ • coordVec 0) := by
    ext z i; simp [minkowskiQuad]
  rw [hfun]
  exact (hq.inv hx).smul (contDiff_id.sub contDiff_const).contDiffAt

private lemma westCoast_minkowskiInversion_deriv {γ₀ t₀ : ℝ} {x : E4}
    (hx : γ₀ * minkowskiQuad t₀ x ≠ 0) (u v : E4) :
    let q := γ₀ * minkowskiQuad t₀ x
    let dq := (γ₀ • ((2 * (x 0 - t₀)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) -
      (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) -
      (2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) -
      (2 * x 3) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)))
    let J := q⁻¹ • ContinuousLinearMap.id ℝ E4 +
      (-(q ^ 2)⁻¹ • dq).smulRight (x - t₀ • coordVec 0)
    westCoastMinkowskiBilin4CLM (J u) (J v) = q⁻¹ ^ 2 * westCoastMinkowskiBilin4CLM u v := by
  intro q dq J
  have hsymm := westCoastMinkowskiBilin4CLM_isSymm
  have hγ₀ : γ₀ ≠ 0 := left_ne_zero_of_mul hx
  have hself0 : westCoastMinkowskiBilin4CLM (x - t₀ • coordVec 0) (x - t₀ • coordVec 0) =
      minkowskiQuad t₀ x := by
    simp only [westCoastMinkowskiBilin4CLM_apply, minkowskiQuad, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, coordVec_apply, Fin.isValue]
    norm_num; ring
  have hself : westCoastMinkowskiBilin4CLM (x - t₀ • coordVec 0) (x - t₀ • coordVec 0) =
      q / γ₀ := by
    rw [hself0]; dsimp only [q]; field_simp [hγ₀]
  have hdq (w : E4) : dq w = 2 * γ₀ * westCoastMinkowskiBilin4CLM (x - t₀ • coordVec 0) w := by
    have hd : 2 * westCoastMinkowskiBilin4CLM (x - t₀ • coordVec 0) w =
        2 * (x 0 - t₀) * w 0 - 2 * x 1 * w 1 - 2 * x 2 * w 2 - 2 * x 3 * w 3 := by
      simp only [westCoastMinkowskiBilin4CLM_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, coordVec_apply, Fin.isValue]
      norm_num; ring
    dsimp only [dq]
    simp only [smul_apply, _root_.sub_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]
    calc
      γ₀ * ((2 * (x 0 - t₀)) * w 0 - (2 * x 1) * w 1 - (2 * x 2) * w 2 - (2 * x 3) * w 3)
        = γ₀ * (2 * (x 0 - t₀) * w 0 - 2 * x 1 * w 1 - 2 * x 2 * w 2 - 2 * x 3 * w 3) := by ring
      _ = γ₀ * (2 * westCoastMinkowskiBilin4CLM (x - t₀ • coordVec 0) w) := by rw [hd]
      _ = 2 * γ₀ * westCoastMinkowskiBilin4CLM (x - t₀ • coordVec 0) w := by ring
  have hJ (w : E4) : J w = q⁻¹ • w - ((q ^ 2)⁻¹ * dq w) • (x - t₀ • coordVec 0) := by
    dsimp only [J]
    simp only [_root_.add_apply, _root_.neg_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, neg_smul, sub_eq_add_neg]
  set y : E4 := x - t₀ • coordVec 0
  rw [hJ u, hJ v]
  simp only [map_sub, map_smul, _root_.sub_apply, smul_apply, smul_eq_mul]
  rw [hdq u, hdq v, hself]
  change q⁻¹ * (q⁻¹ * westCoastMinkowskiBilin4CLM u v -
      (q ^ 2)⁻¹ * (2 * γ₀ * westCoastMinkowskiBilin4CLM y u) * westCoastMinkowskiBilin4CLM y v) -
    (q ^ 2)⁻¹ * (2 * γ₀ * westCoastMinkowskiBilin4CLM y v) *
      (q⁻¹ * westCoastMinkowskiBilin4CLM.toBilinForm u y -
        (q ^ 2)⁻¹ * (2 * γ₀ * westCoastMinkowskiBilin4CLM y u) * (q / γ₀)) =
    q⁻¹ ^ 2 * westCoastMinkowskiBilin4CLM u v
  rw [hsymm.eq u y]
  change q⁻¹ * (q⁻¹ * westCoastMinkowskiBilin4CLM u v -
      (q ^ 2)⁻¹ * (2 * γ₀ * westCoastMinkowskiBilin4CLM y u) * westCoastMinkowskiBilin4CLM y v) -
    (q ^ 2)⁻¹ * (2 * γ₀ * westCoastMinkowskiBilin4CLM y v) *
      (q⁻¹ * westCoastMinkowskiBilin4CLM y u -
        (q ^ 2)⁻¹ * (2 * γ₀ * westCoastMinkowskiBilin4CLM y u) * (q / γ₀)) =
    q⁻¹ ^ 2 * westCoastMinkowskiBilin4CLM u v
  have hq_ne : q ≠ 0 := hx
  field_simp [hq_ne, hγ₀]
  ring

/-- **Shifted Minkowski inversion local isometry**: for any `U : Opens SphericalDom`, `γ₀ : ℝ`,
`t₀ : ℝ`, and nonvanishing `A₁(t, r) = γ₀ ((t - t₀)² - r²)` on `U`, the map
`minkowskiInversion γ₀ t₀ ∘ sphericalCartesian ∘ Subtype.val` is a local isometry from
`radialTimeMetric U (nonDissipativeFactor γ₀ t₀) (contDiff_nonDissipativeFactor γ₀ t₀) hAne`
into `westCoastMinkowskiMetric4`. -/
theorem isLocalIsometry_nonDissipative_westCoast (U : Opens SphericalDom) (γ₀ t₀ : ℝ)
    (hAne : ∀ x : U, nonDissipativeFactor γ₀ t₀ (openPt x 0) (openPt x 1) ≠ 0) :
    (radialTimeMetric U (nonDissipativeFactor γ₀ t₀) (contDiff_nonDissipativeFactor γ₀ t₀)
      hAne).IsLocalIsometry westCoastMinkowskiMetric4
        (minkowskiInversion γ₀ t₀ ∘ sphericalCartesian ∘ Subtype.val) := by
  let g := radialTimeMetric U (nonDissipativeFactor γ₀ t₀)
    (contDiff_nonDissipativeFactor γ₀ t₀) hAne
  have hsub_iso : (sphericalMinkowskiSub U).IsLocalIsometry westCoastMinkowskiMetric4
      (sphericalCartesian ∘ Subtype.val) := by
    rw [sphericalMinkowskiSub_def]
    exact isLocalIsometry_sphericalCartesian_westCoast.comp
      (sphericalMinkowskiMetric.isLocalIsometry_subtype_val (U := U))
  have hquad : ∀ x : U,
      γ₀ * minkowskiQuad t₀ (sphericalCartesian x.1) =
        nonDissipativeFactor γ₀ t₀ (openPt x 0) (openPt x 1) := fun x ↦ by
    rw [minkowskiQuad_sphericalCartesian t₀ x.1, nonDissipativeFactor_def, openPt_def]
  have hne_q : ∀ x : U, γ₀ * minkowskiQuad t₀ (sphericalCartesian x.1) ≠ 0 := fun x ↦ by
    rw [hquad x]; exact hAne x
  have hinv_mdiff : ∀ x : U,
      ContMDiffAt I4 I4 ∞ (minkowskiInversion γ₀ t₀) (sphericalCartesian x.1) :=
    fun x ↦ contMDiffAt_minkowskiInversion (hne_q x)
  have hcont : ContMDiff I4 I4 ∞
      (minkowskiInversion γ₀ t₀ ∘ sphericalCartesian ∘ Subtype.val) :=
    fun x ↦ (hinv_mdiff x).comp x (hsub_iso.contMDiff x)
  have hmf : ∀ (x : U) (v : T4 x),
      NormedSpace.fromTangentSpace (minkowskiInversion γ₀ t₀ (sphericalCartesian x.1))
        (mfderiv I4 I4 (minkowskiInversion γ₀ t₀ ∘ sphericalCartesian ∘ Subtype.val) x v) =
      let y := sphericalCartesian x.1
      let q := γ₀ * minkowskiQuad t₀ y
      let dq := (γ₀ • ((2 * (y 0 - t₀)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) -
        (2 * y 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) -
        (2 * y 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) -
        (2 * y 3) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)))
      (q⁻¹ • ContinuousLinearMap.id ℝ E4 +
        (-(q ^ 2)⁻¹ • dq).smulRight (y - t₀ • coordVec 0))
        (NormedSpace.fromTangentSpace (sphericalCartesian x.1)
          (mfderiv I4 I4 (sphericalCartesian ∘ (Subtype.val : U → SphericalDom)) x v)) := by
    intro x v
    have hd1 := (hinv_mdiff x).mdifferentiableAt (by simp)
    have hd2 := (hsub_iso.contMDiff x).mdifferentiableAt (by simp)
    change NormedSpace.fromTangentSpace _ (mfderiv I4 I4
      (minkowskiInversion γ₀ t₀ ∘ (sphericalCartesian ∘ Subtype.val)) x v) = _
    rw [mfderiv_comp_apply x hd1 hd2 v]
    have hfd := hasFDerivAt_minkowskiInversion (hne_q x)
    have hmf_inv : mfderiv I4 I4 (minkowskiInversion γ₀ t₀) (sphericalCartesian x.1) =
        (NormedSpace.fromTangentSpace
          (minkowskiInversion γ₀ t₀ (sphericalCartesian x.1))).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (minkowskiInversion γ₀ t₀) (sphericalCartesian x.1)).comp
            (NormedSpace.fromTangentSpace (sphericalCartesian x.1)).toContinuousLinearMap) := by
      ext w; exact DFunLike.congr_fun (mfderiv_eq_fderiv) w
    change NormedSpace.fromTangentSpace (minkowskiInversion γ₀ t₀ (sphericalCartesian x.1))
      (mfderiv I4 I4 (minkowskiInversion γ₀ t₀) (sphericalCartesian x.1)
        (mfderiv I4 I4 (sphericalCartesian ∘ (Subtype.val : U → SphericalDom)) x v)) = _
    rw [hmf_inv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, hfd.fderiv]
  have happly : ∀ (x : U) (v w : T4 x),
      westCoastMinkowskiMetric4
        ((minkowskiInversion γ₀ t₀ ∘ sphericalCartesian ∘ Subtype.val) x)
        (mfderiv I4 I4 (minkowskiInversion γ₀ t₀ ∘ sphericalCartesian ∘ Subtype.val) x v)
        (mfderiv I4 I4 (minkowskiInversion γ₀ t₀ ∘ sphericalCartesian ∘ Subtype.val) x w) =
      g x v w := by
    intro x v w
    rw [westCoastMinkowskiMetric4_apply]
    change westCoastMinkowskiBilin4CLM
      (NormedSpace.fromTangentSpace (minkowskiInversion γ₀ t₀ (sphericalCartesian x.1))
        (mfderiv I4 I4 (minkowskiInversion γ₀ t₀ ∘ sphericalCartesian ∘ Subtype.val) x v))
      (NormedSpace.fromTangentSpace (minkowskiInversion γ₀ t₀ (sphericalCartesian x.1))
        (mfderiv I4 I4 (minkowskiInversion γ₀ t₀ ∘ sphericalCartesian ∘ Subtype.val) x w)) = _
    rw [hmf x v, hmf x w, westCoast_minkowskiInversion_deriv (hne_q x)]
    have hiso := hsub_iso.apply_mfderiv x v w
    rw [westCoastMinkowskiMetric4_apply] at hiso
    change westCoastMinkowskiBilin4CLM
      (NormedSpace.fromTangentSpace (sphericalCartesian x.1)
        (mfderiv I4 I4 (sphericalCartesian ∘ (Subtype.val : U → SphericalDom)) x v))
      (NormedSpace.fromTangentSpace (sphericalCartesian x.1)
        (mfderiv I4 I4 (sphericalCartesian ∘ (Subtype.val : U → SphericalDom)) x w)) =
      sphericalMinkowskiSub U x v w at hiso
    rw [hiso, hquad x]
    exact (radialTimeMetric_apply U (nonDissipativeFactor γ₀ t₀)
      (contDiff_nonDissipativeFactor γ₀ t₀) hAne x v w).symm
  refine ⟨hcont, fun x ↦ ?_, happly⟩
  let f := minkowskiInversion γ₀ t₀ ∘ sphericalCartesian ∘ (Subtype.val : U → SphericalDom)
  let df : T4 x →L[ℝ] TangentSpace I4 (f x) := mfderiv I4 I4 f x
  have hinj : Function.Injective df := (injective_iff_map_eq_zero df).mpr fun v hv ↦
    (g.nondegenerate x).1 v fun w ↦ by
      rw [ContinuousLinearMap.toBilinForm_apply, ← happly x v w]
      change westCoastMinkowskiMetric4 (f x) (df v) (df w) = 0
      rw [hv, map_zero, _root_.zero_apply]
  have hfin : Module.finrank ℝ (T4 x) = Module.finrank ℝ (TangentSpace I4 (f x)) := by
    rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace]
  exact ⟨ContinuousLinearEquiv.ofBijective df (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj)), rfl⟩

/-- Compatibility bridge: any coordinate embedding pointwise equal to `sphericalCartesian` yields
a local isometry into `westCoastMinkowskiMetric4` under shifted Minkowski inversion. -/
theorem isLocalIsometry_nonDissipative_of_eq (U : Opens SphericalDom) (γ₀ t₀ : ℝ)
    (hAne : ∀ x : U, nonDissipativeFactor γ₀ t₀ (openPt x 0) (openPt x 1) ≠ 0)
    {φ : SphericalDom → E4} (hφ : ∀ x : SphericalDom, φ x = sphericalCartesian x) :
    (radialTimeMetric U (nonDissipativeFactor γ₀ t₀) (contDiff_nonDissipativeFactor γ₀ t₀)
      hAne).IsLocalIsometry westCoastMinkowskiMetric4
        (minkowskiInversion γ₀ t₀ ∘ φ ∘ Subtype.val) := by
  have heq : φ = sphericalCartesian := funext hφ
  rw [heq]
  exact isLocalIsometry_nonDissipative_westCoast U γ₀ t₀ hAne

/-- **Riemann flatness**: the Riemann `(1, 3)` curvature tensor vanishes identically for `A₁`. -/
theorem curvatureTensor_nonDissipative (U : Opens SphericalDom) (γ₀ t₀ : ℝ)
    (hAne : ∀ x : U, nonDissipativeFactor γ₀ t₀ (openPt x 0) (openPt x 1) ≠ 0) (x : U) :
    (radialTimeMetric U (nonDissipativeFactor γ₀ t₀)
      (contDiff_nonDissipativeFactor γ₀ t₀) hAne).leviCivitaConnection.curvatureTensor x = 0 :=
  curvatureTensor_eq_zero_of_isLocalIsometry_westCoast
    (radialTimeMetric U (nonDissipativeFactor γ₀ t₀) (contDiff_nonDissipativeFactor γ₀ t₀) hAne)
    (isLocalIsometry_nonDissipative_westCoast U γ₀ t₀ hAne) x

/-- **Disproof of `R_{μν} ≠ 0` (`main.tex:233, 263`)**: the Ricci tensor vanishes identically
for `A₁` (refuting the paper's claim that the traceless part of Ricci is non-vanishing). -/
theorem ricciTensor_nonDissipative (U : Opens SphericalDom) (γ₀ t₀ : ℝ)
    (hAne : ∀ x : U, nonDissipativeFactor γ₀ t₀ (openPt x 0) (openPt x 1) ≠ 0) (x : U) :
    (radialTimeMetric U (nonDissipativeFactor γ₀ t₀)
      (contDiff_nonDissipativeFactor γ₀ t₀) hAne).leviCivitaConnection.ricciTensor x = 0 :=
  CovariantDerivative.ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ x
    (curvatureTensor_nonDissipative U γ₀ t₀ hAne x)

/-- **Disproof (`main.tex:233, 263`)**: there exists no nonvanishing domain `U`,
parameters `γ₀, t₀`, and point `x : U` where the Ricci tensor of `A₁` is nonzero. -/
theorem nonDissipative_ricci_nonvanishing_refuted :
    ¬ (∃ (U : Opens SphericalDom) (γ₀ t₀ : ℝ)
      (hAne : ∀ x : U, nonDissipativeFactor γ₀ t₀ (openPt x 0) (openPt x 1) ≠ 0) (x : U),
      (radialTimeMetric U (nonDissipativeFactor γ₀ t₀)
        (contDiff_nonDissipativeFactor γ₀ t₀) hAne).leviCivitaConnection.ricciTensor x ≠ 0) :=
  fun ⟨U, γ₀, t₀, hAne, x, hne⟩ ↦ hne (ricciTensor_nonDissipative U γ₀ t₀ hAne x)

/-- **Scalar flatness (`main.tex:208`)**: the Ricci scalar vanishes identically for `A₁`. -/
theorem scalarCurvature_nonDissipative (U : Opens SphericalDom) (γ₀ t₀ : ℝ)
    (hAne : ∀ x : U, nonDissipativeFactor γ₀ t₀ (openPt x 0) (openPt x 1) ≠ 0) (x : U) :
    (radialTimeMetric U (nonDissipativeFactor γ₀ t₀)
      (contDiff_nonDissipativeFactor γ₀ t₀) hAne).scalarCurvature
      (radialTimeMetric U (nonDissipativeFactor γ₀ t₀)
        (contDiff_nonDissipativeFactor γ₀ t₀) hAne).leviCivitaConnection x = 0 :=
  (radialTimeMetric U (nonDissipativeFactor γ₀ t₀)
    (contDiff_nonDissipativeFactor γ₀ t₀) hAne).scalarCurvature_eq_zero_of_curvatureTensor_eq_zero
      _ x (curvatureTensor_nonDissipative U γ₀ t₀ hAne x)

/-- **Einstein flatness**: the Einstein tensor `G_{μν}` vanishes identically for `A₁`. -/
theorem einsteinTensor_nonDissipative (U : Opens SphericalDom) (γ₀ t₀ : ℝ)
    (hAne : ∀ x : U, nonDissipativeFactor γ₀ t₀ (openPt x 0) (openPt x 1) ≠ 0) (x : U) :
    einsteinTensor (radialTimeMetric U (nonDissipativeFactor γ₀ t₀)
      (contDiff_nonDissipativeFactor γ₀ t₀) hAne) x = 0 := by
  rw [einsteinTensor_def, ricciTensor_nonDissipative, scalarCurvature_nonDissipative]
  simp only [zero_div, zero_smul, sub_self]

/-- **Total stress-energy cancellation**: whenever Einstein's equations `G = T^{(m)} + T^{(φ)}`
hold for `A₁`, the total EMT vanishes identically (`T^{(m)} + T^{(φ)} = 0`), forcing
`ρ = -ρ_φ` and `p = -p_φ`. -/
theorem totalEMT_eq_zero_of_nonDissipative (U : Opens SphericalDom) (γ₀ t₀ : ℝ)
    (hAne : ∀ x : U, nonDissipativeFactor γ₀ t₀ (openPt x 0) (openPt x 1) ≠ 0)
    (u : Π x : U, T4 x) (ρ p : U → ℝ) (φ : U → ℝ) (V : ℝ → ℝ) (x : U)
    (hE : einsteinTensor (radialTimeMetric U (nonDissipativeFactor γ₀ t₀)
        (contDiff_nonDissipativeFactor γ₀ t₀) hAne) x =
      perfectFluidEMT (radialTimeMetric U (nonDissipativeFactor γ₀ t₀)
        (contDiff_nonDissipativeFactor γ₀ t₀) hAne) u ρ p x +
      scalarEMT (radialTimeMetric U (nonDissipativeFactor γ₀ t₀)
        (contDiff_nonDissipativeFactor γ₀ t₀) hAne) φ V x) :
    perfectFluidEMT (radialTimeMetric U (nonDissipativeFactor γ₀ t₀)
        (contDiff_nonDissipativeFactor γ₀ t₀) hAne) u ρ p x +
      scalarEMT (radialTimeMetric U (nonDissipativeFactor γ₀ t₀)
        (contDiff_nonDissipativeFactor γ₀ t₀) hAne) φ V x = 0 := by
  rw [← hE, einsteinTensor_nonDissipative]

end MinkowskiInversion

/-! ### 4. Scalar Wave Equation (`rk4waveequation`) & Trace Constraint (`traceconstraint`) -/

section WaveAndTrace

private lemma deriv_nonDissipativeFactor_t (γ₀ t₀ t r : ℝ) :
    deriv (fun s ↦ nonDissipativeFactor γ₀ t₀ s r) t = 2 * γ₀ * (t - t₀) :=
  (hasDerivAt_nonDissipativeFactor_t γ₀ t₀ t r).deriv

private lemma deriv_nonDissipativeFactor_r (γ₀ t₀ t r : ℝ) :
    deriv (fun s ↦ nonDissipativeFactor γ₀ t₀ t s) r = -(2 * γ₀ * r) := by
  have hd : HasDerivAt (fun s ↦ γ₀ * ((t - t₀) ^ 2 - s ^ 2)) (-(2 * γ₀ * r)) r := by
    simpa using (((hasDerivAt_const r ((t - t₀) ^ 2)).sub
      ((hasDerivAt_id r).fun_pow 2)).const_mul γ₀).congr_deriv (by simp; ring)
  simpa [nonDissipativeFactor_def] using hd.deriv

private lemma second_deriv_nonDissipativeFactor_t (γ₀ t₀ t r : ℝ) :
    deriv (fun s ↦ deriv (fun u ↦ nonDissipativeFactor γ₀ t₀ u r) s) t = 2 * γ₀ := by
  simp_rw [deriv_nonDissipativeFactor_t]
  exact (((hasDerivAt_id t).sub_const t₀).const_mul (2 * γ₀)).deriv.trans (by ring)

private lemma mixed_deriv_nonDissipativeFactor (γ₀ t₀ t r : ℝ) :
    deriv (fun s ↦ deriv (fun u ↦ nonDissipativeFactor γ₀ t₀ s u) r) t = 0 := by
  simp_rw [deriv_nonDissipativeFactor_r]
  exact deriv_const (x := t) (-(2 * γ₀ * r))

private lemma second_deriv_nonDissipativeFactor_r (γ₀ t₀ t r : ℝ) :
    deriv (fun s ↦ deriv (fun u ↦ nonDissipativeFactor γ₀ t₀ t u) s) r = -(2 * γ₀) := by
  simp_rw [deriv_nonDissipativeFactor_r]
  exact ((hasDerivAt_id r).const_mul (2 * γ₀)).neg.deriv.trans (by ring)

/-- **Klein--Gordon wave equation (`rk4waveequation`, `main.tex:199`)**:
`□_g φ + V'(φ) = 0 ↔
  φ̈ = (2 (2γ₀(t - t₀)) / (γ₀(t - t₀)² - γ₀r²)) φ̇ - V'(φ) / (γ₀(t - t₀)² - γ₀r²)²`. -/
theorem rk4waveequation_iff (U : Opens SphericalDom) (γ₀ t₀ : ℝ)
    (hAne : ∀ x : U, nonDissipativeFactor γ₀ t₀ (openPt x 0) (openPt x 1) ≠ 0)
    {φt : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φt) (V : ℝ → ℝ) (x : U) :
    let t := openPt x 0
    let r := openPt x 1
    let g := radialTimeMetric U (nonDissipativeFactor γ₀ t₀)
      (contDiff_nonDissipativeFactor γ₀ t₀) hAne
    (g.dalembertian (fun y : U ↦ φt (openPt y 0)) x + deriv V (φt t) = 0) ↔
      deriv (deriv φt) t =
        (2 * (2 * γ₀ * (t - t₀)) / (γ₀ * (t - t₀) ^ 2 - γ₀ * r ^ 2)) * deriv φt t -
          deriv V (φt t) / (γ₀ * (t - t₀) ^ 2 - γ₀ * r ^ 2) ^ 2 := by
  intro t r g
  have hkg := kleinGordon_homogeneous_iff U (nonDissipativeFactor γ₀ t₀)
    (contDiff_nonDissipativeFactor γ₀ t₀) hAne hφ V x
  dsimp only at hkg
  rw [hkg, deriv_nonDissipativeFactor_t,
    show nonDissipativeFactor γ₀ t₀ t r = γ₀ * (t - t₀) ^ 2 - γ₀ * r ^ 2 by
      rw [nonDissipativeFactor_def]; ring]
  constructor <;> intro h <;> linear_combination h

/-- **Trace constraint (`traceconstraint`, `main.tex:223, 228`)**:
from Einstein's equations `G = T^{(m)} + T^{(φ)}` and `R = 0`, we obtain
`T_m = ρ - 3p`, `T_φ = -A² φ̇² + 4 V(φ)`, `T_m + T_φ = 0`, and `ρ - 3p = A² φ̇² - 4 V(φ)`. -/
theorem traceConstraint_of_scalarCurvature_zero (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0)
    {φt : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φt) (ρ p : U → ℝ) (V : ℝ → ℝ) (x : U)
    (hE : einsteinTensor (radialTimeMetric U A hA hAne) x =
      perfectFluidEMT (radialTimeMetric U A hA hAne) (comovingVelocity U A) ρ p x +
        scalarEMT (radialTimeMetric U A hA hAne) (fun y : U ↦ φt (openPt y 0)) V x)
    (hR0 : (radialTimeMetric U A hA hAne).scalarCurvature
      (radialTimeMetric U A hA hAne).leviCivitaConnection x = 0) :
    let g := radialTimeMetric U A hA hAne
    let Tm := (g x).toBilinForm.metricTrace (g.nondegenerate x)
      (perfectFluidEMT g (comovingVelocity U A) ρ p x)
    let Tφ := (g x).toBilinForm.metricTrace (g.nondegenerate x)
      (scalarEMT g (fun y : U ↦ φt (openPt y 0)) V x)
    let a := A (openPt x 0) (openPt x 1)
    let phid := deriv φt (openPt x 0)
    Tm = ρ x - 3 * p x ∧
      Tφ = -(a ^ 2 * phid ^ 2) + 4 * V (φt (openPt x 0)) ∧
      Tm + Tφ = 0 ∧
      ρ x - 3 * p x = a ^ 2 * phid ^ 2 - 4 * V (φt (openPt x 0)) := by
  intro g Tm Tφ a phid
  have hTm : Tm = ρ x - 3 * p x :=
    trace_perfectFluidEMT_eq g (comovingVelocity U A) ρ p finrank_euclideanSpace_fin x
      (radialTimeMetric_comovingVelocity_self U A hA hAne x)
  have hTφ : Tφ = -(a ^ 2 * phid ^ 2) + 4 * V (φt (openPt x 0)) :=
    trace_scalarEMT_homogeneous_radialTime U A hA hAne hφ V x
  have htrE := metricTrace_einsteinTensor_eq_neg_scalarCurvature g finrank_euclideanSpace_fin x
  rw [hR0, neg_zero, hE, LinearMap.BilinForm.metricTrace_add] at htrE
  have hsum : Tm + Tφ = 0 := by dsimp only [Tm, Tφ, g] at htrE ⊢; exact htrE
  exact ⟨hTm, hTφ, hsum, by linarith⟩

/-- **Massless regime of the trace constraint (`main.tex:235, 239, 243`)**:
when `V(φ) = 0`, `A ≠ 0`, and `φ̇ ≠ 0`, we have `T_φ = -A² φ̇² < 0`, `ρ - 3p = A² φ̇² > 0`, and
`ρ > 3p`. -/
theorem traceConstraint_massless {ρ p a phid Vφ : ℝ} (ha : a ≠ 0) (hphid : phid ≠ 0)
    (hV : Vφ = 0) (hcon : ρ - 3 * p = a ^ 2 * phid ^ 2 - 4 * Vφ) :
    -(a ^ 2 * phid ^ 2) + 4 * Vφ < 0 ∧ 0 < ρ - 3 * p ∧ 3 * p < ρ := by
  have hsq : 0 < a ^ 2 * phid ^ 2 := mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hphid)
  rw [hV] at hcon ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Potential-dominated regime of the trace constraint (`main.tex:255, 259`)**:
when `4 V(φ) > A² φ̇²`, we have `T_φ > 0`, `ρ - 3p < 0`, and `p > ρ / 3`. -/
theorem traceConstraint_potentialDominated {ρ p a phid Vφ : ℝ} (hdom : a ^ 2 * phid ^ 2 < 4 * Vφ)
    (hcon : ρ - 3 * p = a ^ 2 * phid ^ 2 - 4 * Vφ) :
    0 < -(a ^ 2 * phid ^ 2) + 4 * Vφ ∧ ρ - 3 * p < 0 ∧ ρ / 3 < p :=
  ⟨by linarith, by linarith, by linarith⟩

end WaveAndTrace

/-! ### 5. Energy Conditions (`ec1`--`ec4`, `ρ_m`, `p_m`, SEC `condition`, SEC Trace Sign Repair) -/

section EnergyConditions

/-- Imperfect-fluid discriminant `Δ = √((ρ + p_r)² - 4 q²)` (`main.tex:296`). -/
def ecDelta (ρ p_r q : ℝ) : ℝ := Real.sqrt ((ρ + p_r) ^ 2 - 4 * q ^ 2)

lemma ecDelta_def (ρ p_r q : ℝ) :
    ecDelta ρ p_r q = Real.sqrt ((ρ + p_r) ^ 2 - 4 * q ^ 2) := by
  unfold ecDelta; rfl

@[simp] lemma ecDelta_isotropic (ρ p : ℝ) (hnonneg : 0 ≤ ρ + p) :
    ecDelta ρ p 0 = ρ + p := by
  rw [ecDelta_def]; simpa using Real.sqrt_sq hnonneg

/-- Algebraic null energy condition 1: `|ρ + p_r| - 2 |q| ≥ 0` (`ec1`, `main.tex:271`). -/
def AlgebraicNEC1 (ρ p_r q : ℝ) : Prop := 0 ≤ |ρ + p_r| - 2 * |q|

lemma algebraicNEC1_def (ρ p_r q : ℝ) : AlgebraicNEC1 ρ p_r q ↔ 0 ≤ |ρ + p_r| - 2 * |q| := by
  unfold AlgebraicNEC1; exact Iff.rfl

/-- Algebraic null energy condition 2: `ρ - p_r + 2 p_t + Δ ≥ 0` (`ec1`, `main.tex:272`). -/
def AlgebraicNEC2 (ρ p_r p_t q : ℝ) : Prop := 0 ≤ ρ - p_r + 2 * p_t + ecDelta ρ p_r q

lemma algebraicNEC2_def (ρ p_r p_t q : ℝ) :
    AlgebraicNEC2 ρ p_r p_t q ↔ 0 ≤ ρ - p_r + 2 * p_t + ecDelta ρ p_r q := by
  unfold AlgebraicNEC2; exact Iff.rfl

/-- Algebraic weak energy condition: `ρ - p_r + Δ ≥ 0` (`ec2`, `main.tex:278`). -/
def AlgebraicWEC (ρ p_r q : ℝ) : Prop := 0 ≤ ρ - p_r + ecDelta ρ p_r q

lemma algebraicWEC_def (ρ p_r q : ℝ) :
    AlgebraicWEC ρ p_r q ↔ 0 ≤ ρ - p_r + ecDelta ρ p_r q := by
  unfold AlgebraicWEC; exact Iff.rfl

/-- Algebraic dominant energy condition 1: `ρ - p_r ≥ 0` (`ec3`, `main.tex:284`). -/
def AlgebraicDEC1 (ρ p_r : ℝ) : Prop := 0 ≤ ρ - p_r

lemma algebraicDEC1_def (ρ p_r : ℝ) : AlgebraicDEC1 ρ p_r ↔ 0 ≤ ρ - p_r := by
  unfold AlgebraicDEC1; exact Iff.rfl

/-- Algebraic dominant energy condition 2: `ρ - p_r - 2 p_t + Δ ≥ 0` (`ec3`, `main.tex:285`). -/
def AlgebraicDEC2 (ρ p_r p_t q : ℝ) : Prop := 0 ≤ ρ - p_r - 2 * p_t + ecDelta ρ p_r q

lemma algebraicDEC2_def (ρ p_r p_t q : ℝ) :
    AlgebraicDEC2 ρ p_r p_t q ↔ 0 ≤ ρ - p_r - 2 * p_t + ecDelta ρ p_r q := by
  unfold AlgebraicDEC2; exact Iff.rfl

/-- Algebraic strong energy condition: `2 p_t + Δ ≥ 0` (`ec4`, `main.tex:291`). -/
def AlgebraicSEC (ρ p_r p_t q : ℝ) : Prop := 0 ≤ 2 * p_t + ecDelta ρ p_r q

lemma algebraicSEC_def (ρ p_r p_t q : ℝ) :
    AlgebraicSEC ρ p_r p_t q ↔ 0 ≤ 2 * p_t + ecDelta ρ p_r q := by
  unfold AlgebraicSEC; exact Iff.rfl

/-- Isotropic perfect-fluid (`p_r = p_t = p, q = 0`) reduction of the algebraic energy conditions
(`ec1`--`ec4`, `main.tex:271--292`). -/
theorem algebraicEC_isotropic_iff {ρ p : ℝ} (hnonneg : 0 ≤ ρ + p) :
    AlgebraicNEC1 ρ p 0 ∧
      (AlgebraicNEC2 ρ p p 0 ↔ 0 ≤ ρ + p) ∧
      (AlgebraicWEC ρ p 0 ↔ 0 ≤ ρ) ∧
      (AlgebraicDEC1 ρ p ↔ 0 ≤ ρ - p) ∧
      (AlgebraicDEC2 ρ p p 0 ↔ 0 ≤ ρ - p) ∧
      (AlgebraicSEC ρ p p 0 ↔ 0 ≤ ρ + 3 * p) := by
  rw [algebraicNEC1_def, algebraicNEC2_def, algebraicWEC_def, algebraicDEC1_def,
    algebraicDEC2_def, algebraicSEC_def, ecDelta_isotropic ρ p hnonneg]
  simp only [abs_zero, mul_zero, sub_zero, abs_nonneg, true_and]
  exact ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

section GeometricEC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Geometric Null Energy Condition (NEC): `T(k, k) ≥ 0` for all null vectors `g(k, k) = 0`
(`main.tex:266`). -/
def SatisfiesNEC (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (T : LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ k : TangentSpace I x, g x k k = 0 → 0 ≤ T k k

lemma satisfiesNEC_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (T : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    SatisfiesNEC g T ↔ ∀ k : TangentSpace I x, g x k k = 0 → 0 ≤ T k k := by
  unfold SatisfiesNEC; exact Iff.rfl

/-- Geometric Weak Energy Condition (WEC): `T(w, w) ≥ 0` for all timelike vectors
`g(w, w) > 0` in west-coast signature `(+,-,-,-)` (`main.tex:266`). -/
def SatisfiesWEC (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (T : LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ w : TangentSpace I x, 0 < g x w w → 0 ≤ T w w

lemma satisfiesWEC_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (T : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    SatisfiesWEC g T ↔ ∀ w : TangentSpace I x, 0 < g x w w → 0 ≤ T w w := by
  unfold SatisfiesWEC; exact Iff.rfl

section GeometricSEC

variable [FiniteDimensional ℝ E]

/-- Geometric Strong Energy Condition (SEC) in west-coast `(+,-,-,-)` signature:
`2 T(w, w) - tr_g(T) ≥ 0` for all unit timelike vectors `g(w, w) = 1`
(sharp repair of the sign typo `2 T(w, w) + T ≥ 0` in `main.tex:266`). -/
def SatisfiesSEC (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (T : LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ w : TangentSpace I x, g x w w = 1 →
    0 ≤ 2 * T w w - (g x).toBilinForm.metricTrace (g.nondegenerate x) T

lemma satisfiesSEC_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (T : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    SatisfiesSEC g T ↔ ∀ w : TangentSpace I x, g x w w = 1 →
      0 ≤ 2 * T w w - (g x).toBilinForm.metricTrace (g.nondegenerate x) T := by
  unfold SatisfiesSEC; exact Iff.rfl

/-- **Disproof & sharp repair of the SEC trace sign typo (`main.tex:266`)**:
in west-coast `(+,-,-,-)` signature, for `T = perfectFluidEMT g u ρ p x` with `g(u, u) = 1`,
`2 T(u, u) + tr_g(T) = 3(ρ - p)` (not `ρ + 3p`; e.g., `(ρ, p) = (1, -1)` has `ρ + 3p = -2 < 0`
yet `2 T(u, u) + tr_g(T) = 6 > 0`), whereas the repaired expression `2 T(u, u) - tr_g(T)` equals
`ρ + 3p` identically. -/
theorem sec_sign_typo_disproof_and_repair
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : Π y : M, TangentSpace I y) (ρ p : M → ℝ) (hdim : Module.finrank ℝ E = 4) (x : M)
    (hu : g x (u x) (u x) = 1) :
    let T := perfectFluidEMT g u ρ p x
    let trT := (g x).toBilinForm.metricTrace (g.nondegenerate x) T
    (2 * T (u x) (u x) + trT = 3 * (ρ x - p x)) ∧
      (2 * T (u x) (u x) - trT = ρ x + 3 * p x) ∧
      (ρ x = 1 → p x = -1 → ρ x + 3 * p x = -2 ∧ 2 * T (u x) (u x) + trT = 6) := by
  intro T trT
  have hTuu : T (u x) (u x) = ρ x := by simp only [T, perfectFluidEMT_apply, hu]; ring
  have htr : trT = ρ x - 3 * p x := trace_perfectFluidEMT_eq g u ρ p hdim x hu
  refine ⟨by rw [hTuu, htr]; ring, by rw [hTuu, htr]; ring, fun hρ hp ↦ ?_⟩
  rw [hTuu, htr, hρ, hp]; norm_num

end GeometricSEC

end GeometricEC

private lemma radialTime_perfectFluidEMT_apply {U : Opens SphericalDom} {A : ℝ → ℝ → ℝ}
    {hA : ContDiff ℝ ∞ (Function.uncurry A)} {hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0}
    (ρ p : U → ℝ) (x : U) (v : T4 x) :
    let g := radialTimeMetric U A hA hAne
    perfectFluidEMT g (comovingVelocity U A) ρ p x v v =
      (ρ x + p x) * (A (openPt x 0) (openPt x 1))⁻¹ ^ 2 * toOpenVec x v 0 ^ 2 -
        p x * g x v v := by
  intro g
  simp only [perfectFluidEMT_apply, comovingVelocity_def, map_smul, smul_apply, smul_eq_mul]
  have h0 : g x (openCoordField U 0 x) v =
      (A (openPt x 0) (openPt x 1))⁻¹ ^ 2 * toOpenVec x v 0 := by
    simp [g, radialTimeMetric_apply, sphericalMinkowskiSub_apply]
  rw [h0]
  have ha0 : A (openPt x 0) (openPt x 1) ≠ 0 := hAne x
  have hmul : A (openPt x 0) (openPt x 1) * (A (openPt x 0) (openPt x 1))⁻¹ = 1 :=
    mul_inv_cancel₀ ha0
  have h1 : A (openPt x 0) (openPt x 1) *
      ((A (openPt x 0) (openPt x 1))⁻¹ ^ 2 * toOpenVec x v 0) =
      (A (openPt x 0) (openPt x 1))⁻¹ * toOpenVec x v 0 := by
    calc
      A (openPt x 0) (openPt x 1) * ((A (openPt x 0) (openPt x 1))⁻¹ ^ 2 * toOpenVec x v 0)
        = (A (openPt x 0) (openPt x 1) * (A (openPt x 0) (openPt x 1))⁻¹) *
            ((A (openPt x 0) (openPt x 1))⁻¹ * toOpenVec x v 0) := by ring
      _ = (A (openPt x 0) (openPt x 1))⁻¹ * toOpenVec x v 0 := by rw [hmul, one_mul]
  rw [h1]
  ring

private lemma radialTime_timelike_unit_vec {U : Opens SphericalDom} {A : ℝ → ℝ → ℝ}
    {hA : ContDiff ℝ ∞ (Function.uncurry A)} (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0)
    (x : U) {c : ℝ} (hc : 1 ≤ c) :
    let a := A (openPt x 0) (openPt x 1)
    let w := (c * a) • openCoordField U 0 x + (Real.sqrt (c ^ 2 - 1) * a) • openCoordField U 1 x
    radialTimeMetric U A hA hAne x w w = 1 ∧ toOpenVec x w 0 = c * a := by
  intro a w
  have hs : Real.sqrt (c ^ 2 - 1) ^ 2 = c ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hw0 : toOpenVec x w 0 = c * a := by simp [w, coordVec_apply]
  have hw1 : toOpenVec x w 1 = Real.sqrt (c ^ 2 - 1) * a := by simp [w, coordVec_apply]
  have hw2 : toOpenVec x w 2 = 0 := by simp [w, coordVec_apply]
  have hw3 : toOpenVec x w 3 = 0 := by simp [w, coordVec_apply]
  refine ⟨?_, hw0⟩
  rw [radialTimeMetric_apply, sphericalMinkowskiSub_apply, hw0, hw1, hw2, hw3]
  have ha0 : a ≠ 0 := hAne x
  calc
    a⁻¹ ^ 2 * (c * a * (c * a) - Real.sqrt (c ^ 2 - 1) * a * (Real.sqrt (c ^ 2 - 1) * a) -
        openPt x 1 ^ 2 * (0 * 0) -
        (openPt x 1 * Real.sin (openPt x 2)) ^ 2 * (0 * 0))
      = (a⁻¹ * a) ^ 2 * (c ^ 2 - Real.sqrt (c ^ 2 - 1) ^ 2) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ ha0, hs]; ring

private lemma radialTime_timelike_t0_sq_ge {U : Opens SphericalDom} {A : ℝ → ℝ → ℝ}
    {hA : ContDiff ℝ ∞ (Function.uncurry A)} {hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0}
    (x : U) (w : T4 x) :
    radialTimeMetric U A hA hAne x w w ≤
      (A (openPt x 0) (openPt x 1))⁻¹ ^ 2 * toOpenVec x w 0 ^ 2 := by
  rw [radialTimeMetric_apply, sphericalMinkowskiSub_apply]
  have hpos : 0 < (A (openPt x 0) (openPt x 1))⁻¹ ^ 2 :=
    sq_pos_of_ne_zero (inv_ne_zero (hAne x))
  have hsph : toOpenVec x w 0 * toOpenVec x w 0 - toOpenVec x w 1 * toOpenVec x w 1 -
      openPt x 1 ^ 2 * (toOpenVec x w 2 * toOpenVec x w 2) -
      (openPt x 1 * Real.sin (openPt x 2)) ^ 2 * (toOpenVec x w 3 * toOpenVec x w 3) ≤
      toOpenVec x w 0 ^ 2 := by
    nlinarith [sq_nonneg (toOpenVec x w 1), sq_nonneg (openPt x 1 * toOpenVec x w 2),
      sq_nonneg (openPt x 1 * Real.sin (openPt x 2) * toOpenVec x w 3)]
  nlinarith

private lemma perfectFluidEMT_radialTime_nec_iff (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (ρ p : U → ℝ) (x : U) :
    let g := radialTimeMetric U A hA hAne
    SatisfiesNEC g (perfectFluidEMT g (comovingVelocity U A) ρ p x) ↔ 0 ≤ ρ x + p x := by
  intro g
  rw [satisfiesNEC_def]
  constructor
  · intro h
    let k := A (openPt x 0) (openPt x 1) • (openCoordField U 0 x + openCoordField U 1 x)
    have hk0 : toOpenVec x k 0 = A (openPt x 0) (openPt x 1) := by simp [k, coordVec_apply]
    have hk1 : toOpenVec x k 1 = A (openPt x 0) (openPt x 1) := by simp [k, coordVec_apply]
    have hk2 : toOpenVec x k 2 = 0 := by simp [k, coordVec_apply]
    have hk3 : toOpenVec x k 3 = 0 := by simp [k, coordVec_apply]
    have hnull : g x k k = 0 := by
      rw [radialTimeMetric_apply, sphericalMinkowskiSub_apply, hk0, hk1, hk2, hk3]; ring
    have hk := h k hnull
    rw [radialTime_perfectFluidEMT_apply, hnull, hk0, mul_zero, sub_zero] at hk
    have hsq : (A (openPt x 0) (openPt x 1))⁻¹ ^ 2 * A (openPt x 0) (openPt x 1) ^ 2 = 1 := by
      field_simp [hAne x]
    nlinarith
  · intro h k hk
    rw [radialTime_perfectFluidEMT_apply, hk, mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg h (sq_nonneg _)) (sq_nonneg _)

private lemma perfectFluidEMT_radialTime_wec_iff (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (ρ p : U → ℝ) (x : U) :
    let g := radialTimeMetric U A hA hAne
    SatisfiesWEC g (perfectFluidEMT g (comovingVelocity U A) ρ p x) ↔
      0 ≤ ρ x ∧ 0 ≤ ρ x + p x := by
  intro g
  have hu := radialTimeMetric_comovingVelocity_self U A hA hAne x
  rw [satisfiesWEC_def]
  constructor
  · intro h
    have hρ : 0 ≤ ρ x := by
      have hw := h (comovingVelocity U A x) (by rw [hu]; exact one_pos)
      rw [perfectFluidEMT_apply, hu] at hw
      linarith
    refine ⟨hρ, ?_⟩
    by_contra hneg
    push Not at hneg
    have hpos : 0 < -(ρ x + p x) := by linarith
    let c := 1 + (ρ x + 1) / (-(ρ x + p x))
    have hc1 : 1 ≤ c := by
      have hnn : 0 ≤ (ρ x + 1) / (-(ρ x + p x)) := div_nonneg (by linarith) hpos.le
      dsimp only [c]; linarith
    have hcn : ρ x + (ρ x + p x) * (c ^ 2 - 1) < 0 := by
      have h1 : (ρ x + 1) / (-(ρ x + p x)) ≤ c ^ 2 - 1 := by
        have hnn : 0 ≤ (ρ x + 1) / (-(ρ x + p x)) := div_nonneg (by linarith) hpos.le
        dsimp only [c]; nlinarith
      have h2 : ρ x / (-(ρ x + p x)) < (ρ x + 1) / (-(ρ x + p x)) :=
        div_lt_div_of_pos_right (by linarith) hpos
      have hmul : ρ x < -(ρ x + p x) * (c ^ 2 - 1) := (div_lt_iff₀' hpos).mp (by linarith)
      linarith
    obtain ⟨hw1, hw0⟩ := radialTime_timelike_unit_vec hAne x hc1
    have hw := h _ (by rw [hw1]; exact one_pos)
    rw [radialTime_perfectFluidEMT_apply, hw1, hw0, mul_one] at hw
    have hsq : (A (openPt x 0) (openPt x 1))⁻¹ ^ 2 *
        (c * A (openPt x 0) (openPt x 1)) ^ 2 = c ^ 2 := by
      field_simp [hAne x]
    rw [mul_assoc, hsq] at hw
    linarith
  · rintro ⟨hρ, hρp⟩ w hw
    rw [radialTime_perfectFluidEMT_apply]
    have hgw := radialTime_timelike_t0_sq_ge (hA := hA) (hAne := hAne) x w
    have h1 : 0 ≤ ρ x * g x w w := mul_nonneg hρ hw.le
    have h2 : 0 ≤ (ρ x + p x) *
        ((A (openPt x 0) (openPt x 1))⁻¹ ^ 2 * toOpenVec x w 0 ^ 2 - g x w w) :=
      mul_nonneg hρp (by linarith)
    linarith

private lemma perfectFluidEMT_radialTime_sec_iff (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (ρ p : U → ℝ) (x : U) :
    let g := radialTimeMetric U A hA hAne
    SatisfiesSEC g (perfectFluidEMT g (comovingVelocity U A) ρ p x) ↔
      0 ≤ ρ x + 3 * p x ∧ 0 ≤ ρ x + p x := by
  intro g
  have hu := radialTimeMetric_comovingVelocity_self U A hA hAne x
  have htr := trace_perfectFluidEMT_eq g (comovingVelocity U A) ρ p
    finrank_euclideanSpace_fin x hu
  rw [satisfiesSEC_def]
  constructor
  · intro h
    have h1 : 0 ≤ ρ x + 3 * p x := by
      have hw := h (comovingVelocity U A x) hu
      rw [perfectFluidEMT_apply, hu, htr] at hw
      linarith
    refine ⟨h1, ?_⟩
    by_contra hneg
    push Not at hneg
    have hpos : 0 < -(ρ x + p x) := by linarith
    let c := 1 + (ρ x + 3 * p x + 1) / (2 * (-(ρ x + p x)))
    have hc1 : 1 ≤ c := by
      have hnn : 0 ≤ (ρ x + 3 * p x + 1) / (2 * (-(ρ x + p x))) :=
        div_nonneg (by linarith) (by linarith)
      dsimp only [c]; linarith
    have hcn : ρ x + 3 * p x + 2 * (ρ x + p x) * (c ^ 2 - 1) < 0 := by
      have h1' : (ρ x + 3 * p x + 1) / (2 * (-(ρ x + p x))) ≤ c ^ 2 - 1 := by
        have hnn : 0 ≤ (ρ x + 3 * p x + 1) / (2 * (-(ρ x + p x))) :=
          div_nonneg (by linarith) (by linarith)
        dsimp only [c]; nlinarith
      have h2' : (ρ x + 3 * p x) / (2 * (-(ρ x + p x))) <
          (ρ x + 3 * p x + 1) / (2 * (-(ρ x + p x))) :=
        div_lt_div_of_pos_right (by linarith) (by linarith)
      have hmul : ρ x + 3 * p x < (2 * (-(ρ x + p x))) * (c ^ 2 - 1) :=
        (div_lt_iff₀' (by linarith : 0 < 2 * (-(ρ x + p x)))).mp (by linarith)
      linarith
    obtain ⟨hw1, hw0⟩ := radialTime_timelike_unit_vec hAne x hc1
    have hw := h _ hw1
    rw [radialTime_perfectFluidEMT_apply, hw1, hw0, htr, mul_one] at hw
    have hsq : (A (openPt x 0) (openPt x 1))⁻¹ ^ 2 *
        (c * A (openPt x 0) (openPt x 1)) ^ 2 = c ^ 2 := by
      field_simp [hAne x]
    rw [mul_assoc, hsq] at hw
    linarith
  · rintro ⟨hsec0, hρp⟩ w hw
    rw [radialTime_perfectFluidEMT_apply, hw, htr, mul_one]
    have hgw : 1 ≤ (A (openPt x 0) (openPt x 1))⁻¹ ^ 2 * toOpenVec x w 0 ^ 2 := by
      have hle := radialTime_timelike_t0_sq_ge (hA := hA) (hAne := hAne) x w
      linarith
    have h2 : 0 ≤ 2 * (ρ x + p x) *
        ((A (openPt x 0) (openPt x 1))⁻¹ ^ 2 * toOpenVec x w 0 ^ 2 - 1) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- **Geometric equivalence of NEC, WEC, and SEC** for `perfectFluidEMT` on `radialTimeMetric`:
1. `SatisfiesNEC ↔ ρ + p ≥ 0`
2. `SatisfiesWEC ↔ ρ ≥ 0 ∧ ρ + p ≥ 0`
3. `SatisfiesSEC ↔ ρ + 3p ≥ 0 ∧ ρ + p ≥ 0`. -/
theorem perfectFluidEMT_radialTime_ec_iff (U : Opens SphericalDom) (A : ℝ → ℝ → ℝ)
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0) (ρ p : U → ℝ) (x : U) :
    let g := radialTimeMetric U A hA hAne
    let T := perfectFluidEMT g (comovingVelocity U A) ρ p x
    (SatisfiesNEC g T ↔ 0 ≤ ρ x + p x) ∧
      (SatisfiesWEC g T ↔ 0 ≤ ρ x ∧ 0 ≤ ρ x + p x) ∧
      (SatisfiesSEC g T ↔ 0 ≤ ρ x + 3 * p x ∧ 0 ≤ ρ x + p x) :=
  ⟨perfectFluidEMT_radialTime_nec_iff U A hA hAne ρ p x,
    perfectFluidEMT_radialTime_wec_iff U A hA hAne ρ p x,
    perfectFluidEMT_radialTime_sec_iff U A hA hAne ρ p x⟩

private lemma nonDissipative_einstein_iff_rho_p (U : Opens SphericalDom) (γ₀ t₀ : ℝ)
    (hAne : ∀ x : U, nonDissipativeFactor γ₀ t₀ (openPt x 0) (openPt x 1) ≠ 0)
    {φt : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φt) (ρ p : U → ℝ) (V : ℝ → ℝ) (x : U) :
    let t := openPt x 0
    let r := openPt x 1
    let a := nonDissipativeFactor γ₀ t₀ t r
    let phid := deriv φt t
    let g := radialTimeMetric U (nonDissipativeFactor γ₀ t₀)
      (contDiff_nonDissipativeFactor γ₀ t₀) hAne
    (einsteinTensor g x =
      perfectFluidEMT g (comovingVelocity U (nonDissipativeFactor γ₀ t₀)) ρ p x +
        scalarEMT g (fun y : U ↦ φt (openPt y 0)) V x) ↔
      (ρ x = -(1 / 2 : ℝ) * a ^ 2 * phid ^ 2 - V (φt t) ∧
        p x = -(1 / 2 : ℝ) * a ^ 2 * phid ^ 2 + V (φt t)) := by
  intro t r a phid g
  have heq := einsteinTensor_eq_totalEMT_iff U (nonDissipativeFactor γ₀ t₀)
    (contDiff_nonDissipativeFactor γ₀ t₀) hAne hφ ρ p V x
  dsimp only at heq
  rw [deriv_nonDissipativeFactor_t, deriv_nonDissipativeFactor_r,
    second_deriv_nonDissipativeFactor_t, mixed_deriv_nonDissipativeFactor] at heq
  have hrr := second_deriv_nonDissipativeFactor_r γ₀ t₀ (openPt x 0) (openPt x 1)
  rw [hrr] at heq
  change _ ↔
    (3 * (2 * γ₀ * (t - t₀)) ^ 2 - 3 * (-(2 * γ₀ * r)) ^ 2 +
        2 * a * (-(2 * γ₀)) + 4 * a * (-(2 * γ₀ * r)) / r =
        ρ x + 1 / 2 * a ^ 2 * phid ^ 2 + V (φt t)) ∧
      (2 * a * (2 * γ₀) - 3 * (2 * γ₀ * (t - t₀)) ^ 2 +
        3 * (-(2 * γ₀ * r)) ^ 2 - 4 * a * (-(2 * γ₀ * r)) / r =
        p x + 1 / 2 * a ^ 2 * phid ^ 2 - V (φt t)) ∧
      (2 * a * (2 * γ₀) - 3 * (2 * γ₀ * (t - t₀)) ^ 2 +
        3 * (-(2 * γ₀ * r)) ^ 2 - 2 * a * (-(2 * γ₀ * r)) / r - 2 * a * (-(2 * γ₀)) =
        p x + 1 / 2 * a ^ 2 * phid ^ 2 - V (φt t)) ∧
      (2 * (0 : ℝ) / a = 0) at heq
  rw [heq]
  have hr0 : r ≠ 0 := (openPt_r_pos x).ne'
  have ha_def : a = γ₀ * ((t - t₀) ^ 2 - r ^ 2) := nonDissipativeFactor_def γ₀ t₀ t r
  have hdiv4 : 4 * a * (-(2 * γ₀ * r)) / r = -8 * γ₀ * a := by field_simp [hr0]; ring
  have hdiv2 : 2 * a * (-(2 * γ₀ * r)) / r = -4 * γ₀ * a := by field_simp [hr0]; ring
  rw [hdiv4, hdiv2]
  have h0_eq : 12 * γ₀ * (γ₀ * ((t - t₀) ^ 2 - r ^ 2) - a) = 0 := by rw [← ha_def]; ring
  constructor
  · rintro ⟨h1, h2, _, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hρ, hp⟩
    refine ⟨by linarith, by linarith, by linarith, by ring⟩

/-- **Effective fluid density and pressure (`main.tex:298--301, 306, 310, 344`)**:
for `A₁(t, r) = γ₀ ((t - t₀)² - r²)` solving Einstein's equations `G = T^{(m)} + T^{(φ)}`:
1. Matches the unsimplified formulas Eqs. (298)--(301):
   `ρ = 12 γ₀² (t - t₀)² - 12 r² γ₀² - 12 γ₀ A₁ - (1/2) A₁² φ̇² - V(φ)` and
   `p = -12 γ₀² (t - t₀)² + 12 r² γ₀² + 12 γ₀ A₁ - (1/2) A₁² φ̇² + V(φ)`.
2. Simplifies identically (`12 γ₀² (t - t₀)² - 12 r² γ₀² - 12 γ₀ A₁ = 0`) to:
   `ρ = -(1/2) A₁² φ̇² - V(φ)` and `p = -(1/2) A₁² φ̇² + V(φ)`.
3. Consequently `ρ + p = -(A₁² φ̇²) ≤ 0` (strictly `< 0` when `φ̇ ≠ 0`: fluid NEC violation),
   whereas scalar NEC `ρ_φ + p_φ = A₁² φ̇² ≥ 0` (`> 0` when `φ̇ ≠ 0`) always holds.
4. `ρ + 3p = 2 V(φ) - 2 φ̇² A₁²` (`main.tex:306`).
5. **SEC band equivalence (`condition`, `main.tex:310`)**: for `0 < A₁` and `0 ≤ V(φ)`,
   `0 ≤ ρ + 3p ↔ -(√V(φ) / A₁) ≤ φ̇ ∧ φ̇ ≤ √V(φ) / A₁`. -/
theorem nonDissipative_rho_p_eq (U : Opens SphericalDom) (γ₀ t₀ : ℝ)
    (hAne : ∀ x : U, nonDissipativeFactor γ₀ t₀ (openPt x 0) (openPt x 1) ≠ 0)
    {φt : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φt) (ρ p : U → ℝ) (V : ℝ → ℝ) (x : U)
    (hE : einsteinTensor (radialTimeMetric U (nonDissipativeFactor γ₀ t₀)
        (contDiff_nonDissipativeFactor γ₀ t₀) hAne) x =
      perfectFluidEMT (radialTimeMetric U (nonDissipativeFactor γ₀ t₀)
        (contDiff_nonDissipativeFactor γ₀ t₀) hAne)
        (comovingVelocity U (nonDissipativeFactor γ₀ t₀)) ρ p x +
      scalarEMT (radialTimeMetric U (nonDissipativeFactor γ₀ t₀)
        (contDiff_nonDissipativeFactor γ₀ t₀) hAne)
        (fun y : U ↦ φt (openPt y 0)) V x) :
    let t := openPt x 0
    let r := openPt x 1
    let a := nonDissipativeFactor γ₀ t₀ t r
    let phid := deriv φt t
    let ρ_φ := (1 / 2 : ℝ) * a ^ 2 * phid ^ 2 + V (φt t)
    let p_φ := (1 / 2 : ℝ) * a ^ 2 * phid ^ 2 - V (φt t)
    (ρ x = 12 * γ₀ ^ 2 * (t - t₀) ^ 2 - 12 * r ^ 2 * γ₀ ^ 2 - 12 * γ₀ * a -
        (1 / 2 : ℝ) * a ^ 2 * phid ^ 2 - V (φt t) ∧
      p x = -12 * γ₀ ^ 2 * (t - t₀) ^ 2 + 12 * r ^ 2 * γ₀ ^ 2 + 12 * γ₀ * a -
        (1 / 2 : ℝ) * a ^ 2 * phid ^ 2 + V (φt t)) ∧
      (ρ x = -(1 / 2 : ℝ) * a ^ 2 * phid ^ 2 - V (φt t) ∧
        p x = -(1 / 2 : ℝ) * a ^ 2 * phid ^ 2 + V (φt t)) ∧
      (ρ x + p x = -(a ^ 2 * phid ^ 2) ∧ ρ x + p x ≤ 0 ∧ (phid ≠ 0 → ρ x + p x < 0)) ∧
      (ρ_φ + p_φ = a ^ 2 * phid ^ 2 ∧ 0 ≤ ρ_φ + p_φ ∧ (phid ≠ 0 → 0 < ρ_φ + p_φ)) ∧
      (ρ x + 3 * p x = 2 * V (φt t) - 2 * phid ^ 2 * a ^ 2) ∧
      (0 < a → 0 ≤ V (φt t) →
        (0 ≤ ρ x + 3 * p x ↔ -(Real.sqrt (V (φt t)) / a) ≤ phid ∧
          phid ≤ Real.sqrt (V (φt t)) / a)) := by
  intro t r a phid ρ_φ p_φ
  obtain ⟨hρ_simp, hp_simp⟩ :=
    (nonDissipative_einstein_iff_rho_p U γ₀ t₀ hAne hφ ρ p V x).mp hE
  have ha0 : a ≠ 0 := hAne x
  have ha_def : a = γ₀ * ((t - t₀) ^ 2 - r ^ 2) := nonDissipativeFactor_def γ₀ t₀ t r
  have hcancel : 12 * γ₀ ^ 2 * (t - t₀) ^ 2 - 12 * r ^ 2 * γ₀ ^ 2 - 12 * γ₀ * a = 0 := by
    calc
      12 * γ₀ ^ 2 * (t - t₀) ^ 2 - 12 * r ^ 2 * γ₀ ^ 2 - 12 * γ₀ * a
        = 12 * γ₀ * (γ₀ * ((t - t₀) ^ 2 - r ^ 2) - a) := by ring
      _ = 0 := by rw [← ha_def]; ring
  refine ⟨⟨by linarith, by linarith⟩, ⟨hρ_simp, hp_simp⟩, ?_, ?_, by linarith, fun ha_pos hV ↦ ?_⟩
  · have hsum : ρ x + p x = -(a ^ 2 * phid ^ 2) := by linarith
    refine ⟨hsum, ?_, fun hphid ↦ ?_⟩
    · rw [hsum]; exact neg_nonpos.mpr (mul_nonneg (sq_nonneg a) (sq_nonneg phid))
    · rw [hsum]; exact neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero ha0) (sq_pos_of_ne_zero hphid))
  · have hsum : ρ_φ + p_φ = a ^ 2 * phid ^ 2 := by dsimp only [ρ_φ, p_φ]; ring
    refine ⟨hsum, ?_, fun hphid ↦ ?_⟩
    · rw [hsum]; exact mul_nonneg (sq_nonneg a) (sq_nonneg phid)
    · rw [hsum]; exact mul_pos (sq_pos_of_ne_zero ha0) (sq_pos_of_ne_zero hphid)
  · have hsec_eq : 0 ≤ ρ x + 3 * p x ↔ |phid| ≤ Real.sqrt (V (φt t)) / a := by
      rw [← sq_le_sq₀ (abs_nonneg phid) (div_nonneg (Real.sqrt_nonneg _) ha_pos.le),
        sq_abs, div_pow, Real.sq_sqrt hV, le_div_iff₀ (sq_pos_of_pos ha_pos)]
      have h3 : ρ x + 3 * p x = 2 * V (φt t) - 2 * phid ^ 2 * a ^ 2 := by linarith
      rw [h3]
      constructor <;> intro h <;> linarith
    exact hsec_eq.trans abs_le

end EnergyConditions

/-! ### 6. Non-Vacuity Joint Witness -/

section JointWitness

/-- **Joint non-vacuity witness**: on `U = {x | -1/2 < t ∧ r < 1}` with `γ₀ = 1, t₀ = -2, r_b = 1`,
homogeneous linear scalar field `φt(t) = t` (`φ̇ = 1`), zero potential `V = 0`, and point
`x₀ = (0, 1/2, π/2, 0) ∈ U`, simultaneously witnesses:
1. `A₁ > 0` on `U`, local isometry to `westCoastMinkowskiMetric4`, vanishing Riemann, Ricci,
   scalar curvature, and Einstein tensor, and `G = T^{(m)} + T^{(φ)}` on `U`;
2. Positive, strictly decreasing scale factor `Y₁` on `[0, ∞)` with `Y₁ → 0`, and finite
   comoving proper time `∫_[0, ∞) A₁⁻¹ dt < ∞`;
3. Scalar NEC satisfaction (`ρ_φ + p_φ > 0`) alongside fluid NEC and SEC violation (`ρ + p < 0`,
   `ρ + 3p < 0`). -/
theorem nonDissipative_joint_witness :
    let c : ∀ i : Fin 4, Continuous (fun x : SphericalDom ↦ x.1 i) :=
      fun i ↦ (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    let U : Opens SphericalDom := ⟨{x : SphericalDom | -(1 / 2 : ℝ) < x.1 0 ∧ x.1 1 < 1},
      (isOpen_lt continuous_const (c 0)).inter (isOpen_lt (c 1) continuous_const)⟩
    let γ₀ : ℝ := 1
    let t₀ : ℝ := -2
    let A := nonDissipativeFactor γ₀ t₀
    have hA : ContDiff ℝ ∞ (Function.uncurry A) := contDiff_nonDissipativeFactor γ₀ t₀
    have hAne : ∀ x : U, A (openPt x 0) (openPt x 1) ≠ 0 := fun x ↦ by
      have hx : -(1 / 2 : ℝ) < openPt x 0 ∧ openPt x 1 < 1 := by rw [openPt_def]; exact x.2
      have hpos : 0 < A (openPt x 0) (openPt x 1) := by
        dsimp only [A, γ₀]; rw [nonDissipativeFactor_def]
        nlinarith [hx.1, hx.2, openPt_r_pos x]
      exact hpos.ne'
    let g := radialTimeMetric U A hA hAne
    let φt : ℝ → ℝ := fun t ↦ t
    let V : ℝ → ℝ := fun _ ↦ 0
    let ρ : U → ℝ := fun x ↦ -(1 / 2 : ℝ) * A (openPt x 0) (openPt x 1) ^ 2
    let p : U → ℝ := fun x ↦ -(1 / 2 : ℝ) * A (openPt x 0) (openPt x 1) ^ 2
    let x₀ : U := ⟨mkSphericalDom 0 (1 / 2) (Real.pi / 2) 0 (by norm_num)
      (Set.mem_Ioo.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩),
      ⟨by rw [mkSphericalDom_coe, mkSphericalPt_zero]; norm_num,
        by rw [mkSphericalDom_coe, mkSphericalPt_one]; norm_num⟩⟩
    (∀ x : U, 0 < A (openPt x 0) (openPt x 1)) ∧
      g.IsLocalIsometry westCoastMinkowskiMetric4
        (minkowskiInversion γ₀ t₀ ∘ sphericalCartesian ∘ Subtype.val) ∧
      (∀ x : U, g.leviCivitaConnection.curvatureTensor x = 0 ∧
        g.leviCivitaConnection.ricciTensor x = 0 ∧
        g.scalarCurvature g.leviCivitaConnection x = 0 ∧
        einsteinTensor g x = 0 ∧
        einsteinTensor g x =
          perfectFluidEMT g (comovingVelocity U A) ρ p x +
            scalarEMT g (fun y : U ↦ φt (openPt y 0)) V x) ∧
      (StrictAntiOn (fun t ↦ nonDissipativeScaleFactor γ₀ t₀ t (openPt x₀ 1)) (Ici 0) ∧
        Tendsto (fun t ↦ nonDissipativeScaleFactor γ₀ t₀ t (openPt x₀ 1)) atTop (𝓝 0) ∧
        IntegrableOn (fun t ↦ (A t (openPt x₀ 1))⁻¹) (Ici 0) volume ∧
        (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (A t (openPt x₀ 1))⁻¹) < ⊤) ∧
      (ρ x₀ + p x₀ < 0 ∧ ρ x₀ + 3 * p x₀ < 0 ∧
        0 < (1 / 2 : ℝ) * A (openPt x₀ 0) (openPt x₀ 1) ^ 2 * deriv φt (openPt x₀ 0) ^ 2 +
          V (φt (openPt x₀ 0)) +
          ((1 / 2 : ℝ) * A (openPt x₀ 0) (openPt x₀ 1) ^ 2 * deriv φt (openPt x₀ 0) ^ 2 -
            V (φt (openPt x₀ 0)))) := by
  intro c U γ₀ t₀ A hA hAne g φt V ρ p x₀
  have hA_pos : ∀ x : U, 0 < A (openPt x 0) (openPt x 1) := fun x ↦ by
    have hx : -(1 / 2 : ℝ) < openPt x 0 ∧ openPt x 1 < 1 := by rw [openPt_def]; exact x.2
    dsimp only [A, γ₀]; rw [nonDissipativeFactor_def]
    nlinarith [hx.1, hx.2, openPt_r_pos x]
  have hEin : ∀ x : U, einsteinTensor g x =
      perfectFluidEMT g (comovingVelocity U A) ρ p x +
        scalarEMT g (fun y : U ↦ φt (openPt y 0)) V x := fun x ↦ by
    refine (nonDissipative_einstein_iff_rho_p U γ₀ t₀ hAne (φt := φt) contDiff_id ρ p V x).mpr ?_
    have hphid : deriv φt (openPt x 0) = 1 := congrFun deriv_id'' (openPt x 0)
    dsimp only [A, φt, V, ρ, p]
    rw [hphid, one_pow, mul_one, sub_zero, add_zero]
    exact ⟨rfl, rfl⟩
  have hx₀ : -(1 / 2 : ℝ) < openPt x₀ 0 ∧ openPt x₀ 1 < 1 := by rw [openPt_def]; exact x₀.2
  have hr0_mem : openPt x₀ 1 ∈ Icc (0 : ℝ) 1 := ⟨(openPt_r_pos x₀).le, hx₀.2.le⟩
  obtain ⟨_, _, hanti, htend, _⟩ := nonDissipativeScaleFactor_pos_strictAnti_tendsto
    (γ₀ := 1) (r_b := 1) (t₀ := -2) one_pos (by norm_num) (by norm_num) hr0_mem
  obtain ⟨hint_Ici, _, _, hlint_lt, _⟩ := comovingProperTime_finite_pos
    (γ₀ := 1) (t₀ := -2) (r := openPt x₀ 1) one_pos (openPt_r_pos x₀) (by linarith)
  have ha_x0 : 0 < A (openPt x₀ 0) (openPt x₀ 1) := hA_pos x₀
  have hphid_x0 : deriv φt (openPt x₀ 0) = 1 := congrFun deriv_id'' (openPt x₀ 0)
  have hnec_x0 : ρ x₀ + p x₀ < 0 := by dsimp only [ρ, p]; nlinarith [sq_pos_of_pos ha_x0]
  have hsec_x0 : ρ x₀ + 3 * p x₀ < 0 := by dsimp only [ρ, p]; nlinarith [sq_pos_of_pos ha_x0]
  have hsc_x0 : 0 < (1 / 2 : ℝ) * A (openPt x₀ 0) (openPt x₀ 1) ^ 2 * deriv φt (openPt x₀ 0) ^ 2 +
      V (φt (openPt x₀ 0)) +
      ((1 / 2 : ℝ) * A (openPt x₀ 0) (openPt x₀ 1) ^ 2 * deriv φt (openPt x₀ 0) ^ 2 -
        V (φt (openPt x₀ 0))) := by
    rw [hphid_x0]; dsimp only [V]; nlinarith [sq_pos_of_pos ha_x0]
  exact ⟨hA_pos, isLocalIsometry_nonDissipative_westCoast U γ₀ t₀ hAne,
    fun x ↦ ⟨curvatureTensor_nonDissipative U γ₀ t₀ hAne x,
      ricciTensor_nonDissipative U γ₀ t₀ hAne x,
      scalarCurvature_nonDissipative U γ₀ t₀ hAne x,
      einsteinTensor_nonDissipative U γ₀ t₀ hAne x,
      hEin x⟩,
    ⟨hanti, htend, hint_Ici, hlint_lt⟩, hnec_x0, hsec_x0, hsc_x0⟩

end JointWitness

end LocalNotation

end Papers.arxiv_2605_28246

end
