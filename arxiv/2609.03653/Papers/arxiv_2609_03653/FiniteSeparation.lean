module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "The derived set of multiple
   star polylogarithms", arXiv:2609.03653, https://arxiv.org/abs/2609.03653. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03653.StrictMLR
public import Papers.arxiv_2609_03653.Univalence
public import Mathlib.Analysis.Calculus.DSlope

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Section 4: Logarithmic Derivatives, Self-Monotonicity, and Finite Curve Separation

Formalizes Section 4 (`\eqref{Fint}`–`\eqref{strongquotientfinite}`, Proposition
`\ref{logderivative}`, `\eqref{selfmonotonicity}`, Proposition `\ref{finitecross}`, and Theorem
`\ref{finiteseparation}`) of Jiangtao Li (`arXiv:2609.03653`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Section 4 (`\eqref{Fint}`–`\eqref{strongquotientfinite}`, Proposition `\ref{logderivative}`,
`\eqref{selfmonotonicity}`, Proposition `\ref{finitecross}`, Theorem `\ref{finiteseparation}`) of
`The_derived_set_of_multiple_star_polylogarithms.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped unitInterval BigOperators Real

namespace Papers.arxiv_2609_03653

/-! ### 1. Integral Representation of `finF`, `finFhat`, Nonvanishing, and Stieltjes Helpers -/

section FinFAndFhat

private lemma zero_mem_slitOne : (0 : ℂ) ∈ slitOne := mem_slitOne_iff.mpr (Or.inr (by norm_num))
private lemma neg_one_mem_slitOne : (-1 : ℂ) ∈ slitOne :=
  mem_slitOne_iff.mpr (Or.inr (by norm_num))
private lemma one_sub_ne_zero_of_mem_slitOne {w : ℂ} (hw : w ∈ slitOne) : 1 - w ≠ 0 :=
  fun h ↦ by have : w = 1 := (sub_eq_zero.mp h).symm; subst this; simp [mem_slitOne_iff] at hw
private lemma im_exp_I_mul_pos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    0 < (Complex.exp (Complex.I * θ)).im := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_im]; exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
private lemma coeffA_one_ne_zero {k : List ℕ+} (hk : k ≠ []) : (coeffA k 1 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (coeffA_pos hk 1).ne'
private lemma integrableOn_id_mul_sigma {k : List ℕ+} (hk : k ≠ []) :
    IntegrableOn (fun t : ℝ ↦ t * sigmaDensity k t) (Ioo 0 1) volume :=
  (sigmaDensity_integrableOn hk).bdd_mul (c := (1 : ℝ)) continuous_id.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_of_nonneg ht.1.le]; exact ht.2.le)
private lemma integral_id_mul_sigma_div {k : List ℕ+} (hk : k ≠ []) :
    (∫ t in Ioo (0 : ℝ) 1, t * sigmaDensity k t / coeffA k 1) = 1 := by
  rw [integral_div, show (∫ t in Ioo (0 : ℝ) 1, t * sigmaDensity k t) = coeffA k 1 by
    simpa only [pow_one] using (coeffA_eq_integral_sigmaDensity hk 1).symm,
    div_self (coeffA_pos hk 1).ne']
private lemma hasFPowerSeriesOnBall_finH {k : List ℕ+} (hk : k ≠ []) :
    HasFPowerSeriesOnBall (finH k)
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ (coeffA k m : ℂ))) 0 1 := by
  refine ⟨?_, zero_lt_one, fun {y} hy ↦ ?_⟩
  · simpa using FormalMultilinearSeries.le_radius_of_bound _ 1 (r := 1) fun m ↦ by
      rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (coeffA_nonneg k m)]; exact coeffA_le_one k m
  · rw [zero_add]; refine (hasSum_finH_ball hk (by
      rw [mem_unitDiscU_iff, ← ENNReal.ofReal_lt_one, ofReal_norm]
      simpa [Metric.mem_eball, edist_zero_right] using hy)).congr_fun fun m ↦ by
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
private lemma deriv_finF_eq_deriv_finH (k : List ℕ+) {z : ℂ} (hz : z ∈ slitOne) :
    deriv (finF k) z = deriv (finH k) z := by
  rw [show finF k = fun w ↦ finH k w - 1 from funext (finF_def k)]
  exact ((analyticOnNhd_finH_slitOne k z hz).differentiableAt.hasDerivAt.sub_const 1).deriv

/-- For the empty index `[]`, `finF []` vanishes identically. -/
@[simp, grind =] theorem finF_nil (z : ℂ) : finF [] z = 0 := by rw [finF_def, finH_nil, sub_self]

/-- At `z = 0`, `finF k 0 = 0` for every finite index `k`. -/
@[simp, grind =] theorem finF_zero : ∀ k : List ℕ+, finF k 0 = 0
  | [] => finF_nil 0
  | a :: as => by rw [finF_def, (inStieltjesT_finH (List.cons_ne_nil a as)).apply_zero, sub_self]

/-- For every finite index `k`, `finF k` is complex-differentiable on `slitOne`. -/
theorem differentiableOn_finF_slitOne (k : List ℕ+) : DifferentiableOn ℂ (finF k) slitOne :=
  (show finF k = fun z ↦ finH k z - 1 from funext (finF_def k)) ▸
    (differentiableOn_finH_slitOne k).sub (differentiableOn_const 1)

/-- For every finite index `k`, `finF k` is analytic on `slitOne`. -/
theorem analyticOnNhd_finF_slitOne (k : List ℕ+) : AnalyticOnNhd ℂ (finF k) slitOne :=
  (Complex.analyticOnNhd_iff_differentiableOn isOpen_slitOne).2 (differentiableOn_finF_slitOne k)

/-- Equation `\eqref{Fint}`: `finF k z = z * ∫ t in Ioo 0 1, t * sigmaDensity k t / (1 - t z)`
for nonempty `k` and `z ∈ slitOne`. -/
theorem finF_eq_mul_integral {k : List ℕ+} (hk : k ≠ []) {z : ℂ} (hz : z ∈ slitOne) :
    finF k z =
      z * ∫ t in Ioo (0 : ℝ) 1, ((t * sigmaDensity k t : ℝ) : ℂ) / (1 - (t : ℂ) * z) := by
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, 1 - (t : ℂ) * z ≠ 0 :=
    fun t ht ↦ mul_comm z t ▸ one_sub_mul_ne_zero_of_mem_slitOne hz t ht.1 ht.2
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (Continuous.norm (by fun_prop : Continuous fun t : ℝ ↦ 1 - (t : ℂ) * z)).continuousOn
  have h2 : IntegrableOn (fun t : ℝ ↦ (sigmaDensity k t : ℂ)) (Ioo (0 : ℝ) 1) volume :=
    (sigmaDensity_integrableOn hk).ofReal
  have h1 : IntegrableOn (fun t : ℝ ↦ (sigmaDensity k t : ℂ) / (1 - (t : ℂ) * z))
      (Ioo (0 : ℝ) 1) volume := (h2.bdd_mul ((ContinuousOn.inv₀ (by fun_prop) fun t ht ↦
        hne t (Ioo_subset_Icc_self ht)).aestronglyMeasurable measurableSet_Ioo)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; rw [Pi.inv_apply, norm_inv]
        exact inv_anti₀ (norm_pos_iff.mpr (hne t₀ ht₀)) (hmin (Ioo_subset_Icc_self ht)))).congr
    (ae_of_all _ fun _ ↦ by simp [div_eq_mul_inv, mul_comm])
  rw [finF_def, finH_eq_integral_sigmaDensity hk z hz]
  nth_rw 2 [← show (∫ t in Ioo (0 : ℝ) 1, (sigmaDensity k t : ℂ)) = 1 by
    rw [integral_complex_ofReal, integral_sigmaDensity_eq_one hk, Complex.ofReal_one]]
  rw [← integral_sub h1 h2, ← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo
    fun t ht ↦ by have ht0 := hne t (Ioo_subset_Icc_self ht); push_cast; field_simp [ht0]; ring

/-- For nonempty `k`, the derivative of `finF k` at `0` equals `coeffA k 1`. -/
theorem deriv_finF_zero {k : List ℕ+} (hk : k ≠ []) : deriv (finF k) 0 = (coeffA k 1 : ℂ) := by
  rw [deriv_finF_eq_deriv_finH k zero_mem_slitOne,
    (hasFPowerSeriesOnBall_finH hk).hasFPowerSeriesAt.deriv]; simp

/-- Normalized divided difference `finFhat k z = dslope (finF k) 0 z / coeffA k 1`
(`\eqref{Fhat}`). -/
def finFhat (k : List ℕ+) (z : ℂ) : ℂ := dslope (finF k) 0 z / (coeffA k 1 : ℂ)

/-- Definitional unfolding lemma for `finFhat`. -/
theorem finFhat_def (k : List ℕ+) :
    finFhat k = fun z ↦ dslope (finF k) 0 z / (coeffA k 1 : ℂ) := by funext z; rw [finFhat]

/-- Application lemma for `finFhat`. -/
theorem finFhat_apply (k : List ℕ+) (z : ℂ) :
    finFhat k z = dslope (finF k) 0 z / (coeffA k 1 : ℂ) := by rw [finFhat]

/-- At `z = 0`, `finFhat k 0 = 1` for every nonempty finite index `k`. -/
@[simp, grind =] theorem finFhat_zero {k : List ℕ+} (hk : k ≠ []) : finFhat k 0 = 1 := by
  rw [finFhat_apply, dslope_same, deriv_finF_zero hk, div_self (coeffA_one_ne_zero hk)]

private lemma dslope_finF_of_ne_zero (k : List ℕ+) {z : ℂ} (hz : z ≠ 0) :
    dslope (finF k) 0 z = finF k z / z := by
  rw [dslope_of_ne _ hz, slope_def_field, sub_zero, finF_zero, sub_zero]

/-- For `z ≠ 0`, `finFhat k z = finF k z / ((coeffA k 1 : ℂ) * z)`. -/
theorem finFhat_of_ne_zero (k : List ℕ+) {z : ℂ} (hz : z ≠ 0) :
    finFhat k z = finF k z / ((coeffA k 1 : ℂ) * z) := by
  rw [finFhat_apply, dslope_finF_of_ne_zero k hz, div_div, mul_comm]

/-- For nonempty `k` and all `z : ℂ`, `finF k z = (coeffA k 1 : ℂ) * z * finFhat k z`. -/
theorem finF_eq_mul_finFhat {k : List ℕ+} (hk : k ≠ []) (z : ℂ) :
    finF k z = (coeffA k 1 : ℂ) * z * finFhat k z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [finFhat_of_ne_zero k hz]; field_simp [hz, coeffA_one_ne_zero hk]

/-- Equation `\eqref{Fhat}`: Stieltjes density integral for `finFhat k` on `slitOne`. -/
theorem finFhat_eq_density_integral {k : List ℕ+} (hk : k ≠ []) {z : ℂ} (hz : z ∈ slitOne) :
    finFhat k z = ∫ t in Ioo (0 : ℝ) 1,
      ((t * sigmaDensity k t / coeffA k 1 : ℝ) : ℂ) / (1 - (t : ℂ) * z) := by
  by_cases hz0 : z = 0
  · subst hz0; simp only [finFhat_zero hk, mul_zero, sub_zero, div_one]
    rw [integral_complex_ofReal, integral_id_mul_sigma_div hk, Complex.ofReal_one]
  · rw [finFhat_of_ne_zero k hz0, finF_eq_mul_integral hk hz, mul_comm ((coeffA k 1 : ℂ)) z,
      mul_div_mul_left _ _ hz0, ← integral_div]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by push_cast; ring

/-- For every nonempty finite index `k`, `finFhat k ∈ InStieltjesT`. -/
theorem inStieltjesT_finFhat {k : List ℕ+} (hk : k ≠ []) : InStieltjesT (finFhat k) :=
  (inStieltjesT_of_density_Ioo (fun t ht ↦ div_nonneg (mul_nonneg ht.1.le
    (sigmaDensity_pos hk t ht).le) (coeffA_pos hk 1).le) ((integrableOn_id_mul_sigma hk).div_const
    _) (integral_id_mul_sigma_div hk)).congr fun _ hz ↦ finFhat_eq_density_integral hk hz

/-- For nonempty `k`, `finFhat k` has no zeros in `slitOne`. -/
theorem finFhat_ne_zero_of_mem_slitOne {k : List ℕ+} (hk : k ≠ []) {z : ℂ} (hz : z ∈ slitOne) :
    finFhat k z ≠ 0 := (inStieltjesT_finFhat hk).ne_zero_of_mem_slitOne hz

/-- For nonempty `k`, `finF k` has no nonzero zeros in `slitOne`. -/
theorem finF_ne_zero_of_mem_slitOne_ne_zero {k : List ℕ+} (hk : k ≠ []) {z : ℂ}
    (hz : z ∈ slitOne) (hz0 : z ≠ 0) : finF k z ≠ 0 :=
  (finF_eq_mul_finFhat hk z) ▸ mul_ne_zero (mul_ne_zero (coeffA_one_ne_zero hk) hz0)
    (finFhat_ne_zero_of_mem_slitOne hk hz)

/-- Along the negative real ray, `finH k (-x) → 0` as `x → +∞` for nonempty `k`. -/
theorem tendsto_finH_neg_atTop {k : List ℕ+} (hk : k ≠ []) :
    Tendsto (fun x : ℝ ↦ finH k (-x)) atTop (𝓝 0) := by
  let F : ℝ → ℝ → ℂ := fun x t ↦ (sigmaDensity k t : ℂ) * ((1 : ℂ) + t * x)⁻¹
  have h_dom := tendsto_integral_filter_of_dominated_convergence (F := F) (sigmaDensity k)
    (Eventually.of_forall fun x ↦ (sigmaDensity_integrableOn hk).ofReal.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun t : ℝ ↦ (1 : ℂ) + t * x).measurable.inv.aestronglyMeasurable)
    ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ (ae_restrict_mem measurableSet_Ioo).mono
      fun t ht ↦ by
        rw [norm_mul, norm_inv, ← div_eq_mul_inv, Complex.norm_real,
          Real.norm_of_nonneg (sigmaDensity_pos hk t ht).le]
        exact div_le_self (sigmaDensity_pos hk t ht).le ((by simp; nlinarith [ht.1.le] :
          (1 : ℝ) ≤ ((1 : ℂ) + (t : ℂ) * x).re).trans (Complex.re_le_norm _)))
    (sigmaDensity_integrableOn hk)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      simpa [F] using (tendsto_const_nhds (x := (sigmaDensity k t : ℂ))).mul
        ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop ht.1)))))
  simpa [integral_zero] using h_dom.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by
    rw [finH_eq_integral_sigmaDensity hk _ (mem_slitOne_iff.mpr (Or.inr (by simp; linarith)))]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by dsimp only [F]; ring)

/-- Equation `\eqref{Fminusinfty}`: `finF k (-x) → -1` as `x → +∞` for nonempty `k`. -/
theorem tendsto_finF_neg_atTop {k : List ℕ+} (hk : k ≠ []) :
    Tendsto (fun x : ℝ ↦ finF k (-x)) atTop (𝓝 (-1 : ℂ)) := by
  simpa only [finF_def, zero_sub] using (tendsto_finH_neg_atTop hk).sub_const (1 : ℂ)

/-- Conjugation symmetry on `slitOne` for every function in `InStieltjesT`. -/
theorem InStieltjesT.map_conj {h : ℂ → ℂ} (hh : InStieltjesT h) {z : ℂ} (hz : z ∈ slitOne) :
    h (starRingEnd ℂ z) = starRingEnd ℂ (h z) := by
  obtain ⟨ρ, _, hEq⟩ := inStieltjesT_iff.mp hh
  have hzc : starRingEnd ℂ z ∈ slitOne := mem_slitOne_iff.mpr <| by
    rcases mem_slitOne_iff.mp hz with h' | h' <;> simp [h']
  rw [hEq hzc, hEq hz, Complex.unitStieltjesTransform_apply, Complex.unitStieltjesTransform_apply,
    ← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [map_inv₀, map_sub, map_mul])

private lemma im_pos_unitStieltjesTransform {ρ : Measure unitInterval} [IsProbabilityMeasure ρ]
    (hρ : ρ {(0 : unitInterval)}ᶜ ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    0 < (Complex.unitStieltjesTransform ρ z).im := by
  have hint := Complex.integrable_inv_one_sub_mul_unitInterval ρ (Or.inl hz.ne')
  have hg_eq : (fun t : unitInterval ↦ ((1 - z * (t : ℝ))⁻¹).im) = fun t : unitInterval ↦
      (t : ℝ) * z.im / Complex.normSq (1 - z * (t : ℝ)) :=
    funext fun t ↦ by simp [Complex.inv_im, Complex.sub_im, Complex.mul_im]; ring
  rw [Complex.unitStieltjesTransform_apply, show (∫ t : unitInterval, (1 - z * (t : ℝ))⁻¹ ∂ρ).im =
    ∫ t : unitInterval, ((1 - z * (t : ℝ))⁻¹).im ∂ρ from (integral_im hint).symm, hg_eq]
  refine lt_of_le_of_ne (integral_nonneg fun t ↦
    div_nonneg (mul_nonneg t.2.1 hz.le) (Complex.normSq_nonneg _)) fun h0 ↦ hρ <|
    measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp ((integral_eq_zero_iff_of_nonneg (fun t ↦
      div_nonneg (mul_nonneg t.2.1 hz.le) (Complex.normSq_nonneg _))
      (hint.im.congr (ae_of_all _ fun t ↦ congrFun hg_eq t))).mp h0.symm))
  have ht0 : 0 < (t : ℝ) :=
    lt_of_le_of_ne t.2.1 (Subtype.coe_ne_coe.mpr (mem_compl_singleton_iff.mp ht)).symm
  exact (div_pos (mul_pos ht0 hz) (Complex.normSq_pos.mpr fun h0' ↦ mul_ne_zero hz.ne' ht0.ne'
    (neg_eq_zero.mp (by simpa using congrArg Complex.im h0')))).ne'

/-- Every nonconstant `h ∈ InStieltjesT` satisfies `0 < (h z).im` on the open upper half-plane. -/
theorem InStieltjesT.im_pos_of_nonconst {h : ℂ → ℂ} (hh : InStieltjesT h)
    (hnc : ¬ ∃ c : ℂ, Set.EqOn h (fun _ ↦ c) slitOne) {z : ℂ} (hz : 0 < z.im) : 0 < (h z).im := by
  obtain ⟨ρ, _, hEq⟩ := inStieltjesT_iff.mp hh
  rw [hEq (mem_slitOne_iff.mpr (Or.inl hz.ne'))]
  refine im_pos_unitStieltjesTransform (fun h0 ↦ hnc ⟨1, fun w hw ↦ ?_⟩) hz
  have hae : (fun t : unitInterval ↦ (1 - w * (t : ℝ))⁻¹) =ᵐ[ρ] fun _ ↦ (1 : ℂ) := ae_iff.mpr
    (measure_mono_null (fun t ht ↦ mem_compl_singleton_iff.mpr fun h' ↦ ht (by simp [h'])) h0)
  rw [hEq hw, Complex.unitStieltjesTransform_apply, integral_congr_ae hae]; simp [probReal_univ]

/-- Conjugation symmetry `finF k (conj z) = conj (finF k z)` on `slitOne`. -/
theorem finF_map_conj : ∀ (k : List ℕ+) {z : ℂ}, z ∈ slitOne →
    finF k (starRingEnd ℂ z) = starRingEnd ℂ (finF k z)
  | [], _ => fun _ ↦ by simp [finF_nil]
  | a :: as, _ => fun hz ↦ by
    simp [finF_def, (inStieltjesT_finH (List.cons_ne_nil a as)).map_conj hz]

/-- On the open upper half-plane, `(finF k z).im > 0` for every nonempty `k`. -/
theorem im_finF_pos_of_im_pos {k : List ℕ+} (hk : k ≠ []) {z : ℂ} (hz : 0 < z.im) :
    0 < (finF k z).im := by
  simpa [finF_def] using (inStieltjesT_finH hk).im_pos_of_nonconst (fun ⟨c, hc⟩ ↦
    finF_ne_zero_of_mem_slitOne_ne_zero hk neg_one_mem_slitOne (by norm_num) <| by
      rw [finF_def]; exact sub_eq_zero.mpr ((hc neg_one_mem_slitOne).trans
        ((hc zero_mem_slitOne).symm.trans (inStieltjesT_finH hk).apply_zero))) hz

/-- Equation `\eqref{ImFpositive}`: for nonempty `k` and `θ ∈ (0, π)`,
`0 < (finF k (exp (I * θ))).im`. -/
theorem im_finF_exp_pos {k : List ℕ+} (hk : k ≠ []) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    0 < (finF k (Complex.exp (Complex.I * θ))).im :=
  im_finF_pos_of_im_pos hk (im_exp_I_mul_pos hθ)

end FinFAndFhat

/-! ### 2. The Logarithmic Derivative `finP` (`Proposition \ref{logderivative}`) -/

section PropositionLogDerivative

/-- Logarithmic derivative `P_k(z) = z F'_k(z) / F_k(z)` filled by `1` at `z = 0`
(`\eqref{Pdef}`). -/
def finP (k : List ℕ+) (z : ℂ) : ℂ := if z = 0 then 1 else z * deriv (finF k) z / finF k z

/-- Definitional unfolding lemma for `finP`. -/
theorem finP_def (k : List ℕ+) :
    finP k = fun z ↦ if z = 0 then 1 else z * deriv (finF k) z / finF k z := by funext z; rfl

/-- Application lemma for `finP`. -/
theorem finP_apply (k : List ℕ+) (z : ℂ) :
    finP k z = if z = 0 then 1 else z * deriv (finF k) z / finF k z := by rw [finP]

/-- At `z = 0`, `finP k 0 = 1`. -/
@[simp, grind =] theorem finP_zero (k : List ℕ+) : finP k 0 = 1 := by rw [finP_def]; simp

/-- Away from `z = 0`, `finP k z = z * deriv (finF k) z / finF k z`. -/
theorem finP_apply_eq_deriv_div (k : List ℕ+) {z : ℂ} (hz : z ≠ 0) :
    finP k z = z * deriv (finF k) z / finF k z := by rw [finP_def]; simp [hz]

private lemma finF_eq_id_mul_dslope (k : List ℕ+) (z : ℂ) :
    finF k z = z * dslope (finF k) 0 z := by
  simpa [finF_zero, sub_zero, smul_eq_mul] using (sub_smul_dslope_of_zero (finF_zero k) z).symm

/-- Derivative of `finF k` on `slitOne` expressed via `dslope (finF k) 0`. -/
theorem deriv_finF_eq_dslope_add_mul_deriv (k : List ℕ+) {z : ℂ} (hz : z ∈ slitOne) :
    deriv (finF k) z = dslope (finF k) 0 z + z * deriv (dslope (finF k) 0) z := by
  have hd := (((analyticOnNhd_finF_slitOne k).dslope 0) z hz).differentiableAt
  conv_lhs => rw [show finF k = fun w ↦ w * dslope (finF k) 0 w from
    funext (finF_eq_id_mul_dslope k)]
  simpa [one_mul] using ((hasDerivAt_id z).fun_mul hd.hasDerivAt).deriv

private lemma dslope_finF_ne_zero {k : List ℕ+} (hk : k ≠ []) {z : ℂ} (hz : z ∈ slitOne) :
    dslope (finF k) 0 z ≠ 0 := fun h0 ↦
  finFhat_ne_zero_of_mem_slitOne hk hz (by rw [finFhat_apply, h0, zero_div])

/-- Smooth formula `finP k z = 1 + z * deriv (dslope (finF k) 0) z / dslope (finF k) 0 z`
on `slitOne`. -/
theorem finP_eq_one_add_dslope {k : List ℕ+} (hk : k ≠ []) {z : ℂ} (hz : z ∈ slitOne) :
    finP k z = 1 + z * deriv (dslope (finF k) 0) z / dslope (finF k) 0 z := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · rw [finP_apply_eq_deriv_div k hz0, deriv_finF_eq_dslope_add_mul_deriv k hz,
      finF_eq_id_mul_dslope k z]; field_simp [hz0, dslope_finF_ne_zero hk hz]

/-- For nonempty `k`, `finP k` is complex-differentiable on `slitOne`. -/
theorem differentiableOn_finP_slitOne {k : List ℕ+} (hk : k ≠ []) :
    DifferentiableOn ℂ (finP k) slitOne := by
  have hd := ((analyticOnNhd_finF_slitOne k).dslope 0).differentiableOn
  exact ((differentiableOn_const 1).add ((differentiableOn_id.mul (hd.deriv isOpen_slitOne)).div
    hd fun _ hz ↦ dslope_finF_ne_zero hk hz)).congr fun _ hz ↦ finP_eq_one_add_dslope hk hz

private lemma analyticOnNhd_finH_add_mul_deriv (k : List ℕ+) :
    AnalyticOnNhd ℂ (fun w ↦ finH k w + w * deriv (finH k) w) slitOne :=
  (Complex.analyticOnNhd_iff_differentiableOn isOpen_slitOne).2 ((differentiableOn_finH_slitOne
    k).add (differentiableOn_id.mul ((differentiableOn_finH_slitOne k).deriv isOpen_slitOne)))
private lemma finH_add_mul_deriv_unitDiscU {k : List ℕ+} (hk : k ≠ []) {w : ℂ}
    (hw : w ∈ unitDiscU) :
    finH k w + w * deriv (finH k) w = ∑' n : ℕ, ((n + 1 : ℂ) * (coeffA k n : ℂ)) * w ^ n := by
  have hHw := ((analyticOnNhd_finH_slitOne k w
    (halfPlaneD_subset_slitOne (unitDiscU_subset_halfPlaneD hw))).differentiableAt).hasDerivAt
  let r : ℝ := (‖w‖ + 1) / 2; have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp only [r]; linarith [mem_unitDiscU_iff.mp hw]
  have hu : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n) := by
    simpa [pow_one, add_mul] using (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by
      simpa [Real.norm_of_nonneg hr0.le] using hr1)).add (summable_geometric_of_lt_one hr0.le hr1)
  have hderiv : HasDerivAt (fun u : ℂ ↦ ∑' n : ℕ, (coeffA k n : ℂ) * u ^ (n + 1))
      (∑' n : ℕ, ((n + 1 : ℂ) * (coeffA k n : ℂ)) * w ^ n) w :=
    hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball (0 : ℂ) r).isPreconnected (g := fun n u ↦ (coeffA k n : ℂ) * u ^ (n + 1))
      (g' := fun n u ↦ ((n + 1 : ℂ) * (coeffA k n : ℂ)) * u ^ n)
      (fun n u _ ↦ by
        convert (hasDerivAt_pow (n + 1) u).const_mul (coeffA k n : ℂ) using 1; push_cast; ring)
      (fun n u hu' ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, norm_pow,
          Real.norm_of_nonneg (coeffA_nonneg k n),
          show ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 by simpa using Complex.norm_natCast (n + 1)]
        simpa [mul_one, mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul (coeffA_le_one k n)
          (pow_le_pow_left₀ (norm_nonneg u) (dist_zero_right u ▸ (Metric.mem_ball.mp hu').le) n)
          (pow_nonneg (norm_nonneg u) n) zero_le_one) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1))
      (Metric.mem_ball_self hr0) (by simp) (y := w) (by
        rw [Metric.mem_ball, dist_zero_right]; dsimp only [r]; linarith [mem_unitDiscU_iff.mp hw])
  have hev : (fun u ↦ u * finH k u) =ᶠ[𝓝 w] fun u ↦ ∑' n : ℕ, (coeffA k n : ℂ) * u ^ (n + 1) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (by rwa [← unitDiscU_def])) fun u hu' ↦
      by dsimp only; rw [← finLi_def, (hasSum_finLi_ball hk (by rwa [unitDiscU_def])).tsum_eq]
  rw [← (by simpa [one_mul, add_comm] using (hasDerivAt_id' w).fun_mul hHw : HasDerivAt
    (fun u ↦ u * finH k u) (finH k w + w * deriv (finH k) w) w).deriv, hev.deriv_eq, hderiv.deriv]
private lemma eqOn_slitOne_of_eqOn_unitDiscU {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f slitOne)
    (hg : AnalyticOnNhd ℂ g slitOne) (hball : Set.EqOn f g unitDiscU) : Set.EqOn f g slitOne :=
  hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_slitOne zero_mem_slitOne
    (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
      fun _ hz ↦ hball (by rwa [unitDiscU_def]))

/-- Differential recurrence from `\eqref{ArecM}`: on `slitOne`,
`finF ((p + 1) :: τ) z + z * deriv (finF ((p + 1) :: τ)) z = finF (p :: τ) z`. -/
theorem finF_cons_add_one_deriv (p : ℕ+) (τ : List ℕ+) {z : ℂ} (hz : z ∈ slitOne) :
    finF ((p + 1) :: τ) z + z * deriv (finF ((p + 1) :: τ)) z = finF (p :: τ) z := by
  have hball : Set.EqOn (fun w ↦ finH ((p + 1) :: τ) w + w * deriv (finH ((p + 1) :: τ)) w)
      (finH (p :: τ)) unitDiscU := fun w hw ↦ by
    dsimp only; rw [finH_add_mul_deriv_unitDiscU (List.cons_ne_nil _ _) hw,
      finH_eq_tsum_ball (List.cons_ne_nil _ _) hw]; refine tsum_congr fun n ↦ ?_
    rw [coeffA_cons_add_one p τ n]; push_cast
    field_simp [(by exact_mod_cast Nat.succ_ne_zero n : (n : ℂ) + 1 ≠ 0)]
  have heq := eqOn_slitOne_of_eqOn_unitDiscU (analyticOnNhd_finH_add_mul_deriv _)
    (analyticOnNhd_finH_slitOne (p :: τ)) hball hz
  rw [finF_def, finF_def, deriv_finF_eq_deriv_finH _ hz]; linear_combination heq

/-- Equation `\eqref{firstoneidentity}`: on `slitOne`,
`finF (1 :: τ) z + z * deriv (finF (1 :: τ)) z = (z + finF τ z) / (1 - z)`. -/
theorem finF_one_cons_deriv (τ : List ℕ+) {z : ℂ} (hz : z ∈ slitOne) :
    finF (1 :: τ) z + z * deriv (finF (1 :: τ)) z = (z + finF τ z) / (1 - z) := by
  have hrhs_an : AnalyticOnNhd ℂ (fun w ↦ finH τ w / (1 - w)) slitOne :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_slitOne).2 ((differentiableOn_finH_slitOne
      τ).div ((differentiableOn_const 1).sub differentiableOn_id) fun _ ↦
        one_sub_ne_zero_of_mem_slitOne)
  have hball : Set.EqOn (fun w ↦ finH (1 :: τ) w + w * deriv (finH (1 :: τ)) w)
      (fun w ↦ finH τ w / (1 - w)) unitDiscU := fun w hw ↦ by
    dsimp only; rw [finH_add_mul_deriv_unitDiscU (List.cons_ne_nil _ _) hw]
    have hg0 := (hasSum_geometric_of_norm_lt_one (mem_unitDiscU_iff.mp hw)).tsum_eq
    rcases τ with _ | ⟨k₂, ks'⟩
    · simp only [finH_nil, one_div]; rw [← hg0]; exact tsum_congr fun n ↦ by
        rw [coeffA_singleton_one]; push_cast
        field_simp [(by exact_mod_cast Nat.succ_ne_zero n : (n : ℂ) + 1 ≠ 0)]
    · have hτ := List.cons_ne_nil k₂ ks'
      have hg := summable_geometric_of_lt_one (norm_nonneg w) (mem_unitDiscU_iff.mp hw)
      have hcf : Summable (fun m : ℕ ↦ ‖(coeffA (k₂ :: ks') m : ℂ) * w ^ m‖) :=
        hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
          simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (coeffA_nonneg _ _), norm_pow]
            using mul_le_of_le_one_left (pow_nonneg (norm_nonneg w) m) (coeffA_le_one _ m)
      simp only [div_eq_mul_inv, ← hg0, finH_eq_tsum_ball hτ hw]
      rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hcf (by simpa [norm_pow] using hg)]
      refine tsum_congr fun n ↦ ?_; rw [coeffA_one_cons hτ n]
      have hs : (∑ j ∈ Finset.range (n + 1), (coeffA (k₂ :: ks') j : ℂ) * w ^ j * w ^ (n - j)) =
          (∑ j ∈ Finset.range (n + 1), (coeffA (k₂ :: ks') j : ℂ)) * w ^ n := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj ↦ by
          rw [mul_assoc, ← pow_add,
            Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [hs]; push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
  have heq := eqOn_slitOne_of_eqOn_unitDiscU (analyticOnNhd_finH_add_mul_deriv _) hrhs_an hball hz
  dsimp only at heq; rw [finF_def, finF_def, deriv_finF_eq_deriv_finH _ hz, ← add_sub_right_comm,
    heq]; field_simp [one_sub_ne_zero_of_mem_slitOne hz]; ring

private lemma revLexFinite_one_cons : ∀ τ : List ℕ+, revLexFinite (1 :: τ) τ
  | [] => by simp
  | a :: as => by
    rw [revLexFinite_cons_cons]; rcases pnat_eq_one_or_exists_succ a with rfl | ⟨p, rfl⟩
    · exact Or.inr ⟨rfl, revLexFinite_one_cons as⟩
    · exact Or.inl (Subtype.coe_lt_coe.mp (Nat.lt_add_of_pos_left p.pos))
private lemma monotoneOn_t_mul_sigma_div {k l : List ℕ+} (hkl : revLexFinite k l) (hl : l ≠ [])
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    MonotoneOn (fun t ↦ (t * sigmaDensity k t / c₁) / (t * sigmaDensity l t / c₂)) (Ioo 0 1) :=
  fun a ha b hb hab ↦ by
    have hrew {t} (ht : t ∈ Ioo (0 : ℝ) 1) : (t * sigmaDensity k t / c₁) /
        (t * sigmaDensity l t / c₂) = (c₂ / c₁) * (sigmaDensity k t / sigmaDensity l t) := by
      field_simp [ht.1.ne', hc₁.ne', hc₂.ne']
    dsimp only; rw [hrew ha, hrew hb]; exact mul_le_mul_of_nonneg_left
      ((sigmaDensity_strictMonoOn_div hkl hl).monotoneOn ha hb hab) (div_pos hc₂ hc₁).le
private lemma quotient_finFhat_inStieltjesT {k l : List ℕ+} (hkl : revLexFinite k l)
    (hl : l ≠ []) : InStieltjesT (fun z ↦ finFhat k z / finFhat l z) := by
  have hk : k ≠ [] := fun h ↦ by rw [h] at hkl; exact (revLexFinite_nil_left l).mp hkl
  exact quotientLemma (c := 0) le_rfl (inStieltjesT_finFhat hk) (inStieltjesT_finFhat hl)
    (fun _ hz ↦ finFhat_eq_density_integral hk hz)
    (fun _ hz ↦ by simpa using finFhat_eq_density_integral hl hz)
    (fun t ht ↦ div_pos (mul_pos ht.1 (sigmaDensity_pos hk t ht)) (coeffA_pos hk 1))
    (fun t ht ↦ div_pos (mul_pos ht.1 (sigmaDensity_pos hl t ht)) (coeffA_pos hl 1))
    ((integrableOn_id_mul_sigma hk).div_const _) ((integrableOn_id_mul_sigma hl).div_const _)
    (monotoneOn_t_mul_sigma_div hkl hl (coeffA_pos hk 1) (coeffA_pos hl 1))
private lemma tendsto_inv_one_add_ofReal_zero :
    Tendsto (fun x : ℝ ↦ (1 + (x : ℂ))⁻¹) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero_norm'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_inv]
      exact inv_anti₀ hx ((by simp : x ≤ ((1 : ℂ) + x).re).trans (Complex.re_le_norm _)))
    tendsto_inv_atTop_zero
private lemma inStieltjesT_two_mul_sub_one {q : ℂ → ℂ} (hq : InStieltjesT q)
    (hlim : Tendsto (fun x : ℝ ↦ q (-x)) atTop (𝓝 ((1 / 2 : ℝ) : ℂ))) :
    InStieltjesT (fun z ↦ 2 * q z - 1) :=
  (inStieltjesT_sub_atom_of_tendsto_neg_atTop hq (by norm_num : (1 / 2 : ℝ) < 1)
    hlim).congr fun _ _ ↦ by norm_num; ring
private lemma tendsto_finFhat_div_neg_atTop {k l : List ℕ+} (hk : k ≠ []) (hl : l ≠ []) :
    Tendsto (fun x : ℝ ↦ finFhat k (-x) / finFhat l (-x))
      atTop (𝓝 ((coeffA l 1 / coeffA k 1 : ℝ) : ℂ)) := by
  have hlim := (tendsto_const_nhds (x := ((coeffA l 1 / coeffA k 1 : ℝ) : ℂ))).mul
    ((tendsto_finF_neg_atTop hk).div (tendsto_finF_neg_atTop hl) (by norm_num))
  rw [show ((coeffA l 1 / coeffA k 1 : ℝ) : ℂ) * ((-1 : ℂ) / -1) =
    ((coeffA l 1 / coeffA k 1 : ℝ) : ℂ) by simp] at hlim
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  have hx0 : -(x : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hx.ne')
  dsimp only; rw [Pi.div_apply, finFhat_of_ne_zero _ hx0, finFhat_of_ne_zero _ hx0]; push_cast
  field_simp [hx0, Complex.ofReal_ne_zero.mpr hx.ne', coeffA_one_ne_zero hk,
    coeffA_one_ne_zero hl]
private lemma inStieltjesT_finP_one_cons (τ : List ℕ+) : InStieltjesT (finP (1 :: τ)) := by
  let h : ℂ → ℂ := fun z ↦ (2 : ℂ) * dslope (finF (1 :: τ)) 0 z / (1 + dslope (finF τ) 0 z)
  have hh_st : InStieltjesT h := by
    rcases τ with _ | ⟨a, as⟩
    · have ha1 : coeffA [1] 1 = 1 / 2 := by rw [coeffA_singleton_one]; norm_num
      exact (inStieltjesT_finFhat (List.cons_ne_nil 1 [])).congr fun z _ ↦ by
        by_cases hz : z = 0 <;> (simp [h, hz, dslope_same, dslope_of_ne, slope,
          show finF [] = 0 from funext finF_nil, finFhat_apply, ha1]; ring)
    · have hτ := List.cons_ne_nil a as; have h1τ := List.cons_ne_nil 1 (a :: as)
      let S : ℝ := 1 + coeffA (a :: as) 1; have hS : 0 < S := by linarith [coeffA_pos hτ 1]
      have h2A : (2 : ℂ) * (coeffA (1 :: a :: as) 1 : ℂ) = (S : ℂ) := by exact_mod_cast
        (by rw [coeffA_one_cons hτ 1, Finset.sum_range_succ, Finset.sum_range_one, coeffA_zero hτ]
            dsimp only [S]; ring : 2 * coeffA (1 :: a :: as) 1 = S)
      let g : ℂ → ℂ :=
        fun z ↦ ((1 / S : ℝ) : ℂ) + ((coeffA (a :: as) 1 / S : ℝ) : ℂ) * finFhat (a :: as) z
      have hfa := inStieltjesT_finFhat hτ
      have hg_st : InStieltjesT g := stieltjesCriterion_pos
        ((differentiableOn_const _).add ((differentiableOn_const _).mul hfa.differentiableOn))
        (by simp only [g, finFhat_zero hτ, mul_one, ← Complex.ofReal_add]
            rw [← add_div, div_self hS.ne', Complex.ofReal_one])
        (fun z hz ↦ by
          simpa [g] using mul_nonneg (div_nonneg (coeffA_pos hτ 1).le hS.le) (hfa.im_nonneg hz))
        (fun x hx ↦ by
          have := coeffA_pos hτ 1; have := hfa.re_pos_of_lt_one hx
          simp only [g, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            zero_mul, add_zero, (hfa.im_eq_zero_and_re_nonneg_of_lt_one hx).1, mul_zero,
            Complex.add_re, Complex.mul_re, sub_zero, true_and]
          positivity)
      refine (quotientLemma (c := 1 / S) (div_pos one_pos hS).le (inStieltjesT_finFhat h1τ) hg_st
        (fun _ ↦ finFhat_eq_density_integral h1τ) (fun z hz ↦ by
          dsimp only [g]; rw [finFhat_eq_density_integral hτ hz, ← integral_const_mul]
          exact congrArg _ (setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
            push_cast; field_simp [(coeffA_pos hτ 1).ne']))
        (fun t ht ↦ div_pos (mul_pos ht.1 (sigmaDensity_pos h1τ t ht)) (coeffA_pos h1τ 1))
        (fun t ht ↦ div_pos (mul_pos ht.1 (sigmaDensity_pos hτ t ht)) hS)
        ((integrableOn_id_mul_sigma h1τ).div_const _) ((integrableOn_id_mul_sigma hτ).div_const _)
        (monotoneOn_t_mul_sigma_div (revLexFinite_one_cons _) hτ (coeffA_pos h1τ 1) hS)).congr
        fun z _ ↦ by
          dsimp only [h, g]; simp_rw [finFhat_apply]; push_cast
          field_simp [coeffA_one_ne_zero h1τ, coeffA_one_ne_zero hτ,
            Complex.ofReal_ne_zero.mpr hS.ne']; rw [← h2A]; ring
  have hh_ne {w : ℂ} (hw : w ≠ 0) :
      h w = (2 : ℂ) * (finF (1 :: τ) w / w) / (1 + finF τ w / w) := by
    dsimp only [h]; rw [dslope_finF_of_ne_zero _ hw, dslope_finF_of_ne_zero _ hw]
  have hlim_Jh : Tendsto (fun x : ℝ ↦ involutionJ h (-x)) atTop (𝓝 ((1 / 2 : ℝ) : ℂ)) := by
    have hFτ : Tendsto (fun x : ℝ ↦ finF τ (-x) * (1 + (x : ℂ))⁻¹) atTop (𝓝 0) := by
      rcases τ with _ | ⟨a, as⟩ <;> [simp [finF_nil]; simpa using
        (tendsto_finF_neg_atTop (List.cons_ne_nil a as)).mul tendsto_inv_one_add_ofReal_zero]
    have hlim := (((tendsto_const_nhds (x := (-1 : ℂ)).add tendsto_inv_one_add_ofReal_zero).add
      hFτ).div ((tendsto_finF_neg_atTop (List.cons_ne_nil 1 τ)).const_mul 2) (by norm_num))
    rw [show ((-1 : ℂ) + 0 + 0) / (2 * -1) = ((1 / 2 : ℝ) : ℂ) by norm_num] at hlim
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    have hx0 : -(x : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hx.ne')
    dsimp only; rw [Pi.div_apply, involutionJ_apply, hh_ne hx0]
    field_simp [hx0, Complex.ofReal_ne_zero.mpr hx.ne',
      (by exact_mod_cast (by linarith : (1 + x : ℝ) ≠ 0) : (1 : ℂ) + x ≠ 0)]; ring
  refine (inStieltjesT_two_mul_sub_one (involution hh_st) hlim_Jh).congr fun z hz ↦ ?_
  by_cases hz0 : z = 0
  · subst hz0; simp [involutionJ_apply, hh_st.apply_zero]; norm_num
  · have hzτ : z + finF τ z ≠ 0 := fun h0 ↦ hh_st.ne_zero_of_mem_slitOne hz <| by
      rw [hh_ne hz0, show 1 + finF τ z / z = (z + finF τ z) / z by field_simp [hz0], h0]; simp
    dsimp only; rw [finP_apply_eq_deriv_div _ hz0, involutionJ_apply, hh_ne hz0,
      eq_sub_of_add_eq' (finF_one_cons_deriv τ hz)]
    field_simp [hz0, one_sub_ne_zero_of_mem_slitOne hz,
      finF_ne_zero_of_mem_slitOne_ne_zero (List.cons_ne_nil 1 τ) hz hz0, hzτ]
private lemma inStieltjesT_finP_add_one (p : ℕ+) (τ : List ℕ+) :
    InStieltjesT (finP ((p + 1) :: τ)) := by
  have hkl : revLexFinite (p :: τ) ((p + 1) :: τ) :=
    (revLexFinite_cons_cons _ _ _ _).mpr (Or.inl (Subtype.coe_lt_coe.mp (Nat.lt_succ_self p)))
  have h2A : coeffA (p :: τ) 1 = 2 * coeffA ((p + 1) :: τ) 1 := by rw [coeffA_cons_add_one]; ring
  refine (inStieltjesT_two_mul_sub_one (quotient_finFhat_inStieltjesT hkl (List.cons_ne_nil _ _))
    (by simpa [h2A, show coeffA ((p + 1) :: τ) 1 / (2 * coeffA ((p + 1) :: τ) 1) = 1 / 2 by
          field_simp [(coeffA_pos (List.cons_ne_nil _ _) 1).ne']] using
        tendsto_finFhat_div_neg_atTop (List.cons_ne_nil p τ) (List.cons_ne_nil (p + 1) τ))).congr
    fun z hz ↦ ?_
  by_cases hz0 : z = 0
  · subst hz0; simp [finFhat_zero (List.cons_ne_nil _ _)]; norm_num
  · dsimp only; rw [finP_apply_eq_deriv_div _ hz0, finFhat_of_ne_zero _ hz0,
      finFhat_of_ne_zero _ hz0, h2A, eq_sub_of_add_eq' (finF_cons_add_one_deriv p τ hz)]
    push_cast; field_simp [hz0, coeffA_one_ne_zero (List.cons_ne_nil _ _),
      finF_ne_zero_of_mem_slitOne_ne_zero (List.cons_ne_nil (p + 1) τ) hz hz0]

/-- Proposition `\ref{logderivative}` (part 1): for every nonempty finite index `k`, the
logarithmic derivative `finP k` belongs to `InStieltjesT`. -/
theorem inStieltjesT_finP : ∀ {k : List ℕ+}, k ≠ [] → InStieltjesT (finP k)
  | [], hk => (hk rfl).elim
  | k₁ :: τ, _ => by rcases pnat_eq_one_or_exists_succ k₁ with rfl | ⟨p, rfl⟩ <;>
    [exact inStieltjesT_finP_one_cons τ; exact inStieltjesT_finP_add_one p τ]

/-- At `z = 0`, the derivative of `finP k` equals `coeffA k 2 / coeffA k 1`. -/
theorem deriv_finP_zero {k : List ℕ+} (hk : k ≠ []) :
    deriv (finP k) 0 = (coeffA k 2 / coeffA k 1 : ℂ) := by
  let Q : ℂ → ℂ := fun z ↦ deriv (dslope (finF k) 0) z / dslope (finF k) 0 z
  have hd_an := (analyticOnNhd_finF_slitOne k).dslope 0
  have hQ_diff : DifferentiableAt ℂ Q 0 := (((hd_an.differentiableOn.deriv isOpen_slitOne) 0
    zero_mem_slitOne).differentiableAt (isOpen_slitOne.mem_nhds zero_mem_slitOne)).div
    (hd_an 0 zero_mem_slitOne).differentiableAt (dslope_finF_ne_zero hk zero_mem_slitOne)
  have hev : finP k =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + z * Q z :=
    Filter.eventually_of_mem (isOpen_slitOne.mem_nhds zero_mem_slitOne) fun z hz ↦ by
      dsimp only [Q]; rw [finP_eq_one_add_dslope hk hz, mul_div_assoc]
  have hdsl : dslope (finF k) 0 = dslope (finH k) 0 := funext fun z ↦ by
    by_cases hz : z = 0 <;> simp [dslope_same, dslope_of_ne, hz, slope, finF_def,
      deriv_finF_eq_deriv_finH k zero_mem_slitOne]
  have hp := hdsl ▸ (hasFPowerSeriesOnBall_finH hk).hasFPowerSeriesAt.dslope_fslope
  have hnum : deriv (dslope (finF k) 0) 0 = (coeffA k 2 : ℂ) := by
    rw [hp.deriv]; exact FormalMultilinearSeries.coeff_fslope.trans (by simp)
  rw [hev.deriv_eq, (by simpa [one_mul, zero_mul] using ((hasDerivAt_id (0 : ℂ)).fun_mul
    hQ_diff.hasDerivAt).const_add 1 : HasDerivAt (fun z ↦ 1 + z * Q z) (Q 0) 0).deriv]
  dsimp only [Q]; rw [hnum, dslope_same, deriv_finF_zero hk]

/-- Proposition `\ref{logderivative}` (part 2): for every nonempty finite index `k`, `finP k` is
not constant on `slitOne`. -/
theorem finP_not_const {k : List ℕ+} (hk : k ≠ []) :
    ¬ ∃ c : ℂ, Set.EqOn (finP k) (fun _ ↦ c) slitOne := fun ⟨c, hc⟩ ↦
  div_ne_zero (Complex.ofReal_ne_zero.mpr (coeffA_pos hk 2).ne') (coeffA_one_ne_zero hk) <| by
    have hev : finP k =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ c :=
      Filter.eventually_of_mem (isOpen_slitOne.mem_nhds zero_mem_slitOne) hc
    exact ((hev.deriv_eq.trans (deriv_const (0 : ℂ) c)).symm.trans (deriv_finP_zero hk)).symm

end PropositionLogDerivative

/-! ### 3. Upper-Semicircle Self-Monotonicity (`\eqref{selfmonotonicity}`) -/

section SelfMonotonicity

private lemma exp_I_mul_mem_unitCircle_sub_one {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    Complex.exp (Complex.I * θ) ∈ unitCircleSet \ {1} :=
  ⟨by rw [mem_unitCircleSet_iff, mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ,
    fun h1 ↦ (im_exp_I_mul_pos hθ).ne' (by rw [h1, Complex.one_im])⟩

/-- **Reusable upper-semicircle derivative lemma**: if `F` is holomorphic on `slitOne` with
`0 < (F (exp (I * θ))).im` on `(0, π)`, and `P ∈ InStieltjesT` is nonconstant on `slitOne` and
equals `z * deriv F z / F z` on `slitOne \ {0}`, then for every `θ ∈ (0, π)`,
`t ↦ (F (exp (I * t))).arg` has positive derivative `(P (exp (I * θ))).re > 0` and
`t ↦ ‖F (exp (I * t))‖` has negative derivative `-‖F (exp (I * θ))‖ * (P (exp (I * θ))).im < 0`.
-/
theorem hasDerivAt_arg_and_norm_of_inStieltjesT {F P : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F slitOne) (hP : InStieltjesT P)
    (hP_nc : ¬ ∃ c : ℂ, Set.EqOn P (fun _ ↦ c) slitOne)
    (hPF : ∀ z ∈ slitOne, z ≠ 0 → P z = z * deriv F z / F z)
    (hF_im : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, 0 < (F (Complex.exp (Complex.I * θ))).im)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    (HasDerivAt (fun t : ℝ ↦ (F (Complex.exp (Complex.I * t))).arg)
        (P (Complex.exp (Complex.I * θ))).re θ ∧
      0 < (P (Complex.exp (Complex.I * θ))).re) ∧
    (HasDerivAt (fun t : ℝ ↦ ‖F (Complex.exp (Complex.I * t))‖)
        (-(‖F (Complex.exp (Complex.I * θ))‖ * (P (Complex.exp (Complex.I * θ))).im)) θ ∧
      0 < (P (Complex.exp (Complex.I * θ))).im ∧
      -(‖F (Complex.exp (Complex.I * θ))‖ * (P (Complex.exp (Complex.I * θ))).im) < 0) := by
  let γ : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
  have hlog : ∀ t ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivAt (fun s : ℝ ↦ Complex.log (F (γ s))) (Complex.I * P (γ t)) t := fun t ht ↦ by
    have hγ := halfPlaneD_subset_slitOne
      (unitCircleSet_sub_one_subset_halfPlaneD (exp_I_mul_mem_unitCircle_sub_one ht))
    have hFγ : HasDerivAt (fun s : ℝ ↦ F (γ s)) (deriv F (γ t) * (γ t * Complex.I)) t := by
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using ((hF_diff.differentiableAt
        (isOpen_slitOne.mem_nhds hγ)).hasDerivAt).scomp t
        (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).cexp
    convert hFγ.clog_real (Complex.mem_slitPlane_iff.mpr (Or.inr (hF_im t ht).ne')) using 1
    rw [hPF (γ t) hγ (Complex.exp_ne_zero _)]; ring
  have harg : HasDerivAt (fun t : ℝ ↦ (F (γ t)).arg) (P (γ θ)).re θ := by
    simpa [Function.comp_def, Complex.log_im, Complex.mul_im] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (hlog θ hθ)
  have hlog_norm : HasDerivAt (fun t : ℝ ↦ Real.log ‖F (γ t)‖) (-(P (γ θ)).im) θ := by
    simpa [Function.comp_def, Complex.log_re, Complex.mul_re] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hlog θ hθ)
  have hpos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Real.pi) : 0 < ‖F (γ t)‖ :=
    norm_pos_iff.mpr fun h0 ↦ (hF_im _ ht).ne' (by rw [h0, Complex.zero_im])
  have hnorm : HasDerivAt (fun t : ℝ ↦ ‖F (γ t)‖) (-(‖F (γ θ)‖ * (P (γ θ)).im)) θ := by
    have hev : (fun t : ℝ ↦ ‖F (γ t)‖) =ᶠ[𝓝 θ] fun t : ℝ ↦ Real.exp (Real.log ‖F (γ t)‖) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hθ) fun t ht ↦ (Real.exp_log (hpos ht)).symm
    refine (hlog_norm.exp.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Real.exp_log (hpos hθ)]
    ring
  have hre_pos : 0 < (P (γ θ)).re :=
    hP.re_pos_of_mem_halfPlaneD
      (unitCircleSet_sub_one_subset_halfPlaneD (exp_I_mul_mem_unitCircle_sub_one hθ))
  have him_pos : 0 < (P (γ θ)).im := hP.im_pos_of_nonconst hP_nc (im_exp_I_mul_pos hθ)
  exact ⟨⟨harg, hre_pos⟩, ⟨hnorm, him_pos, neg_neg_of_pos (mul_pos (hpos hθ) him_pos)⟩⟩

/-- **Reusable upper-semicircle self-monotonicity lemma**: if `F` is holomorphic on `slitOne` with
`0 < (F (exp (I * θ))).im` on `(0, π)`, and `P ∈ InStieltjesT` is nonconstant on `slitOne` and
equals `z * deriv F z / F z` on `slitOne \ {0}`, then `arg (F (exp (I * θ)))` strictly increases
and `‖F (exp (I * θ))‖` strictly decreases on `(0, π)`. -/
theorem strictMonoOn_arg_and_strictAntiOn_norm_of_inStieltjesT {F P : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F slitOne) (hP : InStieltjesT P)
    (hP_nc : ¬ ∃ c : ℂ, Set.EqOn P (fun _ ↦ c) slitOne)
    (hPF : ∀ z ∈ slitOne, z ≠ 0 → P z = z * deriv F z / F z)
    (hF_im : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, 0 < (F (Complex.exp (Complex.I * θ))).im) :
    StrictMonoOn (fun θ : ℝ ↦ (F (Complex.exp (Complex.I * θ))).arg) (Ioo 0 Real.pi) ∧
      StrictAntiOn (fun θ : ℝ ↦ ‖F (Complex.exp (Complex.I * θ))‖) (Ioo 0 Real.pi) := by
  have hd {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :=
    hasDerivAt_arg_and_norm_of_inStieltjesT hF_diff hP hP_nc hPF hF_im hθ
  refine ⟨strictMonoOn_of_deriv_pos (convex_Ioo 0 Real.pi)
      (fun θ hθ ↦ (hd hθ).1.1.continuousAt.continuousWithinAt) fun θ hθ ↦ ?_,
    strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi)
      (fun θ hθ ↦ (hd hθ).2.1.continuousAt.continuousWithinAt) fun θ hθ ↦ ?_⟩
  · rw [isOpen_Ioo.interior_eq] at hθ
    rw [(hd hθ).1.1.deriv]
    exact (hd hθ).1.2
  · rw [isOpen_Ioo.interior_eq] at hθ
    rw [(hd hθ).2.1.deriv]
    exact (hd hθ).2.2.2

/-- Equation `\eqref{selfmonotonicity}` (argument derivative): for nonempty `k` and `θ ∈ (0, π)`,
`t ↦ (finF k (exp (I * t))).arg` has derivative `(finP k (exp (I * θ))).re > 0` at `θ`. -/
theorem hasDerivAt_arg_finF {k : List ℕ+} (hk : k ≠ []) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    HasDerivAt (fun t : ℝ ↦ (finF k (Complex.exp (Complex.I * t))).arg)
        (finP k (Complex.exp (Complex.I * θ))).re θ ∧
      0 < (finP k (Complex.exp (Complex.I * θ))).re :=
  (hasDerivAt_arg_and_norm_of_inStieltjesT (differentiableOn_finF_slitOne k)
    (inStieltjesT_finP hk) (finP_not_const hk) (fun _ _ hz0 ↦ finP_apply_eq_deriv_div k hz0)
    (fun _ ht ↦ im_finF_exp_pos hk ht) hθ).1

/-- Equation `\eqref{selfmonotonicity}` (argument): `α_k'(θ) = Re P_k(e^{iθ}) > 0` on `(0, π)`.
-/
theorem deriv_arg_finF_pos {k : List ℕ+} (hk : k ≠ []) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    deriv (fun t : ℝ ↦ (finF k (Complex.exp (Complex.I * t))).arg) θ =
        (finP k (Complex.exp (Complex.I * θ))).re ∧
      0 < deriv (fun t : ℝ ↦ (finF k (Complex.exp (Complex.I * t))).arg) θ := by
  obtain ⟨hd, hpos⟩ := hasDerivAt_arg_finF hk hθ
  exact ⟨hd.deriv, hd.deriv.symm ▸ hpos⟩

/-- Equation `\eqref{selfmonotonicity}` (modulus derivative): for nonempty `k` and `θ ∈ (0, π)`,
`t ↦ ‖finF k (exp (I * t))‖` has derivative `-‖finF k (exp (I * θ))‖ * (finP k (exp (I * θ))).im`
with `0 < (finP k (exp (I * θ))).im`. -/
theorem hasDerivAt_norm_finF {k : List ℕ+} (hk : k ≠ []) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    HasDerivAt (fun t : ℝ ↦ ‖finF k (Complex.exp (Complex.I * t))‖)
        (-(‖finF k (Complex.exp (Complex.I * θ))‖ *
          (finP k (Complex.exp (Complex.I * θ))).im)) θ ∧
      0 < (finP k (Complex.exp (Complex.I * θ))).im := by
  obtain ⟨hd, him, _⟩ := (hasDerivAt_arg_and_norm_of_inStieltjesT (differentiableOn_finF_slitOne k)
    (inStieltjesT_finP hk) (finP_not_const hk) (fun _ _ hz0 ↦ finP_apply_eq_deriv_div k hz0)
    (fun _ ht ↦ im_finF_exp_pos hk ht) hθ).2
  exact ⟨hd, him⟩

/-- Equation `\eqref{selfmonotonicity}` (modulus): `ρ_k'(θ) / ρ_k(θ) = -Im P_k(e^{iθ}) < 0` on
`(0, π)`. -/
theorem deriv_norm_finF_div_neg {k : List ℕ+} (hk : k ≠ []) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    deriv (fun t : ℝ ↦ ‖finF k (Complex.exp (Complex.I * t))‖) θ /
          ‖finF k (Complex.exp (Complex.I * θ))‖ =
        -(finP k (Complex.exp (Complex.I * θ))).im ∧
      deriv (fun t : ℝ ↦ ‖finF k (Complex.exp (Complex.I * t))‖) θ < 0 := by
  obtain ⟨hd, him⟩ := hasDerivAt_norm_finF hk hθ
  have hnorm_pos : 0 < ‖finF k (Complex.exp (Complex.I * θ))‖ :=
    norm_pos_iff.mpr fun h0 ↦ (im_finF_exp_pos hk hθ).ne' (by rw [h0, Complex.zero_im])
  refine ⟨?_, ?_⟩
  · rw [hd.deriv]; field_simp [hnorm_pos.ne']
  · rw [hd.deriv]; exact neg_neg_of_pos (mul_pos hnorm_pos him)

private lemma finF_self_mono {k : List ℕ+} (hk : k ≠ []) :
    StrictMonoOn (fun θ : ℝ ↦ (finF k (Complex.exp (Complex.I * θ))).arg) (Ioo 0 Real.pi) ∧
      StrictAntiOn (fun θ : ℝ ↦ ‖finF k (Complex.exp (Complex.I * θ))‖) (Ioo 0 Real.pi) :=
  strictMonoOn_arg_and_strictAntiOn_norm_of_inStieltjesT (differentiableOn_finF_slitOne k)
    (inStieltjesT_finP hk) (finP_not_const hk) (fun _ _ hz0 ↦ finP_apply_eq_deriv_div k hz0)
    (fun _ hθ ↦ im_finF_exp_pos hk hθ)

/-- Equation `\eqref{selfmonotonicity}` (argument): `(finF k (exp (I * θ))).arg` strictly
increases on `(0, π)` for nonempty `k`. -/
theorem strictMonoOn_arg_finF {k : List ℕ+} (hk : k ≠ []) :
    StrictMonoOn (fun θ : ℝ ↦ (finF k (Complex.exp (Complex.I * θ))).arg) (Ioo 0 Real.pi) :=
  (finF_self_mono hk).1

/-- Equation `\eqref{selfmonotonicity}` (modulus): `‖finF k (exp (I * θ))‖` strictly decreases
on `(0, π)` for nonempty `k`. -/
theorem strictAntiOn_norm_finF {k : List ℕ+} (hk : k ≠ []) :
    StrictAntiOn (fun θ : ℝ ↦ ‖finF k (Complex.exp (Complex.I * θ))‖) (Ioo 0 Real.pi) :=
  (finF_self_mono hk).2

end SelfMonotonicity

/-! ### 4. Cross Inequalities (`Proposition \ref{finitecross}`) & Curve Separation
(`Theorem \ref{finiteseparation}`) -/

section CrossAndSeparation

private lemma arg_Ioo {w : ℂ} (hw : 0 < w.im) : w.arg ∈ Ioo (0 : ℝ) Real.pi :=
  ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hw.le)
    (fun h0 ↦ hw.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2), lt_of_le_of_ne (Complex.arg_le_pi w)
    (fun hpi ↦ hw.ne' (Complex.arg_eq_pi_iff.mp hpi).2)⟩

/-- **Reusable cross-inequality lemma**: if `1 < c`, `q ∈ InStieltjesT` satisfies `q(-x) → c⁻¹`
and `q z = c⁻¹ * (F₁ z / F₂ z)` on `slitOne \ {0}`, and `0 < (F_j (exp (I * θ))).im` on `(0, π)`,
then `‖F₂ (exp (I * θ))‖ < ‖F₁ (exp (I * θ))‖`, `(F₂ (exp (I * θ))).arg < (F₁ (exp (I * θ))).arg`,
and `1 < (F₁ (-1) / F₂ (-1)).re`. -/
theorem cross_ineq_of_inStieltjesT {F₁ F₂ q : ℂ → ℂ} {c : ℝ} (hc : 1 < c)
    (hq : InStieltjesT q) (hq_lim : Tendsto (fun x : ℝ ↦ q (-x)) atTop (𝓝 ((c⁻¹ : ℝ) : ℂ)))
    (hq_eq : ∀ z ∈ slitOne, z ≠ 0 → q z = ((c⁻¹ : ℝ) : ℂ) * (F₁ z / F₂ z))
    (hF₁_im : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, 0 < (F₁ (Complex.exp (Complex.I * θ))).im)
    (hF₂_im : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, 0 < (F₂ (Complex.exp (Complex.I * θ))).im) :
    (∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      ‖F₂ (Complex.exp (Complex.I * θ))‖ < ‖F₁ (Complex.exp (Complex.I * θ))‖ ∧
        (F₂ (Complex.exp (Complex.I * θ))).arg < (F₁ (Complex.exp (Complex.I * θ))).arg) ∧
      1 < (F₁ (-1) / F₂ (-1)).re := by
  have hc0 := zero_lt_one.trans hc
  obtain ⟨ν, _, hν0, hq_rep⟩ :=
    exists_probMeasure_no_atom_zero_of_tendsto_neg_atTop hq (inv_lt_one_of_one_lt₀ hc) hq_lim
  have hν_compl : ν {(0 : unitInterval)}ᶜ ≠ 0 := fun h0 ↦ (zero_ne_one (α := ENNReal)) <| by
    simpa [hν0, h0] using (measure_add_measure_compl (measurableSet_singleton 0) (μ := ν)).symm
  have hratio : ∀ z ∈ slitOne, z ≠ 0 → F₁ z / F₂ z =
      1 + ((c - 1 : ℝ) : ℂ) * Complex.unitStieltjesTransform ν z := fun z hz hz0 ↦ by
    have hcc : (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hc0.ne'
    rw [show F₁ z / F₂ z = (c : ℂ) * q z by rw [hq_eq z hz hz0, ← mul_assoc, hcc, one_mul],
      hq_rep z hz, mul_add, hcc, ← mul_assoc, show (c : ℂ) * ((1 - c⁻¹ : ℝ) : ℂ) =
        ((c - 1 : ℝ) : ℂ) by exact_mod_cast (by field_simp [hc0.ne'] : c * (1 - c⁻¹) = c - 1)]
  refine ⟨fun θ hθ ↦ ?_, ?_⟩
  · let z := Complex.exp (Complex.I * θ); let W := F₁ z / F₂ z
    have hzd := unitCircleSet_sub_one_subset_halfPlaneD (exp_I_mul_mem_unitCircle_sub_one hθ)
    have hW_eq := hratio z (halfPlaneD_subset_slitOne hzd) (Complex.exp_ne_zero _)
    have hW_re : 1 < W.re := by
      simpa [W, hW_eq] using mul_pos (sub_pos.mpr hc)
        ((inStieltjesT_unitStieltjesTransform ν).re_pos_of_mem_halfPlaneD hzd)
    have hW_im : 0 < W.im := by
      simpa [W, hW_eq] using mul_pos (sub_pos.mpr hc)
        (im_pos_unitStieltjesTransform hν_compl (im_exp_I_mul_pos hθ))
    have hF₂_ne : F₂ z ≠ 0 := fun h0 ↦ (hF₂_im θ hθ).ne' (by rw [h0, Complex.zero_im])
    have hW_ne : W ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hW_re; linarith
    refine ⟨?_, ?_⟩
    · have hm := mul_lt_mul_of_pos_right (hW_re.trans_le (Complex.re_le_norm W))
        (norm_pos_iff.mpr hF₂_ne); rwa [one_mul, ← norm_mul, div_mul_cancel₀ _ hF₂_ne] at hm
    · have hWa := (abs_lt.mp
        (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (zero_lt_one.trans hW_re)))).2
      have h1a := arg_Ioo (hF₁_im θ hθ); have h2a := arg_Ioo (hF₂_im θ hθ)
      obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp <|
        show ((F₁ z).arg : Real.Angle) = ((W.arg + (F₂ z).arg : ℝ) : Real.Angle) by
          rw [Real.Angle.coe_add, ← Complex.arg_mul_coe_angle hW_ne hF₂_ne,
            div_mul_cancel₀ _ hF₂_ne]
      have hm0 : m = 0 := by
        have : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast (by
          nlinarith [h1a.1, h2a.2, hWa, Real.pi_pos] : (-1 : ℝ) < m), by exact_mod_cast (by
          nlinarith [h1a.2, (arg_Ioo hW_im).1, h2a.1, Real.pi_pos] : (m : ℝ) < 1)⟩; omega
      rw [hm0, Int.cast_zero, mul_zero, sub_eq_zero] at hm; linarith [(arg_Ioo hW_im).1]
  · rw [hratio (-1) neg_one_mem_slitOne (by norm_num)]; simpa using mul_pos (sub_pos.mpr hc)
      ((inStieltjesT_unitStieltjesTransform ν).re_pos_of_lt_one (x := -1) (by norm_num))

private lemma unitCircle_trichotomy {F : ℂ → ℂ}
    (hF_im : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, 0 < (F (Complex.exp (Complex.I * θ))).im)
    (hF_conj : ∀ z ∈ unitCircleSet \ {1}, F (starRingEnd ℂ z) = starRingEnd ℂ (F z))
    {z : ℂ} (hz : z ∈ unitCircleSet \ {1}) :
    (0 < (F z).im ∧ ∃ θ ∈ Ioo (0 : ℝ) Real.pi, z = Complex.exp (Complex.I * θ)) ∨
    ((F z).im < 0 ∧ ∃ θ ∈ Ioo (0 : ℝ) Real.pi, starRingEnd ℂ z = Complex.exp (Complex.I * θ)) ∨
    ((F z).im = 0 ∧ z = -1) := by
  have param : ∀ {w : ℂ}, w ∈ unitCircleSet \ {1} → 0 < w.im →
      ∃ θ ∈ Ioo (0 : ℝ) Real.pi, w = Complex.exp (Complex.I * θ) := fun {w} hw hi ↦
    ⟨w.arg, arg_Ioo hi, by conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w,
      mem_unitCircleSet_iff.mp hw.1, Complex.ofReal_one, one_mul, mul_comm]⟩
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · obtain ⟨θ, hθ, e⟩ := param (w := starRingEnd ℂ z) ⟨by simpa [mem_unitCircleSet_iff]
      using hz.1, fun h1 ↦ hz.2 (by simpa using congrArg star h1)⟩ (by simpa using hneg)
    have hc := congrArg Complex.im (hF_conj z hz); rw [e, Complex.conj_im] at hc
    exact Or.inr (Or.inl ⟨by linarith [hF_im θ hθ], θ, hθ, e⟩)
  · have hzm1 : z = -1 := Complex.ext ((mul_self_eq_one_iff.mp <| by
      simpa [mem_unitCircleSet_iff.mp hz.1, Complex.normSq_apply, hzero] using
        Complex.normSq_eq_norm_sq z).resolve_left fun h1 ↦ hz.2 (Complex.ext h1 hzero))
      (by simpa using hzero)
    have hc := congrArg Complex.im (hF_conj (-1) ⟨by simp [mem_unitCircleSet_iff], by norm_num⟩)
    simp only [map_neg, map_one, Complex.conj_im] at hc
    exact Or.inr (Or.inr ⟨by rw [hzm1]; linarith, hzm1⟩)
  · obtain ⟨θ, hθ, e⟩ := param hz hpos; exact Or.inl ⟨by rw [e]; exact hF_im θ hθ, θ, hθ, e⟩

/-- **Reusable curve-separation lemma**: separates the images of `unitCircleSet \ {1}` under
`F₁` and `F₂` from upper-semicircle positivity, monotonicity of `F₂` along `(0, π)`,
cross inequalities on `(0, π)`, conjugation symmetry, and separation at `-1`. -/
theorem curve_separation_of_cross_and_self {F₁ F₂ : ℂ → ℂ}
    (hF₁_im : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, 0 < (F₁ (Complex.exp (Complex.I * θ))).im)
    (hF₂_im : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, 0 < (F₂ (Complex.exp (Complex.I * θ))).im)
    (hF₂_mono_arg :
      StrictMonoOn (fun θ : ℝ ↦ (F₂ (Complex.exp (Complex.I * θ))).arg) (Ioo 0 Real.pi))
    (hF₂_anti_norm :
      StrictAntiOn (fun θ : ℝ ↦ ‖F₂ (Complex.exp (Complex.I * θ))‖) (Ioo 0 Real.pi))
    (hcross : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      ‖F₂ (Complex.exp (Complex.I * θ))‖ < ‖F₁ (Complex.exp (Complex.I * θ))‖ ∧
        (F₂ (Complex.exp (Complex.I * θ))).arg < (F₁ (Complex.exp (Complex.I * θ))).arg)
    (hF₁_conj : ∀ z ∈ unitCircleSet \ {1}, F₁ (starRingEnd ℂ z) = starRingEnd ℂ (F₁ z))
    (hF₂_conj : ∀ z ∈ unitCircleSet \ {1}, F₂ (starRingEnd ℂ z) = starRingEnd ℂ (F₂ z))
    (h_neg_one : F₁ (-1) ≠ F₂ (-1)) :
    ∀ z₁ ∈ unitCircleSet \ {1}, ∀ z₂ ∈ unitCircleSet \ {1}, F₁ z₁ ≠ F₂ z₂ := by
  have upper_sep {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Ioo 0 Real.pi) (h₂ : θ₂ ∈ Ioo 0 Real.pi)
      (eq : F₁ (Complex.exp (Complex.I * θ₁)) = F₂ (Complex.exp (Complex.I * θ₂))) : False := by
    rcases le_or_gt θ₂ θ₁ with hle | hgt
    · linarith [hF₂_mono_arg.monotoneOn h₂ h₁ hle, (hcross θ₁ h₁).2, congrArg Complex.arg eq]
    · linarith [hF₂_anti_norm h₁ h₂ hgt, (hcross θ₁ h₁).1, congrArg norm eq]
  intro z₁ hz₁ z₂ hz₂ heq
  rcases unitCircle_trichotomy hF₁_im hF₁_conj hz₁ with h1 | h1 | h1 <;>
    rcases unitCircle_trichotomy hF₂_im hF₂_conj hz₂ with h2 | h2 | h2 <;>
    try (have := congrArg Complex.im heq; linarith [h1.1, h2.1])
  · obtain ⟨θ₁, hθ₁, e₁⟩ := h1.2; obtain ⟨θ₂, hθ₂, e₂⟩ := h2.2
    exact upper_sep hθ₁ hθ₂ (by rw [← e₁, ← e₂, heq])
  · obtain ⟨θ₁, hθ₁, e₁⟩ := h1.2; obtain ⟨θ₂, hθ₂, e₂⟩ := h2.2
    exact upper_sep hθ₁ hθ₂ (by rw [← e₁, ← e₂, hF₁_conj z₁ hz₁, hF₂_conj z₂ hz₂, heq])
  · rw [h1.2, h2.2] at heq; exact h_neg_one heq

private lemma finF_cross_aux {k l : List ℕ+} (hkl : revLexFinite k l) (hl : l ≠ []) :
    (∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      ‖finF l (Complex.exp (Complex.I * θ))‖ < ‖finF k (Complex.exp (Complex.I * θ))‖ ∧
        (finF l (Complex.exp (Complex.I * θ))).arg < (finF k (Complex.exp (Complex.I * θ))).arg) ∧
      1 < (finF k (-1) / finF l (-1)).re := by
  have hk : k ≠ [] := fun h ↦ by rw [h] at hkl; exact (revLexFinite_nil_left l).mp hkl
  let c : ℝ := coeffA k 1 / coeffA l 1
  have hc : 1 < c := (one_lt_div (coeffA_pos hl 1)).mpr (coeffA_one_lt_of_revLexFinite hkl hl)
  refine cross_ineq_of_inStieltjesT hc (quotient_finFhat_inStieltjesT hkl hl)
    (by simpa [c, inv_div] using tendsto_finFhat_div_neg_atTop hk hl) (fun z _ hz0 ↦ by
      rw [finFhat_of_ne_zero _ hz0, finFhat_of_ne_zero _ hz0]; dsimp only [c]; push_cast
      field_simp [hz0, coeffA_one_ne_zero hk, coeffA_one_ne_zero hl])
    (fun _ ↦ im_finF_exp_pos hk) (fun _ ↦ im_finF_exp_pos hl)

/-- **Proposition `\ref{finitecross}`**: if `revLexFinite k l` and `l ≠ []`, then for every
`θ ∈ (0, π)`, `‖finF l (exp (I * θ))‖ < ‖finF k (exp (I * θ))‖` and
`(finF l (exp (I * θ))).arg < (finF k (exp (I * θ))).arg`. -/
theorem norm_lt_and_arg_lt_finF_of_revLexFinite {k l : List ℕ+} (hkl : revLexFinite k l)
    (hl : l ≠ []) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    ‖finF l (Complex.exp (Complex.I * θ))‖ < ‖finF k (Complex.exp (Complex.I * θ))‖ ∧
      (finF l (Complex.exp (Complex.I * θ))).arg < (finF k (Complex.exp (Complex.I * θ))).arg :=
  (finF_cross_aux hkl hl).1 θ hθ

/-- **Theorem `\ref{finiteseparation}`**: if `revLexFinite k l` and `l ≠ []`, then
`finF k z₁ ≠ finF l z₂` for all `z₁, z₂ ∈ unitCircleSet \ {1}`. -/
theorem finF_ne_of_revLexFinite {k l : List ℕ+} (hkl : revLexFinite k l) (hl : l ≠ [])
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ unitCircleSet \ {1}) (hz₂ : z₂ ∈ unitCircleSet \ {1}) :
    finF k z₁ ≠ finF l z₂ := by
  have hk : k ≠ [] := fun h ↦ by rw [h] at hkl; exact (revLexFinite_nil_left l).mp hkl
  obtain ⟨hcross, hneg1⟩ := finF_cross_aux hkl hl
  have hconj m z (hz : z ∈ unitCircleSet \ {1}) :=
    finF_map_conj m (halfPlaneD_subset_slitOne (unitCircleSet_sub_one_subset_halfPlaneD hz))
  refine curve_separation_of_cross_and_self (fun _ ↦ im_finF_exp_pos hk)
    (fun _ ↦ im_finF_exp_pos hl) (strictMonoOn_arg_finF hl) (strictAntiOn_norm_finF hl)
    hcross (hconj k) (hconj l) (fun h ↦ ?_) z₁ hz₁ z₂ hz₂
  rw [h, div_self (finF_ne_zero_of_mem_slitOne_ne_zero hl neg_one_mem_slitOne (by norm_num)),
    Complex.one_re] at hneg1; linarith

/-- Equivalent `finH` form of Theorem `\ref{finiteseparation}`. -/
theorem finH_ne_of_revLexFinite {k l : List ℕ+} (hkl : revLexFinite k l) (hl : l ≠ [])
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ unitCircleSet \ {1}) (hz₂ : z₂ ∈ unitCircleSet \ {1}) :
    finH k z₁ ≠ finH l z₂ :=
  fun h ↦ finF_ne_of_revLexFinite hkl hl hz₁ hz₂ (by simp [finF_def, h])

end CrossAndSeparation

end Papers.arxiv_2609_03653

end
