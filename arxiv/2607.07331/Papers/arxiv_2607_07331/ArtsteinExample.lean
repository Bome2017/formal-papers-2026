module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Lorenzetti, George Weiss, "The
   strong stability of the Perron-Frobenius semigroup and almost global attractivity",
   arXiv:2607.07331 (arXiv:2607.07331v1), https://arxiv.org/abs/2607.07331, DOI:
   https://doi.org/10.1016/j.sysconle.2025.106029. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07331.Examples

import Mathlib.Analysis.Complex.Basic

/-!
# Example 3: Artstein's Circles on $\mathbb{R}^2$ (Figures 1 and 2)

This module formalizes Example 3 (Artstein's planar circles, including the geometric content of
Figures 1 and 2 and the application of Proposition 6.2 and Corollary 6.6) of Pietro Lorenzetti and
George Weiss, *"The strong stability of the Perron-Frobenius semigroup and almost global
attractivity"* (`arXiv:2607.07331v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_07331.artsteinField`, `Papers.arxiv_2607_07331.artsteinEscapeRay`,
  `Papers.arxiv_2607_07331.contDiff_artsteinField`
- `Papers.arxiv_2607_07331.flow_artsteinField_circle_eq`,
  `Papers.arxiv_2607_07331.flowInterval_artsteinField_of_mem_escapeRay`,
  `Papers.arxiv_2607_07331.flow_artsteinField_snd_eq_zero`,
  `Papers.arxiv_2607_07331.setOf_bddAbove_flowInterval_artsteinField`
- `Papers.arxiv_2607_07331.isAlmostForwardComplete_artsteinField`,
  `Papers.arxiv_2607_07331.not_isForwardComplete_artsteinField`,
  `Papers.arxiv_2607_07331.isAlmostGlobalAttractor_artsteinField_singleton_zero`,
  `Papers.arxiv_2607_07331.not_isLyapunovStable_artsteinField_of_zero_mem_of_isBounded`,
  `Papers.arxiv_2607_07331.not_isLyapunovStable_artsteinField_singleton_zero`
- `Papers.arxiv_2607_07331.mem_attractorNeighborhood_artsteinField_singleton_zero`,
  `Papers.arxiv_2607_07331.isStronglyStable_artsteinField_singleton_zero`, and
 `Papers.arxiv_2607_07331.isAlmostGlobalAttractorInFiniteTime_artsteinField_attractorNeighborhood`

## Source correspondence

- `art165.tex` (`arXiv:2607.07331v1`):
  - Example 3, Eq. (4.3), Figure 1 (L576–600): `artsteinField`,
    `artsteinEscapeRay`, `flow_artsteinField_circle_eq`, `flow_artsteinField_snd_eq_zero`,
    `volume_artsteinEscapeRay`, `isAlmostGlobalAttractor_artsteinField_singleton_zero`,
    `not_isLyapunovStable_artsteinField_singleton_zero`,
    `not_isLyapunovStable_artsteinField_of_zero_mem_of_isBounded`.
  - Example 3 (cont'd), Figure 2 (L991–1003):
    `mem_attractorNeighborhood_artsteinField_singleton_zero`,
    `isAlmostGlobalAttractorInFiniteTime_artsteinField_attractorNeighborhood`.
  - Example 3 (cont'd) after Corollary 6.6 (L1171–1176):
    `setOf_bddAbove_flowInterval_artsteinField`, `isAlmostForwardComplete_artsteinField`,
    `isStronglyStable_artsteinField_singleton_zero`.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_07331

open Filter Function Manifold MeasureTheory Metric Set TauCeti TauCeti.Semigroups ODE
open scoped ContDiff Manifold Topology ENNReal NNReal

private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)

/-- Planar vector field of Artstein's circles:
$\dot{x}_1 = x_1^2 - x_2^2$, $\dot{x}_2 = 2 x_1 x_2$. -/
def artsteinField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun x ↦ WithLp.toLp 2 ![x 0 ^ 2 - x 1 ^ 2, 2 * x 0 * x 1]

/-- Unfolding equation for `artsteinField`. -/
theorem artsteinField_def :
    artsteinField = fun x ↦ WithLp.toLp 2 ![x 0 ^ 2 - x 1 ^ 2, 2 * x 0 * x 1] := by rfl

/-- Evaluation formula for `artsteinField`. -/
@[simp, grind =] theorem artsteinField_apply (x : EuclideanSpace ℝ (Fin 2)) :
    artsteinField x = WithLp.toLp 2 ![x 0 ^ 2 - x 1 ^ 2, 2 * x 0 * x 1] := by rfl

/-- Positive horizontal escape ray
$\Omega = \{(x_1, x_2) \in \mathbb{R}^2 \mid x_1 > 0,\ x_2 = 0\}$. -/
def artsteinEscapeRay : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 1 = 0}

/-- Unfolding equation for `artsteinEscapeRay`. -/
theorem artsteinEscapeRay_def :
    artsteinEscapeRay = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 1 = 0} := by rfl

/-- Membership characterization for `artsteinEscapeRay`. -/
@[simp, grind =] theorem mem_artsteinEscapeRay {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ artsteinEscapeRay ↔ 0 < x 0 ∧ x 1 = 0 := by rfl

private def cEquiv : ℂ ≃L[ℝ] Euc2 := Complex.equivRealProdCLM.trans
  ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm)

private theorem cEquiv_re (z : ℂ) : cEquiv z 0 = z.re := rfl
private theorem cEquiv_im (z : ℂ) : cEquiv z 1 = z.im := rfl
private theorem cEquiv_symm_re (x : Euc2) : (cEquiv.symm x).re = x 0 := by simp [cEquiv]
private theorem cEquiv_symm_im (x : Euc2) : (cEquiv.symm x).im = x 1 := by simp [cEquiv]

private theorem norm_cEquiv (z : ℂ) : ‖cEquiv z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, cEquiv_re, cEquiv_im,
    Complex.norm_eq_sqrt_sq_add_sq]; simp [Real.norm_eq_abs, sq_abs]

private theorem norm_cEquiv_symm (x : Euc2) : ‖cEquiv.symm x‖ = ‖x‖ := by
  simpa using (norm_cEquiv (cEquiv.symm x)).symm

private theorem cEquiv_symm_of_snd {x : Euc2} (hx : x 1 = 0) : cEquiv.symm x = (x 0 : ℂ) :=
  Complex.ext (cEquiv_symm_re x) (by simp [cEquiv_symm_im, hx])

private theorem norm_toLp_fst_zero (r : ℝ) : ‖(WithLp.toLp 2 ![r, 0] : Euc2)‖ = |r| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private theorem eq_of_one_sub_mul_symm_eq_zero {x : Euc2} {s : ℝ}
    (h : 1 - (s : ℂ) * cEquiv.symm x = 0) : s * x 0 = 1 ∧ s * x 1 = 0 :=
  ⟨by simpa [cEquiv_symm_re] using congrArg Complex.re (sub_eq_zero.mp h).symm,
    by simpa [cEquiv_symm_im] using congrArg Complex.im (sub_eq_zero.mp h).symm⟩

private theorem one_sub_mul_symm_ne_zero {x : Euc2} (hx : x ∉ artsteinEscapeRay) {t : ℝ}
    (ht : 0 ≤ t) : 1 - (t : ℂ) * cEquiv.symm x ≠ 0 := fun h ↦ by
  rcases eq_of_one_sub_mul_symm_eq_zero h with ⟨htx, him⟩
  exact hx ⟨by_contra fun hle ↦ by linarith [mul_nonpos_of_nonneg_of_nonpos ht (not_lt.mp hle)],
    (mul_eq_zero.mp him).resolve_left fun ht0 ↦ by norm_num [ht0] at htx⟩

private theorem artsteinField_cEquiv (z : ℂ) : artsteinField (cEquiv z) = cEquiv (z ^ 2) := by
  (ext i; fin_cases i <;> simp [artsteinField_apply, cEquiv_re, cEquiv_im, sq]); ring

/-- Smoothness ($C^1$) of Artstein's planar vector field on $\mathbb{R}^2$. -/
theorem contDiff_artsteinField : ContDiff ℝ 1 artsteinField := by
  rw [show artsteinField = fun x ↦ cEquiv ((cEquiv.symm x) ^ 2) from funext fun x ↦ by
    obtain ⟨z, rfl⟩ := cEquiv.surjective x; rw [artsteinField_cEquiv, cEquiv.symm_apply_apply]]
  exact cEquiv.contDiff.comp
    ((((contDiff_id (𝕜 := ℂ)).pow 2).restrict_scalars ℝ).comp cEquiv.symm.contDiff)

private def aCurve (z₀ : ℂ) (t : ℝ) : Euc2 := cEquiv (z₀ / (1 - (t : ℂ) * z₀))

private theorem hasDerivAt_aCurve (z₀ : ℂ) {t : ℝ} (hne : 1 - (t : ℂ) * z₀ ≠ 0) :
    HasDerivAt (aCurve z₀) (artsteinField (aCurve z₀ t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - (s : ℂ) * z₀) (-z₀) t :=
    ((hasDerivAt_const t (1 : ℂ)).fun_sub (Complex.ofRealCLM.hasDerivAt.mul_const
      z₀)).congr_deriv (by simp [Complex.ofRealCLM_apply])
  have hdiv : HasDerivAt (fun s : ℝ ↦ z₀ / (1 - (s : ℂ) * z₀))
      ((z₀ / (1 - (t : ℂ) * z₀)) ^ 2) t :=
    ((hlin.fun_inv hne).const_mul z₀).congr_deriv (by field_simp [hne])
  exact (cEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdiv).congr_deriv
    (by simp only [ContinuousLinearEquiv.coe_coe, ← artsteinField_cEquiv]; rfl)

private theorem aCurve_coords (x : Euc2) (t : ℝ) : let d := (1 - t * x 0) ^ 2 + (t * x 1) ^ 2
    aCurve (cEquiv.symm x) t 0 = (x 0 - t * (x 0 ^ 2 + x 1 ^ 2)) / d ∧
      aCurve (cEquiv.symm x) t 1 = x 1 / d := by
  dsimp only [aCurve]; rw [cEquiv_re, cEquiv_im, Complex.div_re, Complex.div_im,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_im, Complex.one_im, Complex.mul_im, cEquiv_symm_re, cEquiv_symm_im]
  constructor <;> ring

private theorem flow_artsteinField_eq_curve_of_im_ne_zero {x : Euc2} (hx : x 1 ≠ 0) :
    flowInterval artsteinField x = univ ∧
      ∀ t, flow artsteinField t x = aCurve (cEquiv.symm x) t :=
  flow_eq_of_hasDerivAt_univ contDiff_artsteinField (x₀ := x) (γ := aCurve (cEquiv.symm x))
    (by simp [aCurve]) fun s ↦ hasDerivAt_aCurve _ fun h ↦ by
      rcases eq_of_one_sub_mul_symm_eq_zero h with ⟨hre, him⟩
      exact (mul_eq_zero.mp him).elim (fun hs ↦ by norm_num [hs] at hre) hx

private theorem flow_artsteinField_of_notMem_escapeRay {x : Euc2} (hx : x ∉ artsteinEscapeRay)
    {t : ℝ} (ht : 0 ≤ t) : t ∈ flowInterval artsteinField x ∧
      flow artsteinField t x = aCurve (cEquiv.symm x) t := by
  let a : ℝ := -(‖x‖ + 1)⁻¹; have ha : a < 0 := neg_lt_zero.mpr (inv_pos.mpr (by positivity))
  refine mem_flowInterval_and_flow_eq_Ioo (x₀ := x) (b := t + 1) contDiff_artsteinField ha
    (by linarith) (γ := aCurve (cEquiv.symm x)) (by simp [aCurve])
    (fun s hs ↦ hasDerivAt_aCurve _ ?_) ⟨ha.trans_le ht, lt_add_one t⟩
  refine (lt_or_ge s 0).elim (fun hneg h ↦ ?_) (one_sub_mul_symm_ne_zero hx)
  have hnorm : -s * ‖x‖ = 1 := by
    simpa [abs_of_neg hneg, norm_cEquiv_symm] using congrArg Norm.norm (sub_eq_zero.mp h).symm
  have hlt := mul_lt_mul_of_pos_right (by linarith [hs.1] : -s < (‖x‖ + 1)⁻¹)
    (by positivity : 0 < ‖x‖ + 1); rw [inv_mul_cancel₀ (by positivity)] at hlt; linarith

/-- Off the horizontal axis ($x_2 \neq 0$), trajectories of Artstein's system are defined for all
$t \in \mathbb{R}$. -/
theorem flowInterval_artsteinField_of_im_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≠ 0) :
    flowInterval artsteinField x = univ := (flow_artsteinField_eq_curve_of_im_ne_zero hx).1

/-- Every trajectory of Artstein's system starting off the horizontal axis ($x_2 \neq 0$) converges
to $\{0\}$ as $t \to \infty$. -/
theorem convergesToSet_artsteinField_of_im_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≠ 0) :
    ConvergesToSet artsteinField {0} x := by
  have hflow := flow_artsteinField_eq_curve_of_im_ne_zero hx
  refine convergesToSet_of_tendsto_mem (mem_singleton 0) (fun t _ ↦ by rw [hflow.1]; trivial) ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hmaj : Tendsto (fun t : ℝ ↦ (‖x‖ / |x 1|) * t⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := ‖x‖ / |x 1|)).mul tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rw [hflow.2 t, aCurve, norm_cEquiv, norm_div, norm_cEquiv_symm]
  have him_le : t * |x 1| ≤ ‖1 - (t : ℂ) * cEquiv.symm x‖ := by
    simpa [cEquiv_symm_im, abs_mul, abs_of_pos ht0] using
      Complex.abs_im_le_norm (1 - (t : ℂ) * cEquiv.symm x)
  exact (div_le_div_of_nonneg_left (norm_nonneg x) (mul_pos ht0 (abs_pos.mpr hx))
    him_le).trans_eq (by ring)

/-- When $x_2(0) \neq 0$, the trajectory $\phi_t(x)$ of Artstein's planar system moves along the
circle tangent to the horizontal axis at the origin passing through $x$. -/
theorem flow_artsteinField_circle_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≠ 0) (t : ℝ) :
    (flow artsteinField t x 0) ^ 2 +
        (flow artsteinField t x 1 - (x 0 ^ 2 + x 1 ^ 2) / (2 * x 1)) ^ 2 =
      ((x 0 ^ 2 + x 1 ^ 2) / (2 * x 1)) ^ 2 := by
  rw [(flow_artsteinField_eq_curve_of_im_ne_zero hx).2 t]
  obtain ⟨hc0, hc1⟩ := aCurve_coords x t; rw [hc0, hc1]
  set d : ℝ := (1 - t * x 0) ^ 2 + (t * x 1) ^ 2
  have hd : d ≠ 0 := (em (t = 0)).elim (by rintro rfl; norm_num [d]) fun ht ↦
    (by dsimp [d]; nlinarith [sq_pos_of_ne_zero (mul_ne_zero ht hx)] : 0 < d).ne'
  field_simp [hd, hx]; dsimp [d]; ring

/-- On the positive horizontal escape ray $\Omega$, the maximal solution interval is
$(-\infty, x_1(0)^{-1})$, with finite-time escape $\phi_t(x) = (x_1(0)/(1 - t x_1(0)), 0)$. -/
theorem flowInterval_artsteinField_of_mem_escapeRay {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ artsteinEscapeRay) : flowInterval artsteinField x = Iio (x 0)⁻¹ ∧
      BddAbove (flowInterval artsteinField x) ∧
      ∀ t < (x 0)⁻¹, flow artsteinField t x = WithLp.toLp 2 ![x 0 / (1 - t * x 0), 0] := by
  rcases mem_artsteinEscapeRay.mp hx with ⟨hx0, hx1⟩
  have hden (s : ℝ) (hs : s < (x 0)⁻¹) : 0 < 1 - s * x 0 := by
    have hmul := mul_lt_mul_of_pos_right hs hx0; rw [inv_mul_cancel₀ hx0.ne'] at hmul; linarith
  have hinv_lim : Tendsto (fun s : ℝ ↦ (1 - s * x 0)⁻¹) (𝓝[<] (x 0)⁻¹) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.sub (continuous_id'.mul continuous_const)).tendsto' (x 0)⁻¹ 0
        (by dsimp; rw [inv_mul_cancel₀ hx0.ne', sub_self])).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall hden))
  have hblow : Tendsto (fun s ↦ ‖aCurve (cEquiv.symm x) s‖) (𝓝[<] (x 0)⁻¹) atTop :=
    (Tendsto.const_mul_atTop hx0 hinv_lim).congr' (eventually_nhdsWithin_of_forall fun s hs ↦ by
      dsimp only; rw [aCurve, norm_cEquiv, cEquiv_symm_of_snd hx1, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hx0,
        show (1 : ℂ) - (s : ℂ) * (x 0 : ℂ) = ((1 - s * x 0 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hden s hs), div_eq_mul_inv])
  have h := flowInterval_eq_Iio_of_blowup contDiff_artsteinField (x₀ := x) (inv_pos.mpr hx0)
    (γ := aCurve (cEquiv.symm x)) (by simp [aCurve])
    (fun s hs ↦ hasDerivAt_aCurve _ fun h0 ↦
      (hden s hs).ne' (by linarith [(eq_of_one_sub_mul_symm_eq_zero h0).1])) hblow
  refine ⟨h.1, h.1 ▸ bddAbove_Iio, fun t ht ↦ (h.2 t ht).trans ?_⟩
  obtain ⟨hc0, hc1⟩ := aCurve_coords x t; ext i; fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, hc0, hx1, mul_zero, zero_pow two_ne_zero,
      add_zero]; field_simp [(hden t ht).ne']
  · simp [hc1, hx1]

private theorem exists_flow_norm_ge_of_mem_escapeRay {x : Euc2} (hx : x ∈ artsteinEscapeRay)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ t ≥ 0, t ∈ flowInterval artsteinField x ∧ M + 1 ≤ ‖flow artsteinField t x‖ := by
  rcases mem_artsteinEscapeRay.mp hx with ⟨hx0, _⟩; let c : ℝ := min 1 (x 0 / (M + 1))
  have hc : 0 < c := lt_min zero_lt_one (div_pos hx0 (by linarith)); let t : ℝ := (1 - c) / x 0
  have ht_lt : t < (x 0)⁻¹ := by
    dsimp [t]; rw [div_lt_iff₀ hx0, inv_mul_cancel₀ hx0.ne']; linarith
  have hmem := flowInterval_artsteinField_of_mem_escapeRay hx
  refine ⟨t, div_nonneg (sub_nonneg.mpr (min_le_left _ _)) hx0.le, hmem.1.symm ▸ ht_lt, ?_⟩
  rw [hmem.2.2 t ht_lt, norm_toLp_fst_zero,
    show 1 - t * x 0 = c by dsimp [t]; field_simp [hx0.ne']; ring, abs_of_pos (div_pos hx0 hc),
    le_div_iff₀ hc]
  linarith [(le_div_iff₀' (by linarith : 0 < M + 1)).mp (min_le_right 1 (x 0 / (M + 1)))]

/-- Horizontal-axis invariance: when $x_2(0) = 0$, $x_2(t) = 0$ for all $t \in I_x$. -/
theorem flow_artsteinField_snd_eq_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0)
    {t : ℝ} (ht : t ∈ flowInterval artsteinField x) : flow artsteinField t x 1 = 0 := by
  by_contra hne; have hstep := flow_add_of_mem contDiff_artsteinField ht
    (by rw [add_neg_cancel]; exact zero_mem_flowInterval contDiff_artsteinField x)
  have hx1 : aCurve (cEquiv.symm (flow artsteinField t x)) (-t) 1 = 0 := by
    rw [← (flow_artsteinField_eq_curve_of_im_ne_zero hne).2 (-t), hstep.2, add_neg_cancel,
      flow_zero, hx]
  rw [(aCurve_coords (flow artsteinField t x) (-t)).2] at hx1
  have hd_pos : 0 < (1 - (-t) * flow artsteinField t x 0) ^ 2 +
      ((-t) * flow artsteinField t x 1) ^ 2 := (em (t = 0)).elim (by rintro rfl; norm_num)
    fun ht0 ↦ by nlinarith [sq_pos_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht0) hne)]
  exact hne ((div_eq_zero_iff.mp hx1).resolve_right hd_pos.ne')

/-- Every trajectory starting on the nonpositive horizontal half-axis ($x_1 \le 0,\ x_2 = 0$)
converges to $\{0\}$. -/
theorem convergesToSet_artsteinField_of_nonpos_of_snd_eq_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 ≤ 0) (hx1 : x 1 = 0) : ConvergesToSet artsteinField {0} x := by
  have hnot : x ∉ artsteinEscapeRay := fun h ↦ by linarith [(mem_artsteinEscapeRay.mp h).1]
  refine convergesToSet_of_tendsto_mem (mem_singleton 0)
    (fun t ht ↦ (flow_artsteinField_of_notMem_escapeRay hnot ht).1) ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  have ht0 : 0 < t := zero_lt_one.trans_le ht; have hden : 0 < 1 - t * x 0 := by nlinarith
  rw [(flow_artsteinField_of_notMem_escapeRay hnot ht0.le).2, aCurve, norm_cEquiv,
    cEquiv_symm_of_snd hx1, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hx0,
    show (1 : ℂ) - (t : ℂ) * (x 0 : ℂ) = ((1 - t * x 0 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden, inv_eq_one_div,
    div_le_div_iff₀ hden ht0]; nlinarith

/-- Two-dimensional Lebesgue measure of the escape ray $\Omega$ is zero: $\mu(\Omega) = 0$. -/
theorem volume_artsteinEscapeRay :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) artsteinEscapeRay = 0 := by
  let S : Submodule ℝ Euc2 := LinearMap.ker (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
  refine measure_mono_null (fun _ hx ↦ hx.2) (Measure.addHaar_submodule volume S fun htop ↦ ?_)
  have hmem : (WithLp.toLp 2 ![0, 1] : Euc2) ∈ S := htop ▸ Submodule.mem_top
  change (WithLp.toLp 2 ![(0 : ℝ), 1] : Euc2) 1 = 0 at hmem; norm_num at hmem

/-- Exact finite-escape set identity for Artstein's planar system:
$\{x_0 \in \mathbb{R}^2 \mid \sup I_{x_0} < \infty\} = \Omega$. -/
theorem setOf_bddAbove_flowInterval_artsteinField :
    {x : EuclideanSpace ℝ (Fin 2) | BddAbove (flowInterval artsteinField x)} =
      artsteinEscapeRay := Set.ext fun x ↦
  ⟨fun ⟨M, hM⟩ ↦ by_contra fun hnot ↦ by linarith [hM (flow_artsteinField_of_notMem_escapeRay hnot
      (le_max_left 0 (M + 1))).1, le_max_right 0 (M + 1)],
    fun hx ↦ (flowInterval_artsteinField_of_mem_escapeRay hx).2.1⟩

/-- Artstein's planar system is almost forward complete. -/
theorem isAlmostForwardComplete_artsteinField : IsAlmostForwardComplete artsteinField := by
  rw [isAlmostForwardComplete_iff, setOf_bddAbove_flowInterval_artsteinField]
  exact volume_artsteinEscapeRay

/-- Artstein's planar system is not forward complete, since points on $\Omega$ escape in finite
forward time. -/
theorem not_isForwardComplete_artsteinField : ¬ IsForwardComplete artsteinField := by
  rw [isForwardComplete_iff]; intro hfc; have hmem := hfc (WithLp.toLp 2 ![1, 0]) 1 zero_le_one
  rw [(flowInterval_artsteinField_of_mem_escapeRay (by simp)).1, mem_Iio] at hmem; simp at hmem

/-- The origin $\{0\} \subseteq \mathbb{R}^2$ is an invariant set for Artstein's system. -/
theorem isInvariantSet_artsteinField_singleton_zero :
    IsInvariantSet artsteinField {0} := by
  refine isInvariantSet_iff.mpr ⟨isClosed_singleton, fun _ h0 t ht _ ↦ ?_⟩
  subst h0; have h0' : (0 : Euc2) ∉ artsteinEscapeRay := by simp
  simp [(flow_artsteinField_of_notMem_escapeRay h0' ht).2, aCurve,
    show cEquiv.symm (0 : Euc2) = 0 from map_zero _]

/-- The origin $\Lambda = \{0\}$ is an almost global attractor for Artstein's planar system. -/
theorem isAlmostGlobalAttractor_artsteinField_singleton_zero :
    IsAlmostGlobalAttractor artsteinField {0} := by
  rw [isAlmostGlobalAttractor_iff]
  refine ⟨isInvariantSet_artsteinField_singleton_zero,
    measure_mono_null (fun x hx ↦ ?_) volume_artsteinEscapeRay⟩
  rw [Set.mem_ofPred_eq] at hx; by_cases hx1 : x 1 = 0
  · exact ⟨by_contra fun hle ↦
      hx (convergesToSet_artsteinField_of_nonpos_of_snd_eq_zero (not_lt.mp hle) hx1), hx1⟩
  · exact (hx (convergesToSet_artsteinField_of_im_ne_zero hx1)).elim

/-- No bounded subset $\Lambda \subseteq \mathbb{R}^2$ containing $0$ is Lyapunov stable for
Artstein's planar system. -/
theorem not_isLyapunovStable_artsteinField_of_zero_mem_of_isBounded
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ)
    (hB : Bornology.IsBounded Λ) : ¬ IsLyapunovStable artsteinField Λ := by
  rw [isLyapunovStable_iff_infDist ⟨0, h0⟩]; rintro ⟨_, hstab⟩
  obtain ⟨R, hR⟩ := hB.subset_closedBall (0 : Euc2)
  obtain ⟨δ, hδ, hδ_prop⟩ := hstab 1 zero_lt_one; let x : Euc2 := WithLp.toLp 2 ![δ / 2, 0]
  have hdist0 : infDist x Λ < δ := (infDist_le_dist_of_mem h0).trans_lt
    (by rw [dist_zero_right, norm_toLp_fst_zero, abs_of_pos (half_pos hδ)]; linarith)
  obtain ⟨t, ht0, _, hy_ge⟩ := exists_flow_norm_ge_of_mem_escapeRay (x := x) ⟨half_pos hδ, rfl⟩ R
    (by simpa using mem_closedBall_zero_iff.mp (hR h0))
  have hge : 1 ≤ infDist (flow artsteinField t x) Λ := (le_infDist ⟨0, h0⟩).mpr fun z hz ↦ by
    have htri := norm_add_le z (flow artsteinField t x - z)
    rw [add_sub_cancel] at htri; rw [dist_eq_norm]; linarith [mem_closedBall_zero_iff.mp (hR hz)]
  linarith [(hδ_prop x hdist0 t ht0).2]

/-- The almost global attractor $\Lambda = \{0\}$ is not Lyapunov stable for Artstein's planar
system. -/
theorem not_isLyapunovStable_artsteinField_singleton_zero :
    ¬ IsLyapunovStable artsteinField {0} :=
  not_isLyapunovStable_artsteinField_of_zero_mem_of_isBounded (mem_singleton 0)
    Bornology.isBounded_singleton

/-- Exact geometric formula for the heart-shaped finite-time trapping region $\Lambda_\varepsilon$
around $\Lambda = \{0\}$ under Artstein's planar system (left semidisk of radius $\varepsilon$
united with the right-half-plane intersection of the two disks
$x_1^2 + (x_2 \pm \varepsilon / 2)^2 \le (\varepsilon / 2)^2$). -/
theorem mem_attractorNeighborhood_artsteinField_singleton_zero {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin 2)) : x ∈ attractorNeighborhood artsteinField {0} ε ↔
      (x 0 ≤ 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ ε ^ 2) ∨ (0 < x 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ ε * |x 1|) := by
  rw [mem_attractorNeighborhood_iff_infDist (singleton_nonempty 0) hε.le]
  simp_rw [infDist_singleton, dist_zero_right, sq_le_sq₀ (norm_nonneg _) hε.le |>.symm]
  by_cases hray : x ∈ artsteinEscapeRay
  · rcases mem_artsteinEscapeRay.mp hray with ⟨hx0, hx1⟩
    have hrhs : ¬ ((x 0 ≤ 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ ε ^ 2) ∨
        (0 < x 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ ε * |x 1|)) := by
      rintro (⟨hle, -⟩ | ⟨_, hle⟩); · linarith
      · rw [hx1, abs_zero, mul_zero] at hle; nlinarith [sq_pos_of_pos hx0]
    simp only [hrhs, iff_false, not_forall]
    obtain ⟨t, ht0, ht_dom, hy_ge⟩ := exists_flow_norm_ge_of_mem_escapeRay hray ε hε.le
    exact ⟨t, ht0, ht_dom, not_le.mpr (by nlinarith)⟩
  · set S : ℝ := x 0 ^ 2 + x 1 ^ 2; have hns (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hstep (t : ℝ) (ht : 0 ≤ t) :
        (t ∈ flowInterval artsteinField x → ‖flow artsteinField t x‖ ^ 2 ≤ ε ^ 2) ↔
          S ≤ ε ^ 2 * ((1 - t * x 0) ^ 2 + (t * x 1) ^ 2) := by
      obtain ⟨ht_dom, hfeq⟩ := flow_artsteinField_of_notMem_escapeRay hray ht
      have hnum : ‖cEquiv.symm x‖ ^ 2 = S := by rw [hns]; simp [cEquiv_symm_re, cEquiv_symm_im, S]
      have hd_eq : ‖1 - (t : ℂ) * cEquiv.symm x‖ ^ 2 = (1 - t * x 0) ^ 2 + (t * x 1) ^ 2 := by
        rw [hns]; simp [cEquiv_symm_re, cEquiv_symm_im]
      have hd_pos : 0 < (1 - t * x 0) ^ 2 + (t * x 1) ^ 2 :=
        hd_eq ▸ sq_pos_of_pos (norm_pos_iff.mpr (one_sub_mul_symm_ne_zero hray ht))
      exact Iff.trans ⟨fun h ↦ h ht_dom, fun h _ ↦ h⟩ (by
        rw [hfeq, aCurve, norm_cEquiv, norm_div, div_pow, hnum, hd_eq, div_le_iff₀ hd_pos])
    refine (forall₂_congr hstep).trans ?_; rcases le_or_gt (x 0) 0 with hx0 | hx0
    · refine ⟨fun h ↦ Or.inl ⟨hx0, by simpa using h 0 le_rfl⟩, fun h ↦ h.elim ?_ fun hp ↦ ?_⟩
      · rintro ⟨_, hS⟩ t ht; have h1 : 1 ≤ 1 - t * x 0 := by nlinarith
        have hd : 1 ≤ (1 - t * x 0) ^ 2 + (t * x 1) ^ 2 := by nlinarith [sq_nonneg (t * x 1)]
        nlinarith
      · linarith [hp.1]
    · have hS_pos : 0 < S := by dsimp [S]; nlinarith [sq_pos_of_pos hx0, sq_nonneg (x 1)]
      refine ⟨fun h ↦ Or.inr ⟨hx0, ?_⟩, fun h ↦ h.elim (fun hle ↦ by linarith [hle.1]) ?_⟩
      · have ht := h (x 0 / S) (div_nonneg hx0.le hS_pos.le)
        have hsq : S ^ 2 ≤ (ε * |x 1|) ^ 2 := by
          rw [mul_pow, sq_abs, ← show S * ((1 - (x 0 / S) * x 0) ^ 2 + ((x 0 / S) * x 1) ^ 2) =
            x 1 ^ 2 by field_simp [hS_pos.ne']; dsimp [S]; ring]
          nlinarith [mul_le_mul_of_nonneg_left ht hS_pos.le]
        exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
      · rintro ⟨_, hS⟩ t _; have h1 : S ^ 2 ≤ ε ^ 2 * x 1 ^ 2 := by
          simpa [mul_pow, sq_abs] using pow_le_pow_left₀ hS_pos.le hS 2
        nlinarith [sq_nonneg (S * t - x 0), show S * ((1 - t * x 0) ^ 2 + (t * x 1) ^ 2) =
          (S * t - x 0) ^ 2 + x 1 ^ 2 by dsimp [S]; ring]

/-- For every $\varepsilon > 0$, the trapping region $\Lambda_\varepsilon$ around $\{0\}$ is an
almost global attractor in finite time for Artstein's planar system. -/
theorem isAlmostGlobalAttractorInFiniteTime_artsteinField_attractorNeighborhood {ε : ℝ}
    (hε : 0 < ε) : IsAlmostGlobalAttractorInFiniteTime artsteinField
      (attractorNeighborhood artsteinField {0} ε) :=
  isAlmostGlobalAttractorInFiniteTime_attractorNeighborhood contDiff_artsteinField
    isAlmostGlobalAttractor_artsteinField_singleton_zero hε

/-- For Artstein's planar system and $\Lambda = \{0\}$, the Perron-Frobenius semigroup on
$L^1(\Lambda_\varepsilon^c)$ is strongly stable for every $\varepsilon > 0$. -/
theorem isStronglyStable_artsteinField_singleton_zero {ε : ℝ} (hε : 0 < ε) :
    StronglyContinuousSemigroup.IsStronglyStable
      (perronFrobeniusSemigroupOnCompl contDiff_artsteinField
        (isInvariantSet_attractorNeighborhood contDiff_artsteinField
          ({0} : Set (EuclideanSpace ℝ (Fin 2))) ε)).toStronglyContinuousSemigroup :=
  (isAlmostGlobalAttractor_iff_stronglyStable contDiff_artsteinField
    isAlmostForwardComplete_artsteinField (singleton_nonempty 0)
    isInvariantSet_artsteinField_singleton_zero).mp
    isAlmostGlobalAttractor_artsteinField_singleton_zero ε hε

end Papers.arxiv_2607_07331
