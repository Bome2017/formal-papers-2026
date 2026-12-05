module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rafael López,
"Generalization of Newton's minimal resistance problem to Riemannian surfaces",
arXiv:2605.27029 (v1), https://arxiv.org/abs/2605.27029.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2605_27029.LocalMinDefs

/-!
# Legendre Necessary Condition for Weak Local Minimizers

Formalization of Proposition 3.9 of Rafael López, *Generalization of Newton's
minimal resistance problem to Riemannian surfaces*, `arXiv:2605.27029v1`, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2605_27029.GeodesicSurface.legendre_nonneg_of_isWeakLocalMin`:
  general non-strict Legendre condition $f(u(v))^2 \le 3 u'(v)^2$ for any $C^1$ weak local
  minimizer on $[v_0, v_1]$.
- `Papers.arxiv_2605_27029.GeodesicSurface.legendre_pos_of_isGraphExtremal_of_isWeakLocalMin`:
  Proposition 3.9, establishing the strict Legendre inequality
  $f(u(v))^2 < 3 u'(v)^2$ for smooth graph extremals that are weak local minimizers (ruling out
  the critical $\pi/3$ case $3 u'^2 = f(u)^2$ via a cubic boundary-vanishing variation).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace Papers.arxiv_2605_27029

namespace GeodesicSurface

/-! ### Legendre necessary condition (Proposition 3.9) -/

section LegendreCondition

variable (S : GeodesicSurface)

private lemma potentialIntegrand_symm_second_diff (p h : ℝ) :
    potentialIntegrand (p + h) + potentialIntegrand (p - h) - 2 * potentialIntegrand p =
      2 * h ^ 2 * (3 * p ^ 2 - 1 - h ^ 2) /
        ((1 + (p + h) ^ 2) * (1 + (p - h) ^ 2) * (1 + p ^ 2)) := by
  have h1 : 1 + (p + h) ^ 2 ≠ 0 := by positivity
  have h2 : 1 + (p - h) ^ 2 ≠ 0 := by positivity
  have h3 : 1 + p ^ 2 ≠ 0 := by positivity
  simp only [potentialIntegrand_apply]; field_simp [h1, h2, h3]; ring

private lemma hasDerivAt_posPartSq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_left hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [gt_mem_nhds hx] with t ht; simp [max_eq_left ht.le]
  · simp only [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, zero_add, sub_zero,
      smul_eq_mul]
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    rcases le_total h 0 with hle | hge
    · rw [max_eq_left hle, zero_pow (by norm_num : 2 ≠ 0), sub_zero, norm_zero]; positivity
    · rw [max_eq_right hge, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h), abs_of_nonneg hge, sq]
      rw [abs_of_nonneg hge] at hh
      exact mul_le_mul_of_nonneg_right hh.le hge
  · rw [max_eq_right hx.le]
    exact ((hasDerivAt_pow 2 x).congr_deriv (by push_cast; ring)).congr_of_eventuallyEq <| by
      filter_upwards [lt_mem_nhds hx] with t ht; simp [max_eq_right ht.le]

private def smoothBump (a b v : ℝ) : ℝ := (max 0 ((v - a) * (b - v))) ^ 2

private lemma hasDerivAt_smoothBump (a b v : ℝ) :
    HasDerivAt (smoothBump a b) (2 * max 0 ((v - a) * (b - v)) * (a + b - 2 * v)) v := by
  have h1 := ((hasDerivAt_id' v).sub_const a).fun_mul
    ((hasDerivAt_const v b).fun_sub (hasDerivAt_id' v))
  refine (((hasDerivAt_posPartSq ((v - a) * (b - v))).comp v h1).congr_deriv
    (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma contDiff_smoothBump (a b : ℝ) : ContDiff ℝ 1 (smoothBump a b) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun v ↦ (hasDerivAt_smoothBump a b v).differentiableAt, ?_⟩
  rw [show deriv (smoothBump a b) = fun v ↦ 2 * max 0 ((v - a) * (b - v)) * (a + b - 2 * v) from
    funext fun v ↦ (hasDerivAt_smoothBump a b v).deriv]; fun_prop

/-- **Legendre necessary condition for weak local minimizers (general non-strict form).**
If `u` is `C¹` on `[v₀, v₁]` (`v₀ < v₁`), maps `[v₀, v₁]` into `S.radialDomain`, and is a weak
local minimizer of `S.resistance` on `[v₀, v₁]`, then `f(u(v))^2 ≤ 3 u'(v)^2` holds for all
`v ∈ [v₀, v₁]`. -/
theorem legendre_nonneg_of_isWeakLocalMin {u : ℝ → ℝ} {v₀ v₁ : ℝ} (hv : v₀ < v₁)
    (hu : ContDiffOn ℝ 1 u (Icc v₀ v₁)) (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain)
    (hmin : S.IsWeakLocalMinOn u v₀ v₁) :
    ∀ v ∈ Icc v₀ v₁, (S.warping (u v)) ^ 2 ≤ 3 * (derivWithin u (Icc v₀ v₁) v) ^ 2 := by
  let u₀ := u v₀; have hu₀ : u₀ ∈ S.radialDomain := hdom v₀ ⟨le_rfl, hv.le⟩
  let y := S.radialPotential u₀ ∘ u; have hs_u := uniqueDiffOn_Icc hv
  have hy_cd : ContDiffOn ℝ 1 y (Icc v₀ v₁) :=
    ((S.contDiffOn_radialPotential hu₀).of_le (by simp)).comp hu hdom
  have hy'_cont := hy_cd.continuousOn_derivWithin hs_u le_rfl
  have hy'_eq : ∀ v ∈ Icc v₀ v₁,
      derivWithin y (Icc v₀ v₁) v = derivWithin u (Icc v₀ v₁) v / S.warping (u v) := fun v hm ↦ by
    simpa only [div_eq_inv_mul] using
      ((S.hasDerivAt_radialPotential hu₀ (hdom v hm)).comp_hasDerivWithinAt v
        (hu.differentiableOn one_ne_zero v hm).hasDerivWithinAt).derivWithin (hs_u v hm)
  obtain ⟨η, hη, hpot⟩ := S.exists_potential_weakLocalMin hv hu hdom hmin
  have hopen : ∀ v ∈ Ioo v₀ v₁, 1 ≤ 3 * (derivWithin y (Icc v₀ v₁) v) ^ 2 := by
    intro vstar hvstar; by_contra hlt; push Not at hlt
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp <|
      ((continuousOn_const.mul (hy'_cont.pow 2)).continuousAt
        (Icc_mem_nhds hvstar.1 hvstar.2)).eventually (gt_mem_nhds hlt)
    let ρ := min (r / 2) (min ((vstar - v₀) / 2) ((v₁ - vstar) / 2))
    have hρ : 0 < ρ := lt_min (half_pos hr) (lt_min (half_pos (sub_pos.mpr hvstar.1))
      (half_pos (sub_pos.mpr hvstar.2)))
    let a := vstar - ρ; let b := vstar + ρ
    have ha_gt : v₀ < a := by
      dsimp [a, ρ]; linarith [min_le_right (r / 2) (min ((vstar - v₀) / 2) ((v₁ - vstar) / 2)),
        min_le_left ((vstar - v₀) / 2) ((v₁ - vstar) / 2)]
    have hb_lt : b < v₁ := by
      dsimp [b, ρ]; linarith [min_le_right (r / 2) (min ((vstar - v₀) / 2) ((v₁ - vstar) / 2)),
        min_le_right ((vstar - v₀) / 2) ((v₁ - vstar) / 2)]
    have h3lt : ∀ v ∈ Icc a b, 3 * (derivWithin y (Icc v₀ v₁) v) ^ 2 < 1 := fun v hv_ab ↦ by
      refine hball ?_; rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hv_ab.1, min_le_left (r / 2) (min ((vstar - v₀) / 2) ((v₁ - vstar) / 2))],
        by linarith [hv_ab.2, min_le_left (r / 2) (min ((vstar - v₀) / 2) ((v₁ - vstar) / 2))]⟩
    let φ := smoothBump a b; have hφ_cd := contDiff_smoothBump a b
    obtain ⟨v1, _, hM1⟩ := isCompact_Icc.exists_isMaxOn ⟨v₀, left_mem_Icc.mpr hv.le⟩
      hφ_cd.continuous.abs.continuousOn
    obtain ⟨v2, _, hM2⟩ := isCompact_Icc.exists_isMaxOn ⟨v₀, left_mem_Icc.mpr hv.le⟩
      (contDiff_one_iff_deriv.mp hφ_cd).2.abs.continuousOn
    let M := max |φ v1| |deriv φ v2| + 1; have hM : 0 < M := by positivity
    let ε := η / (2 * M); have hε : 0 < ε := by positivity
    have hpert : ∀ s : ℝ, |s| ≤ ε → ∫ v in v₀..v₁, potentialIntegrand (deriv y v) ≤
        ∫ v in v₀..v₁, potentialIntegrand (deriv (fun t ↦ y t + s * φ t) v) := fun s hs ↦ by
      have hφ0 : φ v₀ = 0 := by
        dsimp [φ, smoothBump]; rw [max_eq_left (by nlinarith : (v₀ - a) * (b - v₀) ≤ 0)]; ring
      have hφ1 : φ v₁ = 0 := by
        dsimp [φ, smoothBump]; rw [max_eq_left (by nlinarith : (v₁ - a) * (b - v₁) ≤ 0)]; ring
      refine hpot _ (hy_cd.add (contDiffOn_const.mul hφ_cd.contDiffOn))
        (by dsimp only [y]; rw [hφ0, mul_zero, add_zero])
        (by dsimp only [y]; rw [hφ1, mul_zero, add_zero]) (fun v hm ↦ ?_) (fun v hm ↦ ?_)
      · rw [add_sub_cancel_left, abs_mul]
        have hle : |φ v| ≤ M := (hM1 hm).trans (by linarith [le_max_left |φ v1| |deriv φ v2|])
        calc |s| * |φ v| ≤ ε * M := mul_le_mul hs hle (abs_nonneg _) hε.le
          _ = η / 2 := by dsimp [ε]; field_simp [hM.ne']
          _ < η := half_lt_self hη
      · have hdz : derivWithin (fun t ↦ y t + s * φ t) (Icc v₀ v₁) v =
            derivWithin y (Icc v₀ v₁) v + s * deriv φ v := by
          rw [((hy_cd.differentiableOn one_ne_zero v hm).hasDerivWithinAt.fun_add
            (((hasDerivAt_smoothBump a b v).const_mul s).hasDerivWithinAt)).derivWithin (hs_u v hm),
            (hasDerivAt_smoothBump a b v).deriv]
        rw [hdz, add_sub_cancel_left, abs_mul]
        have hle : |deriv φ v| ≤ M :=
          (hM2 hm).trans (by linarith [le_max_right |φ v1| |deriv φ v2|])
        calc |s| * |deriv φ v| ≤ ε * M := mul_le_mul hs hle (abs_nonneg _) hε.le
          _ = η / 2 := by dsimp [ε]; field_simp [hM.ne']
          _ < η := half_lt_self hη
    have hint_s : ∀ s : ℝ, IntervalIntegrable
        (fun v ↦ potentialIntegrand (deriv (fun t ↦ y t + s * φ t) v)) volume v₀ v₁ := fun s ↦
      intervalIntegrable_potentialIntegrand_deriv_of_contDiffOn hv
        (hy_cd.add (contDiffOn_const.mul hφ_cd.contDiffOn))
    have hsum_nonneg : 0 ≤ ∫ v in v₀..v₁,
        (potentialIntegrand (deriv (fun t ↦ y t + ε * φ t) v) +
          potentialIntegrand (deriv (fun t ↦ y t + (-ε) * φ t) v) -
          2 * potentialIntegrand (deriv y v)) := by
      have hint0 := intervalIntegrable_potentialIntegrand_deriv_of_contDiffOn hv hy_cd
      rw [intervalIntegral.integral_sub ((hint_s ε).add (hint_s (-ε))) (hint0.const_mul 2),
        intervalIntegral.integral_add (hint_s ε) (hint_s (-ε)), intervalIntegral.integral_const_mul]
      linarith [hpert ε (by rw [abs_of_pos hε]), hpert (-ε) (by rw [abs_neg, abs_of_pos hε])]
    let Ψ : ℝ → ℝ := fun v ↦
      2 * (ε * deriv φ v) ^ 2 * (3 * (derivWithin y (Icc v₀ v₁) v) ^ 2 - 1 - (ε * deriv φ v) ^ 2) /
        ((1 + (derivWithin y (Icc v₀ v₁) v + ε * deriv φ v) ^ 2) *
          (1 + (derivWithin y (Icc v₀ v₁) v - ε * deriv φ v) ^ 2) *
          (1 + (derivWithin y (Icc v₀ v₁) v) ^ 2))
    have hΨ_cont : ContinuousOn Ψ (Icc v₀ v₁) := by
      have hφ'_c : ContinuousOn (deriv φ) (Icc v₀ v₁) :=
        (contDiff_one_iff_deriv.mp hφ_cd).2.continuousOn
      refine ContinuousOn.div ?_ ?_ (fun _ _ ↦ by positivity)
      · exact (continuousOn_const.mul ((continuousOn_const.mul hφ'_c).pow 2)).mul
          (((continuousOn_const.mul (hy'_cont.pow 2)).sub continuousOn_const).sub
            ((continuousOn_const.mul hφ'_c).pow 2))
      · exact ((continuousOn_const.add ((hy'_cont.add (continuousOn_const.mul hφ'_c)).pow 2)).mul
          (continuousOn_const.add ((hy'_cont.sub (continuousOn_const.mul hφ'_c)).pow 2))).mul
          (continuousOn_const.add (hy'_cont.pow 2))
    have hΨ_ae : ∫ v in v₀..v₁,
        (potentialIntegrand (deriv (fun t ↦ y t + ε * φ t) v) +
          potentialIntegrand (deriv (fun t ↦ y t + (-ε) * φ t) v) -
          2 * potentialIntegrand (deriv y v)) = ∫ v in v₀..v₁, Ψ v := by
      refine intervalIntegral.integral_congr_ae_restrict ?_
      rw [uIoc_of_le hv.le, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      refine Filter.mem_of_superset
        (compl_mem_ae_iff.mpr ((Set.finite_singleton v₁).measure_zero volume)) fun v hne hm ↦ ?_
      have hIoo : v ∈ Ioo v₀ v₁ := ⟨hm.1, lt_of_le_of_ne hm.2 hne⟩
      have hdy := (hy_cd.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hIoo.1 hIoo.2)
      have hdy_eq : deriv y v = derivWithin y (Icc v₀ v₁) v :=
        (derivWithin_of_mem_nhds (Icc_mem_nhds hIoo.1 hIoo.2)).symm
      have hdφ := (hasDerivAt_smoothBump a b v).differentiableAt
      have hd1 := (hdy.hasDerivAt.fun_add (hdφ.hasDerivAt.const_mul ε)).deriv
      have hd2 := (hdy.hasDerivAt.fun_add (hdφ.hasDerivAt.const_mul (-ε))).deriv
      rw [hd1, hd2, hdy_eq, show derivWithin y (Icc v₀ v₁) v + -ε * deriv φ v =
        derivWithin y (Icc v₀ v₁) v - ε * deriv φ v by ring, potentialIntegrand_symm_second_diff]
    rw [hΨ_ae] at hsum_nonneg
    have hΨ_nonpos : ∀ v ∈ Icc v₀ v₁, Ψ v ≤ 0 := fun v _ ↦ by
      by_cases hv_ab : a ≤ v ∧ v ≤ b
      · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (by linarith [h3lt v hv_ab, sq_nonneg (ε * deriv φ v)])) (by positivity)
      · have hprod : (v - a) * (b - v) ≤ 0 := by
          rcases not_and_or.mp hv_ab with h | h <;> push Not at h <;> nlinarith
        have hd0 : deriv φ v = 0 := by
          rw [(hasDerivAt_smoothBump a b v).deriv, max_eq_left hprod]; ring
        simp [Ψ, hd0]
    let vm := (a + vstar) / 2
    have hvm_ab : vm ∈ Icc a b := ⟨by dsimp [vm, a]; linarith, by dsimp [vm, a, b]; linarith⟩
    have hdφ_ne : deriv φ vm ≠ 0 := by
      rw [(hasDerivAt_smoothBump a b vm).deriv,
        max_eq_right (by nlinarith [hvm_ab.1, hvm_ab.2] : 0 ≤ (vm - a) * (b - vm))]
      have : 0 < vm - a := by dsimp [vm, a]; linarith
      have : 0 < b - vm := by dsimp [vm, a, b]; linarith
      have : 0 < a + b - 2 * vm := by dsimp [vm, a, b]; linarith
      positivity
    have hΨ_neg : Ψ vm < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
        (by linarith [h3lt vm hvm_ab, sq_nonneg (ε * deriv φ vm)])) (by positivity)
    have hneg_int : 0 < ∫ v in v₀..v₁, (-Ψ v) :=
      intervalIntegral.integral_pos hv hΨ_cont.neg
        (fun v hm ↦ neg_nonneg.mpr (hΨ_nonpos v (Ioc_subset_Icc_self hm)))
        ⟨vm, ⟨by linarith [ha_gt, hvm_ab.1], by linarith [hb_lt, hvm_ab.2]⟩, neg_pos.mpr hΨ_neg⟩
    rw [intervalIntegral.integral_neg] at hneg_int; linarith
  have hs_closed : IsClosed {v ∈ Icc v₀ v₁ | 1 ≤ 3 * (derivWithin y (Icc v₀ v₁) v) ^ 2} :=
    (continuousOn_const.mul (hy'_cont.pow 2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici
  intro v hm
  have h1 : 1 ≤ 3 * (derivWithin y (Icc v₀ v₁) v) ^ 2 :=
    (hs_closed.closure_subset_iff.mpr (fun t ht ↦ ⟨Ioo_subset_Icc_self ht, hopen t ht⟩)
      (closure_Ioo hv.ne ▸ hm)).2
  rw [hy'_eq v hm, div_pow] at h1
  have hf2 := S.warping_sq_pos (hdom v hm)
  have := mul_le_mul_of_nonneg_right h1 hf2.le
  rwa [one_mul, mul_div_assoc', div_mul_cancel₀ _ hf2.ne'] at this

private lemma potentialIntegrand_cubic_remainder {k : ℝ} (hk : 3 * k ^ 2 = 1) (h : ℝ) :
    potentialIntegrand (k + h) - potentialIntegrand k - (-2 * k / (1 + k ^ 2) ^ 2) * h =
      9 * k * h ^ 3 / (8 * (1 + (k + h) ^ 2)) := by
  have h1 : 1 + (k + h) ^ 2 ≠ 0 := by positivity
  have h2 : 1 + k ^ 2 ≠ 0 := by positivity
  simp only [potentialIntegrand_apply]; field_simp [h1, h2]
  have hk2 : k ^ 2 = 1 / 3 := by linarith
  rw [show (k + h) ^ 2 = k ^ 2 + 2 * k * h + h ^ 2 by ring, hk2]
  ring_nf; rw [hk2]; ring

private lemma integral_cubic_bump_deriv_cube {v₀ v₁ : ℝ} (hv : v₀ < v₁) :
    let L := v₁ - v₀; let ζ : ℝ → ℝ := fun v ↦ ((v - v₀) / L) ^ 2 * (1 - (v - v₀) / L)
    (∫ v in v₀..v₁, deriv ζ v = 0) ∧ (∫ v in v₀..v₁, (deriv ζ v) ^ 3 = -2 / (35 * L ^ 2)) := by
  dsimp only; let L := v₁ - v₀; have hL : 0 < L := sub_pos.mpr hv
  let t : ℝ → ℝ := fun v ↦ (v - v₀) / L; let ζ : ℝ → ℝ := fun v ↦ (t v) ^ 2 * (1 - t v)
  have hdt : ∀ v, HasDerivAt t L⁻¹ v := fun v ↦
    (((hasDerivAt_id' v).sub_const v₀).div_const L).congr_deriv (inv_eq_one_div L).symm
  have hdζ : ∀ v, HasDerivAt ζ ((2 * t v - 3 * (t v) ^ 2) / L) v := fun v ↦
    (((hdt v).fun_pow 2).fun_mul
      ((hasDerivAt_const v (1 : ℝ)).fun_sub (hdt v))).congr_deriv
      (by push_cast; field_simp [hL.ne']; ring)
  have hdζ_eq : deriv ζ = fun v ↦ (2 * t v - 3 * (t v) ^ 2) / L := funext fun v ↦ (hdζ v).deriv
  have h1 : ∫ v in v₀..v₁, deriv ζ v = 0 := by
    have h1_fun : ∫ v in v₀..v₁, deriv ζ v = ∫ v in v₀..v₁, (2 * t v - 3 * (t v) ^ 2) / L := by
      simp_rw [hdζ_eq]
    rw [h1_fun, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hdζ v)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp [ζ, t]; simp [L, div_self hL.ne']
  let F : ℝ → ℝ := fun v ↦
    L⁻¹ ^ 2 * (2 * (t v) ^ 4 - (36 / 5 : ℝ) * (t v) ^ 5 + 9 * (t v) ^ 6 - (27 / 7 : ℝ) * (t v) ^ 7)
  have hdF : ∀ v, HasDerivAt F ((deriv ζ v) ^ 3) v := fun v ↦
    ((((((hdt v).pow 4).const_mul 2).fun_sub (((hdt v).pow 5).const_mul (36 / 5 : ℝ))).fun_add
      (((hdt v).pow 6).const_mul 9)).fun_sub (((hdt v).pow 7).const_mul (27 / 7 : ℝ))
        |>.const_mul (L⁻¹ ^ 2)).congr_deriv (by rw [hdζ_eq]; push_cast; field_simp [hL.ne']; ring)
  have h3 : ∫ v in v₀..v₁, (deriv ζ v) ^ 3 = -2 / (35 * L ^ 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hdF v)
      (by rw [hdζ_eq]; exact Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp [F]; rw [show t v₁ = 1 from div_self hL.ne', show t v₀ = 0 by simp [t]]
    field_simp [hL.ne']; ring
  exact ⟨h1, h3⟩

/-- **Proposition 3.9 (`\label{pr37}`, strict Legendre condition for graph extremals).**
If a smooth graph extremal `u` on `[v₀, v₁]` is a weak local minimizer of `S.resistance` on
`[v₀, v₁]`, then `f(u(v))^2 < 3 u'(v)^2` holds at every `v ∈ [v₀, v₁]`. -/
theorem legendre_pos_of_isGraphExtremal_of_isWeakLocalMin {u : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hext : S.IsGraphExtremal u v₀ v₁) (hmin : S.IsWeakLocalMinOn u v₀ v₁) :
    ∀ v ∈ Icc v₀ v₁, (S.warping (u v)) ^ 2 < 3 * (derivWithin u (Icc v₀ v₁) v) ^ 2 := by
  obtain ⟨hv, hcd2, hdom, k, hk⟩ := S.isGraphExtremal_iff_const_slope.mp hext
  have hcd1 : ContDiffOn ℝ 1 u (Icc v₀ v₁) := hcd2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have h3k2_ge : 1 ≤ 3 * k ^ 2 := by
    have h0 := S.legendre_nonneg_of_isWeakLocalMin hv hcd1 hdom hmin v₀ ⟨le_rfl, hv.le⟩
    rw [hk v₀ ⟨le_rfl, hv.le⟩, mul_pow] at h0
    nlinarith [S.warping_sq_pos (hdom v₀ ⟨le_rfl, hv.le⟩)]
  have h3k2_gt : 1 < 3 * k ^ 2 := by
    rcases h3k2_ge.eq_or_lt with h3k2_eq | hgt
    · exfalso; have hk_sq : 3 * k ^ 2 = 1 := h3k2_eq.symm
      have hk_ne : k ≠ 0 := fun h0 ↦ by rw [h0] at hk_sq; norm_num at hk_sq
      let u₀ := u v₀; have hu₀ : u₀ ∈ S.radialDomain := hdom v₀ ⟨le_rfl, hv.le⟩
      let y := S.radialPotential u₀ ∘ u; have hs_u := uniqueDiffOn_Icc hv
      have hy_cd : ContDiffOn ℝ 1 y (Icc v₀ v₁) :=
        ((S.contDiffOn_radialPotential hu₀).of_le (by simp)).comp hcd1 hdom
      have hy_deriv : ∀ v ∈ Icc v₀ v₁, derivWithin y (Icc v₀ v₁) v = k := fun v hm ↦ by
        have hd := ((S.hasDerivAt_radialPotential hu₀ (hdom v hm)).comp_hasDerivWithinAt v
          (hcd1.differentiableOn one_ne_zero v hm).hasDerivWithinAt).derivWithin (hs_u v hm)
        rw [hk v hm] at hd
        simpa only [y] using hd.trans (by field_simp [S.warping_ne_zero (hdom v hm)])
      obtain ⟨η, hη, hpot⟩ := S.exists_potential_weakLocalMin hv hcd1 hdom hmin
      let L := v₁ - v₀; have hL : 0 < L := sub_pos.mpr hv
      let ζ : ℝ → ℝ := fun v ↦ ((v - v₀) / L) ^ 2 * (1 - (v - v₀) / L)
      have hζ_cd : ContDiff ℝ 1 ζ := by dsimp [ζ]; fun_prop
      have hcont_dζ : Continuous (deriv ζ) := (contDiff_one_iff_deriv.mp hζ_cd).2
      obtain ⟨v1, _, hM1⟩ := isCompact_Icc.exists_isMaxOn ⟨v₀, left_mem_Icc.mpr hv.le⟩
        hζ_cd.continuous.abs.continuousOn
      obtain ⟨v2, _, hM2⟩ := isCompact_Icc.exists_isMaxOn ⟨v₀, left_mem_Icc.mpr hv.le⟩
        hcont_dζ.abs.continuousOn
      let M := max |ζ v1| |deriv ζ v2| + 1; have hM : 0 < M := by positivity
      let c0 := 1 / (70 * L ^ 3 * M ^ 3)
      let ε0 := min (η / (2 * M)) (min (1 / M) (c0 / (M * (2 * |k| + 1))))
      have hε0 : 0 < ε0 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
      let ε := if 0 < k then ε0 else -ε0
      have hε_abs : |ε| = ε0 := by dsimp [ε]; split_ifs <;> simp [abs_of_pos hε0]
      have hkε3_pos : 0 < k * ε ^ 3 := by
        dsimp [ε]; split_ifs with hkpos
        · positivity
        · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt hkpos) hk_ne)
            (by nlinarith [sq_pos_of_pos hε0])
      let z : ℝ → ℝ := fun v ↦ y v + ε * ζ v
      have hz_cd : ContDiffOn ℝ 1 z (Icc v₀ v₁) := hy_cd.add (contDiffOn_const.mul hζ_cd.contDiffOn)
      have hle_res : ∫ v in v₀..v₁, potentialIntegrand (deriv y v) ≤
          ∫ v in v₀..v₁, potentialIntegrand (deriv z v) := by
        refine hpot z hz_cd
          (by dsimp only [z, ζ, y, u₀]; simp)
          (by dsimp only [z, ζ, y, u₀]; simp [L, div_self hL.ne'])
          (fun v hm ↦ ?_) (fun v hm ↦ ?_)
        · rw [show z v - y v = ε * ζ v by dsimp [z]; ring, abs_mul, hε_abs]
          have hle : |ζ v| ≤ M := (hM1 hm).trans (by linarith [le_max_left |ζ v1| |deriv ζ v2|])
          calc ε0 * |ζ v| ≤ (η / (2 * M)) * M :=
                mul_le_mul (min_le_left _ _) hle (abs_nonneg _) (by positivity)
            _ = η / 2 := by field_simp [hM.ne']
            _ < η := half_lt_self hη
        · have hdz : derivWithin z (Icc v₀ v₁) v = derivWithin y (Icc v₀ v₁) v + ε * deriv ζ v :=
            ((hy_cd.differentiableOn one_ne_zero v hm).hasDerivWithinAt.fun_add
              (((hζ_cd.differentiable one_ne_zero v).hasDerivAt.const_mul ε).hasDerivWithinAt)
                ).derivWithin (hs_u v hm)
          rw [hdz, add_sub_cancel_left, abs_mul, hε_abs]
          have hle : |deriv ζ v| ≤ M :=
            (hM2 hm).trans (by linarith [le_max_right |ζ v1| |deriv ζ v2|])
          calc ε0 * |deriv ζ v| ≤ (η / (2 * M)) * M :=
                mul_le_mul (min_le_left _ _) hle (abs_nonneg _) (by positivity)
            _ = η / 2 := by field_simp [hM.ne']
            _ < η := half_lt_self hη
      have hu_res : ∫ v in v₀..v₁, potentialIntegrand (deriv y v) = L * potentialIntegrand k := by
        have : S.resistance u v₀ v₁ = ∫ v in v₀..v₁, potentialIntegrand (deriv y v) := by
          simpa only [potentialIntegrand_apply] using S.resistance_eq_potential_integral hv.le
            (TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hv.le])) hu₀ hdom
        rw [← this, S.resistance_of_const_slope hv.le hcd1 hdom hk, potentialIntegrand_apply,
          mul_one_div]
      obtain ⟨hintζ1, hintζ3⟩ := integral_cubic_bump_deriv_cube hv
      have hdiff_eq : (∫ v in v₀..v₁, potentialIntegrand (deriv z v)) -
          (∫ v in v₀..v₁, potentialIntegrand (deriv y v)) =
          (9 * k * ε ^ 3 / 8) *
            ∫ v in v₀..v₁, (deriv ζ v) ^ 3 / (1 + (k + ε * deriv ζ v) ^ 2) := by
        have hint_z := intervalIntegrable_potentialIntegrand_deriv_of_contDiffOn hv hz_cd
        have hint_lin : IntervalIntegrable
            (fun v ↦ potentialIntegrand k + (-2 * k / (1 + k ^ 2) ^ 2) * (ε * deriv ζ v))
            volume v₀ v₁ :=
          intervalIntegrable_const.add
            (((hcont_dζ.intervalIntegrable v₀ v₁).const_mul ε).const_mul _)
        have hlin_val : ∫ v in v₀..v₁,
            (potentialIntegrand k + (-2 * k / (1 + k ^ 2) ^ 2) * (ε * deriv ζ v)) =
            ∫ v in v₀..v₁, potentialIntegrand (deriv y v) := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
              (((hcont_dζ.intervalIntegrable v₀ v₁).const_mul ε).const_mul _),
            intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, hintζ1, mul_zero, mul_zero, add_zero, hu_res]
        rw [← hlin_val, ← intervalIntegral.integral_sub hint_z hint_lin,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae_restrict ?_
        rw [uIoc_of_le hv.le, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        refine Filter.mem_of_superset
          (compl_mem_ae_iff.mpr ((Set.finite_singleton v₁).measure_zero volume)) fun v hne hm ↦ ?_
        have hIoo : v ∈ Ioo v₀ v₁ := ⟨hm.1, lt_of_le_of_ne hm.2 hne⟩
        have hdy := (hy_cd.differentiableOn one_ne_zero).differentiableAt
          (Icc_mem_nhds hIoo.1 hIoo.2)
        have hdz_eq : deriv z v = k + ε * deriv ζ v := by
          have hd := (hdy.hasDerivAt.fun_add
            ((hζ_cd.differentiable one_ne_zero v).hasDerivAt.const_mul ε)).deriv
          change deriv z v = deriv y v + ε * deriv ζ v at hd
          rw [hd, ← derivWithin_of_mem_nhds (Icc_mem_nhds hIoo.1 hIoo.2),
            hy_deriv v (Ioo_subset_Icc_self hIoo)]
        rw [hdz_eq, sub_add_eq_sub_sub, potentialIntegrand_cubic_remainder hk_sq]
        have hden : 1 + (k + ε * deriv ζ v) ^ 2 ≠ 0 := by positivity
        field_simp [hden]
      have hint_neg : ∫ v in v₀..v₁, (deriv ζ v) ^ 3 / (1 + (k + ε * deriv ζ v) ^ 2) < 0 := by
        have hpoint : ∀ v ∈ Icc v₀ v₁,
            (deriv ζ v) ^ 3 / (1 + (k + ε * deriv ζ v) ^ 2) ≤
              (3 / 4 : ℝ) * (deriv ζ v) ^ 3 + M ^ 3 * c0 := fun v hm ↦ by
          have hdM : |deriv ζ v| ≤ M :=
            (hM2 hm).trans (by linarith [le_max_right |ζ v1| |deriv ζ v2|])
          have hbh : |ε * deriv ζ v| ≤ 1 := by
            rw [abs_mul, hε_abs]
            calc ε0 * |deriv ζ v| ≤ (1 / M) * M :=
                  mul_le_mul ((min_le_right _ _).trans (min_le_left _ _)) hdM (abs_nonneg _)
                    (by positivity)
              _ = 1 := div_mul_cancel₀ 1 hM.ne'
          have hdiff_den : |1 / (1 + (k + ε * deriv ζ v) ^ 2) - 3 / 4| ≤ c0 := by
            have hden : 0 < 1 + (k + ε * deriv ζ v) ^ 2 := by positivity
            have hid : 1 / (1 + (k + ε * deriv ζ v) ^ 2) - 3 / 4 =
                -(3 * (ε * deriv ζ v) * (2 * k + ε * deriv ζ v)) /
                  (4 * (1 + (k + ε * deriv ζ v) ^ 2)) := by
              field_simp [hden.ne']; linear_combination -hk_sq
            rw [hid, abs_div, abs_neg,
              abs_of_pos (by positivity : 0 < 4 * (1 + (k + ε * deriv ζ v) ^ 2))]
            have h4 : 4 ≤ 4 * (1 + (k + ε * deriv ζ v) ^ 2) := by
              nlinarith [sq_nonneg (k + ε * deriv ζ v)]
            have h2k : |2 * k + ε * deriv ζ v| ≤ 2 * |k| + 1 := by
              calc |2 * k + ε * deriv ζ v| ≤ |2 * k| + |ε * deriv ζ v| := abs_add_le _ _
                _ = 2 * |k| + |ε * deriv ζ v| := by rw [abs_mul, abs_of_pos two_pos]
                _ ≤ 2 * |k| + 1 := by linarith
            have hnum : |3 * (ε * deriv ζ v) * (2 * k + ε * deriv ζ v)| ≤
                3 * (ε0 * M) * (2 * |k| + 1) := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul, hε_abs]
              exact mul_le_mul (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hdM hε0.le) (by norm_num))
                h2k (abs_nonneg _) (by positivity)
            have hε0_mul : ε0 * M * (2 * |k| + 1) ≤ c0 := by
              have hpos : 0 < M * (2 * |k| + 1) := by positivity
              calc ε0 * M * (2 * |k| + 1) = ε0 * (M * (2 * |k| + 1)) := by ring
                _ ≤ (c0 / (M * (2 * |k| + 1))) * (M * (2 * |k| + 1)) :=
                    mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hpos.le
                _ = c0 := div_mul_cancel₀ _ hpos.ne'
            calc |3 * (ε * deriv ζ v) * (2 * k + ε * deriv ζ v)| /
                  (4 * (1 + (k + ε * deriv ζ v) ^ 2))
                ≤ 3 * (ε0 * M) * (2 * |k| + 1) / 4 :=
                  div_le_div₀ (by positivity) hnum (by norm_num) h4
              _ ≤ 3 * c0 / 4 := by linarith
              _ ≤ c0 := by linarith [show 0 < c0 by positivity]
          have hmul : |(deriv ζ v) ^ 3 * (1 / (1 + (k + ε * deriv ζ v) ^ 2) - 3 / 4)| ≤
              M ^ 3 * c0 := by
            rw [abs_mul, abs_pow]
            exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hdM 3) hdiff_den (abs_nonneg _)
              (by positivity)
          have hle' := (abs_le.mp hmul).2
          have : (deriv ζ v) ^ 3 / (1 + (k + ε * deriv ζ v) ^ 2) =
              (3 / 4 : ℝ) * (deriv ζ v) ^ 3 +
                (deriv ζ v) ^ 3 * (1 / (1 + (k + ε * deriv ζ v) ^ 2) - 3 / 4) := by ring
          linarith
        have hint_cube : IntervalIntegrable (fun v ↦ (deriv ζ v) ^ 3) volume v₀ v₁ :=
          Continuous.intervalIntegrable (by fun_prop) v₀ v₁
        have hintL : IntervalIntegrable
            (fun v ↦ (deriv ζ v) ^ 3 / (1 + (k + ε * deriv ζ v) ^ 2)) volume v₀ v₁ :=
          Continuous.intervalIntegrable ((hcont_dζ.pow 3).div
            (continuous_const.add ((continuous_const.add (continuous_const.mul hcont_dζ)).pow 2))
            fun v ↦ (by positivity : (0 : ℝ) < 1 + (k + ε * deriv ζ v) ^ 2).ne') v₀ v₁
        have hmono := intervalIntegral.integral_mono_on hv.le hintL
          ((hint_cube.const_mul (3 / 4 : ℝ)).add intervalIntegrable_const) hpoint
        rw [intervalIntegral.integral_add (hint_cube.const_mul (3 / 4 : ℝ))
            intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
          hintζ3] at hmono
        have hval : (3 / 4 : ℝ) * (-2 / (35 * L ^ 2)) + L * (M ^ 3 * c0) < 0 := by
          have hsimp : L * (M ^ 3 * c0) = 1 / (70 * L ^ 2) := by
            dsimp [c0]; field_simp [hL.ne', hM.ne']
          rw [hsimp, show (3 / 4 : ℝ) * (-2 / (35 * L ^ 2)) + 1 / (70 * L ^ 2) =
            -2 / (70 * L ^ 2) by field_simp [hL.ne']; ring]
          exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
        exact hmono.trans_lt hval
      have hneg_diff : (∫ v in v₀..v₁, potentialIntegrand (deriv z v)) -
          (∫ v in v₀..v₁, potentialIntegrand (deriv y v)) < 0 :=
        hdiff_eq ▸ mul_neg_of_pos_of_neg (by linarith) hint_neg
      linarith
    · exact hgt
  intro v hm; rw [hk v hm, mul_pow]; nlinarith [S.warping_sq_pos (hdom v hm)]

end LegendreCondition

end GeodesicSurface

end Papers.arxiv_2605_27029
