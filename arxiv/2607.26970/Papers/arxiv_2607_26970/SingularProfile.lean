module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Tian Wu, "A singular profile for the
   relativistic heat cost and the special Lagrangian curvature equation", arXiv:2607.26970,
   https://arxiv.org/abs/2607.26970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26970.RadialReduction
public import Papers.arxiv_2607_26970.RadialVerification
public import Papers.arxiv_2607_26970.SingularAndPerturbedODE

/-!
# Singular Profile, Aleksandrov Solution, and Sharp Regularity

This module constructs the singular ball radius $\eta > 0$ and the radial singular profile
$u(x', t) = \sqrt{r(t)^2 - |x'|^2}$ on $B_\eta(0) \subset \mathbb{R}^n$ ($n \ge 2$), verifies its
geometric transport bounds, proves that $u$ is a $c$-convex Aleksandrov generalized solution of the
relativistic optimal transport equation, and establishes its exact $C^{1,\frac{1}{2n-1}}$
regularity under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_26970.exists_singularRadius`,
  `Papers.arxiv_2607_26970.singularRadius`: choice of radius
  $\eta \in (0, \min(T, a/8))$ ensuring $a |s(t)| / \sqrt{1 + s(t)^2} \le a/4$ on $[-\eta, \eta]$.
* `Papers.arxiv_2607_26970.singularProfile`,
  `Papers.arxiv_2607_26970.singularProfile_pos_on_ball`,
  `Papers.arxiv_2607_26970.abs_sub_singularMapB_le`,
  `Papers.arxiv_2607_26970.norm_spatialPart_sub_smul_le_sqrt_singular`: positivity and transport
  separation bounds on $B_\eta(0)$.
* `Papers.arxiv_2607_26970.isCConvexOn_singularProfile`,
  `Papers.arxiv_2607_26970.isGeneralizedSolution_singularProfile`: $c$-convexity and Aleksandrov
  generalized solution property $\mu_u = \lambda \, dx$ on $B_\eta(0)$.
* `Papers.arxiv_2607_26970.isC1HolderOn_singularProfile`,
  `Papers.arxiv_2607_26970.not_isC1HolderOn_singularProfile`,
  `Papers.arxiv_2607_26970.exists_generalizedSolution_singular_exact_holder`,
  `Papers.arxiv_2607_26970.exists_generalizedSolution_unit_exact_holder`: sharp
  $C^{1,\frac{1}{2n-1}}$ regularity and Theorem A.

## Source correspondence

* Section 3.3: `exists_singularRadius`,
  `singularRadius`, `singularProfile`, `singularProfile_pos_on_ball`,
  `abs_sub_singularMapB_le`, `norm_spatialPart_sub_smul_le_sqrt_singular`.
* Section 3.4: `isCConvexOn_singularProfile`,
  `isGeneralizedSolution_singularProfile`, `isC1HolderOn_singularProfile`,
  `not_isC1HolderOn_singularProfile`.
* Section 1: `exists_generalizedSolution_singular_exact_holder`,
  `exists_generalizedSolution_unit_exact_holder`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology NNReal ENNReal

namespace Papers.arxiv_2607_26970

/-! ### Singular Ball Radius (`lem:radius`, `eq:R-cond`) -/

/-- Existence of a small radius $\eta \in (0, \min(T, a/8))$ on which the inverse slope satisfies
$a |s(t)| / \sqrt{1 + s(t)^2} \le a/4$. -/
theorem exists_singularRadius {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    ∃ η ∈ Set.Ioo 0 (min (odeTimeBound n a lam) (a / 8)),
      ∀ t ∈ Set.Icc (-η) η,
        a * |odePhaseInv n a lam t| / √(1 + odePhaseInv n a lam t ^ 2) ≤ a / 4 := by
  have hT_pos : 0 < odeTimeBound n a lam := odeTimeBound_pos hn ha hlam
  have hB_pos : 0 < min (odeTimeBound n a lam) (a / 8) := lt_min hT_pos (by positivity)
  have hcont0 : ContinuousAt (odePhaseInv n a lam) 0 :=
    (continuous_odePhaseInv hn ha hlam).continuousAt
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont0 (1 / 4) (by norm_num)
  let η : ℝ := min (min (odeTimeBound n a lam) (a / 8) / 2) (δ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hB_pos) (half_pos hδ_pos)
  have hη_lt_B : η < min (odeTimeBound n a lam) (a / 8) :=
    (min_le_left _ _).trans_lt (half_lt_self hB_pos)
  have hη_lt_δ : η < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  refine ⟨η, ⟨hη_pos, hη_lt_B⟩, fun t ht ↦ ?_⟩
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans_lt hη_lt_δ
  have hs_lt : |odePhaseInv n a lam t| < 1 / 4 := by
    simpa [Real.dist_eq, odePhaseInv_zero hn ha hlam] using hδ_ball ht_ball
  have hq_ge : 1 ≤ √(1 + odePhaseInv n a lam t ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg (odePhaseInv n a lam t)])
  calc
    a * |odePhaseInv n a lam t| / √(1 + odePhaseInv n a lam t ^ 2)
        ≤ a * |odePhaseInv n a lam t| / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hq_ge
    _ = a * |odePhaseInv n a lam t| := div_one _
    _ ≤ a * (1 / 4) := mul_le_mul_of_nonneg_left hs_lt.le ha.le
    _ = a / 4 := by ring

/-- Choice of singular ball radius $\eta \in (0, \min(T, a/8))$ when $n \ge 2$ and $a, \lambda > 0$
(and $0$ otherwise). -/
def singularRadius (n : ℕ) (a lam : ℝ) : ℝ := by
  classical
  exact if h : 2 ≤ n ∧ 0 < a ∧ 0 < lam then
    Classical.choose (exists_singularRadius h.1 h.2.1 h.2.2)
  else
    0

private theorem singularRadius_spec {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    singularRadius n a lam ∈ Set.Ioo 0 (min (odeTimeBound n a lam) (a / 8)) ∧
      ∀ t ∈ Set.Icc (-singularRadius n a lam) (singularRadius n a lam),
        a * |odePhaseInv n a lam t| / √(1 + odePhaseInv n a lam t ^ 2) ≤ a / 4 := by
  have h : 2 ≤ n ∧ 0 < a ∧ 0 < lam := ⟨hn, ha, hlam⟩
  have heq : singularRadius n a lam = Classical.choose (exists_singularRadius hn ha hlam) := by
    simp [singularRadius, h]
  rw [heq]
  exact Classical.choose_spec (exists_singularRadius hn ha hlam)

/-- Positivity of `singularRadius n a lam` for `2 ≤ n`, `0 < a`, and `0 < lam`. -/
theorem singularRadius_pos {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam) :
    0 < singularRadius n a lam :=
  (singularRadius_spec hn ha hlam).1.1

/-- Strict upper bound `singularRadius n a lam < odeTimeBound n a lam`. -/
theorem singularRadius_lt_odeTimeBound {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlam : 0 < lam) :
    singularRadius n a lam < odeTimeBound n a lam :=
  lt_of_lt_of_le (singularRadius_spec hn ha hlam).1.2 (min_le_left _ _)

/-- Strict upper bound `singularRadius n a lam < a / 8`. -/
theorem singularRadius_lt_eighth_a {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlam : 0 < lam) :
    singularRadius n a lam < a / 8 :=
  lt_of_lt_of_le (singularRadius_spec hn ha hlam).1.2 (min_le_right _ _)

/-- Slope bound `a * |odePhaseInv n a lam t| / √(1 + odePhaseInv n a lam t ^ 2) ≤ a / 4` on
`[-singularRadius n a lam, singularRadius n a lam]`. -/
theorem singularRadius_slope_bound {n : ℕ} {a lam t : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam)
    (ht : t ∈ Set.Icc (-singularRadius n a lam) (singularRadius n a lam)) :
    a * |odePhaseInv n a lam t| / √(1 + odePhaseInv n a lam t ^ 2) ≤ a / 4 :=
  (singularRadius_spec hn ha hlam).2 t ht

private theorem singularRadius_Ioo_subset_Ioo_timeBound {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n)
    (ha : 0 < a) (hlam : 0 < lam) :
    Set.Ioo (-singularRadius n a lam) (singularRadius n a lam) ⊆
      Set.Ioo (-odeTimeBound n a lam) (odeTimeBound n a lam) := by
  have hlt := singularRadius_lt_odeTimeBound hn ha hlam
  exact Set.Ioo_subset_Ioo (by linarith) hlt.le

private theorem singularRadius_Icc_subset_Ioo_timeBound {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n)
    (ha : 0 < a) (hlam : 0 < lam) :
    Set.Icc (-singularRadius n a lam) (singularRadius n a lam) ⊆
      Set.Ioo (-odeTimeBound n a lam) (odeTimeBound n a lam) := by
  have hlt := singularRadius_lt_odeTimeBound hn ha hlam
  exact Set.Icc_subset_Ioo (by linarith) hlt

private theorem singularMeridian_slope_bound_Ioo {n : ℕ} {a lam t : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlam : 0 < lam)
    (ht : t ∈ Set.Ioo (-singularRadius n a lam) (singularRadius n a lam)) :
    a * |deriv (singularMeridian n a lam) t| / √(1 + deriv (singularMeridian n a lam) t ^ 2) ≤
      a / 4 := by
  have ht_T := singularRadius_Ioo_subset_Ioo_timeBound hn ha hlam ht
  rw [deriv_singularMeridian hn ha hlam ht_T]
  exact singularRadius_slope_bound hn ha hlam (Set.Ioo_subset_Icc_self ht)

/-! ### Singular Profile and Geometric Ball Bounds (`lem:radius(i)-(iii)`) -/

/-- Singular radial profile $u(x', t) = \sqrt{r(t)^2 - |x'|^2}$ generated by
`singularMeridian n a lam`. -/
def singularProfile (n : ℕ) (a lam : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  radialProfile (singularMeridian n a lam)

theorem singularProfile_def (n : ℕ) (a lam : ℝ) :
    singularProfile n a lam = radialProfile (singularMeridian n a lam) := by
  rfl

@[simp]
theorem singularProfile_apply (n : ℕ) (a lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    singularProfile n a lam x = radialProfile (singularMeridian n a lam) x := by
  rfl

/-- Item (i) of `lem:radius`: strict positivity $u(x) > 0$ on $B_\eta(0)$. -/
theorem singularProfile_pos_on_ball {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (singularRadius n a lam)) :
    0 < singularProfile n a lam x := by
  have hη_lt_a : singularRadius n a lam < a := by
    linarith [singularRadius_lt_eighth_a hn ha hlam]
  exact radialProfile_pos_of_mem_ball hη_lt_a
    (fun t ht ↦ le_singularMeridian hn ha hlam
      (singularRadius_Ioo_subset_Ioo_timeBound hn ha hlam ht))
    hx

/-- Item (ii) of `lem:radius`: axial shift bound $|t - B(t_0)| \le a / 2$ for
$t, t_0 \in (-\eta, \eta)$. -/
theorem abs_sub_singularMapB_le {n : ℕ} {a lam t t₀ : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hlam : 0 < lam)
    (ht : t ∈ Set.Ioo (-singularRadius n a lam) (singularRadius n a lam))
    (ht₀ : t₀ ∈ Set.Ioo (-singularRadius n a lam) (singularRadius n a lam)) :
    |t - singularMapB n a lam t₀| ≤ a / 2 := by
  rw [singularMapB_def, meridianMapB_def, ← radialShiftProfile_def]
  exact abs_sub_radialShiftProfile_le (singularRadius_lt_eighth_a hn ha hlam).le
    (fun τ hτ ↦ singularMeridian_slope_bound_Ioo hn ha hlam hτ) ht ht₀

/-- Item (iii) of `lem:radius`: spatial distance domination
$|x' - A(t_0)x_0'| \le \sqrt{a^2 - (t - B(t_0))^2}$ for $x, x_0 \in B_\eta(0)$. -/
theorem norm_spatialPart_sub_smul_le_sqrt_singular {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlam : 0 < lam) {x x₀ : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (singularRadius n a lam))
    (hx₀ : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (singularRadius n a lam)) :
    ‖spatialPart x - singularFactorA n a lam (timeCoord x₀) • spatialPart x₀‖ ≤
      √(a ^ 2 - (timeCoord x - singularMapB n a lam (timeCoord x₀)) ^ 2) := by
  rw [singularFactorA_def, meridianFactorA_def, ← radialFactorProfile_def,
    singularMapB_def, meridianMapB_def, ← radialShiftProfile_def]
  exact norm_spatialPart_sub_smul_le_sqrt ha (singularRadius_lt_eighth_a hn ha hlam).le
    (fun t ht ↦ le_singularMeridian hn ha hlam
      (singularRadius_Ioo_subset_Ioo_timeBound hn ha hlam ht))
    (fun t ht ↦ singularMeridian_slope_bound_Ioo hn ha hlam ht) hx hx₀

/-! ### Aleksandrov Generalized Solution (`lem:gs`) -/

/-- $c$-convexity of `singularProfile n a lam` on $B_\eta(0)$. -/
theorem isCConvexOn_singularProfile {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlam : 0 < lam) :
    IsCConvexOn a (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (singularRadius n a lam))
      (singularProfile n a lam) := by
  have hsub := singularRadius_Ioo_subset_Ioo_timeBound hn ha hlam
  have hmono : StrictMonoOn (deriv (singularMeridian n a lam))
      (Set.Ioo (-singularRadius n a lam) (singularRadius n a lam)) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    rw [deriv_singularMeridian hn ha hlam (hsub ht₁),
      deriv_singularMeridian hn ha hlam (hsub ht₂)]
    exact strictMonoOn_odePhaseInv hn ha hlam (hsub ht₁) (hsub ht₂) hlt
  exact isCConvexOn_radialProfile (by omega) ha (singularRadius_lt_eighth_a hn ha hlam).le
    ((contDiffOn_singularMeridian hn ha hlam).mono hsub) hmono
    (fun t ht ↦ le_singularMeridian hn ha hlam (hsub ht))
    (fun t ht ↦ singularMeridian_slope_bound_Ioo hn ha hlam ht)

/-- Lemma `lem:gs`: `singularProfile n a lam` is an Aleksandrov generalized solution of the
relativistic optimal transport equation on $B_\eta(0)$. -/
theorem isGeneralizedSolution_singularProfile {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlam : 0 < lam) :
    IsGeneralizedSolution a lam
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (singularRadius n a lam))
      (singularProfile n a lam) := by
  set η := singularRadius n a lam
  set T := odeTimeBound n a lam
  set δ := odeDelta n a lam
  have hη_pos : 0 < η := singularRadius_pos hn ha hlam
  have hη_lt_T : η < T := singularRadius_lt_odeTimeBound hn ha hlam
  have hη_lt_a : η < a := by linarith [singularRadius_lt_eighth_a hn ha hlam]
  have hδ_pos : 0 < δ := odeDelta_pos hn ha hlam
  have hsol := isODESystemSolution_odeTime_odeRadius hn ha hlam
  have hsub_T : Set.Ioo (-η) η ⊆ Set.Ioo (-T) T :=
    singularRadius_Ioo_subset_Ioo_timeBound hn ha hlam
  have hconv : IsCConvexOn a (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η)
      (singularProfile n a lam) :=
    isCConvexOn_singularProfile hn ha hlam
  have hdiff_u : DifferentiableOn ℝ (singularProfile n a lam)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η) :=
    (contDiffOn_radialProfile_ball ((contDiffOn_singularMeridian hn ha hlam).mono hsub_T)
      fun t ht ↦ hη_lt_a.le.trans (le_singularMeridian hn ha hlam (hsub_T ht))).differentiableOn
      one_ne_zero
  rw [isGeneralizedSolution_def]
  refine ⟨hconv, fun E hE_sub hE_meas ↦ ?_⟩
  rw [mongeAmpereMeasure_eq_volume_image_cNormalMap ha Metric.isOpen_ball hconv hdiff_u hE_sub]
  set s_min : ℝ := odePhaseInv n a lam (-η)
  set s_max : ℝ := odePhaseInv n a lam η
  have hmη_T : -η ∈ Set.Ioo (-T) T := ⟨by linarith, by linarith⟩
  have hpη_T : η ∈ Set.Ioo (-T) T := ⟨by linarith, hη_lt_T⟩
  have hs_min_half : s_min ∈ Set.Ioo (-δ / 2) (δ / 2) := odePhaseInv_mem_Ioo hn ha hlam hmη_T
  have hs_max_half : s_max ∈ Set.Ioo (-δ / 2) (δ / 2) := odePhaseInv_mem_Ioo hn ha hlam hpη_T
  have hJ_sub_half : Set.Ioo s_min s_max ⊆ Set.Ioo (-δ / 2) (δ / 2) := fun s hs ↦
    ⟨lt_trans hs_min_half.1 hs.1, lt_trans hs.2 hs_max_half.2⟩
  have hJ_sub_δ : Set.Ioo s_min s_max ⊆ Set.Ioo (-δ) δ := fun s hs ↦
    ⟨by linarith [(hJ_sub_half hs).1], by linarith [(hJ_sub_half hs).2]⟩
  have hτ_smin : odeTime n a lam s_min = -η :=
    odeTime_odePhaseInv hn ha hlam (Set.Ioo_subset_Icc_self hmη_T)
  have hτ_smax : odeTime n a lam s_max = η :=
    odeTime_odePhaseInv hn ha hlam (Set.Ioo_subset_Icc_self hpη_T)
  have hτ_mono : StrictMonoOn (odeTime n a lam) (Set.Ioo s_min s_max) :=
    (strictMonoOn_odeTime hn ha hlam).mono hJ_sub_δ
  have hτ_img : odeTime n a lam '' Set.Ioo s_min s_max = Set.Ioo (-η) η := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
      have hs_δ : s ∈ Set.Ioo (-δ) δ := hJ_sub_δ ⟨hs1, hs2⟩
      have hsmin_δ : s_min ∈ Set.Ioo (-δ) δ :=
        ⟨by linarith [hs_min_half.1], by linarith [hs_min_half.2]⟩
      have hsmax_δ : s_max ∈ Set.Ioo (-δ) δ :=
        ⟨by linarith [hs_max_half.1], by linarith [hs_max_half.2]⟩
      refine ⟨?_, ?_⟩
      · simpa [hτ_smin] using strictMonoOn_odeTime hn ha hlam hsmin_δ hs_δ hs1
      · simpa [hτ_smax] using strictMonoOn_odeTime hn ha hlam hs_δ hsmax_δ hs2
    · rintro ⟨ht1, ht2⟩
      have ht_T : t ∈ Set.Ioo (-T) T := ⟨by linarith, by linarith⟩
      refine ⟨odePhaseInv n a lam t, ⟨?_, ?_⟩,
        odeTime_odePhaseInv hn ha hlam (Set.Ioo_subset_Icc_self ht_T)⟩
      · exact strictMonoOn_odePhaseInv hn ha hlam hmη_T ht_T ht1
      · exact strictMonoOn_odePhaseInv hn ha hlam ht_T hpη_T ht2
  have h𝒜_cont : ContinuousOn (odeScriptA n a lam) (Set.Ioo s_min s_max) := by
    have hcont_δ : ContinuousOn (odeScriptA n a lam) (Set.Ioo (-δ) δ) := by
      have hnum : ContinuousOn (fun _ : ℝ ↦ a) (Set.Ioo (-δ) δ) := continuousOn_const
      have hsq : ContinuousOn (fun s : ℝ ↦ √(1 + s ^ 2)) (Set.Ioo (-δ) δ) :=
        ((continuous_const.add (continuous_pow 2)).sqrt).continuousOn
      have hden : ContinuousOn (fun s : ℝ ↦ odeRadius n a lam s * √(1 + s ^ 2)) (Set.Ioo (-δ) δ) :=
        hsol.contDiffOn_R.continuousOn.mul hsq
      have hdiv : ContinuousOn (fun s : ℝ ↦ a / (odeRadius n a lam s * √(1 + s ^ 2)))
          (Set.Ioo (-δ) δ) :=
        hnum.div hden fun s hs ↦
          mul_ne_zero (hsol.R_pos s hs).ne' (Real.sqrt_pos.mpr (by positivity)).ne'
      exact ((continuousOn_const (c := (1 : ℝ))).sub hdiv).congr fun s _ ↦ by
        rw [odeScriptA_def, radialFactorOfRadius_def]
        rfl
    exact hcont_δ.mono hJ_sub_δ
  have hZ_count : {s ∈ Set.Ioo s_min s_max | odeScriptA n a lam s = 0}.Countable := by
    refine (Set.countable_singleton 0).mono fun s hs ↦ ?_
    rw [Set.mem_singleton_iff]
    by_contra hs0
    exact (odeScriptA_pos_of_ne_zero hn ha hlam (hJ_sub_δ hs.1) hs0).ne' hs.2
  refine volume_image_reparametrized_eq hn hlam
    ((hsol.contDiffOn_t.mono hJ_sub_δ).of_le (by simp))
    (((contDiffOn_odeScriptB hn ha hlam).mono hJ_sub_δ).of_le (by simp))
    h𝒜_cont hτ_mono hτ_img
    ((strictMonoOn_odeScriptB hn ha hlam).mono hJ_sub_δ)
    (fun s hs ↦ by
      rw [(hasDerivAt_odeScriptB hn ha hlam (hJ_sub_δ hs)).deriv]
      have ht_nn := odeTime_deriv_nonneg hn ha hlam (hJ_sub_δ hs)
      have h2 : 0 < a / (1 + s ^ 2) ^ ((3 : ℝ) / 2) :=
        div_pos ha (Real.rpow_pos_of_pos (by positivity) _)
      linarith)
    (fun s hs ↦ odeScriptA_nonneg hn ha hlam (hJ_sub_δ hs))
    hZ_count
    (fun s hs ↦ odeScriptA_pow_mul_deriv_odeScriptB hn ha hlam (hJ_sub_δ hs))
    (fun s hs x' hx_ball ↦ ?_)
    hE_sub hE_meas
  have ht_η : odeTime n a lam s ∈ Set.Ioo (-η) η := by
    rw [← hτ_img]
    exact ⟨s, hs, rfl⟩
  have ht_T : odeTime n a lam s ∈ Set.Ioo (-T) T := hsub_T ht_η
  set x : EuclideanSpace ℝ (Fin n) := joinCoords x' (odeTime n a lam s)
  have hx_lt : ‖spatialPart x‖ < singularMeridian n a lam (timeCoord x) := by
    have hsp : ‖spatialPart x‖ < η := norm_spatialPart_lt_of_mem_ball hx_ball
    rw [timeCoord_joinCoords (by omega)]
    exact hsp.trans (hη_lt_a.trans_le (le_singularMeridian hn ha hlam ht_T))
  have hr_diff : DifferentiableAt ℝ (singularMeridian n a lam) (timeCoord x) := by
    rw [timeCoord_joinCoords (by omega)]
    exact (hasDerivAt_singularMeridian hn ha hlam ht_T).differentiableAt
  rw [singularProfile_def, cNormalMap_radialProfile (by omega) a hx_lt hr_diff,
    spatialPart_joinCoords, timeCoord_joinCoords (by omega)]
  have hA_eq : radialFactorProfile a (singularMeridian n a lam) (odeTime n a lam s) =
      odeScriptA n a lam s := by
    rw [radialFactorProfile_def, ← meridianFactorA_def, ← singularFactorA_def]
    exact singularFactorA_odeTime hn ha hlam (hJ_sub_half hs) ht_T
  have hB_eq : radialShiftProfile a (singularMeridian n a lam) (odeTime n a lam s) =
      odeScriptB n a lam s := by
    rw [radialShiftProfile_def, odeScriptB_def, deriv_singularMeridian hn ha hlam ht_T,
      odePhaseInv_odeTime hn ha hlam (Set.Ioo_subset_Icc_self (hJ_sub_half hs))]
  rw [hA_eq, hB_eq]

/-! ### Exact $C^{1,\frac{1}{2n-1}}$ Regularity (`lem:reg`) and Theorem A (`thm:A`) -/

/-- Lemma `lem:reg` (positive direction): `singularProfile n a lam` belongs to
$C^{1, \frac{1}{2n-1}}(B_\eta(0))$. -/
theorem isC1HolderOn_singularProfile {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlam : 0 < lam) :
    IsC1HolderOn ((1 : ℝ) / ((2 * n - 1 : ℕ) : ℝ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (singularRadius n a lam))
      (singularProfile n a lam) := by
  set η := singularRadius n a lam
  set α : ℝ := (1 : ℝ) / ((2 * n - 1 : ℕ) : ℝ)
  have hη_pos : 0 < η := singularRadius_pos hn ha hlam
  have hη_lt_T : η < odeTimeBound n a lam := singularRadius_lt_odeTimeBound hn ha hlam
  have hη_lt_a : η < a := by linarith [singularRadius_lt_eighth_a hn ha hlam]
  have hn_pos : 0 < (2 * n - 1 : ℕ) := by omega
  have hα_pos : 0 < α := one_div_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hα_le : α ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hn_pos)).mpr (by exact_mod_cast (by omega : 1 ≤ 2 * n - 1))
  have hIoo_sub := singularRadius_Ioo_subset_Ioo_timeBound hn ha hlam
  have hIcc_sub := singularRadius_Icc_subset_Ioo_timeBound hn ha hlam
  have hr_c1 : ContDiffOn ℝ 1 (singularMeridian n a lam) (Set.Ioo (-η) η) :=
    (contDiffOn_singularMeridian hn ha hlam).mono hIoo_sub
  have hr_cont : ContinuousOn (singularMeridian n a lam) (Set.Icc (-η) η) :=
    (contDiffOn_singularMeridian hn ha hlam).continuousOn.mono hIcc_sub
  have hdr_cont : ContinuousOn (deriv (singularMeridian n a lam)) (Set.Icc (-η) η) :=
    (continuous_odePhaseInv hn ha hlam).continuousOn.congr fun t ht ↦
      deriv_singularMeridian hn ha hlam (hIcc_sub ht)
  obtain ⟨C_s, hC_s, hs_hold⟩ := exists_holder_odePhaseInv hn ha hlam hη_pos hη_lt_T
  refine isC1HolderOn_radialProfile (by omega) hη_pos hη_lt_a hα_pos hα_le hr_c1 hr_cont hdr_cont
    (fun t ht ↦ le_singularMeridian hn ha hlam (hIcc_sub ht)) ⟨C_s, hC_s, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  rw [deriv_singularMeridian hn ha hlam (hIcc_sub ht₁),
    deriv_singularMeridian hn ha hlam (hIcc_sub ht₂)]
  exact hs_hold t₁ ht₁ t₂ ht₂

/-- Lemma `lem:reg` (sharpness): `singularProfile n a lam` does not belong to
$C^{1, \beta}(B_\eta(0))$ for any $\beta > \frac{1}{2n-1}$. -/
theorem not_isC1HolderOn_singularProfile {n : ℕ} {a lam β : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hlam : 0 < lam) (hβ : (1 : ℝ) / ((2 * n - 1 : ℕ) : ℝ) < β) :
    ¬ IsC1HolderOn β
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (singularRadius n a lam))
      (singularProfile n a lam) := by
  set η := singularRadius n a lam
  have hη_pos : 0 < η := singularRadius_pos hn ha hlam
  have hT_pos : 0 < odeTimeBound n a lam := odeTimeBound_pos hn ha hlam
  have h0_T : (0 : ℝ) ∈ Set.Ioo (-odeTimeBound n a lam) (odeTimeBound n a lam) :=
    ⟨neg_lt_zero.mpr hT_pos, hT_pos⟩
  have hIoo_sub := singularRadius_Ioo_subset_Ioo_timeBound hn ha hlam
  have hr0 : 0 < singularMeridian n a lam 0 := by
    rw [singularMeridian_zero hn ha hlam]
    exact ha
  have hr0' : deriv (singularMeridian n a lam) 0 = 0 := by
    rw [deriv_singularMeridian hn ha hlam h0_T, odePhaseInv_zero hn ha hlam]
  have hasymp :
      (fun t ↦ deriv (singularMeridian n a lam) t -
        odeGamma n a lam * Real.sign t * |t| ^ ((1 : ℝ) / ((2 * n - 1 : ℕ) : ℝ)))
      =o[𝓝 0] (fun t ↦ |t| ^ ((1 : ℝ) / ((2 * n - 1 : ℕ) : ℝ))) := by
    refine (odePhaseInv_asymp hn ha hlam).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [isOpen_Ioo.mem_nhds h0_T] with t ht
    rw [deriv_singularMeridian hn ha hlam ht]
  exact not_isC1HolderOn_radialProfile_of_contDiffOn (by omega) hη_pos
    ((contDiffOn_singularMeridian hn ha hlam).mono hIoo_sub) hr0 hr0'
    (odeGamma_pos hn ha hlam) hasymp hβ

/-- Theorem A (parametric form): for every $n \ge 2$ and $a, \lambda > 0$, there exists an open
ball $B_\eta(0) \subset \mathbb{R}^n$ and a $c$-convex Aleksandrov generalized solution $u$ of the
relativistic optimal transport equation on $B_\eta(0)$ whose regularity is exactly
$C^{1, \frac{1}{2n-1}}(B_\eta(0))$. -/
theorem exists_generalizedSolution_singular_exact_holder {n : ℕ} {a lam : ℝ} (hn : 2 ≤ n)
    (ha : 0 < a) (hlam : 0 < lam) :
    ∃ η > 0, ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      IsGeneralizedSolution a lam (Metric.ball 0 η) u ∧
        IsC1HolderOn ((1 : ℝ) / ((2 * n - 1 : ℕ) : ℝ)) (Metric.ball 0 η) u ∧
        ∀ β : ℝ, (1 : ℝ) / ((2 * n - 1 : ℕ) : ℝ) < β → ¬ IsC1HolderOn β (Metric.ball 0 η) u :=
  ⟨singularRadius n a lam, singularRadius_pos hn ha hlam, singularProfile n a lam,
    isGeneralizedSolution_singularProfile hn ha hlam,
    isC1HolderOn_singularProfile hn ha hlam,
    fun _ hβ ↦ not_isC1HolderOn_singularProfile hn ha hlam hβ⟩

/-- Theorem A (unit-parameter specialization $a = 1$, $\lambda = 1$): for every $n \ge 2$, there
exists an open ball $B_\eta(0) \subset \mathbb{R}^n$ and an Aleksandrov generalized solution $u$ of
the relativistic optimal transport equation on $B_\eta(0)$ whose regularity is exactly
$C^{1, \frac{1}{2n-1}}(B_\eta(0))$. -/
theorem exists_generalizedSolution_unit_exact_holder {n : ℕ} (hn : 2 ≤ n) :
    ∃ η > 0, ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      IsGeneralizedSolution 1 1 (Metric.ball 0 η) u ∧
        IsC1HolderOn ((1 : ℝ) / ((2 * n - 1 : ℕ) : ℝ)) (Metric.ball 0 η) u ∧
        ∀ β : ℝ, (1 : ℝ) / ((2 * n - 1 : ℕ) : ℝ) < β → ¬ IsC1HolderOn β (Metric.ball 0 η) u :=
  exists_generalizedSolution_singular_exact_holder hn zero_lt_one zero_lt_one

end Papers.arxiv_2607_26970
