module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Grozev, Nikolai Nikolov, "On
   Ulam's Segment Motion Problem", arXiv:2606.23268, https://arxiv.org/abs/2606.23268. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23268.Defs
import Papers.arxiv_2606_23268.MinPathLemma
import Papers.arxiv_2606_23268.BoundComparison
import Papers.arxiv_2606_23268.AngularEquality

/-!
# Sharper Lower-Bound Theorem (Theorem 4) and Quantitative Planarity Estimate (Theorem 2)

This module formalizes Section 4 (Theorem 4, ) and
Section 1 (Theorem 2, , plus the coplanarity and sharpness remarks)
of Dragomir Grozev and Nikolai Nikolov, *"On Ulam's Segment Motion Problem"* (`arXiv:2606.23268`,
`On_Ulam_s_segment_motion_problem.tex:157-178, 377-408, 578-765`), under standard Lean axioms.

1. `sharperLowerBound_le_totalLength` (Theorem 4): for any rigid motion $M$ in $\mathbb{R}^d$
   ($d \ge 3$), $F(\theta, h) \le L(A_0 B_0, A_1 B_1)$.
2. `angularHeightLowerBound_le_totalLength` (Theorem 2): for any rigid motion $M$ in
   $\mathbb{R}^d$ ($d \ge 2$), $G(\theta, h) = \sqrt{\theta^2 + 4 h^2 \cos^2(\theta/2)} \le
   L(A_0 B_0, A_1 B_1)$.
3. `coplanar_of_isExtremalAngularMotion`: coplanarity of $A_0, B_0, A_1, B_1$ whenever
   $L(A_0 B_0, A_1 B_1) = |\theta|$.
4. `angularHeightLowerBound_zero_right_sharp` and `angularHeightLowerBound_zero_left_sharp`:
   sharpness of $G(\theta, h)$ when $h = 0$ or $\theta = 0$.
-/

namespace Papers.arxiv_2606_23268

open Set MeasureTheory Metric InnerProductGeometry AffineSubspace
open scoped ENNReal NNReal RealInnerProductSpace

public section

/-! ### Orthogonal Decomposition and Projection Helpers -/

private lemma ortho_decomp_norm_sq {d : ℕ} {ez : EuclideanSpace ℝ (Fin d)} (hez : ‖ez‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ‖v - ⟪ez, v⟫ • ez‖ ^ 2 + |⟪ez, v⟫| ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, hez, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, real_inner_comm ez v]
  ring

private lemma ortho_decomp_norm_eq_sqrt {d : ℕ} {ez : EuclideanSpace ℝ (Fin d)} (hez : ‖ez‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ = √(‖v - ⟪ez, v⟫ • ez‖ ^ 2 + |⟪ez, v⟫| ^ 2) := by
  rw [← ortho_decomp_norm_sq hez v, Real.sqrt_sq (norm_nonneg v)]

private lemma ortho_proj_norm_le {d : ℕ} {ez : EuclideanSpace ℝ (Fin d)} (hez : ‖ez‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖v - ⟪ez, v⟫ • ez‖ ≤ ‖v‖ := by
  have h := ortho_decomp_norm_sq hez v
  nlinarith only [h, norm_nonneg v, norm_nonneg (v - ⟪ez, v⟫ • ez), sq_nonneg |⟪ez, v⟫|]

private lemma ortho_proj_norm_of_unit {d : ℕ} {ez v : EuclideanSpace ℝ (Fin d)}
    (hez : ‖ez‖ = 1) (hv : ‖v‖ = 1) :
    ‖v - ⟪ez, v⟫ • ez‖ = √(1 - ⟪ez, v⟫ ^ 2) := by
  have h := ortho_decomp_norm_sq hez v
  rw [hv, one_pow, sq_abs] at h
  have h1 : ‖v - ⟪ez, v⟫ • ez‖ ^ 2 = 1 - ⟪ez, v⟫ ^ 2 := by linarith
  rw [← h1, Real.sqrt_sq (norm_nonneg _)]

private lemma ortho_proj_mem_orthogonal {d : ℕ} {ez : EuclideanSpace ℝ (Fin d)} (hez : ‖ez‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    v - ⟪ez, v⟫ • ez ∈ (ℝ ∙ ez)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  rw [Submodule.mem_span_singleton] at hw
  rcases hw with ⟨c, rfl⟩
  rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hez, one_pow, mul_one, sub_self, mul_zero]

private lemma lipschitz_inner_of_lipschitz {d : ℕ} {ez : EuclideanSpace ℝ (Fin d)}
    (hez : ‖ez‖ = 1) {X : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX : ∃ K : ℝ≥0, LipschitzOnWith K X (Icc (0 : ℝ) 1)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ ⟪ez, X t⟫) (Icc (0 : ℝ) 1) := by
  rcases hX with ⟨K, hK⟩
  refine ⟨K, fun x hx y hy ↦ ?_⟩
  have hxy := hK hx hy
  rw [edist_dist, dist_eq_norm] at hxy
  rw [edist_dist, Real.dist_eq, ← inner_sub_right]
  have hle : |⟪ez, X x - X y⟫| ≤ ‖X x - X y‖ := by
    simpa [hez] using abs_real_inner_le_norm ez (X x - X y)
  exact (ENNReal.ofReal_le_ofReal hle).trans hxy

private lemma lipschitz_ortho_proj_of_lipschitz {d : ℕ} {ez : EuclideanSpace ℝ (Fin d)}
    (hez : ‖ez‖ = 1) {X : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX : ∃ K : ℝ≥0, LipschitzOnWith K X (Icc (0 : ℝ) 1)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ X t - ⟪ez, X t⟫ • ez) (Icc (0 : ℝ) 1) := by
  rcases hX with ⟨K, hK⟩
  refine ⟨K, fun x hx y hy ↦ ?_⟩
  have hxy := hK hx hy
  rw [edist_dist, dist_eq_norm] at hxy ⊢
  have hdiff : (X x - ⟪ez, X x⟫ • ez) - (X y - ⟪ez, X y⟫ • ez) =
      (X x - X y) - ⟪ez, X x - X y⟫ • ez := by
    rw [inner_sub_right, sub_smul]; abel
  rw [hdiff]
  exact (ENNReal.ofReal_le_ofReal (ortho_proj_norm_le hez (X x - X y))).trans hxy

private lemma hasDerivAt_inner_const {d : ℕ} (ez : EuclideanSpace ℝ (Fin d))
    {X : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} (hd : DifferentiableAt ℝ X t) :
    HasDerivAt (fun s ↦ ⟪ez, X s⟫) ⟪ez, deriv X t⟫ t := by
  simpa using (hasDerivAt_const t ez).inner ℝ hd.hasDerivAt

private lemma hasDerivAt_ortho_proj {d : ℕ} (ez : EuclideanSpace ℝ (Fin d))
    {X : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} (hd : DifferentiableAt ℝ X t) :
    HasDerivAt (fun s ↦ X s - ⟪ez, X s⟫ • ez) (deriv X t - ⟪ez, deriv X t⟫ • ez) t :=
  hd.hasDerivAt.sub ((hasDerivAt_inner_const ez hd).smul_const ez)

/-! ### Analytical Bounds for Orthogonal Projections -/

private lemma absolutelyContinuous_real_of_lipschitz {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hg : ∃ K : ℝ≥0, LipschitzOnWith K g (Icc (0 : ℝ) 1)) :
    AbsolutelyContinuousOnInterval g a b := by
  rcases hg with ⟨K, hK⟩
  have hsub : uIcc a b ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb
  exact (hK.mono hsub).absolutelyContinuousOnInterval

private lemma abs_sub_le_integral_abs_deriv {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hg : ∃ K : ℝ≥0, LipschitzOnWith K g (Icc (0 : ℝ) 1)) :
    |g b - g a| ≤ ∫ t in a..b, |deriv g t| := by
  have hac := absolutelyContinuous_real_of_lipschitz hab ha hb hg
  rw [← hac.integral_deriv_eq_sub]
  simpa only [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_integral_norm (f := deriv g) hab

private lemma minkowski_ortho_curve_bound {d : ℕ} {ez : EuclideanSpace ℝ (Fin d)} (hez : ‖ez‖ = 1)
    {X : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX : ∃ K : ℝ≥0, LipschitzOnWith K X (Icc (0 : ℝ) 1)) :
    √((∫ t in (0 : ℝ)..1, ‖deriv (fun s ↦ X s - ⟪ez, X s⟫ • ez) t‖) ^ 2 +
        (∫ t in (0 : ℝ)..1, |deriv (fun s ↦ ⟪ez, X s⟫) t|) ^ 2) ≤
      trajectoryLength X := by
  let Xz : ℝ → ℝ := fun s ↦ ⟪ez, X s⟫
  let XP : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ X s - Xz s • ez
  have hXz_lip := lipschitz_inner_of_lipschitz hez hX
  have hXP_lip := lipschitz_ortho_proj_of_lipschitz hez hX
  have hint_X : IntervalIntegrable (fun t ↦ ‖deriv X t‖) volume 0 1 :=
    (absolutelyContinuousOnInterval_of_lipschitz
      hX).intervalIntegrable_deriv_of_finiteDimensional.norm
  have hint_XP : IntervalIntegrable (fun t ↦ ‖deriv XP t‖) volume 0 1 :=
    (absolutelyContinuousOnInterval_of_lipschitz
      hXP_lip).intervalIntegrable_deriv_of_finiteDimensional.norm
  have hint_Xz : IntervalIntegrable (fun t ↦ |deriv Xz t|) volume 0 1 := by
    have hac := absolutelyContinuous_real_of_lipschitz zero_le_one le_rfl le_rfl hXz_lip
    simpa only [Real.norm_eq_abs] using hac.intervalIntegrable_deriv.norm
  have hae_eq : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      √(‖deriv XP t‖ ^ 2 + |deriv Xz t| ^ 2) = ‖deriv X t‖ := by
    have hbv : BoundedVariationOn X (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; exact boundedVariationOn_of_lipschitz hX
    filter_upwards [hbv.ae_differentiableAt_of_mem_uIcc] with t hdt ht
    have hd : DifferentiableAt ℝ X t := hdt (Ioc_subset_Icc_self ht)
    rw [(hasDerivAt_ortho_proj ez hd).deriv, (hasDerivAt_inner_const ez hd).deriv]
    exact (ortho_decomp_norm_eq_sqrt hez (deriv X t)).symm
  have hint_sqrt : IntervalIntegrable
      (fun t ↦ √(‖deriv XP t‖ ^ 2 + |deriv Xz t| ^ 2)) volume 0 1 := by
    refine hint_X.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_eq] with t ht hmem
    exact (ht hmem).symm
  have hmink := sqrt_sq_integral_add_sq_integral_le zero_le_one hint_XP hint_Xz hint_sqrt
  have heq_int : ∫ t in (0 : ℝ)..1, √(‖deriv XP t‖ ^ 2 + |deriv Xz t| ^ 2) =
      ∫ t in (0 : ℝ)..1, ‖deriv X t‖ :=
    intervalIntegral.integral_congr_ae hae_eq
  rw [heq_int, ← trajectoryLength_eq_integral_norm_deriv hX] at hmink
  exact hmink

private lemma sqrt_add_sq_le_add_sqrt (a₁ b₁ a₂ b₂ : ℝ) :
    √((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) ≤ √(a₁ ^ 2 + b₁ ^ 2) + √(a₂ ^ 2 + b₂ ^ 2) := by
  set r₁ : ℝ := √(a₁ ^ 2 + b₁ ^ 2)
  set r₂ : ℝ := √(a₂ ^ 2 + b₂ ^ 2)
  have hr₁ : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂ : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hr₁_sq : r₁ ^ 2 = a₁ ^ 2 + b₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hr₂_sq : r₂ ^ 2 = a₂ ^ 2 + b₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : a₁ * a₂ + b₁ * b₂ ≤ r₁ * r₂ := by
    have hsq : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (r₁ * r₂) ^ 2 := by
      rw [mul_pow, hr₁_sq, hr₂_sq]
      nlinarith only [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
    nlinarith only [hsq, mul_nonneg hr₁ hr₂]
  have hsum : (a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2 ≤ (r₁ + r₂) ^ 2 := by
    nlinarith only [hr₁_sq, hr₂_sq, hcs]
  calc √((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2)
      ≤ √((r₁ + r₂) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = r₁ + r₂ := Real.sqrt_sq (add_nonneg hr₁ hr₂)

private lemma planarMinLength_nonneg {θ z : ℝ}
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) (hz0 : 0 ≤ z) :
    0 ≤ planarMinLength θ z := by
  rw [planarMinLength_def, abs_of_nonneg hθ0]
  split_ifs with h
  · have harc : Real.arcsin z ≤ θ / 2 := by
      have h1 := Real.arcsin_le_arcsin h
      rwa [Real.arcsin_sin (by linarith) (by linarith)] at h1
    exact add_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
  · have hsin : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    linarith

private lemma exists_linearIsometryEquiv_orthogonal {d : ℕ}
    {ez : EuclideanSpace ℝ (Fin d)} (hez : ‖ez‖ = 1) :
    Nonempty ((ℝ ∙ ez)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1))) := by
  have hez_ne : ez ≠ 0 := by
    intro h0
    simp [h0] at hez
  have hspan : Module.finrank ℝ (ℝ ∙ ez) = 1 := finrank_span_singleton hez_ne
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ez)
  rw [finrank_euclideanSpace_fin, hspan] at hsum
  have hfin : Module.finrank ℝ (ℝ ∙ ez)ᗮ = d - 1 := by omega
  exact ⟨((stdOrthonormalBasis ℝ (ℝ ∙ ez)ᗮ).reindex (finCongr hfin)).repr⟩

private lemma eVariationOn_eq_of_edist_eq {α β : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] {f : ℝ → α} {g : ℝ → β} {s : Set ℝ}
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) = edist (g x) (g y)) :
    eVariationOn f s = eVariationOn g s := by
  rw [eVariationOn, eVariationOn]
  refine iSup_congr fun ⟨n, u, _, hus⟩ ↦ ?_
  exact Finset.sum_congr rfl fun i _ ↦ h (u (i + 1)) (hus (i + 1)) (u i) (hus i)

/-! ### Theorem 4: Sharper Lower Bound -/

/-- Sharper lower bound for a rigid motion of a unit segment in $\mathbb{R}^d$ ($d \ge 3$):
for any motion $M$ from $A_0 B_0$ to $A_1 B_1$ with directional angle
$\theta = \angle(B_0 - A_0, B_1 - A_1)$ and line distance
$h = \mathrm{lineDist}(A_0 B_0, A_1 B_1)$, the total endpoint trajectory length satisfies
`sharperLowerBound θ h ≤ M.totalLength`. -/
theorem sharperLowerBound_le_totalLength {d : ℕ} (hd : 3 ≤ d)
    {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)} (M : SegmentMotion A₀ B₀ A₁ B₁) :
    sharperLowerBound (angle (B₀ - A₀) (B₁ - A₁)) (lineDist A₀ B₀ A₁ B₁) ≤ M.totalLength := by
  set θ : ℝ := angle (B₀ - A₀) (B₁ - A₁)
  set h : ℝ := lineDist A₀ B₀ A₁ B₁
  have hθ0 : 0 ≤ θ := angle_nonneg (B₀ - A₀) (B₁ - A₁)
  have hθπ : θ ≤ Real.pi := angle_le_pi (B₀ - A₀) (B₁ - A₁)
  have hh0 : 0 ≤ h := lineDist_nonneg A₀ B₀ A₁ B₁
  obtain ⟨ez, hez, hez0, hez1, hezA, hezB⟩ := exists_unit_normal_lineDist hd A₀ B₀ A₁ B₁
  let Az : ℝ → ℝ := fun t ↦ ⟪ez, M.A t⟫
  let Bz : ℝ → ℝ := fun t ↦ ⟪ez, M.B t⟫
  let uz : ℝ → ℝ := fun t ↦ ⟪ez, M.dirVec t⟫
  let AP : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ M.A t - Az t • ez
  let BP : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ M.B t - Bz t • ez
  let uP : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ M.dirVec t - uz t • ez
  have huz_eq : ∀ t, uz t = Bz t - Az t := fun t ↦ by
    dsimp [uz, Az, Bz]; rw [M.dirVec_apply, inner_sub_right]
  have huP_eq : ∀ t, uP t = BP t - AP t := fun t ↦ by
    dsimp [uP, AP, BP]; rw [M.dirVec_apply, huz_eq t, sub_smul]; abel
  have hAz_lip := lipschitz_inner_of_lipschitz hez M.lipschitz_A
  have hBz_lip := lipschitz_inner_of_lipschitz hez M.lipschitz_B
  have huz_lip := lipschitz_inner_of_lipschitz hez M.lipschitz_dirVec
  have hAP_lip := lipschitz_ortho_proj_of_lipschitz hez M.lipschitz_A
  have hBP_lip := lipschitz_ortho_proj_of_lipschitz hez M.lipschitz_B
  have huP_lip := lipschitz_ortho_proj_of_lipschitz hez M.lipschitz_dirVec
  -- Step 1: 2D Minkowski + Euclidean triangle inequality for A and B
  have hminkA := minkowski_ortho_curve_bound hez M.lipschitz_A
  have hminkB := minkowski_ortho_curve_bound hez M.lipschitz_B
  set a₁ : ℝ := ∫ t in (0 : ℝ)..1, ‖deriv AP t‖
  set a₂ : ℝ := ∫ t in (0 : ℝ)..1, ‖deriv BP t‖
  set b₁ : ℝ := ∫ t in (0 : ℝ)..1, |deriv Az t|
  set b₂ : ℝ := ∫ t in (0 : ℝ)..1, |deriv Bz t|
  have hmink_total : √((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) ≤ M.totalLength := by
    rw [M.totalLength_def]
    exact (sqrt_add_sq_le_add_sqrt a₁ b₁ a₂ b₂).trans (add_le_add hminkA hminkB)
  -- Step 2: Integrability and a.e. derivative inequalities for uP and uz
  have hint_AP : IntervalIntegrable (fun t ↦ ‖deriv AP t‖) volume 0 1 :=
    (absolutelyContinuousOnInterval_of_lipschitz
      hAP_lip).intervalIntegrable_deriv_of_finiteDimensional.norm
  have hint_BP : IntervalIntegrable (fun t ↦ ‖deriv BP t‖) volume 0 1 :=
    (absolutelyContinuousOnInterval_of_lipschitz
      hBP_lip).intervalIntegrable_deriv_of_finiteDimensional.norm
  have hint_uP : IntervalIntegrable (fun t ↦ ‖deriv uP t‖) volume 0 1 :=
    (absolutelyContinuousOnInterval_of_lipschitz
      huP_lip).intervalIntegrable_deriv_of_finiteDimensional.norm
  have hint_Az : IntervalIntegrable (fun t ↦ |deriv Az t|) volume 0 1 := by
    have hac := absolutelyContinuous_real_of_lipschitz zero_le_one le_rfl le_rfl hAz_lip
    simpa only [Real.norm_eq_abs] using hac.intervalIntegrable_deriv.norm
  have hint_Bz : IntervalIntegrable (fun t ↦ |deriv Bz t|) volume 0 1 := by
    have hac := absolutelyContinuous_real_of_lipschitz zero_le_one le_rfl le_rfl hBz_lip
    simpa only [Real.norm_eq_abs] using hac.intervalIntegrable_deriv.norm
  have hint_uz : IntervalIntegrable (fun t ↦ |deriv uz t|) volume 0 1 := by
    have hac := absolutelyContinuous_real_of_lipschitz zero_le_one le_rfl le_rfl huz_lip
    simpa only [Real.norm_eq_abs] using hac.intervalIntegrable_deriv.norm
  have hbvA : BoundedVariationOn M.A (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]; exact M.boundedVariationOn_A
  have hbvB : BoundedVariationOn M.B (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]; exact M.boundedVariationOn_B
  have huP_le_a : ∫ t in (0 : ℝ)..1, ‖deriv uP t‖ ≤ a₁ + a₂ := by
    have hmono : ∫ t in (0 : ℝ)..1, ‖deriv uP t‖ ≤
        ∫ t in (0 : ℝ)..1, (‖deriv AP t‖ + ‖deriv BP t‖) := by
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_uP
        (hint_AP.add hint_BP) ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hbvA.ae_differentiableAt_of_mem_uIcc,
        hbvB.ae_differentiableAt_of_mem_uIcc] with t hdA hdB ht
      have ht' : t ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
      have hAP_d := hasDerivAt_ortho_proj ez (hdA ht')
      have hBP_d := hasDerivAt_ortho_proj ez (hdB ht')
      have huP_d : HasDerivAt uP (deriv BP t - deriv AP t) t := by
        have hsub := hBP_d.sub hAP_d
        rw [← hAP_d.deriv, ← hBP_d.deriv] at hsub
        exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall huP_eq)
      rw [huP_d.deriv, add_comm]
      exact norm_sub_le (deriv BP t) (deriv AP t)
    rwa [intervalIntegral.integral_add hint_AP hint_BP] at hmono
  have huz_le_b : ∫ t in (0 : ℝ)..1, |deriv uz t| ≤ b₁ + b₂ := by
    have hmono : ∫ t in (0 : ℝ)..1, |deriv uz t| ≤
        ∫ t in (0 : ℝ)..1, (|deriv Az t| + |deriv Bz t|) := by
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_uz
        (hint_Az.add hint_Bz) ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hbvA.ae_differentiableAt_of_mem_uIcc,
        hbvB.ae_differentiableAt_of_mem_uIcc] with t hdA hdB ht
      have ht' : t ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
      have hAz_d := hasDerivAt_inner_const ez (hdA ht')
      have hBz_d := hasDerivAt_inner_const ez (hdB ht')
      have huz_d : HasDerivAt uz (deriv Bz t - deriv Az t) t := by
        have hsub := hBz_d.sub hAz_d
        rw [← hAz_d.deriv, ← hBz_d.deriv] at hsub
        exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall huz_eq)
      rw [huz_d.deriv, add_comm]
      exact abs_sub (deriv Bz t) (deriv Az t)
    rwa [intervalIntegral.integral_add hint_Az hint_Bz] at hmono
  -- Step 3: Maximize |uz(t)| on [0, 1]
  have huz_cont : ContinuousOn (fun t ↦ |uz t|) (Icc (0 : ℝ) 1) := by
    rcases huz_lip with ⟨K, hK⟩
    exact hK.continuousOn.abs
  obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ huz_cont
  set zm : ℝ := |uz tm|
  have hzm0 : 0 ≤ zm := abs_nonneg _
  have hzm1 : zm ≤ 1 := by
    dsimp [zm, uz]
    simpa [hez, M.norm_dirVec htm] using abs_real_inner_le_norm ez (M.dirVec tm)
  -- Step 4: Planar projected curve in EuclideanSpace ℝ (Fin (d - 1)) and Lemma 5
  obtain ⟨e⟩ := exists_linearIsometryEquiv_orthogonal hez
  let γ : ℝ → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun t ↦ e ⟨uP t, ortho_proj_mem_orthogonal hez (M.dirVec t)⟩
  have hγ_edist : ∀ x y : ℝ, edist (γ x) (γ y) = edist (uP x) (uP y) := fun x y ↦ by
    dsimp [γ]
    rw [e.isometry.edist_eq]
    rfl
  have hγ_lip : ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc (0 : ℝ) 1) := by
    rcases huP_lip with ⟨K, hK⟩
    refine ⟨K, fun x hx y hy ↦ ?_⟩
    rw [hγ_edist x y]
    exact hK hx hy
  have hγ_norm : ∀ t, ‖γ t‖ = ‖uP t‖ := fun t ↦ by
    dsimp [γ]; exact e.norm_map _
  have huz0 : uz 0 = 0 := by dsimp [uz]; rw [M.dirVec_zero]; exact hez0
  have huz1 : uz 1 = 0 := by dsimp [uz]; rw [M.dirVec_one]; exact hez1
  have huP0 : uP 0 = B₀ - A₀ := by dsimp [uP]; rw [M.dirVec_zero, huz0, zero_smul, sub_zero]
  have huP1 : uP 1 = B₁ - A₁ := by dsimp [uP]; rw [M.dirVec_one, huz1, zero_smul, sub_zero]
  have hγ0_norm : ‖γ 0‖ = 1 := by rw [hγ_norm, huP0, M.isUnitSegment_left.norm_sub]
  have hγ1_norm : ‖γ 1‖ = 1 := by rw [hγ_norm, huP1, M.isUnitSegment_right.norm_sub]
  have hγ_angle : angle (γ 0) (γ 1) = θ := by
    dsimp [θ, γ]
    rw [angle, angle, e.inner_map_map, e.norm_map, e.norm_map]
    change Real.arccos (⟪uP 0, uP 1⟫ / (‖uP 0‖ * ‖uP 1‖)) =
      Real.arccos (⟪B₀ - A₀, B₁ - A₁⟫ / (‖B₀ - A₀‖ * ‖B₁ - A₁‖))
    rw [huP0, huP1]
  have hγ_out : ∀ t ∈ Icc (0 : ℝ) 1, √(1 - zm ^ 2) ≤ ‖γ t‖ := fun t ht ↦ by
    rw [hγ_norm]
    dsimp [uP, uz]
    rw [ortho_proj_norm_of_unit hez (M.norm_dirVec ht)]
    refine Real.sqrt_le_sqrt ?_
    have hle : |uz t| ≤ zm := hmax ht
    have hsq : (uz t) ^ 2 ≤ zm ^ 2 := by
      rw [← sq_abs (uz t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    dsimp [uz] at hsq
    linarith
  have hlen_eq : trajectoryLength γ = ∫ t in (0 : ℝ)..1, ‖deriv uP t‖ := by
    rw [← trajectoryLength_eq_integral_norm_deriv huP_lip, trajectoryLength_def,
      trajectoryLength_def, eVariationOn_eq_of_edist_eq fun x _ y _ ↦ hγ_edist x y]
  have hr0 : 0 ≤ √(1 - zm ^ 2) := Real.sqrt_nonneg _
  have hplanar_le : planarMinLength θ zm ≤ ∫ t in (0 : ℝ)..1, ‖deriv uP t‖ := by
    rw [← minPathLength_sqrt_one_sub_sq hθ0 hθπ hzm0 hzm1, ← hγ_angle, ← hlen_eq]
    exact minPathLength_le_trajectoryLength hγ0_norm hγ1_norm hr0 hγ_lip rfl rfl hγ_out
  -- Step 5: Vertical lower bound 2 * max h zm ≤ b₁ + b₂
  have hh_le_b1 : h ≤ b₁ := by
    have h1 := abs_sub_le_integral_abs_deriv (g := Az) zero_le_one le_rfl le_rfl hAz_lip
    have hdiff : Az 1 - Az 0 = h := by
      dsimp [Az]; rw [M.A_one, M.A_zero, ← inner_sub_right]; exact hezA
    rwa [hdiff, abs_of_nonneg hh0] at h1
  have hh_le_b2 : h ≤ b₂ := by
    have h1 := abs_sub_le_integral_abs_deriv (g := Bz) zero_le_one le_rfl le_rfl hBz_lip
    have hdiff : Bz 1 - Bz 0 = h := by
      dsimp [Bz]; rw [M.B_one, M.B_zero, ← inner_sub_right]; exact hezB
    rwa [hdiff, abs_of_nonneg hh0] at h1
  have h2zm_le_uz : 2 * zm ≤ ∫ t in (0 : ℝ)..1, |deriv uz t| := by
    have hleft := abs_sub_le_integral_abs_deriv (g := uz) htm.1 le_rfl htm.2 huz_lip
    have hright := abs_sub_le_integral_abs_deriv (g := uz) htm.2 htm.1 le_rfl huz_lip
    rw [huz0, sub_zero] at hleft
    rw [huz1, zero_sub, abs_neg] at hright
    have hint_l : IntervalIntegrable (fun t ↦ |deriv uz t|) volume 0 tm :=
      hint_uz.mono_set (by
        rw [uIcc_of_le htm.1, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_right htm.2)
    have hint_r : IntervalIntegrable (fun t ↦ |deriv uz t|) volume tm 1 :=
      hint_uz.mono_set (by
        rw [uIcc_of_le htm.2, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_left htm.1)
    have hsum := intervalIntegral.integral_add_adjacent_intervals hint_l hint_r
    linarith
  have h2max_le_b : 2 * max h zm ≤ b₁ + b₂ := by
    rw [mul_max_of_nonneg h zm (by norm_num : (0 : ℝ) ≤ 2)]
    exact max_le (by linarith) (h2zm_le_uz.trans huz_le_b)
  -- Step 6: Combine planar + vertical bounds
  have hbound1 : √(4 * (max h zm) ^ 2 + (planarMinLength θ zm) ^ 2) ≤ M.totalLength := by
    have hpl_nn : 0 ≤ planarMinLength θ zm := planarMinLength_nonneg hθ0 hθπ hzm0
    have hpl_le_a : planarMinLength θ zm ≤ a₁ + a₂ := hplanar_le.trans huP_le_a
    have hmax_nn : 0 ≤ 2 * max h zm := by positivity
    have hsq_le : 4 * (max h zm) ^ 2 + (planarMinLength θ zm) ^ 2 ≤
        (a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2 := by
      have ha_sq : (planarMinLength θ zm) ^ 2 ≤ (a₁ + a₂) ^ 2 :=
        pow_le_pow_left₀ hpl_nn hpl_le_a 2
      have hb_sq : (2 * max h zm) ^ 2 ≤ (b₁ + b₂) ^ 2 :=
        pow_le_pow_left₀ hmax_nn h2max_le_b 2
      linarith [show (2 * max h zm) ^ 2 = 4 * (max h zm) ^ 2 by ring]
    exact (Real.sqrt_le_sqrt hsq_le).trans hmink_total
  -- Step 7: Spherical height bound
  have hbound2 : sphericalHeightBound θ zm ≤ M.totalLength := by
    have hsph := sphericalHeightBound_le_integral_norm_deriv hez M.lipschitz_dirVec
      (fun _ ht ↦ M.norm_dirVec ht)
      (by rw [M.dirVec_zero]; exact hez0)
      (by rw [M.dirVec_one]; exact hez1) htm
    rw [M.dirVec_zero, M.dirVec_one, ← trajectoryLength_eq_integral_norm_deriv M.lipschitz_dirVec]
      at hsph
    exact hsph.trans M.trajectoryLength_dirVec_le_totalLength
  -- Step 8: Take the infimum over z ∈ [0, 1]
  rw [sharperLowerBound_def]
  have hbdd : BddBelow (Set.range fun z : Icc (0 : ℝ) 1 ↦
      max (√(4 * (max h (z : ℝ)) ^ 2 + (planarMinLength θ z) ^ 2))
        (sphericalHeightBound θ z)) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ le_trans (Real.sqrt_nonneg _) (le_max_left _ _)⟩
  exact (ciInf_le hbdd ⟨zm, hzm0, hzm1⟩).trans (max_le hbound1 hbound2)

/-! ### Theorem 2 and Section 1 Remarks -/

private lemma lineDist_eq_zero_of_dim_two {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin 2)}
    (hu₀ : ‖B₀ - A₀‖ = 1) (hu₁ : ‖B₁ - A₁‖ = 1)
    (hθ0 : 0 < angle (B₀ - A₀) (B₁ - A₁)) (hθπ : angle (B₀ - A₀) (B₁ - A₁) < Real.pi) :
    lineDist A₀ B₀ A₁ B₁ = 0 := by
  set u₀ := B₀ - A₀
  set u₁ := B₁ - A₁
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ ({u₀, u₁} : Set _)
  have hcos_lt : |⟪u₀, u₁⟫| < 1 := by
    have hcos : ⟪u₀, u₁⟫ = Real.cos (angle u₀ u₁) := by
      have h := cos_angle u₀ u₁
      rw [hu₀, hu₁, mul_one, div_one] at h
      exact h.symm
    rw [hcos, abs_lt]
    have h1 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hθπ.le⟩ hθ0
    have h2 := Real.strictAntiOn_cos ⟨hθ0.le, hθπ.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθπ
    rw [Real.cos_zero] at h1
    rw [Real.cos_pi] at h2
    exact ⟨h2, h1⟩
  have hW_top : W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hle : Module.finrank ℝ W ≤ 2 :=
      (Submodule.finrank_le W).trans_eq (finrank_euclideanSpace_fin (n := 2))
    have hge : 2 ≤ Module.finrank ℝ W := by
      have hli : LinearIndependent ℝ (![u₀, u₁] : Fin 2 → EuclideanSpace ℝ (Fin 2)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have h0 : g 0 • u₀ + g 1 • u₁ = 0 := by simpa [Fin.sum_univ_two] using hg
        have hin0 : g 0 + g 1 * ⟪u₀, u₁⟫ = 0 := by
          have := congrArg (fun v ↦ ⟪u₀, v⟫) h0
          simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₀,
            one_pow, mul_one, inner_zero_right] at this
          exact this
        have hin1 : g 0 * ⟪u₀, u₁⟫ + g 1 = 0 := by
          have := congrArg (fun v ↦ ⟪u₁, v⟫) h0
          simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₁,
            one_pow, mul_one, inner_zero_right] at this
          rwa [real_inner_comm u₀ u₁] at this
        have h1mc2 : 1 - ⟪u₀, u₁⟫ ^ 2 ≠ 0 := by
          have := abs_lt.mp hcos_lt; nlinarith
        have hg0 : g 0 = 0 := by
          have : g 0 * (1 - ⟪u₀, u₁⟫ ^ 2) = 0 := by linear_combination hin0 - ⟪u₀, u₁⟫ * hin1
          exact (mul_eq_zero.mp this).resolve_right h1mc2
        have hg1 : g 1 = 0 := by rw [hg0, zero_mul, zero_add] at hin1; exact hin1
        intro i; fin_cases i <;> assumption
      have hspan_eq : Submodule.span ℝ (Set.range (![u₀, u₁] : Fin 2 → _)) = W := by
        dsimp [W]; congr 1; ext x; simp [or_comm]
      have hfr := finrank_span_eq_card hli
      rw [hspan_eq, Fintype.card_fin] at hfr
      exact hfr.ge
    rw [finrank_euclideanSpace_fin]
    omega
  rw [lineDist_eq_norm_sub_starProjection]
  have hmem : A₁ - A₀ ∈ W := by rw [hW_top]; trivial
  rw [Submodule.starProjection_eq_self_iff.mpr hmem, sub_self, norm_zero]

/-- Quantitative angular-height lower bound (`On_Ulam_s_segment_motion_problem.tex:157-170`):
for any continuous rigid motion $M$ transforming a unit segment $A_0 B_0$ to $A_1 B_1$ in
$\mathbb{R}^d$ ($d \ge 2$), with angle $\theta = \angle(B_0 - A_0, B_1 - A_1)$ and line distance
$h = \mathrm{lineDist}(A_0 B_0, A_1 B_1)$,
$$L(A_0 B_0, A_1 B_1) \ge \sqrt{\theta^2 + 4 h^2 \cos^2(\theta / 2)}.$$ -/
theorem angularHeightLowerBound_le_totalLength {d : ℕ} (hd : 2 ≤ d)
    {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)} (M : SegmentMotion A₀ B₀ A₁ B₁) :
    angularHeightLowerBound (angle (B₀ - A₀) (B₁ - A₁)) (lineDist A₀ B₀ A₁ B₁) ≤
      M.totalLength := by
  by_cases h3 : 3 ≤ d
  · exact (angularHeightLowerBound_le_sharperLowerBound (angle_nonneg _ _) (angle_le_pi _ _)
      (lineDist_nonneg _ _ _ _)).trans (sharperLowerBound_le_totalLength h3 M)
  · have hd2 : d = 2 := by omega
    subst hd2
    set θ : ℝ := angle (B₀ - A₀) (B₁ - A₁)
    set h : ℝ := lineDist A₀ B₀ A₁ B₁
    have hθ0 : 0 ≤ θ := angle_nonneg _ _
    have hθπ : θ ≤ Real.pi := angle_le_pi _ _
    rcases eq_or_lt_of_le hθ0 with h0 | hθ_pos
    · rw [← h0, angularHeightLowerBound_zero_left (lineDist_nonneg _ _ _ _)]
      have hA : h ≤ ‖A₁ - A₀‖ := lineDist_le_norm_sub A₀ B₀ A₁ B₁
      have hB : h ≤ ‖B₁ - B₀‖ := by
        have := lineDist_le_dist (right_mem_affineSpan_pair ℝ A₀ B₀)
          (right_mem_affineSpan_pair ℝ A₁ B₁)
        rwa [dist_comm, dist_eq_norm] at this
      linarith [M.displacement_le_totalLength]
    · rcases eq_or_lt_of_le hθπ with hπ | hθ_lt
      · rw [hπ, angularHeightLowerBound_pi_left]
        simpa [θ, hπ] using M.angle_le_totalLength
      · have hh0 : h = 0 := lineDist_eq_zero_of_dim_two
          M.isUnitSegment_left.norm_sub M.isUnitSegment_right.norm_sub hθ_pos hθ_lt
        rw [hh0, angularHeightLowerBound_zero_right, abs_of_nonneg hθ0]
        exact M.angle_le_totalLength

/-- Coplanarity of endpoints under an extremal angular motion
(`On_Ulam_s_segment_motion_problem.tex:174-175`): if a continuous rigid motion in $\mathbb{R}^d$
($d \ge 2$) attains $L(A_0 B_0, A_1 B_1) = |\theta|$, then the four endpoints $A_0, B_0, A_1, B_1$
are coplanar. -/
theorem coplanar_of_isExtremalAngularMotion {d : ℕ} (hd : 2 ≤ d)
    {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (M : SegmentMotion A₀ B₀ A₁ B₁) (hM : IsExtremalAngularMotion M) :
    Coplanar ℝ ({A₀, B₀, A₁, B₁} : Set (EuclideanSpace ℝ (Fin d))) := by
  set θ : ℝ := angle (B₀ - A₀) (B₁ - A₁)
  set h : ℝ := lineDist A₀ B₀ A₁ B₁
  have hθ0 : 0 ≤ θ := angle_nonneg _ _
  have hθπ : θ ≤ Real.pi := angle_le_pi _ _
  have hlen : M.totalLength = θ := isExtremalAngularMotion_iff.mp hM
  rcases eq_or_lt_of_le hθπ with hπ | hθ_lt
  · exact (extremalAngularMotion_imp_bounds M hM).1
  · have hbound := angularHeightLowerBound_le_totalLength hd M
    rw [hlen] at hbound
    have hh0 : h = 0 := by
      by_contra hne
      have hh_pos : 0 < h := lt_of_le_of_ne (lineDist_nonneg _ _ _ _) (Ne.symm hne)
      have hstrict := strictMonoOn_angularHeightLowerBound_right
        ⟨by linarith [Real.pi_pos], hθ_lt⟩ (le_rfl : (0 : ℝ) ∈ Ici 0) hh_pos.le hh_pos
      rw [angularHeightLowerBound_zero_right, abs_of_nonneg hθ0] at hstrict
      linarith
    exact coplanar_of_lineDist_eq_zero hh0

/-- Sharpness of $G(\theta, h)$ when $h = 0$ (`On_Ulam_s_segment_motion_problem.tex:177`):
for every $d \ge 2$ and $\theta \in [0, \pi]$, there exist unit segments at angle $\theta$
with line distance $0$ and a motion achieving $L(A_0 B_0, A_1 B_1) = G(\theta, 0) = \theta$. -/
theorem angularHeightLowerBound_zero_right_sharp {d : ℕ} (hd : 2 ≤ d)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    ∃ (A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)) (M : SegmentMotion A₀ B₀ A₁ B₁),
      IsUnitSegment A₀ B₀ ∧ IsUnitSegment A₁ B₁ ∧
      angle (B₀ - A₀) (B₁ - A₁) = θ ∧
      lineDist A₀ B₀ A₁ B₁ = 0 ∧
      M.totalLength = angularHeightLowerBound θ 0 := by
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  set e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have horth : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  set B₁ : EuclideanSpace ℝ (Fin d) := Real.cos θ • e₀ + Real.sin θ • e₁
  have hB₁_norm : ‖B₁‖ = 1 := by
    have hsq : ‖B₁‖ ^ 2 = 1 := by
      dsimp [B₁]
      rw [norm_add_sq_real, norm_smul, norm_smul, he₀, he₁, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right, horth]
      linarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [hsq, norm_nonneg B₁]
  have hu₀ : IsUnitSegment (0 : EuclideanSpace ℝ (Fin d)) e₀ := by
    rw [isUnitSegment_iff, sub_zero, he₀]
  have hu₁ : IsUnitSegment (0 : EuclideanSpace ℝ (Fin d)) B₁ := by
    rw [isUnitSegment_iff, sub_zero, hB₁_norm]
  have hang : angle (e₀ - 0) (B₁ - 0) = θ := by
    rw [sub_zero, sub_zero, angle, he₀, hB₁_norm, mul_one, div_one]
    have hin : ⟪e₀, B₁⟫ = Real.cos θ := by
      dsimp [B₁]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he₀, horth]
      ring
    rw [hin, Real.arccos_cos hθ0 hθπ]
  have hdist : lineDist (0 : EuclideanSpace ℝ (Fin d)) e₀ 0 B₁ = 0 :=
    le_antisymm ((lineDist_le_norm_sub _ _ _ _).trans (by simp)) (lineDist_nonneg _ _ _ _)
  have hcop : Coplanar ℝ ({(0 : EuclideanSpace ℝ (Fin d)), e₀, 0, B₁} : Set _) := by
    rw [coplanar_iff_finrank_le_two]
    have hsub : vectorSpan ℝ ({(0 : EuclideanSpace ℝ (Fin d)), e₀, 0, B₁} : Set _) ≤
        Submodule.span ℝ ({e₀, e₁} : Set _) := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp : (0 : EuclideanSpace ℝ (Fin d)) ∈ _),
        Submodule.span_le]
      rintro v ⟨x, hx, rfl⟩
      simp only [mem_insert_iff, Set.mem_singleton_iff, vsub_eq_sub, sub_zero] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span (by simp)
      · exact Submodule.zero_mem _
      · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hcard : Module.finrank ℝ (Submodule.span ℝ ({e₀, e₁} : Set _)) ≤ 2 := by
      classical
      calc Module.finrank ℝ (Submodule.span ℝ ({e₀, e₁} : Set _))
          ≤ ({e₀, e₁} : Set (EuclideanSpace ℝ (Fin d))).toFinset.card :=
            finrank_span_le_card _
        _ ≤ 2 := by simpa using Finset.card_insert_le e₀ {e₁}
    exact (Submodule.finrank_mono hsub).trans hcard
  obtain ⟨M, hM⟩ := (exists_extremalAngularMotion_iff hd hu₀ hu₁).mpr
    ⟨hcop, by rw [sub_zero, hB₁_norm], by rw [sub_zero, he₀]⟩
  refine ⟨0, e₀, 0, B₁, M, hu₀, hu₁, hang, hdist, ?_⟩
  rw [angularHeightLowerBound_zero_right, abs_of_nonneg hθ0,
    isExtremalAngularMotion_iff.mp hM, hang]

/-- Sharpness of $G(\theta, h)$ when $\theta = 0$ (`On_Ulam_s_segment_motion_problem.tex:177`):
for every $d \ge 2$ and $h \ge 0$, there exist parallel unit segments at line distance $h$ and a
translation motion achieving $L(A_0 B_0, A_1 B_1) = G(0, h) = 2 h$. -/
theorem angularHeightLowerBound_zero_left_sharp {d : ℕ} (hd : 2 ≤ d)
    {h : ℝ} (hh : 0 ≤ h) :
    ∃ (A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)) (M : SegmentMotion A₀ B₀ A₁ B₁),
      IsUnitSegment A₀ B₀ ∧ IsUnitSegment A₁ B₁ ∧
      angle (B₀ - A₀) (B₁ - A₁) = 0 ∧
      lineDist A₀ B₀ A₁ B₁ = h ∧
      M.totalLength = angularHeightLowerBound 0 h := by
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  set e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have horth : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  set A₁ : EuclideanSpace ℝ (Fin d) := h • e₁
  set B₁ : EuclideanSpace ℝ (Fin d) := e₀ + h • e₁
  have hdiff : B₁ - A₁ = e₀ := by dsimp [A₁, B₁]; abel
  have hu₀ : IsUnitSegment (0 : EuclideanSpace ℝ (Fin d)) e₀ := by
    rw [isUnitSegment_iff, sub_zero, he₀]
  have hu₁ : IsUnitSegment A₁ B₁ := by rw [isUnitSegment_iff, hdiff, he₀]
  have hang : angle (e₀ - 0) (B₁ - A₁) = 0 := by
    rw [sub_zero, hdiff, angle_self (fun h0 ↦ by simp [h0] at he₀)]
  have hdist : lineDist (0 : EuclideanSpace ℝ (Fin d)) e₀ A₁ B₁ = h := by
    rw [lineDist_eq_norm_sub_starProjection, sub_zero, sub_zero, hdiff]
    set W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ ({e₀, e₀} : Set _)
    have hproj0 : W.starProjection A₁ = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      have hmem := W.starProjection_apply_mem A₁
      have h1 := W.starProjection_inner_eq_zero A₁ _ hmem
      have hA₁_orth : A₁ ∈ Wᗮ := by
        rw [Submodule.mem_orthogonal]; intro w hw
        rw [Submodule.mem_span_pair] at hw
        rcases hw with ⟨c₁, c₂, rfl⟩
        dsimp [A₁]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right, horth]
        ring
      rw [inner_sub_left, real_inner_comm _ A₁,
        (Submodule.mem_orthogonal W _).mp hA₁_orth _ hmem, zero_sub, neg_eq_zero] at h1
      exact h1
    rw [hproj0, sub_zero]
    dsimp [A₁]
    rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg hh]
  set K : ℝ≥0 := ⟨h, hh⟩
  have hlipA : LipschitzOnWith K (fun t : ℝ ↦ (t * h) • e₁) (Icc (0 : ℝ) 1) := by
    intro x _ y _
    rw [edist_dist, dist_eq_norm, edist_dist, Real.dist_eq, ← sub_smul, norm_smul, he₁, mul_one,
      Real.norm_eq_abs, show x * h - y * h = h * (x - y) by ring, abs_mul, abs_of_nonneg hh,
      ENNReal.ofReal_mul hh, ENNReal.ofReal_eq_coe_nnreal hh]
    rfl
  have hlipB : LipschitzOnWith K (fun t : ℝ ↦ e₀ + (t * h) • e₁) (Icc (0 : ℝ) 1) := by
    intro x hx y hy
    have hxy := hlipA hx hy
    simpa [edist_dist, dist_eq_norm] using hxy
  let M : SegmentMotion (0 : EuclideanSpace ℝ (Fin d)) e₀ A₁ B₁ := {
    A := fun t ↦ (t * h) • e₁
    B := fun t ↦ e₀ + (t * h) • e₁
    A_zero := by simp
    A_one := by simp [A₁]
    B_zero := by simp
    B_one := by simp [B₁]
    unit_dist := fun t _ ↦ by
      rw [show (e₀ + (t * h) • e₁) - (t * h) • e₁ = e₀ by abel, he₀]
    lipschitz_A := ⟨K, hlipA⟩
    lipschitz_B := ⟨K, hlipB⟩
  }
  have hlenA : trajectoryLength M.A = h := by
    rw [trajectoryLength_eq_integral_norm_deriv M.lipschitz_A]
    have hderiv : ∀ t : ℝ, ‖deriv M.A t‖ = h := fun t ↦ by
      have hdA : HasDerivAt M.A (h • e₁) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s * h) h t := by
          simpa using (hasDerivAt_id t).mul_const h
        exact h1.smul_const e₁
      rw [hdA.deriv, norm_smul, he₁, mul_one, Real.norm_of_nonneg hh]
    simp [hderiv]
  have hlenB : trajectoryLength M.B = h := by
    rw [trajectoryLength_eq_integral_norm_deriv M.lipschitz_B]
    have hderiv : ∀ t : ℝ, ‖deriv M.B t‖ = h := fun t ↦ by
      have hdB : HasDerivAt M.B (h • e₁) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s * h) h t := by
          simpa using (hasDerivAt_id t).mul_const h
        exact (h1.smul_const e₁).const_add e₀
      rw [hdB.deriv, norm_smul, he₁, mul_one, Real.norm_of_nonneg hh]
    simp [hderiv]
  refine ⟨0, e₀, A₁, B₁, M, hu₀, hu₁, hang, hdist, ?_⟩
  rw [SegmentMotion.totalLength_def, hlenA, hlenB, angularHeightLowerBound_zero_left hh]
  ring

end

end Papers.arxiv_2606_23268
