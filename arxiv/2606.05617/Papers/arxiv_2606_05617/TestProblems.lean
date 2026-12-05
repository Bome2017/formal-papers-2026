module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Alshahrani, "On Parallel and
   Batch-Cutting Strategies for Norm-Minimization-Based Convex Vector Optimization",
   arXiv:2606.05617, https://arxiv.org/abs/2606.05617, DOI:
   https://doi.org/10.1016/j.cam.2026.118013. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05617.BatchCutting

/-!
# Benchmark Test Problems and Concrete Convergence Instantiations

This module formalizes all benchmark convex vector optimization problems (CVOPs) from the
numerical evaluation of `arXiv:2606.05617` (`Ball`, `Distance`, `Jahn`, `Ellipsoid` in general and
concrete `3D`/`4D` dimensions, `MOLP` in general and concrete `q = 3` dimension, `MOP7`, and
`AP1`), all minimized with respect to `ProperCone.nonnegOrthant (Fin q)`. Every benchmark is proved
to satisfy `ConvexVectorOpt.StandingAssumptions`, and the sequential, parallel, and batch-cutting
(`K = 3`, `p ∈ {3 / 2, 2}`) convergence and finite-termination theorems are instantiated end-to-end
on the two-dimensional `Ball` benchmark (`ballSliceTwo`, `ballP0Two`).

## Main declarations

In `namespace ConvexVectorOpt`:

- **Ball**: `ballCenter`, `ballCenter_def`, `ballCenter_apply`, `ballX`, `ballX_def`,
  `mem_ballX_iff`, `ballGamma`, `ballGamma_def`, `ballGamma_apply`, `ball_standingAssumptions`.
- **Distance**: `distAnchor₁`, `distAnchor₁_def`, `distAnchor₂`, `distAnchor₂_def`, `distAnchor₃`,
  `distAnchor₃_def`, `distanceX`, `distanceX_def`, `mem_distanceX_iff`, `distanceGamma`,
  `distanceGamma_def`, `distance_standingAssumptions`.
- **Jahn**: `jahnX`, `jahnX_def`, `mem_jahnX_iff`, `jahnGamma`, `jahnGamma_def`,
  `jahn_standingAssumptions`.
- **Ellipsoid**: `ellipsoidX`, `ellipsoidX_def`, `mem_ellipsoidX_iff`, `ellipsoidGamma`,
  `ellipsoidGamma_def`, `ellipsoidGamma_apply`, `ellipsoid_standingAssumptions`,
  `ellipsoid3DAxes`, `ellipsoid3DAxes_def`, `ellipsoid4DAxes`, `ellipsoid4DAxes_def`,
  `ellipsoid3D_standingAssumptions`, `ellipsoid4D_standingAssumptions`.
- **MOLP**: `molpX`, `molpX_def`, `mem_molpX_iff`, `molpGamma`, `molpGamma_def`,
  `molpGamma_apply`, `molp_standingAssumptions`, `molpThreeF`, `molpThreeF_def`, `molpThreeG`,
  `molpThreeG_def`, `molpThreeB`, `molpThreeB_def`, `molpThree_standingAssumptions`.
- **MOP7 & AP1**: `mop7X`, `mop7X_def`, `mem_mop7X_iff`, `mop7Gamma`, `mop7Gamma_def`,
  `mop7_standingAssumptions`, `ap1X`, `ap1X_def`, `mem_ap1X_iff`, `ap1Gamma`, `ap1Gamma_def`,
  `ap1_standingAssumptions`.
- **Concrete `Ball` (`q = 2`) instantiations**: `ballSliceTwo`, `ballSliceTwo_def`, `ballP0Two`,
  `ballP0Two_def`, `isPolytope_ballP0Two`, `ballSliceTwo_subset_ballP0Two`,
  `isUpperImageSlice_ballTwo`, `ballTwo_seqNormMinSeq_isHSequence`, `ballTwo_seqNormMinSeq_rate`,
  `ballTwo_parallelNormMinSeq_isHSequence`, `ballTwo_batchNormMinSeq_rate_three_halves`,
  `ballTwo_batchNormMinSeq_rate_two`, `ballTwo_batchNormMinAlg_le_and_termination`.

## Source correspondence

Source paper: `main.tex` (`arXiv:2606.05617`).

- `\label{sec:problems}`, `\label{tab:problems}`: benchmark suite summary with cone `C = ℝ^q_+`.
- `\label{ex:ball}`: `ballCenter`, `ballX`, `ballGamma`, `ball_standingAssumptions`.
- `\label{ex:distance}`: `distAnchor₁`, `distAnchor₂`, `distAnchor₃`, `distanceX`, `distanceGamma`,
  `distance_standingAssumptions`.
- `\label{ex:jahn}`: `jahnX`, `jahnGamma`, `jahn_standingAssumptions`.
- `\label{ex:ellipsoid}`: `ellipsoidX`, `ellipsoidGamma`, `ellipsoid_standingAssumptions`,
  `ellipsoid3DAxes`, `ellipsoid4DAxes`, `ellipsoid3D_standingAssumptions`,
  `ellipsoid4D_standingAssumptions`.
- `\label{ex:molp}`: `molpX`, `molpGamma`, `molp_standingAssumptions`, `molpThreeF`, `molpThreeG`,
  `molpThreeB`, `molpThree_standingAssumptions`.
- `\label{ex:mop7}`: `mop7X`, `mop7Gamma`, `mop7_standingAssumptions`.
- `\label{ex:ap1}`: `ap1X`, `ap1Gamma`, `ap1_standingAssumptions`.
- `\label{ex:ball}`, `\label{prop:h-sequence}`, `\label{thm:rate}`,
  `\label{prop:parallel-convergence}`, `\label{thm:batch-rate}`: `ballSliceTwo`, `ballP0Two`,
  `isPolytope_ballP0Two`, `ballSliceTwo_subset_ballP0Two`, `isUpperImageSlice_ballTwo`,
  `ballTwo_seqNormMinSeq_isHSequence`, `ballTwo_seqNormMinSeq_rate`,
  `ballTwo_parallelNormMinSeq_isHSequence`, `ballTwo_batchNormMinSeq_rate_three_halves`,
  `ballTwo_batchNormMinSeq_rate_two`, `ballTwo_batchNormMinAlg_le_and_termination`.

-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2606_05617.ConvexVectorOpt

/-! ### Private Convexity, Continuity, and Slater-Interior Helpers -/

section Helpers

private lemma convexOn_sq_real : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) :=
  ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
    simp only [smul_eq_mul]; nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v)), hab]⟩

private lemma convexOn_pow_four_real : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 4) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have h1 : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
    simpa only [smul_eq_mul] using convexOn_sq_real.2 (x := u) trivial (y := v) trivial ha hb hab
  have h2 : (a * u ^ 2 + b * v ^ 2) ^ 2 ≤ a * (u ^ 2) ^ 2 + b * (v ^ 2) ^ 2 := by
    simpa only [smul_eq_mul] using
      convexOn_sq_real.2 (x := u ^ 2) trivial (y := v ^ 2) trivial ha hb hab
  simp only [smul_eq_mul]
  linarith [pow_le_pow_left₀ (sq_nonneg _) h1 2,
    show ((a * u + b * v) ^ 2) ^ 2 = (a * u + b * v) ^ 4 by ring,
    show a * (u ^ 2) ^ 2 + b * (v ^ 2) ^ 2 = a * u ^ 4 + b * v ^ 4 by ring]

private lemma convexOn_comp_affine {n : ℕ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (haff : ∀ (x y : EuclideanSpace ℝ (Fin n)) (a b : ℝ), a + b = 1 →
      f (a • x + b • y) = a * f x + b * f y) : ConvexOn ℝ Set.univ (fun x ↦ φ (f x)) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    dsimp only; rw [haff x y a b hab]; exact hφ.2 (x := f x) trivial (y := f y) trivial ha hb hab⟩

private lemma convexOn_affine {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (haff : ∀ (x y : EuclideanSpace ℝ (Fin n)) (a b : ℝ), a + b = 1 →
      f (a • x + b • y) = a * f x + b * f y) : ConvexOn ℝ Set.univ f :=
  ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ (haff x y a b hab).le⟩

private lemma convexOn_add_univ {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) :
    ConvexOn ℝ Set.univ (fun x ↦ f x + g x) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h1 := hf.2 (x := x) trivial (y := y) trivial ha hb hab
    have h2 := hg.2 (x := x) trivial (y := y) trivial ha hb hab
    simp only [smul_eq_mul] at h1 h2 ⊢; linarith⟩

private lemma convexOn_mul_const_univ {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ Set.univ (fun x ↦ c * f x) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h := mul_le_mul_of_nonneg_left (hf.2 (x := x) trivial (y := y) trivial ha hb hab) hc
    simp only [smul_eq_mul] at h ⊢; linarith⟩

private lemma convexOn_add_const_univ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (c : ℝ) : ConvexOn ℝ Set.univ (fun x ↦ f x + c) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h := hf.2 (x := x) trivial (y := y) trivial ha hb hab
    have hc : (a + b) * c = c := by rw [hab, one_mul]
    simp only [smul_eq_mul] at h ⊢; linarith⟩

private lemma convexOn_sum_univ {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 (x := x) trivial (y := y) trivial ha hb hab⟩

private lemma continuous_sum_univ {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have hhead := hf i (Finset.mem_insert_self i s)
    have htail := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd : Continuous (fun x ↦ f i x + ∑ j ∈ s, f j x) := by fun_prop
    simpa only [Finset.sum_insert hi] using hadd

private lemma isConeConvexOn_id_general {q : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))) (X : Set (EuclideanSpace ℝ (Fin q))) :
    IsConeConvexOn C X id := by
  intro x _ y _ a b _ _ _; dsimp only [id_eq]; rw [coneLe_iff, sub_self]; exact C.zero_mem

private lemma continuous_toLp_of_coords {n q : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)}
    (hΓ : ∀ j : Fin q, Continuous (fun x ↦ (Γ x).ofLp j)) : Continuous Γ := by
  have heq : Γ = fun x ↦ WithLp.toLp 2 (fun j ↦ (Γ x).ofLp j) := by funext x; ext j; rfl
  rw [heq]; exact (PiLp.continuous_toLp 2 (fun _ : Fin q ↦ ℝ)).comp (continuous_pi hΓ)

private lemma standingAssumptions_of_slater {n q : ℕ} {ι : Type*} [Finite ι]
    (hq : 2 ≤ q) {X : Set (EuclideanSpace ℝ (Fin n))}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)}
    (g : ι → EuclideanSpace ℝ (Fin n) → ℝ) (c : ι → ℝ)
    (hX : X = {x | ∀ i, g i x ≤ c i}) (hg_cont : ∀ i, Continuous (g i))
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ∀ i, g i x₀ < c i)
    {R : ℝ} (hR : ∀ x ∈ X, ‖x‖ ≤ R)
    (hΓ_cont : ∀ j : Fin q, Continuous (fun x ↦ (Γ x).ofLp j))
    (hΓ_conv : ∀ j : Fin q, ConvexOn ℝ Set.univ (fun x ↦ (Γ x).ofLp j)) :
    StandingAssumptions (ProperCone.nonnegOrthant (Fin q)) X Γ := by
  have hClosed : IsClosed X := by
    rw [show X = ⋂ i, {x | g i x ≤ c i} by rw [hX]; ext x; simp]
    exact isClosed_iInter fun i ↦ isClosed_le (hg_cont i) continuous_const
  have hCompact : IsCompact X :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset hClosed fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hR x hx
  have hConv : Convex ℝ X := by
    rw [hX]; intro x hx y hy a b ha hb hab i
    have hstep := (hg_conv i).2 (x := x) trivial (y := y) trivial ha hb hab
    simp only [smul_eq_mul] at hstep
    calc g i (a • x + b • y) ≤ a * g i x + b * g i y := hstep
      _ ≤ a * c i + b * c i :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
      _ = c i := by rw [← add_mul, hab, one_mul]
  have hInt : (interior X).Nonempty :=
    ⟨x₀, interior_maximal (by rw [hX]; exact fun x hx i ↦ le_of_lt (Set.mem_iInter.mp hx i))
      (isOpen_iInter_of_finite fun i ↦ isOpen_lt (hg_cont i) continuous_const)
      (Set.mem_iInter.mpr hx₀)⟩
  rw [standingAssumptions_iff]
  exact ⟨hq, isCvopCone_nonnegOrthant (by omega), hInt.mono interior_subset, hCompact, hConv, hInt,
    (continuous_toLp_of_coords hΓ_cont).continuousOn,
    IsConeConvexOn.of_convexOn_coords fun j ↦ (hΓ_conv j).subset (Set.subset_univ X) hConv⟩

private lemma norm_le_of_sq_le {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 ≤ R)
    (hsq : ∑ i : Fin n, x i ^ 2 ≤ R ^ 2) : ‖x‖ ≤ R :=
  (sq_le_sq₀ (norm_nonneg x) hR).mp (by rwa [EuclideanSpace.real_norm_sq_eq])

private lemma coord_cont {n : ℕ} (i : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (x.ofLp i : ℝ)) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))

private def affineFin2 (c₀ c₁ d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := c₀ * x 0 + c₁ * x 1 + d

private lemma affineFin2_comb (c₀ c₁ d : ℝ) :
    ∀ (x y : EuclideanSpace ℝ (Fin 2)) (a b : ℝ), a + b = 1 →
      affineFin2 c₀ c₁ d (a • x + b • y) =
        a * affineFin2 c₀ c₁ d x + b * affineFin2 c₀ c₁ d y := by
  intro x y a b hab; simp only [affineFin2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc c₀ * (a * x 0 + b * y 0) + c₁ * (a * x 1 + b * y 1) + d
      = c₀ * (a * x 0 + b * y 0) + c₁ * (a * x 1 + b * y 1) + (a + b) * d := by rw [hab, one_mul]
    _ = a * (c₀ * x 0 + c₁ * x 1 + d) + b * (c₀ * y 0 + c₁ * y 1 + d) := by ring

private lemma convexOn_lin2 {f : EuclideanSpace ℝ (Fin 2) → ℝ} (c₀ c₁ d : ℝ)
    (hf : ∀ x, f x = c₀ * x 0 + c₁ * x 1 + d) : ConvexOn ℝ Set.univ f :=
  (funext hf).symm ▸ convexOn_affine (affineFin2 c₀ c₁ d) (affineFin2_comb c₀ c₁ d)

private lemma convexOn_pow4_lin2 {f : EuclideanSpace ℝ (Fin 2) → ℝ} (c₀ c₁ d : ℝ)
    (hf : ∀ x, f x = (c₀ * x 0 + c₁ * x 1 + d) ^ 4) : ConvexOn ℝ Set.univ f :=
  (funext hf : f = fun x ↦ (affineFin2 c₀ c₁ d x) ^ 4).symm ▸
    convexOn_comp_affine convexOn_pow_four_real _ (affineFin2_comb c₀ c₁ d)

private lemma convexOn_exp_lin2 {f : EuclideanSpace ℝ (Fin 2) → ℝ} (c₀ c₁ d : ℝ)
    (hf : ∀ x, f x = Real.exp (c₀ * x 0 + c₁ * x 1 + d)) : ConvexOn ℝ Set.univ f :=
  (funext hf : f = fun x ↦ Real.exp (affineFin2 c₀ c₁ d x)).symm ▸
    convexOn_comp_affine convexOn_exp _ (affineFin2_comb c₀ c₁ d)

private lemma convexOn_quad_pair {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {w₁ a₁ b₁ d₁ w₂ a₂ b₂ d₂ k : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hf : ∀ x, f x = w₁ * (a₁ * x 0 + b₁ * x 1 + d₁) ^ 2 +
      w₂ * (a₂ * x 0 + b₂ * x 1 + d₂) ^ 2 + k) : ConvexOn ℝ Set.univ f := by
  have h1 := convexOn_mul_const_univ hw₁
    (convexOn_comp_affine convexOn_sq_real (affineFin2 a₁ b₁ d₁) (affineFin2_comb a₁ b₁ d₁))
  have h2 := convexOn_mul_const_univ hw₂
    (convexOn_comp_affine convexOn_sq_real (affineFin2 a₂ b₂ d₂) (affineFin2_comb a₂ b₂ d₂))
  have heq : f = fun x ↦ w₁ * (affineFin2 a₁ b₁ d₁ x) ^ 2 +
      w₂ * (affineFin2 a₂ b₂ d₂ x) ^ 2 + k := funext hf
  rw [heq]; exact convexOn_add_const_univ (convexOn_add_univ h1 h2) k

private lemma standingAssumptions_box5_fin2
    {Γ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hΓ_cont : ∀ j : Fin 3, Continuous (fun x ↦ (Γ x).ofLp j))
    (hΓ_conv : ∀ j : Fin 3, ConvexOn ℝ Set.univ (fun x ↦ (Γ x).ofLp j)) :
    StandingAssumptions (ProperCone.nonnegOrthant (Fin 3))
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i, -5 ≤ x i ∧ x i ≤ 5} Γ := by
  let g : Fin 2 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    Sum.elim (fun i x ↦ -x i) (fun i x ↦ x i)
  let c : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ 5
  refine standingAssumptions_of_slater (by norm_num) g c ?_ ?_ ?_ (x₀ := 0) ?_ (R := 10) ?_
    hΓ_cont hΓ_conv
  · ext x
    simp only [Set.mem_ofPred_eq, Sum.forall, g, c, Sum.elim_inl, Sum.elim_inr, neg_le]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun h i ↦ ⟨h.1 i, h.2 i⟩⟩
  · rintro (i | i) <;> [exact (coord_cont i).neg; exact coord_cont i]
  · rintro (i | i) <;> dsimp [g]
    · exact convexOn_affine (fun x ↦ -x i) fun x y a b _ ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · exact convexOn_affine (fun x ↦ x i) fun x y a b _ ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · rintro (i | i) <;> simp [g, c]
  · intro x hx
    exact norm_le_of_sq_le (by norm_num)
      (by rw [Fin.sum_univ_two]; nlinarith [(hx 0).1, (hx 0).2, (hx 1).1, (hx 1).2])

end Helpers

/-! ### 1. Ball Benchmark (`2 ≤ q`) -/

section BallProblem

/-- Center `e = (1, …, 1)` of the closed Euclidean unit ball in `EuclideanSpace ℝ (Fin q)`. -/
def ballCenter (q : ℕ) : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun _ ↦ 1)
/-- Definitional equality for `ConvexVectorOpt.ballCenter`. -/
lemma ballCenter_def (q : ℕ) : ballCenter q = WithLp.toLp 2 (fun _ ↦ 1) := rfl
/-- Coordinate evaluation of `ConvexVectorOpt.ballCenter`. -/
@[simp, grind =] lemma ballCenter_apply (q : ℕ) (i : Fin q) : ballCenter q i = 1 := rfl

/-- Feasible closed unit ball `{x ∈ ℝ^q | ‖x - e‖₂ ≤ 1}` of the `Ball` CVOP benchmark. -/
noncomputable def ballX (q : ℕ) : Set (EuclideanSpace ℝ (Fin q)) :=
  Metric.closedBall (ballCenter q) 1
/-- Definitional equality for `ConvexVectorOpt.ballX`. -/
lemma ballX_def (q : ℕ) : ballX q = Metric.closedBall (ballCenter q) 1 := rfl
/-- Membership criterion for `ConvexVectorOpt.ballX`. -/
@[simp, grind =] lemma mem_ballX_iff {q : ℕ} {x : EuclideanSpace ℝ (Fin q)} :
    x ∈ ballX q ↔ dist x (ballCenter q) ≤ 1 := Metric.mem_closedBall

/-- Identity objective map `Γ(x) = x` of the `Ball` CVOP benchmark in dimension `q`. -/
def ballGamma (q : ℕ) : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) := id
/-- Definitional equality for `ConvexVectorOpt.ballGamma`. -/
lemma ballGamma_def (q : ℕ) : ballGamma q = id := rfl
/-- Evaluation of `ConvexVectorOpt.ballGamma`. -/
@[simp, grind =] lemma ballGamma_apply (q : ℕ) (x : EuclideanSpace ℝ (Fin q)) :
    ballGamma q x = x := rfl

/-- For every objective dimension `2 ≤ q` (including `q ∈ {2, 3, 4, 5}`), the `Ball` benchmark
satisfies all standing CVOP hypotheses with respect to `ProperCone.nonnegOrthant (Fin q)`. -/
theorem ball_standingAssumptions {q : ℕ} (hq : 2 ≤ q) :
    StandingAssumptions (ProperCone.nonnegOrthant (Fin q)) (ballX q) (ballGamma q) := by
  rw [standingAssumptions_iff, ballX_def, ballGamma_def]
  exact ⟨hq, isCvopCone_nonnegOrthant (by omega),
    ⟨ballCenter q, Metric.mem_closedBall_self zero_le_one⟩, isCompact_closedBall (ballCenter q) 1,
    convex_closedBall (ballCenter q) 1,
    ⟨ballCenter q, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩,
    continuous_id.continuousOn, isConeConvexOn_id_general _ _⟩

end BallProblem

/-! ### 2. Distance Benchmark (`n = 2`, `q = 3`) -/

section DistanceProblem

/-- First anchor point `a₁ = (1, 1)` of the `Distance` CVOP benchmark. -/
def distAnchor₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
/-- Definitional equality for `ConvexVectorOpt.distAnchor₁`. -/
lemma distAnchor₁_def : distAnchor₁ = WithLp.toLp 2 ![1, 1] := rfl
/-- Second anchor point `a₂ = (2, 3)` of the `Distance` CVOP benchmark. -/
def distAnchor₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
/-- Definitional equality for `ConvexVectorOpt.distAnchor₂`. -/
lemma distAnchor₂_def : distAnchor₂ = WithLp.toLp 2 ![2, 3] := rfl
/-- Third anchor point `a₃ = (4, 2)` of the `Distance` CVOP benchmark. -/
def distAnchor₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 2]
/-- Definitional equality for `ConvexVectorOpt.distAnchor₃`. -/
lemma distAnchor₃_def : distAnchor₃ = WithLp.toLp 2 ![4, 2] := rfl

/-- Polyhedral feasible set `{x ∈ ℝ² | x₀ + 2 x₁ ≤ 10 ∧ 0 ≤ x₀ ≤ 10 ∧ 0 ≤ x₁ ≤ 4}` of the
`Distance` CVOP benchmark. -/
def distanceX : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 + 2 * x 1 ≤ 10 ∧ 0 ≤ x 0 ∧ x 0 ≤ 10 ∧ 0 ≤ x 1 ∧ x 1 ≤ 4}
/-- Definitional equality for `ConvexVectorOpt.distanceX`. -/
lemma distanceX_def :
    distanceX = {x | x 0 + 2 * x 1 ≤ 10 ∧ 0 ≤ x 0 ∧ x 0 ≤ 10 ∧ 0 ≤ x 1 ∧ x 1 ≤ 4} := rfl
/-- Membership criterion for `ConvexVectorOpt.distanceX`. -/
@[simp, grind =] lemma mem_distanceX_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ distanceX ↔ x 0 + 2 * x 1 ≤ 10 ∧ 0 ≤ x 0 ∧ x 0 ≤ 10 ∧ 0 ≤ x 1 ∧ x 1 ≤ 4 := .rfl

/-- Squared-distance objective map `x ↦ (‖x - a₁‖₂², ‖x - a₂‖₂², ‖x - a₃‖₂²)` of the `Distance`
CVOP benchmark. -/
noncomputable def distanceGamma (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![dist x distAnchor₁ ^ 2, dist x distAnchor₂ ^ 2, dist x distAnchor₃ ^ 2]
/-- Definitional equality for `ConvexVectorOpt.distanceGamma`. -/
lemma distanceGamma_def (x : EuclideanSpace ℝ (Fin 2)) :
    distanceGamma x =
      WithLp.toLp 2 ![dist x distAnchor₁ ^ 2, dist x distAnchor₂ ^ 2, dist x distAnchor₃ ^ 2] :=
  rfl

private lemma continuous_dist_sq_anchor (a : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ dist x a ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ dist x a ^ 2) =
      fun x ↦ (x.ofLp 0 - a.ofLp 0) ^ 2 + (x.ofLp 1 - a.ofLp 1) ^ 2 := by
    funext x; rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply]
  rw [heq]; have h0 := coord_cont (n := 2) 0; have h1 := coord_cont (n := 2) 1; fun_prop

private lemma convexOn_dist_sq_anchor (a : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ dist x a ^ 2) :=
  convexOn_quad_pair (a₁ := 1) (b₁ := 0) (d₁ := -a 0) (a₂ := 0) (b₂ := 1) (d₂ := -a 1) (k := 0)
    zero_le_one zero_le_one fun x ↦ by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply]; ring

/-- The `Distance` CVOP benchmark (`n = 2`, `q = 3`) satisfies all standing hypotheses with
respect to `ProperCone.nonnegOrthant (Fin 3)`. -/
theorem distance_standingAssumptions :
    StandingAssumptions (ProperCone.nonnegOrthant (Fin 3)) distanceX distanceGamma := by
  let g : Fin 5 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
    ![x 0 + 2 * x 1, -x 0, x 0, -x 1, x 1] i
  let c : Fin 5 → ℝ := ![10, 0, 10, 0, 4]
  have hc0 := coord_cont (n := 2) 0; have hc1 := coord_cont (n := 2) 1
  refine standingAssumptions_of_slater (by norm_num) g c ?_ ?_ ?_
    (x₀ := WithLp.toLp 2 ![1, 1]) ?_ (R := 15) ?_ ?_ ?_
  · ext x
    rw [mem_distanceX_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    simp only [g, c, Matrix.cons_val_zero, Matrix.cons_val_succ, neg_nonpos]
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [g] <;> fun_prop
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_one]
    exact ⟨convexOn_lin2 1 2 0 fun _ ↦ by dsimp [g]; ring,
      convexOn_lin2 (-1) 0 0 fun _ ↦ by dsimp [g]; ring,
      convexOn_lin2 1 0 0 fun _ ↦ by dsimp [g]; ring,
      convexOn_lin2 0 (-1) 0 fun _ ↦ by dsimp [g]; ring,
      convexOn_lin2 0 1 0 fun _ ↦ by dsimp [g]; ring⟩
  · intro i; fin_cases i <;> norm_num [g, c]
  · intro x hx; rw [mem_distanceX_iff] at hx
    exact norm_le_of_sq_le (by norm_num)
      (by rw [Fin.sum_univ_two]; nlinarith [hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2])
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    exact ⟨continuous_dist_sq_anchor distAnchor₁, continuous_dist_sq_anchor distAnchor₂,
      continuous_dist_sq_anchor distAnchor₃⟩
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    exact ⟨convexOn_dist_sq_anchor distAnchor₁, convexOn_dist_sq_anchor distAnchor₂,
      convexOn_dist_sq_anchor distAnchor₃⟩

end DistanceProblem

/-! ### 3. Jahn Benchmark (`n = 2`, `q = 2`) -/

section JahnProblem

/-- Parabolic-linear feasible set `{x ∈ ℝ² | x₀² - x₁ ≤ 0 ∧ x₀ + 2 x₁ ≤ 3}` of the `Jahn` CVOP
benchmark. -/
def jahnX : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ^ 2 - x 1 ≤ 0 ∧ x 0 + 2 * x 1 ≤ 3}
/-- Definitional equality for `ConvexVectorOpt.jahnX`. -/
lemma jahnX_def : jahnX = {x | x 0 ^ 2 - x 1 ≤ 0 ∧ x 0 + 2 * x 1 ≤ 3} := rfl
/-- Membership criterion for `ConvexVectorOpt.jahnX`. -/
@[simp, grind =] lemma mem_jahnX_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ jahnX ↔ x 0 ^ 2 - x 1 ≤ 0 ∧ x 0 + 2 * x 1 ≤ 3 := .rfl

/-- Nonlinear objective map `x ↦ (-x₀, x₀ + x₁²)` of the `Jahn` CVOP benchmark. -/
def jahnGamma (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 0, x 0 + x 1 ^ 2]
/-- Definitional equality for `ConvexVectorOpt.jahnGamma`. -/
lemma jahnGamma_def (x : EuclideanSpace ℝ (Fin 2)) :
    jahnGamma x = WithLp.toLp 2 ![-x 0, x 0 + x 1 ^ 2] := rfl

/-- The `Jahn` CVOP benchmark (`n = 2`, `q = 2`) satisfies all standing hypotheses with respect to
`ProperCone.nonnegOrthant (Fin 2)`. -/
theorem jahn_standingAssumptions :
    StandingAssumptions (ProperCone.nonnegOrthant (Fin 2)) jahnX jahnGamma := by
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ ![x 0 ^ 2 - x 1, x 0 + 2 * x 1] i
  let c : Fin 2 → ℝ := ![0, 3]
  refine standingAssumptions_of_slater (by norm_num) g c ?_ ?_ ?_
    (x₀ := WithLp.toLp 2 ![0, 1]) ?_ (R := 4) ?_ ?_ ?_
  · ext x; rw [mem_jahnX_iff, Set.mem_ofPred_eq, Fin.forall_fin_two]; rfl
  · rw [Fin.forall_fin_two]
    exact ⟨((coord_cont 0).pow 2).sub (coord_cont 1),
      (coord_cont 0).add (continuous_const.mul (coord_cont 1))⟩
  · rw [Fin.forall_fin_two]
    refine ⟨?_, convexOn_lin2 1 2 0 fun _ ↦ by dsimp [g]; ring⟩
    dsimp [g]; simpa only [sub_eq_add_neg] using convexOn_add_univ
      (convexOn_quad_pair (a₁ := 1) (b₁ := 0) (d₁ := 0) (a₂ := 0) (b₂ := 0) (d₂ := 0) (k := 0)
        zero_le_one zero_le_one fun _ ↦ by ring)
      (convexOn_lin2 0 (-1) 0 fun _ ↦ by ring)
  · rw [Fin.forall_fin_two]; norm_num [g, c]
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_jahnX_iff.mp hx
    have hquad : 2 * x 0 ^ 2 + x 0 ≤ 3 := by linarith
    have hx0_upper : x 0 ≤ 1 := by nlinarith [sq_nonneg (x 0 - 1)]
    have hx0_lower : -3 / 2 ≤ x 0 := by nlinarith [sq_nonneg (2 * x 0 + 3)]
    have hx1_nonneg : 0 ≤ x 1 := by nlinarith [sq_nonneg (x 0)]
    have hx1_upper : x 1 ≤ 9 / 4 := by linarith
    exact norm_le_of_sq_le (by norm_num) (by rw [Fin.sum_univ_two]; nlinarith)
  · rw [Fin.forall_fin_two]
    exact ⟨(coord_cont 0).neg, (coord_cont 0).add ((coord_cont 1).pow 2)⟩
  · rw [Fin.forall_fin_two]
    refine ⟨convexOn_lin2 (-1) 0 0 fun _ ↦ by dsimp [jahnGamma]; ring, ?_⟩
    dsimp [jahnGamma]
    exact convexOn_add_univ (convexOn_lin2 1 0 0 fun _ ↦ by ring)
      (convexOn_quad_pair (a₁ := 0) (b₁ := 1) (d₁ := 0) (a₂ := 0) (b₂ := 0) (d₂ := 0) (k := 0)
        zero_le_one zero_le_one fun _ ↦ by ring)

end JahnProblem

/-! ### 4. Ellipsoid Benchmark (`2 ≤ q`, Concrete `3D` and `4D` Instances) -/

section EllipsoidProblem

/-- Axis-aligned ellipsoidal feasible set `{x ∈ ℝ^q | ∑ i, ((x_i - 1) / d_i)² ≤ 1}` centered at
`(1, …, 1)` with semi-axis vector `d`. -/
def ellipsoidX {q : ℕ} (d : Fin q → ℝ) : Set (EuclideanSpace ℝ (Fin q)) :=
  {x | ∑ i : Fin q, ((x i - 1) / d i) ^ 2 ≤ 1}
/-- Definitional equality for `ConvexVectorOpt.ellipsoidX`. -/
lemma ellipsoidX_def {q : ℕ} (d : Fin q → ℝ) :
    ellipsoidX d = {x | ∑ i : Fin q, ((x i - 1) / d i) ^ 2 ≤ 1} := rfl
/-- Membership criterion for `ConvexVectorOpt.ellipsoidX`. -/
@[simp, grind =] lemma mem_ellipsoidX_iff {q : ℕ} {d : Fin q → ℝ} {x : EuclideanSpace ℝ (Fin q)} :
    x ∈ ellipsoidX d ↔ ∑ i : Fin q, ((x i - 1) / d i) ^ 2 ≤ 1 := .rfl

/-- Identity objective map `Γ(x) = x` of the `Ellipsoid` CVOP benchmark in dimension `q`. -/
def ellipsoidGamma (q : ℕ) : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) := id
/-- Definitional equality for `ConvexVectorOpt.ellipsoidGamma`. -/
lemma ellipsoidGamma_def (q : ℕ) : ellipsoidGamma q = id := rfl
/-- Evaluation of `ConvexVectorOpt.ellipsoidGamma`. -/
@[simp, grind =] lemma ellipsoidGamma_apply (q : ℕ) (x : EuclideanSpace ℝ (Fin q)) :
    ellipsoidGamma q x = x := rfl

/-- For `2 ≤ q` and strictly positive semi-axes `0 < d i`, the `Ellipsoid` CVOP benchmark
satisfies all standing hypotheses with respect to `ProperCone.nonnegOrthant (Fin q)`. -/
theorem ellipsoid_standingAssumptions {q : ℕ} (hq : 2 ≤ q) {d : Fin q → ℝ}
    (hd : ∀ i, 0 < d i) :
    StandingAssumptions (ProperCone.nonnegOrthant (Fin q)) (ellipsoidX d) (ellipsoidGamma q) := by
  let g : Unit → EuclideanSpace ℝ (Fin q) → ℝ := fun _ x ↦ ∑ i : Fin q, ((x i - 1) / d i) ^ 2
  let c : Unit → ℝ := fun _ ↦ 1
  let R : ℝ := √(∑ i : Fin q, (d i + 1) ^ 2)
  refine standingAssumptions_of_slater hq g c ?_ ?_ ?_ (x₀ := ballCenter q) ?_ (R := R) ?_ ?_ ?_
  · ext x; simp [ellipsoidX_def, g, c]
  · intro _; dsimp [g]
    exact continuous_sum_univ Finset.univ fun i _ ↦
      (((coord_cont i).sub continuous_const).div_const _).pow 2
  · intro _; dsimp [g]
    refine convexOn_sum_univ Finset.univ fun i _ ↦
      convexOn_comp_affine convexOn_sq_real (fun x ↦ (x i - 1) / d i) fun x y a b hab ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc (a * x i + b * y i - 1) / d i
        = (a * x i + b * y i - (a + b) * 1) / d i := by rw [hab, one_mul]
      _ = a * ((x i - 1) / d i) + b * ((y i - 1) / d i) := by ring
  · intro _; simp [g, c]
  · intro x hx
    rw [mem_ellipsoidX_iff] at hx
    have hcoord : ∀ i : Fin q, x i ^ 2 ≤ (d i + 1) ^ 2 := fun i ↦ by
      have hterm : ((x i - 1) / d i) ^ 2 ≤ 1 :=
        (Finset.single_le_sum (f := fun j : Fin q ↦ ((x j - 1) / d j) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hx
      have habs : |(x i - 1) / d i| ≤ 1 :=
        (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, one_pow]; exact hterm)
      rw [abs_div, abs_of_pos (hd i), div_le_one (hd i)] at habs
      have hxi : |x i| ≤ d i + 1 := by
        calc |x i| = |(x i - 1) + 1| := by ring_nf
          _ ≤ |x i - 1| + |1| := abs_add_le _ _
          _ ≤ d i + 1 := by norm_num; exact habs
      have hd_pos := hd i
      rwa [← sq_abs, sq_le_sq₀ (abs_nonneg _) (by positivity)]
    have hsum_le : ∑ i : Fin q, x i ^ 2 ≤ ∑ i : Fin q, (d i + 1) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hcoord i
    have hsum_nn : 0 ≤ ∑ i : Fin q, (d i + 1) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    exact norm_le_of_sq_le (Real.sqrt_nonneg _) (hsum_le.trans_eq (Real.sq_sqrt hsum_nn).symm)
  · intro j; simpa only [ellipsoidGamma_def, id_eq] using coord_cont j
  · intro j; simp only [ellipsoidGamma_def, id_eq]
    exact convexOn_affine (fun x ↦ x.ofLp j) fun x y a b _ ↦ by
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Semi-axis vector `d = (1, 10, 5)` for the `3D` `Ellipsoid` benchmark (`a = 10`). -/
def ellipsoid3DAxes : Fin 3 → ℝ := ![1, 10, 5]
/-- Definitional equality for `ConvexVectorOpt.ellipsoid3DAxes`. -/
lemma ellipsoid3DAxes_def : ellipsoid3DAxes = ![1, 10, 5] := rfl
/-- Semi-axis vector `d = (1, 5, 5, 1)` for the `4D` `Ellipsoid` benchmark (`a = 5`). -/
def ellipsoid4DAxes : Fin 4 → ℝ := ![1, 5, 5, 1]
/-- Definitional equality for `ConvexVectorOpt.ellipsoid4DAxes`. -/
lemma ellipsoid4DAxes_def : ellipsoid4DAxes = ![1, 5, 5, 1] := rfl

/-- The `3D` `Ellipsoid` benchmark (`q = 3`, `d = (1, 10, 5)`) satisfies all standing CVOP
hypotheses. -/
theorem ellipsoid3D_standingAssumptions :
    StandingAssumptions (ProperCone.nonnegOrthant (Fin 3))
      (ellipsoidX ellipsoid3DAxes) (ellipsoidGamma 3) :=
  ellipsoid_standingAssumptions (by norm_num) fun i ↦ by
    fin_cases i <;> norm_num [ellipsoid3DAxes_def]

/-- The `4D` `Ellipsoid` benchmark (`q = 4`, `d = (1, 5, 5, 1)`) satisfies all standing CVOP
hypotheses. -/
theorem ellipsoid4D_standingAssumptions :
    StandingAssumptions (ProperCone.nonnegOrthant (Fin 4))
      (ellipsoidX ellipsoid4DAxes) (ellipsoidGamma 4) :=
  ellipsoid_standingAssumptions (by norm_num) fun i ↦ by
    fin_cases i <;> norm_num [ellipsoid4DAxes_def]

end EllipsoidProblem

/-! ### 5. Multi-Objective Linear Program (MOLP) Benchmark (`2 ≤ q`, Concrete `q = 3` Instance) -/

section MolpProblem

/-- Polyhedral feasible set `{x ∈ ℝ^{2q} | G x ≤ b ∧ ∀ j, -100 ≤ x_j ≤ 100}` of the `MOLP`
benchmark. -/
def molpX {q : ℕ} (G : Matrix (Fin (4 * q)) (Fin (2 * q)) ℝ) (b : Fin (4 * q) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (2 * q))) :=
  {x | (∀ i, (G *ᵥ x.ofLp) i ≤ b i) ∧ (∀ j, -100 ≤ x j ∧ x j ≤ 100)}
/-- Definitional equality for `ConvexVectorOpt.molpX`. -/
lemma molpX_def {q : ℕ} (G : Matrix (Fin (4 * q)) (Fin (2 * q)) ℝ) (b : Fin (4 * q) → ℝ) :
    molpX G b = {x | (∀ i, (G *ᵥ x.ofLp) i ≤ b i) ∧ (∀ j, -100 ≤ x j ∧ x j ≤ 100)} := rfl
/-- Membership criterion for `ConvexVectorOpt.molpX`. -/
@[simp, grind =] lemma mem_molpX_iff {q : ℕ} {G : Matrix (Fin (4 * q)) (Fin (2 * q)) ℝ}
    {b : Fin (4 * q) → ℝ} {x : EuclideanSpace ℝ (Fin (2 * q))} :
    x ∈ molpX G b ↔ (∀ i, (G *ᵥ x.ofLp) i ≤ b i) ∧ (∀ j, -100 ≤ x j ∧ x j ≤ 100) := .rfl

/-- Linear objective map `Γ(x) = F x` of the `MOLP` benchmark. -/
def molpGamma {q : ℕ} (F : Matrix (Fin q) (Fin (2 * q)) ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * q))) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (F *ᵥ x.ofLp)
/-- Definitional equality for `ConvexVectorOpt.molpGamma`. -/
lemma molpGamma_def {q : ℕ} (F : Matrix (Fin q) (Fin (2 * q)) ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * q))) :
    molpGamma F x = WithLp.toLp 2 (F *ᵥ x.ofLp) := rfl
/-- Coordinate evaluation of `ConvexVectorOpt.molpGamma`. -/
@[simp, grind =] lemma molpGamma_apply {q : ℕ} (F : Matrix (Fin q) (Fin (2 * q)) ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * q))) (i : Fin q) :
    molpGamma F x i = (F *ᵥ x.ofLp) i := rfl

private lemma continuous_mulVec_coord {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (M *ᵥ x.ofLp) i) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (M *ᵥ x.ofLp) i) =
      fun x ↦ ∑ j : Fin n, M i j * x.ofLp j := by funext x; rfl
  rw [heq]; exact continuous_sum_univ Finset.univ fun j _ ↦ continuous_const.mul (coord_cont j)

private lemma convexOn_mulVec_coord {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ (M *ᵥ x.ofLp) i) :=
  convexOn_affine (fun x ↦ (M *ᵥ x.ofLp) i) fun x y a b _ ↦ by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- For `2 ≤ q`, any objective matrix `F`, any constraint matrix `G`, and any strictly positive
right-hand side `b > 0` (`0` is a strict Slater point), the `MOLP` benchmark satisfies all
standing CVOP hypotheses with respect to `ProperCone.nonnegOrthant (Fin q)`. -/
theorem molp_standingAssumptions {q : ℕ} (hq : 2 ≤ q)
    (F : Matrix (Fin q) (Fin (2 * q)) ℝ) (G : Matrix (Fin (4 * q)) (Fin (2 * q)) ℝ)
    {b : Fin (4 * q) → ℝ} (hb : ∀ i, 0 < b i) :
    StandingAssumptions (ProperCone.nonnegOrthant (Fin q)) (molpX G b) (molpGamma F) := by
  let g : Fin (4 * q) ⊕ Fin (2 * q) ⊕ Fin (2 * q) → EuclideanSpace ℝ (Fin (2 * q)) → ℝ :=
    Sum.elim (fun i x ↦ (G *ᵥ x.ofLp) i) (Sum.elim (fun j x ↦ -x j) (fun j x ↦ x j))
  let c : Fin (4 * q) ⊕ Fin (2 * q) ⊕ Fin (2 * q) → ℝ := Sum.elim b (fun _ ↦ 100)
  let R : ℝ := ((2 * q : ℕ) : ℝ) * 100 + 100
  refine standingAssumptions_of_slater hq g c ?_ ?_ ?_ (x₀ := 0) ?_ (R := R) ?_ ?_ ?_
  · ext x
    simp only [mem_molpX_iff, Set.mem_ofPred_eq, Sum.forall, g, c, Sum.elim_inl, Sum.elim_inr,
      neg_le]
    exact ⟨fun ⟨hG, hbox⟩ ↦ ⟨hG, fun j ↦ (hbox j).1, fun j ↦ (hbox j).2⟩,
      fun ⟨hG, hlow, hup⟩ ↦ ⟨hG, fun j ↦ ⟨hlow j, hup j⟩⟩⟩
  · rintro (i | j | j) <;>
      [exact continuous_mulVec_coord G i; exact (coord_cont j).neg; exact coord_cont j]
  · rintro (i | j | j) <;> dsimp [g]
    · exact convexOn_mulVec_coord G i
    · exact convexOn_affine (fun x ↦ -x j) fun x y a b _ ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · exact convexOn_affine (fun x ↦ x j) fun x y a b _ ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · rintro (i | j | j) <;> dsimp [g, c]
    · simpa using hb i
    · norm_num
    · norm_num
  · intro x hx; obtain ⟨_, hbox⟩ := mem_molpX_iff.mp hx
    have hsum_le : ∑ j : Fin (2 * q), x j ^ 2 ≤ ((2 * q : ℕ) : ℝ) * 100 ^ 2 := by
      simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        (by nlinarith [(hbox j).1, (hbox j).2] : x j ^ 2 ≤ 100 ^ 2)
    exact norm_le_of_sq_le (by positivity)
      (hsum_le.trans (by dsimp [R]; nlinarith [Nat.cast_nonneg (α := ℝ) (2 * q)]))
  · intro j; simpa only [molpGamma_def, WithLp.ofLp_toLp] using continuous_mulVec_coord F j
  · intro j; simpa only [molpGamma_def, WithLp.ofLp_toLp] using convexOn_mulVec_coord F j

/-- Concrete integer objective matrix `F ∈ ℝ^{3 × 6}` for the `q = 3` `MOLP` benchmark. -/
def molpThreeF : Matrix (Fin 3) (Fin (2 * 3)) ℝ :=
  Matrix.of fun i j ↦ if j.val = i.val then 10 else if j.val = i.val + 3 then -5 else
    (i.val : ℝ) - (j.val : ℝ)
/-- Definitional equality for `ConvexVectorOpt.molpThreeF`. -/
lemma molpThreeF_def :
    molpThreeF = Matrix.of (fun i j ↦ if j.val = i.val then 10
      else if j.val = i.val + 3 then -5 else (i.val : ℝ) - (j.val : ℝ)) := rfl

/-- Concrete integer constraint matrix `G ∈ ℝ^{12 × 6}` for the `q = 3` `MOLP` benchmark. -/
def molpThreeG : Matrix (Fin (4 * 3)) (Fin (2 * 3)) ℝ :=
  Matrix.of fun i j ↦ if i.val % 6 = j.val then (if i.val < 6 then 1 else -1)
    else ((i.val + j.val : ℕ) : ℝ) - 4
/-- Definitional equality for `ConvexVectorOpt.molpThreeG`. -/
lemma molpThreeG_def :
    molpThreeG = Matrix.of (fun i j ↦ if i.val % 6 = j.val then (if i.val < 6 then 1 else -1)
      else ((i.val + j.val : ℕ) : ℝ) - 4) := rfl

/-- Concrete positive integer right-hand side vector `b ∈ {1, …, 10}^{12}` for the `q = 3` `MOLP`
benchmark. -/
def molpThreeB : Fin (4 * 3) → ℝ := fun i ↦ ((i.val % 10 : ℕ) : ℝ) + 1
/-- Definitional equality for `ConvexVectorOpt.molpThreeB`. -/
lemma molpThreeB_def : molpThreeB = fun i ↦ ((i.val % 10 : ℕ) : ℝ) + 1 := rfl

/-- The concrete `q = 3` `MOLP` benchmark `(molpThreeF, molpThreeG, molpThreeB)` satisfies all
standing CVOP hypotheses. -/
theorem molpThree_standingAssumptions :
    StandingAssumptions (ProperCone.nonnegOrthant (Fin 3))
      (molpX molpThreeG molpThreeB) (molpGamma molpThreeF) :=
  molp_standingAssumptions (by norm_num) molpThreeF molpThreeG fun i ↦ by
    rw [molpThreeB_def]; positivity

end MolpProblem

/-! ### 6. MOP7 Benchmark (`n = 2`, `q = 3`) -/

section Mop7Problem

/-- Box feasible set `[-5, 5]²` in `EuclideanSpace ℝ (Fin 2)` for the `MOP7` CVOP benchmark. -/
def mop7X : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, -5 ≤ x i ∧ x i ≤ 5}
/-- Definitional equality for `ConvexVectorOpt.mop7X`. -/
lemma mop7X_def : mop7X = {x | ∀ i, -5 ≤ x i ∧ x i ≤ 5} := rfl
/-- Membership criterion for `ConvexVectorOpt.mop7X`. -/
@[simp, grind =] lemma mem_mop7X_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ mop7X ↔ ∀ i, -5 ≤ x i ∧ x i ≤ 5 := .rfl

/-- Convex quadratic three-objective map of the `MOP7` CVOP benchmark on `[-5, 5]²`. -/
noncomputable def mop7Gamma (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(1 / 2 : ℝ) * (x 0 - 2) ^ 2 + (1 / 13 : ℝ) * (x 1 + 1) ^ 2 + 3,
      (1 / 36 : ℝ) * (x 0 + x 1 - 3) ^ 2 + (1 / 8 : ℝ) * (-x 0 + x 1 + 2) ^ 2 - 17,
      (1 / 175 : ℝ) * (x 0 + 2 * x 1 - 1) ^ 2 + (1 / 17 : ℝ) * (-x 0 + 2 * x 1) ^ 2 - 13]
/-- Definitional equality for `ConvexVectorOpt.mop7Gamma`. -/
lemma mop7Gamma_def (x : EuclideanSpace ℝ (Fin 2)) :
    mop7Gamma x = WithLp.toLp 2
      ![(1 / 2 : ℝ) * (x 0 - 2) ^ 2 + (1 / 13 : ℝ) * (x 1 + 1) ^ 2 + 3,
        (1 / 36 : ℝ) * (x 0 + x 1 - 3) ^ 2 + (1 / 8 : ℝ) * (-x 0 + x 1 + 2) ^ 2 - 17,
        (1 / 175 : ℝ) * (x 0 + 2 * x 1 - 1) ^ 2 + (1 / 17 : ℝ) * (-x 0 + 2 * x 1) ^ 2 - 13] :=
  rfl

/-- The `MOP7` CVOP benchmark (`n = 2`, `q = 3`) satisfies all standing hypotheses with respect to
`ProperCone.nonnegOrthant (Fin 3)`. -/
theorem mop7_standingAssumptions :
    StandingAssumptions (ProperCone.nonnegOrthant (Fin 3)) mop7X mop7Gamma := by
  rw [mop7X_def]
  have h0 := coord_cont (n := 2) 0; have h1 := coord_cont (n := 2) 1
  refine standingAssumptions_box5_fin2 ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [mop7Gamma] <;> fun_prop
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    exact ⟨convexOn_quad_pair (a₁ := 1) (b₁ := 0) (d₁ := -2) (a₂ := 0) (b₂ := 1) (d₂ := 1)
        (k := 3) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 13)
        fun _ ↦ by dsimp [mop7Gamma]; ring,
      convexOn_quad_pair (a₁ := 1) (b₁ := 1) (d₁ := -3) (a₂ := -1) (b₂ := 1) (d₂ := 2)
        (k := -17) (by norm_num : (0 : ℝ) ≤ 1 / 36) (by norm_num : (0 : ℝ) ≤ 1 / 8)
        fun _ ↦ by dsimp [mop7Gamma]; ring,
      convexOn_quad_pair (a₁ := 1) (b₁ := 2) (d₁ := -1) (a₂ := -1) (b₂ := 2) (d₂ := 0)
        (k := -13) (by norm_num : (0 : ℝ) ≤ 1 / 175) (by norm_num : (0 : ℝ) ≤ 1 / 17)
        fun _ ↦ by dsimp [mop7Gamma]; ring⟩

end Mop7Problem

/-! ### 7. AP1 (Ansary–Panda) Benchmark (`n = 2`, `q = 3`) -/

section Ap1Problem

/-- Box feasible set `[-5, 5]²` in `EuclideanSpace ℝ (Fin 2)` for the `AP1` CVOP benchmark. -/
def ap1X : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, -5 ≤ x i ∧ x i ≤ 5}
/-- Definitional equality for `ConvexVectorOpt.ap1X`. -/
lemma ap1X_def : ap1X = {x | ∀ i, -5 ≤ x i ∧ x i ≤ 5} := rfl
/-- Membership criterion for `ConvexVectorOpt.ap1X`. -/
@[simp, grind =] lemma mem_ap1X_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ap1X ↔ ∀ i, -5 ≤ x i ∧ x i ≤ 5 := .rfl

/-- Quartic-exponential three-objective map of the `AP1` CVOP benchmark on `[-5, 5]²`. -/
noncomputable def ap1Gamma (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(1 / 4 : ℝ) * ((x 0 - 1) ^ 4 + 2 * (x 1 - 2) ^ 4),
      Real.exp ((x 0 + x 1) / 2) + x 0 ^ 2 + x 1 ^ 2,
      (1 / 6 : ℝ) * (Real.exp (-x 0) + 2 * Real.exp (-x 1))]
/-- Definitional equality for `ConvexVectorOpt.ap1Gamma`. -/
lemma ap1Gamma_def (x : EuclideanSpace ℝ (Fin 2)) :
    ap1Gamma x = WithLp.toLp 2
      ![(1 / 4 : ℝ) * ((x 0 - 1) ^ 4 + 2 * (x 1 - 2) ^ 4),
        Real.exp ((x 0 + x 1) / 2) + x 0 ^ 2 + x 1 ^ 2,
        (1 / 6 : ℝ) * (Real.exp (-x 0) + 2 * Real.exp (-x 1))] :=
  rfl

/-- The `AP1` CVOP benchmark (`n = 2`, `q = 3`) satisfies all standing hypotheses with respect to
`ProperCone.nonnegOrthant (Fin 3)`. -/
theorem ap1_standingAssumptions :
    StandingAssumptions (ProperCone.nonnegOrthant (Fin 3)) ap1X ap1Gamma := by
  rw [ap1X_def]
  have hc0 := coord_cont (n := 2) 0; have hc1 := coord_cont (n := 2) 1
  refine standingAssumptions_box5_fin2 ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [ap1Gamma] <;> fun_prop
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [ap1Gamma]
    · exact convexOn_mul_const_univ (by norm_num) (convexOn_add_univ
        (convexOn_pow4_lin2 1 0 (-1) fun _ ↦ by ring)
        (convexOn_mul_const_univ (by norm_num) (convexOn_pow4_lin2 0 1 (-2) fun _ ↦ by ring)))
    · have hexp : ConvexOn ℝ Set.univ
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp ((x 0 + x 1) / 2)) :=
        convexOn_exp_lin2 (1 / 2) (1 / 2) 0 fun _ ↦ by congr 1; ring
      have hsq : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 2) :=
        convexOn_quad_pair (a₁ := 1) (b₁ := 0) (d₁ := 0) (a₂ := 0) (b₂ := 1) (d₂ := 0)
          (k := 0) zero_le_one zero_le_one fun _ ↦ by ring
      simpa only [add_assoc] using convexOn_add_univ hexp hsq
    · exact convexOn_mul_const_univ (by norm_num) (convexOn_add_univ
        (convexOn_exp_lin2 (-1) 0 0 fun _ ↦ by congr 1; ring)
        (convexOn_mul_const_univ (by norm_num)
          (convexOn_exp_lin2 0 (-1) 0 fun _ ↦ by congr 1; ring)))

end Ap1Problem

/-! ### 8. End-to-End Convergence & Termination Instantiations on `Ball` (`q = 2`) -/

section BallTwoInstantiations

/-- Compact convex upper-image slice
`upperImage (ProperCone.nonnegOrthant (Fin 2)) (ballX 2) (ballGamma 2) ∩ {y | ⟨(1, 1), y⟩ ≤ 4}`
for the `2`-dimensional `Ball` benchmark. -/
noncomputable def ballSliceTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  upperImage (ProperCone.nonnegOrthant (Fin 2)) (ballX 2) (ballGamma 2) ∩
    {y | inner ℝ (WithLp.toLp 2 ![1, 1]) y ≤ 4}
/-- Definitional equality for `ConvexVectorOpt.ballSliceTwo`. -/
lemma ballSliceTwo_def :
    ballSliceTwo =
      upperImage (ProperCone.nonnegOrthant (Fin 2)) (ballX 2) (ballGamma 2) ∩
        {y | inner ℝ (WithLp.toLp 2 ![1, 1]) y ≤ 4} := rfl

/-- Initial circumscribed simplex `conv{(0, 0), (4, 0), (0, 4)}` enclosing `ballSliceTwo`. -/
def ballP0Two : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ ({WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![0, 4]} : Set _)
/-- Definitional equality for `ConvexVectorOpt.ballP0Two`. -/
lemma ballP0Two_def :
    ballP0Two = convexHull ℝ
      ({WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![0, 4]} : Set _) := rfl

/-- The initial outer approximation `ballP0Two` is a convex polytope. -/
theorem isPolytope_ballP0Two : Convex.IsPolytope ballP0Two := by
  rw [ballP0Two_def]
  exact ⟨{WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![0, 4]}, by simp⟩

private lemma inner_ones_fin2 (y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (WithLp.toLp 2 ![1, 1]) y = y 0 + y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Real.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma abs_sub_one_le_dist_ballCenter (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |y i - 1| ≤ dist y (ballCenter 2) := by
  rw [dist_eq_norm]; simpa [ballCenter_def, Real.norm_eq_abs] using
    PiLp.norm_apply_le (y - ballCenter 2) i

private lemma eq_fin2 {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by ext i; fin_cases i <;> assumption

/-- The upper-image slice `ballSliceTwo` is contained in the circumscribed simplex `ballP0Two`. -/
theorem ballSliceTwo_subset_ballP0Two : ballSliceTwo ⊆ ballP0Two := by
  intro y hy; rw [ballSliceTwo_def] at hy
  obtain ⟨x, hxX, hle⟩ := mem_upperImage_iff_exists_coneLe.mp hy.1
  rw [coneLe_nonnegOrthant_iff] at hle; rw [mem_ballX_iff] at hxX
  have hx0 := (abs_sub_one_le_dist_ballCenter x 0).trans hxX
  have hx1 := (abs_sub_one_le_dist_ballCenter x 1).trans hxX
  have hy0 : 0 ≤ y 0 := (by linarith [(abs_le.mp hx0).1] : 0 ≤ x 0).trans (by simpa using hle 0)
  have hy1 : 0 ≤ y 1 := (by linarith [(abs_le.mp hx1).1] : 0 ≤ x 1).trans (by simpa using hle 1)
  have hsum : y 0 + y 1 ≤ 4 := by have h := hy.2; rwa [Set.mem_ofPred_eq, inner_ones_fin2] at h
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![0, 4]}
  have hconv := convex_convexHull ℝ S
  have hv₀ : WithLp.toLp 2 ![0, 0] ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
  have hv₁ : WithLp.toLp 2 ![4, 0] ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
  have hv₂ : WithLp.toLp 2 ![0, 4] ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
  rw [ballP0Two_def]; change y ∈ convexHull ℝ S
  by_cases hy01 : y 0 + y 1 = 0
  · have hy_eq : y = WithLp.toLp 2 ![0, 0] :=
      eq_fin2 (by change y 0 = 0; linarith) (by change y 1 = 0; linarith)
    rwa [hy_eq]
  · have hpos : 0 < y 0 + y 1 := lt_of_le_of_ne (add_nonneg hy0 hy1) (Ne.symm hy01)
    let p₁₂ : EuclideanSpace ℝ (Fin 2) :=
      (y 0 / (y 0 + y 1)) • WithLp.toLp 2 ![4, 0] + (y 1 / (y 0 + y 1)) • WithLp.toLp 2 ![0, 4]
    have hp₁₂ := hconv hv₁ hv₂ (div_nonneg hy0 hpos.le) (div_nonneg hy1 hpos.le) (by field_simp)
    have hcomb := hconv (x := WithLp.toLp 2 ![0, 0]) hv₀ hp₁₂
      (a := (4 - (y 0 + y 1)) / 4) (b := (y 0 + y 1) / 4) (by linarith) (by positivity) (by ring)
    have heq : ((4 - (y 0 + y 1)) / 4) • WithLp.toLp 2 ![0, 0] + ((y 0 + y 1) / 4) • p₁₂ = y :=
      eq_fin2 (by simp only [p₁₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  change _ * 0 + _ * (_ * 4 + _ * 0) = y 0; field_simp; ring)
              (by simp only [p₁₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  change _ * 0 + _ * (_ * 0 + _ * 4) = y 1; field_simp; ring)
    rwa [← heq]

/-- `ballSliceTwo` is a valid compact convex upper-image slice with nonempty interior for the
`2`-dimensional `Ball` benchmark. -/
theorem isUpperImageSlice_ballTwo :
    IsUpperImageSlice (ProperCone.nonnegOrthant (Fin 2)) (ballX 2) (ballGamma 2) ballSliceTwo := by
  have hStand := ball_standingAssumptions (q := 2) le_rfl
  rw [isUpperImageSlice_iff]
  refine ⟨⟨WithLp.toLp 2 ![1, 1], 4, ballSliceTwo_def⟩, ?_, ?_, ?_⟩
  · refine isPolytope_ballP0Two.isCompact.of_isClosed_subset ?_ ballSliceTwo_subset_ballP0Two
    rw [ballSliceTwo_def]
    exact (isClosed_upperImage _ hStand.isCompact_X hStand.continuousOn_Gamma).inter
      (isClosed_le (continuous_const.inner continuous_id) continuous_const)
  · rw [ballSliceTwo_def]
    exact (convex_upperImage hStand.convex_X hStand.isConeConvexOn_Gamma).inter
      ((convex_Iic 4).linear_preimage (innerSL ℝ (WithLp.toLp 2 ![1, 1])).toLinearMap)
  · have hball : Metric.ball (ballCenter 2) (1 / 2) ⊆ ballSliceTwo := fun y hy ↦ by
      rw [Metric.mem_ball] at hy; rw [ballSliceTwo_def]
      refine ⟨image_subset_upperImage _ _ _ ⟨y, mem_ballX_iff.mpr (by linarith), rfl⟩, ?_⟩
      rw [Set.mem_ofPred_eq, inner_ones_fin2]
      have h0 := (abs_sub_one_le_dist_ballCenter y 0).trans_lt hy
      have h1 := (abs_sub_one_le_dist_ballCenter y 1).trans_lt hy
      linarith [(abs_lt.mp h0).2, (abs_lt.mp h1).2]
    exact ⟨ballCenter 2,
      interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))⟩

/-- Direct instantiation of `ConvexVectorOpt.seqNormMinSeq_isHSequence_two_cvop` on the `q = 2`
`Ball` benchmark `(ballSliceTwo, ballP0Two)`: the Euclidean sequential algorithm generates an
$H(1, \mathrm{ballSliceTwo})$-sequence with exact per-step Hausdorff progress. -/
theorem ballTwo_seqNormMinSeq_isHSequence :
    IsHSequence 1 ballSliceTwo (seqNormMinSeq 2 ballSliceTwo ballP0Two) ∧
      ∀ k, Metric.hausdorffDist (seqNormMinSeq 2 ballSliceTwo ballP0Two k)
            (seqNormMinSeq 2 ballSliceTwo ballP0Two (k + 1)) =
          Metric.hausdorffDist (seqNormMinSeq 2 ballSliceTwo ballP0Two k) ballSliceTwo ∧
        Metric.hausdorffDist (seqNormMinSeq 2 ballSliceTwo ballP0Two k) ballSliceTwo =
          ‖subproblemDev 2 ballSliceTwo
            (argMaxVertex 2 ballSliceTwo (seqNormMinSeq 2 ballSliceTwo ballP0Two k))‖ :=
  seqNormMinSeq_isHSequence_two_cvop
    isUpperImageSlice_ballTwo isPolytope_ballP0Two ballSliceTwo_subset_ballP0Two

/-- Direct instantiation of `ConvexVectorOpt.seqNormMinSeq_rate_cvop` on the `q = 2` `Ball`
benchmark `(ballSliceTwo, ballP0Two)`: for every `1 < p`, `seqNormMinSeq p ballSliceTwo ballP0Two`
converges in Hausdorff distance at rate $O(k^{-2})$. -/
theorem ballTwo_seqNormMinSeq_rate {p : ℝ} (hp : 1 < p) :
    ∃ c > 0, ∀ k : ℕ, 1 ≤ k →
      Metric.hausdorffDist (seqNormMinSeq p ballSliceTwo ballP0Two k) ballSliceTwo ≤
        c * (k : ℝ) ^ ((2 : ℝ) / (1 - (2 : ℝ))) :=
  seqNormMinSeq_rate_cvop hp (ball_standingAssumptions le_rfl)
    isUpperImageSlice_ballTwo isPolytope_ballP0Two ballSliceTwo_subset_ballP0Two

/-- Direct instantiation of `ConvexVectorOpt.parallelNormMinSeq_isHSequence_two_cvop` on the
`q = 2` `Ball` benchmark `(ballSliceTwo, ballP0Two)` for any positive worker count `1 ≤ W`. -/
theorem ballTwo_parallelNormMinSeq_isHSequence {W : ℕ} (hW : 1 ≤ W) :
    IsHSequence 1 ballSliceTwo (parallelNormMinSeq W 2 ballSliceTwo ballP0Two) ∧
      (∀ k, Metric.hausdorffDist (parallelNormMinSeq W 2 ballSliceTwo ballP0Two k)
            (parallelNormMinSeq W 2 ballSliceTwo ballP0Two (k + 1)) =
          Metric.hausdorffDist (parallelNormMinSeq W 2 ballSliceTwo ballP0Two k) ballSliceTwo ∧
        Metric.hausdorffDist (parallelNormMinSeq W 2 ballSliceTwo ballP0Two k) ballSliceTwo =
          ‖subproblemDev 2 ballSliceTwo
            (parallelArgMaxVertex W 2 ballSliceTwo
              (parallelNormMinSeq W 2 ballSliceTwo ballP0Two k))‖) ∧
      parallelNormMinSeq W 2 ballSliceTwo ballP0Two =
        seqNormMinSeq 2 ballSliceTwo ballP0Two :=
  parallelNormMinSeq_isHSequence_two_cvop hW
    isUpperImageSlice_ballTwo isPolytope_ballP0Two ballSliceTwo_subset_ballP0Two

/-- Direct instantiation of `ConvexVectorOpt.batchNormMinSeq_rate_cvop` on the `q = 2` `Ball`
benchmark `(ballSliceTwo, ballP0Two)` with batch size `K = 3` and non-Euclidean $\ell_{3/2}$
subproblem norm (`p = 3 / 2`), yielding the $O(k^{-2})$ Hausdorff rate. -/
theorem ballTwo_batchNormMinSeq_rate_three_halves :
    ∃ c > 0, ∀ k : ℕ, 1 ≤ k →
      Metric.hausdorffDist (batchNormMinSeq 3 (3 / 2) 0 ballSliceTwo ballP0Two k) ballSliceTwo ≤
        c * (k : ℝ) ^ ((2 : ℝ) / (1 - (2 : ℝ))) :=
  batchNormMinSeq_rate_cvop (by norm_num) (by norm_num) (ball_standingAssumptions le_rfl)
    isUpperImageSlice_ballTwo isPolytope_ballP0Two ballSliceTwo_subset_ballP0Two

/-- Direct instantiation of `ConvexVectorOpt.batchNormMinSeq_rate_cvop` on the `q = 2` `Ball`
benchmark `(ballSliceTwo, ballP0Two)` with batch size `K = 3` and Euclidean subproblem norm
(`p = 2`), yielding the $O(k^{-2})$ Hausdorff rate. -/
theorem ballTwo_batchNormMinSeq_rate_two :
    ∃ c > 0, ∀ k : ℕ, 1 ≤ k →
      Metric.hausdorffDist (batchNormMinSeq 3 2 0 ballSliceTwo ballP0Two k) ballSliceTwo ≤
        c * (k : ℝ) ^ ((2 : ℝ) / (1 - (2 : ℝ))) :=
  batchNormMinSeq_rate_cvop (by norm_num) (by norm_num) (ball_standingAssumptions le_rfl)
    isUpperImageSlice_ballTwo isPolytope_ballP0Two ballSliceTwo_subset_ballP0Two

/-- Direct instantiation of `ConvexVectorOpt.batchNormMinAlg_le_and_termination` on the `q = 2`
`Ball` benchmark `(ballSliceTwo, ballP0Two)` (`K = 3`, `p = 2`) for any positive tolerance
`0 < ε`, giving both the pre-stopping $O(k^{-2})$ rate and finite termination within `ε`. -/
theorem ballTwo_batchNormMinAlg_le_and_termination {ε : ℝ} (hε : 0 < ε) :
    (∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      (∀ j < k, (eligibleVertices 2 ε ballSliceTwo
        (batchNormMinSeq 3 2 ε ballSliceTwo ballP0Two j)).Nonempty) →
      Metric.hausdorffDist (batchNormMinSeq 3 2 ε ballSliceTwo ballP0Two k) ballSliceTwo ≤
        C * (k : ℝ) ^ ((2 : ℝ) / (1 - (2 : ℝ)))) ∧
      ∃ k, lpHausdorffDist 2 (batchNormMinSeq 3 2 ε ballSliceTwo ballP0Two k) ballSliceTwo ≤ ε ∧
        eligibleVertices 2 ε ballSliceTwo (batchNormMinSeq 3 2 ε ballSliceTwo ballP0Two k) = ∅ ∧
        ∀ m, k ≤ m → batchNormMinSeq 3 2 ε ballSliceTwo ballP0Two m =
          batchNormMinSeq 3 2 ε ballSliceTwo ballP0Two k := by
  have hSlice := isUpperImageSlice_ballTwo
  exact batchNormMinAlg_le_and_termination (ball_standingAssumptions (q := 2) le_rfl).two_le
    (by norm_num) (by norm_num) hε hSlice.isCompact hSlice.nonempty hSlice.convex
    hSlice.nonempty_interior isPolytope_ballP0Two ballSliceTwo_subset_ballP0Two

end BallTwoInstantiations

end Papers.arxiv_2606_05617.ConvexVectorOpt

end
