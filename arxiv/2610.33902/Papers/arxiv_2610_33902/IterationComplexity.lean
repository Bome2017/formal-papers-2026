module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Hough, Stephen A. Vavasis,
   "Ellipsoid Separation in Data-Dependent Time via Infimal Displacement Vectors",
   arXiv:2610.33902, https://arxiv.org/abs/2610.33902. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33902.PDHGAndFISTA

import Mathlib.Topology.Order.IntermediateValue

/-!
# Data-Dependent Iteration Complexity Bound for FISTA on Ellipsoid Separation

Formalization of Section  of Hough & Vavasis (`arXiv:2610.33902`):

1. **Simplex projection and `ℓ¹` residual identity**:
   `Papers.arxiv_2610_33902.simplexProj` and
   `Papers.arxiv_2610_33902.sum_abs_sub_simplexProj_eq`, proving via the water-filling
   threshold `λ̂_i = max (λ^*_i - θ) 0` that `‖λ^* - λ̂‖₁ = |1 - eᵀ λ^*| = |s^*|` and
   `‖μ^* - μ̂‖₁ = |1 - eᵀ μ^*| = |t^*|`.
2. **Conic rescaling and `ℓ²` vector difference bound**:
   `Papers.arxiv_2610_33902.hatDualVar`,
   `Papers.arxiv_2610_33902.hatDualVar_mem_prodSOCCone`,
   `Papers.arxiv_2610_33902.norm_hatP_sub_le`, and
   `Papers.arxiv_2610_33902.norm_hatQ_sub_le`.
3. **Slab-width geometric lower bound**:
   `Papers.arxiv_2610_33902.hullDist_le_three_mul_norm_espIdvDual`, proving
   `δ_A ≤ 3 ‖v_D‖`.
4. **Data-dependent approximate separation and finite-time
   FISTA complexity (`esp.tex:579-617`)**:
   `Papers.arxiv_2610_33902.residual_data_sep_bound` and
   `Papers.arxiv_2610_33902.fista_iteration_complexity`, proving that FISTA initialized at
   `x₀ = 0` yields a strict separating hyperplane in at most
   `⌈108 √(6(j + l)) / δ_A^2⌉` iterations.

## Source correspondence

From `esp.tex` (`arXiv:2610.33902`,
Section ):
- : `simplexProj`, `simplexProj_nonneg`, `sum_simplexProj_eq_one`,
  `forall_inner_sub_simplexProj_le_zero`, `sum_abs_sub_simplexProj_eq`,
  `sum_abs_sub_hatLambda_eq`, `sum_abs_sub_hatMu_eq`.
- : `hatDualVar`, `hatDualVar_mem_prodSOCCone`, `norm_hatP_sub_le`,
  `norm_hatQ_sub_le`.
- : `hullDist_le_three_mul_norm_espIdvDual`.
- : `residual_data_sep_bound`.
- `esp.tex:579-617` (Main complexity theorem): `fista_iteration_complexity`,
  `exists_fista_strictSeparator_le_ceil`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2610_33902

/-! ### Euclidean projection onto the standard simplex -/

section SimplexProjection

private def waterSum {t : ℕ} (y : EuclideanSpace ℝ (Fin t)) (θ : ℝ) : ℝ :=
  ∑ i : Fin t, max (y.ofLp i - θ) 0

private lemma continuous_waterSum {t : ℕ} (y : EuclideanSpace ℝ (Fin t)) :
    Continuous (waterSum y) := by
  unfold waterSum
  fun_prop

private lemma exists_waterSum_eq_one {t : ℕ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin t)) :
    ∃ θ : ℝ, waterSum y θ = 1 := by
  have hne : (Finset.univ : Finset (Fin t)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp ht)
  let i₀ : Fin t := ⟨0, ht⟩
  let θLo : ℝ := y.ofLp i₀ - 1
  let θHi : ℝ := Finset.univ.sup' hne (fun i ↦ y.ofLp i) + 1
  have hLo : 1 ≤ waterSum y θLo := by
    have hterm : max (y.ofLp i₀ - θLo) 0 = 1 := by
      simp only [θLo, sub_sub_cancel]
      norm_num
    calc (1 : ℝ) = max (y.ofLp i₀ - θLo) 0 := hterm.symm
      _ ≤ ∑ i : Fin t, max (y.ofLp i - θLo) 0 :=
          Finset.single_le_sum (f := fun i : Fin t ↦ max (y.ofLp i - θLo) 0)
            (fun i _ ↦ le_max_right _ _) (Finset.mem_univ i₀)
  have hHi : waterSum y θHi ≤ 1 := by
    have hzero : waterSum y θHi = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ max_eq_right ?_
      have hsup : y.ofLp i ≤ Finset.univ.sup' hne (fun k ↦ y.ofLp k) :=
        Finset.le_sup' (fun k ↦ y.ofLp k) (Finset.mem_univ i)
      dsimp only [θHi]
      linarith
    linarith
  have hθ_le : θLo ≤ θHi := by
    have hsup : y.ofLp i₀ ≤ Finset.univ.sup' hne (fun k ↦ y.ofLp k) :=
      Finset.le_sup' (fun k ↦ y.ofLp k) (Finset.mem_univ i₀)
    dsimp only [θLo, θHi]
    linarith
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' hθ_le (continuous_waterSum y).continuousOn ⟨hHi, hLo⟩
  exact ⟨θ, hθ⟩

private def simplexThreshold {t : ℕ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin t)) : ℝ :=
  Classical.choose (exists_waterSum_eq_one ht y)

private lemma waterSum_simplexThreshold {t : ℕ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin t)) :
    waterSum y (simplexThreshold ht y) = 1 :=
  Classical.choose_spec (exists_waterSum_eq_one ht y)

/-- Euclidean projection `proj_{Δ^t}(y)` onto the standard simplex
`{z | ∀ i, 0 ≤ z_i ∧ ∑ i, z_i = 1}`, computed via water-filling
`(proj_{Δ^t}(y))_i = max (y_i - θ) 0`. -/
def simplexProj {t : ℕ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin t)) :
    EuclideanSpace ℝ (Fin t) :=
  WithLp.toLp 2 fun i : Fin t ↦ max (y.ofLp i - simplexThreshold ht y) 0

private lemma simplexProj_ofLp_eq {t : ℕ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin t)) (i : Fin t) :
    (simplexProj ht y).ofLp i = max (y.ofLp i - simplexThreshold ht y) 0 := rfl

/-- Water-filling representation of `simplexProj ht y`: there exists a scalar threshold `θ`
such that `(simplexProj ht y)_i = max (y_i - θ) 0` for all `i`. -/
theorem exists_theta_simplexProj {t : ℕ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin t)) :
    ∃ θ : ℝ, ∀ i : Fin t, (simplexProj ht y).ofLp i = max (y.ofLp i - θ) 0 :=
  ⟨simplexThreshold ht y, fun _ ↦ rfl⟩

/-- Every coordinate of `simplexProj ht y` is nonnegative. -/
theorem simplexProj_nonneg {t : ℕ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin t)) (i : Fin t) :
    0 ≤ (simplexProj ht y).ofLp i :=
  le_max_right _ _

/-- The coordinates of `simplexProj ht y` sum to `1`. -/
theorem sum_simplexProj_eq_one {t : ℕ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin t)) :
    ∑ i : Fin t, (simplexProj ht y).ofLp i = 1 :=
  waterSum_simplexThreshold ht y

/-- First-order variational inequality characterizing `simplexProj ht y` as the unique Euclidean
projection of `y` onto the probability simplex `{z | (∀ i, 0 ≤ z_i) ∧ ∑ i, z_i = 1}`. -/
theorem forall_inner_sub_simplexProj_le_zero {t : ℕ} (ht : 0 < t)
    (y : EuclideanSpace ℝ (Fin t)) {z : EuclideanSpace ℝ (Fin t)}
    (hz0 : ∀ i : Fin t, 0 ≤ z.ofLp i) (hz1 : ∑ i : Fin t, z.ofLp i = 1) :
    inner ℝ (y - simplexProj ht y) (z - simplexProj ht y) ≤ 0 := by
  let θ := simplexThreshold ht y
  rw [PiLp.inner_apply]
  have hterm : ∀ i : Fin t,
      inner ℝ ((y - simplexProj ht y).ofLp i) ((z - simplexProj ht y).ofLp i) ≤
        θ * (z.ofLp i - (simplexProj ht y).ofLp i) := by
    intro i
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, simplexProj_ofLp_eq]
    by_cases hpos : 0 ≤ y.ofLp i - θ
    · have hmax : max (y.ofLp i - θ) 0 = y.ofLp i - θ := max_eq_left hpos
      rw [hmax]
      have hid : (z.ofLp i - (y.ofLp i - θ)) * (y.ofLp i - (y.ofLp i - θ)) =
          θ * (z.ofLp i - (y.ofLp i - θ)) := by ring
      exact hid.le
    · push Not at hpos
      have hmax : max (y.ofLp i - θ) 0 = 0 := max_eq_right hpos.le
      rw [hmax, sub_zero, sub_zero]
      have hzi : 0 ≤ z.ofLp i := hz0 i
      nlinarith
  calc ∑ i : Fin t, inner ℝ ((y - simplexProj ht y).ofLp i) ((z - simplexProj ht y).ofLp i)
      ≤ ∑ i : Fin t, θ * (z.ofLp i - (simplexProj ht y).ofLp i) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = θ * ((∑ i : Fin t, z.ofLp i) - ∑ i : Fin t, (simplexProj ht y).ofLp i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ = θ * (1 - 1) := by rw [hz1, sum_simplexProj_eq_one ht y]
    _ = 0 := by ring

/-- Lemma 2: for any `y` with nonnegative coordinates, the `ℓ¹`
distance from `y` to its simplex projection `simplexProj ht y` equals `|1 - ∑ i, y_i|`. -/
theorem sum_abs_sub_simplexProj_eq {t : ℕ} (ht : 0 < t)
    {y : EuclideanSpace ℝ (Fin t)} (hy : ∀ i : Fin t, 0 ≤ y.ofLp i) :
    ∑ i : Fin t, |y.ofLp i - (simplexProj ht y).ofLp i| = |1 - ∑ i : Fin t, y.ofLp i| := by
  let θ := simplexThreshold ht y
  by_cases hθ : 0 ≤ θ
  · have hle : ∀ i : Fin t, (simplexProj ht y).ofLp i ≤ y.ofLp i := by
      intro i
      rw [simplexProj_ofLp_eq]
      exact max_le (sub_le_self _ hθ) (hy i)
    have hsum_le : 1 ≤ ∑ i : Fin t, y.ofLp i := by
      rw [← sum_simplexProj_eq_one ht y]
      exact Finset.sum_le_sum fun i _ ↦ hle i
    have h1 : ∑ i : Fin t, |y.ofLp i - (simplexProj ht y).ofLp i| =
        (∑ i : Fin t, y.ofLp i) - 1 := by
      calc ∑ i : Fin t, |y.ofLp i - (simplexProj ht y).ofLp i|
          = ∑ i : Fin t, (y.ofLp i - (simplexProj ht y).ofLp i) :=
            Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (sub_nonneg.mpr (hle i))
        _ = (∑ i : Fin t, y.ofLp i) - ∑ i : Fin t, (simplexProj ht y).ofLp i := by
            rw [Finset.sum_sub_distrib]
        _ = (∑ i : Fin t, y.ofLp i) - 1 := by rw [sum_simplexProj_eq_one ht y]
    have h2 : |1 - ∑ i : Fin t, y.ofLp i| = (∑ i : Fin t, y.ofLp i) - 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hsum_le), neg_sub]
    rw [h1, h2]
  · push Not at hθ
    have hge : ∀ i : Fin t, y.ofLp i ≤ (simplexProj ht y).ofLp i := by
      intro i
      rw [simplexProj_ofLp_eq]
      have hlt : y.ofLp i < y.ofLp i - θ := by linarith
      exact le_max_of_le_left hlt.le
    have hsum_ge : ∑ i : Fin t, y.ofLp i ≤ 1 := by
      rw [← sum_simplexProj_eq_one ht y]
      exact Finset.sum_le_sum fun i _ ↦ hge i
    have h1 : ∑ i : Fin t, |y.ofLp i - (simplexProj ht y).ofLp i| =
        1 - ∑ i : Fin t, y.ofLp i := by
      calc ∑ i : Fin t, |y.ofLp i - (simplexProj ht y).ofLp i|
          = ∑ i : Fin t, ((simplexProj ht y).ofLp i - y.ofLp i) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [abs_of_nonpos (sub_nonpos.mpr (hge i)), neg_sub]
        _ = (∑ i : Fin t, (simplexProj ht y).ofLp i) - ∑ i : Fin t, y.ofLp i := by
            rw [Finset.sum_sub_distrib]
        _ = 1 - ∑ i : Fin t, y.ofLp i := by rw [sum_simplexProj_eq_one ht y]
    have h2 : |1 - ∑ i : Fin t, y.ofLp i| = 1 - ∑ i : Fin t, y.ofLp i :=
      abs_of_nonneg (sub_nonneg.mpr hsum_ge)
    rw [h1, h2]

end SimplexProjection

/-! ### Conic rescaling `x̂`, `ℓ²` difference bounds, and slab width -/

section SlabWidthAndComplexity

/-- Extract the scalar vector `λ = (λ_1, …, λ_j)` from `x : DualVar d j l`. -/
def dualLambdaVec {d j l : ℕ} (x : DualVar d j l) : EuclideanSpace ℝ (Fin j) :=
  WithLp.toLp 2 fun i : Fin j ↦ (x.fst i).fst

/-- Extract the scalar vector `μ = (μ_1, …, μ_l)` from `x : DualVar d j l`. -/
def dualMuVec {d j l : ℕ} (x : DualVar d j l) : EuclideanSpace ℝ (Fin l) :=
  WithLp.toLp 2 fun i : Fin l ↦ (x.snd i).fst

/-- Projected simplex weights `λ̂ = proj_{Δ^j}(λ)` (`esp.tex:462`). -/
def hatLambda {d j l : ℕ} (hj : 0 < j) (x : DualVar d j l) : EuclideanSpace ℝ (Fin j) :=
  simplexProj hj (dualLambdaVec x)

/-- Projected simplex weights `μ̂ = proj_{Δ^l}(μ)` (`esp.tex:463`). -/
def hatMu {d j l : ℕ} (hl : 0 < l) (x : DualVar d j l) : EuclideanSpace ℝ (Fin l) :=
  simplexProj hl (dualMuVec x)

/-- Rescaled spatial vector `p̂_i` (`esp.tex:464-467`). -/
def hatP {d j l : ℕ} (hj : 0 < j) (x : DualVar d j l) (i : Fin j) : EuclideanSpace ℝ (Fin d) :=
  if (hatLambda hj x).ofLp i < (x.fst i).fst then
    ((hatLambda hj x).ofLp i / (x.fst i).fst) • (x.fst i).snd
  else
    (x.fst i).snd

/-- Rescaled spatial vector `q̂_i` (`esp.tex:468-471`). -/
def hatQ {d j l : ℕ} (hl : 0 < l) (x : DualVar d j l) (i : Fin l) : EuclideanSpace ℝ (Fin d) :=
  if (hatMu hl x).ofLp i < (x.snd i).fst then
    ((hatMu hl x).ofLp i / (x.snd i).fst) • (x.snd i).snd
  else
    (x.snd i).snd

/-- Feasible normalized dual conic point `x̂ = ((λ̂_i, p̂_i), (μ̂_i, q̂_i)) ∈ prodSOCCone d j l`
constructed from `x` (`esp.tex:447-473`). -/
def hatDualVar {d j l : ℕ} (hj : 0 < j) (hl : 0 < l) (x : DualVar d j l) : DualVar d j l :=
  WithLp.toLp 2
    (WithLp.toLp 2 fun i : Fin j ↦ WithLp.toLp 2 ((hatLambda hj x).ofLp i, hatP hj x i),
     WithLp.toLp 2 fun i : Fin l ↦ WithLp.toLp 2 ((hatMu hl x).ofLp i, hatQ hl x i))

@[simp, grind =]
theorem hatDualVar_fst_apply_fst {d j l : ℕ} (hj : 0 < j) (hl : 0 < l) (x : DualVar d j l)
    (i : Fin j) :
    ((hatDualVar hj hl x).fst i).fst = (hatLambda hj x).ofLp i := by
  rw [hatDualVar]
  rfl

@[simp, grind =]
theorem hatDualVar_fst_apply_snd {d j l : ℕ} (hj : 0 < j) (hl : 0 < l) (x : DualVar d j l)
    (i : Fin j) :
    ((hatDualVar hj hl x).fst i).snd = hatP hj x i := by
  rw [hatDualVar]
  rfl

@[simp, grind =]
theorem hatDualVar_snd_apply_fst {d j l : ℕ} (hj : 0 < j) (hl : 0 < l) (x : DualVar d j l)
    (i : Fin l) :
    ((hatDualVar hj hl x).snd i).fst = (hatMu hl x).ofLp i := by
  rw [hatDualVar]
  rfl

@[simp, grind =]
theorem hatDualVar_snd_apply_snd {d j l : ℕ} (hj : 0 < j) (hl : 0 < l) (x : DualVar d j l)
    (i : Fin l) :
    ((hatDualVar hj hl x).snd i).snd = hatQ hl x i := by
  rw [hatDualVar]
  rfl

/-- If `x ∈ prodSOCCone d j l`, then `hatDualVar hj hl x ∈ prodSOCCone d j l` (`esp.tex:473`). -/
theorem hatDualVar_mem_prodSOCCone {d j l : ℕ} (hj : 0 < j) (hl : 0 < l)
    {x : DualVar d j l} (hx : x ∈ prodSOCCone d j l) :
    hatDualVar hj hl x ∈ prodSOCCone d j l := by
  rw [mem_prodSOCCone_iff] at hx ⊢
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [hatDualVar_fst_apply_fst, hatDualVar_fst_apply_snd, hatP]
    split_ifs with hlt
    · have hhat_nn : 0 ≤ (hatLambda hj x).ofLp i := simplexProj_nonneg hj _ i
      have hlam_pos : 0 < (x.fst i).fst := hhat_nn.trans_lt hlt
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hhat_nn hlam_pos.le), div_mul_eq_mul_div,
        div_le_iff₀ hlam_pos]
      exact mul_le_mul_of_nonneg_left (hx.1 i) hhat_nn
    · push Not at hlt
      exact (hx.1 i).trans hlt
  · simp only [hatDualVar_snd_apply_fst, hatDualVar_snd_apply_snd, hatQ]
    split_ifs with hlt
    · have hhat_nn : 0 ≤ (hatMu hl x).ofLp i := simplexProj_nonneg hl _ i
      have hmu_pos : 0 < (x.snd i).fst := hhat_nn.trans_lt hlt
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hhat_nn hmu_pos.le), div_mul_eq_mul_div,
        div_le_iff₀ hmu_pos]
      exact mul_le_mul_of_nonneg_left (hx.2 i) hhat_nn
    · push Not at hlt
      exact (hx.2 i).trans hlt

/-- First part of Lemma 3: `‖p̂_i - p^*_i‖ ≤ |λ̂_i - λ^*_i|` for any
`x^* ∈ prodSOCCone d j l`. -/
theorem norm_hatP_sub_le {d j l : ℕ} (hj : 0 < j)
    {x : DualVar d j l} (hx : x ∈ prodSOCCone d j l) (i : Fin j) :
    ‖hatP hj x i - (x.fst i).snd‖ ≤ |(hatLambda hj x).ofLp i - (x.fst i).fst| := by
  rw [mem_prodSOCCone_iff] at hx
  simp only [hatP]
  split_ifs with hlt
  · have hhat_nn : 0 ≤ (hatLambda hj x).ofLp i := simplexProj_nonneg hj _ i
    have hlam_pos : 0 < (x.fst i).fst := hhat_nn.trans_lt hlt
    have hdiff : ((hatLambda hj x).ofLp i / (x.fst i).fst) • (x.fst i).snd - (x.fst i).snd =
        (((hatLambda hj x).ofLp i - (x.fst i).fst) / (x.fst i).fst) • (x.fst i).snd := by
      rw [sub_div, div_self hlam_pos.ne', sub_smul, one_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hlam_pos,
      div_mul_eq_mul_div, div_le_iff₀ hlam_pos]
    exact mul_le_mul_of_nonneg_left (hx.1 i) (abs_nonneg _)
  · simp

/-- Second part of Lemma 3: `‖q̂_i - q^*_i‖ ≤ |μ̂_i - μ^*_i|` for any
`x^* ∈ prodSOCCone d j l`. -/
theorem norm_hatQ_sub_le {d j l : ℕ} (hl : 0 < l)
    {x : DualVar d j l} (hx : x ∈ prodSOCCone d j l) (i : Fin l) :
    ‖hatQ hl x i - (x.snd i).snd‖ ≤ |(hatMu hl x).ofLp i - (x.snd i).fst| := by
  rw [mem_prodSOCCone_iff] at hx
  simp only [hatQ]
  split_ifs with hlt
  · have hhat_nn : 0 ≤ (hatMu hl x).ofLp i := simplexProj_nonneg hl _ i
    have hmu_pos : 0 < (x.snd i).fst := hhat_nn.trans_lt hlt
    have hdiff : ((hatMu hl x).ofLp i / (x.snd i).fst) • (x.snd i).snd - (x.snd i).snd =
        (((hatMu hl x).ofLp i - (x.snd i).fst) / (x.snd i).fst) • (x.snd i).snd := by
      rw [sub_div, div_self hmu_pos.ne', sub_smul, one_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hmu_pos,
      div_mul_eq_mul_div, div_le_iff₀ hmu_pos]
    exact mul_le_mul_of_nonneg_left (hx.2 i) (abs_nonneg _)
  · simp

/-- First `ℓ¹` simplex projection identity in Lemma 2:
for any `x^* ∈ prodSOCCone d j l` realizing `v_D = b - A x^*`,
`∑ i, |λ^*_i - λ̂_i| = |s^*|`. -/
theorem sum_abs_sub_hatLambda_eq {d j l : ℕ} (hj : 0 < j)
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    {xStar : DualVar d j l} (hxStar : xStar ∈ prodSOCCone d j l)
    (hvd : espIdvDual A c B d₀ = espRhs d - espOp A c B d₀ xStar) :
    ∑ i : Fin j, |(xStar.fst i).fst - (hatLambda hj xStar).ofLp i| =
      |(espIdvDual A c B d₀).fst| := by
  rw [mem_prodSOCCone_iff] at hxStar
  have hy_nn : ∀ i : Fin j, 0 ≤ (dualLambdaVec xStar).ofLp i := fun i ↦
    (norm_nonneg _).trans (hxStar.1 i)
  have hfst : (espIdvDual A c B d₀).fst = 1 - ∑ i : Fin j, (xStar.fst i).fst := by
    have h := congrArg (fun v : PrimalVar d ↦ v.fst) hvd
    simpa using h
  rw [hfst]
  exact sum_abs_sub_simplexProj_eq hj hy_nn

/-- Second `ℓ¹` simplex projection identity in Lemma 2:
for any `x^* ∈ prodSOCCone d j l` realizing `v_D = b - A x^*`,
`∑ i, |μ^*_i - μ̂_i| = |t^*|`. -/
theorem sum_abs_sub_hatMu_eq {d j l : ℕ} (hl : 0 < l)
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    {xStar : DualVar d j l} (hxStar : xStar ∈ prodSOCCone d j l)
    (hvd : espIdvDual A c B d₀ = espRhs d - espOp A c B d₀ xStar) :
    ∑ i : Fin l, |(xStar.snd i).fst - (hatMu hl xStar).ofLp i| =
      |(espIdvDual A c B d₀).snd.fst| := by
  rw [mem_prodSOCCone_iff] at hxStar
  have hy_nn : ∀ i : Fin l, 0 ≤ (dualMuVec xStar).ofLp i := fun i ↦
    (norm_nonneg _).trans (hxStar.2 i)
  have hsnd : (espIdvDual A c B d₀).snd.fst = 1 - ∑ i : Fin l, (xStar.snd i).fst := by
    have h := congrArg (fun v : PrimalVar d ↦ v.snd.fst) hvd
    simpa using h
  rw [hsnd]
  exact sum_abs_sub_simplexProj_eq hl hy_nn

/-- Theorem 3: under normalization  and invertibility of
`A i`, `B i`, the convex-hull separation distance `δ_A = hullDist A c B d₀` satisfies
`δ_A ≤ 3 ‖espIdvDual A c B d₀‖`. -/
theorem hullDist_le_three_mul_norm_espIdvDual {d j l : ℕ} (hj : 0 < j) (hl : 0 < l)
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    (hnorm : IsNormalizedData A c B d₀)
    (hA : ∀ i, IsUnit (A i)) (hB : ∀ i, IsUnit (B i)) :
    hullDist A c B d₀ ≤ 3 * ‖espIdvDual A c B d₀‖ := by
  obtain ⟨xStar, hxStar, hvd, -⟩ := exists_minimizer_espIdvDual A c B d₀
  have hxHat : hatDualVar hj hl xStar ∈ prodSOCCone d j l :=
    hatDualVar_mem_prodSOCCone hj hl hxStar
  rw [mem_prodSOCCone_iff] at hxHat
  have hp_cone : ∀ i : Fin j, ‖hatP hj xStar i‖ ≤ (hatLambda hj xStar).ofLp i := fun i ↦ by
    simpa only [hatDualVar_fst_apply_snd, hatDualVar_fst_apply_fst] using hxHat.1 i
  have hq_cone : ∀ i : Fin l, ‖hatQ hl xStar i‖ ≤ (hatMu hl xStar).ofLp i := fun i ↦ by
    simpa only [hatDualVar_snd_apply_snd, hatDualVar_snd_apply_fst] using hxHat.2 i
  let u : EuclideanSpace ℝ (Fin d) :=
    ∑ i : Fin j, ((hatLambda hj xStar).ofLp i • c i + A i (hatP hj xStar i))
  let v : EuclideanSpace ℝ (Fin d) :=
    ∑ i : Fin l, ((hatMu hl xStar).ofLp i • d₀ i - B i (hatQ hl xStar i))
  have hu_mem : u ∈ convexHull ℝ (⋃ i, ellipsoid (A i) (c i)) := by
    let z : Fin j → EuclideanSpace ℝ (Fin d) := fun i ↦
      if 0 < (hatLambda hj xStar).ofLp i then
        c i + ((hatLambda hj xStar).ofLp i)⁻¹ • A i (hatP hj xStar i)
      else
        c i
    have hz_mem : ∀ i : Fin j, z i ∈ convexHull ℝ (⋃ k, ellipsoid (A k) (c k)) := by
      intro i
      refine subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨i, ?_⟩)
      dsimp only [z]
      split_ifs with hpos
      · rw [mem_ellipsoid_iff]
        rcases hA i with ⟨uA, huA⟩
        let Ainv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
          (uA⁻¹ : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))ˣ)
        have hlin : Ring.inverse (A i)
            ((c i + ((hatLambda hj xStar).ofLp i)⁻¹ • A i (hatP hj xStar i)) - c i) =
            ((hatLambda hj xStar).ofLp i)⁻¹ • hatP hj xStar i := by
          rw [add_sub_cancel_left, map_smul, ← huA, Ring.inverse_unit]
          have hmul : Ainv ((uA : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
              (hatP hj xStar i)) = hatP hj xStar i :=
            congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
              f (hatP hj xStar i)) (Units.inv_mul uA)
          rw [hmul]
        rw [hlin, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_le_iff₀ hpos, mul_one]
        exact hp_cone i
      · exact center_mem_ellipsoid (A i) (c i)
    have hu_eq : u = ∑ i : Fin j, (hatLambda hj xStar).ofLp i • z i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [z]
      split_ifs with hpos
      · rw [smul_add, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      · push Not at hpos
        have h0 : (hatLambda hj xStar).ofLp i = 0 :=
          le_antisymm hpos (simplexProj_nonneg hj _ i)
        have hp0 : hatP hj xStar i = 0 := by
          have hp_le : ‖hatP hj xStar i‖ ≤ 0 := by
            simpa [h0] using hp_cone i
          exact norm_le_zero_iff.mp hp_le
        simp [h0, hp0]
    rw [hu_eq]
    exact (convex_convexHull ℝ _).sum_mem
      (fun i _ ↦ simplexProj_nonneg hj _ i)
      (sum_simplexProj_eq_one hj _)
      (fun i _ ↦ hz_mem i)
  have hv_mem : v ∈ convexHull ℝ (⋃ i, ellipsoid (B i) (d₀ i)) := by
    let w : Fin l → EuclideanSpace ℝ (Fin d) := fun i ↦
      if 0 < (hatMu hl xStar).ofLp i then
        d₀ i - ((hatMu hl xStar).ofLp i)⁻¹ • B i (hatQ hl xStar i)
      else
        d₀ i
    have hw_mem : ∀ i : Fin l, w i ∈ convexHull ℝ (⋃ k, ellipsoid (B k) (d₀ k)) := by
      intro i
      refine subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨i, ?_⟩)
      dsimp only [w]
      split_ifs with hpos
      · rw [mem_ellipsoid_iff]
        rcases hB i with ⟨uB, huB⟩
        let Binv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
          (uB⁻¹ : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))ˣ)
        have hlin : Ring.inverse (B i)
            ((d₀ i - ((hatMu hl xStar).ofLp i)⁻¹ • B i (hatQ hl xStar i)) - d₀ i) =
            -(((hatMu hl xStar).ofLp i)⁻¹ • hatQ hl xStar i) := by
          rw [sub_sub_cancel_left, map_neg, map_smul, ← huB, Ring.inverse_unit]
          have hmul : Binv ((uB : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
              (hatQ hl xStar i)) = hatQ hl xStar i :=
            congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
              f (hatQ hl xStar i)) (Units.inv_mul uB)
          rw [hmul]
        rw [hlin, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_le_iff₀ hpos, mul_one]
        exact hq_cone i
      · exact center_mem_ellipsoid (B i) (d₀ i)
    have hv_eq : v = ∑ i : Fin l, (hatMu hl xStar).ofLp i • w i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [w]
      split_ifs with hpos
      · rw [smul_sub, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      · push Not at hpos
        have h0 : (hatMu hl xStar).ofLp i = 0 :=
          le_antisymm hpos (simplexProj_nonneg hl _ i)
        have hq0 : hatQ hl xStar i = 0 := by
          have hq_le : ‖hatQ hl xStar i‖ ≤ 0 := by
            simpa [h0] using hq_cone i
          exact norm_le_zero_iff.mp hq_le
        simp [h0, hq0]
    rw [hv_eq]
    exact (convex_convexHull ℝ _).sum_mem
      (fun i _ ↦ simplexProj_nonneg hl _ i)
      (sum_simplexProj_eq_one hl _)
      (fun i _ ↦ hw_mem i)
  set vD := espIdvDual A c B d₀
  have hvD_snd : vD.snd.snd =
      (∑ i : Fin l, ((xStar.snd i).fst • d₀ i - B i (xStar.snd i).snd)) -
        (∑ i : Fin j, ((xStar.fst i).fst • c i + A i (xStar.fst i).snd)) := by
    have h := congrArg (fun w : PrimalVar d ↦ w.snd.snd) hvd
    simp only [WithLp.sub_snd, espRhs_snd_snd, espOp_snd_snd, zero_sub, neg_sub] at h
    exact h
  have hr_eq : v - u =
      vD.snd.snd +
        (∑ i : Fin j, (((xStar.fst i).fst - (hatLambda hj xStar).ofLp i) • c i +
          A i ((xStar.fst i).snd - hatP hj xStar i))) +
        (∑ i : Fin l, (-(((xStar.snd i).fst - (hatMu hl xStar).ofLp i) • d₀ i) +
          B i ((xStar.snd i).snd - hatQ hl xStar i))) := by
    have hsum_mu_vec : (∑ x : Fin l, (xStar.snd x).fst • d₀ x) +
        (∑ x : Fin l, (-1 • (xStar.snd x).fst • d₀ x + (hatMu hl xStar).ofLp x • d₀ x)) =
        ∑ i : Fin l, (hatMu hl xStar).ofLp i • d₀ i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      abel
    rw [hvD_snd]
    dsimp only [u, v]
    simp only [sub_smul, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel_nf
    rw [hsum_mu_vec]
    abel
  have hsum_lam : ∑ i : Fin j, |(xStar.fst i).fst - (hatLambda hj xStar).ofLp i| = |vD.fst| :=
    sum_abs_sub_hatLambda_eq hj hxStar hvd
  have hsum_mu : ∑ i : Fin l, |(xStar.snd i).fst - (hatMu hl xStar).ofLp i| = |vD.snd.fst| :=
    sum_abs_sub_hatMu_eq hl hxStar hvd
  have hsum_p : ∑ i : Fin j, ‖(xStar.fst i).snd - hatP hj xStar i‖ ≤ |vD.fst| := by
    rw [← hsum_lam]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_sub_rev, abs_sub_comm]
    exact norm_hatP_sub_le hj hxStar i
  have hsum_q : ∑ i : Fin l, ‖(xStar.snd i).snd - hatQ hl xStar i‖ ≤ |vD.snd.fst| := by
    rw [← hsum_mu]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_sub_rev, abs_sub_comm]
    exact norm_hatQ_sub_le hl hxStar i
  have htermC : ‖∑ i : Fin j, (((xStar.fst i).fst - (hatLambda hj xStar).ofLp i) • c i +
      A i ((xStar.fst i).snd - hatP hj xStar i))‖ ≤ 2 * |vD.fst| := by
    calc ‖∑ i : Fin j, (((xStar.fst i).fst - (hatLambda hj xStar).ofLp i) • c i +
          A i ((xStar.fst i).snd - hatP hj xStar i))‖
        ≤ ∑ i : Fin j, ‖((xStar.fst i).fst - (hatLambda hj xStar).ofLp i) • c i +
            A i ((xStar.fst i).snd - hatP hj xStar i)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin j, (|(xStar.fst i).fst - (hatLambda hj xStar).ofLp i| +
            ‖(xStar.fst i).snd - hatP hj xStar i‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc ‖((xStar.fst i).fst - (hatLambda hj xStar).ofLp i) • c i +
                A i ((xStar.fst i).snd - hatP hj xStar i)‖
              ≤ ‖((xStar.fst i).fst - (hatLambda hj xStar).ofLp i) • c i‖ +
                  ‖A i ((xStar.fst i).snd - hatP hj xStar i)‖ := norm_add_le _ _
            _ ≤ |(xStar.fst i).fst - (hatLambda hj xStar).ofLp i| * ‖c i‖ +
                  ‖A i‖ * ‖(xStar.fst i).snd - hatP hj xStar i‖ := by
                rw [norm_smul, Real.norm_eq_abs]
                gcongr
                exact (A i).le_opNorm _
            _ ≤ |(xStar.fst i).fst - (hatLambda hj xStar).ofLp i| * 1 +
                  1 * ‖(xStar.fst i).snd - hatP hj xStar i‖ := by
                gcongr
                · exact hnorm.1 i
                · exact hnorm.2.1 i
            _ = |(xStar.fst i).fst - (hatLambda hj xStar).ofLp i| +
                  ‖(xStar.fst i).snd - hatP hj xStar i‖ := by ring
      _ = (∑ i : Fin j, |(xStar.fst i).fst - (hatLambda hj xStar).ofLp i|) +
            (∑ i : Fin j, ‖(xStar.fst i).snd - hatP hj xStar i‖) := Finset.sum_add_distrib
      _ ≤ |vD.fst| + |vD.fst| := add_le_add hsum_lam.le hsum_p
      _ = 2 * |vD.fst| := by ring
  have htermD : ‖∑ i : Fin l, (-(((xStar.snd i).fst - (hatMu hl xStar).ofLp i) • d₀ i) +
      B i ((xStar.snd i).snd - hatQ hl xStar i))‖ ≤ 2 * |vD.snd.fst| := by
    calc ‖∑ i : Fin l, (-(((xStar.snd i).fst - (hatMu hl xStar).ofLp i) • d₀ i) +
          B i ((xStar.snd i).snd - hatQ hl xStar i))‖
        ≤ ∑ i : Fin l, ‖-(((xStar.snd i).fst - (hatMu hl xStar).ofLp i) • d₀ i) +
            B i ((xStar.snd i).snd - hatQ hl xStar i)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin l, (|(xStar.snd i).fst - (hatMu hl xStar).ofLp i| +
            ‖(xStar.snd i).snd - hatQ hl xStar i‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc ‖-(((xStar.snd i).fst - (hatMu hl xStar).ofLp i) • d₀ i) +
                B i ((xStar.snd i).snd - hatQ hl xStar i)‖
              ≤ ‖-(((xStar.snd i).fst - (hatMu hl xStar).ofLp i) • d₀ i)‖ +
                  ‖B i ((xStar.snd i).snd - hatQ hl xStar i)‖ := norm_add_le _ _
            _ ≤ |(xStar.snd i).fst - (hatMu hl xStar).ofLp i| * ‖d₀ i‖ +
                  ‖B i‖ * ‖(xStar.snd i).snd - hatQ hl xStar i‖ := by
                rw [norm_neg, norm_smul, Real.norm_eq_abs]
                gcongr
                exact (B i).le_opNorm _
            _ ≤ |(xStar.snd i).fst - (hatMu hl xStar).ofLp i| * 1 +
                  1 * ‖(xStar.snd i).snd - hatQ hl xStar i‖ := by
                gcongr
                · exact hnorm.2.2.1 i
                · exact hnorm.2.2.2.1 i
            _ = |(xStar.snd i).fst - (hatMu hl xStar).ofLp i| +
                  ‖(xStar.snd i).snd - hatQ hl xStar i‖ := by ring
      _ = (∑ i : Fin l, |(xStar.snd i).fst - (hatMu hl xStar).ofLp i|) +
            (∑ i : Fin l, ‖(xStar.snd i).snd - hatQ hl xStar i‖) := Finset.sum_add_distrib
      _ ≤ |vD.snd.fst| + |vD.snd.fst| := add_le_add hsum_mu.le hsum_q
      _ = 2 * |vD.snd.fst| := by ring
  have hr_norm : ‖v - u‖ ≤ ‖vD.snd.snd‖ + 2 * |vD.fst| + 2 * |vD.snd.fst| := by
    rw [hr_eq]
    calc ‖vD.snd.snd +
          (∑ i : Fin j, (((xStar.fst i).fst - (hatLambda hj xStar).ofLp i) • c i +
            A i ((xStar.fst i).snd - hatP hj xStar i))) +
          (∑ i : Fin l, (-(((xStar.snd i).fst - (hatMu hl xStar).ofLp i) • d₀ i) +
            B i ((xStar.snd i).snd - hatQ hl xStar i)))‖
        ≤ ‖vD.snd.snd +
            (∑ i : Fin j, (((xStar.fst i).fst - (hatLambda hj xStar).ofLp i) • c i +
              A i ((xStar.fst i).snd - hatP hj xStar i)))‖ +
            ‖∑ i : Fin l, (-(((xStar.snd i).fst - (hatMu hl xStar).ofLp i) • d₀ i) +
              B i ((xStar.snd i).snd - hatQ hl xStar i))‖ := norm_add_le _ _
      _ ≤ ‖vD.snd.snd‖ +
            ‖∑ i : Fin j, (((xStar.fst i).fst - (hatLambda hj xStar).ofLp i) • c i +
              A i ((xStar.fst i).snd - hatP hj xStar i))‖ +
            ‖∑ i : Fin l, (-(((xStar.snd i).fst - (hatMu hl xStar).ofLp i) • d₀ i) +
              B i ((xStar.snd i).snd - hatQ hl xStar i))‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ ‖vD.snd.snd‖ + 2 * |vD.fst| + 2 * |vD.snd.fst| := by linarith
  have hcs3 : ‖vD.snd.snd‖ + 2 * |vD.fst| + 2 * |vD.snd.fst| ≤ 3 * ‖vD‖ := by
    have hvD_sq : ‖vD‖ ^ 2 = vD.fst ^ 2 + vD.snd.fst ^ 2 + ‖vD.snd.snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    have hsq_le : (‖vD.snd.snd‖ + 2 * |vD.fst| + 2 * |vD.snd.fst|) ^ 2 ≤ (3 * ‖vD‖) ^ 2 := by
      rw [mul_pow, hvD_sq]
      have h1 : 0 ≤ (2 * ‖vD.snd.snd‖ - |vD.fst|) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (2 * ‖vD.snd.snd‖ - |vD.snd.fst|) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ (|vD.fst| - |vD.snd.fst|) ^ 2 := sq_nonneg _
      have habs1 : |vD.fst| ^ 2 = vD.fst ^ 2 := sq_abs _
      have habs2 : |vD.snd.fst| ^ 2 = vD.snd.fst ^ 2 := sq_abs _
      nlinarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_le
  calc hullDist A c B d₀
      ≤ ‖u - v‖ := hullDist_le_norm_sub hu_mem hv_mem
    _ = ‖v - u‖ := norm_sub_rev u v
    _ ≤ 3 * ‖vD‖ := hr_norm.trans hcs3

/-- Corollary 1: under normalization  and strict
separability, any residual `v = (s, t, w)` satisfying
`‖v - espIdvDual A c B d₀‖ < (hullDist A c B d₀) ^ 2 / (27 * Real.sqrt 2)` defines a strict
separating hyperplane `{z | inner ℝ w z = (-s + t) / 2}`. -/
theorem residual_data_sep_bound {d j l : ℕ} (hj : 0 < j) (hl : 0 < l)
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    (hnorm : IsNormalizedData A c B d₀)
    (hA : ∀ i, IsUnit (A i)) (hB : ∀ i, IsUnit (B i))
    (hsep : StrictlySeparable A c B d₀)
    {v : PrimalVar d}
    (hv : ‖v - espIdvDual A c B d₀‖ < (hullDist A c B d₀) ^ 2 / (27 * Real.sqrt 2)) :
    IsStrictSeparator A c B d₀ v.snd.snd (candidateMargin v) := by
  have hslab : hullDist A c B d₀ ≤ 3 * ‖espIdvDual A c B d₀‖ :=
    hullDist_le_three_mul_norm_espIdvDual hj hl hnorm hA hB
  have hsq : (hullDist A c B d₀) ^ 2 ≤ 9 * ‖espIdvDual A c B d₀‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (hullDist_nonneg A c B d₀) hslab 2
    nlinarith
  have h18 : Real.sqrt 18 = 3 * Real.sqrt 2 := by
    rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hbound : (hullDist A c B d₀) ^ 2 / (27 * Real.sqrt 2) ≤
      ‖espIdvDual A c B d₀‖ ^ 2 / Real.sqrt 18 := by
    rw [h18, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  exact residual_approx_sep_bound hnorm hA hB hsep (hv.trans_le hbound)

/-- Main iteration complexity theorem (`esp.tex:579-617`): under normalization  and
strict separability, FISTA initialized at `x₀ = 0` produces a residual `v_k` defining a strict
separating hyperplane `H_k` for every iteration `k ≥ ⌈108 √(6(j + l)) / δ_A^2⌉`. -/
theorem fista_iteration_complexity {d j l : ℕ} (hj : 0 < j) (hl : 0 < l)
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    (hnorm : IsNormalizedData A c B d₀)
    (hA : ∀ i, IsUnit (A i)) (hB : ∀ i, IsUnit (B i))
    (hsep : StrictlySeparable A c B d₀)
    {k : ℕ}
    (hk : Nat.ceil (108 * Real.sqrt (6 * ((j : ℝ) + (l : ℝ))) /
      (hullDist A c B d₀) ^ 2) ≤ k) :
    let vk := espFistaResidual A c B d₀ 0 k
    IsStrictSeparator A c B d₀ vk.snd.snd (candidateMargin vk) := by
  dsimp only
  have hjl : 0 < j + l := by omega
  have hjl_pos : (0 : ℝ) < (j : ℝ) + (l : ℝ) := by exact_mod_cast hjl
  have hδ_pos : 0 < hullDist A c B d₀ := hullDist_pos_of_strictlySeparable hj hl hsep
  have hceil_pos : 1 ≤ Nat.ceil (108 * Real.sqrt (6 * ((j : ℝ) + (l : ℝ))) /
      (hullDist A c B d₀) ^ 2) := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have hle0 := Nat.ceil_eq_zero.mp h0
    have hnum_pos : 0 < 108 * Real.sqrt (6 * ((j : ℝ) + (l : ℝ))) := by positivity
    have hdiv_pos : 0 < 108 * Real.sqrt (6 * ((j : ℝ) + (l : ℝ))) / (hullDist A c B d₀) ^ 2 :=
      div_pos hnum_pos (sq_pos_of_pos hδ_pos)
    linarith
  have hk1 : 1 ≤ k := hceil_pos.trans hk
  obtain ⟨xBar, hxBar, hvd, hmin⟩ := exists_minimizer_espIdvDual A c B d₀
  have hxBar_norm : ‖xBar‖ ≤ 2 := by
    have h1 : ‖xBar‖ ^ 2 ≤ 2 * ‖espOp A c B d₀ xBar‖ ^ 2 :=
      norm_sq_le_two_mul_norm_espOp_sq A c B d₀ hxBar
    have hproj : espOp A c B d₀ xBar = (espImageCone A c B d₀).proj (espRhs d) := by
      have h2 := espIdvDual_eq_sub_proj A c B d₀
      rw [hvd] at h2
      exact sub_right_inj.mp h2
    have hproj_le : ‖espOp A c B d₀ xBar‖ ≤ ‖espRhs d‖ := by
      rw [hproj]
      have horth : inner ℝ ((espImageCone A c B d₀).proj (espRhs d))
          (espRhs d - (espImageCone A c B d₀).proj (espRhs d)) = 0 := by
        rw [← espIdvDual_eq_sub_proj, espIdvDual_def]
        exact ProperCone.inner_proj_polar_proj _ _
      have hpyth : ‖(espImageCone A c B d₀).proj (espRhs d)‖ ^ 2 +
          ‖espRhs d - (espImageCone A c B d₀).proj (espRhs d)‖ ^ 2 = ‖espRhs d‖ ^ 2 := by
        have hsum : (espImageCone A c B d₀).proj (espRhs d) +
            (espRhs d - (espImageCone A c B d₀).proj (espRhs d)) = espRhs d := add_sub_cancel _ _
        calc ‖(espImageCone A c B d₀).proj (espRhs d)‖ ^ 2 +
              ‖espRhs d - (espImageCone A c B d₀).proj (espRhs d)‖ ^ 2
            = ‖(espImageCone A c B d₀).proj (espRhs d) +
                (espRhs d - (espImageCone A c B d₀).proj (espRhs d))‖ ^ 2 := by
              rw [norm_add_sq_real, horth]
              ring
          _ = ‖espRhs d‖ ^ 2 := by rw [hsum]
      have hsq : ‖(espImageCone A c B d₀).proj (espRhs d)‖ ^ 2 ≤ ‖espRhs d‖ ^ 2 := by
        linarith [sq_nonneg ‖espRhs d - (espImageCone A c B d₀).proj (espRhs d)‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hrhs_sq : ‖espRhs d‖ ^ 2 = 2 := norm_espRhs_sq d
    have hsq_le : ‖xBar‖ ^ 2 ≤ 2 ^ 2 := by
      have h2 : ‖espOp A c B d₀ xBar‖ ^ 2 ≤ ‖espRhs d‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hproj_le 2
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq_le
  have hrate := fista_residual_norm_sq_le hjl A c B d₀
    (prodSOCCone d j l).zero_mem hxBar hmin hk1
  rw [zero_sub, norm_neg] at hrate
  have hop_norm : ‖espOp A c B d₀‖ ≤ Real.sqrt (3 * ((j : ℝ) + (l : ℝ))) :=
    norm_espOp_le hnorm
  have hop_sq : ‖espOp A c B d₀‖ ^ 2 ≤ 3 * ((j : ℝ) + (l : ℝ)) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hop_norm 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hxBar_sq : ‖xBar‖ ^ 2 ≤ 4 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hxBar_norm 2
    nlinarith
  have hk_gt : 108 * Real.sqrt (6 * ((j : ℝ) + (l : ℝ))) / (hullDist A c B d₀) ^ 2 <
      (k : ℝ) + 1 := by
    have h1 : 108 * Real.sqrt (6 * ((j : ℝ) + (l : ℝ))) / (hullDist A c B d₀) ^ 2 ≤ (k : ℝ) :=
      (Nat.ceil_le).mp hk
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hres_sq : ‖espFistaResidual A c B d₀ 0 k - espIdvDual A c B d₀‖ ^ 2 <
      ((hullDist A c B d₀) ^ 2 / (27 * Real.sqrt 2)) ^ 2 := by
    have hnum_le : 4 * ‖espOp A c B d₀‖ ^ 2 * ‖xBar‖ ^ 2 ≤
        48 * ((j : ℝ) + (l : ℝ)) := by
      have h1 : ‖espOp A c B d₀‖ ^ 2 * ‖xBar‖ ^ 2 ≤ (3 * ((j : ℝ) + (l : ℝ))) * 4 :=
        mul_le_mul hop_sq hxBar_sq (sq_nonneg _) (by positivity)
      linarith
    have hdiv_le : 4 * ‖espOp A c B d₀‖ ^ 2 * ‖xBar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 ≤
        48 * ((j : ℝ) + (l : ℝ)) / ((k : ℝ) + 1) ^ 2 :=
      div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
    have hsqrt6 : Real.sqrt (6 * ((j : ℝ) + (l : ℝ))) ^ 2 = 6 * ((j : ℝ) + (l : ℝ)) :=
      Real.sq_sqrt (by positivity)
    have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hbound_sq : (108 * Real.sqrt (6 * ((j : ℝ) + (l : ℝ))) / (hullDist A c B d₀) ^ 2) ^ 2 <
        ((k : ℝ) + 1) ^ 2 :=
      pow_lt_pow_left₀ hk_gt (by positivity) (by norm_num)
    have hcross : 48 * ((j : ℝ) + (l : ℝ)) * (27 * Real.sqrt 2) ^ 2 <
        ((hullDist A c B d₀) ^ 2) ^ 2 * ((k : ℝ) + 1) ^ 2 := by
      have hid1 : (108 * Real.sqrt (6 * ((j : ℝ) + (l : ℝ)))) ^ 2 =
          48 * ((j : ℝ) + (l : ℝ)) * (27 * Real.sqrt 2) ^ 2 := by
        calc (108 * Real.sqrt (6 * ((j : ℝ) + (l : ℝ)))) ^ 2
            = 108 ^ 2 * Real.sqrt (6 * ((j : ℝ) + (l : ℝ))) ^ 2 := by ring
          _ = 108 ^ 2 * (6 * ((j : ℝ) + (l : ℝ))) := by rw [hsqrt6]
          _ = 48 * ((j : ℝ) + (l : ℝ)) * (27 ^ 2 * 2) := by ring
          _ = 48 * ((j : ℝ) + (l : ℝ)) * (27 ^ 2 * Real.sqrt 2 ^ 2) := by rw [hsqrt2]
          _ = 48 * ((j : ℝ) + (l : ℝ)) * (27 * Real.sqrt 2) ^ 2 := by ring
      rw [div_pow, div_lt_iff₀ (sq_pos_of_pos (sq_pos_of_pos hδ_pos)), hid1] at hbound_sq
      linarith
    have hstrict : 48 * ((j : ℝ) + (l : ℝ)) / ((k : ℝ) + 1) ^ 2 <
        ((hullDist A c B d₀) ^ 2 / (27 * Real.sqrt 2)) ^ 2 := by
      rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos hk_pos) (by positivity)]
      exact hcross
    exact hrate.trans_lt (hdiv_le.trans_lt hstrict)
  have hres : ‖espFistaResidual A c B d₀ 0 k - espIdvDual A c B d₀‖ <
      (hullDist A c B d₀) ^ 2 / (27 * Real.sqrt 2) :=
    (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hres_sq
  exact residual_data_sep_bound hj hl hnorm hA hB hsep hres

/-- Existence form of the main iteration complexity bound (`esp.tex:579-617`): FISTA initialized at
`x₀ = 0` finds a strict separating hyperplane in at most `⌈108 √(6(j + l)) / δ_A^2⌉`
iterations. -/
theorem exists_fista_strictSeparator_le_ceil {d j l : ℕ} (hj : 0 < j) (hl : 0 < l)
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    (hnorm : IsNormalizedData A c B d₀)
    (hA : ∀ i, IsUnit (A i)) (hB : ∀ i, IsUnit (B i))
    (hsep : StrictlySeparable A c B d₀) :
    ∃ k ≤ Nat.ceil (108 * Real.sqrt (6 * ((j : ℝ) + (l : ℝ))) /
        (hullDist A c B d₀) ^ 2),
      let vk := espFistaResidual A c B d₀ 0 k
      IsStrictSeparator A c B d₀ vk.snd.snd (candidateMargin vk) :=
  ⟨_, le_rfl, fista_iteration_complexity hj hl hnorm hA hB hsep le_rfl⟩

/-- Non-vacuity witness in `ℝ²` (`d = 2`, `j = 1`, `l = 1`): two nontrivial scaled ellipsoids
centered at `(-1, 0)` and `(1, 0)` with shape operator `(1 / 2) • Id` jointly satisfy
`IsNormalizedData`, invertibility, and `StrictlySeparable`, yielding an explicit FISTA
separation certificate. -/
theorem exists_nondegenerate_fista_separation :
    ∃ (A : Fin 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (c : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (B : Fin 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (d₀ : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      IsNormalizedData A c B d₀ ∧
        (∀ i, IsUnit (A i)) ∧ (∀ i, IsUnit (B i)) ∧
        StrictlySeparable A c B d₀ ∧
        ∃ k ≤ Nat.ceil (108 * Real.sqrt (6 * ((1 : ℝ) + (1 : ℝ))) /
            (hullDist A c B d₀) ^ 2),
          let vk := espFistaResidual A c B d₀ 0 k
          IsStrictSeparator A c B d₀ vk.snd.snd (candidateMargin vk) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let A : Fin 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let c : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -e₀
  let B : Fin 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let d₀ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀]
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hunit : IsUnit ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨⟨(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _,
      (2 : ℝ) • ContinuousLinearMap.id ℝ _, ?_, ?_⟩, rfl⟩
    · ext v; simp
    · ext v; simp
  have hop_norm : ‖(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hhalf_pos.le]
    have hid : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    linarith
  have hnorm : IsNormalizedData A c B d₀ := by
    rw [isNormalizedData_iff]
    refine ⟨fun _ ↦ ?_, fun _ ↦ hop_norm, fun _ ↦ ?_, fun _ ↦ hop_norm,
      Or.inl ⟨0, by simp [c, norm_neg, he₀_norm]⟩⟩
    · simp [c, norm_neg, he₀_norm]
    · simp [d₀, he₀_norm]
  have hA : ∀ i, IsUnit (A i) := fun _ ↦ hunit
  have hB : ∀ i, IsUnit (B i) := fun _ ↦ hunit
  have hsep : StrictlySeparable A c B d₀ := by
    rw [strictlySeparable_iff]
    refine ⟨e₀, 1 / 2, 1 / 2, by norm_num, fun i z hz ↦ ?_, fun i z hz ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := (mem_ellipsoid_iff_exists_norm_le_one (hA i)).mp hz
      have hcs : inner ℝ e₀ u ≤ 1 := by
        calc inner ℝ e₀ u ≤ ‖e₀‖ * ‖u‖ := real_inner_le_norm _ _
          _ ≤ 1 * 1 := by rw [he₀_norm]; gcongr
          _ = 1 := mul_one 1
      have hself : inner ℝ e₀ e₀ = 1 := by
        rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
      simp only [c, A, smul_apply, ContinuousLinearMap.id_apply,
        inner_add_right, inner_neg_right, inner_smul_right, hself]
      linarith
    · obtain ⟨u, hu, rfl⟩ := (mem_ellipsoid_iff_exists_norm_le_one (hB i)).mp hz
      have hcs : -1 ≤ inner ℝ e₀ u := by
        have habs : |inner ℝ e₀ u| ≤ 1 := by
          calc |inner ℝ e₀ u| ≤ ‖e₀‖ * ‖u‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 * 1 := by rw [he₀_norm]; gcongr
            _ = 1 := mul_one 1
        exact (abs_le.mp habs).1
      have hself : inner ℝ e₀ e₀ = 1 := by
        rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
      simp only [d₀, B, smul_apply, ContinuousLinearMap.id_apply,
        inner_add_right, inner_smul_right, hself]
      linarith
  refine ⟨A, c, B, d₀, hnorm, hA, hB, hsep, ?_⟩
  simpa using exists_fista_strictSeparator_le_ceil Nat.zero_lt_one Nat.zero_lt_one hnorm hA hB hsep

end SlabWidthAndComplexity

end Papers.arxiv_2610_33902
