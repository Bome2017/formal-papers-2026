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

public import Papers.arxiv_2606_05617.CvopSetting
public import Papers.arxiv_2606_05617.LpNormGeometry

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# $H(r, A)$-Sequences and Outer-Parallel Volume-Shell Packing

This module formalizes generic $H(r, A)$-sequences of polyhedral outer approximations, the
outer-parallel volume-shell packing bound for separated deviation vectors in
`EuclideanSpace ℝ (Fin q)`, the inner-product deviation separation inequality, and the generic
$O(k^{1/(1-q)})$ convergence rate:

1. **$H(r, A)$-sequences**: `ConvexVectorOpt.IsHSequence`, `ConvexVectorOpt.isHSequence_def`,
   `ConvexVectorOpt.isHSequence_iff`, `ConvexVectorOpt.isHSequence_iff_outerHalfspace`, nestedness
   (`ConvexVectorOpt.IsHSequence.subset_succ`, `ConvexVectorOpt.IsHSequence.antitone`,
   `ConvexVectorOpt.IsHSequence.subset_of_le`, `ConvexVectorOpt.IsHSequence.subset_initial`), and
   monotonicity of the Euclidean Hausdorff distance
   (`ConvexVectorOpt.IsHSequence.hausdorffDist_antitone`).
2. **Outer-parallel volume-shell packing**: `ConvexVectorOpt.infDist_deviation_eq`,
   `ConvexVectorOpt.norm_deviation_sub_ge_of_inner_supp`, `ConvexVectorOpt.packConst`,
   `ConvexVectorOpt.packConst_pos`, `ConvexVectorOpt.card_le_of_isSeparatedBy_deviation`, and
   `ConvexVectorOpt.card_le_of_isSeparatedBy_deviation_of_le`.
3. **Generic convergence rate**: `ConvexVectorOpt.isHSequence_rate_one_div_sub_one`,
   `ConvexVectorOpt.isHSequence_isBigO`, and `ConvexVectorOpt.isHSequence_tendsto_zero`.

## Main declarations

In `namespace ConvexVectorOpt`:

- `IsHSequence`, `isHSequence_def`, `isHSequence_iff`, `isHSequence_iff_outerHalfspace`,
  `IsHSequence.subset_succ`, `IsHSequence.antitone`, `IsHSequence.subset_of_le`,
  `IsHSequence.subset_initial`, `IsHSequence.hausdorffDist_antitone`.
- `infDist_deviation_eq`, `norm_deviation_sub_ge_of_inner_supp`, `packConst`, `packConst_pos`,
  `card_le_of_isSeparatedBy_deviation`, `card_le_of_isSeparatedBy_deviation_of_le`.
- `isHSequence_rate_one_div_sub_one`, `isHSequence_isBigO`, `isHSequence_tendsto_zero`.

## Source correspondence

Source paper: `main.tex` (`arXiv:2606.05617`).

- `\label{def:h-sequence}`, `\label{eq:h-property}`: `IsHSequence`, `isHSequence_def`,
  `isHSequence_iff`, `isHSequence_iff_outerHalfspace`, `IsHSequence.antitone`,
  `IsHSequence.hausdorffDist_antitone`.
- `\label{thm:batch-rate}` (Step 3, outer-parallel shell packing): `packConst`,
  `card_le_of_isSeparatedBy_deviation`, `card_le_of_isSeparatedBy_deviation_of_le`,
  `norm_deviation_sub_ge_of_inner_supp`.
- `\label{rem:adaptive}`: `isHSequence_rate_one_div_sub_one`, `isHSequence_isBigO`,
  `isHSequence_tendsto_zero`.

-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2606_05617.ConvexVectorOpt

/-! ### 1. $H(r, A)$-Sequences -/

section HSequence

/-- A sequence `P : ℕ → Set (EuclideanSpace ℝ (Fin q))` of convex polytopes containing a nonempty
compact convex set `A` is an `$H(r, A)$-sequence` (`r > 0`) if each step `P (k + 1)` is obtained
by intersecting `P k` with a supporting halfspace `inwardHalfspace w A` and reduces the polytope by
at least `r * Metric.hausdorffDist (P k) A` in Hausdorff distance. -/
def IsHSequence {q : ℕ} (r : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    (P : ℕ → Set (EuclideanSpace ℝ (Fin q))) : Prop :=
  A.Nonempty ∧ IsCompact A ∧ Convex ℝ A ∧ 0 < r ∧
    (∀ k, Convex.IsPolytope (P k) ∧ A ⊆ P k) ∧
    ∀ k, ∃ w : EuclideanSpace ℝ (Fin q),
      P (k + 1) = P k ∩ inwardHalfspace w A ∧
        r * Metric.hausdorffDist (P k) A ≤ Metric.hausdorffDist (P k) (P (k + 1))

/-- Definitional equality for `ConvexVectorOpt.IsHSequence`. -/
lemma isHSequence_def {q : ℕ} (r : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    (P : ℕ → Set (EuclideanSpace ℝ (Fin q))) :
    IsHSequence r A P =
      (A.Nonempty ∧ IsCompact A ∧ Convex ℝ A ∧ 0 < r ∧
        (∀ k, Convex.IsPolytope (P k) ∧ A ⊆ P k) ∧
        ∀ k, ∃ w : EuclideanSpace ℝ (Fin q),
          P (k + 1) = P k ∩ inwardHalfspace w A ∧
            r * Metric.hausdorffDist (P k) A ≤ Metric.hausdorffDist (P k) (P (k + 1))) :=
  rfl

/-- Characterization of `ConvexVectorOpt.IsHSequence`. -/
@[simp, grind =] lemma isHSequence_iff {q : ℕ} {r : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin q))} {P : ℕ → Set (EuclideanSpace ℝ (Fin q))} :
    IsHSequence r A P ↔
      A.Nonempty ∧ IsCompact A ∧ Convex ℝ A ∧ 0 < r ∧
        (∀ k, Convex.IsPolytope (P k) ∧ A ⊆ P k) ∧
        ∀ k, ∃ w : EuclideanSpace ℝ (Fin q),
          P (k + 1) = P k ∩ inwardHalfspace w A ∧
            r * Metric.hausdorffDist (P k) A ≤ Metric.hausdorffDist (P k) (P (k + 1)) :=
  .rfl

/-- Outer-halfspace formulation of `ConvexVectorOpt.IsHSequence`, using
`inwardHalfspace w A = outerHalfspace (-w) A`. -/
theorem isHSequence_iff_outerHalfspace {q : ℕ} {r : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin q))} {P : ℕ → Set (EuclideanSpace ℝ (Fin q))} :
    IsHSequence r A P ↔
      A.Nonempty ∧ IsCompact A ∧ Convex ℝ A ∧ 0 < r ∧
        (∀ k, Convex.IsPolytope (P k) ∧ A ⊆ P k) ∧
        ∀ k, ∃ w : EuclideanSpace ℝ (Fin q),
          P (k + 1) = P k ∩ outerHalfspace w A ∧
            r * Metric.hausdorffDist (P k) A ≤ Metric.hausdorffDist (P k) (P (k + 1)) := by
  rw [isHSequence_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  constructor
  · rintro ⟨w, hP, hdist⟩
    exact ⟨-w, by rwa [← inwardHalfspace_eq_outerHalfspace_neg], hdist⟩
  · rintro ⟨w, hP, hdist⟩
    exact ⟨-w, by rwa [inwardHalfspace_eq_outerHalfspace_neg, neg_neg], hdist⟩

section HSequenceProjections

variable {q : ℕ} {r : ℝ} {A : Set (EuclideanSpace ℝ (Fin q))}
  {P : ℕ → Set (EuclideanSpace ℝ (Fin q))}

/-- The target set `A` of an `$H(r, A)$-sequence` is nonempty. -/
theorem IsHSequence.nonempty_A (h : IsHSequence r A P) : A.Nonempty := h.1

/-- The target set `A` of an `$H(r, A)$-sequence` is compact. -/
theorem IsHSequence.isCompact_A (h : IsHSequence r A P) : IsCompact A := h.2.1

/-- The target set `A` of an `$H(r, A)$-sequence` is convex. -/
theorem IsHSequence.convex_A (h : IsHSequence r A P) : Convex ℝ A := h.2.2.1

/-- The contraction parameter `r` of an `$H(r, A)$-sequence` is strictly positive. -/
theorem IsHSequence.r_pos (h : IsHSequence r A P) : 0 < r := h.2.2.2.1

/-- Every iterate `P k` of an `$H(r, A)$-sequence` is a convex polytope. -/
theorem IsHSequence.isPolytope (h : IsHSequence r A P) (k : ℕ) : Convex.IsPolytope (P k) :=
  (h.2.2.2.2.1 k).1

/-- Every iterate `P k` of an `$H(r, A)$-sequence` contains `A`. -/
theorem IsHSequence.subset (h : IsHSequence r A P) (k : ℕ) : A ⊆ P k :=
  (h.2.2.2.2.1 k).2

/-- Every iterate `P k` of an `$H(r, A)$-sequence` is nonempty. -/
theorem IsHSequence.nonempty_P (h : IsHSequence r A P) (k : ℕ) : (P k).Nonempty :=
  h.nonempty_A.mono (h.subset k)

/-- Every iterate `P k` of an `$H(r, A)$-sequence` is compact. -/
theorem IsHSequence.isCompact_P (h : IsHSequence r A P) (k : ℕ) : IsCompact (P k) :=
  (h.isPolytope k).isCompact

/-- One-step inclusion `P (k + 1) ⊆ P k` for an `$H(r, A)$-sequence`. -/
theorem IsHSequence.subset_succ (h : IsHSequence r A P) (k : ℕ) : P (k + 1) ⊆ P k := by
  obtain ⟨_, hP, _⟩ := h.2.2.2.2.2 k
  rw [hP]
  exact Set.inter_subset_left

/-- An `$H(r, A)$-sequence` is antitone (`m ≤ n → P n ⊆ P m`). -/
theorem IsHSequence.antitone (h : IsHSequence r A P) : Antitone P :=
  antitone_nat_of_succ_le fun k ↦ h.subset_succ k

/-- Nestedness `P n ⊆ P m` for `m ≤ n` along an `$H(r, A)$-sequence`. -/
theorem IsHSequence.subset_of_le (h : IsHSequence r A P) {m n : ℕ} (hmn : m ≤ n) : P n ⊆ P m :=
  h.antitone hmn

/-- Every iterate `P k` of an `$H(r, A)$-sequence` is contained in the initial polytope `P 0`. -/
theorem IsHSequence.subset_initial (h : IsHSequence r A P) (k : ℕ) : P k ⊆ P 0 :=
  h.antitone (Nat.zero_le k)

/-- The Euclidean Hausdorff error `k ↦ Metric.hausdorffDist (P k) A` of an `$H(r, A)$-sequence`
is non-increasing. -/
theorem IsHSequence.hausdorffDist_antitone (h : IsHSequence r A P) :
    Antitone (fun k ↦ Metric.hausdorffDist (P k) A) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [← lpHausdorffDist_two_eq_hausdorffDist (h.isCompact_P (k + 1)) (h.nonempty_P (k + 1))
    h.isCompact_A h.nonempty_A,
    ← lpHausdorffDist_two_eq_hausdorffDist (h.isCompact_P k) (h.nonempty_P k)
      h.isCompact_A h.nonempty_A]
  exact lpHausdorffDist_mono_left (by norm_num) (h.isCompact_P k) (h.subset (k + 1))
    (h.subset_succ k)

end HSequenceProjections

end HSequence

/-! ### 2. Deviation Separation and Outer-Parallel Volume-Shell Packing -/

section DeviationAndPacking

private lemma pow_sub_pow_le_mul_sub {q : ℕ} {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    a ^ q - b ^ q ≤ (q : ℝ) * a ^ (q - 1) * (a - b) := by
  have ha : 0 ≤ a := hb.trans hba
  have hsum : ∑ i ∈ Finset.range q, a ^ i * b ^ (q - 1 - i) ≤ ∑ _i ∈ Finset.range q, a ^ (q - 1) :=
    Finset.sum_le_sum fun i hi ↦ by
      have hi_le : i ≤ q - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
      calc a ^ i * b ^ (q - 1 - i)
          ≤ a ^ i * a ^ (q - 1 - i) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hba _) (pow_nonneg ha _)
        _ = a ^ (i + (q - 1 - i)) := (pow_add a i (q - 1 - i)).symm
        _ = a ^ (q - 1) := by rw [add_tsub_cancel_of_le hi_le]
  rw [← geom_sum₂_mul a b q]
  calc (∑ i ∈ Finset.range q, a ^ i * b ^ (q - 1 - i)) * (a - b)
      ≤ (∑ _i ∈ Finset.range q, a ^ (q - 1)) * (a - b) :=
        mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hba)
    _ = (q : ℝ) * a ^ (q - 1) * (a - b) := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma convex_add_closedBall {q : ℕ} {K : Set (EuclideanSpace ℝ (Fin q))}
    (hK : Convex ℝ K) (η : ℝ) : Convex ℝ (K + Metric.closedBall 0 η) :=
  hK.add (convex_closedBall 0 η)

/-- For a point `y ∈ A` supported by a unit inward normal `w` (`‖w‖ = 1` and
`∀ a ∈ A, 0 ≤ inner ℝ w (a - y)`), the point `y - η • w` (`0 ≤ η`) has exact Euclidean distance
`η` to `A`. -/
theorem infDist_deviation_eq {q : ℕ} {η : ℝ} (hη : 0 ≤ η)
    {A : Set (EuclideanSpace ℝ (Fin q))} {y w : EuclideanSpace ℝ (Fin q)}
    (hy : y ∈ A) (hw_norm : ‖w‖ = 1) (hw_supp : ∀ a ∈ A, 0 ≤ inner ℝ w (a - y)) :
    Metric.infDist (y - η • w) A = η := by
  refine le_antisymm ?_ ?_
  · refine (Metric.infDist_le_dist_of_mem hy).trans_eq ?_
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hη,
      hw_norm, mul_one]
  · refine (Metric.le_infDist ⟨y, hy⟩).mpr fun a ha ↦ ?_
    have hinner : η ≤ inner ℝ w (a - (y - η • w)) := by
      have hdecomp : a - (y - η • w) = (a - y) + η • w := by abel
      rw [hdecomp, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hw_norm,
        one_pow, mul_one]
      linarith [hw_supp a ha]
    have hcs : inner ℝ w (a - (y - η • w)) ≤ dist (y - η • w) a := by
      rw [dist_comm, dist_eq_norm]
      calc inner ℝ w (a - (y - η • w))
          ≤ ‖w‖ * ‖a - (y - η • w)‖ := real_inner_le_norm _ _
        _ = ‖a - (y - η • w)‖ := by rw [hw_norm, one_mul]
    exact hinner.trans hcs

private lemma lt_infDist_of_mem_ball_deviation {q : ℕ} {η r : ℝ} (hη : 0 ≤ η)
    {A : Set (EuclideanSpace ℝ (Fin q))} {y w x : EuclideanSpace ℝ (Fin q)}
    (hy : y ∈ A) (hw_norm : ‖w‖ = 1) (hw_supp : ∀ a ∈ A, 0 ≤ inner ℝ w (a - y))
    (hx : x ∈ Metric.ball (y - η • w) r) :
    η - r < Metric.infDist x A := by
  have h1 : Metric.infDist (y - η • w) A ≤ Metric.infDist x A + dist (y - η • w) x :=
    Metric.infDist_le_infDist_add_dist
  have h2 : dist (y - η • w) x < r := by simpa [dist_comm] using Metric.mem_ball.mp hx
  rw [infDist_deviation_eq hη hy hw_norm hw_supp] at h1
  linarith

/-- Lower bounds on the Euclidean norm between two deviation vectors `y₁ - η • u₁` and
`y₂ - η • u₂` from supporting inner-product inequalities `0 ≤ inner ℝ u₁ (y₂ - y₁)` and
`0 ≤ inner ℝ u₂ (y₁ - y₂)`. -/
theorem norm_deviation_sub_ge_of_inner_supp {q : ℕ} {η : ℝ} (hη : 0 ≤ η)
    {u₁ u₂ y₁ y₂ : EuclideanSpace ℝ (Fin q)}
    (hu₁ : 0 ≤ inner ℝ u₁ (y₂ - y₁)) (hu₂ : 0 ≤ inner ℝ u₂ (y₁ - y₂)) :
    ‖y₁ - y₂‖ ≤ ‖(y₁ - η • u₁) - (y₂ - η • u₂)‖ ∧
      η * ‖u₁ - u₂‖ ≤ ‖(y₁ - η • u₁) - (y₂ - η • u₂)‖ ∧
      η ^ 2 * ‖u₁ - u₂‖ ^ 2 + 2 * η * inner ℝ u₁ (y₂ - y₁) ≤
        ‖(y₁ - η • u₁) - (y₂ - η • u₂)‖ ^ 2 := by
  have hdiff : (y₁ - η • u₁) - (y₂ - η • u₂) = (y₁ - y₂) - η • (u₁ - u₂) := by
    rw [smul_sub]; abel
  have hid : ‖(y₁ - η • u₁) - (y₂ - η • u₂)‖ ^ 2 =
      ‖y₁ - y₂‖ ^ 2 + η ^ 2 * ‖u₁ - u₂‖ ^ 2 +
        2 * η * inner ℝ u₁ (y₂ - y₁) + 2 * η * inner ℝ u₂ (y₁ - y₂) := by
    rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη, mul_pow]
    have hcross : inner ℝ (y₁ - y₂) (η • (u₁ - u₂)) =
        -(η * inner ℝ u₁ (y₂ - y₁)) - η * inner ℝ u₂ (y₁ - y₂) := by
      have h1 : inner ℝ (y₁ - y₂) u₁ = -inner ℝ u₁ (y₂ - y₁) := by
        rw [real_inner_comm, show y₁ - y₂ = -(y₂ - y₁) by abel, inner_neg_right]
      rw [inner_smul_right, inner_sub_right, h1, real_inner_comm (y₁ - y₂) u₂]
      ring
    rw [hcross]; ring
  have h1 : 0 ≤ η ^ 2 * ‖u₁ - u₂‖ ^ 2 := by positivity
  have h2 : 0 ≤ 2 * η * inner ℝ u₁ (y₂ - y₁) := by positivity
  have h3 : 0 ≤ 2 * η * inner ℝ u₂ (y₁ - y₂) := by positivity
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖y₁ - y₂‖]),
    (sq_le_sq₀ (mul_nonneg hη (norm_nonneg _)) (norm_nonneg _)).mp
      (by rw [mul_pow]; linarith [sq_nonneg ‖y₁ - y₂‖]), by linarith [sq_nonneg ‖y₁ - y₂‖]⟩

/-- Explicit packing constant for the outer-parallel volume-shell estimate on
`EuclideanSpace ℝ (Fin q)` with inradius `η` and circumradius `R`. -/
noncomputable def packConst (q : ℕ) (η R : ℝ) : ℝ :=
  (3 * (q : ℝ) / (2 * η)) * (5 * (R + η) / η) ^ (q - 1) * (R + η) ^ q

/-- Unfolding lemma for `ConvexVectorOpt.packConst`. -/
lemma packConst_def (q : ℕ) (η R : ℝ) :
    packConst q η R = (3 * (q : ℝ) / (2 * η)) * (5 * (R + η) / η) ^ (q - 1) * (R + η) ^ q :=
  rfl

/-- Strict positivity of `ConvexVectorOpt.packConst` when `1 ≤ q`, `0 < η`, and `0 < R`. -/
theorem packConst_pos {q : ℕ} (hq : 1 ≤ q) {η R : ℝ} (hη : 0 < η) (hR : 0 < R) :
    0 < packConst q η R := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [packConst_def]
  positivity

private lemma ball_deviation_subset_shell {q : ℕ} {η r : ℝ} (hη : 0 < η) (hr : 0 < r)
    (hr_eta : r ≤ η / 2) {A : Set (EuclideanSpace ℝ (Fin q))}
    {x₀ y w : EuclideanSpace ℝ (Fin q)} (hAconv : Convex ℝ A)
    (hin : Metric.closedBall x₀ η ⊆ A) (hy : y ∈ A) (hw_norm : ‖w‖ = 1)
    (hw_supp : ∀ a ∈ A, 0 ≤ inner ℝ w (a - y)) :
    let K := (fun x ↦ x - x₀) '' A
    let K_η := K + Metric.closedBall 0 η
    Metric.ball ((y - η • w) - x₀) r ⊆ (1 + r / (2 * η)) • K_η \ (1 - r / η) • K_η := by
  intro K K_η u hu
  let s₁ : ℝ := 1 + r / (2 * η)
  let s₂ : ℝ := 1 - r / η
  have hs₂_pos : 0 < s₂ := by
    have : r / η ≤ 1 / 2 := (div_le_div_iff₀ hη (by norm_num)).mpr (by linarith)
    dsimp [s₂]; linarith
  have hs₂_le_one : s₂ ≤ 1 := by
    have : 0 ≤ r / η := div_nonneg hr.le hη.le
    dsimp [s₂]; linarith
  have hK_conv : Convex ℝ K := by
    simpa [K, sub_eq_add_neg, add_comm] using hAconv.translate (-x₀)
  have hK_zero : (0 : EuclideanSpace ℝ (Fin q)) ∈ K :=
    ⟨x₀, hin (Metric.mem_closedBall_self hη.le), sub_self x₀⟩
  have hK_inball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) η ⊆ K := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    refine ⟨z + x₀, hin ?_, add_sub_cancel_right z x₀⟩
    rwa [Metric.mem_closedBall, dist_add_self_left]
  have hKη_conv : Convex ℝ K_η := convex_add_closedBall hK_conv η
  have hKη_inball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) (2 * η) ⊆ K_η := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hhalf : (1 / 2 : ℝ) • z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) η := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    refine ⟨(1 / 2 : ℝ) • z, hK_inball hhalf, (1 / 2 : ℝ) • z, hhalf, ?_⟩
    dsimp only; rw [← add_smul]; norm_num
  refine ⟨?_, ?_⟩
  · have hα_mem : (y - η • w) - x₀ ∈ K_η := by
      refine ⟨y - x₀, ⟨y, hy, rfl⟩, -(η • w), ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_smul, Real.norm_of_nonneg hη.le,
          hw_norm, mul_one]
      · dsimp only; abel
    have hball_smul : u - ((y - η • w) - x₀) ∈ (r / (2 * η)) • K_η := by
      have ht_pos : 0 < r / (2 * η) := div_pos hr (by positivity)
      have hnorm_lt : (r / (2 * η))⁻¹ • (u - ((y - η • w) - x₀)) ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin q)) (2 * η) := by
        have hdist : ‖u - ((y - η • w) - x₀)‖ < r := by
          simpa [dist_eq_norm] using Metric.mem_ball.mp hu
        rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_div]
        calc (2 * η / r) * ‖u - ((y - η • w) - x₀)‖ < (2 * η / r) * r :=
              mul_lt_mul_of_pos_left hdist (by positivity)
          _ = 2 * η := div_mul_cancel₀ _ hr.ne'
      refine ⟨(r / (2 * η))⁻¹ • (u - ((y - η • w) - x₀)),
        hKη_inball (Metric.ball_subset_closedBall hnorm_lt), ?_⟩
      dsimp only; rw [smul_inv_smul₀ ht_pos.ne']
    rw [show u = ((y - η • w) - x₀) + (u - ((y - η • w) - x₀)) from
      (add_sub_cancel _ u).symm,
      hKη_conv.add_smul zero_le_one (div_pos hr (by positivity)).le]
    exact Set.add_mem_add (by rwa [one_smul]) hball_smul
  · intro hu_in
    obtain ⟨_, ⟨k, hk, b, hb, rfl⟩, rfl⟩ := hu_in
    obtain ⟨a, ha, ha_eq⟩ := hK_conv.smul_mem_of_zero_mem hK_zero hk ⟨hs₂_pos.le, hs₂_le_one⟩
    have hdist_a : dist (s₂ • (k + b) + x₀) a ≤ η - r := by
      have ha' : a = s₂ • k + x₀ := eq_add_of_sub_eq ha_eq
      rw [dist_eq_norm, show s₂ • (k + b) + x₀ - a = s₂ • b by rw [ha', smul_add]; abel,
        norm_smul, Real.norm_of_nonneg hs₂_pos.le]
      have hb' : ‖b‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
      calc s₂ * ‖b‖ ≤ s₂ * η := mul_le_mul_of_nonneg_left hb' hs₂_pos.le
        _ = η - r := by dsimp [s₂]; field_simp
    have hinf_le : Metric.infDist (s₂ • (k + b) + x₀) A ≤ η - r :=
      (Metric.infDist_le_dist_of_mem ha).trans hdist_a
    have hball_x₀ : s₂ • (k + b) + x₀ ∈ Metric.ball (y - η • w) r := by
      rw [Metric.mem_ball, dist_eq_norm,
        show s₂ • (k + b) + x₀ - (y - η • w) = s₂ • (k + b) - ((y - η • w) - x₀) by abel]
      simpa [dist_eq_norm] using Metric.mem_ball.mp hu
    linarith [lt_infDist_of_mem_ball_deviation hη.le hy hw_norm hw_supp hball_x₀]

private lemma volume_shell_le_mul_ball_one {q : ℕ} {η R s₁ s₂ : ℝ} (hη : 0 < η) (hR : 0 < R)
    (hs₂_pos : 0 < s₂) (hs₂_le_s₁ : s₂ ≤ s₁)
    {A : Set (EuclideanSpace ℝ (Fin q))} {x₀ : EuclideanSpace ℝ (Fin q)}
    (hA : IsCompact A) (hAconv : Convex ℝ A)
    (hin : Metric.closedBall x₀ η ⊆ A) (hout : A ⊆ Metric.closedBall x₀ R) :
    let K_η := (fun x ↦ x - x₀) '' A + Metric.closedBall 0 η
    volume ((s₁ • K_η) \ (s₂ • K_η)) ≤
      ENNReal.ofReal (s₁ ^ q - s₂ ^ q) * ENNReal.ofReal ((R + η) ^ q) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin q)) 1) := by
  intro K_η
  have hs₁_pos : 0 < s₁ := hs₂_pos.trans_le hs₂_le_s₁
  have hK_conv : Convex ℝ ((fun x ↦ x - x₀) '' A) := by
    simpa [sub_eq_add_neg, add_comm] using hAconv.translate (-x₀)
  have hKη_conv : Convex ℝ K_η := convex_add_closedBall hK_conv η
  have hKη_cpt : IsCompact K_η :=
    (hA.image (continuous_id.sub continuous_const)).add (isCompact_closedBall 0 η)
  have hKη_zero : (0 : EuclideanSpace ℝ (Fin q)) ∈ K_η :=
    ⟨0, ⟨x₀, hin (Metric.mem_closedBall_self hη.le), sub_self x₀⟩,
      0, Metric.mem_closedBall_self hη.le, add_zero 0⟩
  have hKη_out : K_η ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) (R + η) := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have ha' : ‖a - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hout ha
    have hb' : ‖b‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
    exact (norm_add_le _ _).trans (add_le_add ha' hb')
  have hs₂K_sub : s₂ • K_η ⊆ s₁ • K_η := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(s₂ / s₁) • z, hKη_conv.smul_mem_of_zero_mem hKη_zero hz
      ⟨div_nonneg hs₂_pos.le hs₁_pos.le, (div_le_one hs₁_pos).mpr hs₂_le_s₁⟩, ?_⟩
    dsimp only; rw [smul_smul, mul_div_cancel₀ _ hs₁_pos.ne']
  have hs₂K_cpt : IsCompact (s₂ • K_η) := hKη_cpt.image (continuous_const_smul s₂)
  rw [measure_sdiff hs₂K_sub hs₂K_cpt.isClosed.measurableSet.nullMeasurableSet
      hs₂K_cpt.measure_lt_top.ne,
    Measure.addHaar_smul_of_nonneg volume hs₁_pos.le K_η,
    Measure.addHaar_smul_of_nonneg volume hs₂_pos.le K_η,
    finrank_euclideanSpace_fin,
    ← ENNReal.sub_mul (fun _ _ ↦ hKη_cpt.measure_lt_top.ne),
    ← ENNReal.ofReal_sub _ (pow_nonneg hs₂_pos.le q), mul_assoc]
  refine mul_le_mul_right ?_ _
  calc volume K_η ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) (R + η)) :=
        measure_mono hKη_out
    _ = ENNReal.ofReal ((R + η) ^ q) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin q)) 1) := by
        rw [Measure.addHaar_closedBall volume 0 (by positivity), finrank_euclideanSpace_fin]

private lemma card_le_of_isSeparatedBy_deviation_of_le_diam {q : ℕ} {ι : Type*}
    (hq : 1 ≤ q) {η R : ℝ} (hη : 0 < η) (hR : 0 < R)
    {A : Set (EuclideanSpace ℝ (Fin q))} {x₀ : EuclideanSpace ℝ (Fin q)}
    (hA : IsCompact A) (hAconv : Convex ℝ A)
    (hin : Metric.closedBall x₀ η ⊆ A) (hout : A ⊆ Metric.closedBall x₀ R)
    (S : Finset ι) (y w : ι → EuclideanSpace ℝ (Fin q))
    (hy : ∀ i ∈ S, y i ∈ A) (hw_norm : ∀ i ∈ S, ‖w i‖ = 1)
    (hw_supp : ∀ i ∈ S, ∀ a ∈ A, 0 ≤ inner ℝ (w i) (a - y i))
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 2 * (R + η))
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ε ≤ dist (y i - η • w i) (y j - η • w j)) :
    (S.card : ℝ) ≤ packConst q η R * ε ^ (-((q : ℝ) - 1)) := by
  classical
  have hnontriv : Nontrivial (EuclideanSpace ℝ (Fin q)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  let r : ℝ := min (ε / 2) (η / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hη)
  have hr_eps : 2 * r ≤ ε := by linarith [min_le_left (ε / 2) (η / 2)]
  have hr_eta_half : r ≤ η / 2 := min_le_right (ε / 2) (η / 2)
  let s₁ : ℝ := 1 + r / (2 * η)
  let s₂ : ℝ := 1 - r / η
  have hs₁_pos : 0 < s₁ := by dsimp [s₁]; positivity
  have hs₁_le : s₁ ≤ 5 / 4 := by
    have : r / (2 * η) ≤ 1 / 4 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    dsimp [s₁]; linarith
  have hs₂_pos : 0 < s₂ := by
    have : r / η ≤ 1 / 2 := (div_le_div_iff₀ hη (by norm_num)).mpr (by linarith)
    dsimp [s₂]; linarith
  have hs₂_le_s₁ : s₂ ≤ s₁ := by
    have : 0 ≤ r / η := div_nonneg hr_pos.le hη.le
    have : 0 ≤ r / (2 * η) := div_nonneg hr_pos.le (by positivity)
    dsimp [s₁, s₂]; linarith
  let K_η : Set (EuclideanSpace ℝ (Fin q)) := (fun x ↦ x - x₀) '' A + Metric.closedBall 0 η
  let α' : ι → EuclideanSpace ℝ (Fin q) := fun i ↦ (y i - η • w i) - x₀
  have hdisj : (S : Set ι).PairwiseDisjoint (fun i ↦ Metric.ball (α' i) r) := fun i hi j hj hij ↦
    Metric.ball_disjoint_ball (by
      have hdist : ε ≤ dist (α' i) (α' j) := by
        simpa [α', dist_eq_norm, sub_sub_sub_cancel_right] using hsep i hi j hj hij
      linarith)
  have hsum_vol : ∑ i ∈ S, volume (Metric.ball (α' i) r) ≤ volume ((s₁ • K_η) \ (s₂ • K_η)) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
    exact measure_mono (Set.iUnion₂_subset fun i hi ↦
      ball_deviation_subset_shell hη hr_pos hr_eta_half hAconv hin (hy i hi) (hw_norm i hi)
        (hw_supp i hi))
  have hvol_lhs : ∑ i ∈ S, volume (Metric.ball (α' i) r) =
      (S.card : ℝ≥0∞) * ENNReal.ofReal (r ^ q) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin q)) 1) := by
    have hterm : ∀ i ∈ S, volume (Metric.ball (α' i) r) =
        ENNReal.ofReal (r ^ q) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin q)) 1) :=
      fun i _ ↦ by rw [Measure.addHaar_ball volume (α' i) hr_pos.le, finrank_euclideanSpace_fin]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have henn : (S.card : ℝ≥0∞) * ENNReal.ofReal (r ^ q) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin q)) 1) ≤
      (ENNReal.ofReal (s₁ ^ q - s₂ ^ q) * ENNReal.ofReal ((R + η) ^ q)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin q)) 1) :=
    hvol_lhs.symm.trans_le (hsum_vol.trans
      (volume_shell_le_mul_ball_one hη hR hs₂_pos hs₂_le_s₁ hA hAconv hin hout))
  have henn' : (S.card : ℝ≥0∞) * ENNReal.ofReal (r ^ q) ≤
      ENNReal.ofReal (s₁ ^ q - s₂ ^ q) * ENNReal.ofReal ((R + η) ^ q) :=
    (ENNReal.mul_le_mul_iff_left (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      measure_ball_lt_top.ne).mp henn
  have hreal : (S.card : ℝ) * r ^ q ≤ (s₁ ^ q - s₂ ^ q) * (R + η) ^ q := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (sub_nonneg.mpr (pow_le_pow_left₀ hs₂_pos.le hs₂_le_s₁ q))] at henn'
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hs₂_pos.le
      hs₂_le_s₁ q)) (pow_nonneg (by positivity) q))).mp henn'
  have hpow_diff : s₁ ^ q - s₂ ^ q ≤ (q : ℝ) * (5 / 4 : ℝ) ^ (q - 1) * (3 * r / (2 * η)) := by
    have h1 := pow_sub_pow_le_mul_sub (q := q) hs₂_pos.le hs₂_le_s₁
    have h2 : s₁ ^ (q - 1) ≤ (5 / 4 : ℝ) ^ (q - 1) := pow_le_pow_left₀ hs₁_pos.le hs₁_le (q - 1)
    rw [show s₁ - s₂ = 3 * r / (2 * η) by dsimp [s₁, s₂]; field_simp; ring] at h1
    calc s₁ ^ q - s₂ ^ q ≤ (q : ℝ) * s₁ ^ (q - 1) * (3 * r / (2 * η)) := h1
      _ ≤ (q : ℝ) * (5 / 4 : ℝ) ^ (q - 1) * (3 * r / (2 * η)) := by gcongr
  have hcard_rq1 : (S.card : ℝ) * r ^ (q - 1) ≤
      (3 * (q : ℝ) / (2 * η)) * (5 / 4 : ℝ) ^ (q - 1) * (R + η) ^ q := by
    have hcard_r : (S.card : ℝ) * r ^ q ≤
        ((3 * (q : ℝ) / (2 * η)) * (5 / 4 : ℝ) ^ (q - 1) * (R + η) ^ q) * r := by
      calc (S.card : ℝ) * r ^ q ≤ (s₁ ^ q - s₂ ^ q) * (R + η) ^ q := hreal
        _ ≤ ((q : ℝ) * (5 / 4 : ℝ) ^ (q - 1) * (3 * r / (2 * η))) * (R + η) ^ q := by gcongr
        _ = ((3 * (q : ℝ) / (2 * η)) * (5 / 4 : ℝ) ^ (q - 1) * (R + η) ^ q) * r := by ring
    have hrq : r ^ q = r ^ (q - 1) * r := by
      conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ]
    rw [hrq, ← mul_assoc] at hcard_r
    exact le_of_mul_le_mul_right hcard_r hr_pos
  have hr_inv : r⁻¹ ≤ (4 * (R + η) / η) * ε⁻¹ := by
    rcases le_total (ε / 2) (η / 2) with hmin | hmin
    · dsimp only [r]
      rw [min_eq_left hmin, inv_div, div_eq_mul_inv 2 ε]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hη).mpr (by linarith)) (inv_nonneg.mpr hε.le)
    · dsimp only [r]
      rw [min_eq_right hmin, inv_div, le_mul_inv_iff₀ hε]
      calc 2 / η * ε ≤ 2 / η * (2 * (R + η)) := mul_le_mul_of_nonneg_left hε_le (by positivity)
        _ = 4 * (R + η) / η := by ring
  have hε_rpow : ε ^ (-((q : ℝ) - 1)) = (ε⁻¹) ^ (q - 1) := by
    rw [Real.rpow_neg hε.le, ← Real.inv_rpow hε.le,
      show ((q : ℝ) - 1) = ((q - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hq, Nat.cast_one],
      Real.rpow_natCast]
  have hcard_inv : (S.card : ℝ) ≤
      (3 * (q : ℝ) / (2 * η)) * (5 / 4 : ℝ) ^ (q - 1) * (R + η) ^ q * (r⁻¹) ^ (q - 1) := by
    rw [← le_div_iff₀ (pow_pos hr_pos (q - 1))] at hcard_rq1
    simpa [div_eq_mul_inv, inv_pow] using hcard_rq1
  calc (S.card : ℝ)
      ≤ (3 * (q : ℝ) / (2 * η)) * ((5 / 4 : ℝ) * r⁻¹) ^ (q - 1) * (R + η) ^ q := by
        rw [mul_pow]; linarith [hcard_inv]
    _ ≤ (3 * (q : ℝ) / (2 * η)) * ((5 / 4 : ℝ) * ((4 * (R + η) / η) * ε⁻¹)) ^ (q - 1) *
          (R + η) ^ q := by gcongr
    _ = (3 * (q : ℝ) / (2 * η)) * ((5 * (R + η) / η) * ε⁻¹) ^ (q - 1) * (R + η) ^ q := by
        congr 3; ring
    _ = packConst q η R * ε ^ (-((q : ℝ) - 1)) := by
        rw [mul_pow, ← hε_rpow, packConst_def]; ring

/-- **Outer-parallel volume-shell packing bound**: if a finite family of points `y i ∈ A` with unit
inward supporting normals `w i` has `ε`-separated deviation vectors `y i - η • w i` (`0 < ε`),
and `Metric.closedBall x₀ η ⊆ A ⊆ Metric.closedBall x₀ R` for compact convex `A`, then
`(S.card : ℝ) ≤ 1 + packConst q η R * ε ^ (-((q : ℝ) - 1))`. -/
theorem card_le_of_isSeparatedBy_deviation {q : ℕ} {ι : Type*}
    (hq : 1 ≤ q) {η R : ℝ} (hη : 0 < η) (hR : 0 < R)
    {A : Set (EuclideanSpace ℝ (Fin q))} {x₀ : EuclideanSpace ℝ (Fin q)}
    (hA : IsCompact A) (hAconv : Convex ℝ A)
    (hin : Metric.closedBall x₀ η ⊆ A) (hout : A ⊆ Metric.closedBall x₀ R)
    (S : Finset ι) (y w : ι → EuclideanSpace ℝ (Fin q))
    (hy : ∀ i ∈ S, y i ∈ A) (hw_norm : ∀ i ∈ S, ‖w i‖ = 1)
    (hw_supp : ∀ i ∈ S, ∀ a ∈ A, 0 ≤ inner ℝ (w i) (a - y i))
    {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ε ≤ dist (y i - η • w i) (y j - η • w j)) :
    (S.card : ℝ) ≤ 1 + packConst q η R * ε ^ (-((q : ℝ) - 1)) := by
  by_cases hle : ε ≤ 2 * (R + η)
  · have hbound := card_le_of_isSeparatedBy_deviation_of_le_diam hq hη hR hA hAconv hin hout S y w
      hy hw_norm hw_supp hε hle hsep
    linarith
  · push Not at hle
    have hcard_le_one : S.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      by_contra hne
      have hdist_le : dist (y i - η • w i) (y j - η • w j) ≤ 2 * (R + η) := by
        have hmem_ball : ∀ k ∈ S, dist (y k - η • w k) x₀ ≤ R + η := fun k hk ↦ by
          have hyk : dist (y k) x₀ ≤ R := Metric.mem_closedBall.mp (hout (hy k hk))
          rw [dist_eq_norm, show y k - η • w k - x₀ = (y k - x₀) - η • w k by abel]
          calc ‖(y k - x₀) - η • w k‖ ≤ ‖y k - x₀‖ + ‖η • w k‖ := norm_sub_le _ _
            _ = dist (y k) x₀ + η := by
                rw [dist_eq_norm, norm_smul, Real.norm_of_nonneg hη.le, hw_norm k hk, mul_one]
            _ ≤ R + η := by gcongr
        calc dist (y i - η • w i) (y j - η • w j)
            ≤ dist (y i - η • w i) x₀ + dist x₀ (y j - η • w j) := dist_triangle _ _ _
          _ = dist (y i - η • w i) x₀ + dist (y j - η • w j) x₀ := by rw [dist_comm x₀]
          _ ≤ (R + η) + (R + η) := add_le_add (hmem_ball i hi) (hmem_ball j hj)
          _ = 2 * (R + η) := by ring
      linarith [hsep i hi j hj hne]
    have hcast : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard_le_one
    have hnn : 0 ≤ packConst q η R * ε ^ (-((q : ℝ) - 1)) :=
      mul_nonneg (packConst_pos hq hη hR).le (Real.rpow_nonneg hε.le _)
    linarith

/-- Sharp outer-parallel volume-shell packing bound without the additive `+ 1` term when `ε ≤ η`.
-/
theorem card_le_of_isSeparatedBy_deviation_of_le {q : ℕ} {ι : Type*}
    (hq : 1 ≤ q) {η R : ℝ} (hη : 0 < η) (hR : 0 < R)
    {A : Set (EuclideanSpace ℝ (Fin q))} {x₀ : EuclideanSpace ℝ (Fin q)}
    (hA : IsCompact A) (hAconv : Convex ℝ A)
    (hin : Metric.closedBall x₀ η ⊆ A) (hout : A ⊆ Metric.closedBall x₀ R)
    (S : Finset ι) (y w : ι → EuclideanSpace ℝ (Fin q))
    (hy : ∀ i ∈ S, y i ∈ A) (hw_norm : ∀ i ∈ S, ‖w i‖ = 1)
    (hw_supp : ∀ i ∈ S, ∀ a ∈ A, 0 ≤ inner ℝ (w i) (a - y i))
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ η)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ε ≤ dist (y i - η • w i) (y j - η • w j)) :
    (S.card : ℝ) ≤ packConst q η R * ε ^ (-((q : ℝ) - 1)) := by
  have hη_le_R : η ≤ R := by
    let e₀ : Fin q := ⟨0, hq⟩
    let p := x₀ + η • EuclideanSpace.single e₀ (1 : ℝ)
    have hsingle : ‖EuclideanSpace.single e₀ (1 : ℝ)‖ = 1 := by
      rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
    have hp_in : p ∈ Metric.closedBall x₀ η := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp [p, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hη.le, hsingle]
    have hp_out := hout (hin hp_in)
    rw [Metric.mem_closedBall, dist_eq_norm] at hp_out
    simpa [p, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hη.le, hsingle] using hp_out
  exact card_le_of_isSeparatedBy_deviation_of_le_diam hq hη hR hA hAconv hin hout S y w hy hw_norm
    hw_supp hε (by linarith) hsep

end DeviationAndPacking

/-! ### 3. Generic $H(r, A)$-Sequence Convergence Rate -/

section HSequenceRate

private lemma isHSequence_cut_geometry {q : ℕ} {r η R : ℝ}
    (hη : 0 < η) (hR : 0 < R)
    {A : Set (EuclideanSpace ℝ (Fin q))} {P : ℕ → Set (EuclideanSpace ℝ (Fin q))}
    {x₀ : EuclideanSpace ℝ (Fin q)}
    (hH : IsHSequence r A P) (hin : Metric.closedBall x₀ η ⊆ A)
    (hP0_out : P 0 ⊆ Metric.closedBall x₀ R) (i : ℕ)
    (hpos : 0 < Metric.hausdorffDist (P i) A) :
    ∃ y u v : EuclideanSpace ℝ (Fin q),
      y ∈ A ∧ ‖u‖ = 1 ∧ (∀ a ∈ A, 0 ≤ inner ℝ u (a - y)) ∧
        v ∈ P i ∧ (∀ j, i < j → ∀ z ∈ P j, 0 ≤ inner ℝ u (z - y)) ∧
        (η * r / R) * Metric.hausdorffDist (P i) A ≤ inner ℝ u (y - v) := by
  obtain ⟨w, hPsucc, hstep⟩ := hH.2.2.2.2.2 i
  rw [hausdorffDist_eq_directedHausdorffDist_of_subset (hH.isCompact_P i) (hH.nonempty_P i)
    (hH.isCompact_P (i + 1)) (hH.nonempty_P (i + 1)) (hH.subset_succ i)] at hstep
  obtain ⟨v, hvPi, hv_eq⟩ :=
    Metric.exists_mem_infDist_eq_directedHausdorffDist (hH.isCompact_P i) (hH.nonempty_P i)
  have hv_inf : r * Metric.hausdorffDist (P i) A ≤ Metric.infDist v (P (i + 1)) := by rwa [hv_eq]
  have hv_inf_pos : 0 < Metric.infDist v (P (i + 1)) :=
    lt_of_lt_of_le (mul_pos hH.r_pos hpos) hv_inf
  have hv_not_half : v ∉ inwardHalfspace w A := fun hmem ↦
    hv_inf_pos.ne' (Metric.infDist_zero_of_mem (hPsucc ▸ ⟨hvPi, hmem⟩))
  rw [mem_inwardHalfspace_iff] at hv_not_half
  push Not at hv_not_half
  have hw0 : w ≠ 0 := by
    intro hw_eq; subst hw_eq
    have himg : (inner ℝ (0 : EuclideanSpace ℝ (Fin q)) ·) '' A = {0} := by
      ext t; simp only [Set.mem_image, inner_zero_left, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨a, ha⟩ := hH.nonempty_A; ⟨a, ha, h.symm⟩⟩
    rw [inner_zero_left, himg, csInf_singleton] at hv_not_half
    exact lt_irrefl 0 hv_not_half
  have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let u : EuclideanSpace ℝ (Fin q) := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwnorm_pos.le),
      inv_mul_cancel₀ hwnorm_pos.ne']
  have hwu : ∀ z : EuclideanSpace ℝ (Fin q), inner ℝ w z = ‖w‖ * inner ℝ u z := fun z ↦ by
    dsimp only [u]
    rw [inner_smul_left, RCLike.conj_to_real, ← mul_assoc, mul_inv_cancel₀ hwnorm_pos.ne', one_mul]
  obtain ⟨y, hyA, hymin⟩ := hH.isCompact_A.exists_isMinOn hH.nonempty_A
    (innerSL ℝ u).continuous.continuousOn
  have hu_supp : ∀ a ∈ A, 0 ≤ inner ℝ u (a - y) := fun a ha ↦ by
    rw [inner_sub_right]; linarith [show inner ℝ u y ≤ inner ℝ u a from hymin ha]
  have hw_le_sInf : inner ℝ w y ≤ sInf ((inner ℝ w ·) '' A) := by
    refine le_csInf (hH.nonempty_A.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    dsimp only; rw [hwu y, hwu a]
    exact mul_le_mul_of_nonneg_left (hymin ha) hwnorm_pos.le
  have hsInf_le_w : sInf ((inner ℝ w ·) '' A) ≤ inner ℝ w y :=
    csInf_le (hH.isCompact_A.image (innerSL ℝ w).continuous).bddBelow ⟨y, hyA, rfl⟩
  have hu_lt : inner ℝ u v < inner ℝ u y := by
    have hw_lt : inner ℝ w v < inner ℝ w y := hv_not_half.trans_le hsInf_le_w
    rw [hwu v, hwu y] at hw_lt
    exact lt_of_mul_lt_mul_left hw_lt hwnorm_pos.le
  let δ : ℝ := inner ℝ u (y - v)
  have hδ_pos : 0 < δ := by dsimp only [δ]; rw [inner_sub_right]; linarith
  have hx₀_supp : η ≤ inner ℝ u (x₀ - y) := by
    let z₀ : EuclideanSpace ℝ (Fin q) := x₀ - η • u
    have hz₀_mem : z₀ ∈ Metric.closedBall x₀ η := by
      rw [Metric.mem_closedBall, dist_eq_norm, show z₀ - x₀ = -(η • u) by dsimp [z₀]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hη.le, hu_norm, mul_one]
    have hcalc : inner ℝ u (z₀ - y) = inner ℝ u (x₀ - y) - η := by
      rw [show z₀ - y = (x₀ - y) - η • u by dsimp [z₀]; abel, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    linarith [hu_supp z₀ (hin hz₀_mem)]
  let t : ℝ := δ / (η + δ)
  have ht_pos : 0 < t := div_pos hδ_pos (by linarith)
  have ht_lt_one : t < 1 := by dsimp only [t]; rw [div_lt_one (by linarith)]; linarith
  let p : EuclideanSpace ℝ (Fin q) := (1 - t) • v + t • x₀
  have hp_Pi : p ∈ P i :=
    (hH.isPolytope i).convex hvPi (hH.subset i (hin (Metric.mem_closedBall_self hη.le)))
      (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
  have hp_half : p ∈ inwardHalfspace w A := by
    rw [mem_inwardHalfspace_iff]
    have hp_inner_u : 0 ≤ inner ℝ u (p - y) := by
      have hdecomp : p - y = (1 - t) • (v - y) + t • (x₀ - y) := by
        dsimp only [p]; rw [smul_sub, smul_sub, sub_smul, one_smul, sub_smul, one_smul]; abel
      rw [hdecomp, inner_add_right, inner_smul_right, inner_smul_right,
        show inner ℝ u (v - y) = -δ by dsimp [δ]; rw [← inner_neg_right, neg_sub]]
      have hmul_η : t * η ≤ t * inner ℝ u (x₀ - y) := mul_le_mul_of_nonneg_left hx₀_supp ht_pos.le
      have hcancel : (1 - t) * (-δ) + t * η = 0 := by dsimp only [t]; field_simp; ring
      linarith
    have hp_inner_w : inner ℝ w y ≤ inner ℝ w p := by
      rw [hwu y, hwu p]
      exact mul_le_mul_of_nonneg_left (by rw [inner_sub_right] at hp_inner_u; linarith)
        hwnorm_pos.le
    exact hsInf_le_w.trans hp_inner_w
  have hdist_vp : dist v p ≤ (δ / η) * R := by
    have hv_ball : dist v x₀ ≤ R := Metric.mem_closedBall.mp (hP0_out (hH.subset_initial i hvPi))
    rw [dist_eq_norm, show v - p = t • (v - x₀) by
        dsimp only [p]; rw [sub_smul, one_smul, smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
    have ht_le : t ≤ δ / η := by
      dsimp only [t]
      exact div_le_div_of_nonneg_left hδ_pos.le hη (by linarith)
    calc t * dist v x₀ ≤ (δ / η) * dist v x₀ := mul_le_mul_of_nonneg_right ht_le dist_nonneg
      _ ≤ (δ / η) * R := mul_le_mul_of_nonneg_left hv_ball (div_nonneg hδ_pos.le hη.le)
  have hbound : (η * r / R) * Metric.hausdorffDist (P i) A ≤ δ := by
    have hstep' : r * Metric.hausdorffDist (P i) A ≤ (δ / η) * R :=
      hv_inf.trans ((Metric.infDist_le_dist_of_mem (hPsucc ▸ ⟨hp_Pi, hp_half⟩)).trans hdist_vp)
    rw [div_mul_eq_mul_div, div_le_iff₀ hR]
    nlinarith [mul_le_mul_of_nonneg_left hstep' hη.le,
      show η * ((δ / η) * R) = δ * R by field_simp]
  refine ⟨y, u, v, hyA, hu_norm, hu_supp, hvPi, ?_, hbound⟩
  intro j hij z hzPj
  have hz_succ : z ∈ P (i + 1) := hH.antitone hij hzPj
  rw [hPsucc] at hz_succ
  have hw_le_z : inner ℝ w y ≤ inner ℝ w z :=
    hw_le_sInf.trans (mem_inwardHalfspace_iff.mp hz_succ.2)
  rw [hwu y, hwu z] at hw_le_z
  have hu_le : inner ℝ u y ≤ inner ℝ u z := le_of_mul_le_mul_left hw_le_z hwnorm_pos
  rw [inner_sub_right]
  linarith

private lemma isHSequence_deviation_sep_of_lt {q : ℕ} {r η R : ℝ} (hη : 0 < η) (hR : 0 < R)
    {A : Set (EuclideanSpace ℝ (Fin q))} {P : ℕ → Set (EuclideanSpace ℝ (Fin q))}
    {x₀ : EuclideanSpace ℝ (Fin q)} (hH : IsHSequence r A P)
    (hP0_out : P 0 ⊆ Metric.closedBall x₀ R) (hA_out : A ⊆ Metric.closedBall x₀ R)
    {k : ℕ} {y u v : Fin k → EuclideanSpace ℝ (Fin q)}
    (hy : ∀ i, y i ∈ A) (hu_supp : ∀ i, ∀ a ∈ A, 0 ≤ inner ℝ (u i) (a - y i))
    (hvP : ∀ i : Fin k, v i ∈ P i)
    (hmem_ge : ∀ i : Fin k, ∀ j : ℕ, (i : ℕ) < j → ∀ z ∈ P j, 0 ≤ inner ℝ (u i) (z - y i))
    (hdepth : ∀ i : Fin k,
      (η * r / R) * Metric.hausdorffDist (P i) A ≤ inner ℝ (u i) (y i - v i))
    {i j : Fin k} (hij : i < j) :
    (η ^ 2 * r / (2 * R ^ 2)) * Metric.hausdorffDist (P k) A ≤
      dist (y i - η • u i) (y j - η • u j) := by
  have hvj_ge : 0 ≤ inner ℝ (u i) (v j - y i) := hmem_ge i j hij (v j) (hvP j)
  have hyi_le : inner ℝ (u j) (y j - y i) ≤ 0 := by
    have h1 := hu_supp j (y i) (hy i)
    rw [show y j - y i = -(y i - y j) by abel, inner_neg_right]
    linarith
  have hvj_yi_norm : ‖v j - y i‖ ≤ 2 * R := by
    have hvj_ball : dist (v j) x₀ ≤ R :=
      Metric.mem_closedBall.mp (hP0_out (hH.subset_initial j (hvP j)))
    have hyi_ball : dist (y i) x₀ ≤ R := Metric.mem_closedBall.mp (hA_out (hy i))
    calc ‖v j - y i‖ = dist (v j) (y i) := (dist_eq_norm _ _).symm
      _ ≤ dist (v j) x₀ + dist x₀ (y i) := dist_triangle _ _ _
      _ = dist (v j) x₀ + dist (y i) x₀ := by rw [dist_comm x₀]
      _ ≤ R + R := add_le_add hvj_ball hyi_ball
      _ = 2 * R := by ring
  have hstep_j : (η * r / R) * Metric.hausdorffDist (P k) A ≤ ‖u i - u j‖ * (2 * R) := by
    have hanti : Metric.hausdorffDist (P k) A ≤ Metric.hausdorffDist (P j) A :=
      hH.hausdorffDist_antitone (Fin.is_lt j).le
    calc (η * r / R) * Metric.hausdorffDist (P k) A
        ≤ (η * r / R) * Metric.hausdorffDist (P j) A :=
          mul_le_mul_of_nonneg_left hanti (by positivity [hH.r_pos])
      _ ≤ inner ℝ (u j) (y j - v j) := hdepth j
      _ = inner ℝ (u j) (y j - y i) + inner ℝ (u j) (y i - v j) := by
          rw [← inner_add_right]; congr 1; abel
      _ ≤ inner ℝ (u j) (y i - v j) + inner ℝ (u i) (v j - y i) := by linarith
      _ = inner ℝ (u i - u j) (v j - y i) := by
          rw [inner_sub_left, show y i - v j = -(v j - y i) by abel, inner_neg_right]; ring
      _ ≤ ‖u i - u j‖ * ‖v j - y i‖ := real_inner_le_norm _ _
      _ ≤ ‖u i - u j‖ * (2 * R) := mul_le_mul_of_nonneg_left hvj_yi_norm (norm_nonneg _)
  have hu_diff : (η * r / (2 * R ^ 2)) * Metric.hausdorffDist (P k) A ≤ ‖u i - u j‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * R ^ 2)]
    have hmul : (η * r / R) * Metric.hausdorffDist (P k) A * R ≤ ‖u i - u j‖ * (2 * R) * R :=
      mul_le_mul_of_nonneg_right hstep_j hR.le
    have hleft : (η * r / R) * Metric.hausdorffDist (P k) A * R =
        η * r * Metric.hausdorffDist (P k) A := by field_simp
    linarith [show ‖u i - u j‖ * (2 * R) * R = ‖u i - u j‖ * (2 * R ^ 2) by ring]
  have hdev := (norm_deviation_sub_ge_of_inner_supp hη.le
    (hu_supp i (y j) (hy j)) (hu_supp j (y i) (hy i))).2.1
  rw [← dist_eq_norm] at hdev
  calc (η ^ 2 * r / (2 * R ^ 2)) * Metric.hausdorffDist (P k) A
      = η * ((η * r / (2 * R ^ 2)) * Metric.hausdorffDist (P k) A) := by ring
    _ ≤ η * ‖u i - u j‖ := mul_le_mul_of_nonneg_left hu_diff hη.le
    _ ≤ dist (y i - η • u i) (y j - η • u j) := hdev

/-- Any `$H(r, A)$-sequence` in `EuclideanSpace ℝ (Fin q)` (`2 ≤ q`) approximating a compact
convex set `A` with nonempty interior satisfies `Metric.hausdorffDist (P k) A ≤ C * k ^ (1/(1-q))`
for all `k ≥ 1`. -/
theorem isHSequence_rate_one_div_sub_one {q : ℕ} (hq : 2 ≤ q) {r : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin q))} {P : ℕ → Set (EuclideanSpace ℝ (Fin q))}
    (hH : IsHSequence r A P) (hAint : (interior A).Nonempty) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      Metric.hausdorffDist (P k) A ≤ C * (k : ℝ) ^ ((1 : ℝ) / (1 - (q : ℝ))) := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  obtain ⟨x₀, η, hη, hin⟩ := inball_subset_of_nonempty_interior hAint
  obtain ⟨R₁, hR₁⟩ := (hH.isCompact_P 0).isBounded.subset_closedBall x₀
  let R : ℝ := max R₁ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1)
  have hP0_out : P 0 ⊆ Metric.closedBall x₀ R :=
    hR₁.trans (Metric.closedBall_subset_closedBall (le_max_left R₁ 1))
  have hA_out : A ⊆ Metric.closedBall x₀ R := (hH.subset 0).trans hP0_out
  let c₀ : ℝ := η ^ 2 * r / (2 * R ^ 2)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity [hH.r_pos]
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  let C : ℝ := max (Metric.hausdorffDist (P 0) A + 1)
    (c₀⁻¹ * (2 * packConst q η R) ^ ((1 : ℝ) / ((q : ℝ) - 1)))
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (by linarith [Metric.hausdorffDist_nonneg (s := P 0) (t := A)]) (le_max_left _ _)
  refine ⟨C, hC_pos, fun k hk ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have h10 := hH.hausdorffDist_antitone (by norm_num : 0 ≤ 1)
    have hle : Metric.hausdorffDist (P 1) A ≤ C := (h10.trans (by linarith)).trans (le_max_left _ _)
    simpa using hle
  · by_cases hzero : Metric.hausdorffDist (P k) A ≤ 0
    · rw [le_antisymm hzero Metric.hausdorffDist_nonneg]
      exact mul_nonneg hC_pos.le (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    · push Not at hzero
      choose y u v hy hu_norm hu_supp hvP hmem_ge hdepth using fun i : Fin k ↦
        isHSequence_cut_geometry hη hR hH hin hP0_out i
          (hzero.trans_le (hH.hausdorffDist_antitone i.isLt.le))
      let ε : ℝ := c₀ * Metric.hausdorffDist (P k) A
      have hε_pos : 0 < ε := mul_pos hc₀_pos hzero
      have hsep : ∀ i ∈ (Finset.univ : Finset (Fin k)), ∀ j ∈ (Finset.univ : Finset (Fin k)),
          i ≠ j → ε ≤ dist (y i - η • u i) (y j - η • u j) := fun i _ j _ hij ↦ by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact isHSequence_deviation_sep_of_lt hη hR hH hP0_out hA_out hy hu_supp hvP hmem_ge
            hdepth hlt
        · rw [dist_comm]
          exact isHSequence_deviation_sep_of_lt hη hR hH hP0_out hA_out hy hu_supp hvP hmem_ge
            hdepth hgt
      have hpack := card_le_of_isSeparatedBy_deviation hq1 hη hR hH.isCompact_A hH.convex_A
        hin hA_out Finset.univ y u (fun i _ ↦ hy i) (fun i _ ↦ hu_norm i)
        (fun i _ a ha ↦ hu_supp i a ha) hε_pos hsep
      rw [Finset.card_univ, Fintype.card_fin] at hpack
      have hk_le : (k : ℝ) ≤ (2 * packConst q η R) * (ε ^ ((q : ℝ) - 1))⁻¹ := by
        have hk2_real : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        rw [Real.rpow_neg hε_pos.le] at hpack
        linarith
      have hε_pow_le : ε ^ ((q : ℝ) - 1) ≤ (2 * packConst q η R) * (k : ℝ) ^ (-1 : ℝ) := by
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have hε_pow_pos : 0 < ε ^ ((q : ℝ) - 1) := Real.rpow_pos_of_pos hε_pos _
        have h1 : (k : ℝ) * ε ^ ((q : ℝ) - 1) ≤ 2 * packConst q η R := by
          have := mul_le_mul_of_nonneg_right hk_le hε_pow_pos.le
          rwa [mul_assoc, inv_mul_cancel₀ hε_pow_pos.ne', mul_one] at this
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hk_pos]
        linarith
      have hrpow_le : ε ≤
          (2 * packConst q η R) ^ ((1 : ℝ) / ((q : ℝ) - 1)) *
            (k : ℝ) ^ ((1 : ℝ) / (1 - (q : ℝ))) := by
        have hinv_pos : 0 < (1 : ℝ) / ((q : ℝ) - 1) := div_pos zero_lt_one hq_sub_pos
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hε_pos.le _) hε_pow_le hinv_pos.le
        rw [← Real.rpow_mul hε_pos.le, mul_one_div_cancel hq_sub_pos.ne', Real.rpow_one,
          Real.mul_rpow (mul_nonneg (by norm_num) (packConst_pos hq1 hη hR).le)
            (Real.rpow_nonneg (Nat.cast_nonneg k) _),
          ← Real.rpow_mul (Nat.cast_nonneg k),
          show (-1 : ℝ) * ((1 : ℝ) / ((q : ℝ) - 1)) = (1 : ℝ) / (1 - (q : ℝ)) by
            have : 1 - (q : ℝ) ≠ 0 := by linarith [hq_sub_pos]
            field_simp; ring] at h1
        exact h1
      have hdist_le : Metric.hausdorffDist (P k) A ≤
          (c₀⁻¹ * (2 * packConst q η R) ^ ((1 : ℝ) / ((q : ℝ) - 1))) *
            (k : ℝ) ^ ((1 : ℝ) / (1 - (q : ℝ))) := by
        have hmul := mul_le_mul_of_nonneg_left hrpow_le (inv_nonneg.mpr hc₀_pos.le)
        rw [show c₀⁻¹ * ε = Metric.hausdorffDist (P k) A by
          dsimp only [ε]; rw [← mul_assoc, inv_mul_cancel₀ hc₀_pos.ne', one_mul]] at hmul
        simpa [mul_assoc] using hmul
      exact hdist_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (Nat.cast_nonneg k) _))

/-- Asymptotic big-O rate
`(fun k ↦ Metric.hausdorffDist (P k) A) =O[atTop] (fun k ↦ k ^ (1/(1-q)))`
for any `$H(r, A)$-sequence` in `EuclideanSpace ℝ (Fin q)` (`2 ≤ q`) when
`(interior A).Nonempty`. -/
theorem isHSequence_isBigO {q : ℕ} (hq : 2 ≤ q) {r : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin q))} {P : ℕ → Set (EuclideanSpace ℝ (Fin q))}
    (hH : IsHSequence r A P) (hAint : (interior A).Nonempty) :
    (fun k : ℕ ↦ Metric.hausdorffDist (P k) A) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ ((1 : ℝ) / (1 - (q : ℝ)))) := by
  obtain ⟨C, _, hC⟩ := isHSequence_rate_one_div_sub_one hq hH hAint
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  rw [Real.norm_of_nonneg Metric.hausdorffDist_nonneg,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
  exact hC k hk

/-- Convergence `Metric.hausdorffDist (P k) A → 0` as `k → ∞` for any `$H(r, A)$-sequence` in
`EuclideanSpace ℝ (Fin q)` (`2 ≤ q`) when `(interior A).Nonempty`. -/
theorem isHSequence_tendsto_zero {q : ℕ} (hq : 2 ≤ q) {r : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin q))} {P : ℕ → Set (EuclideanSpace ℝ (Fin q))}
    (hH : IsHSequence r A P) (hAint : (interior A).Nonempty) :
    Filter.Tendsto (fun k : ℕ ↦ Metric.hausdorffDist (P k) A) Filter.atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := isHSequence_rate_one_div_sub_one hq hH hAint
  have h2q : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : 0 < (1 : ℝ) / ((q : ℝ) - 1) := div_pos zero_lt_one (by linarith)
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ ((1 : ℝ) / (1 - (q : ℝ))))
      Filter.atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop).congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    congr 1
    have hne : (q : ℝ) - 1 ≠ 0 := by linarith
    have hne' : 1 - (q : ℝ) ≠ 0 := by linarith
    field_simp; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [mul_zero] using tendsto_const_nhds.mul hpow)
    (Filter.Eventually.of_forall fun _ ↦ Metric.hausdorffDist_nonneg)
    (Filter.eventually_atTop.mpr ⟨1, hC⟩)

end HSequenceRate

end Papers.arxiv_2606_05617.ConvexVectorOpt

end
