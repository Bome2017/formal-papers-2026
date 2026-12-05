module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ionel Popescu and Tushar Vaidya,
"Rank-One Fluctuations in Averaging-Learning Dynamics", arXiv:2607.18690 (v1),
https://arxiv.org/abs/2607.18690. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Matrix.Normed

/-!
# Oscillation, Dobrushin Contraction, and Averaging-Learning Backward Products

Formalization of Sections 1 and 2 of Ionel Popescu and Tushar Vaidya,
*Rank-One Fluctuations in Averaging-Learning Dynamics* (`arXiv:2607.18690v1`), developing the
disagreement decomposition, row-total-variation Dobrushin contraction for matrices with constant
row sums, the endogenous averaging-learning linear recursion, backward matrix products, and
exponential decay of Dobrushin product factors under uniform summability.

## Main declarations

All declarations live in `namespace Papers.arxiv_2607_18690`.

* **All-ones matrix and disagreement decomposition**:
  * `onesMatrix`, `onesMatrix_eq_vecMulVec`, `transpose_onesMatrix`,
    `posSemidef_onesMatrix`, `inv_card_smul_onesMatrix_mem_rowStochastic`
  * `disagreementSubspace`, `vecMean`, `disagreementPart`,
    `disagreementPart_mem_disagreementSubspace`,
    `eq_vecMean_smul_add_disagreementPart`, `spanSeminorm_disagreementPart`,
    `spanSeminorm_eq_sup'_abs_sub`
* **Constant row sums and Dobrushin contraction**:
  * `HasConstRowSum`, `rowTvDobrushin`,
    `rowTvDobrushin_eq_half_sup'_sum_abs`, `rowTvDobrushin_le_linfty_opNorm`,
    `rowTvDobrushin_eq_dobrushinCoeff`
  * `norm_le_spanSeminorm_of_mem_disagreementSubspace`,
    `norm_le_spanSeminorm_and_le_two_mul_norm`,
    `spanSeminorm_mulVec_le_rowTvDobrushin_mul`,
    `rowTvDobrushin_eq_sSup_spanSeminorm`, `rowTvDobrushin_mul_le`,
    `rowTvDobrushin_le_one_of_mem_rowStochastic`
* **Averaging-learning recursion, backward products, and exponential decay**:
  * `learningSystemMatrix`, `learningSystemMatrix_mulVec_one`,
    `averagingLearningSeq`, `averagingLearningSeq_eq_avm2`,
    `vecMean_averagingLearningSeq_succ_sub`,
    `abs_vecMean_averagingLearningSeq_succ_sub_le`
  * `dobProd`, `backwardProd`, `rowTvDobrushin_backwardProd_le_dobProd`,
    `spanSeminorm_backwardProd_mulVec_le_dobProd_mul`,
    `averagingLearningSeq_eq_backwardProd_add_sum`
  * `HasUniformDobrushinSum`, `HasBoundedSystemNorm`,
    `HasBoundedLearningNorm`, `exists_dobProd_succ_le_exp_neg`,
    `exists_dobProd_le_exp_neg`

## Source correspondence

* Section 1 (Eqs. (1.2)–(1.4)):
  `onesMatrix`, `learningSystemMatrix`, `learningSystemMatrix_mulVec_one`,
  `averagingLearningSeq`, `averagingLearningSeq_eq_avm2`.
* Section 2 (Eqs. (2.1)–(2.2)), oscillation and disagreement decomposition:
  `spanSeminorm_eq_sup'_abs_sub`, `disagreementSubspace`, `vecMean`, `disagreementPart`,
  `disagreementPart_mem_disagreementSubspace`, `eq_vecMean_smul_add_disagreementPart`,
  `spanSeminorm_disagreementPart`.
* Section 2, Lemma 2.1 (parts (i)--(iii), variational identity, and stochastic bound):
  `HasConstRowSum`, `rowTvDobrushin`, `norm_le_spanSeminorm_of_mem_disagreementSubspace`,
  `norm_le_spanSeminorm_and_le_two_mul_norm`, `spanSeminorm_mulVec_le_rowTvDobrushin_mul`,
  `rowTvDobrushin_eq_sSup_spanSeminorm`, `rowTvDobrushin_mul_le`,
  `rowTvDobrushin_le_one_of_mem_rowStochastic`.
* Section 2 (Eqs. (2.3)–(2.5)):
  `dobProd`, `backwardProd`, `rowTvDobrushin_backwardProd_le_dobProd`,
  `averagingLearningSeq_eq_backwardProd_add_sum`, `HasUniformDobrushinSum`,
  `HasBoundedSystemNorm`, `HasBoundedLearningNorm`, `exists_dobProd_succ_le_exp_neg`,
  `exists_dobProd_le_exp_neg`.
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix Matrix.Norms.Operator NNReal

namespace Papers.arxiv_2607_18690

/-! ### 1. All-ones matrix and disagreement decomposition -/

section OnesMatrix

/-- The square real matrix indexed by `ι` with every entry equal to `1`. -/
def onesMatrix (ι : Type*) : Matrix ι ι ℝ := Matrix.of fun _ _ ↦ 1

theorem onesMatrix_def (ι : Type*) : onesMatrix ι = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =]
theorem onesMatrix_apply {ι : Type*} (i j : ι) : onesMatrix ι i j = 1 := rfl

/-- The all-ones matrix equals the rank-one outer product `1 ⊗ 1`. -/
theorem onesMatrix_eq_vecMulVec {ι : Type*} : onesMatrix ι = vecMulVec (1 : ι → ℝ) 1 := by
  ext i j; simp [vecMulVec_apply]

@[simp]
theorem transpose_onesMatrix {ι : Type*} : (onesMatrix ι)ᵀ = onesMatrix ι := by
  ext i j; simp

/-- The all-ones matrix is positive semidefinite. -/
theorem posSemidef_onesMatrix {ι : Type*} : (onesMatrix ι).PosSemidef := by
  refine ⟨by ext i j; simp [conjTranspose_apply], fun x ↦ ?_⟩
  simp only [onesMatrix_apply, star_trivial, mul_one, ← Finsupp.mul_sum, ← Finsupp.sum_mul]
  exact mul_self_nonneg _

/-- The normalized all-ones matrix `(card ι)⁻¹ • J` on a nonempty finite type is row-stochastic. -/
theorem inv_card_smul_onesMatrix_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    (Fintype.card ι : ℝ)⁻¹ • onesMatrix ι ∈ rowStochastic ℝ ι := by
  rw [mem_rowStochastic_iff_sum]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hentry : ∀ i j : ι, ((Fintype.card ι : ℝ)⁻¹ • onesMatrix ι) i j =
      (Fintype.card ι : ℝ)⁻¹ := fun i j ↦ by
    rw [Matrix.smul_apply, onesMatrix_apply, smul_eq_mul, mul_one]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [hentry i j, inv_nonneg]; exact Nat.cast_nonneg _
  · rw [Finset.sum_congr rfl fun j _ ↦ hentry i j, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_inv_cancel₀ hcard]

end OnesMatrix

section Disagreement

/-- The disagreement subspace `{x : ι → ℝ | ∑ i, x i = 0}` orthogonal to the all-ones vector. -/
def disagreementSubspace (ι : Type*) [Fintype ι] : Submodule ℝ (ι → ℝ) where
  carrier := {x | ∑ i : ι, x i = 0}
  add_mem' {x y} hx hy := by
    change ∑ i : ι, x i = 0 at hx; change ∑ i : ι, y i = 0 at hy
    change ∑ i : ι, (x i + y i) = 0; rw [Finset.sum_add_distrib, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    change ∑ i : ι, x i = 0 at hx
    change ∑ i : ι, c * x i = 0; rw [← Finset.mul_sum, hx, mul_zero]

variable {ι : Type*} [Fintype ι]

@[simp, grind =]
theorem mem_disagreementSubspace_iff {x : ι → ℝ} :
    x ∈ disagreementSubspace ι ↔ ∑ i : ι, x i = 0 := Iff.rfl

/-- Empirical coordinate mean `(card ι)⁻¹ * ∑ i, x i` of a vector `x : ι → ℝ`. -/
noncomputable def vecMean (x : ι → ℝ) : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i

theorem vecMean_def (x : ι → ℝ) : vecMean x = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i := rfl

@[simp] theorem vecMean_zero : vecMean (0 : ι → ℝ) = 0 := by simp [vecMean_def]

/-- Coordinate mean is additive. -/
theorem vecMean_add (x y : ι → ℝ) : vecMean (x + y) = vecMean x + vecMean y := by
  simp only [vecMean_def, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- Coordinate mean commutes with subtraction. -/
theorem vecMean_sub (x y : ι → ℝ) : vecMean (x - y) = vecMean x - vecMean y := by
  simp only [vecMean_def, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- Coordinate mean is homogeneous under scalar multiplication. -/
theorem vecMean_smul (c : ℝ) (x : ι → ℝ) : vecMean (c • x) = c * vecMean x := by
  simp only [vecMean_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- Vectors in the disagreement subspace have zero coordinate mean. -/
theorem vecMean_eq_zero_of_mem_disagreementSubspace {x : ι → ℝ} (hx : x ∈ disagreementSubspace ι) :
    vecMean x = 0 := by
  rw [vecMean_def, mem_disagreementSubspace_iff.mp hx, mul_zero]

/-- The disagreement component `x - vecMean x • 1` obtained by subtracting the coordinate mean. -/
noncomputable def disagreementPart (x : ι → ℝ) : ι → ℝ := x - vecMean x • (1 : ι → ℝ)

theorem disagreementPart_def (x : ι → ℝ) : disagreementPart x = x - vecMean x • (1 : ι → ℝ) := rfl

@[simp, grind =]
theorem disagreementPart_apply (x : ι → ℝ) (i : ι) : disagreementPart x i = x i - vecMean x := by
  simp [disagreementPart_def]

/-- Decomposition of any vector into its consensus multiple of `1` plus its disagreement part. -/
theorem eq_vecMean_smul_add_disagreementPart (x : ι → ℝ) :
    x = vecMean x • (1 : ι → ℝ) + disagreementPart x := by
  rw [disagreementPart_def, add_sub_cancel]

@[simp]
theorem disagreementPart_zero : disagreementPart (0 : ι → ℝ) = 0 := by
  ext i; simp

/-- The projection `disagreementPart` is additive. -/
theorem disagreementPart_add (x y : ι → ℝ) :
    disagreementPart (x + y) = disagreementPart x + disagreementPart y := by
  ext i; simp [vecMean_add]; ring

/-- The projection `disagreementPart` is homogeneous under scalar multiplication. -/
theorem disagreementPart_smul (c : ℝ) (x : ι → ℝ) :
    disagreementPart (c • x) = c • disagreementPart x := by
  ext i; simp [vecMean_smul]; ring

end Disagreement

section DisagreementNonempty

variable {ι : Type*} [Fintype ι] [Nonempty ι]

@[simp]
theorem vecMean_const (c : ℝ) :
    vecMean (Function.const ι c) = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [vecMean_def]
  simp only [Function.const_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hcard]

@[simp]
theorem vecMean_one :
    vecMean (1 : ι → ℝ) = 1 :=
  vecMean_const (ι := ι) 1

/-- Supremum-norm bound `|vecMean x| ≤ ‖x‖` on a nonempty finite index type. -/
theorem abs_vecMean_le_norm (x : ι → ℝ) :
    |vecMean x| ≤ ‖x‖ := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [vecMean_def, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  calc
    (Fintype.card ι : ℝ)⁻¹ * |∑ i : ι, x i|
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |x i| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hpos.le)
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, ‖x‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm x i)
        (inv_nonneg.mpr hpos.le)
    _ = ‖x‖ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        inv_mul_cancel_left₀ hpos.ne']

/-- The disagreement part of every vector lies in `disagreementSubspace ι`. -/
theorem disagreementPart_mem_disagreementSubspace (x : ι → ℝ) :
    disagreementPart x ∈ disagreementSubspace ι := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mem_disagreementSubspace_iff]
  simp only [disagreementPart_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, vecMean_def, mul_inv_cancel_left₀ hcard, sub_self]

@[simp]
theorem disagreementPart_const (c : ℝ) :
    disagreementPart (Function.const ι c) = 0 := by
  ext i
  simp [vecMean_const]

@[simp]
theorem disagreementPart_one : disagreementPart (1 : ι → ℝ) = 0 := by
  ext i; simp

@[simp]
theorem disagreementPart_smul_one (c : ℝ) : disagreementPart (c • (1 : ι → ℝ)) = 0 := by
  rw [disagreementPart_smul, disagreementPart_one, smul_zero]

@[simp]
theorem spanSeminorm_disagreementPart (x : ι → ℝ) :
    spanSeminorm (disagreementPart x) = spanSeminorm x := by
  have heq : disagreementPart x = x + Function.const ι (-vecMean x) := by
    ext i
    simp [sub_eq_add_neg]
  rw [heq, spanSeminorm_add_const]

/-- Pairwise oscillation formula: `spanSeminorm x` equals `max_{i, j} |x i - x j|`. -/
theorem spanSeminorm_eq_sup'_abs_sub (x : ι → ℝ) :
    spanSeminorm x =
      Finset.univ.sup' Finset.univ_nonempty (fun p : ι × ι ↦ |x p.1 - x p.2|) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun p _ ↦ abs_sub_le_spanSeminorm x p.1 p.2)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  rw [spanSeminorm_def, hi, hj]
  exact (le_abs_self (x i - x j)).trans
    (Finset.le_sup' (f := fun p : ι × ι ↦ |x p.1 - x p.2|) (Finset.mem_univ (i, j)))

end DisagreementNonempty

/-! ### 2. Constant row sums, row-TV Dobrushin coefficient, and oscillation contraction -/

section ConstRowSum

variable {ι : Type*} [Fintype ι]

/-- Predicate that all rows of a square real matrix `M` have the same entry sum. -/
def HasConstRowSum (M : Matrix ι ι ℝ) : Prop :=
  ∃ c : ℝ, ∀ i : ι, ∑ j : ι, M i j = c

theorem hasConstRowSum_def (M : Matrix ι ι ℝ) :
    HasConstRowSum M = ∃ c : ℝ, ∀ i : ι, ∑ j : ι, M i j = c := rfl

@[simp, grind =]
theorem hasConstRowSum_iff {M : Matrix ι ι ℝ} :
    HasConstRowSum M ↔ ∃ c : ℝ, ∀ i : ι, ∑ j : ι, M i j = c := Iff.rfl

/-- Any matrix fixing the all-ones vector (`M *ᵥ 1 = 1`) has constant row sum `1`. -/
theorem HasConstRowSum.of_mulVec_one {M : Matrix ι ι ℝ} (h : M *ᵥ 1 = 1) :
    HasConstRowSum M :=
  ⟨1, fun i ↦ by simpa [mulVec, dotProduct] using congrFun h i⟩

/-- Any row-stochastic matrix has constant row sums. -/
theorem HasConstRowSum.of_mem_rowStochastic [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : M ∈ rowStochastic ℝ ι) :
    HasConstRowSum M :=
  ⟨1, sum_row_of_mem_rowStochastic h⟩

/-- The product of two matrices with constant row sums again has constant row sums. -/
theorem HasConstRowSum.mul {M N : Matrix ι ι ℝ}
    (hM : HasConstRowSum M) (hN : HasConstRowSum N) :
    HasConstRowSum (M * N) := by
  obtain ⟨c₁, hc₁⟩ := hM
  obtain ⟨c₂, hc₂⟩ := hN
  refine ⟨c₁ * c₂, fun i ↦ ?_⟩
  calc
    ∑ j : ι, (M * N) i j = ∑ j : ι, ∑ k : ι, M i k * N k j := by simp [Matrix.mul_apply]
    _ = ∑ k : ι, M i k * ∑ j : ι, N k j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ k : ι, M i k * c₂ := Finset.sum_congr rfl fun k _ ↦ by rw [hc₂ k]
    _ = c₁ * c₂ := by rw [← Finset.sum_mul, hc₁ i]

private lemma row_sum_abs_le_linfty_opNorm (M : Matrix ι ι ℝ) (i : ι) :
    ∑ k : ι, |M i k| ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hle : ((∑ k : ι, ‖M i k‖₊ : ℝ≥0) : ℝ) ≤
      ((Finset.univ.sup fun r : ι ↦ ∑ k : ι, ‖M r k‖₊ : ℝ≥0) : ℝ) := by
    exact_mod_cast Finset.le_sup (f := fun r : ι ↦ ∑ k : ι, ‖M r k‖₊) (Finset.mem_univ i)
  simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hle

end ConstRowSum

section RowTvDobrushin

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Row-total-variation Dobrushin coefficient `max_{i, j} tvDistVec (M i) (M j)`. -/
noncomputable def rowTvDobrushin (M : Matrix ι ι ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : ι × ι ↦ ProbabilityTheory.tvDistVec (M p.1) (M p.2))

theorem rowTvDobrushin_def (M : Matrix ι ι ℝ) :
    rowTvDobrushin M = Finset.univ.sup' Finset.univ_nonempty
      (fun p : ι × ι ↦ ProbabilityTheory.tvDistVec (M p.1) (M p.2)) := rfl

/-- Explicit `ℓ¹` row-difference formula `(1 / 2) * max_{i, j} ∑ k, |M i k - M j k|`. -/
theorem rowTvDobrushin_eq_half_sup'_sum_abs (M : Matrix ι ι ℝ) :
    rowTvDobrushin M = (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty
      (fun p : ι × ι ↦ ∑ k : ι, |M p.1 k - M p.2 k|) := by
  rw [rowTvDobrushin_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun p hp ↦ ?_
    rw [ProbabilityTheory.tvDistVec_apply]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (f := fun q : ι × ι ↦ ∑ k : ι, |M q.1 k - M q.2 k|) hp) (by norm_num)
  · obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun q : ι × ι ↦ ∑ k : ι, |M q.1 k - M q.2 k|)
    rw [hmax, ← ProbabilityTheory.tvDistVec_apply]
    exact Finset.le_sup' (f := fun q : ι × ι ↦ ProbabilityTheory.tvDistVec (M q.1) (M q.2)) hp

/-- The row-TV Dobrushin coefficient is nonnegative. -/
theorem rowTvDobrushin_nonneg (M : Matrix ι ι ℝ) :
    0 ≤ rowTvDobrushin M := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (ProbabilityTheory.tvDistVec_nonneg (M i₀) (M i₀)).trans
    (Finset.le_sup' (f := fun p : ι × ι ↦ ProbabilityTheory.tvDistVec (M p.1) (M p.2))
      (Finset.mem_univ (i₀, i₀)))

/-- Pairwise total-variation distance between rows `i` and `j` is bounded by `rowTvDobrushin M`. -/
theorem tvDistVec_row_le_rowTvDobrushin (M : Matrix ι ι ℝ) (i j : ι) :
    ProbabilityTheory.tvDistVec (M i) (M j) ≤ rowTvDobrushin M :=
  Finset.le_sup' (f := fun p : ι × ι ↦ ProbabilityTheory.tvDistVec (M p.1) (M p.2))
    (Finset.mem_univ (i, j))

/-- Upper-bound characterization of `rowTvDobrushin M`. -/
theorem rowTvDobrushin_le_iff {M : Matrix ι ι ℝ} {c : ℝ} :
    rowTvDobrushin M ≤ c ↔ ∀ i j : ι, ProbabilityTheory.tvDistVec (M i) (M j) ≤ c := by
  rw [rowTvDobrushin_def, Finset.sup'_le_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

/-- The row-TV Dobrushin coefficient is bounded above by the `ℓ^∞` operator norm `‖M‖`. -/
theorem rowTvDobrushin_le_linfty_opNorm (M : Matrix ι ι ℝ) :
    rowTvDobrushin M ≤ ‖M‖ := by
  rw [rowTvDobrushin_le_iff]
  intro i j
  rw [ProbabilityTheory.tvDistVec_apply]
  have htri : ∑ k : ι, |M i k - M j k| ≤ ∑ k : ι, |M i k| + ∑ k : ι, |M j k| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ abs_sub (M i k) (M j k)
  linarith [row_sum_abs_le_linfty_opNorm M i, row_sum_abs_le_linfty_opNorm M j]

/-- When `M *ᵥ 1 = 1`, `rowTvDobrushin M` agrees with `dobrushinCoeff M`. -/
theorem rowTvDobrushin_eq_dobrushinCoeff {M : Matrix ι ι ℝ} (h : M *ᵥ 1 = 1) :
    rowTvDobrushin M = dobrushinCoeff M := by
  have hrow : ∀ i : ι, ∑ k : ι, M i k = 1 := fun i ↦ by
    simpa [mulVec, dotProduct] using congrFun h i
  rw [rowTvDobrushin_def, dobrushinCoeff_eq_sup']
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun p _ ↦ ?_
  rw [ProbabilityTheory.tvDistVec_apply]
  have hmin : ∀ a b : ℝ, |a - b| = a + b - 2 * min a b := fun a b ↦ by
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr hab), min_eq_left hab]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hba), min_eq_right hba]; ring
  have hsum : ∑ k : ι, |M p.1 k - M p.2 k| =
      2 - 2 * ∑ k : ι, min (M p.1 k) (M p.2 k) := by
    calc
      ∑ k : ι, |M p.1 k - M p.2 k|
          = ∑ k : ι, (M p.1 k + M p.2 k - 2 * min (M p.1 k) (M p.2 k)) :=
        Finset.sum_congr rfl fun k _ ↦ hmin _ _
      _ = ∑ k : ι, M p.1 k + ∑ k : ι, M p.2 k - 2 * ∑ k : ι, min (M p.1 k) (M p.2 k) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 - 2 * ∑ k : ι, min (M p.1 k) (M p.2 k) := by
        rw [hrow p.1, hrow p.2]; ring
  rw [hsum]
  ring

/-- On the disagreement subspace, the `ℓ^∞` norm is bounded above by the oscillation. -/
theorem norm_le_spanSeminorm_of_mem_disagreementSubspace {x : ι → ℝ}
    (hx : x ∈ disagreementSubspace ι) :
    ‖x‖ ≤ spanSeminorm x := by
  rw [mem_disagreementSubspace_iff] at hx
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  set M := Finset.univ.sup' Finset.univ_nonempty x
  set m := Finset.univ.inf' Finset.univ_nonempty x
  have hm_nonpos : m ≤ 0 := by
    have hsum_ge : ∑ _i : ι, m ≤ ∑ i : ι, x i :=
      Finset.sum_le_sum fun i _ ↦ Finset.inf'_le x (Finset.mem_univ i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hx] at hsum_ge
    nlinarith
  have hM_nonneg : 0 ≤ M := by
    have hsum_le : ∑ i : ι, x i ≤ ∑ _i : ι, M :=
      Finset.sum_le_sum fun i _ ↦ Finset.le_sup' x (Finset.mem_univ i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hx] at hsum_le
    nlinarith
  rw [pi_norm_le_iff_of_nonneg (spanSeminorm_nonneg x)]
  intro i
  rw [Real.norm_eq_abs, spanSeminorm_def]
  change |x i| ≤ M - m
  rw [abs_le]
  have hi_le : x i ≤ M := Finset.le_sup' x (Finset.mem_univ i)
  have hm_le : m ≤ x i := Finset.inf'_le x (Finset.mem_univ i)
  exact ⟨by linarith, by linarith⟩

/-- Two-sided equivalence `‖x‖ ≤ spanSeminorm x ≤ 2 * ‖x‖` on the disagreement subspace. -/
theorem norm_le_spanSeminorm_and_le_two_mul_norm {x : ι → ℝ}
    (hx : x ∈ disagreementSubspace ι) :
    ‖x‖ ≤ spanSeminorm x ∧ spanSeminorm x ≤ 2 * ‖x‖ :=
  ⟨norm_le_spanSeminorm_of_mem_disagreementSubspace hx, spanSeminorm_le_two_mul_norm x⟩

/-- Dobrushin oscillation contraction for any matrix with constant row sums:
`spanSeminorm (M *ᵥ y) ≤ rowTvDobrushin M * spanSeminorm y`. -/
theorem spanSeminorm_mulVec_le_rowTvDobrushin_mul {M : Matrix ι ι ℝ}
    (hM : HasConstRowSum M) (y : ι → ℝ) :
    spanSeminorm (M *ᵥ y) ≤ rowTvDobrushin M * spanSeminorm y := by
  obtain ⟨c, hc⟩ := hM
  set ymax := Finset.univ.sup' Finset.univ_nonempty y
  set ymin := Finset.univ.inf' Finset.univ_nonempty y
  let mid : ℝ := (ymin + ymax) / 2
  let z : ι → ℝ := fun k ↦ y k - mid
  have hz : ∀ k : ι, |z k| ≤ (1 / 2 : ℝ) * spanSeminorm y := fun k ↦ by
    have hk_le : y k ≤ ymax := Finset.le_sup' y (Finset.mem_univ k)
    have hk_ge : ymin ≤ y k := Finset.inf'_le y (Finset.mem_univ k)
    rw [spanSeminorm_def]
    change |y k - (ymin + ymax) / 2| ≤ (1 / 2 : ℝ) * (ymax - ymin)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  rw [spanSeminorm_le_iff]
  intro i j
  have hdiff : (M *ᵥ y) i - (M *ᵥ y) j = ∑ k : ι, (M i k - M j k) * z k := by
    calc
      (M *ᵥ y) i - (M *ᵥ y) j = ∑ k : ι, (M i k - M j k) * y k := by
        simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
      _ = ∑ k : ι, ((M i k - M j k) * mid + (M i k - M j k) * z k) :=
        Finset.sum_congr rfl fun k _ ↦ by dsimp only [z]; ring
      _ = (∑ k : ι, M i k - ∑ k : ι, M j k) * mid + ∑ k : ι, (M i k - M j k) * z k := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
      _ = ∑ k : ι, (M i k - M j k) * z k := by
        rw [hc i, hc j, sub_self, zero_mul, zero_add]
  calc
    (M *ᵥ y) i - (M *ᵥ y) j = ∑ k : ι, (M i k - M j k) * z k := hdiff
    _ ≤ |∑ k : ι, (M i k - M j k) * z k| := le_abs_self _
    _ ≤ ∑ k : ι, |(M i k - M j k) * z k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : ι, |M i k - M j k| * ((1 / 2 : ℝ) * spanSeminorm y) :=
      Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hz k) (abs_nonneg _)
    _ = ProbabilityTheory.tvDistVec (M i) (M j) * spanSeminorm y := by
      rw [← Finset.sum_mul, ProbabilityTheory.tvDistVec_apply]
      ring
    _ ≤ rowTvDobrushin M * spanSeminorm y :=
      mul_le_mul_of_nonneg_right (tvDistVec_row_le_rowTvDobrushin M i j) (spanSeminorm_nonneg y)

/-- The image of the oscillation unit ball `{y | spanSeminorm y ≤ 1}` under
`y ↦ spanSeminorm (M *ᵥ y)` is bounded above whenever `M` has constant row sums. -/
theorem bddAbove_image_spanSeminorm_mulVec {M : Matrix ι ι ℝ} (hM : HasConstRowSum M) :
    BddAbove ((fun y ↦ spanSeminorm (M *ᵥ y)) '' {y : ι → ℝ | spanSeminorm y ≤ 1}) := by
  refine ⟨rowTvDobrushin M, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  calc
    spanSeminorm (M *ᵥ y) ≤ rowTvDobrushin M * spanSeminorm y :=
      spanSeminorm_mulVec_le_rowTvDobrushin_mul hM y
    _ ≤ rowTvDobrushin M * 1 := mul_le_mul_of_nonneg_left hy (rowTvDobrushin_nonneg M)
    _ = rowTvDobrushin M := mul_one _

/-- Variational characterization of the Dobrushin coefficient for a matrix with constant row sums:
`rowTvDobrushin M = sup_{spanSeminorm y ≤ 1} spanSeminorm (M *ᵥ y)`. -/
theorem rowTvDobrushin_eq_sSup_spanSeminorm {M : Matrix ι ι ℝ} (hM : HasConstRowSum M) :
    rowTvDobrushin M =
      sSup ((fun y ↦ spanSeminorm (M *ᵥ y)) '' {y : ι → ℝ | spanSeminorm y ≤ 1}) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun q : ι × ι ↦ ProbabilityTheory.tvDistVec (M q.1) (M q.2))
    let y : ι → ℝ := fun k ↦ if M p.2 k ≤ M p.1 k then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    have hy : y ∈ {v : ι → ℝ | spanSeminorm v ≤ 1} := by
      change spanSeminorm y ≤ 1
      rw [spanSeminorm_le_iff]
      intro a b
      have ha : y a ≤ 1 / 2 := by dsimp [y]; split_ifs <;> norm_num
      have hb : -(1 / 2 : ℝ) ≤ y b := by dsimp [y]; split_ifs <;> norm_num
      linarith
    have hval : (M *ᵥ y) p.1 - (M *ᵥ y) p.2 = rowTvDobrushin M := by
      rw [rowTvDobrushin_def, hp, ProbabilityTheory.tvDistVec_apply]
      calc
        (M *ᵥ y) p.1 - (M *ᵥ y) p.2 = ∑ k : ι, (M p.1 k - M p.2 k) * y k := by
          simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
        _ = ∑ k : ι, (1 / 2 : ℝ) * |M p.1 k - M p.2 k| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [y]
          split_ifs with hle
          · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
          · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hle))]; ring
        _ = (1 / 2 : ℝ) * ∑ k : ι, |M p.1 k - M p.2 k| := (Finset.mul_sum _ _ _).symm
    exact (hval ▸ sub_le_spanSeminorm (M *ᵥ y) p.1 p.2).trans
      (le_csSup (bddAbove_image_spanSeminorm_mulVec hM) ⟨y, hy, rfl⟩)
  · have hne : ({y : ι → ℝ | spanSeminorm y ≤ 1}).Nonempty := ⟨0, by simp⟩
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (spanSeminorm_mulVec_le_rowTvDobrushin_mul hM y).trans
      ((mul_le_mul_of_nonneg_left hy (rowTvDobrushin_nonneg M)).trans_eq (mul_one _))

/-- Submultiplicativity of the row-TV Dobrushin coefficient on matrices with constant row sums:
`rowTvDobrushin (M * N) ≤ rowTvDobrushin M * rowTvDobrushin N`. -/
theorem rowTvDobrushin_mul_le {M N : Matrix ι ι ℝ}
    (hM : HasConstRowSum M) (hN : HasConstRowSum N) :
    rowTvDobrushin (M * N) ≤ rowTvDobrushin M * rowTvDobrushin N := by
  rw [rowTvDobrushin_eq_sSup_spanSeminorm (hM.mul hN)]
  have hne : ({y : ι → ℝ | spanSeminorm y ≤ 1}).Nonempty := ⟨0, by simp⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  dsimp only
  rw [← mulVec_mulVec]
  calc
    spanSeminorm (M *ᵥ (N *ᵥ y))
        ≤ rowTvDobrushin M * spanSeminorm (N *ᵥ y) :=
      spanSeminorm_mulVec_le_rowTvDobrushin_mul hM (N *ᵥ y)
    _ ≤ rowTvDobrushin M * (rowTvDobrushin N * spanSeminorm y) :=
      mul_le_mul_of_nonneg_left (spanSeminorm_mulVec_le_rowTvDobrushin_mul hN y)
        (rowTvDobrushin_nonneg M)
    _ ≤ rowTvDobrushin M * (rowTvDobrushin N * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (rowTvDobrushin_nonneg N))
        (rowTvDobrushin_nonneg M)
    _ = rowTvDobrushin M * rowTvDobrushin N := by ring

/-- Every row-stochastic matrix has row-TV Dobrushin coefficient at most `1`. -/
theorem rowTvDobrushin_le_one_of_mem_rowStochastic [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M ∈ rowStochastic ℝ ι) :
    rowTvDobrushin M ≤ 1 := by
  rw [rowTvDobrushin_eq_dobrushinCoeff (one_vecMul_of_mem_rowStochastic hM)]
  exact dobrushinCoeff_le_one hM

end RowTvDobrushin

/-! ### 3. Averaging-learning recursion, backward products, and exponential decay -/

section LearningRecursion

variable {ι : Type*} [Fintype ι]

/-- Effective single-step transition matrix `A + E * (Δ - 1)` of endogenous averaging-learning
dynamics with averaging matrix `A`, learning-source matrix `Δ`, and learning matrix `E`. -/
def learningSystemMatrix [DecidableEq ι] (A Δ E : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A + E * (Δ - 1)

theorem learningSystemMatrix_def [DecidableEq ι] (A Δ E : Matrix ι ι ℝ) :
    learningSystemMatrix A Δ E = A + E * (Δ - 1) := rfl

/-- If `A *ᵥ 1 = 1` and `Δ *ᵥ 1 = 1`, then `learningSystemMatrix A Δ E *ᵥ 1 = 1`. -/
theorem learningSystemMatrix_mulVec_one [DecidableEq ι] {A Δ : Matrix ι ι ℝ}
    (hA : A *ᵥ 1 = 1) (hΔ : Δ *ᵥ 1 = 1) (E : Matrix ι ι ℝ) :
    learningSystemMatrix A Δ E *ᵥ 1 = 1 := by
  rw [learningSystemMatrix_def, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, hΔ, sub_self,
    mulVec_zero, hA, add_zero]

/-- Specialization of `learningSystemMatrix_mulVec_one` to row-stochastic `A` and `Δ`. -/
theorem learningSystemMatrix_mulVec_one_of_mem_rowStochastic [DecidableEq ι] {A Δ : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) (hΔ : Δ ∈ rowStochastic ℝ ι) (E : Matrix ι ι ℝ) :
    learningSystemMatrix A Δ E *ᵥ 1 = 1 :=
  learningSystemMatrix_mulVec_one
    (one_vecMul_of_mem_rowStochastic hA) (one_vecMul_of_mem_rowStochastic hΔ) E

/-- State trajectory `X : ℕ → ι → ℝ` of the perturbed linear recursion
`X 0 = X₀`, `X (t + 1) = B (t + 1) *ᵥ X t + E (t + 1) *ᵥ γ (t + 1)`. -/
def averagingLearningSeq (B E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ) :
    ℕ → ι → ℝ
  | 0 => X₀
  | t + 1 => B (t + 1) *ᵥ averagingLearningSeq B E X₀ γ t + E (t + 1) *ᵥ γ (t + 1)

theorem averagingLearningSeq_def (B E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ)
    (t : ℕ) :
    averagingLearningSeq B E X₀ γ t =
      match t with
      | 0 => X₀
      | s + 1 => B (s + 1) *ᵥ averagingLearningSeq B E X₀ γ s + E (s + 1) *ᵥ γ (s + 1) := by
  cases t <;> rfl

@[simp, grind =]
theorem averagingLearningSeq_zero (B E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ) :
    averagingLearningSeq B E X₀ γ 0 = X₀ := rfl

@[simp, grind =]
theorem averagingLearningSeq_succ (B E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ)
    (t : ℕ) :
    averagingLearningSeq B E X₀ γ (t + 1) =
      B (t + 1) *ᵥ averagingLearningSeq B E X₀ γ t + E (t + 1) *ᵥ γ (t + 1) := rfl

/-- Equivalence between the linear recursion `X (t + 1) = B (t + 1) *ᵥ X t + E (t + 1) *ᵥ γ (t + 1)`
and the endogenous averaging-learning update when `B (t + 1) = learningSystemMatrix ...`. -/
theorem averagingLearningSeq_eq_avm2 [DecidableEq ι] {A Δ B E : ℕ → Matrix ι ι ℝ}
    {X₀ : ι → ℝ} {γ : ℕ → ι → ℝ} {t : ℕ}
    (hB : B (t + 1) = learningSystemMatrix (A (t + 1)) (Δ (t + 1)) (E (t + 1))) :
    averagingLearningSeq B E X₀ γ (t + 1) =
      A (t + 1) *ᵥ averagingLearningSeq B E X₀ γ t +
        E (t + 1) *ᵥ (Δ (t + 1) *ᵥ averagingLearningSeq B E X₀ γ t -
          averagingLearningSeq B E X₀ γ t + γ (t + 1)) := by
  rw [averagingLearningSeq_succ, hB, learningSystemMatrix_def, add_mulVec, ← mulVec_mulVec,
    sub_mulVec, one_mulVec, mulVec_add, add_assoc]

/-- Mean-increment vector identity along `averagingLearningSeq` when `B (t + 1) *ᵥ 1 = 1`. -/
theorem vecMean_averagingLearningSeq_succ_sub {B E : ℕ → Matrix ι ι ℝ}
    {X₀ : ι → ℝ} {γ : ℕ → ι → ℝ} {t : ℕ} (hB1 : B (t + 1) *ᵥ 1 = 1) :
    (vecMean (averagingLearningSeq B E X₀ γ (t + 1)) -
        vecMean (averagingLearningSeq B E X₀ γ t)) • (1 : ι → ℝ) =
      B (t + 1) *ᵥ disagreementPart (averagingLearningSeq B E X₀ γ t) -
        disagreementPart (averagingLearningSeq B E X₀ γ (t + 1)) +
        E (t + 1) *ᵥ γ (t + 1) := by
  set Xt := averagingLearningSeq B E X₀ γ t
  set Xt1 := averagingLearningSeq B E X₀ γ (t + 1)
  have hstep : Xt1 = B (t + 1) *ᵥ Xt + E (t + 1) *ᵥ γ (t + 1) := rfl
  have hB_xt : B (t + 1) *ᵥ Xt = vecMean Xt • (1 : ι → ℝ) + B (t + 1) *ᵥ disagreementPart Xt := by
    conv_lhs => rw [eq_vecMean_smul_add_disagreementPart Xt]
    rw [mulVec_add, mulVec_smul, hB1]
  have hxt1 : Xt1 = vecMean Xt1 • (1 : ι → ℝ) + disagreementPart Xt1 :=
    eq_vecMean_smul_add_disagreementPart Xt1
  rw [sub_smul]
  ext i
  have hi := congrFun
    (hxt1.symm.trans (hstep.trans (congrArg (· + E (t + 1) *ᵥ γ (t + 1)) hB_xt))) i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
    mul_one] at hi ⊢
  linarith

/-- Norm bound on the coordinate-mean increment `|vecMean (X (t + 1)) - vecMean (X t)|` in terms
of the disagreement norms `‖R_t‖`, `‖R_{t+1}‖` and perturbation term `‖E (t + 1)‖ * ‖γ (t + 1)‖`. -/
theorem abs_vecMean_averagingLearningSeq_succ_sub_le [Nonempty ι] {B E : ℕ → Matrix ι ι ℝ}
    {X₀ : ι → ℝ} {γ : ℕ → ι → ℝ} {t : ℕ} (hB1 : B (t + 1) *ᵥ 1 = 1) :
    |vecMean (averagingLearningSeq B E X₀ γ (t + 1)) -
        vecMean (averagingLearningSeq B E X₀ γ t)| ≤
      ‖B (t + 1)‖ * ‖disagreementPart (averagingLearningSeq B E X₀ γ t)‖ +
        ‖disagreementPart (averagingLearningSeq B E X₀ γ (t + 1))‖ +
        ‖E (t + 1)‖ * ‖γ (t + 1)‖ := by
  have hnorm_smul :
      |vecMean (averagingLearningSeq B E X₀ γ (t + 1)) -
          vecMean (averagingLearningSeq B E X₀ γ t)| =
        ‖(vecMean (averagingLearningSeq B E X₀ γ (t + 1)) -
            vecMean (averagingLearningSeq B E X₀ γ t)) • (1 : ι → ℝ)‖ := by
    rw [norm_smul, Real.norm_eq_abs, norm_one, mul_one]
  rw [hnorm_smul, vecMean_averagingLearningSeq_succ_sub hB1]
  calc
    ‖B (t + 1) *ᵥ disagreementPart (averagingLearningSeq B E X₀ γ t) -
        disagreementPart (averagingLearningSeq B E X₀ γ (t + 1)) + E (t + 1) *ᵥ γ (t + 1)‖
        ≤ ‖B (t + 1) *ᵥ disagreementPart (averagingLearningSeq B E X₀ γ t) -
            disagreementPart (averagingLearningSeq B E X₀ γ (t + 1))‖ +
          ‖E (t + 1) *ᵥ γ (t + 1)‖ := norm_add_le _ _
    _ ≤ ‖B (t + 1) *ᵥ disagreementPart (averagingLearningSeq B E X₀ γ t)‖ +
          ‖disagreementPart (averagingLearningSeq B E X₀ γ (t + 1))‖ +
          ‖E (t + 1) *ᵥ γ (t + 1)‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ‖B (t + 1)‖ * ‖disagreementPart (averagingLearningSeq B E X₀ γ t)‖ +
          ‖disagreementPart (averagingLearningSeq B E X₀ γ (t + 1))‖ +
          ‖E (t + 1)‖ * ‖γ (t + 1)‖ :=
      add_le_add (add_le_add (Matrix.linfty_opNorm_mulVec _ _) le_rfl)
        (Matrix.linfty_opNorm_mulVec _ _)

end LearningRecursion

section DobProd

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Dobrushin contraction product `∏ u ∈ Icc s t, rowTvDobrushin (B u)` (`1` for `t < s`). -/
noncomputable def dobProd (B : ℕ → Matrix ι ι ℝ) (t s : ℕ) : ℝ :=
  ∏ u ∈ Finset.Icc s t, rowTvDobrushin (B u)

theorem dobProd_def (B : ℕ → Matrix ι ι ℝ) (t s : ℕ) :
    dobProd B t s = ∏ u ∈ Finset.Icc s t, rowTvDobrushin (B u) := rfl

/-- When `t < s`, the Dobrushin product `dobProd B t s` is empty and equals `1`. -/
theorem dobProd_of_lt (B : ℕ → Matrix ι ι ℝ) {t s : ℕ} (h : t < s) : dobProd B t s = 1 := by
  rw [dobProd_def, Finset.Icc_eq_empty_of_lt h, Finset.prod_empty]

@[simp, grind =]
theorem dobProd_self (B : ℕ → Matrix ι ι ℝ) (s : ℕ) : dobProd B s s = rowTvDobrushin (B s) := by
  rw [dobProd_def, Finset.Icc_self, Finset.prod_singleton]

/-- Left-step recursion `dobProd B (t + 1) s = rowTvDobrushin (B (t + 1)) * dobProd B t s`
for `s ≤ t + 1`. -/
theorem dobProd_succ_left (B : ℕ → Matrix ι ι ℝ) {t s : ℕ} (h : s ≤ t + 1) :
    dobProd B (t + 1) s = rowTvDobrushin (B (t + 1)) * dobProd B t s := by
  have hicc : Finset.Icc s (t + 1) = insert (t + 1) (Finset.Icc s t) := by
    ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [dobProd_def, dobProd_def, hicc, Finset.prod_insert (by simp)]

/-- Right-step recursion `dobProd B t s = dobProd B t (s + 1) * rowTvDobrushin (B s)`
for `s ≤ t`. -/
theorem dobProd_mul_right (B : ℕ → Matrix ι ι ℝ) {t s : ℕ} (h : s ≤ t) :
    dobProd B t s = dobProd B t (s + 1) * rowTvDobrushin (B s) := by
  have hicc : Finset.Icc s t = insert s (Finset.Icc (s + 1) t) := by
    ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [dobProd_def, dobProd_def, hicc, Finset.prod_insert (by simp), mul_comm]

/-- Every Dobrushin product `dobProd B t s` is nonnegative. -/
theorem dobProd_nonneg (B : ℕ → Matrix ι ι ℝ) (t s : ℕ) : 0 ≤ dobProd B t s :=
  Finset.prod_nonneg fun u _ ↦ rowTvDobrushin_nonneg (B u)

end DobProd

section BackwardProd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Backward matrix product `B t * B (t - 1) * ⋯ * B s` for `s ≤ t`, and `1` for `t < s`. -/
noncomputable def backwardProd (B : ℕ → Matrix ι ι ℝ) (t s : ℕ) : Matrix ι ι ℝ :=
  (((List.range (t + 1 - s)).reverse).map fun k ↦ B (s + k)).prod

theorem backwardProd_def (B : ℕ → Matrix ι ι ℝ) (t s : ℕ) :
    backwardProd B t s = (((List.range (t + 1 - s)).reverse).map fun k ↦ B (s + k)).prod := rfl

/-- When `t < s`, the backward product `backwardProd B t s` equals the identity matrix `1`. -/
theorem backwardProd_of_lt (B : ℕ → Matrix ι ι ℝ) {t s : ℕ} (h : t < s) :
    backwardProd B t s = 1 := by
  simp [backwardProd_def, show t + 1 - s = 0 by omega]

@[simp, grind =]
theorem backwardProd_self (B : ℕ → Matrix ι ι ℝ) (s : ℕ) : backwardProd B s s = B s := by
  simp [backwardProd_def, show s + 1 - s = 1 by omega]

/-- Left-step recursion `backwardProd B (t + 1) s = B (t + 1) * backwardProd B t s`
for `s ≤ t + 1`. -/
theorem backwardProd_succ_left (B : ℕ → Matrix ι ι ℝ) {t s : ℕ} (h : s ≤ t + 1) :
    backwardProd B (t + 1) s = B (t + 1) * backwardProd B t s := by
  have hlen : t + 1 + 1 - s = (t + 1 - s) + 1 := by omega
  have hidx : s + (t + 1 - s) = t + 1 := by omega
  rw [backwardProd_def, backwardProd_def, hlen, List.range_succ, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.map_cons, List.prod_cons, hidx]

/-- Right-step recursion `backwardProd B t s = backwardProd B t (s + 1) * B s` for `s ≤ t`. -/
theorem backwardProd_mul_right (B : ℕ → Matrix ι ι ℝ) {t s : ℕ} (h : s ≤ t) :
    backwardProd B t s = backwardProd B t (s + 1) * B s := by
  induction t, h using Nat.le_induction with
  | base =>
    rw [backwardProd_self, backwardProd_of_lt B (Nat.lt_succ_self s), Matrix.one_mul]
  | succ t hst ih =>
    rw [backwardProd_succ_left B (Nat.le_succ_of_le hst), ih,
      backwardProd_succ_left B (Nat.succ_le_succ hst), Matrix.mul_assoc]

/-- Semigroup splitting law `backwardProd B t (u + 1) * backwardProd B u s = backwardProd B t s`
for `s ≤ u ≤ t`. -/
theorem backwardProd_mul_backwardProd (B : ℕ → Matrix ι ι ℝ) {s u t : ℕ}
    (hsu : s ≤ u) (hut : u ≤ t) :
    backwardProd B t (u + 1) * backwardProd B u s = backwardProd B t s := by
  induction t, hut using Nat.le_induction with
  | base =>
    rw [backwardProd_of_lt B (Nat.lt_succ_self u), Matrix.one_mul]
  | succ t hut ih =>
    rw [backwardProd_succ_left B (Nat.succ_le_succ hut), Matrix.mul_assoc, ih,
      backwardProd_succ_left B (Nat.le_succ_of_le (hsu.trans hut))]

/-- Backward products preserve the fixed vector `1` whenever each factor in `[s, t]` does. -/
theorem backwardProd_mulVec_one {B : ℕ → Matrix ι ι ℝ} {t s : ℕ}
    (hB : ∀ u : ℕ, s ≤ u → u ≤ t → B u *ᵥ 1 = 1) :
    backwardProd B t s *ᵥ 1 = 1 := by
  by_cases hst : s ≤ t
  · induction t, hst using Nat.le_induction with
    | base =>
      rw [backwardProd_self]
      exact hB s le_rfl le_rfl
    | succ t hst ih =>
      rw [backwardProd_succ_left B (Nat.le_succ_of_le hst), ← mulVec_mulVec,
        ih (fun u h1 h2 ↦ hB u h1 (Nat.le_succ_of_le h2)),
        hB (t + 1) (Nat.le_succ_of_le hst) le_rfl]
  · rw [backwardProd_of_lt B (lt_of_not_ge hst), one_mulVec]

/-- Backward products have constant row sums whenever each factor in `[s, t]` does. -/
theorem hasConstRowSum_backwardProd {B : ℕ → Matrix ι ι ℝ} {t s : ℕ}
    (hB : ∀ u : ℕ, s ≤ u → u ≤ t → HasConstRowSum (B u)) :
    HasConstRowSum (backwardProd B t s) := by
  by_cases hst : s ≤ t
  · induction t, hst using Nat.le_induction with
    | base =>
      rw [backwardProd_self]
      exact hB s le_rfl le_rfl
    | succ t hst ih =>
      rw [backwardProd_succ_left B (Nat.le_succ_of_le hst)]
      exact (hB (t + 1) (Nat.le_succ_of_le hst) le_rfl).mul
        (ih fun u h1 h2 ↦ hB u h1 (Nat.le_succ_of_le h2))
  · rw [backwardProd_of_lt B (lt_of_not_ge hst)]
    exact HasConstRowSum.of_mulVec_one (one_mulVec 1)

/-- The Dobrushin coefficient of `backwardProd B t s` is bounded by `dobProd B t s` when `s ≤ t`
and each factor in `[s, t]` has constant row sums. -/
theorem rowTvDobrushin_backwardProd_le_dobProd [Nonempty ι] {B : ℕ → Matrix ι ι ℝ} {t s : ℕ}
    (hB : ∀ u : ℕ, s ≤ u → u ≤ t → HasConstRowSum (B u)) (hst : s ≤ t) :
    rowTvDobrushin (backwardProd B t s) ≤ dobProd B t s := by
  induction t, hst using Nat.le_induction with
  | base =>
    rw [backwardProd_self, dobProd_self]
  | succ t hst ih =>
    rw [backwardProd_succ_left B (Nat.le_succ_of_le hst),
      dobProd_succ_left B (Nat.le_succ_of_le hst)]
    have hBt : HasConstRowSum (backwardProd B t s) :=
      hasConstRowSum_backwardProd fun u h1 h2 ↦ hB u h1 (Nat.le_succ_of_le h2)
    exact (rowTvDobrushin_mul_le (hB (t + 1) (Nat.le_succ_of_le hst) le_rfl) hBt).trans
      (mul_le_mul_of_nonneg_left (ih fun u h1 h2 ↦ hB u h1 (Nat.le_succ_of_le h2))
        (rowTvDobrushin_nonneg _))

/-- Oscillation contraction along backward products: for every `t, s : ℕ` and `y : ι → ℝ`,
`spanSeminorm (backwardProd B t s *ᵥ y) ≤ dobProd B t s * spanSeminorm y` whenever each factor
`B u` with `s ≤ u ≤ t` has constant row sums. -/
theorem spanSeminorm_backwardProd_mulVec_le_dobProd_mul [Nonempty ι] {B : ℕ → Matrix ι ι ℝ}
    {t s : ℕ} (hB : ∀ u : ℕ, s ≤ u → u ≤ t → HasConstRowSum (B u)) (y : ι → ℝ) :
    spanSeminorm (backwardProd B t s *ᵥ y) ≤ dobProd B t s * spanSeminorm y := by
  by_cases hst : s ≤ t
  · exact (spanSeminorm_mulVec_le_rowTvDobrushin_mul (hasConstRowSum_backwardProd hB) y).trans
      (mul_le_mul_of_nonneg_right (rowTvDobrushin_backwardProd_le_dobProd hB hst)
        (spanSeminorm_nonneg y))
  · rw [backwardProd_of_lt B (lt_of_not_ge hst), dobProd_of_lt B (lt_of_not_ge hst),
      one_mulVec, one_mul]

/-- Variation-of-constants representation of `averagingLearningSeq` via `backwardProd`. -/
theorem averagingLearningSeq_eq_backwardProd_add_sum (B E : ℕ → Matrix ι ι ℝ)
    (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ) (t : ℕ) :
    averagingLearningSeq B E X₀ γ t =
      backwardProd B t 1 *ᵥ X₀ +
        ∑ s ∈ Finset.Icc 1 t, backwardProd B t (s + 1) *ᵥ (E s *ᵥ γ s) := by
  induction t with
  | zero =>
    rw [averagingLearningSeq_zero, backwardProd_of_lt B Nat.zero_lt_one, one_mulVec,
      Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, add_zero]
  | succ t ih =>
    have hicc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem : t + 1 ∉ Finset.Icc 1 t := by simp
    rw [averagingLearningSeq_succ, ih, mulVec_add, mulVec_mulVec,
      ← backwardProd_succ_left B (Nat.succ_pos t), mulVec_sum, hicc, Finset.sum_insert hmem,
      backwardProd_of_lt B (Nat.lt_succ_self (t + 1)), one_mulVec]
    have hsum_eq :
        ∑ s ∈ Finset.Icc 1 t, B (t + 1) *ᵥ (backwardProd B t (s + 1) *ᵥ (E s *ᵥ γ s)) =
          ∑ s ∈ Finset.Icc 1 t, backwardProd B (t + 1) (s + 1) *ᵥ (E s *ᵥ γ s) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hst : s + 1 ≤ t + 1 := Nat.succ_le_succ (Finset.mem_Icc.mp hs).2
      rw [mulVec_mulVec, ← backwardProd_succ_left B hst]
    rw [hsum_eq]
    abel

end BackwardProd

section MainHypothesesAndExpDecay

variable {ι : Type*} [Fintype ι]

/-- Uniform summability hypothesis `sup_{t ≥ 1} ∑_{k = 1}^t D_{t, k} < ∞` on Dobrushin products. -/
def HasUniformDobrushinSum [Nonempty ι] (B : ℕ → Matrix ι ι ℝ) : Prop :=
  BddAbove ((Set.Ici 1).image fun t ↦ ∑ k ∈ Finset.Icc 1 t, dobProd B t k)

theorem hasUniformDobrushinSum_def [Nonempty ι] (B : ℕ → Matrix ι ι ℝ) :
    HasUniformDobrushinSum B =
      BddAbove ((Set.Ici 1).image fun t ↦ ∑ k ∈ Finset.Icc 1 t, dobProd B t k) := rfl

@[simp, grind =]
theorem hasUniformDobrushinSum_iff [Nonempty ι] {B : ℕ → Matrix ι ι ℝ} :
    HasUniformDobrushinSum B ↔
      ∃ A : ℝ, 0 ≤ A ∧ ∀ t ≥ 1, ∑ k ∈ Finset.Icc 1 t, dobProd B t k ≤ A :=
  ⟨fun ⟨M, hM⟩ ↦ ⟨max M 0, le_max_right _ _, fun t ht ↦ (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩,
    fun ⟨A, _, hA⟩ ↦ ⟨A, by rintro _ ⟨t, ht, rfl⟩; exact hA t ht⟩⟩

/-- Uniform `ℓ^∞` operator-norm bound `sup_{t ≥ 1} ‖B t‖ < ∞` on the system matrices. -/
def HasBoundedSystemNorm (B : ℕ → Matrix ι ι ℝ) : Prop :=
  BddAbove ((Set.Ici 1).image fun t ↦ ‖B t‖)

theorem hasBoundedSystemNorm_def (B : ℕ → Matrix ι ι ℝ) :
    HasBoundedSystemNorm B = BddAbove ((Set.Ici 1).image fun t ↦ ‖B t‖) := rfl

@[simp, grind =]
theorem hasBoundedSystemNorm_iff {B : ℕ → Matrix ι ι ℝ} :
    HasBoundedSystemNorm B ↔ ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≥ 1, ‖B t‖ ≤ L :=
  ⟨fun ⟨M, hM⟩ ↦ ⟨max M 0, le_max_right _ _, fun t ht ↦ (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩,
    fun ⟨L, _, hL⟩ ↦ ⟨L, by rintro _ ⟨t, ht, rfl⟩; exact hL t ht⟩⟩

/-- Uniform `ℓ^∞` operator-norm bound `sup_{t ≥ 1} ‖E t‖ < ∞` on the learning matrices. -/
def HasBoundedLearningNorm (E : ℕ → Matrix ι ι ℝ) : Prop :=
  BddAbove ((Set.Ici 1).image fun t ↦ ‖E t‖)

theorem hasBoundedLearningNorm_def (E : ℕ → Matrix ι ι ℝ) :
    HasBoundedLearningNorm E = BddAbove ((Set.Ici 1).image fun t ↦ ‖E t‖) := rfl

@[simp, grind =]
theorem hasBoundedLearningNorm_iff {E : ℕ → Matrix ι ι ℝ} :
    HasBoundedLearningNorm E ↔ ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≥ 1, ‖E t‖ ≤ K :=
  ⟨fun ⟨M, hM⟩ ↦ ⟨max M 0, le_max_right _ _, fun t ht ↦ (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩,
    fun ⟨K, _, hK⟩ ↦ ⟨K, by rintro _ ⟨t, ht, rfl⟩; exact hK t ht⟩⟩

/-- Uniform summability of Dobrushin products implies exponential decay of `dobProd B t (s + 1)`
for all `0 ≤ s ≤ t`. -/
theorem exists_dobProd_succ_le_exp_neg [Nonempty ι] {B : ℕ → Matrix ι ι ℝ}
    (hA : HasUniformDobrushinSum B) :
    ∃ C > 0, ∃ c > 0, ∀ s t : ℕ, s ≤ t →
      dobProd B t (s + 1) ≤ C * Real.exp (-c * ((t : ℝ) - s)) := by
  obtain ⟨A, hA0, hAsum⟩ := hasUniformDobrushinSum_iff.mp hA
  let S : ℕ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 1 t, dobProd B t k
  have hS_nonneg : ∀ t : ℕ, 0 ≤ S t := fun t ↦
    Finset.sum_nonneg fun k _ ↦ dobProd_nonneg B t k
  have hS_le : ∀ t : ℕ, S t ≤ A := fun t ↦ by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simpa [S] using hA0
    · exact hAsum t ht
  have hS_rec : ∀ u : ℕ, S (u + 1) = rowTvDobrushin (B (u + 1)) * (S u + 1) := fun u ↦ by
    have hicc : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem : u + 1 ∉ Finset.Icc 1 u := by simp
    have hsum_step : ∑ k ∈ Finset.Icc 1 u, dobProd B (u + 1) k =
        rowTvDobrushin (B (u + 1)) * S u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact dobProd_succ_left B (Nat.le_succ_of_le (Finset.mem_Icc.mp hk).2)
    dsimp only [S]
    rw [hicc, Finset.sum_insert hmem, dobProd_self, hsum_step]
    ring
  let ρ : ℝ := (A + 1) / (A + 2)
  have hA2_pos : 0 < A + 2 := by linarith
  have hρ_pos : 0 < ρ := div_pos (by linarith) hA2_pos
  have hρ_lt_one : ρ < 1 := (div_lt_one hA2_pos).mpr (by linarith)
  have hstep_ρ : ∀ u : ℕ, rowTvDobrushin (B (u + 1)) * (S u + 1) ≤ ρ * (S (u + 1) + 1) :=
    fun u ↦ by
      rw [← hS_rec u]
      dsimp only [ρ]
      rw [div_mul_eq_mul_div, le_div_iff₀ hA2_pos]
      have hSu : S (u + 1) ≤ A := hS_le (u + 1)
      nlinarith
  have hind : ∀ s t : ℕ, s ≤ t →
      (S s + 1) * dobProd B t (s + 1) ≤ ρ ^ (t - s) * (S t + 1) := by
    intro s t hst
    induction t, hst using Nat.le_induction with
    | base =>
      rw [dobProd_of_lt B (Nat.lt_succ_self s), Nat.sub_self, pow_zero, mul_one, one_mul]
    | succ t hst ih =>
      have hsub : t + 1 - s = (t - s) + 1 := by omega
      rw [dobProd_succ_left B (Nat.succ_le_succ hst), hsub, pow_succ]
      calc
        (S s + 1) * (rowTvDobrushin (B (t + 1)) * dobProd B t (s + 1))
            = rowTvDobrushin (B (t + 1)) * ((S s + 1) * dobProd B t (s + 1)) := by ring
        _ ≤ rowTvDobrushin (B (t + 1)) * (ρ ^ (t - s) * (S t + 1)) :=
          mul_le_mul_of_nonneg_left ih (rowTvDobrushin_nonneg _)
        _ = ρ ^ (t - s) * (rowTvDobrushin (B (t + 1)) * (S t + 1)) := by ring
        _ ≤ ρ ^ (t - s) * (ρ * (S (t + 1) + 1)) :=
          mul_le_mul_of_nonneg_left (hstep_ρ t) (pow_nonneg hρ_pos.le _)
        _ = ρ ^ (t - s) * ρ * (S (t + 1) + 1) := by ring
  let c : ℝ := -Real.log ρ
  have hc_pos : 0 < c := neg_pos.mpr (Real.log_neg hρ_pos hρ_lt_one)
  refine ⟨A + 1, by linarith, c, hc_pos, fun s t hst ↦ ?_⟩
  have hexp : Real.exp (-c * ((t : ℝ) - s)) = ρ ^ (t - s) := by
    have hcast : (t : ℝ) - s = ((t - s : ℕ) : ℝ) := (Nat.cast_sub hst).symm
    rw [hcast, mul_comm (-c), Real.exp_nat_mul, neg_neg, Real.exp_log hρ_pos]
  rw [hexp, mul_comm (A + 1)]
  calc
    dobProd B t (s + 1) = 1 * dobProd B t (s + 1) := (one_mul _).symm
    _ ≤ (S s + 1) * dobProd B t (s + 1) :=
      mul_le_mul_of_nonneg_right (by linarith [hS_nonneg s]) (dobProd_nonneg B t (s + 1))
    _ ≤ ρ ^ (t - s) * (S t + 1) := hind s t hst
    _ ≤ ρ ^ (t - s) * (A + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [hS_le t]) (pow_nonneg hρ_pos.le _)

/-- Uniform summability of Dobrushin products implies exponential decay of `dobProd B t s`
for all `1 ≤ s ≤ t`. -/
theorem exists_dobProd_le_exp_neg [Nonempty ι] {B : ℕ → Matrix ι ι ℝ}
    (hA : HasUniformDobrushinSum B) :
    ∃ C > 0, ∃ c > 0, ∀ s t : ℕ, 1 ≤ s → s ≤ t →
      dobProd B t s ≤ C * Real.exp (-c * ((t : ℝ) - s)) := by
  obtain ⟨A, hA0, hAsum⟩ := hasUniformDobrushinSum_iff.mp hA
  obtain ⟨C₁, hC₁, c, hc, hdecay⟩ := exists_dobProd_succ_le_exp_neg hA
  refine ⟨C₁ * (A + 1), mul_pos hC₁ (by linarith), c, hc, fun s t hs1 hst ↦ ?_⟩
  have hBs_le : rowTvDobrushin (B s) ≤ A + 1 := by
    have hmem : s ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨hs1, le_rfl⟩
    have hsingle : dobProd B s s ≤ ∑ k ∈ Finset.Icc 1 s, dobProd B s k :=
      Finset.single_le_sum (fun k _ ↦ dobProd_nonneg B s k) hmem
    rw [dobProd_self] at hsingle
    linarith [hAsum s hs1]
  rw [dobProd_mul_right B hst]
  calc
    dobProd B t (s + 1) * rowTvDobrushin (B s)
        ≤ (C₁ * Real.exp (-c * ((t : ℝ) - s))) * (A + 1) :=
      mul_le_mul (hdecay s t hst) hBs_le (rowTvDobrushin_nonneg _)
        (mul_nonneg hC₁.le (Real.exp_nonneg _))
    _ = C₁ * (A + 1) * Real.exp (-c * ((t : ℝ) - s)) := by ring

end MainHypothesesAndExpDecay

end Papers.arxiv_2607_18690
