module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Linghao Zhang, Ioana Dumitriu, and Jiawang Nie,
"Rank One Completion for Higher Order Tensors", arXiv:2604.23104 (v1),
https://arxiv.org/abs/2604.23104. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Minimum Right Singular Vectors, Singular-Value Gaps, and Row/Column Sign Invariance

For rectangular real matrices `B : Matrix ℓ n ℝ`, this module formalizes:

1. **Minimum right singular vectors and nullvectors** (`IsMinRightSingularVector`):
   unit-norm eigenvectors of `B† B` at eigenvalue `σ_{|n|}(B)²` (equivalently unit vectors
   attaining `‖B v‖ = B.minSingularValue`), together with existence, sign-aligned existence
   `0 ≤ ⟪v₀, v⟫_ℝ`, kernel specialization when `B.minSingularValue = 0`, and automatic unit
   nullvector existence in the underdetermined regime `Fintype.card ℓ < Fintype.card n`.
2. **Weyl singular-value perturbation and singular-value gap API** (`singularValueGap`):
   `1`-Lipschitz perturbation of singular values and `Matrix.minSingularValue`, the bottom gap
   `σ_{|n|-2}(B) - σ_{|n|-1}(B)` with `2`-Lipschitz perturbation, nonnegativity, scalar
   homogeneity, and exact corank-`1` positivity characterization
   `0 < singularValueGap B ↔ B.rank + 1 = |n|` when `2 ≤ |n|` and `B.minSingularValue = 0`.
3. **Invariance under row/column equivalences and row-wise `±1` sign flips**:
   when `B₁ r c = sgn r * B₂ (eR r) (eC c)` with `|sgn r| = 1`, equality of full singular-value
   profiles, `minSingularValue`, `maxSingularValue`, `rank`, `minPosSingularValue`, and
   `singularValueGap`, together with transport of kernel membership and
   `IsMinRightSingularVector` along column coordinate reindexing.

All declarations live under `namespace Papers.arxiv_2604_23104` and depend only on standard
Lean axioms.

## Main declarations

* `IsMinRightSingularVector`, `isMinRightSingularVector_def`, `isMinRightSingularVector_iff`,
  `isMinRightSingularVector_iff_transpose_mul`, `isMinRightSingularVector_iff_norm_eq`,
  `isMinRightSingularVector_iff_forall_norm_le`
* `IsMinRightSingularVector.neg`, `exists_isMinRightSingularVector`,
  `exists_isMinRightSingularVector_inner_nonneg`,
  `isMinRightSingularVector_iff_of_minSingularValue_eq_zero`
* `minSingularValue_eq_zero_iff_rank_lt`, `minSingularValue_eq_zero_iff_exists_ker_ne_zero`,
  `minSingularValue_eq_zero_of_card_lt`, `exists_unit_ker_inner_nonneg_of_card_lt`
* `abs_singularValues_toEuclideanLin_sub_le`, `abs_minSingularValue_sub_le`,
  `singularValueGap`, `singularValueGap_def`, `singularValueGap_nonneg`,
  `singularValueGap_smul`, `abs_singularValueGap_sub_le`,
  `singularValueGap_pos_iff_rank_add_one_eq`,
  `singularValueGap_eq_minPosSingularValue_of_rank_add_one_eq`
* `singularValues_toEuclideanLin_eq_of_row_col_sign_equiv`,
  `minSingularValue_eq_of_row_col_sign_equiv`, `maxSingularValue_eq_of_row_col_sign_equiv`,
  `rank_eq_of_row_col_sign_equiv`, `minPosSingularValue_eq_of_row_col_sign_equiv`,
  `singularValueGap_eq_of_row_col_sign_equiv`,
  `isMinRightSingularVector_iff_piLpCongrLeft_of_row_col_sign_equiv`,
  `isMinRightSingularVector_iff_toLp_comp_symm_of_row_col_sign_equiv`

## Source correspondence

* `arXiv:2604.23104v1`:
  - Section 4, `\label{sigs}` and `\label{alg:recursive}` (Steps 1–2) ->
    `IsMinRightSingularVector`, `exists_isMinRightSingularVector_inner_nonneg`,
    `exists_unit_ker_inner_nonneg_of_card_lt`, `singularValueGap`,
    `singularValueGap_pos_iff_rank_add_one_eq`
  - Section 5, `\label{eq:weyl_0}` -> `abs_minSingularValue_sub_le`,
    `abs_singularValueGap_sub_le`
-/

public section

namespace Papers.arxiv_2604_23104

open Matrix PaperLib.Matrix
open scoped InnerProductSpace

section MinRightSingularVector
variable {ℓ n : Type*} [Fintype ℓ] [Fintype n] [DecidableEq n]

/-- A vector `v : EuclideanSpace ℝ n` is a **minimum right singular vector** of `B : Matrix ℓ n ℝ`
if `‖v‖ = 1` and `v` is an eigenvector of `B† B` with eigenvalue `B.minSingularValue ^ 2`. -/
def IsMinRightSingularVector (B : Matrix ℓ n ℝ) (v : EuclideanSpace ℝ n) : Prop :=
  ‖v‖ = 1 ∧
    (LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin) v = (B.minSingularValue ^ 2) • v

/-- Definitional expansion of `IsMinRightSingularVector`. -/
theorem isMinRightSingularVector_def (B : Matrix ℓ n ℝ) (v : EuclideanSpace ℝ n) :
    IsMinRightSingularVector B v =
      (‖v‖ = 1 ∧
        (LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin) v =
          (B.minSingularValue ^ 2) • v) := by rfl

@[simp, grind =]
theorem isMinRightSingularVector_iff (B : Matrix ℓ n ℝ) (v : EuclideanSpace ℝ n) :
    IsMinRightSingularVector B v ↔
      ‖v‖ = 1 ∧
        (LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin) v =
          (B.minSingularValue ^ 2) • v := by rfl

/-- A minimum right singular vector has unit Euclidean norm. -/
theorem IsMinRightSingularVector.norm_eq_one {B : Matrix ℓ n ℝ} {v : EuclideanSpace ℝ n}
    (hv : IsMinRightSingularVector B v) : ‖v‖ = 1 :=
  hv.1

/-- Matrix Gram characterization of `IsMinRightSingularVector` via `(Bᵀ * B).toEuclideanLin`. -/
theorem isMinRightSingularVector_iff_transpose_mul (B : Matrix ℓ n ℝ) (v : EuclideanSpace ℝ n) :
    IsMinRightSingularVector B v ↔
      ‖v‖ = 1 ∧ (Bᵀ * B).toEuclideanLin v = (B.minSingularValue ^ 2) • v := by
  classical
  have hconj : Bᵀ = Bᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  have hgram : (LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin) v =
      (Bᵀ * B).toEuclideanLin v := by
    rw [hconj, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [isMinRightSingularVector_iff, hgram]

/-- Negation preserves `IsMinRightSingularVector`. -/
theorem IsMinRightSingularVector.neg {B : Matrix ℓ n ℝ} {v : EuclideanSpace ℝ n}
    (hv : IsMinRightSingularVector B v) : IsMinRightSingularVector B (-v) := by
  rcases hv with ⟨hnorm, hgram⟩
  exact ⟨by rw [norm_neg, hnorm], by rw [map_neg, hgram, smul_neg]⟩

/-- Variational norm-attainment characterization: `v` is a minimum right singular vector of `B` if
and only if `‖v‖ = 1` and `‖B.toEuclideanLin v‖ = B.minSingularValue`. -/
theorem isMinRightSingularVector_iff_norm_eq (B : Matrix ℓ n ℝ) (v : EuclideanSpace ℝ n) :
    IsMinRightSingularVector B v ↔ ‖v‖ = 1 ∧ ‖B.toEuclideanLin v‖ = B.minSingularValue := by
  rw [isMinRightSingularVector_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hv, hgram⟩
    refine ⟨hv, ?_⟩
    have hsq : ‖B.toEuclideanLin v‖ ^ 2 = B.minSingularValue ^ 2 := by
      calc ‖B.toEuclideanLin v‖ ^ 2
          = ⟪B.toEuclideanLin v, B.toEuclideanLin v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪v, (LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin) v⟫_ℝ := by
            rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
        _ = B.minSingularValue ^ 2 := by
            rw [hgram, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
    exact (sq_eq_sq₀ (norm_nonneg _) B.minSingularValue_nonneg).mp hsq
  · rintro ⟨hv, hnorm⟩
    refine ⟨hv, ?_⟩
    set T := B.toEuclideanLin
    let m := Module.finrank ℝ (EuclideanSpace ℝ n)
    set b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ n) := T.rightSingularBasis
    have hv_sum : ∑ i : Fin m, ⟪b i, v⟫_ℝ ^ 2 = 1 := by
      calc ∑ i : Fin m, ⟪b i, v⟫_ℝ ^ 2
          = ∑ i : Fin m, ⟪v, b i⟫_ℝ * ⟪b i, v⟫_ℝ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm v (b i), sq]
        _ = ⟪v, v⟫_ℝ := b.sum_inner_mul_inner v v
        _ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    have hgram_sum : (LinearMap.adjoint T ∘ₗ T) v =
        ∑ i : Fin m, (T.singularValues (i : ℕ) ^ 2 * ⟪b i, v⟫_ℝ) • b i := by
      conv_lhs => rw [← b.sum_repr' v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, T.adjoint_comp_self_rightSingularBasis i, RCLike.ofReal_real_eq_id, id_eq,
        smul_smul, mul_comm]
    have hTv_sq : ‖T v‖ ^ 2 = ∑ i : Fin m, T.singularValues (i : ℕ) ^ 2 * ⟪b i, v⟫_ℝ ^ 2 := by
      calc ‖T v‖ ^ 2 = ⟪T v, T v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪v, (LinearMap.adjoint T ∘ₗ T) v⟫_ℝ := by
            rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
        _ = ∑ i : Fin m, T.singularValues (i : ℕ) ^ 2 * ⟪b i, v⟫_ℝ ^ 2 := by
            rw [hgram_sum, inner_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_smul_right, real_inner_comm v (b i)]
            ring
    have hdiff : ∑ i : Fin m,
        (T.singularValues (i : ℕ) ^ 2 - B.minSingularValue ^ 2) * ⟪b i, v⟫_ℝ ^ 2 = 0 := by
      have h1 : ∑ i : Fin m, B.minSingularValue ^ 2 * ⟪b i, v⟫_ℝ ^ 2 =
          B.minSingularValue ^ 2 := by
        rw [← Finset.mul_sum, hv_sum, mul_one]
      have h2 : ∑ i : Fin m, T.singularValues (i : ℕ) ^ 2 * ⟪b i, v⟫_ℝ ^ 2 =
          B.minSingularValue ^ 2 := by
        rw [← hTv_sq, hnorm]
      calc ∑ i : Fin m,
            (T.singularValues (i : ℕ) ^ 2 - B.minSingularValue ^ 2) * ⟪b i, v⟫_ℝ ^ 2
          = (∑ i : Fin m, T.singularValues (i : ℕ) ^ 2 * ⟪b i, v⟫_ℝ ^ 2) -
              ∑ i : Fin m, B.minSingularValue ^ 2 * ⟪b i, v⟫_ℝ ^ 2 := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [h2, h1, sub_self]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ (T.singularValues (i : ℕ) ^ 2 - B.minSingularValue ^ 2) * ⟪b i, v⟫_ℝ ^ 2 := by
      intro i _
      have hi : (i : ℕ) < Fintype.card n := by
        simpa [m, finrank_euclideanSpace] using i.isLt
      have hle : B.minSingularValue ^ 2 ≤ T.singularValues (i : ℕ) ^ 2 :=
        pow_le_pow_left₀ B.minSingularValue_nonneg (B.minSingularValue_le_singularValues hi) 2
      exact mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff
    rw [hgram_sum]
    conv_rhs => rw [← b.sum_repr' v, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [smul_smul]
    rcases mul_eq_zero.mp (hterm i hi) with hσ | hc
    · rw [sub_eq_zero.mp hσ]
    · rw [sq_eq_zero_iff.mp hc, mul_zero, mul_zero]

/-- A minimum right singular vector attains `‖B.toEuclideanLin v‖ = B.minSingularValue`. -/
theorem IsMinRightSingularVector.norm_toEuclideanLin_eq {B : Matrix ℓ n ℝ}
    {v : EuclideanSpace ℝ n} (hv : IsMinRightSingularVector B v) :
    ‖B.toEuclideanLin v‖ = B.minSingularValue :=
  ((isMinRightSingularVector_iff_norm_eq B v).mp hv).2

/-- Every matrix on a nonempty column index type admits a minimum right singular vector. -/
theorem exists_isMinRightSingularVector [Nonempty n] (B : Matrix ℓ n ℝ) :
    ∃ v : EuclideanSpace ℝ n, IsMinRightSingularVector B v := by
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) :=
    ⟨Fintype.card n - 1, by
      rw [finrank_euclideanSpace]
      exact Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  refine ⟨B.toEuclideanLin.rightSingularBasis idx,
    B.toEuclideanLin.rightSingularBasis.norm_eq_one idx, ?_⟩
  simpa [idx, B.minSingularValue_def] using
    B.toEuclideanLin.adjoint_comp_self_rightSingularBasis idx

/-- Sphere-minimization characterization: `v` is a minimum right singular vector of `B` if and only
if `‖v‖ = 1` and `‖B.toEuclideanLin v‖ ≤ ‖B.toEuclideanLin u‖` for all unit vectors `u`. -/
theorem isMinRightSingularVector_iff_forall_norm_le (B : Matrix ℓ n ℝ)
    (v : EuclideanSpace ℝ n) :
    IsMinRightSingularVector B v ↔
      ‖v‖ = 1 ∧
        ∀ u : EuclideanSpace ℝ n, ‖u‖ = 1 → ‖B.toEuclideanLin v‖ ≤ ‖B.toEuclideanLin u‖ := by
  rw [isMinRightSingularVector_iff_norm_eq]
  refine ⟨fun ⟨hv, hnorm⟩ ↦ ⟨hv, fun u hu ↦ ?_⟩, fun ⟨hv, hmin⟩ ↦ ⟨hv, ?_⟩⟩
  · rw [hnorm]
    simpa [hu] using B.minSingularValue_mul_norm_le u
  · have hn : Nonempty n := by
      by_contra hne
      have : IsEmpty n := not_nonempty_iff.mp hne
      have hv0 : v = 0 := Subsingleton.elim v 0
      simp [hv0] at hv
    obtain ⟨w, hw⟩ := exists_isMinRightSingularVector B
    refine le_antisymm ?_ (by simpa [hv] using B.minSingularValue_mul_norm_le v)
    rw [← hw.norm_toEuclideanLin_eq]
    exact hmin w hw.norm_eq_one

/-- Every matrix on a nonempty column index type admits a minimum right singular vector aligned with
any reference vector `v₀` (`0 ≤ ⟪v₀, v⟫_ℝ`). -/
theorem exists_isMinRightSingularVector_inner_nonneg [Nonempty n] (B : Matrix ℓ n ℝ)
    (v₀ : EuclideanSpace ℝ n) :
    ∃ v : EuclideanSpace ℝ n, IsMinRightSingularVector B v ∧ 0 ≤ ⟪v₀, v⟫_ℝ := by
  obtain ⟨v, hv⟩ := exists_isMinRightSingularVector B
  rcases le_or_gt 0 ⟪v₀, v⟫_ℝ with h | h
  · exact ⟨v, hv, h⟩
  · refine ⟨-v, hv.neg, ?_⟩
    rw [inner_neg_right]
    linarith

/-- When `B.minSingularValue = 0`, minimum right singular vectors of `B` are precisely unit vectors
in `ker B.toEuclideanLin`. -/
theorem isMinRightSingularVector_iff_of_minSingularValue_eq_zero {B : Matrix ℓ n ℝ}
    (h0 : B.minSingularValue = 0) (v : EuclideanSpace ℝ n) :
    IsMinRightSingularVector B v ↔ ‖v‖ = 1 ∧ B.toEuclideanLin v = 0 := by
  rw [isMinRightSingularVector_iff_norm_eq, h0, norm_eq_zero]

/-- On a nonempty column index type, `B.minSingularValue = 0` if and only if `B` is rank-deficient
on columns (`B.rank < Fintype.card n`). -/
theorem minSingularValue_eq_zero_iff_rank_lt [Nonempty n] (B : Matrix ℓ n ℝ) :
    B.minSingularValue = 0 ↔ B.rank < Fintype.card n := by
  rw [B.minSingularValue_def, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← B.rank_eq_finrank_range_toEuclideanLin]
  have hpos : 0 < Fintype.card n := Fintype.card_pos
  omega

/-- On a nonempty column index type, `B.minSingularValue = 0` if and only if `B.toEuclideanLin` has
a nonzero kernel vector. -/
theorem minSingularValue_eq_zero_iff_exists_ker_ne_zero [Nonempty n] (B : Matrix ℓ n ℝ) :
    B.minSingularValue = 0 ↔ ∃ x : EuclideanSpace ℝ n, x ≠ 0 ∧ B.toEuclideanLin x = 0 := by
  have h0 : B.minSingularValue = 0 ↔ ¬ 0 < B.minSingularValue :=
    ⟨fun h hp ↦ hp.ne' h, fun h ↦ le_antisymm (not_lt.mp h) B.minSingularValue_nonneg⟩
  rw [h0, B.minSingularValue_pos_iff, not_and, injective_iff_map_eq_zero]
  push Not
  exact ⟨fun h ↦ by obtain ⟨x, hx0, hxne⟩ := h ‹Nonempty n›; exact ⟨x, hxne, hx0⟩,
    fun ⟨x, hxne, hx0⟩ _ ↦ ⟨x, hx0, hxne⟩⟩

/-- Any strictly wide matrix (`Fintype.card ℓ < Fintype.card n`) has `B.minSingularValue = 0`. -/
theorem minSingularValue_eq_zero_of_card_lt (B : Matrix ℓ n ℝ)
    (hlt : Fintype.card ℓ < Fintype.card n) : B.minSingularValue = 0 := by
  rw [B.minSingularValue_def]
  refine B.toEuclideanLin.singularValues_of_finrank_le_right ?_
  rw [finrank_euclideanSpace]
  omega

/-- Any strictly wide matrix (`Fintype.card ℓ < Fintype.card n`) admits a unit kernel vector aligned
with a given reference vector `v₀` (`0 ≤ ⟪v₀, v⟫_ℝ`). -/
theorem exists_unit_ker_inner_nonneg_of_card_lt (B : Matrix ℓ n ℝ)
    (hlt : Fintype.card ℓ < Fintype.card n) (v₀ : EuclideanSpace ℝ n) :
    ∃ v : EuclideanSpace ℝ n, B.toEuclideanLin v = 0 ∧ ‖v‖ = 1 ∧ 0 ≤ ⟪v₀, v⟫_ℝ := by
  have : Nonempty n := Fintype.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt hlt)
  obtain ⟨v, hv, hinner⟩ := exists_isMinRightSingularVector_inner_nonneg B v₀
  rw [isMinRightSingularVector_iff_of_minSingularValue_eq_zero
    (minSingularValue_eq_zero_of_card_lt B hlt)] at hv
  exact ⟨v, hv.2, hv.1, hinner⟩

end MinRightSingularVector

section SingularValueGap
variable {ℓ n : Type*} [Fintype ℓ] [Fintype n] [DecidableEq n]

/-- **Weyl's perturbation bound** for the `k`-th singular value of a rectangular real matrix:
`|(B + δB).toEuclideanLin.singularValues k - B.toEuclideanLin.singularValues k| ≤
maxSingularValue δB`. -/
theorem abs_singularValues_toEuclideanLin_sub_le (B δB : Matrix ℓ n ℝ) (k : ℕ) :
    |(B + δB).toEuclideanLin.singularValues k - B.toEuclideanLin.singularValues k| ≤
      maxSingularValue δB := by
  have hsub : (B + δB).toEuclideanLin - B.toEuclideanLin = δB.toEuclideanLin := by
    rw [map_add, add_sub_cancel_left]
  calc |(B + δB).toEuclideanLin.singularValues k - B.toEuclideanLin.singularValues k|
      ≤ ‖LinearMap.toContinuousLinearMap ((B + δB).toEuclideanLin - B.toEuclideanLin)‖ :=
        LinearMap.abs_singularValues_sub_singularValues_le _ _ k
    _ = maxSingularValue δB := by rw [hsub, ← maxSingularValue_eq_opNorm]

/-- **Weyl's perturbation bound** for `Matrix.minSingularValue`:
`|(B + δB).minSingularValue - B.minSingularValue| ≤ maxSingularValue δB`. -/
theorem abs_minSingularValue_sub_le (B δB : Matrix ℓ n ℝ) :
    |(B + δB).minSingularValue - B.minSingularValue| ≤ maxSingularValue δB := by
  rw [minSingularValue_def, minSingularValue_def]
  exact abs_singularValues_toEuclideanLin_sub_le B δB (Fintype.card n - 1)

/-- The bottom singular-value gap `σ_{|n|-2}(B) - σ_{|n|-1}(B)` (matching `\sigma_{n-1} - \sigma_n`
in `1`-based indexing), defined as `0` when `Fintype.card n ≤ 1`. -/
noncomputable def singularValueGap (B : Matrix ℓ n ℝ) : ℝ :=
  if Fintype.card n ≤ 1 then 0
  else B.toEuclideanLin.singularValues (Fintype.card n - 2) - B.minSingularValue

/-- Definitional formula for `singularValueGap`. -/
theorem singularValueGap_def (B : Matrix ℓ n ℝ) :
    singularValueGap B =
      if Fintype.card n ≤ 1 then 0
      else B.toEuclideanLin.singularValues (Fintype.card n - 2) - B.minSingularValue := by rfl

@[simp, grind =]
theorem singularValueGap_of_card_le_one (B : Matrix ℓ n ℝ) (h : Fintype.card n ≤ 1) :
    singularValueGap B = 0 := by
  simp [singularValueGap_def, h]

/-- Formula for `singularValueGap` when `2 ≤ Fintype.card n`. -/
theorem singularValueGap_of_two_le_card (B : Matrix ℓ n ℝ) (h : 2 ≤ Fintype.card n) :
    singularValueGap B =
      B.toEuclideanLin.singularValues (Fintype.card n - 2) - B.minSingularValue := by
  have hnot : ¬ Fintype.card n ≤ 1 := by omega
  simp [singularValueGap_def, hnot]

@[simp, grind =]
theorem singularValueGap_zero : singularValueGap (0 : Matrix ℓ n ℝ) = 0 := by
  simp [singularValueGap_def]

/-- `singularValueGap` is nonnegative. -/
theorem singularValueGap_nonneg (B : Matrix ℓ n ℝ) : 0 ≤ singularValueGap B := by
  rw [singularValueGap_def]
  split_ifs with h
  · exact le_rfl
  · rw [sub_nonneg, B.minSingularValue_def]
    exact B.toEuclideanLin.singularValues_antitone (by omega)

/-- `singularValueGap` is positively homogeneous under real scalar multiplication. -/
@[simp]
theorem singularValueGap_smul (c : ℝ) (B : Matrix ℓ n ℝ) :
    singularValueGap (c • B) = |c| * singularValueGap B := by
  rw [singularValueGap_def, singularValueGap_def]
  split_ifs with h
  · simp
  · rw [minSingularValue_def, minSingularValue_def, map_smul, LinearMap.singularValues_smul]
    simp [Real.norm_eq_abs, mul_sub]

/-- **Perturbation bound for `singularValueGap`**:
`|singularValueGap (B + δB) - singularValueGap B| ≤ 2 * maxSingularValue δB`. -/
theorem abs_singularValueGap_sub_le (B δB : Matrix ℓ n ℝ) :
    |singularValueGap (B + δB) - singularValueGap B| ≤ 2 * maxSingularValue δB := by
  rw [singularValueGap_def, singularValueGap_def]
  split_ifs with h
  · simpa using mul_nonneg zero_le_two (maxSingularValue_nonneg δB)
  · have h1 := abs_singularValues_toEuclideanLin_sub_le B δB (Fintype.card n - 2)
    have h2 := abs_minSingularValue_sub_le B δB
    have heq :
        ((B + δB).toEuclideanLin.singularValues (Fintype.card n - 2) - (B + δB).minSingularValue) -
          (B.toEuclideanLin.singularValues (Fintype.card n - 2) - B.minSingularValue) =
        ((B + δB).toEuclideanLin.singularValues (Fintype.card n - 2) -
            B.toEuclideanLin.singularValues (Fintype.card n - 2)) -
          ((B + δB).minSingularValue - B.minSingularValue) := by ring
    rw [heq]
    calc |((B + δB).toEuclideanLin.singularValues (Fintype.card n - 2) -
            B.toEuclideanLin.singularValues (Fintype.card n - 2)) -
          ((B + δB).minSingularValue - B.minSingularValue)|
        ≤ |(B + δB).toEuclideanLin.singularValues (Fintype.card n - 2) -
            B.toEuclideanLin.singularValues (Fintype.card n - 2)| +
          |(B + δB).minSingularValue - B.minSingularValue| := abs_sub _ _
      _ ≤ maxSingularValue δB + maxSingularValue δB := add_le_add h1 h2
      _ = 2 * maxSingularValue δB := by ring

/-- When `2 ≤ Fintype.card n` and `B.minSingularValue = 0`, `singularValueGap B` is strictly
positive if and only if `B` has column corank `1` (`B.rank + 1 = Fintype.card n`). -/
theorem singularValueGap_pos_iff_rank_add_one_eq {B : Matrix ℓ n ℝ} (hcard : 2 ≤ Fintype.card n)
    (hmin : B.minSingularValue = 0) :
    0 < singularValueGap B ↔ B.rank + 1 = Fintype.card n := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have hlt : B.rank < Fintype.card n := (minSingularValue_eq_zero_iff_rank_lt B).mp hmin
  rw [singularValueGap_of_two_le_card B hcard, hmin, sub_zero,
    LinearMap.singularValues_pos_iff_lt_finrank_range, ← B.rank_eq_finrank_range_toEuclideanLin]
  omega

/-- Whenever `B` has column corank `1` (`B.rank + 1 = Fintype.card n`), `singularValueGap B`
coincides with `B.minPosSingularValue`. -/
theorem singularValueGap_eq_minPosSingularValue_of_rank_add_one_eq {B : Matrix ℓ n ℝ}
    (hrank : B.rank + 1 = Fintype.card n) :
    singularValueGap B = B.minPosSingularValue := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  by_cases hcard : Fintype.card n ≤ 1
  · have hr0 : B.rank = 0 := by omega
    rw [singularValueGap_of_card_le_one B hcard, B.minPosSingularValue_def, hr0]
    exact (B.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr
      (by simp [← B.rank_eq_finrank_range_toEuclideanLin, hr0])).symm
  · have h2 : 2 ≤ Fintype.card n := by omega
    have hmin : B.minSingularValue = 0 :=
      (minSingularValue_eq_zero_iff_rank_lt B).mpr (by omega)
    have hidx : Fintype.card n - 2 = B.rank - 1 := by omega
    rw [singularValueGap_of_two_le_card B h2, hmin, sub_zero, hidx, ← B.minPosSingularValue_def]

end SingularValueGap

section RowColSignInvariance

/-- Coordinate reindexing combined with coordinatewise `±1` sign multiplication is a linear
isometry equivalence between finite-dimensional real Euclidean spaces. -/
private noncomputable def rowSignCongrEquiv {ℓ₁ ℓ₂ : Type*} [Fintype ℓ₁] [Fintype ℓ₂]
    (eR : ℓ₁ ≃ ℓ₂) (sgn : ℓ₁ → ℝ) (hsgn : ∀ r, |sgn r| = 1) :
    EuclideanSpace ℝ ℓ₂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ ℓ₁ where
  toFun y := WithLp.toLp 2 fun r ↦ sgn r * y (eR r)
  map_add' y₁ y₂ := by
    ext r
    simp [mul_add]
  map_smul' c y := by
    ext r
    simp [mul_left_comm]
  invFun z := WithLp.toLp 2 fun r' ↦ sgn (eR.symm r') * z (eR.symm r')
  left_inv y := by
    ext r'
    have hsq : sgn (eR.symm r') * sgn (eR.symm r') = 1 := by
      have h := congrArg (· ^ 2) (hsgn (eR.symm r'))
      simpa [sq_abs, sq] using h
    calc sgn (eR.symm r') * (sgn (eR.symm r') * y (eR (eR.symm r')))
        = (sgn (eR.symm r') * sgn (eR.symm r')) * y r' := by
          rw [eR.apply_symm_apply, mul_assoc]
      _ = y r' := by rw [hsq, one_mul]
  right_inv z := by
    ext r
    have hsq : sgn r * sgn r = 1 := by
      have h := congrArg (· ^ 2) (hsgn r)
      simpa [sq_abs, sq] using h
    calc sgn r * (sgn (eR.symm (eR r)) * z (eR.symm (eR r)))
        = (sgn r * sgn r) * z r := by
          rw [eR.symm_apply_apply, mul_assoc]
      _ = z r := by rw [hsq, one_mul]
  norm_map' y := by
    change ‖WithLp.toLp 2 fun r ↦ sgn r * y (eR r)‖ = ‖y‖
    rw [← PiLp.norm_norm (WithLp.toLp 2 fun r ↦ sgn r * y (eR r))]
    have hfun : (fun r ↦ ‖(WithLp.toLp 2 fun r ↦ sgn r * y (eR r)) r‖) =
        (fun r' ↦ ‖y r'‖) ∘ eR := by
      funext r
      simp [Real.norm_eq_abs, hsgn r]
    rw [hfun, PiLp.norm_toLp_comp_equiv eR, PiLp.norm_norm]

private lemma toEuclideanLin_coord_eq_of_row_col_sign_equiv
    {ℓ₁ ℓ₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (eR : ℓ₁ ≃ ℓ₂) (eC : n₁ ≃ n₂) (sgn : ℓ₁ → ℝ)
    {B₁ : Matrix ℓ₁ n₁ ℝ} {B₂ : Matrix ℓ₂ n₂ ℝ}
    (hB : ∀ r c, B₁ r c = sgn r * B₂ (eR r) (eC c)) (x : EuclideanSpace ℝ n₁) (r : ℓ₁) :
    (B₁.toEuclideanLin x) r =
      sgn r * (B₂.toEuclideanLin (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eC x)) (eR r) := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hB]
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv eC _ _ fun c ↦ ?_
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  ring

/-- Isometric factorization `B₁.toEuclideanLin = U ∘ₗ B₂.toEuclideanLin ∘ₗ V` when `B₁` is
obtained from `B₂` by row/column equivalences and row-wise `±1` signs. -/
private lemma toEuclideanLin_eq_comp_of_row_col_sign_equiv
    {ℓ₁ ℓ₂ n₁ n₂ : Type*} [Fintype ℓ₁] [Fintype ℓ₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (eR : ℓ₁ ≃ ℓ₂) (eC : n₁ ≃ n₂) (sgn : ℓ₁ → ℝ) (hsgn : ∀ r, |sgn r| = 1)
    {B₁ : Matrix ℓ₁ n₁ ℝ} {B₂ : Matrix ℓ₂ n₂ ℝ}
    (hB : ∀ r c, B₁ r c = sgn r * B₂ (eR r) (eC c)) :
    B₁.toEuclideanLin =
      ((rowSignCongrEquiv eR sgn hsgn : EuclideanSpace ℝ ℓ₂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ ℓ₁) :
        EuclideanSpace ℝ ℓ₂ →ₗ[ℝ] EuclideanSpace ℝ ℓ₁) ∘ₗ
        B₂.toEuclideanLin ∘ₗ
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eC :
          EuclideanSpace ℝ n₁ ≃ₗᵢ[ℝ] EuclideanSpace ℝ n₂) :
          EuclideanSpace ℝ n₁ →ₗ[ℝ] EuclideanSpace ℝ n₂) := by
  ext x r
  exact toEuclideanLin_coord_eq_of_row_col_sign_equiv eR eC sgn hB x r

/-- Kernel membership transport under row/column equivalences and row-wise `±1` signs. -/
theorem toEuclideanLin_eq_zero_iff_of_row_col_sign_equiv
    {ℓ₁ ℓ₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (eR : ℓ₁ ≃ ℓ₂) (eC : n₁ ≃ n₂) (sgn : ℓ₁ → ℝ) (hsgn : ∀ r, |sgn r| = 1)
    {B₁ : Matrix ℓ₁ n₁ ℝ} {B₂ : Matrix ℓ₂ n₂ ℝ}
    (hB : ∀ r c, B₁ r c = sgn r * B₂ (eR r) (eC c)) (x : EuclideanSpace ℝ n₁) :
    B₁.toEuclideanLin x = 0 ↔
      B₂.toEuclideanLin (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eC x) = 0 := by
  have hcoord := toEuclideanLin_coord_eq_of_row_col_sign_equiv eR eC sgn hB x
  simp only [PiLp.ext_iff, PiLp.zero_apply]
  refine ⟨fun h r' ↦ ?_, fun h r ↦ by rw [hcoord r, h (eR r), mul_zero]⟩
  have hr := h (eR.symm r')
  rw [hcoord (eR.symm r'), eR.apply_symm_apply, mul_eq_zero] at hr
  rcases hr with hs0 | hr0
  · exfalso
    have h1 := hsgn (eR.symm r')
    simp [hs0] at h1
  · exact hr0

/-- **Matrix rank invariance** under row/column equivalences and row-wise `±1` sign
multiplication. -/
theorem rank_eq_of_row_col_sign_equiv
    {ℓ₁ ℓ₂ n₁ n₂ : Type*} [Finite ℓ₁] [Finite ℓ₂] [Fintype n₁] [Fintype n₂]
    (eR : ℓ₁ ≃ ℓ₂) (eC : n₁ ≃ n₂) (sgn : ℓ₁ → ℝ) (hsgn : ∀ r, |sgn r| = 1)
    {B₁ : Matrix ℓ₁ n₁ ℝ} {B₂ : Matrix ℓ₂ n₂ ℝ}
    (hB : ∀ r c, B₁ r c = sgn r * B₂ (eR r) (eC c)) :
    B₁.rank = B₂.rank := by
  classical
  cases nonempty_fintype ℓ₁
  cases nonempty_fintype ℓ₂
  rw [B₁.rank_eq_finrank_range_toEuclideanLin, B₂.rank_eq_finrank_range_toEuclideanLin,
    toEuclideanLin_eq_comp_of_row_col_sign_equiv eR eC sgn hsgn hB]
  let U := rowSignCongrEquiv eR sgn hsgn
  let V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eC
  have hrange :
      LinearMap.range ((U : EuclideanSpace ℝ ℓ₂ →ₗ[ℝ] EuclideanSpace ℝ ℓ₁) ∘ₗ
          B₂.toEuclideanLin ∘ₗ (V : EuclideanSpace ℝ n₁ →ₗ[ℝ] EuclideanSpace ℝ n₂)) =
        (LinearMap.range B₂.toEuclideanLin).map U.toLinearEquiv.toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.mem_map]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨B₂.toEuclideanLin (V x), ⟨V x, rfl⟩, hx⟩, ?_⟩
    rintro ⟨z, ⟨w, rfl⟩, hy⟩
    refine ⟨V.symm w, ?_⟩
    change U (B₂.toEuclideanLin (V (V.symm w))) = y
    rw [V.apply_symm_apply]
    exact hy
  rw [hrange]
  exact U.toLinearEquiv.finrank_map_eq _

section FintypeRowCol
variable {ℓ₁ ℓ₂ n₁ n₂ : Type*} [Fintype ℓ₁] [Fintype ℓ₂] [Fintype n₁] [Fintype n₂]
  [DecidableEq n₁] [DecidableEq n₂]

/-- Euclidean image norm invariance under row/column equivalences and row-wise `±1` signs. -/
theorem norm_toEuclideanLin_eq_of_row_col_sign_equiv
    (eR : ℓ₁ ≃ ℓ₂) (eC : n₁ ≃ n₂) (sgn : ℓ₁ → ℝ) (hsgn : ∀ r, |sgn r| = 1)
    {B₁ : Matrix ℓ₁ n₁ ℝ} {B₂ : Matrix ℓ₂ n₂ ℝ}
    (hB : ∀ r c, B₁ r c = sgn r * B₂ (eR r) (eC c)) (x : EuclideanSpace ℝ n₁) :
    ‖B₁.toEuclideanLin x‖ =
      ‖B₂.toEuclideanLin (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eC x)‖ := by
  calc ‖B₁.toEuclideanLin x‖
      = ‖rowSignCongrEquiv eR sgn hsgn
          (B₂.toEuclideanLin (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eC x))‖ := by
        rw [toEuclideanLin_eq_comp_of_row_col_sign_equiv eR eC sgn hsgn hB]
        rfl
    _ = ‖B₂.toEuclideanLin (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eC x)‖ :=
        (rowSignCongrEquiv eR sgn hsgn).norm_map _

/-- **Singular-value profile invariance** under row/column equivalences and row-wise `±1` sign
multiplication. -/
theorem singularValues_toEuclideanLin_eq_of_row_col_sign_equiv
    (eR : ℓ₁ ≃ ℓ₂) (eC : n₁ ≃ n₂) (sgn : ℓ₁ → ℝ) (hsgn : ∀ r, |sgn r| = 1)
    {B₁ : Matrix ℓ₁ n₁ ℝ} {B₂ : Matrix ℓ₂ n₂ ℝ}
    (hB : ∀ r c, B₁ r c = sgn r * B₂ (eR r) (eC c)) :
    B₁.toEuclideanLin.singularValues = B₂.toEuclideanLin.singularValues := by
  rw [toEuclideanLin_eq_comp_of_row_col_sign_equiv eR eC sgn hsgn hB,
    LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

/-- **`minSingularValue` invariance** under row/column equivalences and row-wise `±1` sign
multiplication. -/
theorem minSingularValue_eq_of_row_col_sign_equiv
    (eR : ℓ₁ ≃ ℓ₂) (eC : n₁ ≃ n₂) (sgn : ℓ₁ → ℝ) (hsgn : ∀ r, |sgn r| = 1)
    {B₁ : Matrix ℓ₁ n₁ ℝ} {B₂ : Matrix ℓ₂ n₂ ℝ}
    (hB : ∀ r c, B₁ r c = sgn r * B₂ (eR r) (eC c)) :
    B₁.minSingularValue = B₂.minSingularValue := by
  rw [minSingularValue_def, minSingularValue_def,
    singularValues_toEuclideanLin_eq_of_row_col_sign_equiv eR eC sgn hsgn hB,
    Fintype.card_congr eC]

/-- **`maxSingularValue` invariance** under row/column equivalences and row-wise `±1` sign
multiplication. -/
theorem maxSingularValue_eq_of_row_col_sign_equiv
    (eR : ℓ₁ ≃ ℓ₂) (eC : n₁ ≃ n₂) (sgn : ℓ₁ → ℝ) (hsgn : ∀ r, |sgn r| = 1)
    {B₁ : Matrix ℓ₁ n₁ ℝ} {B₂ : Matrix ℓ₂ n₂ ℝ}
    (hB : ∀ r c, B₁ r c = sgn r * B₂ (eR r) (eC c)) :
    maxSingularValue B₁ = maxSingularValue B₂ := by
  rw [maxSingularValue_def, maxSingularValue_def,
    singularValues_toEuclideanLin_eq_of_row_col_sign_equiv eR eC sgn hsgn hB]

/-- **`minPosSingularValue` invariance** under row/column equivalences and row-wise `±1` sign
multiplication. -/
theorem minPosSingularValue_eq_of_row_col_sign_equiv
    (eR : ℓ₁ ≃ ℓ₂) (eC : n₁ ≃ n₂) (sgn : ℓ₁ → ℝ) (hsgn : ∀ r, |sgn r| = 1)
    {B₁ : Matrix ℓ₁ n₁ ℝ} {B₂ : Matrix ℓ₂ n₂ ℝ}
    (hB : ∀ r c, B₁ r c = sgn r * B₂ (eR r) (eC c)) :
    B₁.minPosSingularValue = B₂.minPosSingularValue := by
  rw [minPosSingularValue_def, minPosSingularValue_def,
    singularValues_toEuclideanLin_eq_of_row_col_sign_equiv eR eC sgn hsgn hB,
    rank_eq_of_row_col_sign_equiv eR eC sgn hsgn hB]

/-- **`singularValueGap` invariance** under row/column equivalences and row-wise `±1` sign
multiplication. -/
theorem singularValueGap_eq_of_row_col_sign_equiv
    (eR : ℓ₁ ≃ ℓ₂) (eC : n₁ ≃ n₂) (sgn : ℓ₁ → ℝ) (hsgn : ∀ r, |sgn r| = 1)
    {B₁ : Matrix ℓ₁ n₁ ℝ} {B₂ : Matrix ℓ₂ n₂ ℝ}
    (hB : ∀ r c, B₁ r c = sgn r * B₂ (eR r) (eC c)) :
    singularValueGap B₁ = singularValueGap B₂ := by
  rw [singularValueGap_def, singularValueGap_def, Fintype.card_congr eC,
    singularValues_toEuclideanLin_eq_of_row_col_sign_equiv eR eC sgn hsgn hB,
    minSingularValue_eq_of_row_col_sign_equiv eR eC sgn hsgn hB]

/-- **`IsMinRightSingularVector` invariance** along `LinearIsometryEquiv.piLpCongrLeft` under
row/column equivalences and row-wise `±1` sign multiplication. -/
theorem isMinRightSingularVector_iff_piLpCongrLeft_of_row_col_sign_equiv
    (eR : ℓ₁ ≃ ℓ₂) (eC : n₁ ≃ n₂) (sgn : ℓ₁ → ℝ) (hsgn : ∀ r, |sgn r| = 1)
    {B₁ : Matrix ℓ₁ n₁ ℝ} {B₂ : Matrix ℓ₂ n₂ ℝ}
    (hB : ∀ r c, B₁ r c = sgn r * B₂ (eR r) (eC c)) (v : EuclideanSpace ℝ n₁) :
    IsMinRightSingularVector B₁ v ↔
      IsMinRightSingularVector B₂ (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eC v) := by
  rw [isMinRightSingularVector_iff_norm_eq, isMinRightSingularVector_iff_norm_eq,
    LinearIsometryEquiv.norm_map,
    norm_toEuclideanLin_eq_of_row_col_sign_equiv eR eC sgn hsgn hB,
    minSingularValue_eq_of_row_col_sign_equiv eR eC sgn hsgn hB]

/-- **`IsMinRightSingularVector` invariance** expressed directly on `WithLp.toLp 2 (v ∘ eC.symm)`
under row/column equivalences and row-wise `±1` sign multiplication. -/
theorem isMinRightSingularVector_iff_toLp_comp_symm_of_row_col_sign_equiv
    (eR : ℓ₁ ≃ ℓ₂) (eC : n₁ ≃ n₂) (sgn : ℓ₁ → ℝ) (hsgn : ∀ r, |sgn r| = 1)
    {B₁ : Matrix ℓ₁ n₁ ℝ} {B₂ : Matrix ℓ₂ n₂ ℝ}
    (hB : ∀ r c, B₁ r c = sgn r * B₂ (eR r) (eC c)) (v : EuclideanSpace ℝ n₁) :
    IsMinRightSingularVector B₁ v ↔
      IsMinRightSingularVector B₂ (WithLp.toLp 2 (v ∘ eC.symm)) := by
  have heq : LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eC v = WithLp.toLp 2 (v ∘ eC.symm) := by
    ext c
    simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  rw [isMinRightSingularVector_iff_piLpCongrLeft_of_row_col_sign_equiv eR eC sgn hsgn hB, heq]

/-- Pullback form of `IsMinRightSingularVector` invariance along `WithLp.toLp 2 (w ∘ eC)`. -/
theorem isMinRightSingularVector_toLp_comp_iff_of_row_col_sign_equiv
    (eR : ℓ₁ ≃ ℓ₂) (eC : n₁ ≃ n₂) (sgn : ℓ₁ → ℝ) (hsgn : ∀ r, |sgn r| = 1)
    {B₁ : Matrix ℓ₁ n₁ ℝ} {B₂ : Matrix ℓ₂ n₂ ℝ}
    (hB : ∀ r c, B₁ r c = sgn r * B₂ (eR r) (eC c)) (w : EuclideanSpace ℝ n₂) :
    IsMinRightSingularVector B₁ (WithLp.toLp 2 (w ∘ eC)) ↔
      IsMinRightSingularVector B₂ w := by
  rw [isMinRightSingularVector_iff_toLp_comp_symm_of_row_col_sign_equiv eR eC sgn hsgn hB]
  have heq : WithLp.toLp 2 (WithLp.ofLp (WithLp.toLp 2 (w ∘ eC)) ∘ eC.symm) = w := by
    ext c
    simp
  rw [heq]

/-- Pure `Matrix.submatrix` specialization of
`singularValues_toEuclideanLin_eq_of_row_col_sign_equiv`. -/
@[simp]
theorem singularValues_toEuclideanLin_submatrix_equiv
    (eR : ℓ₁ ≃ ℓ₂) (eC : n₁ ≃ n₂) (B : Matrix ℓ₂ n₂ ℝ) :
    (B.submatrix eR eC).toEuclideanLin.singularValues = B.toEuclideanLin.singularValues :=
  singularValues_toEuclideanLin_eq_of_row_col_sign_equiv eR eC (fun _ ↦ 1) (by simp)
    (fun _ _ ↦ by simp)

/-- Pure `Matrix.submatrix` specialization of `minSingularValue_eq_of_row_col_sign_equiv`. -/
@[simp]
theorem minSingularValue_submatrix_equiv
    (eR : ℓ₁ ≃ ℓ₂) (eC : n₁ ≃ n₂) (B : Matrix ℓ₂ n₂ ℝ) :
    (B.submatrix eR eC).minSingularValue = B.minSingularValue :=
  minSingularValue_eq_of_row_col_sign_equiv eR eC (fun _ ↦ 1) (by simp) (fun _ _ ↦ by simp)

/-- Pure `Matrix.submatrix` specialization of `singularValueGap_eq_of_row_col_sign_equiv`. -/
@[simp]
theorem singularValueGap_submatrix_equiv
    (eR : ℓ₁ ≃ ℓ₂) (eC : n₁ ≃ n₂) (B : Matrix ℓ₂ n₂ ℝ) :
    singularValueGap (B.submatrix eR eC) = singularValueGap B :=
  singularValueGap_eq_of_row_col_sign_equiv eR eC (fun _ ↦ 1) (by simp) (fun _ _ ↦ by simp)

end FintypeRowCol

end RowColSignInvariance

end Papers.arxiv_2604_23104
