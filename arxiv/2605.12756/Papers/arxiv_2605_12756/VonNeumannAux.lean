module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12756.RectDiag

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Block-Diagonal Singular Value and Multiset Helpers for von Neumann Equality

Block-reindexing, orthogonal permutation alignment, and antitone multiset lemmas used to
prove the rectangular von Neumann equality characterization.

## Main declarations

* `block_orthogonal_submatrix`, `reindex_fromBlocks_mul`, `perm_matrix_mul_rectDiag`,
  `multiset_eq_sortDesc`, `multiset_eq_of_sum_equiv`, `rectDiag_eq_reindex_fromBlocks`,
  `multiset_singularValues_blockDiag_square_top`, `sortDesc_sub_tail_le`,
  `antitone_eq_of_map_eq`.

## Source correspondence

Auxiliary block-SVD lemmas supporting `\label{lem:von_neumann_rectangular}` in
`main.tex` (`arXiv:2605.12756`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open Matrix
open scoped Matrix InnerProductSpace ComplexOrder

/-- Block diagonal combination of two orthogonal matrices via `finSumFinEquiv` is orthogonal. -/
theorem block_orthogonal_submatrix {a b p : ℕ} (hab : a + b = p)
    {Q₁ : Matrix (Fin a) (Fin a) ℝ} {Q₂ : Matrix (Fin b) (Fin b) ℝ}
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1) :
    let e := finSumFinEquiv.trans (finCongr hab)
    let Q := (Matrix.fromBlocks Q₁ 0 0 Q₂).submatrix e.symm e.symm
    Qᵀ * Q = 1 := by
  intro e Q
  have hblk : (Matrix.fromBlocks Q₁ (0 : Matrix (Fin a) (Fin b) ℝ) 0 Q₂)ᵀ *
      Matrix.fromBlocks Q₁ 0 0 Q₂ = 1 := by
    rw [fromBlocks_transpose, fromBlocks_multiply]
    simp [hQ₁, hQ₂, fromBlocks_one]
  change (Matrix.fromBlocks Q₁ (0 : Matrix (Fin a) (Fin b) ℝ) 0 Q₂)ᵀ.submatrix e.symm e.symm *
      (Matrix.fromBlocks Q₁ 0 0 Q₂).submatrix e.symm e.symm = 1
  rw [Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm, hblk, Matrix.submatrix_one_equiv]

/-- Two-sided multiplication of a reindexed block-diagonal matrix by block-diagonal matrices. -/
theorem reindex_fromBlocks_mul {a m₂ b n₂ m n : ℕ}
    (e_m : Fin a ⊕ Fin m₂ ≃ Fin m) (e_n : Fin b ⊕ Fin n₂ ≃ Fin n)
    (P₁₁ : Matrix (Fin a) (Fin a) ℝ) (P₂₂ : Matrix (Fin m₂) (Fin m₂) ℝ)
    (A₁₁ : Matrix (Fin a) (Fin b) ℝ) (A₂₂ : Matrix (Fin m₂) (Fin n₂) ℝ)
    (Q₁₁ : Matrix (Fin b) (Fin b) ℝ) (Q₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    ((Matrix.fromBlocks P₁₁ 0 0 P₂₂).submatrix e_m.symm e_m.symm) *
        (Matrix.reindex e_m e_n (Matrix.fromBlocks A₁₁ 0 0 A₂₂)) *
        (((Matrix.fromBlocks Q₁₁ 0 0 Q₂₂).submatrix e_n.symm e_n.symm)ᵀ) =
      Matrix.reindex e_m e_n (Matrix.fromBlocks (P₁₁ * A₁₁ * Q₁₁ᵀ) 0 0 (P₂₂ * A₂₂ * Q₂₂ᵀ)) := by
  have hp : (Matrix.fromBlocks P₁₁ (0 : Matrix (Fin a) (Fin m₂) ℝ) 0 P₂₂).submatrix e_m.symm
      e_m.symm = Matrix.reindex e_m e_m (Matrix.fromBlocks P₁₁ 0 0 P₂₂) := rfl
  have hq : ((Matrix.fromBlocks Q₁₁ (0 : Matrix (Fin b) (Fin n₂) ℝ) 0 Q₂₂).submatrix e_n.symm
      e_n.symm)ᵀ = Matrix.reindex e_n e_n (Matrix.fromBlocks Q₁₁ᵀ 0 0 Q₂₂ᵀ) := by
    ext i j
    simp only [transpose_apply, submatrix_apply, Matrix.reindex_apply]
    cases e_n.symm i <;> cases e_n.symm j <;> simp
  rw [hp, hq]
  change (Matrix.fromBlocks P₁₁ 0 0 P₂₂).submatrix e_m.symm e_m.symm *
      (Matrix.fromBlocks A₁₁ 0 0 A₂₂).submatrix e_m.symm e_n.symm *
      (Matrix.fromBlocks Q₁₁ᵀ 0 0 Q₂₂ᵀ).submatrix e_n.symm e_n.symm =
    (Matrix.fromBlocks (P₁₁ * A₁₁ * Q₁₁ᵀ) 0 0 (P₂₂ * A₂₂ * Q₂₂ᵀ)).submatrix e_m.symm e_n.symm
  rw [Matrix.submatrix_mul_equiv _ _ e_m.symm e_m.symm e_n.symm,
    Matrix.submatrix_mul_equiv _ _ e_m.symm e_n.symm e_n.symm]
  congr 1
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp [Matrix.mul_assoc]

/-- Any permutation of diagonal entries of `rectDiag` is realized by orthogonal permutation
matrices. -/
theorem perm_matrix_mul_rectDiag {m n : ℕ} (π : Equiv.Perm (Fin (min m n)))
    (d : Fin (min m n) → ℝ) :
    ∃ (P_m : Matrix (Fin m) (Fin m) ℝ) (P_n : Matrix (Fin n) (Fin n) ℝ),
      P_mᵀ * P_m = 1 ∧ P_nᵀ * P_n = 1 ∧ rectDiag d = P_m * rectDiag (d ∘ π) * P_nᵀ := by
  let σ_m : Equiv.Perm (Fin m) :=
    { toFun := fun i ↦ if h : i.1 < min m n then Fin.castLE (min_le_left m n) (π ⟨i.1, h⟩) else i
      invFun := fun i ↦
        if h : i.1 < min m n then Fin.castLE (min_le_left m n) (π.symm ⟨i.1, h⟩) else i
      left_inv := fun i ↦ by
        by_cases h : i.1 < min m n
        · have hlt : (π ⟨i.1, h⟩).1 < min m n := (π ⟨i.1, h⟩).2
          simp [h, hlt]
        · simp [h]
      right_inv := fun i ↦ by
        by_cases h : i.1 < min m n
        · have hlt : (π.symm ⟨i.1, h⟩).1 < min m n := (π.symm ⟨i.1, h⟩).2
          simp [h, hlt]
        · simp [h] }
  let σ_n : Equiv.Perm (Fin n) :=
    { toFun := fun j ↦
        if h : j.1 < min m n then Fin.castLE (min_le_right m n) (π ⟨j.1, h⟩) else j
      invFun := fun j ↦
        if h : j.1 < min m n then Fin.castLE (min_le_right m n) (π.symm ⟨j.1, h⟩) else j
      left_inv := fun j ↦ by
        by_cases h : j.1 < min m n
        · have hlt : (π ⟨j.1, h⟩).1 < min m n := (π ⟨j.1, h⟩).2
          simp [h, hlt]
        · simp [h]
      right_inv := fun j ↦ by
        by_cases h : j.1 < min m n
        · have hlt : (π.symm ⟨j.1, h⟩).1 < min m n := (π.symm ⟨j.1, h⟩).2
          simp [h, hlt]
        · simp [h] }
  let P_m : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i k ↦ if σ_m k = i then 1 else 0
  let P_n : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j l ↦ if σ_n l = j then 1 else 0
  have hPm : P_mᵀ * P_m = 1 := by
    ext a b
    simp only [P_m, Matrix.mul_apply, transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ_m a)]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hPn : P_nᵀ * P_n = 1 := by
    ext a b
    simp only [P_n, Matrix.mul_apply, transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ_n a)]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hσm_symm : ∀ (i : Fin m), σ_m.symm i =
      if h : i.1 < min m n then Fin.castLE (min_le_left m n) (π.symm ⟨i.1, h⟩) else i :=
    fun _ ↦ rfl
  have hσn_symm : ∀ (j : Fin n), σ_n.symm j =
      if h : j.1 < min m n then Fin.castLE (min_le_right m n) (π.symm ⟨j.1, h⟩) else j :=
    fun _ ↦ rfl
  refine ⟨P_m, P_n, hPm, hPn, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ_n.symm j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (σ_m.symm i)]
    · simp only [P_m, P_n, transpose_apply, Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte,
        one_mul, mul_one]
      by_cases hi : i.1 < min m n
      · by_cases hj : j.1 < min m n
        · have hσi : (σ_m.symm i).1 = (π.symm ⟨i.1, hi⟩).1 := by simp [hσm_symm, hi]
          have hσj : (σ_n.symm j).1 = (π.symm ⟨j.1, hj⟩).1 := by simp [hσn_symm, hj]
          by_cases hij : i.1 = j.1
          · have hσij : (σ_m.symm i).1 = (σ_n.symm j).1 := by
              rw [hσi, hσj]; congr 2; exact Fin.ext hij
            rw [rectDiag_apply_same hij, rectDiag_apply_same hσij]
            have hidx : (⟨(σ_m.symm i).1, Nat.lt_min.2
                ⟨(σ_m.symm i).2, hσij ▸ (σ_n.symm j).2⟩⟩ : Fin (min m n)) = π.symm ⟨i.1, hi⟩ :=
              Fin.ext hσi
            rw [Function.comp_apply, hidx, Equiv.apply_symm_apply]
          · have hσij : (σ_m.symm i).1 ≠ (σ_n.symm j).1 := by
              rw [hσi, hσj]; intro h
              exact hij (congrArg Fin.val (π.symm.injective (Fin.ext h)))
            rw [rectDiag_apply_ne hij, rectDiag_apply_ne hσij]
        · have hne : i.1 ≠ j.1 := fun e ↦ hj (Nat.lt_min.2 ⟨e ▸ i.2, j.2⟩)
          have hσi : (σ_m.symm i).1 < min m n := by
            rw [hσm_symm, dite_eq_left hi]; exact (π.symm ⟨i.1, hi⟩).2
          have hσj : (σ_n.symm j).1 = j.1 := by rw [hσn_symm, dite_eq_right hj]
          have hσne : (σ_m.symm i).1 ≠ (σ_n.symm j).1 := by omega
          rw [rectDiag_apply_ne hne, rectDiag_apply_ne hσne]
      · by_cases hj : j.1 < min m n
        · have hne : i.1 ≠ j.1 := fun e ↦ hi (Nat.lt_min.2 ⟨i.2, e.symm ▸ j.2⟩)
          have hσi : (σ_m.symm i).1 = i.1 := by rw [hσm_symm, dite_eq_right hi]
          have hσj : (σ_n.symm j).1 < min m n := by
            rw [hσn_symm, dite_eq_left hj]; exact (π.symm ⟨j.1, hj⟩).2
          have hσne : (σ_m.symm i).1 ≠ (σ_n.symm j).1 := by omega
          rw [rectDiag_apply_ne hne, rectDiag_apply_ne hσne]
        · have hσi : (σ_m.symm i).1 = i.1 := by rw [hσm_symm, dite_eq_right hi]
          have hσj : (σ_n.symm j).1 = j.1 := by rw [hσn_symm, dite_eq_right hj]
          by_cases hij : i.1 = j.1
          · exfalso; exact hi (Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩)
          · have hσne : (σ_m.symm i).1 ≠ (σ_n.symm j).1 := by omega
            rw [rectDiag_apply_ne hij, rectDiag_apply_ne hσne]
    · intro k _ hk
      have hne : σ_m k ≠ i := fun e ↦ hk ((σ_m.symm_apply_eq).mpr e.symm).symm
      simp [P_m, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro l _ hl
    have hne : σ_n l ≠ j := fun e ↦ hl ((σ_n.symm_apply_eq).mpr e.symm).symm
    simp [P_n, hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- The multiset of values of `f : Fin k → ℝ` equals that of its descending sort. -/
theorem multiset_eq_sortDesc {k : ℕ} (f : Fin k → ℝ) :
    Finset.univ.val.map f = Finset.univ.val.map (f ∘ Tuple.sortDesc f) := by
  rw [← Multiset.map_map]
  congr 1
  exact (Multiset.map_univ_val_equiv (Tuple.sortDesc f)).symm

/-- Splitting `Finset.univ.val.map f` across a sum equivalence `α ⊕ β ≃ γ`. -/
theorem multiset_eq_of_sum_equiv {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (e : α ⊕ β ≃ γ) (f : γ → ℝ) :
    Finset.univ.val.map f =
      Finset.univ.val.map (fun a ↦ f (e (Sum.inl a))) +
        Finset.univ.val.map (fun b ↦ f (e (Sum.inr b))) := by
  classical
  rw [← Multiset.map_univ_val_equiv e, Multiset.map_map, ← Finset.univ_disjSum_univ,
    Finset.val_disjSum, Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  rfl

/-- Reindexing a block-diagonal matrix with `diagonal d₁` and `rectDiag d₂` equals `rectDiag s`. -/
theorem rectDiag_eq_reindex_fromBlocks {a m n : ℕ} (ham : a ≤ m) (han : a ≤ n)
    (hmin_eq : a + min (m - a) (n - a) = min m n)
    {s : Fin (min m n) → ℝ} {d₁ : Fin a → ℝ} {d₂ : Fin (min (m - a) (n - a)) → ℝ}
    (h₁ : ∀ i : Fin a,
      s ((finSumFinEquiv.trans (finCongr hmin_eq)) (Sum.inl i)) = d₁ i)
    (h₂ : ∀ j : Fin (min (m - a) (n - a)),
      s ((finSumFinEquiv.trans (finCongr hmin_eq)) (Sum.inr j)) = d₂ j) :
    rectDiag s =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ham)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le han)))
        (Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (rectDiag d₂)) := by
  let e_m := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ham))
  let e_n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le han))
  let e_min := finSumFinEquiv.trans (finCongr hmin_eq)
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, rectDiag_apply]
  rcases hi : e_m.symm i with i₁ | i₂ <;> rcases hj : e_n.symm j with j₁ | j₂
  · have hival : i.1 = i₁.1 := by have h := e_m.symm_apply_eq.mp hi; rw [h]; simp [e_m]
    have hjval : j.1 = j₁.1 := by have h := e_n.symm_apply_eq.mp hj; rw [h]; simp [e_n]
    rw [fromBlocks_apply₁₁, Matrix.diagonal_apply]
    by_cases hij : i₁ = j₁
    · have hij' : i.1 = j.1 := by rw [hival, hjval, hij]
      have heq_min : (⟨i.1, Nat.lt_min.2 ⟨i.2, hij' ▸ j.2⟩⟩ : Fin (min m n)) =
          e_min (Sum.inl i₁) := Fin.ext (by simp [e_min, hival])
      rw [dite_eq_left hij', ite_eq_left hij, heq_min, h₁, hij]
    · have hij' : i.1 ≠ j.1 := fun e ↦ hij (Fin.ext (hival.symm.trans (e.trans hjval)))
      rw [dite_eq_right hij', ite_eq_right hij]
  · have hival : i.1 = i₁.1 := by have h := e_m.symm_apply_eq.mp hi; rw [h]; simp [e_m]
    have hjval : j.1 = a + j₂.1 := by have h := e_n.symm_apply_eq.mp hj; rw [h]; simp [e_n]
    have hij' : i.1 ≠ j.1 := by omega
    rw [fromBlocks_apply₁₂, Matrix.zero_apply, dite_eq_right hij']
  · have hival : i.1 = a + i₂.1 := by have h := e_m.symm_apply_eq.mp hi; rw [h]; simp [e_m]
    have hjval : j.1 = j₁.1 := by have h := e_n.symm_apply_eq.mp hj; rw [h]; simp [e_n]
    have hij' : i.1 ≠ j.1 := by omega
    rw [fromBlocks_apply₂₁, Matrix.zero_apply, dite_eq_right hij']
  · have hival : i.1 = a + i₂.1 := by have h := e_m.symm_apply_eq.mp hi; rw [h]; simp [e_m]
    have hjval : j.1 = a + j₂.1 := by have h := e_n.symm_apply_eq.mp hj; rw [h]; simp [e_n]
    rw [fromBlocks_apply₂₂, rectDiag_apply]
    by_cases hij : i₂.1 = j₂.1
    · have hij' : i.1 = j.1 := by omega
      have hi₂min : i₂.1 < min (m - a) (n - a) := Nat.lt_min.2 ⟨i₂.2, hij ▸ j₂.2⟩
      have heq_min : (⟨i.1, Nat.lt_min.2 ⟨i.2, hij' ▸ j.2⟩⟩ : Fin (min m n)) =
          e_min (Sum.inr ⟨i₂.1, hi₂min⟩) := Fin.ext (by simp [e_min, hival])
      rw [dite_eq_left hij', dite_eq_left hij, heq_min, h₂]
    · have hij' : i.1 ≠ j.1 := by omega
      rw [dite_eq_right hij', dite_eq_right hij]

/-- Singular values multiset of a reindexed block-diagonal matrix with square top block. -/
theorem multiset_singularValues_blockDiag_square_top {a m n : ℕ} (ham : a ≤ m) (han : a ≤ n)
    (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin (m - a)) (Fin (n - a)) ℝ) :
    Finset.univ.val.map
        (fun i : Fin (min m n) ↦
          (toEuclideanLin
            (Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ham)))
              (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le han)))
              (Matrix.fromBlocks A 0 0 B))).singularValues i) =
      Finset.univ.val.map (fun i : Fin a ↦ (toEuclideanLin A).singularValues i) +
        Finset.univ.val.map
          (fun j : Fin (min (m - a) (n - a)) ↦ (toEuclideanLin B).singularValues j) := by
  let e_m := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ham))
  let e_n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le han))
  let M := Matrix.reindex e_m e_n (Matrix.fromBlocks A 0 0 B)
  change Finset.univ.val.map (fun i : Fin (min m n) ↦ (toEuclideanLin M).singularValues i) = _
  let F₁ := canonicalFullSVD A
  let F₂ := canonicalFullSVD B
  have hF₁ : F₁.IsFullSVD A := isFullSVD_canonicalFullSVD A
  have hF₂ : F₂.IsFullSVD B := isFullSVD_canonicalFullSVD B
  have hU₁ : F₁.Uᵀ * F₁.U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hF₁.1
  have hV₁ : F₁.Vᵀ * F₁.V = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hF₁.2.1
  have hU₂ : F₂.Uᵀ * F₂.U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hF₂.1
  have hV₂ : F₂.Vᵀ * F₂.V = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hF₂.2.1
  let U := (Matrix.fromBlocks F₁.U 0 0 F₂.U).submatrix e_m.symm e_m.symm
  let V := (Matrix.fromBlocks F₁.V 0 0 F₂.V).submatrix e_n.symm e_n.symm
  have hU : Uᵀ * U = 1 := block_orthogonal_submatrix (Nat.add_sub_of_le ham) hU₁ hU₂
  have hV : Vᵀ * V = 1 := block_orthogonal_submatrix (Nat.add_sub_of_le han) hV₁ hV₂
  have hA_eq : A = F₁.U * rectDiag F₁.s * F₁.Vᵀ := by
    rw [rectDiag_eq_sigmaMatrix F₁.U F₁.V F₁.s]; exact hF₁.2.2.2.2
  have hB_eq : B = F₂.U * rectDiag F₂.s * F₂.Vᵀ := by
    rw [rectDiag_eq_sigmaMatrix F₂.U F₂.V F₂.s]; exact hF₂.2.2.2.2
  have hmin_eq : a + min (m - a) (n - a) = min m n := by omega
  let e_min : Fin a ⊕ Fin (min (m - a) (n - a)) ≃ Fin (min m n) :=
    finSumFinEquiv.trans (finCongr hmin_eq)
  let d : Fin (min m n) → ℝ := fun k ↦
    Sum.elim (fun i : Fin a ↦ F₁.s (Fin.cast (min_self a).symm i)) F₂.s (e_min.symm k)
  have hd_nn : ∀ k, 0 ≤ d k := fun k ↦ by
    dsimp [d]; cases e_min.symm k with
    | inl i => exact hF₁.2.2.1 _
    | inr j => exact hF₂.2.2.1 _
  have hrect_blk : Matrix.reindex e_m e_n
      (Matrix.fromBlocks (rectDiag F₁.s) 0 0 (rectDiag F₂.s)) = rectDiag d := by
    rw [rectDiag_eq_diagonal F₁.s]
    exact (rectDiag_eq_reindex_fromBlocks ham han hmin_eq
      (fun i ↦ by simp [d, e_min]) (fun j ↦ by simp [d, e_min])).symm
  have hM_eq : M = U * rectDiag d * Vᵀ := by
    rw [← hrect_blk, reindex_fromBlocks_mul e_m e_n F₁.U F₂.U (rectDiag F₁.s) (rectDiag F₂.s)
      F₁.V F₂.V, ← hA_eq, ← hB_eq]
  let π := Tuple.sortDesc d
  obtain ⟨P_m, P_n, hPm, hPn, hrect_perm⟩ := perm_matrix_mul_rectDiag π d
  have hUP : (U * P_m)ᵀ * (U * P_m) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, hPm]
  have hVP : (V * P_n)ᵀ * (V * P_n) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul, hPn]
  have hM_svd : M = (U * P_m) * rectDiag (d ∘ π) * (V * P_n)ᵀ := by
    rw [hM_eq, hrect_perm, transpose_mul]
    simp only [Matrix.mul_assoc]
  have hs_M : ∀ i : Fin (min m n), (toEuclideanLin M).singularValues i = (d ∘ π) i :=
    singularValues_eq_of_rectDiag hUP hVP (fun i ↦ hd_nn (π i)) (Tuple.antitone_sortDesc d) hM_svd
  have hmap_M : Finset.univ.val.map (fun i : Fin (min m n) ↦ (toEuclideanLin M).singularValues i) =
      Finset.univ.val.map d := by
    rw [show (fun i : Fin (min m n) ↦ (toEuclideanLin M).singularValues i) = d ∘ π from
      funext hs_M]
    exact (multiset_eq_sortDesc d).symm
  rw [hmap_M, multiset_eq_of_sum_equiv e_min d]
  congr 1
  · refine Multiset.map_congr rfl fun i _ ↦ ?_
    simp only [d, Equiv.symm_apply_apply, Sum.elim_inl]
    exact hF₁.singularValues_eq _
  · refine Multiset.map_congr rfl fun j _ ↦ ?_
    simp only [d, Equiv.symm_apply_apply, Sum.elim_inr]
    exact hF₂.singularValues_eq _

/-- Tail bound comparing sorted values of a multiset sum against the second summand. -/
theorem sortDesc_sub_tail_le {a b : ℕ} {f₁ : Fin a → ℝ} {f₂ : Fin b → ℝ}
    (hf₂ : Antitone f₂)
    {s : Fin (a + b) → ℝ} (hs : Antitone s)
    (hmset : Finset.univ.val.map s = Finset.univ.val.map f₁ + Finset.univ.val.map f₂)
    (j : Fin b) : s ⟨a + j.1, by omega⟩ ≤ f₂ j := by
  by_contra hlt
  push Not at hlt
  have hcard_s : a + j.1 + 1 ≤ (Finset.univ.filter fun k : Fin (a + b) ↦ f₂ j < s k).card :=
    (Tuple.lt_card_gt_iff_apply_gt_of_antitone hs (j := ⟨a + j.1, by omega⟩) (a := f₂ j)).mpr hlt
  have hcard_mset : (Finset.univ.filter fun k : Fin (a + b) ↦ f₂ j < s k).card =
      ((Finset.univ.val.map s).filter (f₂ j < ·)).card := by
    rw [Finset.card_def, Finset.filter_val, Multiset.filter_map, Multiset.card_map]
    rfl
  have hcard_rhs : ((Finset.univ.val.map f₁ + Finset.univ.val.map f₂).filter (f₂ j < ·)).card ≤
      a + j.1 := by
    rw [Multiset.filter_add, Multiset.card_add]
    have h1 : ((Finset.univ.val.map f₁).filter (f₂ j < ·)).card ≤ a := by
      calc ((Finset.univ.val.map f₁).filter (f₂ j < ·)).card
          ≤ (Finset.univ.val.map f₁).card := Multiset.card_le_card (Multiset.filter_le _ _)
        _ = a := by simp
    have h2 : ((Finset.univ.val.map f₂).filter (f₂ j < ·)).card ≤ j.1 := by
      have hfilt_eq : (Finset.univ.filter fun l : Fin b ↦ f₂ j < f₂ l).card ≤ j.1 := by
        by_contra hnot
        have hjlt : j.1 < (Finset.univ.filter fun l : Fin b ↦ f₂ j < f₂ l).card := by omega
        exact lt_irrefl (f₂ j) ((Tuple.lt_card_gt_iff_apply_gt_of_antitone hf₂).mp hjlt)
      calc ((Finset.univ.val.map f₂).filter (f₂ j < ·)).card
          = (Finset.univ.filter fun l : Fin b ↦ f₂ j < f₂ l).card := by
              rw [Finset.card_def, Finset.filter_val, Multiset.filter_map, Multiset.card_map]
              rfl
        _ ≤ j.1 := hfilt_eq
    omega
  rw [hmset] at hcard_mset
  omega

/-- Two antitone tuples with identical value multisets are pointwise equal. -/
theorem antitone_eq_of_map_eq {k : ℕ} {f g : Fin k → ℝ}
    (hf : Antitone f) (hg : Antitone g)
    (hm : Finset.univ.val.map f = Finset.univ.val.map g) : f = g := by
  funext i
  have hcard : ∀ a : ℝ, (Finset.univ.filter fun j : Fin k ↦ a ≤ f j).card =
      (Finset.univ.filter fun j : Fin k ↦ a ≤ g j).card := fun a ↦ by
    have h1 (h : Fin k → ℝ) : (Finset.univ.filter fun j : Fin k ↦ a ≤ h j).card =
        ((Finset.univ.val.map h).filter (a ≤ ·)).card := by
      rw [Finset.card_def, Finset.filter_val, Multiset.filter_map, Multiset.card_map]
      rfl
    rw [h1 f, h1 g, hm]
  have hiff : ∀ a : ℝ, a ≤ f i ↔ a ≤ g i := fun a ↦ by
    rw [← Tuple.lt_card_ge_iff_apply_ge_of_antitone hf,
      ← Tuple.lt_card_ge_iff_apply_ge_of_antitone hg, hcard a]
  exact le_antisymm ((hiff (f i)).mp le_rfl) ((hiff (g i)).mpr le_rfl)


end Papers.arxiv_2605_12756
