module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zili Xu, "Arithmetic Nonexistence
   Conditions for Tight Spherical $5$-Designs", arXiv:2609.36725,
   https://arxiv.org/abs/2609.36725. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.36725/README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Linear-Algebraic and Modulo-3 Matrix Lemmas

This module formalizes Section 5.1 and Appendix A of Zili Xu,
*Arithmetic Nonexistence Conditions for Tight Spherical $5$-Designs* (`arXiv:2609.36725`,
CC0 1.0):

* `exists_det_eq_neg_one_pow_mul_sq` (Lemma 5.1 / Appendix A.1): determinant sign-square identity
  for an invertible symmetric `(2s - 1) × (2s - 1)` matrix over an arbitrary field `F` admitting
  `s` linearly independent vectors with constant pairing `1`.
* `exists_congruent_diagonal_three_coprime` (Lemma 5.2 / Appendix A.2): integral congruence
  diagonalization modulo units prime to `3` for nonsingular symmetric integer matrices.
* `rankModThree`, `rankModThree_eq_greatest_linearIndependent_cols`, `rankModThree_subRows_ge`,
  and `sub_padicValNat_det_le_rankModThree` (Lemma 5.3 / Appendix A.3): rank modulo `3` via
  maximal independent columns, row-deletion lower bound, and the `3`-adic valuation inequality
  `rank_{𝔽_3}(C) ≥ t - ν_3(det C)`.

All proofs use standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2609_36725

open Matrix

/-! ### Section 5.1 / Appendix A.1: Constant-Pairing Determinant -/

private lemma sign_sumComm_fin (m : ℕ) :
    Equiv.Perm.sign (Equiv.sumComm (Fin m) (Fin m)) = (-1 : ℤˣ) ^ m := by
  induction m with
  | zero =>
    have h : Equiv.sumComm (Fin 0) (Fin 0) = 1 := by
      ext x; rcases x with (i | i) <;> exact Fin.elim0 i
    simp [h]
  | succ m ih =>
    let e : (Fin (m + 1) ⊕ Fin (m + 1)) ≃ (Fin 1 ⊕ Fin 1) ⊕ (Fin m ⊕ Fin m) :=
      { toFun := fun x ↦ match x with
          | Sum.inl i => Fin.cases (Sum.inl (Sum.inl 0)) (fun j ↦ Sum.inr (Sum.inl j)) i
          | Sum.inr i => Fin.cases (Sum.inl (Sum.inr 0)) (fun j ↦ Sum.inr (Sum.inr j)) i
        invFun := fun y ↦ match y with
          | Sum.inl (Sum.inl _) => Sum.inl 0
          | Sum.inl (Sum.inr _) => Sum.inr 0
          | Sum.inr (Sum.inl j) => Sum.inl j.succ
          | Sum.inr (Sum.inr j) => Sum.inr j.succ
        left_inv := fun x ↦ by
          rcases x with (i | i) <;> refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
        right_inv := fun y ↦ by
          rcases y with ((i | i) | (j | j))
          · fin_cases i; rfl
          · fin_cases i; rfl
          · rfl
          · rfl }
    let σ₁ : Equiv.Perm ((Fin 1 ⊕ Fin 1) ⊕ (Fin m ⊕ Fin m)) :=
      (Equiv.sumComm (Fin 1) (Fin 1)).sumCongr (Equiv.sumComm (Fin m) (Fin m))
    have hconj : ∀ y, σ₁ y = e (Equiv.sumComm (Fin (m + 1)) (Fin (m + 1)) (e.symm y)) := by
      intro y
      rcases y with ((i | i) | (j | j))
      · fin_cases i; rfl
      · fin_cases i; rfl
      · rfl
      · rfl
    have heq : σ₁ = e.permCongr (Equiv.sumComm (Fin (m + 1)) (Fin (m + 1))) := by
      ext y; exact hconj y
    have hswap1 : Equiv.sumComm (Fin 1) (Fin 1) = Equiv.swap (Sum.inl 0) (Sum.inr 0) := by
      ext x; rcases x with (i | i) <;> fin_cases i <;> rfl
    have hne : (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) ≠ Sum.inr 0 := by decide
    have hsign :
        Equiv.Perm.sign σ₁ = Equiv.Perm.sign (Equiv.sumComm (Fin (m + 1)) (Fin (m + 1))) := by
      rw [heq, Equiv.Perm.sign_permCongr]
    rw [← hsign]
    simp only [σ₁, Equiv.Perm.sign_sumCongr, hswap1, Equiv.Perm.sign_swap hne, ih, pow_succ']

private lemma det_fromBlocks_zero₁₁_transpose {F : Type*} [CommRing F] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) F) :
    (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) F) A A.transpose B).det =
      (-1 : F) ^ m * A.det ^ 2 := by
  have hsub : (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) F) A A.transpose B).submatrix
      id (Equiv.sumComm (Fin m) (Fin m)) = Matrix.fromBlocks A 0 B A.transpose := by
    ext i j
    rcases i with (i | i) <;> rcases j with (j | j) <;> simp
  have hperm := Matrix.det_permute' (Equiv.sumComm (Fin m) (Fin m))
    (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) F) A A.transpose B)
  rw [hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose, sign_sumComm_fin] at hperm
  have hperm' : A.det * A.det =
      (-1 : F) ^ m * (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) F) A A.transpose B).det := by
    simpa using hperm
  have hsq : (-1 : F) ^ m * ((-1 : F) ^ m *
      (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) F) A A.transpose B).det) =
      (-1 : F) ^ m * (A.det * A.det) := congrArg ((-1 : F) ^ m * ·) hperm'.symm
  have hneg1 : (-1 : F) ^ m * (-1 : F) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination
    hsq - (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) F) A A.transpose B).det * hneg1

private lemma exists_linearIndependent_append {F : Type*} [Field F] {n s : ℕ}
    (v : Fin s → (Fin n → F)) (hv : LinearIndependent F v) :
    ∀ k : ℕ, s + k ≤ n →
      ∃ h : Fin k → (Fin n → F), LinearIndependent F (Fin.append v h)
  | 0, _ => ⟨Fin.elim0, by
      have : Fin.append v (Fin.elim0 : Fin 0 → (Fin n → F)) = v ∘ Fin.cast (Nat.add_zero s) := by
        ext i x
        rcases i with ⟨i, hi⟩
        have his : i < s := by omega
        change Fin.append v (Fin.elim0 : Fin 0 → (Fin n → F)) (Fin.castAdd 0 ⟨i, his⟩) x =
          v ⟨i, his⟩ x
        rw [Fin.append_left]
      rw [this]
      exact hv.comp _ (Fin.cast_injective _)⟩
  | k + 1, hk => by
    obtain ⟨h, hh⟩ := exists_linearIndependent_append v hv k (by omega)
    have hlt : s + k < Module.finrank F (Fin n → F) := by
      rw [Module.finrank_fin_fun]; omega
    obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hh hlt
    refine ⟨Fin.snoc h x, ?_⟩
    have happ : Fin.append v (Fin.snoc h x) =
        (Fin.snoc (Fin.append v h) x) ∘ Fin.cast (Nat.add_assoc s k 1).symm := by
      ext i
      rcases i with ⟨i, hi⟩
      by_cases his : i < s
      · have h1 : (⟨i, hi⟩ : Fin (s + (k + 1))) = Fin.castAdd (k + 1) ⟨i, his⟩ := rfl
        have h2 : (Fin.cast (Nat.add_assoc s k 1).symm ⟨i, hi⟩ : Fin (s + k + 1)) =
            Fin.castSucc (Fin.castAdd k ⟨i, his⟩) := rfl
        conv_lhs => rw [h1, Fin.append_left]
        conv_rhs => rw [Function.comp_apply, h2, Fin.snoc_castSucc, Fin.append_left]
      · by_cases hisk : i < s + k
        · have h1 : (⟨i, hi⟩ : Fin (s + (k + 1))) =
              Fin.natAdd s (Fin.castSucc ⟨i - s, by omega⟩) := by
            ext; simp; omega
          have h2 : (Fin.cast (Nat.add_assoc s k 1).symm ⟨i, hi⟩ : Fin (s + k + 1)) =
              Fin.castSucc (Fin.natAdd s ⟨i - s, by omega⟩) := by
            ext; simp; omega
          conv_lhs => rw [h1, Fin.append_right, Fin.snoc_castSucc]
          conv_rhs => rw [Function.comp_apply, h2, Fin.snoc_castSucc, Fin.append_right]
        · have hieq : i = s + k := by omega
          subst hieq
          have h1 : (⟨s + k, hi⟩ : Fin (s + (k + 1))) =
              Fin.natAdd s (Fin.last k) := by
            ext; simp [Fin.last]
          have h2 : (Fin.cast (Nat.add_assoc s k 1).symm ⟨s + k, hi⟩ : Fin (s + k + 1)) =
              Fin.last (s + k) := by
            ext; simp [Fin.last]
          conv_lhs => rw [h1, Fin.append_right, Fin.snoc_last]
          conv_rhs => rw [Function.comp_apply, h2, Fin.snoc_last]
    rw [happ]
    exact hx.comp _ (Fin.cast_injective _)

private lemma exists_det_eq_neg_one_pow_mul_sq_succ {F : Type*} [Field F] {m : ℕ}
    (D : Matrix (Fin (1 + (m + m))) (Fin (1 + (m + m))) F)
    (hDsymm : D.IsSymm) (hDdet : IsUnit D.det)
    (z : Fin (m + 1) → (Fin (1 + (m + m)) → F))
    (hzlin : LinearIndependent F z)
    (hzpair : ∀ i j : Fin (m + 1), dotProduct (z i) (D.mulVec (z j)) = 1) :
    ∃ a : F, a ≠ 0 ∧ D.det = (-1 : F) ^ m * a ^ 2 := by
  let pair : (Fin (1 + (m + m)) → F) → (Fin (1 + (m + m)) → F) → F :=
    fun x y ↦ dotProduct x (D.mulVec y)
  have pair_symm : ∀ x y, pair x y = pair y x := fun x y ↦ by
    calc x ⬝ᵥ (D *ᵥ y) = (x ᵥ* D) ⬝ᵥ y := dotProduct_mulVec x D y
      _ = (D.transpose *ᵥ x) ⬝ᵥ y := by rw [mulVec_transpose]
      _ = (D *ᵥ x) ⬝ᵥ y := by rw [hDsymm.eq]
      _ = y ⬝ᵥ (D *ᵥ x) := dotProduct_comm _ _
  have pair_sub_left : ∀ x y w, pair (x - y) w = pair x w - pair y w := fun x y w ↦ by
    simp [pair, sub_dotProduct]
  have pair_sub_right : ∀ x y w, pair x (y - w) = pair x y - pair x w := fun x y w ↦ by
    simp [pair, mulVec_sub, dotProduct_sub]
  have pair_smul_right : ∀ (c : F) x y, pair x (c • y) = c * pair x y := fun c x y ↦ by
    simp [pair, mulVec_smul, dotProduct_smul, smul_eq_mul]
  let z₀ : Fin (1 + (m + m)) → F := z 0
  let ℓ : Fin m → (Fin (1 + (m + m)) → F) := fun i ↦ z i.succ - z₀
  let v : Fin (m + 1) → (Fin (1 + (m + m)) → F) := Fin.cases z₀ ℓ
  have hvlin : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff] at hzlin ⊢
    intro c hc
    rw [Fin.sum_univ_succ] at hc
    let d : Fin (m + 1) → F := Fin.cases (c 0 - ∑ i : Fin m, c i.succ) (fun i ↦ c i.succ)
    have hdsum : ∑ k : Fin (m + 1), d k • z k = 0 := by
      rw [Fin.sum_univ_succ]
      ext r
      have hcr := congrFun hc r
      simp only [v, Fin.cases_zero, Fin.cases_succ, ℓ, z₀, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, Finset.sum_apply, smul_eq_mul] at hcr
      simp only [d, Fin.cases_zero, Fin.cases_succ, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul]
      have hsum_sub : ∑ i : Fin m, c i.succ * (z i.succ r - z 0 r) =
          (∑ i : Fin m, c i.succ * z i.succ r) - (∑ i : Fin m, c i.succ) * z 0 r := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [hsum_sub] at hcr
      linear_combination hcr
    have hd0 := hzlin d hdsum
    intro k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · have h0 := hd0 0
      simp only [d, Fin.cases_zero] at h0
      have hrest : ∀ i : Fin m, c i.succ = 0 := fun i ↦ hd0 i.succ
      simp only [hrest, Finset.sum_const_zero, sub_zero] at h0
      exact h0
    · exact hd0 i.succ
  obtain ⟨h₀, hh₀⟩ := exists_linearIndependent_append v hvlin m (by omega)
  let h : Fin m → (Fin (1 + (m + m)) → F) := fun j ↦ h₀ j - pair z₀ (h₀ j) • z₀
  have hp_z₀_z₀ : pair z₀ z₀ = 1 := hzpair 0 0
  have hp_z₀_ℓ : ∀ i : Fin m, pair z₀ (ℓ i) = 0 := fun i ↦ by
    dsimp [ℓ, z₀]
    rw [pair_sub_right]
    change dotProduct (z 0) (D.mulVec (z i.succ)) - dotProduct (z 0) (D.mulVec (z 0)) = 0
    rw [hzpair, hzpair, sub_self]
  have hp_ℓ_z₀ : ∀ i : Fin m, pair (ℓ i) z₀ = 0 := fun i ↦ by
    rw [pair_symm, hp_z₀_ℓ]
  have hp_ℓ_ℓ : ∀ i j : Fin m, pair (ℓ i) (ℓ j) = 0 := fun i j ↦ by
    dsimp [ℓ, z₀]
    rw [pair_sub_left, pair_sub_right, pair_sub_right]
    change (dotProduct (z i.succ) (D.mulVec (z j.succ)) -
      dotProduct (z i.succ) (D.mulVec (z 0))) -
      (dotProduct (z 0) (D.mulVec (z j.succ)) - dotProduct (z 0) (D.mulVec (z 0))) = 0
    simp only [hzpair, sub_self]
  have hp_z₀_h : ∀ j : Fin m, pair z₀ (h j) = 0 := fun j ↦ by
    simp only [h, pair_sub_right, pair_smul_right, hp_z₀_z₀, mul_one, sub_self]
  have hp_h_z₀ : ∀ j : Fin m, pair (h j) z₀ = 0 := fun j ↦ by
    rw [pair_symm, hp_z₀_h]
  have hhlin : LinearIndependent F (Fin.append v h) := by
    rw [Fintype.linearIndependent_iff] at hh₀ ⊢
    intro c hc
    let c₀ : F := c (Fin.castAdd m 0)
    let c₁ : Fin m → F := fun i ↦ c (Fin.castAdd m i.succ)
    let c₂ : Fin m → F := fun j ↦ c (Fin.natAdd (m + 1) j)
    let d : Fin ((m + 1) + m) → F :=
      Fin.append (Fin.cases (c₀ - ∑ j : Fin m, c₂ j * pair z₀ (h₀ j)) c₁) c₂
    have hdsum : ∑ k : Fin ((m + 1) + m), d k • Fin.append v h₀ k = 0 := by
      rw [Fin.sum_univ_add] at hc ⊢
      rw [Fin.sum_univ_succ] at hc ⊢
      simp only [Fin.append_left, Fin.append_right, d, Fin.cases_zero, Fin.cases_succ, v,
        c₀, c₁, c₂] at hc ⊢
      ext r
      have hcr := congrFun hc r
      simp only [h, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
        at hcr ⊢
      have hsum_sub : ∑ j : Fin m,
          c (Fin.natAdd (m + 1) j) * (h₀ j r - pair z₀ (h₀ j) * z₀ r) =
          (∑ j : Fin m, c (Fin.natAdd (m + 1) j) * h₀ j r) -
            (∑ j : Fin m, c (Fin.natAdd (m + 1) j) * pair z₀ (h₀ j)) * z₀ r := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
      rw [hsum_sub] at hcr
      linear_combination hcr
    have hd0 := hh₀ d hdsum
    intro k
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
    · refine Fin.cases ?_ (fun i ↦ ?_) a
      · have h0 := hd0 (Fin.castAdd m 0)
        simp only [d, Fin.append_left, Fin.cases_zero] at h0
        have hrest : ∀ j : Fin m, c₂ j = 0 := fun j ↦ by
          have hj := hd0 (Fin.natAdd (m + 1) j)
          simpa [d, Fin.append_right] using hj
        simp only [c₀, c₂, hrest, zero_mul, Finset.sum_const_zero, sub_zero] at h0
        exact h0
      · have hi := hd0 (Fin.castAdd m i.succ)
        simpa [d, Fin.append_left, Fin.cases_succ, c₁] using hi
    · have hb := hd0 (Fin.natAdd (m + 1) b)
      simpa [d, Fin.append_right, c₂] using hb
  let cols : Fin 1 ⊕ (Fin m ⊕ Fin m) → (Fin (1 + (m + m)) → F) := fun idx ↦ match idx with
    | Sum.inl _ => z₀
    | Sum.inr (Sum.inl i) => ℓ i
    | Sum.inr (Sum.inr j) => h j
  let eCols : Fin 1 ⊕ (Fin m ⊕ Fin m) ≃ Fin ((m + 1) + m) :=
    ((Equiv.sumAssoc (Fin 1) (Fin m) (Fin m)).symm.trans
      ((finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))).sumCongr (Equiv.refl (Fin m)))).trans
      finSumFinEquiv
  have hcols_eq : cols = (Fin.append v h) ∘ eCols := by
    ext idx r
    rcases idx with (i | (i | j))
    · have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      have hidx : eCols (Sum.inl 0) = Fin.castAdd m 0 := by
        ext; simp [eCols, finSumFinEquiv, Fin.addCases]
      rw [Function.comp_apply, hidx, Fin.append_left]
      rfl
    · have hidx : eCols (Sum.inr (Sum.inl i)) = Fin.castAdd m i.succ := by
        ext; simp [eCols, finSumFinEquiv, Fin.addCases]
      rw [Function.comp_apply, hidx, Fin.append_left]
      rfl
    · have hidx : eCols (Sum.inr (Sum.inr j)) = Fin.natAdd (m + 1) j := by
        ext; simp [eCols, finSumFinEquiv, Fin.addCases]
      rw [Function.comp_apply, hidx, Fin.append_right]
  have hcolslin : LinearIndependent F cols := by
    rw [hcols_eq]
    exact hhlin.comp eCols eCols.injective
  let eIdx : Fin (1 + (m + m)) ≃ Fin 1 ⊕ (Fin m ⊕ Fin m) :=
    (finCongr (by omega : 1 + (m + m) = (m + 1) + m)).trans eCols.symm
  let S : Matrix (Fin (1 + (m + m))) (Fin (1 + (m + m))) F :=
    Matrix.of fun r c ↦ cols (eIdx c) r
  have hSdet : S.det ≠ 0 := by
    have hSc : S.col = cols ∘ eIdx := by
      ext c r; simp [S, Matrix.col]
    have hScol : LinearIndependent F S.col := by
      rw [hSc]
      exact hcolslin.comp eIdx eIdx.injective
    exact ((Matrix.isUnit_iff_isUnit_det S).mp
      (Matrix.linearIndependent_col_iff_isUnit.mp hScol)).ne_zero
  let A : Matrix (Fin m) (Fin m) F := Matrix.of fun i j ↦ pair (ℓ i) (h j)
  let B : Matrix (Fin m) (Fin m) F := Matrix.of fun i j ↦ pair (h i) (h j)
  let M : Matrix (Fin 1 ⊕ (Fin m ⊕ Fin m)) (Fin 1 ⊕ (Fin m ⊕ Fin m)) F :=
    Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0 0
      (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) F) A A.transpose B)
  have hMsub : M.submatrix eIdx eIdx = S.transpose * D * S := by
    ext r c
    have hentry : (S.transpose * D * S) r c = pair (cols (eIdx r)) (cols (eIdx c)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, S, Matrix.of_apply, pair,
        dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hentry]
    simp only [Matrix.submatrix_apply]
    rcases eIdx r with (i₁ | (i₁ | j₁)) <;> rcases eIdx c with (i₂ | (i₂ | j₂))
    · fin_cases i₁; fin_cases i₂; simp [M, cols, hp_z₀_z₀]
    · fin_cases i₁; simp [M, cols, hp_z₀_ℓ]
    · fin_cases i₁; simp [M, cols, hp_z₀_h]
    · fin_cases i₂; simp [M, cols, hp_ℓ_z₀]
    · simp [M, cols, hp_ℓ_ℓ]
    · simp [M, cols, A]
    · fin_cases i₂; simp [M, cols, hp_h_z₀]
    · simp [M, cols, A, pair_symm]
    · simp [M, cols, B]
  have hMdet1 : (M.submatrix eIdx eIdx).det = M.det := Matrix.det_submatrix_equiv_self eIdx M
  have hMdet2 : (M.submatrix eIdx eIdx).det = S.det ^ 2 * D.det := by
    rw [hMsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hMdet3 : M.det = (-1 : F) ^ m * A.det ^ 2 := by
    simp only [M, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
      det_fromBlocks_zero₁₁_transpose]
  have hkey : S.det ^ 2 * D.det = (-1 : F) ^ m * A.det ^ 2 := by
    rw [← hMdet2, hMdet1, hMdet3]
  have hAdet : A.det ≠ 0 := by
    intro hA0
    have hlhs : S.det ^ 2 * D.det ≠ 0 := mul_ne_zero (pow_ne_zero 2 hSdet) hDdet.ne_zero
    rw [hkey, hA0] at hlhs
    simp at hlhs
  refine ⟨A.det / S.det, div_ne_zero hAdet hSdet, ?_⟩
  rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 2 hSdet)]
  linear_combination hkey

/-- **Lemma 5.1 (Appendix A.1)**: Let `s ≥ 2` and let `D` be an invertible symmetric matrix of
order `2s - 1` over an arbitrary field `F`. If there exist `s` linearly independent vectors
`z_0, ..., z_{s-1} ∈ F^{2s-1}` with `z_iᵀ D z_j = 1` for all `i, j`, then
`det D = (-1)^{s-1} a^2` for some nonzero `a ∈ F`. -/
theorem exists_det_eq_neg_one_pow_mul_sq {F : Type*} [Field F] {s : ℕ} (hs : 2 ≤ s)
    (D : Matrix (Fin (2 * s - 1)) (Fin (2 * s - 1)) F)
    (hDsymm : D.IsSymm) (hDdet : IsUnit D.det)
    (z : Fin s → (Fin (2 * s - 1) → F))
    (hzlin : LinearIndependent F z)
    (hzpair : ∀ i j : Fin s, dotProduct (z i) (D.mulVec (z j)) = 1) :
    ∃ a : F, a ≠ 0 ∧ D.det = (-1 : F) ^ (s - 1) * a ^ 2 := by
  let m := s - 1
  have hm : 1 ≤ m := by omega
  have hs1 : s = m + 1 := by omega
  have hdim : 2 * s - 1 = 1 + (m + m) := by omega
  let eS : Fin (m + 1) ≃ Fin s := finCongr hs1.symm
  let eD : Fin (1 + (m + m)) ≃ Fin (2 * s - 1) := finCongr hdim.symm
  let D' : Matrix (Fin (1 + (m + m))) (Fin (1 + (m + m))) F := D.submatrix eD eD
  have hD'symm : D'.IsSymm := by
    ext i j; exact congrFun (congrFun hDsymm.eq (eD i)) (eD j)
  have hD'det : IsUnit D'.det := by
    have heq : D'.det = D.det := Matrix.det_submatrix_equiv_self eD D
    rwa [heq]
  let z' : Fin (m + 1) → (Fin (1 + (m + m)) → F) := fun i r ↦ z (eS i) (eD r)
  have hz'lin : LinearIndependent F z' := by
    let eFun : (Fin (2 * s - 1) → F) ≃ₗ[F] (Fin (1 + (m + m)) → F) :=
      LinearEquiv.funCongrLeft F F eD
    have hcomp : z' = eFun ∘ (z ∘ eS) := rfl
    rw [hcomp]
    exact (eFun.linearIndependent_iff (LinearEquiv.ker eFun)).mpr (hzlin.comp eS eS.injective)
  have hz'pair : ∀ i j : Fin (m + 1), dotProduct (z' i) (D'.mulVec (z' j)) = 1 := by
    intro i j
    have hdot : dotProduct (z' i) (D'.mulVec (z' j)) =
        dotProduct (z (eS i)) (D.mulVec (z (eS j))) := by
      simp only [dotProduct, Matrix.mulVec, z', D', Matrix.submatrix_apply, Finset.mul_sum]
      rw [← eD.sum_comp]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← eD.sum_comp]
    rw [hdot, hzpair]
  obtain ⟨a, ha0, haeq⟩ :=
    exists_det_eq_neg_one_pow_mul_sq_succ D' hD'symm hD'det z' hz'lin hz'pair
  have hdet_eq : D'.det = D.det := Matrix.det_submatrix_equiv_self eD D
  exact ⟨a, ha0, hdet_eq ▸ haeq⟩

/-! ### Section 5.2 / Appendix A.2: Rational Diagonalization Modulo 3 -/

private lemma not_three_dvd_of_det_eq_one_or_neg_one {d : ℤ} (hd : d = 1 ∨ d = -1) :
    ¬ (3 : ℤ) ∣ d := by
  rcases hd with rfl | rfl <;> norm_num

private lemma swap0Matrix_det {n : ℕ} (i : Fin (n + 1)) :
    ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).submatrix id (Equiv.swap 0 i)).det = 1 ∨
      ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).submatrix id (Equiv.swap 0 i)).det = -1 := by
  rw [Matrix.det_permute', Matrix.det_one, mul_one]
  by_cases h : (0 : Fin (n + 1)) = i
  · subst h; simp
  · rw [Equiv.Perm.sign_swap h]; right; rfl

private lemma swap0Matrix_congr_zero_zero {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (i : Fin (n + 1)) :
    (((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).submatrix id (Equiv.swap 0 i)).transpose *
      M * ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).submatrix id (Equiv.swap 0 i))) 0 0 =
      M i i := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, Equiv.swap_apply_left]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma exists_unimodular_not_dvd_succ {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hBsymm : B.IsSymm) (e : ℕ)
    (hmin : ∃ i j : Fin (n + 1), ¬ ((3 : ℤ) ^ (e + 1) ∣ B i j)) :
    ∃ P₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
      (P₀.det = 1 ∨ P₀.det = -1) ∧
      ¬ ((3 : ℤ) ^ (e + 1) ∣ (P₀.transpose * B * P₀) 0 0) := by
  by_cases hdiag : ∃ k : Fin (n + 1), ¬ ((3 : ℤ) ^ (e + 1) ∣ B k k)
  · obtain ⟨k, hk⟩ := hdiag
    let P₀ := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).submatrix id (Equiv.swap 0 k)
    exact ⟨P₀, swap0Matrix_det k, by rw [swap0Matrix_congr_zero_zero]; exact hk⟩
  · push Not at hdiag
    obtain ⟨i, j, hij_dvd⟩ := hmin
    have hij : i ≠ j := by
      intro h; subst h; exact hij_dvd (hdiag i)
    let Q₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := 1 + Matrix.single j i 1
    have hQ₁det : Q₁.det = 1 := by
      have htrans : Q₁ = Matrix.transvection j i 1 := by
        ext r c
        simp only [Q₁, Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.transvection]
      rw [htrans, Matrix.det_transvection_of_ne j i hij.symm 1]
    have hQ₁entry : (Q₁.transpose * B * Q₁) i i = B i i + 2 * B i j + B j j := by
      have hcol : ∀ r : Fin (n + 1),
          Q₁ r i = (if r = i then 1 else 0) + (if r = j then 1 else 0) := by
        intro r
        simp only [Q₁, Matrix.add_apply, Matrix.one_apply, Matrix.single]
        by_cases hri : r = i <;> by_cases hrj : r = j
        · exfalso; exact hij (hri.symm.trans hrj)
        · subst hri; simp [hrj, hij.symm]
        · subst hrj; simp
        · simp [hri, hrj, Ne.symm hrj]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hcol]
      simp only [add_mul, mul_add, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsym : B j i = B i j := by
        have := congrFun (congrFun hBsymm.eq i) j
        simpa using this
      rw [hsym]
      ring
    have hnotdvd : ¬ ((3 : ℤ) ^ (e + 1) ∣ (Q₁.transpose * B * Q₁) i i) := by
      rw [hQ₁entry]
      intro hdvd
      have hd1 : (3 : ℤ) ^ (e + 1) ∣ B i i + 2 * B i j := by
        have := dvd_sub hdvd (hdiag j)
        simpa [add_sub_cancel_right] using this
      have hd2 : (3 : ℤ) ^ (e + 1) ∣ 2 * B i j := by
        have := dvd_sub hd1 (hdiag i)
        simpa [add_sub_cancel_left] using this
      have hcop : IsCoprime ((3 : ℤ) ^ (e + 1)) 2 :=
        (by decide : IsCoprime (3 : ℤ) 2).pow_left
      exact hij_dvd (hcop.dvd_of_dvd_mul_left hd2)
    let Q₂ := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).submatrix id (Equiv.swap 0 i)
    refine ⟨Q₁ * Q₂, ?_, ?_⟩
    · rw [Matrix.det_mul, hQ₁det, one_mul]
      exact swap0Matrix_det i
    · have hassoc : ((Q₁ * Q₂).transpose * B * (Q₁ * Q₂)) 0 0 =
          (Q₂.transpose * (Q₁.transpose * B * Q₁) * Q₂) 0 0 := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hassoc, swap0Matrix_congr_zero_zero]
      exact hnotdvd

private def liftBlockMatrix {n : ℕ} (a₀ : ℤ) (r₀ : Fin n → ℤ) (c₀ : Fin n → ℤ)
    (D : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases a₀ r₀ j) (fun i' ↦ Fin.cases (c₀ i') (fun j' ↦ D i' j') j) i

@[simp]
private lemma liftBlockMatrix_zero_zero {n : ℕ} (a₀ : ℤ) (r₀ c₀ : Fin n → ℤ)
    (D : Matrix (Fin n) (Fin n) ℤ) :
    liftBlockMatrix a₀ r₀ c₀ D 0 0 = a₀ := rfl

@[simp]
private lemma liftBlockMatrix_zero_succ {n : ℕ} (a₀ : ℤ) (r₀ c₀ : Fin n → ℤ)
    (D : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    liftBlockMatrix a₀ r₀ c₀ D 0 j.succ = r₀ j := rfl

@[simp]
private lemma liftBlockMatrix_succ_zero {n : ℕ} (a₀ : ℤ) (r₀ c₀ : Fin n → ℤ)
    (D : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    liftBlockMatrix a₀ r₀ c₀ D i.succ 0 = c₀ i := rfl

@[simp]
private lemma liftBlockMatrix_succ_succ {n : ℕ} (a₀ : ℤ) (r₀ c₀ : Fin n → ℤ)
    (D : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    liftBlockMatrix a₀ r₀ c₀ D i.succ j.succ = D i j := rfl

private lemma liftBlockMatrix_det_of_col_zero {n : ℕ} (a₀ : ℤ) (r₀ : Fin n → ℤ)
    (D : Matrix (Fin n) (Fin n) ℤ) :
    (liftBlockMatrix a₀ r₀ 0 D).det = a₀ * D.det := by
  let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
    { toFun := fun x ↦ match x with | Sum.inl _ => 0 | Sum.inr i => i.succ
      invFun := Fin.cases (Sum.inl 0) Sum.inr
      left_inv := fun x ↦ by rcases x with (i | i) <;> [fin_cases i; skip] <;> rfl
      right_inv := fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k }
  have hsub : (liftBlockMatrix a₀ r₀ 0 D).submatrix e e =
      Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ a₀) (Matrix.of fun _ j ↦ r₀ j) 0 D := by
    ext x y
    rcases x with (i | i) <;> rcases y with (j | j)
    · fin_cases i; fin_cases j; simp [e]
    · fin_cases i; simp [e]
    · fin_cases j; simp [e]
    · simp [e]
  rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_unique]
  simp

private def shearMat {n : ℕ} (u₀ : ℤ) (t : Fin n → ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  liftBlockMatrix 1 (fun j ↦ -t j) 0 (u₀ • (1 : Matrix (Fin n) (Fin n) ℤ))

private lemma shearMat_det {n : ℕ} (u₀ : ℤ) (t : Fin n → ℤ) :
    (shearMat u₀ t).det = u₀ ^ n := by
  simp only [shearMat, liftBlockMatrix_det_of_col_zero, Matrix.det_smul, Matrix.det_one,
    Fintype.card_fin, mul_one, one_mul]

private lemma shearMat_congr_zero_zero {n : ℕ} (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (u₀ : ℤ) (t : Fin n → ℤ) :
    ((shearMat u₀ t).transpose * C * shearMat u₀ t) 0 0 = C 0 0 := by
  simp [shearMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]

private lemma shearMat_congr_zero_succ {n : ℕ} (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (a u₀ : ℤ) (t : Fin n → ℤ) (h00 : C 0 0 = a * u₀)
    (h0j : ∀ j : Fin n, C 0 j.succ = a * t j) (j : Fin n) :
    ((shearMat u₀ t).transpose * C * shearMat u₀ t) 0 j.succ = 0 := by
  simp only [shearMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
    liftBlockMatrix_zero_zero, liftBlockMatrix_zero_succ, liftBlockMatrix_succ_zero,
    liftBlockMatrix_succ_succ, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, one_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h00, h0j]
  ring

private lemma shearMat_congr_succ_zero {n : ℕ} (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (a u₀ : ℤ) (t : Fin n → ℤ) (h00 : C 0 0 = a * u₀)
    (hi0 : ∀ i : Fin n, C i.succ 0 = a * t i) (i : Fin n) :
    ((shearMat u₀ t).transpose * C * shearMat u₀ t) i.succ 0 = 0 := by
  simp only [shearMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
    liftBlockMatrix_zero_zero, liftBlockMatrix_zero_succ, liftBlockMatrix_succ_zero,
    liftBlockMatrix_succ_succ, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, h00, hi0]
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro x _ hx; simp [hx]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma liftDiag_congr {n : ℕ} (m₀ : ℤ) (D P₁ : Matrix (Fin n) (Fin n) ℤ) :
    (liftBlockMatrix 1 0 0 P₁).transpose * (liftBlockMatrix m₀ 0 0 D) * liftBlockMatrix 1 0 0 P₁ =
      liftBlockMatrix m₀ 0 0 (P₁.transpose * D * P₁) := by
  ext r c
  refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c
  · simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
  · simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
  · simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
  · simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]

private lemma liftDiag_eq_diagonal {n : ℕ} (e : ℕ) (u₀ : ℤ) (a₁ : Fin n → ℕ) (u₁ : Fin n → ℤ) :
    liftBlockMatrix ((3 : ℤ) ^ e * u₀) 0 0 (Matrix.diagonal fun j ↦ (3 : ℤ) ^ a₁ j * u₁ j) =
      Matrix.diagonal fun j : Fin (n + 1) ↦
        (3 : ℤ) ^ Fin.cons (α := fun _ ↦ ℕ) e a₁ j * Fin.cons (α := fun _ ↦ ℤ) u₀ u₁ j := by
  ext r c
  refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c <;>
    simp [Matrix.diagonal, eq_comm]

/-- **Lemma 5.2 (Appendix A.2)**: For every nonsingular symmetric integral matrix
`B ∈ ℤ^{n × n}`, there exist an integral matrix `P ∈ ℤ^{n × n}` with `3 ∤ det P`, exponents
`a_j ∈ ℕ`, and integers `u_j` not divisible by `3` such that
`Pᵀ B P = diag(3^{a_0} u_0, ..., 3^{a_{n-1}} u_{n-1})`. -/
theorem exists_congruent_diagonal_three_coprime :
    ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ), B.IsSymm → B.det ≠ 0 →
      ∃ (P : Matrix (Fin n) (Fin n) ℤ) (a : Fin n → ℕ) (u : Fin n → ℤ),
        ¬ (3 : ℤ) ∣ P.det ∧ (∀ j, ¬ (3 : ℤ) ∣ u j) ∧
        P.transpose * B * P = Matrix.diagonal (fun j ↦ (3 : ℤ) ^ a j * u j)
  | 0, B, _, _ => ⟨1, Fin.elim0, Fin.elim0, by norm_num, fun j ↦ Fin.elim0 j, by
      ext i; exact Fin.elim0 i⟩
  | n + 1, B, hBsymm, hBdet => by
    have hp3_fact : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hBne : ∃ i j : Fin (n + 1), B i j ≠ 0 := by
      by_contra hall
      push Not at hall
      have hB0 : B = 0 := Matrix.ext hall
      rw [hB0, Matrix.det_zero] at hBdet
      exact hBdet rfl
    let S : Finset (Fin (n + 1) × Fin (n + 1)) := Finset.univ.filter (fun p ↦ B p.1 p.2 ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨i, j, hij⟩ := hBne
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
    let vals : Finset ℕ := S.image (fun p ↦ padicValInt 3 (B p.1 p.2))
    let e : ℕ := vals.min' (hSne.image _)
    have he_dvd : ∀ i j : Fin (n + 1), (3 : ℤ) ^ e ∣ B i j := by
      intro i j
      by_cases hij : B i j = 0
      · simp [hij]
      · change ((3 : ℕ) : ℤ) ^ e ∣ B i j
        rw [padicValInt_dvd_iff]
        right
        exact Finset.min'_le _ _ (Finset.mem_image.mpr
          ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩)
    have he_min : ∃ i j : Fin (n + 1), ¬ ((3 : ℤ) ^ (e + 1) ∣ B i j) := by
      have hmem := Finset.min'_mem vals (hSne.image _)
      obtain ⟨⟨i, j⟩, hpS, hpval⟩ := Finset.mem_image.mp hmem
      dsimp only [e] at hpval ⊢
      have hij : B i j ≠ 0 := (Finset.mem_filter.mp hpS).2
      refine ⟨i, j, ?_⟩
      change ¬ (((3 : ℕ) : ℤ) ^ (e + 1) ∣ B i j)
      rw [padicValInt_dvd_iff]
      push Not
      exact ⟨hij, by omega⟩
    obtain ⟨P₀, hP₀det, hC00_not_dvd⟩ := exists_unimodular_not_dvd_succ B hBsymm e he_min
    let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := P₀.transpose * B * P₀
    have hCsymm : C.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hBsymm.eq, ← Matrix.mul_assoc]
    have hCdvd : ∀ r c : Fin (n + 1), (3 : ℤ) ^ e ∣ C r c := by
      intro r c
      simp only [C, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.dvd_sum fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.dvd_sum fun l _ ↦ ?_
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (he_dvd l k) _) _
    let u₀ : ℤ := C 0 0 / (3 : ℤ) ^ e
    let t : Fin n → ℤ := fun j ↦ C 0 j.succ / (3 : ℤ) ^ e
    have hC00 : C 0 0 = (3 : ℤ) ^ e * u₀ := (Int.mul_ediv_cancel' (hCdvd 0 0)).symm
    have hC0j : ∀ j : Fin n, C 0 j.succ = (3 : ℤ) ^ e * t j := fun j ↦
      (Int.mul_ediv_cancel' (hCdvd 0 j.succ)).symm
    have hCi0 : ∀ i : Fin n, C i.succ 0 = (3 : ℤ) ^ e * t i := fun i ↦ by
      have hsym : C i.succ 0 = C 0 i.succ := by
        have := congrFun (congrFun hCsymm.eq 0) i.succ
        simpa using this
      rw [hsym, hC0j]
    have hu₀_not_dvd : ¬ ((3 : ℤ) ∣ u₀) := by
      intro hd
      apply hC00_not_dvd
      change (3 : ℤ) ^ (e + 1) ∣ C 0 0
      rw [hC00, pow_succ]
      exact mul_dvd_mul_left ((3 : ℤ) ^ e) hd
    have hu₀_ne : u₀ ≠ 0 := by
      intro h; apply hu₀_not_dvd; simp [h]
    let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := shearMat u₀ t
    have hHdet : H.det = u₀ ^ n := shearMat_det u₀ t
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := H.transpose * C * H
    have hMsymm : M.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hCsymm.eq, ← Matrix.mul_assoc]
    have hM00 : M 0 0 = (3 : ℤ) ^ e * u₀ :=
      (shearMat_congr_zero_zero C u₀ t).trans hC00
    have hM0j : ∀ j : Fin n, M 0 j.succ = 0 :=
      shearMat_congr_zero_succ C ((3 : ℤ) ^ e) u₀ t hC00 hC0j
    have hMi0 : ∀ i : Fin n, M i.succ 0 = 0 :=
      shearMat_congr_succ_zero C ((3 : ℤ) ^ e) u₀ t hC00 hCi0
    let D : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ M i.succ j.succ
    have hDsymm : D.IsSymm := by
      ext i j
      have := congrFun (congrFun hMsymm.eq i.succ) j.succ
      simpa [D] using this
    have hM_block : M = liftBlockMatrix ((3 : ℤ) ^ e * u₀) 0 0 D := by
      ext r c
      refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c
      · simp [hM00]
      · simp [hM0j]
      · simp [hMi0]
      · simp [D]
    have hMdet_block : M.det = ((3 : ℤ) ^ e * u₀) * D.det := by
      rw [hM_block, liftBlockMatrix_det_of_col_zero]
    have hMdet_prod : M.det = H.det * (P₀.det * B.det * P₀.det) * H.det := by
      simp [M, C, Matrix.det_mul, Matrix.det_transpose]
    have hDdet : D.det ≠ 0 := by
      intro hD0
      rw [hD0, mul_zero] at hMdet_block
      have hP₀ne : P₀.det ≠ 0 := by
        rcases hP₀det with h | h <;> simp [h]
      have hHne : H.det ≠ 0 := by rw [hHdet]; exact pow_ne_zero n hu₀_ne
      rw [hMdet_block] at hMdet_prod
      exact absurd hMdet_prod.symm
        (mul_ne_zero (mul_ne_zero hHne (mul_ne_zero (mul_ne_zero hP₀ne hBdet) hP₀ne)) hHne)
    obtain ⟨P₁, a₁, u₁, hP₁det, hu₁, hP₁diag⟩ :=
      exists_congruent_diagonal_three_coprime D hDsymm hDdet
    let blkP₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := liftBlockMatrix 1 0 0 P₁
    have hblkP₁det : blkP₁.det = P₁.det := by
      rw [liftBlockMatrix_det_of_col_zero, one_mul]
    refine ⟨P₀ * H * blkP₁, Fin.cons e a₁, Fin.cons u₀ u₁, ?_, ?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul, hHdet, hblkP₁det]
      have hp3 : Prime (3 : ℤ) := Int.prime_three
      intro hd
      rcases hp3.dvd_or_dvd hd with hd1 | hd2
      · rcases hp3.dvd_or_dvd hd1 with hdP₀ | hdu
        · exact not_three_dvd_of_det_eq_one_or_neg_one hP₀det hdP₀
        · exact hu₀_not_dvd (hp3.dvd_of_dvd_pow hdu)
      · exact hP₁det hd2
    · intro j
      exact Fin.cases hu₀_not_dvd hu₁ j
    · have hcongr : (P₀ * H * blkP₁).transpose * B * (P₀ * H * blkP₁) =
          blkP₁.transpose * M * blkP₁ := by
        simp [M, C, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hcongr, hM_block, liftDiag_congr, hP₁diag, liftDiag_eq_diagonal]

/-! ### Section 5.3 / Appendix A.3: Rank Modulo 3 and 3-Adic Valuation of Determinants -/

/-- The rank over `𝔽_3 = ℤ/3ℤ` of an integral matrix `C`, defined as the matrix rank of its
entrywise reduction modulo `3`. -/
noncomputable def rankModThree {t r : ℕ} (C : Matrix (Fin t) (Fin r) ℤ) : ℕ :=
  (C.map (Int.cast : ℤ → ZMod 3)).rank

@[simp]
theorem rankModThree_def {t r : ℕ} (C : Matrix (Fin t) (Fin r) ℤ) :
    rankModThree C = (C.map (Int.cast : ℤ → ZMod 3)).rank := rfl

private lemma rank_eq_finrank_span_cols {t r : ℕ} (M : Matrix (Fin t) (Fin r) (ZMod 3)) :
    M.rank = Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range M.col)) := by
  rw [Matrix.rank, ← Matrix.range_mulVecLin]

/-- **Equations (5.3)–(5.4) / Appendix A.3**: `rankModThree C` is the largest integer `ρ` for
which there exist `ρ` distinct columns of `C` that are linearly independent modulo `3`. -/
theorem rankModThree_eq_greatest_linearIndependent_cols {t r : ℕ}
    (C : Matrix (Fin t) (Fin r) ℤ) :
    IsGreatest
      {ρ : ℕ | ∃ j : Fin ρ ↪ Fin r,
        LinearIndependent (ZMod 3) (fun i ↦ (C.map (Int.cast : ℤ → ZMod 3)).col (j i))}
      (rankModThree C) := by
  classical
  have hp3_fact : Fact (Nat.Prime 3) := ⟨by decide⟩
  let M : Matrix (Fin t) (Fin r) (ZMod 3) := C.map (Int.cast : ℤ → ZMod 3)
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hbsub, hspan, hlin⟩ := exists_linearIndependent (K := ZMod 3) (Set.range M.col)
    have hcard : Fintype.card b = rankModThree C := by
      rw [rankModThree_def, rank_eq_finrank_span_cols]
      change Fintype.card b = Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range M.col))
      rw [← hspan, finrank_span_set_eq_card hlin, Set.toFinset_card]
    let e : Fin (rankModThree C) ≃ b := (Fintype.equivFinOfCardEq hcard).symm
    let pickCol : b → Fin r := fun x ↦ Classical.choose (hbsub x.2)
    have hpick_spec : ∀ x : b, M.col (pickCol x) = x.1 := fun x ↦
      Classical.choose_spec (hbsub x.2)
    have hpick_inj : Function.Injective pickCol := by
      intro x y hxy
      apply Subtype.ext
      rw [← hpick_spec x, ← hpick_spec y, hxy]
    refine ⟨⟨pickCol ∘ e, hpick_inj.comp e.injective⟩, ?_⟩
    change LinearIndependent (ZMod 3) (fun i ↦ M.col ((pickCol ∘ e) i))
    have hcols_eq : (fun i ↦ M.col ((pickCol ∘ e) i)) = ((↑) : b → Fin t → ZMod 3) ∘ e := by
      ext i; exact congrFun (hpick_spec (e i)) _
    rw [hcols_eq]
    exact hlin.comp e e.injective
  · rintro ρ ⟨j, hlin⟩
    rw [rankModThree_def, rank_eq_finrank_span_cols]
    have hle : Submodule.span (ZMod 3) (Set.range (fun i ↦ M.col (j i))) ≤
        Submodule.span (ZMod 3) (Set.range M.col) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨j i, rfl⟩
    have hfin := Submodule.finrank_mono hle
    rwa [finrank_span_eq_card hlin, Fintype.card_fin] at hfin

/-- **Equation (5.9)**: Deleting `k` rows from an `(m + k) × r` integer matrix decreases its
rank modulo `3` by at most `k`. -/
theorem rankModThree_subRows_ge {m k r : ℕ} (C : Matrix (Fin (m + k)) (Fin r) ℤ) :
    rankModThree C ≤ rankModThree (C.submatrix (Fin.castAdd k) id) + k := by
  have hp3_fact : Fact (Nat.Prime 3) := ⟨by decide⟩
  let M : Matrix (Fin (m + k)) (Fin r) (ZMod 3) := C.map (Int.cast : ℤ → ZMod 3)
  let R : Matrix (Fin m) (Fin r) (ZMod 3) :=
    (C.submatrix (Fin.castAdd k) id).map (Int.cast : ℤ → ZMod 3)
  let res : (Fin (m + k) → ZMod 3) →ₗ[ZMod 3] (Fin m → ZMod 3) :=
    { toFun := fun v i ↦ v (Fin.castAdd k i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ext : (Fin k → ZMod 3) →ₗ[ZMod 3] (Fin (m + k) → ZMod 3) :=
    { toFun := fun w ↦ Fin.addCases (fun _ ↦ 0) w
      map_add' := fun u v ↦ by
        ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp
      map_smul' := fun c u ↦ by
        ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp }
  have hker_le : LinearMap.ker res ≤ LinearMap.range ext := by
    intro v hv
    refine ⟨fun b ↦ v (Fin.natAdd m b), ?_⟩
    ext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · have ha : v (Fin.castAdd k a) = 0 := congrFun hv a
      simp [ext, ha]
    · simp [ext]
  have hker_rank : Module.finrank (ZMod 3) (LinearMap.ker res) ≤ k := by
    calc Module.finrank (ZMod 3) (LinearMap.ker res)
      _ ≤ Module.finrank (ZMod 3) (LinearMap.range ext) := Submodule.finrank_mono hker_le
      _ ≤ Module.finrank (ZMod 3) (Fin k → ZMod 3) := LinearMap.finrank_range_le ext
      _ = k := Module.finrank_fin_fun (ZMod 3)
  let W : Submodule (ZMod 3) (Fin (m + k) → ZMod 3) := LinearMap.range M.mulVecLin
  have hrk := LinearMap.finrank_range_add_finrank_ker (res.domRestrict W)
  have hrange_eq : LinearMap.range (res.domRestrict W) = LinearMap.range R.mulVecLin := by
    ext w
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, W, mulVecLin_apply]
    constructor
    · rintro ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨M.mulVec x, ⟨x, rfl⟩⟩, rfl⟩
  have hker_dom : Module.finrank (ZMod 3) (LinearMap.ker (res.domRestrict W)) ≤
      Module.finrank (ZMod 3) (LinearMap.ker res) := by
    let incl : LinearMap.ker (res.domRestrict W) →ₗ[ZMod 3] LinearMap.ker res :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := incl) fun x y hxy ↦ ?_
    change (⟨x.1.1, x.2⟩ : LinearMap.ker res) = ⟨y.1.1, y.2⟩ at hxy
    have hval : x.1.1 = y.1.1 := Subtype.mk.inj hxy
    exact Subtype.ext (Subtype.ext hval)
  have hMrank : rankModThree C = Module.finrank (ZMod 3) W := rfl
  have hRrank : rankModThree (C.submatrix (Fin.castAdd k) id) =
      Module.finrank (ZMod 3) (LinearMap.range R.mulVecLin) := rfl
  rw [hMrank, hRrank, ← hrange_eq]
  omega

/-- **Lemma 5.3 (Appendix A.3)**: If `C` is a nonsingular `t × t` integral matrix, then
`t - ν_3(det C) ≤ rank_{𝔽_3}(C)`. -/
theorem sub_padicValNat_det_le_rankModThree {t : ℕ}
    (C : Matrix (Fin t) (Fin t) ℤ) (hCdet : C.det ≠ 0) :
    t - padicValNat 3 C.det.natAbs ≤ rankModThree C := by
  have hp3_fact : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨j, hlin⟩ := (rankModThree_eq_greatest_linearIndependent_cols C).1
  have hρt : rankModThree C ≤ t := by
    have := Fintype.card_le_of_injective j j.injective
    simpa only [Fintype.card_fin] using this
  let M : Matrix (Fin t) (Fin t) (ZMod 3) := C.map (Int.cast : ℤ → ZMod 3)
  have hspan_eq :
      Submodule.span (ZMod 3) (Set.range (fun i : Fin (rankModThree C) ↦ M.col (j i))) =
        Submodule.span (ZMod 3) (Set.range M.col) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨j i, rfl⟩
    · rw [finrank_span_eq_card hlin, Fintype.card_fin, ← rank_eq_finrank_span_cols]
      rfl
  let S : Finset (Fin t) := Finset.univ.image j
  have hScard : S.card = rankModThree C := by
    rw [Finset.card_image_of_injective _ j.injective, Finset.card_fin]
  have hcompl_card : Fintype.card {x : Fin t // x ∉ S} = t - rankModThree C := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
  let eCompl : Fin (t - rankModThree C) ≃ {x : Fin t // x ∉ S} :=
    (Fintype.equivFinOfCardEq hcompl_card).symm
  let eSum : Fin (rankModThree C) ⊕ Fin (t - rankModThree C) ≃ Fin t :=
    { toFun := fun x ↦ match x with | Sum.inl i => j i | Sum.inr k => (eCompl k).1
      invFun := fun x ↦
        if hx : x ∈ S then
          Sum.inl (Classical.choose (Finset.mem_image.mp hx))
        else
          Sum.inr (eCompl.symm ⟨x, hx⟩)
      left_inv := fun x ↦ by
        rcases x with (i | k)
        · have hmem : j i ∈ S := Finset.mem_image_of_mem j (Finset.mem_univ i)
          simp only [hmem, ↓reduceDIte]
          exact congrArg Sum.inl (j.injective (Classical.choose_spec (Finset.mem_image.mp hmem)).2)
        · have hnmem : (eCompl k).1 ∉ S := (eCompl k).2
          simp only [hnmem, ↓reduceDIte]
          exact congrArg Sum.inr (eCompl.symm_apply_apply k)
      right_inv := fun x ↦ by
        by_cases hx : x ∈ S
        · simp only [hx, ↓reduceDIte]
          exact (Classical.choose_spec (Finset.mem_image.mp hx)).2
        · simp only [hx, ↓reduceDIte, Equiv.apply_symm_apply] }
  let σ : Equiv.Perm (Fin t) :=
    ((finCongr (Nat.add_sub_of_le hρt)).symm.trans finSumFinEquiv.symm).trans eSum
  have hσ_init : ∀ i : Fin (rankModThree C), σ ⟨i.1, by omega⟩ = j i := by
    intro i
    have hcast : (finCongr (Nat.add_sub_of_le hρt)).symm ⟨i.1, by omega⟩ =
        Fin.castAdd (t - rankModThree C) i := by
      ext; rfl
    simp only [σ, Equiv.trans_apply, hcast, finSumFinEquiv_symm_apply_castAdd, eSum,
      Equiv.coe_fn_mk]
  let C' : Matrix (Fin t) (Fin t) ℤ := C.submatrix id σ
  have hC'det : C'.det = Equiv.Perm.sign σ * C.det := Matrix.det_permute' σ C
  have hcoeff : ∀ (c : Fin t), rankModThree C ≤ c.1 →
      ∃ (lam : Fin (rankModThree C) → ℤ) (e : Fin t → ℤ),
        ∀ r : Fin t,
          C' r c = (∑ i : Fin (rankModThree C), lam i * C' r ⟨i.1, by omega⟩) + 3 * e r := by
    intro c hc
    have hmem : M.col (σ c) ∈
        Submodule.span (ZMod 3) (Set.range (fun i : Fin (rankModThree C) ↦ M.col (j i))) := by
      rw [hspan_eq]
      exact Submodule.subset_span ⟨σ c, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨μ, hμ⟩ := hmem
    let lam : Fin (rankModThree C) → ℤ := fun i ↦ (μ i).val
    refine ⟨lam, fun r ↦
      (C' r c - ∑ i : Fin (rankModThree C), lam i * C' r ⟨i.1, by omega⟩) / 3, fun r ↦ ?_⟩
    have hdvd : (3 : ℤ) ∣ C' r c - ∑ i : Fin (rankModThree C), lam i * C' r ⟨i.1, by omega⟩ := by
      change ((3 : ℕ) : ℤ) ∣ C' r c - ∑ i : Fin (rankModThree C), lam i * C' r ⟨i.1, by omega⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hr := congrFun hμ r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M, Matrix.col,
        Matrix.transpose_apply, Matrix.map_apply] at hr
      push_cast
      have hlam_cast : ∀ i : Fin (rankModThree C), (lam i : ZMod 3) = μ i := fun i ↦
        ZMod.natCast_zmod_val (μ i)
      simp only [C', Matrix.submatrix_apply, id_eq, hσ_init, hlam_cast]
      rw [← hr, sub_self]
    linarith [Int.mul_ediv_cancel' hdvd]
  choose lam e hcol_decomp using fun c : {c : Fin t // rankModThree C ≤ c.1} ↦ hcoeff c.1 c.2
  let offU : Fin t → Fin t → ℤ := fun r c ↦
    if hr : r.1 < rankModThree C then
      if hc : rankModThree C ≤ c.1 then lam ⟨c, hc⟩ ⟨r.1, hr⟩ else 0
    else 0
  let U : Matrix (Fin t) (Fin t) ℤ := 1 - Matrix.of offU
  have hU_tri : U.BlockTriangular id := by
    intro r c hrc
    simp only [id_eq] at hrc
    have hne : r ≠ c := ne_of_gt hrc
    have hoff : offU r c = 0 := by
      by_cases hr : r.1 < rankModThree C
      · have hnotc : ¬ (rankModThree C ≤ c.1) := by omega
        simp only [offU, hr, hnotc, ↓reduceDIte]
      · simp only [offU, hr, ↓reduceDIte]
    simp only [U, Matrix.sub_apply, Matrix.one_apply, hne, ↓reduceIte, Matrix.of_apply, hoff,
      sub_zero]
  have hUdet : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    have hoff : offU r r = 0 := by
      by_cases hr : r.1 < rankModThree C
      · have hnotc : ¬ (rankModThree C ≤ r.1) := by omega
        simp only [offU, hr, hnotc, ↓reduceDIte]
      · simp only [offU, hr, ↓reduceDIte]
    simp only [U, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, Matrix.of_apply, hoff, sub_zero]
  let CU : Matrix (Fin t) (Fin t) ℤ := C' * U
  have hCU_col : ∀ r c : Fin t, (hc : rankModThree C ≤ c.1) → CU r c = 3 * e ⟨c, hc⟩ r := by
    intro r c hc
    have hmul : CU r c = C' r c - ∑ x : Fin t, C' r x * offU x c := by
      have hsub : C' * U = C' - C' * Matrix.of offU := by
        simp only [U, Matrix.mul_sub, Matrix.mul_one]
      rw [show CU = C' * U from rfl, hsub, Matrix.sub_apply, Matrix.mul_apply]
      rfl
    let initSet : Finset (Fin t) :=
      Finset.univ.image (fun i : Fin (rankModThree C) ↦ (⟨i.1, by omega⟩ : Fin t))
    have hsum_sub : ∑ x : Fin t, C' r x * offU x c = ∑ x ∈ initSet, C' r x * offU x c := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
      have hnot : ¬ (x.1 < rankModThree C) := by
        intro hlt
        apply hx
        exact Finset.mem_image.mpr ⟨⟨x.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp only [offU, hnot, ↓reduceDIte, mul_zero]
    have hsum_img : ∑ x ∈ initSet, C' r x * offU x c =
        ∑ i : Fin (rankModThree C), lam ⟨c, hc⟩ i * C' r ⟨i.1, by omega⟩ := by
      rw [Finset.sum_image (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hoff : offU ⟨i.1, by omega⟩ c = lam ⟨c, hc⟩ i := by
        simp only [offU, i.2, hc, ↓reduceDIte]
      rw [hoff, mul_comm]
    rw [hmul, hsum_sub, hsum_img, hcol_decomp ⟨c, hc⟩ r, add_sub_cancel_left]
  have hdvd_CU : (3 : ℤ) ^ (t - rankModThree C) ∣ CU.det := by
    rw [Matrix.det_apply]
    refine Finset.dvd_sum fun τ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine dvd_mul_of_dvd_right ?_ _
    let tail : Finset (Fin t) := Finset.univ.filter (fun c : Fin t ↦ rankModThree C ≤ c.1)
    have htail_card : tail.card = t - rankModThree C := by
      have hbi : tail = Finset.univ.image
          (fun k : Fin (t - rankModThree C) ↦ ⟨rankModThree C + k.1, by omega⟩) := by
        ext c
        have hct : c.1 < t := c.2
        simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hc
          refine ⟨⟨c.1 - rankModThree C, ?_⟩, Fin.ext ?_⟩
          · exact Nat.sub_lt_sub_right hc hct
          · exact Nat.add_sub_of_le hc
        · rintro ⟨k, rfl⟩
          exact Nat.le_add_right _ _
      rw [hbi, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; simp at this; omega)), Finset.card_fin]
    have hprod_split : (∏ c : Fin t, CU (τ c) c) =
        (∏ c ∈ tail, CU (τ c) c) * (∏ c ∈ tailᶜ, CU (τ c) c) :=
      (Finset.prod_mul_prod_compl tail (fun c ↦ CU (τ c) c)).symm
    rw [hprod_split]
    refine dvd_mul_of_dvd_left ?_ _
    have htail_prod : (∏ c ∈ tail, CU (τ c) c) =
        (3 : ℤ) ^ tail.card *
          ∏ c ∈ tail.attach, e ⟨c.1, (Finset.mem_filter.mp c.2).2⟩ (τ c.1) := by
      rw [← Finset.prod_attach tail (fun c ↦ CU (τ c) c)]
      have hterm : ∀ c ∈ tail.attach, CU (τ c.1) c.1 =
          3 * e ⟨c.1, (Finset.mem_filter.mp c.2).2⟩ (τ c.1) := fun c _ ↦
        hCU_col (τ c.1) c.1 (Finset.mem_filter.mp c.2).2
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_attach]
    rw [htail_prod, htail_card]
    exact dvd_mul_right _ _
  have hdvd_C : (3 : ℤ) ^ (t - rankModThree C) ∣ C.det := by
    have hCUdet : CU.det = Equiv.Perm.sign σ * C.det := by
      rw [Matrix.det_mul, hUdet, mul_one, hC'det]
    rw [hCUdet] at hdvd_CU
    have hsign_dvd : (Equiv.Perm.sign σ : ℤ) * ((Equiv.Perm.sign σ : ℤ) * C.det) = C.det := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [← hsign_dvd]
    exact dvd_mul_of_dvd_right hdvd_CU _
  have hdvd_nat : 3 ^ (t - rankModThree C) ∣ C.det.natAbs := by
    have hcast : (((3 : ℕ) ^ (t - rankModThree C) : ℕ) : ℤ) ∣ C.det := by simpa using hdvd_C
    exact Int.ofNat_dvd_left.mp hcast
  have hp3 : Nat.Prime 3 := by decide
  have hle : t - rankModThree C ≤ C.det.natAbs.factorization 3 :=
    (hp3.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hCdet)).mp hdvd_nat
  rw [Nat.factorization_def C.det.natAbs hp3, ← Nat.padicValNat_def] at hle
  omega

end Papers.arxiv_2609_36725
