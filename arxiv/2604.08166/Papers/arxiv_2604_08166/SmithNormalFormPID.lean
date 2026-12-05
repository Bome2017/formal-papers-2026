module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Perera-Lago, Alvaro Torras-Casas,
   Rocio Gonzalez-Diaz, "L-fuzzy simplicial homology", arXiv:2604.08166 (v1),
   https://arxiv.org/abs/2604.08166v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rectangular Smith Normal Form over a PID and Block-Diagonal `GL` Helpers

This module formalizes under standard Lean axioms the rectangular Smith normal form over any
principal ideal domain `D`, together with the linear Diophantine solvability criterion and the
reusable block-diagonal `GL` matrix and finite order-ideal helpers used across `arXiv:2604.08166v1`.

## Main declarations

* `Papers.arxiv_2604_08166.sum_fin_add_split`,
  `Papers.arxiv_2604_08166.blockDiagMat`,
  `Papers.arxiv_2604_08166.blockDiagGL`,
  `Papers.arxiv_2604_08166.mem_of_isLowerSet_fin`,
  `Papers.arxiv_2604_08166.eq_of_isUpperSet_fin_of_card_eq`: block-diagonal invertible matrix
  helpers and finite order-ideal cardinality lemmas.
* `Papers.arxiv_2604_08166.rank_rectDiagonal`,
  `Papers.arxiv_2604_08166.exists_pid_smithNormalForm`,
  `Papers.arxiv_2604_08166.exists_mulVec_eq_iff_of_rectDiagonal`: rectangular Smith normal form
  over any PID `D` with rank identification `r = A.rank` and linear system solvability criterion.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.08166v1`):
* `\label{thm:snf}` and lines 930–934, 1279 ->
  `rank_rectDiagonal`, `exists_pid_smithNormalForm`, `exists_mulVec_eq_iff_of_rectDiagonal`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2604_08166

/-! ### Block-diagonal `GL` constructions and finite order-ideal helpers -/

/-- Split a finite sum over `Fin n` along `p + q = n`. -/
lemma sum_fin_add_split {M : Type*} [AddCommMonoid M] {p q n : ℕ} (h : p + q = n)
    (f : Fin n → M) :
    ∑ t : Fin n, f t =
      (∑ a : Fin p, f ⟨a, by omega⟩) + (∑ b : Fin q, f ⟨p + b, by omega⟩) := by
  let e : Fin p ⊕ Fin q ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
  congr 1

/-- Block-diagonal matrix `diag(A, B)` of size `n × n` where `p + q = n`. -/
def blockDiagMat {R : Type*} [Zero R] {p q n : ℕ} (h : p + q = n)
    (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin q) (Fin q) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦
    if hi : (i : ℕ) < p then
      if hj : (j : ℕ) < p then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else
      if hj : (j : ℕ) < p then 0
      else B ⟨(i : ℕ) - p, by omega⟩ ⟨(j : ℕ) - p, by omega⟩

/-- Definitional equation for `blockDiagMat`. -/
theorem blockDiagMat_def {R : Type*} [Zero R] {p q n : ℕ} (h : p + q = n)
    (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin q) (Fin q) R) :
    blockDiagMat h A B =
      Matrix.of fun (i j : Fin n) ↦
        if hi : (i : ℕ) < p then
          if hj : (j : ℕ) < p then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
        else
          if hj : (j : ℕ) < p then 0
          else B ⟨(i : ℕ) - p, by omega⟩ ⟨(j : ℕ) - p, by omega⟩ :=
  rfl

/-- Top-left block entry of `blockDiagMat`. -/
@[simp]
theorem blockDiagMat_apply_lt_lt {R : Type*} [Zero R] {p q n : ℕ} (h : p + q = n)
    (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin q) (Fin q) R)
    {i j : Fin n} (hi : (i : ℕ) < p) (hj : (j : ℕ) < p) :
    blockDiagMat h A B i j = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [blockDiagMat, hi, hj]

/-- Top-right off-diagonal entry of `blockDiagMat`. -/
@[simp]
theorem blockDiagMat_apply_lt_ge {R : Type*} [Zero R] {p q n : ℕ} (h : p + q = n)
    (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin q) (Fin q) R)
    {i j : Fin n} (hi : (i : ℕ) < p) (hj : p ≤ (j : ℕ)) :
    blockDiagMat h A B i j = 0 := by
  simp [blockDiagMat, hi, Nat.not_lt.mpr hj]

/-- Bottom-left off-diagonal entry of `blockDiagMat`. -/
@[simp]
theorem blockDiagMat_apply_ge_lt {R : Type*} [Zero R] {p q n : ℕ} (h : p + q = n)
    (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin q) (Fin q) R)
    {i j : Fin n} (hi : p ≤ (i : ℕ)) (hj : (j : ℕ) < p) :
    blockDiagMat h A B i j = 0 := by
  simp [blockDiagMat, Nat.not_lt.mpr hi, hj]

/-- Bottom-right block entry of `blockDiagMat`. -/
@[simp]
theorem blockDiagMat_apply_ge_ge {R : Type*} [Zero R] {p q n : ℕ} (h : p + q = n)
    (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin q) (Fin q) R)
    {i j : Fin n} (hi : p ≤ (i : ℕ)) (hj : p ≤ (j : ℕ)) :
    blockDiagMat h A B i j = B ⟨(i : ℕ) - p, by omega⟩ ⟨(j : ℕ) - p, by omega⟩ := by
  simp [blockDiagMat, Nat.not_lt.mpr hi, Nat.not_lt.mpr hj]

/-- Block-diagonal identity matrix equals `1`. -/
@[simp]
lemma blockDiagMat_one {R : Type*} [Zero R] [One R] {p q n : ℕ} (h : p + q = n) :
    blockDiagMat h (1 : Matrix (Fin p) (Fin p) R) (1 : Matrix (Fin q) (Fin q) R) = 1 := by
  ext i j
  simp only [blockDiagMat, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  by_cases hi : (i : ℕ) < p <;> by_cases hj : (j : ℕ) < p <;> simp [hi, hj]
  · omega
  · omega
  · by_cases hij : (i : ℕ) = (j : ℕ)
    · simp [hij]
    · simp [hij, show (i : ℕ) - p ≠ (j : ℕ) - p by omega]

/-- Multiplication distributes over `blockDiagMat`. -/
lemma blockDiagMat_mul {R : Type*} [Semiring R] {p q n : ℕ} (h : p + q = n)
    (A₁ A₂ : Matrix (Fin p) (Fin p) R) (B₁ B₂ : Matrix (Fin q) (Fin q) R) :
    blockDiagMat h (A₁ * A₂) (B₁ * B₂) =
      blockDiagMat h A₁ B₁ * blockDiagMat h A₂ B₂ := by
  ext i j
  rw [Matrix.mul_apply, sum_fin_add_split h]
  simp only [blockDiagMat, Matrix.of_apply]
  by_cases hi : (i : ℕ) < p <;> by_cases hj : (j : ℕ) < p
  · simp only [hi, hj, dite_true, Matrix.mul_apply]
    refine Eq.symm (Eq.trans (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun a _ ↦ by simp [a.isLt])
      (Finset.sum_eq_zero fun b _ ↦ by simp [show ¬ (p + (b : ℕ) < p) by omega]))
      (add_zero _))
  · simp only [hi, hj, dite_true, dite_false]
    refine Eq.symm (Eq.trans (congrArg₂ (· + ·)
      (Finset.sum_eq_zero fun a _ ↦ by simp [a.isLt])
      (Finset.sum_eq_zero fun b _ ↦ by simp [show ¬ (p + (b : ℕ) < p) by omega]))
      (add_zero 0))
  · simp only [hi, hj, dite_true, dite_false]
    refine Eq.symm (Eq.trans (congrArg₂ (· + ·)
      (Finset.sum_eq_zero fun a _ ↦ by simp [a.isLt])
      (Finset.sum_eq_zero fun b _ ↦ by simp [show ¬ (p + (b : ℕ) < p) by omega]))
      (add_zero 0))
  · simp only [hi, hj, dite_false, Matrix.mul_apply]
    refine Eq.symm (Eq.trans (congrArg₂ (· + ·)
      (Finset.sum_eq_zero fun a _ ↦ by simp [a.isLt])
      (Finset.sum_congr rfl fun b _ ↦ ?_))
      (zero_add _))
    have hnot : ¬ (p + (b : ℕ) < p) := by omega
    simp only [hnot, dite_false]
    refine congrArg₂ (· * ·)
      (congrArg₂ B₁ rfl (Fin.ext (by dsimp; omega)))
      (congrArg₂ B₂ (Fin.ext (by dsimp; omega)) rfl)

/-- Invertible block-diagonal matrix `diag(U, V) ∈ GL_n(R)` where `p + q = n`. -/
def blockDiagGL {R : Type*} [Semiring R] {p q n : ℕ} (h : p + q = n)
    (U : GL (Fin p) R) (V : GL (Fin q) R) : GL (Fin n) R :=
  ⟨blockDiagMat h (U : Matrix (Fin p) (Fin p) R) (V : Matrix (Fin q) (Fin q) R),
    blockDiagMat h (↑U⁻¹ : Matrix (Fin p) (Fin p) R) (↑V⁻¹ : Matrix (Fin q) (Fin q) R),
    by rw [← blockDiagMat_mul h, Units.mul_inv, Units.mul_inv, blockDiagMat_one h],
    by rw [← blockDiagMat_mul h, Units.inv_mul, Units.inv_mul, blockDiagMat_one h]⟩

/-- Underlying matrix of `blockDiagGL h U V`. -/
@[simp]
lemma blockDiagGL_coe {R : Type*} [Semiring R] {p q n : ℕ} (h : p + q = n)
    (U : GL (Fin p) R) (V : GL (Fin q) R) :
    (blockDiagGL h U V : Matrix (Fin n) (Fin n) R) =
      blockDiagMat h (U : Matrix (Fin p) (Fin p) R) (V : Matrix (Fin q) (Fin q) R) :=
  rfl

/-- Inverse matrix of `blockDiagGL h U V`. -/
@[simp]
lemma blockDiagGL_inv_coe {R : Type*} [Semiring R] {p q n : ℕ} (h : p + q = n)
    (U : GL (Fin p) R) (V : GL (Fin q) R) :
    (↑(blockDiagGL h U V)⁻¹ : Matrix (Fin n) (Fin n) R) =
      blockDiagMat h (↑U⁻¹ : Matrix (Fin p) (Fin p) R) (↑V⁻¹ : Matrix (Fin q) (Fin q) R) :=
  rfl

/-- Block-diagonal of two diagonal matrices equals the concatenated diagonal matrix. -/
lemma blockDiagMat_diagonal {R : Type*} [Zero R] {p q n : ℕ} (h : p + q = n)
    (a : Fin p → R) (b : Fin q → R) :
    blockDiagMat h (Matrix.diagonal a) (Matrix.diagonal b) =
      Matrix.diagonal (fun i : Fin n ↦
        if hi : (i : ℕ) < p then a ⟨i, hi⟩ else b ⟨(i : ℕ) - p, by omega⟩) := by
  ext i j
  simp only [blockDiagMat, Matrix.of_apply, Matrix.diagonal_apply, Fin.ext_iff]
  by_cases hi : (i : ℕ) < p <;> by_cases hj : (j : ℕ) < p
  · by_cases hij : (i : ℕ) = (j : ℕ) <;> simp [hi, hj, hij]
  · have hij : (i : ℕ) ≠ (j : ℕ) := by omega
    simp [hi, hj, hij]
  · have hij : (i : ℕ) ≠ (j : ℕ) := by omega
    simp [hi, hj, hij]
  · by_cases hij : (i : ℕ) = (j : ℕ)
    · simp [hj, hij]
    · simp [hi, hj, hij, show (i : ℕ) - p ≠ (j : ℕ) - p by omega]

private def permMat {R : Type*} [Zero R] [One R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = σ j then 1 else 0

private lemma permMat_one {R : Type*} [Zero R] [One R] {n : ℕ} :
    permMat (1 : Equiv.Perm (Fin n)) = (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j
  simp [permMat, Matrix.one_apply]
  rfl

private lemma permMat_mul {R : Type*} [Semiring R] {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (permMat σ : Matrix (Fin n) (Fin n) R) * permMat τ = permMat (σ * τ) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ j)]
  · simp [permMat]
    rfl
  · intro k _ hk
    simp [permMat, hk]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private def permGL {R : Type*} [Semiring R] {n : ℕ} (σ : Equiv.Perm (Fin n)) : GL (Fin n) R :=
  ⟨permMat σ, permMat σ⁻¹,
    by rw [permMat_mul, mul_inv_cancel, permMat_one],
    by rw [permMat_mul, inv_mul_cancel, permMat_one]⟩

private lemma permMat_inv_mul_diagonal_mul {R : Type*} [Semiring R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (b : Fin n → R) :
    (permMat σ⁻¹ : Matrix (Fin n) (Fin n) R) * Matrix.diagonal b * permMat σ =
      Matrix.diagonal (b ∘ σ) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij
        simp [permMat]
      · have hne : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
        simp [permMat, hij, hne]
    · intro k _ hk
      have hik : i ≠ σ⁻¹ k := fun h ↦ hk (by simpa using congrArg σ h.symm)
      simp only [permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
      rw [ite_eq_right (by simpa [Equiv.Perm.inv_def] using hik)]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · intro k _ hk
    simp [permMat, hk]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Every downward-closed `Finset` in `Fin r` consists strictly of all indices `< S.card`. -/
lemma mem_of_isLowerSet_fin {r : ℕ} {S : Finset (Fin r)}
    (hS : ∀ i j : Fin r, i ≤ j → j ∈ S → i ∈ S) :
    ∀ x : Fin r, x ∈ S ↔ (x : ℕ) < S.card := by
  have hS_le : S.card ≤ r := (Finset.card_le_univ S).trans_eq (Fintype.card_fin r)
  let T : Finset (Fin r) := Finset.univ.filter fun x : Fin r ↦ (x : ℕ) < S.card
  have hsub : S ⊆ T := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    let L : Finset (Fin r) := Finset.map ⟨fun k : Fin ((x : ℕ) + 1) ↦ ⟨k, by omega⟩,
      fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩ Finset.univ
    have hL_sub : L ⊆ S := by
      intro y hy
      simp only [L, Finset.mem_map, Finset.mem_univ, true_and] at hy
      obtain ⟨k, rfl⟩ := hy
      exact hS _ x (Fin.le_def.mpr (Nat.lt_succ_iff.mp k.isLt)) hx
    have hcard := Finset.card_le_card hL_sub
    simpa [L] using hcard
  have hT_card : T.card = S.card := by
    have hT_eq : T = Finset.map ⟨Fin.castLE hS_le, Fin.castLE_injective hS_le⟩ Finset.univ := by
      ext y
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
    rw [hT_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hST : S = T := Finset.eq_of_subset_of_card_le hsub hT_card.le
  intro x
  rw [hST]
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hT_card]

/-- Two upward-closed subsets of `Fin m` with the same cardinality are equal. -/
lemma eq_of_isUpperSet_fin_of_card_eq {m : ℕ} {S T : Finset (Fin m)}
    (hS : ∀ i j : Fin m, i ≤ j → i ∈ S → j ∈ S)
    (hT : ∀ i j : Fin m, i ≤ j → i ∈ T → j ∈ T)
    (hcard : S.card = T.card) : S = T := by
  have hSc : ∀ i j : Fin m, i ≤ j → j ∈ Sᶜ → i ∈ Sᶜ := by
    intro i j hij hj
    rw [Finset.mem_compl] at hj ⊢
    exact fun hi ↦ hj (hS i j hij hi)
  have hTc : ∀ i j : Fin m, i ≤ j → j ∈ Tᶜ → i ∈ Tᶜ := by
    intro i j hij hj
    rw [Finset.mem_compl] at hj ⊢
    exact fun hi ↦ hj (hT i j hij hi)
  have hccard : Sᶜ.card = Tᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  have hcompl : Sᶜ = Tᶜ := by
    ext x
    rw [mem_of_isLowerSet_fin hSc, mem_of_isLowerSet_fin hTc, hccard]
  exact compl_injective hcompl

/-- Number of unit entries in `d : Fin r → D`. -/
noncomputable def unitPrefixLen {D : Type*} [Monoid D] {r : ℕ} (d : Fin r → D) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin r ↦ IsUnit (d i)).card

/-- `unitPrefixLen d` is bounded by `r`. -/
lemma unitPrefixLen_le {D : Type*} [Monoid D] {r : ℕ} (d : Fin r → D) :
    unitPrefixLen d ≤ r := by
  classical
  simpa [unitPrefixLen] using
    (Finset.card_le_univ (Finset.univ.filter fun i : Fin r ↦ IsUnit (d i)))

/-- In a divisibility chain `d₀ ∣ d₁ ∣ ⋯`, the unit entries form the initial segment
`i < unitPrefixLen d`. -/
lemma isUnit_iff_lt_unitPrefixLen {D : Type*} [CommMonoid D] {r : ℕ} {d : Fin r → D}
    (hd_dvd : ∀ i j : Fin r, i ≤ j → d i ∣ d j) (i : Fin r) :
    IsUnit (d i) ↔ (i : ℕ) < unitPrefixLen d := by
  classical
  let S : Finset (Fin r) := Finset.univ.filter fun k : Fin r ↦ IsUnit (d k)
  have hS : ∀ a b : Fin r, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact isUnit_of_dvd_unit (hd_dvd a b hab) hb
  simpa [S, unitPrefixLen] using mem_of_isLowerSet_fin hS i

/-! ### Rectangular Smith normal form over any PID and linear Diophantine solvability -/

private lemma exists_gl_fin_two_bezout {D : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] {x y : D} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ (P₂ Q₂ : GL (Fin 2) D) (g h : D),
      g ≠ 0 ∧ h ≠ 0 ∧ g ∣ x ∧ g ∣ h ∧
      (P₂ : Matrix (Fin 2) (Fin 2) D) * Matrix.diagonal ![x, y] *
        (Q₂ : Matrix (Fin 2) (Fin 2) D) = Matrix.diagonal ![g, h] := by
  let I : Ideal D := Ideal.span ({x, y} : Set D)
  let g : D := Submodule.IsPrincipal.generator I
  have hx_mem : x ∈ I := Ideal.subset_span (by simp)
  have hy_mem : y ∈ I := Ideal.subset_span (by simp)
  obtain ⟨x', hx'⟩ : g ∣ x := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hx_mem
  obtain ⟨y', hy'⟩ : g ∣ y := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hy_mem
  have hg_ne : g ≠ 0 := fun hg0 ↦ hx (by simp [hx', hg0])
  have hx'_ne : x' ≠ 0 := fun h0 ↦ hx (by simp [hx', h0])
  have hy'_ne : y' ≠ 0 := fun h0 ↦ hy (by simp [hy', h0])
  have hg_mem : g ∈ Ideal.span ({x, y} : Set D) := Submodule.IsPrincipal.generator_mem I
  obtain ⟨u, v, huv⟩ : ∃ u v : D, u * x + v * y = g := by
    rw [Ideal.mem_span_pair] at hg_mem
    exact hg_mem
  have huv1 : u * x' + v * y' = 1 := by
    apply mul_left_cancel₀ hg_ne
    calc
      g * (u * x' + v * y') = u * (g * x') + v * (g * y') := by ring
      _ = u * x + v * y := by rw [← hx', ← hy']
      _ = g * 1 := by rw [huv, mul_one]
  let P_mat : Matrix (Fin 2) (Fin 2) D := Matrix.of ![![u, v], ![-y', x']]
  let P_inv : Matrix (Fin 2) (Fin 2) D := Matrix.of ![![x', -v], ![y', u]]
  let Q_mat : Matrix (Fin 2) (Fin 2) D := Matrix.of ![![1, -v * y'], ![1, u * x']]
  let Q_inv : Matrix (Fin 2) (Fin 2) D := Matrix.of ![![u * x', v * y'], ![-1, 1]]
  let P₂ : GL (Fin 2) D :=
    ⟨P_mat, P_inv,
      by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [P_mat, P_inv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue,
            Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte] <;>
          first | linear_combination huv1 | ring,
      by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [P_mat, P_inv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue,
            Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte] <;>
          first | linear_combination huv1 | ring⟩
  let Q₂ : GL (Fin 2) D :=
    ⟨Q_mat, Q_inv,
      by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Q_mat, Q_inv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue,
            Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte] <;>
          first | linear_combination huv1 | ring,
      by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Q_mat, Q_inv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue,
            Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte] <;>
          first | linear_combination huv1 | ring⟩
  refine ⟨P₂, Q₂, g, g * x' * y', hg_ne, mul_ne_zero (mul_ne_zero hg_ne hx'_ne) hy'_ne,
    ⟨x', hx'⟩, ⟨x' * y', by ring⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [P₂, Q₂, P_mat, Q_mat, Matrix.mul_apply, Matrix.of_apply,
      Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte,
      mul_zero, add_zero, zero_add, mul_one]
  · exact huv
  · rw [hx', hy']
    ring
  · rw [hx', hy']
    ring
  · rw [hx', hy']
    linear_combination (g * x' * y') * huv1

private lemma exists_gl_pair_bezout {D : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] {s : ℕ} (b : Fin (s + 2) → D) (hb : ∀ i, b i ≠ 0)
    {j : Fin (s + 2)} (hj : j ≠ 0) :
    ∃ (P Q : GL (Fin (s + 2)) D) (b' : Fin (s + 2) → D),
      (∀ i, b' i ≠ 0) ∧ b' 0 ∣ b 0 ∧ b' 0 ∣ b' j ∧
      (∀ t : Fin (s + 2), t ≠ 0 → t ≠ j → b' t = b t) ∧
      (P : Matrix (Fin (s + 2)) (Fin (s + 2)) D) * Matrix.diagonal b *
        (Q : Matrix (Fin (s + 2)) (Fin (s + 2)) D) = Matrix.diagonal b' := by
  classical
  let σ : Equiv.Perm (Fin (s + 2)) := Equiv.swap 1 j
  have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hj.symm
  have hσ1 : σ 1 = j := Equiv.swap_apply_left 1 j
  obtain ⟨P₂, Q₂, g, h, hg_ne, hh_ne, hg_dvd_b0, hg_dvd_h, hPQ₂⟩ :=
    exists_gl_fin_two_bezout (hb 0) (hb j)
  have hadd : 2 + s = s + 2 := by omega
  let P_mid : GL (Fin (s + 2)) D := blockDiagGL hadd P₂ 1
  let Q_mid : GL (Fin (s + 2)) D := blockDiagGL hadd Q₂ 1
  let c : Fin (s + 2) → D := fun i ↦
    if hi : (i : ℕ) < 2 then ![g, h] ⟨i, hi⟩ else (b ∘ σ) i
  have hmid : (P_mid : Matrix (Fin (s + 2)) (Fin (s + 2)) D) * Matrix.diagonal (b ∘ σ) *
      (Q_mid : Matrix (Fin (s + 2)) (Fin (s + 2)) D) = Matrix.diagonal c := by
    have hdiag_split : Matrix.diagonal (b ∘ σ) =
        blockDiagMat hadd (Matrix.diagonal ![b 0, b j])
          (Matrix.diagonal fun t : Fin s ↦ (b ∘ σ) ⟨2 + t, by omega⟩) := by
      rw [blockDiagMat_diagonal]
      congr 1
      ext i
      by_cases hi : (i : ℕ) < 2
      · simp only [hi, dite_true]
        have hcases : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
        rcases hcases with h0 | h1
        · have hi0 : i = 0 := Fin.ext h0
          subst hi0
          simpa using congrArg b hσ0
        · have hi1 : i = 1 := Fin.ext h1
          subst hi1
          simpa using congrArg b hσ1
      · simp only [hi, dite_false]
        congr 1
        ext
        dsimp
        omega
    change blockDiagMat hadd (P₂ : Matrix _ _ D) 1 * Matrix.diagonal (b ∘ σ) *
      blockDiagMat hadd (Q₂ : Matrix _ _ D) 1 = Matrix.diagonal c
    rw [hdiag_split, ← blockDiagMat_mul hadd, ← blockDiagMat_mul hadd, hPQ₂,
      Matrix.one_mul, Matrix.mul_one, blockDiagMat_diagonal]
    congr 1
    ext i
    by_cases hi : (i : ℕ) < 2
    · simp only [c, hi, dite_true]
    · simp only [c, hi, dite_false]
      congr 1
      exact Fin.ext (by dsimp; omega)
  let P : GL (Fin (s + 2)) D := permGL σ⁻¹ * P_mid * permGL σ⁻¹
  let Q : GL (Fin (s + 2)) D := permGL σ * Q_mid * permGL σ
  let b' : Fin (s + 2) → D := c ∘ σ
  have hb'0 : b' 0 = g := by simp [b', hσ0, c]
  have hb'j : b' j = h := by
    have hσj : σ j = 1 := Equiv.swap_apply_right 1 j
    simp [b', hσj, c]
  have hb'_other (t : Fin (s + 2)) (ht0 : t ≠ 0) (htj : t ≠ j) : b' t = b t := by
    by_cases ht1 : t = 1
    · subst ht1
      have hj_ge : ¬ (j : ℕ) < 2 := by
        intro hj2
        have hcases : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
        rcases hcases with h0 | h1
        · exact hj (Fin.ext h0)
        · exact htj (Fin.ext h1.symm)
      dsimp [b', c]
      rw [hσ1, dite_eq_right hj_ge]
      exact congrArg b (Equiv.swap_apply_right 1 j)
    · have hσt : σ t = t := Equiv.swap_apply_of_ne_of_ne ht1 htj
      have ht_ge : ¬ (t : ℕ) < 2 := by
        intro ht2
        have hcases : (t : ℕ) = 0 ∨ (t : ℕ) = 1 := by omega
        rcases hcases with h0 | h1
        · exact ht0 (Fin.ext h0)
        · exact ht1 (Fin.ext h1)
      dsimp [b', c]
      rw [hσt, dite_eq_right ht_ge]
      exact congrArg b hσt
  have hb'_ne : ∀ i, b' i ≠ 0 := by
    intro i
    by_cases hi0 : i = 0
    · exact hi0 ▸ hb'0 ▸ hg_ne
    · by_cases hij : i = j
      · exact hij ▸ hb'j ▸ hh_ne
      · rw [hb'_other i hi0 hij]
        exact hb i
  refine ⟨P, Q, b', hb'_ne, hb'0 ▸ hg_dvd_b0, by rwa [hb'0, hb'j], hb'_other, ?_⟩
  simp only [P, Q, Units.val_mul, permGL]
  calc
    (permMat σ⁻¹ : Matrix _ _ D) * (P_mid : Matrix _ _ D) * permMat σ⁻¹ *
        Matrix.diagonal b * (permMat σ * (Q_mid : Matrix _ _ D) * permMat σ)
        = permMat σ⁻¹ * ((P_mid : Matrix _ _ D) *
            (permMat σ⁻¹ * Matrix.diagonal b * permMat σ) *
            (Q_mid : Matrix _ _ D)) * permMat σ := by
          simp only [Matrix.mul_assoc]
    _ = permMat σ⁻¹ * ((P_mid : Matrix _ _ D) * Matrix.diagonal (b ∘ σ) *
          (Q_mid : Matrix _ _ D)) * permMat σ := by
          rw [permMat_inv_mul_diagonal_mul]
    _ = permMat σ⁻¹ * Matrix.diagonal c * permMat σ := by rw [hmid]
    _ = Matrix.diagonal b' := permMat_inv_mul_diagonal_mul σ c

private lemma exists_gl_pivot_first {D : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] {s : ℕ} (a : Fin (s + 2) → D) (ha : ∀ i, a i ≠ 0) :
    ∃ (P Q : GL (Fin (s + 2)) D) (b : Fin (s + 2) → D),
      (∀ i, b i ≠ 0) ∧ (∀ i : Fin (s + 2), b 0 ∣ b i) ∧
      (P : Matrix (Fin (s + 2)) (Fin (s + 2)) D) * Matrix.diagonal a *
        (Q : Matrix (Fin (s + 2)) (Fin (s + 2)) D) = Matrix.diagonal b := by
  suffices hstep : ∀ k : ℕ, k ≤ s + 1 →
      ∃ (P Q : GL (Fin (s + 2)) D) (b : Fin (s + 2) → D),
        (∀ i, b i ≠ 0) ∧ (∀ i : Fin (s + 2), (i : ℕ) ≤ k → b 0 ∣ b i) ∧
        (P : Matrix (Fin (s + 2)) (Fin (s + 2)) D) * Matrix.diagonal a *
          (Q : Matrix (Fin (s + 2)) (Fin (s + 2)) D) = Matrix.diagonal b by
    obtain ⟨P, Q, b, hb_ne, hb_dvd, hPQ⟩ := hstep (s + 1) le_rfl
    exact ⟨P, Q, b, hb_ne, fun i ↦ hb_dvd i (by omega), hPQ⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨1, 1, a, ha, fun i hi ↦ ?_, by simp⟩
    have hi0 : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
    exact hi0 ▸ dvd_rfl
  | succ k ih =>
    obtain ⟨P₀, Q₀, b, hb_ne, hb_dvd, hPQ₀⟩ := ih (by omega)
    let j : Fin (s + 2) := ⟨k + 1, by omega⟩
    have hj0 : j ≠ 0 := fun h ↦ by simp [j, Fin.ext_iff] at h
    obtain ⟨P₁, Q₁, b', hb'_ne, hb'0_dvd, hb'j_dvd, hb'_other, hPQ₁⟩ :=
      exists_gl_pair_bezout b hb_ne hj0
    refine ⟨P₁ * P₀, Q₀ * Q₁, b', hb'_ne, fun i hi ↦ ?_, ?_⟩
    · by_cases hi0 : i = 0
      · exact hi0 ▸ dvd_rfl
      · by_cases hij : i = j
        · exact hij ▸ hb'j_dvd
        · have hik : (i : ℕ) ≤ k := by
            have hne : (i : ℕ) ≠ k + 1 := fun h ↦ hij (Fin.ext h)
            omega
          rw [hb'_other i hi0 hij]
          exact dvd_trans hb'0_dvd (hb_dvd i hik)
    · simp only [Units.val_mul]
      calc
        (P₁ : Matrix _ _ D) * (P₀ : Matrix _ _ D) * Matrix.diagonal a *
            ((Q₀ : Matrix _ _ D) * (Q₁ : Matrix _ _ D))
            = (P₁ : Matrix _ _ D) * ((P₀ : Matrix _ _ D) * Matrix.diagonal a *
                (Q₀ : Matrix _ _ D)) * (Q₁ : Matrix _ _ D) := by
              simp only [Matrix.mul_assoc]
        _ = (P₁ : Matrix _ _ D) * Matrix.diagonal b * (Q₁ : Matrix _ _ D) := by rw [hPQ₀]
        _ = Matrix.diagonal b' := hPQ₁

private lemma dvd_entries_mul_mul {R : Type*} [CommSemiring R] {n : ℕ} {c : R}
    (L M N : Matrix (Fin n) (Fin n) R) (hM : ∀ i j, c ∣ M i j) (i j : Fin n) :
    c ∣ (L * M * N) i j := by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ ↦ ?_
  rw [Matrix.mul_apply]
  refine dvd_mul_of_dvd_left (Finset.dvd_sum fun l _ ↦ ?_) _
  exact dvd_mul_of_dvd_right (hM l k) _

private lemma exists_gl_mul_diagonal_mul_eq_chain {D : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] :
    ∀ (r : ℕ) (a : Fin r → D), (∀ i, a i ≠ 0) →
      ∃ (P Q : GL (Fin r) D) (d : Fin r → D),
        (∀ i : Fin r, d i ≠ 0) ∧
        (∀ i j : Fin r, i ≤ j → d i ∣ d j) ∧
        (P : Matrix (Fin r) (Fin r) D) * Matrix.diagonal a *
          (Q : Matrix (Fin r) (Fin r) D) = Matrix.diagonal d
  | 0, a, ha => ⟨1, 1, a, ha, fun i ↦ i.elim0, by simp⟩
  | 1, a, ha =>
    ⟨1, 1, a, ha, fun i j _ ↦ by rw [Subsingleton.elim i j], by simp⟩
  | s + 2, a, ha => by
    obtain ⟨P₁, Q₁, b, hb_ne, hb_dvd, hPQ₁⟩ := exists_gl_pivot_first a ha
    let b_tail : Fin (s + 1) → D := fun i ↦ b i.succ
    obtain ⟨P_t, Q_t, d_t, hd_t_ne, hd_t_dvd, hPQ_t⟩ :=
      exists_gl_mul_diagonal_mul_eq_chain (s + 1) b_tail (fun i ↦ hb_ne i.succ)
    have hb0_dvd_dt (i : Fin (s + 1)) : b 0 ∣ d_t i := by
      have hentries : ∀ u v : Fin (s + 1), b 0 ∣ Matrix.diagonal b_tail u v := by
        intro u v
        by_cases huv : u = v
        · subst huv
          simpa [b_tail] using hb_dvd u.succ
        · simp [Matrix.diagonal_apply_ne _ huv]
      have hdiag := dvd_entries_mul_mul (P_t : Matrix _ _ D) (Matrix.diagonal b_tail)
        (Q_t : Matrix _ _ D) hentries i i
      rwa [hPQ_t, Matrix.diagonal_apply_eq] at hdiag
    have hadd : 1 + (s + 1) = s + 2 := by omega
    let P₂ : GL (Fin (s + 2)) D := blockDiagGL hadd 1 P_t
    let Q₂ : GL (Fin (s + 2)) D := blockDiagGL hadd 1 Q_t
    let d : Fin (s + 2) → D := Fin.cons (b 0) d_t
    have hd_ne : ∀ i : Fin (s + 2), d i ≠ 0 :=
      Fin.cases (hb_ne 0) (fun i ↦ hd_t_ne i)
    have hd_dvd : ∀ i j : Fin (s + 2), i ≤ j → d i ∣ d j := by
      refine Fin.cases ?_ (fun i ↦ ?_)
      · refine Fin.cases (fun _ ↦ dvd_rfl) (fun j _ ↦ hb0_dvd_dt j)
      · refine Fin.cases (fun h ↦ False.elim (Fin.not_lt.mpr h (Fin.succ_pos i))) (fun j hij ↦ ?_)
        exact hd_t_dvd i j (Fin.succ_le_succ_iff.mp hij)
    have hPQ₂ : (P₂ : Matrix _ _ D) * Matrix.diagonal b * (Q₂ : Matrix _ _ D) =
        Matrix.diagonal d := by
      have hb_split : Matrix.diagonal b =
          blockDiagMat hadd (Matrix.diagonal fun _ : Fin 1 ↦ b 0) (Matrix.diagonal b_tail) := by
        rw [blockDiagMat_diagonal]
        congr 1
        ext i
        refine Fin.cases ?_ (fun k ↦ ?_) i
        · simp
        · have hk : ¬ ((k.succ : ℕ) < 1) := by simp
          simp only [hk, dite_false, b_tail]
          congr 1
      change blockDiagMat hadd 1 (P_t : Matrix _ _ D) * Matrix.diagonal b *
        blockDiagMat hadd 1 (Q_t : Matrix _ _ D) = Matrix.diagonal d
      rw [hb_split, ← blockDiagMat_mul hadd, ← blockDiagMat_mul hadd, hPQ_t,
        Matrix.one_mul, Matrix.mul_one, blockDiagMat_diagonal]
      congr 1
      ext i
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp [d]
      · have hk : ¬ ((k.succ : ℕ) < 1) := by simp
        simp only [hk, dite_false, d, Fin.cons_succ]
        congr 1
    refine ⟨P₂ * P₁, Q₁ * Q₂, d, hd_ne, hd_dvd, ?_⟩
    simp only [Units.val_mul]
    calc
      (P₂ : Matrix _ _ D) * (P₁ : Matrix _ _ D) * Matrix.diagonal a *
          ((Q₁ : Matrix _ _ D) * (Q₂ : Matrix _ _ D))
          = (P₂ : Matrix _ _ D) * ((P₁ : Matrix _ _ D) * Matrix.diagonal a *
              (Q₁ : Matrix _ _ D)) * (Q₂ : Matrix _ _ D) := by
            simp only [Matrix.mul_assoc]
      _ = (P₂ : Matrix _ _ D) * Matrix.diagonal b * (Q₂ : Matrix _ _ D) := by rw [hPQ₁]
      _ = Matrix.diagonal d := hPQ₂

/-- Left-right block-diagonal multiplication against `Matrix.rectDiagonal`. -/
lemma blockDiagMat_mul_rectDiagonal_mul {R : Type*} [Semiring R]
    {r m n : ℕ} (hm : r + (m - r) = m) (hn : r + (n - r) = n)
    (U V : Matrix (Fin r) (Fin r) R) (a d : Fin r → R)
    (hUV : U * Matrix.diagonal a * V = Matrix.diagonal d) :
    blockDiagMat hm U 1 * Matrix.rectDiagonal m n a * blockDiagMat hn V 1 =
      Matrix.rectDiagonal m n d := by
  have hleft (i : Fin m) (t : Fin n) :
      (blockDiagMat hm U 1 * Matrix.rectDiagonal m n a) i t =
        if h : (i : ℕ) < r ∧ (t : ℕ) < r then (U * Matrix.diagonal a) ⟨i, h.1⟩ ⟨t, h.2⟩ else 0 := by
    rw [Matrix.mul_apply, sum_fin_add_split hm]
    by_cases h : (i : ℕ) < r ∧ (t : ℕ) < r
    · have hs2 : (∑ b : Fin (m - r),
          blockDiagMat hm U 1 i ⟨r + b, by omega⟩ *
            Matrix.rectDiagonal m n a ⟨r + b, by omega⟩ t) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          rw [Matrix.rectDiagonal_apply_of_ge m n a (by dsimp; omega), mul_zero]
      rw [dite_eq_left h, hs2, add_zero, Finset.sum_eq_single (⟨t, h.2⟩ : Fin r)]
      · simp [blockDiagMat, h.1, h.2, Matrix.mul_diagonal, Matrix.rectDiagonal_apply_same]
      · intro s _ hs
        rw [Matrix.rectDiagonal_apply_ne m n a (fun heq ↦ hs (Fin.ext heq)), mul_zero]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    · have hs1 : (∑ s : Fin r,
          blockDiagMat hm U 1 i ⟨s, by omega⟩ *
            Matrix.rectDiagonal m n a ⟨s, by omega⟩ t) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by
          by_cases hi : (i : ℕ) < r
          · have hst : (s : ℕ) ≠ (t : ℕ) := fun heq ↦ h ⟨hi, heq ▸ s.isLt⟩
            rw [Matrix.rectDiagonal_apply_ne m n a hst, mul_zero]
          · simp [blockDiagMat, hi, s.isLt]
      have hs2 : (∑ b : Fin (m - r),
          blockDiagMat hm U 1 i ⟨r + b, by omega⟩ *
            Matrix.rectDiagonal m n a ⟨r + b, by omega⟩ t) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          rw [Matrix.rectDiagonal_apply_of_ge m n a (by dsimp; omega), mul_zero]
      rw [dite_eq_right h, hs1, hs2, add_zero]
  ext i j
  rw [Matrix.mul_apply, sum_fin_add_split hn]
  simp_rw [hleft]
  by_cases hi : (i : ℕ) < r
  · by_cases hj : (j : ℕ) < r
    · have hs2 : (∑ b : Fin (n - r),
          (if h : (i : ℕ) < r ∧ r + (b : ℕ) < r then
            (U * Matrix.diagonal a) ⟨i, h.1⟩ ⟨r + b, h.2⟩ else 0) *
          blockDiagMat hn V 1 ⟨r + b, by omega⟩ j) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          have hnot : ¬ (r + (b : ℕ) < r) := by omega
          simp [hnot]
      rw [hs2, add_zero]
      have hsum : (∑ s : Fin r,
          (if h : (i : ℕ) < r ∧ (s : ℕ) < r then
            (U * Matrix.diagonal a) ⟨i, h.1⟩ ⟨s, h.2⟩ else 0) *
          blockDiagMat hn V 1 ⟨s, by omega⟩ j) =
          (U * Matrix.diagonal a * V) ⟨i, hi⟩ ⟨j, hj⟩ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [blockDiagMat, hi, hj, s.isLt]
      rw [hsum, hUV, Matrix.diagonal_apply]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [ite_eq_left (Fin.ext hij : (⟨i, hi⟩ : Fin r) = ⟨j, hj⟩),
          Matrix.rectDiagonal_apply_same m n d i j hij hi]
      · rw [ite_eq_right (fun heq ↦ hij (Fin.ext_iff.mp heq)),
          Matrix.rectDiagonal_apply_ne m n d hij]
    · have hs1 : (∑ s : Fin r,
          (if h : (i : ℕ) < r ∧ (s : ℕ) < r then
            (U * Matrix.diagonal a) ⟨i, h.1⟩ ⟨s, h.2⟩ else 0) *
          blockDiagMat hn V 1 ⟨s, by omega⟩ j) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by simp [blockDiagMat, s.isLt, hj]
      have hs2 : (∑ b : Fin (n - r),
          (if h : (i : ℕ) < r ∧ r + (b : ℕ) < r then
            (U * Matrix.diagonal a) ⟨i, h.1⟩ ⟨r + b, h.2⟩ else 0) *
          blockDiagMat hn V 1 ⟨r + b, by omega⟩ j) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          have hnot : ¬ (r + (b : ℕ) < r) := by omega
          simp [hnot]
      rw [Matrix.rectDiagonal_apply_ne m n d (by omega), hs1, hs2, add_zero]
  · rw [Matrix.rectDiagonal_apply_of_ge m n d (Nat.le_of_not_lt hi),
      Finset.sum_eq_zero (fun s _ ↦ by simp [hi]),
      Finset.sum_eq_zero (fun b _ ↦ by simp [hi]),
      add_zero]

/-- The matrix rank of `Matrix.rectDiagonal m n d` with `r ≤ m`, `r ≤ n`, and nonzero diagonal
entries `d : Fin r → D` over an integral domain `D` equals `r`. -/
theorem rank_rectDiagonal {D : Type*} [CommRing D] [IsDomain D] {m n r : ℕ}
    (hrm : r ≤ m) (hrn : r ≤ n) {d : Fin r → D} (hd : ∀ i : Fin r, d i ≠ 0) :
    (Matrix.rectDiagonal m n d).rank = r := by
  let extVec : (Fin r → D) →ₗ[D] (Fin n → D) :=
    { toFun := fun c j ↦ if hj : (j : ℕ) < r then c ⟨j, hj⟩ else 0
      map_add' := fun x y ↦ by ext j; by_cases hj : (j : ℕ) < r <;> simp [hj]
      map_smul' := fun s x ↦ by ext j; by_cases hj : (j : ℕ) < r <;> simp [hj] }
  let f : (Fin r → D) →ₗ[D] (Fin m → D) :=
    (Matrix.rectDiagonal m n d).mulVecLin.comp extVec
  have hf_apply (c : Fin r → D) (i : Fin m) :
      f c i = if hi : (i : ℕ) < r then d ⟨i, hi⟩ * c ⟨i, hi⟩ else 0 := by
    change (Matrix.rectDiagonal m n d *ᵥ extVec c) i = _
    rw [Matrix.rectDiagonal_mulVec_apply]
    by_cases hi : (i : ℕ) < r
    · have hin : (i : ℕ) < n := lt_of_lt_of_le hi hrn
      rw [dite_eq_left ⟨hi, hin⟩, dite_eq_left hi]
      simp [extVec, hi]
    · simp [hi]
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ hc
    ext t
    have ht := congrFun hc (Fin.castLE hrm t)
    simp only [hf_apply, Fin.val_castLE, t.isLt, dite_true] at ht
    exact mul_left_cancel₀ (hd t) ht
  have hrange : LinearMap.range f = LinearMap.range (Matrix.rectDiagonal m n d).mulVecLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩
      exact ⟨extVec c, rfl⟩
    · rintro _ ⟨v, rfl⟩
      refine ⟨fun t ↦ v (Fin.castLE hrn t), ?_⟩
      ext i
      rw [hf_apply]
      change _ = (Matrix.rectDiagonal m n d *ᵥ v) i
      rw [Matrix.rectDiagonal_mulVec_apply]
      by_cases hi : (i : ℕ) < r
      · have hin : (i : ℕ) < n := lt_of_lt_of_le hi hrn
        rw [dite_eq_left hi, dite_eq_left ⟨hi, hin⟩]
        rfl
      · simp [hi]
  have heq := ((LinearEquiv.ofInjective f hf_inj).trans
    (LinearEquiv.ofEq _ _ hrange)).finrank_eq
  rw [Matrix.rank, ← heq, Module.finrank_pi, Fintype.card_fin]

/-- Reindexing the rank parameter of `Matrix.rectDiagonal` leaves the matrix unchanged. -/
lemma rectDiagonal_finCongr {R : Type*} [Zero R] (m n : ℕ) {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (d : Fin r₂ → R) :
    Matrix.rectDiagonal m n (d ∘ finCongr h) = Matrix.rectDiagonal m n d := by
  subst h
  rfl

/-- Every element of `GL (Fin n) R` has unit determinant. -/
lemma gl_isUnit_det {R : Type*} [CommRing R] {n : ℕ} (U : GL (Fin n) R) :
    IsUnit (U : Matrix (Fin n) (Fin n) R).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp U.isUnit

/-- **Smith normal form over any PID.** For any `m × n` matrix `A` over a principal ideal domain
`D`, there exist invertible matrices `P : GL (Fin m) D` and `Q : GL (Fin n) D` and nonzero
invariant factors `d : Fin A.rank → D` forming a divisibility chain `i ≤ j → d i ∣ d j` such that
`P * A * Q = Matrix.rectDiagonal m n d`. -/
theorem exists_pid_smithNormalForm {D : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] {m n : ℕ} (A : Matrix (Fin m) (Fin n) D) :
    ∃ (P : GL (Fin m) D) (Q : GL (Fin n) D) (d : Fin A.rank → D),
      (∀ i : Fin A.rank, d i ≠ 0) ∧
      (∀ i j : Fin A.rank, i ≤ j → d i ∣ d j) ∧
      (P : Matrix (Fin m) (Fin m) D) * A * (Q : Matrix (Fin n) (Fin n) D) =
        Matrix.rectDiagonal m n d := by
  obtain ⟨r, hrm, hrn, U₀, V₀, a, ha_ne, hdiag₀⟩ := Matrix.exists_mul_mul_eq_rectDiagonal A
  obtain ⟨U₁, V₁, d₀, hd₀_ne, hd₀_dvd, hchain⟩ :=
    exists_gl_mul_diagonal_mul_eq_chain r a ha_ne
  have hm_add : r + (m - r) = m := by omega
  have hn_add : r + (n - r) = n := by omega
  let P : GL (Fin m) D := blockDiagGL hm_add U₁ 1 * U₀
  let Q : GL (Fin n) D := V₀ * blockDiagGL hn_add V₁ 1
  have hPAQ : (P : Matrix (Fin m) (Fin m) D) * A * (Q : Matrix (Fin n) (Fin n) D) =
      Matrix.rectDiagonal m n d₀ := by
    simp only [P, Q, Units.val_mul, blockDiagGL]
    calc
      blockDiagMat hm_add (U₁ : Matrix (Fin r) (Fin r) D) 1 *
          (U₀ : Matrix (Fin m) (Fin m) D) * A *
          ((V₀ : Matrix (Fin n) (Fin n) D) *
            blockDiagMat hn_add (V₁ : Matrix (Fin r) (Fin r) D) 1)
          = blockDiagMat hm_add (U₁ : Matrix (Fin r) (Fin r) D) 1 *
              ((U₀ : Matrix (Fin m) (Fin m) D) * A *
                (V₀ : Matrix (Fin n) (Fin n) D)) *
              blockDiagMat hn_add (V₁ : Matrix (Fin r) (Fin r) D) 1 := by
            simp only [Matrix.mul_assoc]
      _ = blockDiagMat hm_add (U₁ : Matrix (Fin r) (Fin r) D) 1 *
            Matrix.rectDiagonal m n a *
            blockDiagMat hn_add (V₁ : Matrix (Fin r) (Fin r) D) 1 := by rw [hdiag₀]
      _ = Matrix.rectDiagonal m n d₀ :=
          blockDiagMat_mul_rectDiagonal_mul hm_add hn_add _ _ a d₀ hchain
  have hrank : A.rank = r := by
    have h1 : ((P : Matrix (Fin m) (Fin m) D) * A * (Q : Matrix (Fin n) (Fin n) D)).rank =
        A.rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (gl_isUnit_det Q),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ (gl_isUnit_det P)]
    rw [hPAQ, rank_rectDiagonal hrm hrn hd₀_ne] at h1
    exact h1.symm
  refine ⟨P, Q, d₀ ∘ finCongr hrank, fun i ↦ hd₀_ne _, fun i j hij ↦ hd₀_dvd _ _ hij, ?_⟩
  rw [rectDiagonal_finCongr m n hrank d₀, hPAQ]

/-- **Linear Diophantine solvability criterion via Smith normal form.** If
`P * A * Q = Matrix.rectDiagonal m n d` with `P ∈ GL_m(D)`, `Q ∈ GL_n(D)`, `r ≤ m`, `r ≤ n`, then
`A *ᵥ x = b` has a solution `x : Fin n → D` if and only if `d ⟨i, hi⟩ ∣ (P *ᵥ b) i` for all
`(i : ℕ) < r` and `(P *ᵥ b) i = 0` for all `r ≤ (i : ℕ)`. -/
theorem exists_mulVec_eq_iff_of_rectDiagonal {D : Type*} [CommRing D] {m n r : ℕ}
    (hrm : r ≤ m) (hrn : r ≤ n) {A : Matrix (Fin m) (Fin n) D}
    {P : GL (Fin m) D} {Q : GL (Fin n) D} {d : Fin r → D}
    (hSNF : (P : Matrix (Fin m) (Fin m) D) * A * (Q : Matrix (Fin n) (Fin n) D) =
      Matrix.rectDiagonal m n d)
    (b : Fin m → D) :
    (∃ x : Fin n → D, A *ᵥ x = b) ↔
      (∀ (i : Fin m) (hi : (i : ℕ) < r),
        d ⟨i, hi⟩ ∣ ((P : Matrix (Fin m) (Fin m) D) *ᵥ b) i) ∧
      (∀ i : Fin m, r ≤ (i : ℕ) → ((P : Matrix (Fin m) (Fin m) D) *ᵥ b) i = 0) := by
  have htrans : (∃ x : Fin n → D, A *ᵥ x = b) ↔
      ∃ y : Fin n → D, Matrix.rectDiagonal m n d *ᵥ y = (P : Matrix (Fin m) (Fin m) D) *ᵥ b := by
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(↑Q⁻¹ : Matrix (Fin n) (Fin n) D) *ᵥ x, ?_⟩
      rw [← hSNF]
      simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    · rintro ⟨y, hy⟩
      refine ⟨(Q : Matrix (Fin n) (Fin n) D) *ᵥ y, ?_⟩
      have hPy : (P : Matrix (Fin m) (Fin m) D) *ᵥ (A *ᵥ ((Q : Matrix (Fin n) (Fin n) D) *ᵥ y)) =
          (P : Matrix (Fin m) (Fin m) D) *ᵥ b := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hSNF, hy]
      calc
        A *ᵥ ((Q : Matrix (Fin n) (Fin n) D) *ᵥ y)
            = ((↑P⁻¹ : Matrix (Fin m) (Fin m) D) * (P : Matrix (Fin m) (Fin m) D)) *ᵥ
                (A *ᵥ ((Q : Matrix (Fin n) (Fin n) D) *ᵥ y)) := by simp
        _ = (↑P⁻¹ : Matrix (Fin m) (Fin m) D) *ᵥ
              ((P : Matrix (Fin m) (Fin m) D) *ᵥ (A *ᵥ ((Q : Matrix (Fin n) (Fin n) D) *ᵥ y))) := by
            rw [← Matrix.mulVec_mulVec]
        _ = (↑P⁻¹ : Matrix (Fin m) (Fin m) D) *ᵥ ((P : Matrix (Fin m) (Fin m) D) *ᵥ b) := by
            rw [hPy]
        _ = b := by simp
  rw [htrans]
  constructor
  · rintro ⟨y, hy⟩
    rw [← hy]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [Matrix.rectDiagonal_mulVec_apply, dite_eq_left ⟨hi, lt_of_lt_of_le hi hrn⟩]
      exact dvd_mul_right _ _
    · rw [Matrix.rectDiagonal_mulVec_apply]
      have hnot : ¬ ((i : ℕ) < r ∧ (i : ℕ) < n) := fun h ↦ by omega
      exact dite_eq_right hnot
  · rintro ⟨hdvd, hzero⟩
    choose c hc using fun t : Fin r ↦ hdvd (Fin.castLE hrm t) t.isLt
    refine ⟨fun j ↦ if hj : (j : ℕ) < r then c ⟨j, hj⟩ else 0, ?_⟩
    ext i
    rw [Matrix.rectDiagonal_mulVec_apply]
    by_cases hi : (i : ℕ) < r
    · have hin : (i : ℕ) < n := lt_of_lt_of_le hi hrn
      rw [dite_eq_left ⟨hi, hin⟩]
      simp only [hi, dite_true]
      exact (hc ⟨i, hi⟩).symm
    · have hnot : ¬ ((i : ℕ) < r ∧ (i : ℕ) < n) := fun h ↦ hi h.1
      rw [dite_eq_right hnot]
      exact (hzero i (Nat.le_of_not_lt hi)).symm


end arxiv_2604_08166

end Papers
