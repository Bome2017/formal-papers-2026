module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lebedev, "Quaternary Legendre Pairs
   of Lengths 42, 46, 52, 58, 66, 72, and 80", arXiv:2609.04589,
   https://arxiv.org/abs/2609.04589. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LegendrePair.Quaternary
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

import Mathlib.Tactic.LinearCombination

/-!
# Quaternary and Binary Hadamard Matrices from Quaternary Legendre Pairs

Formalization of the Kotsireas–Winterhof Hadamard matrix constructions cited in Nikita Lebedev,
*Quaternary Legendre Pairs of Lengths 42, 46, 52, 58, 66, 72, and 80* (`arXiv:2609.04589`,
Sections 1 and 2):

1. **Quaternary Hadamard matrices of order `2 * ℓ + 2`**: given a normalized even-length
   quaternary Legendre pair `(A, B)` on `ZMod ℓ` (`∑ j, A j = 0`, `∑ j, B j = 1 + i`), the
   bordered circulant block matrix `quaternaryHadamardMatrix A B` of order `2 * ℓ + 2` over
   `GaussianInt` is Hadamard (`Matrix.IsHadamard`), yielding quaternary Hadamard matrices over
   both `GaussianInt` and `ℂ` (with fourth-root entries) for every even-length qLP.
2. **Binary Hadamard matrices of order `2 * n`**: replacing each entry `z : GaussianInt` of any
   quaternary Hadamard matrix `H` of order `n` by the `2 × 2` signed-Gray integer block yields a
   binary Hadamard matrix `binaryHadamardOfQuaternary H` of order `2 * n` over `ℤ` (and hence over
   `ℝ` and `ℂ`), yielding binary Hadamard matrices of order `4 * ℓ + 4` from every even-length qLP.

## Main declarations

* `Papers.arxiv_2609_04589.quaternaryHadamardBlock`,
  `Papers.arxiv_2609_04589.quaternaryHadamardMatrix`
* `Papers.arxiv_2609_04589.isHadamard_quaternaryHadamardMatrix`
* `Papers.arxiv_2609_04589.exists_quaternaryHadamard_of_isQuaternaryLegendrePair`
* `Papers.arxiv_2609_04589.isHadamard_map_toComplex_quaternaryHadamardMatrix`
* `Papers.arxiv_2609_04589.exists_complex_quaternaryHadamard_of_isQuaternaryLegendrePair`
* `Papers.arxiv_2609_04589.binaryHadamardBlock`,
  `Papers.arxiv_2609_04589.binaryHadamardOfQuaternary`
* `Papers.arxiv_2609_04589.isHadamard_binaryHadamardOfQuaternary`
* `Papers.arxiv_2609_04589.exists_binaryHadamard_of_isQuaternaryLegendrePair`
* `Papers.arxiv_2609_04589.isHadamard_map_intCast_real`,
  `Papers.arxiv_2609_04589.isHadamard_map_intCast_complex`,
  `Papers.arxiv_2609_04589.exists_real_binaryHadamard_of_isQuaternaryLegendrePair`,
  `Papers.arxiv_2609_04589.exists_complex_binaryHadamard_of_isQuaternaryLegendrePair`

## Source correspondence

* `main.tex` (Section 1, lines 81–83; Section 2, lines 202–206):
  - Construction of quaternary Hadamard matrices of order `2 * ℓ + 2` and binary Hadamard
    matrices of order `4 * ℓ + 4` from even-length quaternary Legendre pairs.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset ZMod Matrix

namespace Papers.arxiv_2609_04589

/-! ### Generic `⋆`-Homomorphism Transport and Index Helpers -/

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma isHadamard_map_starRingHom {n R S : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] [StarRing R] [Semiring S] [StarRing S]
    (f : R →+* S) (hf : ∀ r, f (star r) = star (f r)) {H : Matrix n n R}
    (hH : H.IsHadamard) : (H.map f).IsHadamard := by
  have hconj : (H.map f)ᴴ = Hᴴ.map f := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, hf]
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · have hmem := hH.apply_mem i j
    rw [Unitary.mem_iff] at hmem ⊢
    refine ⟨?_, ?_⟩
    · rw [Matrix.map_apply, ← hf, ← map_mul, hmem.1, map_one]
    · rw [Matrix.map_apply, ← hf, ← map_mul, hmem.2, map_one]
  · rw [hconj, ← Matrix.map_mul, hH.mul_conjTranspose]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  · rw [hconj, ← Matrix.map_mul, hH.conjTranspose_mul]
    ext i j
    by_cases hij : i = j <;> simp [hij]

/-! ### Part 1: Quaternary Hadamard Matrix of Order `2 * ℓ + 2` -/

/-- Canonical equivalence between `Bool` and `Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Canonical equivalence `(Fin 2 ⊕ (Bool × ZMod ℓ)) ≃ Fin (2 * ℓ + 2)` for `[NeZero ℓ]`. -/
def quaternaryHadamardEquiv (ℓ : ℕ) [NeZero ℓ] :
    Fin 2 ⊕ (Bool × ZMod ℓ) ≃ Fin (2 * ℓ + 2) :=
  ((Equiv.refl (Fin 2)).sumCongr
    ((Equiv.prodCongr boolEquivFin2 (ZMod.finEquiv ℓ).toEquiv.symm).trans finProdFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_comm 2 (2 * ℓ))))

/-- Block-form Kotsireas–Winterhof quaternary Hadamard matrix indexed by
`Fin 2 ⊕ (Bool × ZMod ℓ)` for sequences `A B : ZMod ℓ → GaussianInt`. -/
def quaternaryHadamardBlock {ℓ : ℕ} (A B : ZMod ℓ → GaussianInt) :
    Matrix (Fin 2 ⊕ (Bool × ZMod ℓ)) (Fin 2 ⊕ (Bool × ZMod ℓ)) GaussianInt :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl a, Sum.inl b => if a = 0 then 1 else if b = 0 then 1 else -1
    | Sum.inl a, Sum.inr (b, _) =>
      if a = 0 then 1 else if b then ⟨0, -1⟩ else ⟨0, 1⟩
    | Sum.inr (b, _), Sum.inl a =>
      if b then (if a = 0 then ⟨0, 1⟩ else -1) else (if a = 0 then ⟨0, -1⟩ else -1)
    | Sum.inr (false, i), Sum.inr (false, j) => A (j - i)
    | Sum.inr (false, i), Sum.inr (true, j) => B (j - i)
    | Sum.inr (true, i), Sum.inr (false, j) => star (B (i - j))
    | Sum.inr (true, i), Sum.inr (true, j) => -(star (A (i - j)))

theorem quaternaryHadamardBlock_def {ℓ : ℕ} (A B : ZMod ℓ → GaussianInt) :
    quaternaryHadamardBlock A B =
      Matrix.of fun r c ↦ match r, c with
        | Sum.inl a, Sum.inl b => if a = 0 then 1 else if b = 0 then 1 else -1
        | Sum.inl a, Sum.inr (b, _) =>
          if a = 0 then 1 else if b then ⟨0, -1⟩ else ⟨0, 1⟩
        | Sum.inr (b, _), Sum.inl a =>
          if b then (if a = 0 then ⟨0, 1⟩ else -1) else (if a = 0 then ⟨0, -1⟩ else -1)
        | Sum.inr (false, i), Sum.inr (false, j) => A (j - i)
        | Sum.inr (false, i), Sum.inr (true, j) => B (j - i)
        | Sum.inr (true, i), Sum.inr (false, j) => star (B (i - j))
        | Sum.inr (true, i), Sum.inr (true, j) => -(star (A (i - j))) := by
  rfl

@[simp, grind =]
theorem quaternaryHadamardBlock_inl_inl_zero_zero {ℓ : ℕ} (A B : ZMod ℓ → GaussianInt) :
    quaternaryHadamardBlock A B (Sum.inl 0) (Sum.inl 0) = 1 := by
  rfl

@[simp, grind =]
theorem quaternaryHadamardBlock_inl_inl_zero_one {ℓ : ℕ} (A B : ZMod ℓ → GaussianInt) :
    quaternaryHadamardBlock A B (Sum.inl 0) (Sum.inl 1) = 1 := by
  rfl

@[simp, grind =]
theorem quaternaryHadamardBlock_inl_inl_one_zero {ℓ : ℕ} (A B : ZMod ℓ → GaussianInt) :
    quaternaryHadamardBlock A B (Sum.inl 1) (Sum.inl 0) = 1 := by
  rfl

@[simp, grind =]
theorem quaternaryHadamardBlock_inl_inl_one_one {ℓ : ℕ} (A B : ZMod ℓ → GaussianInt) :
    quaternaryHadamardBlock A B (Sum.inl 1) (Sum.inl 1) = -1 := by
  rfl

@[simp, grind =]
theorem quaternaryHadamardBlock_inl_zero_inr {ℓ : ℕ} (A B : ZMod ℓ → GaussianInt)
    (b : Bool) (j : ZMod ℓ) :
    quaternaryHadamardBlock A B (Sum.inl 0) (Sum.inr (b, j)) = 1 := by
  rfl

@[simp, grind =]
theorem quaternaryHadamardBlock_inl_one_inr_false {ℓ : ℕ} (A B : ZMod ℓ → GaussianInt)
    (j : ZMod ℓ) :
    quaternaryHadamardBlock A B (Sum.inl 1) (Sum.inr (false, j)) = ⟨0, 1⟩ := by
  rfl

@[simp, grind =]
theorem quaternaryHadamardBlock_inl_one_inr_true {ℓ : ℕ} (A B : ZMod ℓ → GaussianInt)
    (j : ZMod ℓ) :
    quaternaryHadamardBlock A B (Sum.inl 1) (Sum.inr (true, j)) = ⟨0, -1⟩ := by
  rfl

@[simp, grind =]
theorem quaternaryHadamardBlock_inr_false_inl_zero {ℓ : ℕ} (A B : ZMod ℓ → GaussianInt)
    (i : ZMod ℓ) :
    quaternaryHadamardBlock A B (Sum.inr (false, i)) (Sum.inl 0) = ⟨0, -1⟩ := by
  rfl

@[simp, grind =]
theorem quaternaryHadamardBlock_inr_false_inl_one {ℓ : ℕ} (A B : ZMod ℓ → GaussianInt)
    (i : ZMod ℓ) :
    quaternaryHadamardBlock A B (Sum.inr (false, i)) (Sum.inl 1) = -1 := by
  rfl

@[simp, grind =]
theorem quaternaryHadamardBlock_inr_true_inl_zero {ℓ : ℕ} (A B : ZMod ℓ → GaussianInt)
    (i : ZMod ℓ) :
    quaternaryHadamardBlock A B (Sum.inr (true, i)) (Sum.inl 0) = ⟨0, 1⟩ := by
  rfl

@[simp, grind =]
theorem quaternaryHadamardBlock_inr_true_inl_one {ℓ : ℕ} (A B : ZMod ℓ → GaussianInt)
    (i : ZMod ℓ) :
    quaternaryHadamardBlock A B (Sum.inr (true, i)) (Sum.inl 1) = -1 := by
  rfl

@[simp, grind =]
theorem quaternaryHadamardBlock_inr_false_inr_false {ℓ : ℕ} (A B : ZMod ℓ → GaussianInt)
    (i j : ZMod ℓ) :
    quaternaryHadamardBlock A B (Sum.inr (false, i)) (Sum.inr (false, j)) = A (j - i) := by
  rfl

@[simp, grind =]
theorem quaternaryHadamardBlock_inr_false_inr_true {ℓ : ℕ} (A B : ZMod ℓ → GaussianInt)
    (i j : ZMod ℓ) :
    quaternaryHadamardBlock A B (Sum.inr (false, i)) (Sum.inr (true, j)) = B (j - i) := by
  rfl

@[simp, grind =]
theorem quaternaryHadamardBlock_inr_true_inr_false {ℓ : ℕ} (A B : ZMod ℓ → GaussianInt)
    (i j : ZMod ℓ) :
    quaternaryHadamardBlock A B (Sum.inr (true, i)) (Sum.inr (false, j)) =
      star (B (i - j)) := by
  rfl

@[simp, grind =]
theorem quaternaryHadamardBlock_inr_true_inr_true {ℓ : ℕ} (A B : ZMod ℓ → GaussianInt)
    (i j : ZMod ℓ) :
    quaternaryHadamardBlock A B (Sum.inr (true, i)) (Sum.inr (true, j)) =
      -(star (A (i - j))) := by
  rfl

/-- Kotsireas–Winterhof quaternary Hadamard matrix of order `2 * ℓ + 2` over `GaussianInt` built
from two sequences `A B : ZMod ℓ → GaussianInt`. -/
def quaternaryHadamardMatrix {ℓ : ℕ} [NeZero ℓ] (A B : ZMod ℓ → GaussianInt) :
    Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) GaussianInt :=
  Matrix.reindex (quaternaryHadamardEquiv ℓ) (quaternaryHadamardEquiv ℓ)
    (quaternaryHadamardBlock A B)

theorem quaternaryHadamardMatrix_def {ℓ : ℕ} [NeZero ℓ] (A B : ZMod ℓ → GaussianInt) :
    quaternaryHadamardMatrix A B =
      Matrix.reindex (quaternaryHadamardEquiv ℓ) (quaternaryHadamardEquiv ℓ)
        (quaternaryHadamardBlock A B) := by
  rfl

@[simp, grind =]
theorem quaternaryHadamardMatrix_apply {ℓ : ℕ} [NeZero ℓ] (A B : ZMod ℓ → GaussianInt)
    (r c : Fin (2 * ℓ + 2)) :
    quaternaryHadamardMatrix A B r c =
      quaternaryHadamardBlock A B ((quaternaryHadamardEquiv ℓ).symm r)
        ((quaternaryHadamardEquiv ℓ).symm c) := by
  rfl

private lemma isRegular_natCast_gaussianInt {k : ℕ} (hk : k ≠ 0) :
    IsRegular (k : GaussianInt) := by
  have hkC : ((k : GaussianInt) : ℂ) ≠ 0 := by
    rw [map_natCast GaussianInt.toComplex]
    exact Nat.cast_ne_zero.mpr hk
  refine ⟨fun x y hxy ↦ GaussianInt.toComplex_inj.mp ?_,
      fun x y hxy ↦ GaussianInt.toComplex_inj.mp ?_⟩
  · have hC := congrArg GaussianInt.toComplex hxy
    simp only [map_mul] at hC
    exact mul_left_cancel₀ hkC hC
  · have hC := congrArg GaussianInt.toComplex hxy
    simp only [map_mul] at hC
    exact mul_right_cancel₀ hkC hC

private lemma sum_sub_right_zmod {ℓ : ℕ} [NeZero ℓ] (f : ZMod ℓ → GaussianInt) (i : ZMod ℓ) :
    ∑ j : ZMod ℓ, f (j - i) = ∑ j : ZMod ℓ, f j :=
  Equiv.sum_comp (Equiv.subRight i) f

private lemma sum_sub_left_zmod {ℓ : ℕ} [NeZero ℓ] (f : ZMod ℓ → GaussianInt) (i : ZMod ℓ) :
    ∑ j : ZMod ℓ, f (i - j) = ∑ j : ZMod ℓ, f j :=
  Equiv.sum_comp (Equiv.subLeft i) f

private lemma sum_mul_star_sub_right {ℓ : ℕ} [NeZero ℓ] (X : ZMod ℓ → GaussianInt)
    (i i' : ZMod ℓ) :
    ∑ j : ZMod ℓ, X (j - i) * star (X (j - i')) = Function.periodicAutocorr X (i - i') := by
  rw [Function.periodicAutocorr_apply]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ ?_
  change X (j - i) * star (X (j - i')) = X (j - i) * star (X ((j - i) + (i - i')))
  rw [show (j - i) + (i - i') = j - i' by ring]

private lemma sum_star_sub_left_mul {ℓ : ℕ} [NeZero ℓ] (X : ZMod ℓ → GaussianInt)
    (i i' : ZMod ℓ) :
    ∑ j : ZMod ℓ, star (X (i - j)) * X (i' - j) = Function.periodicAutocorr X (i - i') := by
  rw [Function.periodicAutocorr_apply]
  refine Fintype.sum_equiv (Equiv.subLeft i') _ _ fun j ↦ ?_
  change star (X (i - j)) * X (i' - j) = X (i' - j) * star (X ((i' - j) + (i - i')))
  rw [mul_comm, show (i' - j) + (i - i') = i - j by ring]

private lemma sum_cross_sub_cancel {ℓ : ℕ} [NeZero ℓ] (A B : ZMod ℓ → GaussianInt)
    (i i' : ZMod ℓ) :
    ∑ j : ZMod ℓ, (A (j - i) * B (i' - j) - B (j - i) * A (i' - j)) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  refine Fintype.sum_equiv (Equiv.subLeft (i + i')) _ _ fun j ↦ ?_
  change A (j - i) * B (i' - j) = B ((i + i' - j) - i) * A (i' - (i + i' - j))
  have h1 : (i + i' - j) - i = i' - j := by ring
  have h2 : i' - (i + i' - j) = j - i := by ring
  rw [h1, h2, mul_comm]

private lemma sum_block_expand {ℓ : ℕ} [NeZero ℓ]
    (f : Fin 2 ⊕ (Bool × ZMod ℓ) → GaussianInt) :
    ∑ c : Fin 2 ⊕ (Bool × ZMod ℓ), f c =
      f (Sum.inl 0) + f (Sum.inl 1) +
        ((∑ j : ZMod ℓ, f (Sum.inr (false, j))) + ∑ j : ZMod ℓ, f (Sum.inr (true, j))) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_prod_type, Fintype.sum_bool,
    add_comm (∑ j : ZMod ℓ, f (Sum.inr (true, j)))]

private lemma neg_mem_unitary {u : GaussianInt} (hu : u ∈ unitary GaussianInt) :
    -u ∈ unitary GaussianInt := by
  rw [GaussianInt.mem_unitary_iff] at hu ⊢
  rcases hu with rfl | rfl | rfl | rfl <;> decide

private lemma quatBlock_apply_mem_unitary {ℓ : ℕ} {A B : ZMod ℓ → GaussianInt}
    (hA : ∀ j, A j ∈ unitary GaussianInt) (hB : ∀ j, B j ∈ unitary GaussianInt)
    (r c : Fin 2 ⊕ (Bool × ZMod ℓ)) :
    quaternaryHadamardBlock A B r c ∈ unitary GaussianInt := by
  rcases r with a | ⟨b₁, i⟩ <;> rcases c with b | ⟨b₂, j⟩
  · rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      simp [GaussianInt.mem_unitary_iff]
  · rcases fin2_cases a with rfl | rfl <;> cases b₂ <;> simp [GaussianInt.mem_unitary_iff]
  · cases b₁ <;> rcases fin2_cases b with rfl | rfl <;> simp [GaussianInt.mem_unitary_iff]
  · cases b₁ <;> cases b₂
    · exact hA (j - i)
    · exact hB (j - i)
    · exact Unitary.star_mem (hB (i - j))
    · exact neg_mem_unitary (Unitary.star_mem (hA (i - j)))

private lemma quatBlock_mul_conjTranspose_entry {ℓ : ℕ} [NeZero ℓ]
    {A B : ZMod ℓ → GaussianInt} (hAB : ZMod.IsQuaternaryLegendrePair A B)
    (hA0 : (∑ j, A j) = 0) (hB0 : (∑ j, B j) = ⟨1, 1⟩)
    (r s : Fin 2 ⊕ (Bool × ZMod ℓ)) :
    (quaternaryHadamardBlock A B * (quaternaryHadamardBlock A B)ᴴ) r s =
      if r = s then ((2 * ℓ + 2 : ℕ) : GaussianInt) else 0 := by
  have mul_conj_apply (r s : Fin 2 ⊕ (Bool × ZMod ℓ)) :
      (quaternaryHadamardBlock A B * (quaternaryHadamardBlock A B)ᴴ) r s =
        ∑ c, quaternaryHadamardBlock A B r c * star (quaternaryHadamardBlock A B s c) := by
    simp [Matrix.mul_apply]
  have upper : ∀ r s : Fin 2 ⊕ (Bool × ZMod ℓ),
      (match r, s with
      | Sum.inl 0, _ => True
      | Sum.inl 1, Sum.inl 1 => True
      | Sum.inl 1, Sum.inr _ => True
      | Sum.inr (false, _), Sum.inr _ => True
      | Sum.inr (true, _), Sum.inr (true, _) => True
      | _, _ => False) →
      (quaternaryHadamardBlock A B * (quaternaryHadamardBlock A B)ᴴ) r s =
        if r = s then ((2 * ℓ + 2 : ℕ) : GaussianInt) else 0 := by
    intro r s hcond
    rw [mul_conj_apply, sum_block_expand]
    rcases r with a | ⟨b₁, i⟩
    · rcases fin2_cases a with rfl | rfl
      · rcases s with b | ⟨b₂, i'⟩
        · rcases fin2_cases b with rfl | rfl
          · simp only [quaternaryHadamardBlock_inl_inl_zero_zero,
              quaternaryHadamardBlock_inl_inl_zero_one, quaternaryHadamardBlock_inl_zero_inr,
              star_one, mul_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_one,
              ↓reduceIte]
            norm_cast
            ring
          · simp only [quaternaryHadamardBlock_inl_inl_zero_zero,
              quaternaryHadamardBlock_inl_inl_zero_one, quaternaryHadamardBlock_inl_inl_one_zero,
              quaternaryHadamardBlock_inl_inl_one_one, quaternaryHadamardBlock_inl_zero_inr,
              quaternaryHadamardBlock_inl_one_inr_false, quaternaryHadamardBlock_inl_one_inr_true,
              one_mul, star_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
              Sum.inl.injEq, Fin.isValue, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ↓reduceIte]
            have hst1 : star (⟨0, 1⟩ : GaussianInt) = ⟨0, -1⟩ := by decide
            have hst2 : star (⟨0, -1⟩ : GaussianInt) = ⟨0, 1⟩ := by decide
            have hst3 : star (-1 : GaussianInt) = -1 := by decide
            rw [hst1, hst2, hst3]
            ext <;> simp
        · cases b₂
          · simp only [quaternaryHadamardBlock_inl_inl_zero_zero,
              quaternaryHadamardBlock_inl_inl_zero_one, quaternaryHadamardBlock_inr_false_inl_zero,
              quaternaryHadamardBlock_inr_false_inl_one, quaternaryHadamardBlock_inl_zero_inr,
              quaternaryHadamardBlock_inr_false_inr_false,
              quaternaryHadamardBlock_inr_false_inr_true, one_mul, reduceCtorEq, ↓reduceIte]
            simp_rw [← star_sum, sum_sub_right_zmod, hA0, hB0]
            decide
          · simp only [quaternaryHadamardBlock_inl_inl_zero_zero,
              quaternaryHadamardBlock_inl_inl_zero_one, quaternaryHadamardBlock_inr_true_inl_zero,
              quaternaryHadamardBlock_inr_true_inl_one, quaternaryHadamardBlock_inl_zero_inr,
              quaternaryHadamardBlock_inr_true_inr_false,
              quaternaryHadamardBlock_inr_true_inr_true, one_mul, star_star, star_neg,
              Finset.sum_neg_distrib, reduceCtorEq, ↓reduceIte]
            rw [sum_sub_left_zmod B i', sum_sub_left_zmod A i', hA0, hB0]
            decide
      · rcases s with b | ⟨b₂, i'⟩
        · rcases fin2_cases b with rfl | rfl
          · exact False.elim hcond
          · simp only [quaternaryHadamardBlock_inl_inl_one_zero,
              quaternaryHadamardBlock_inl_inl_one_one, quaternaryHadamardBlock_inl_one_inr_false,
              quaternaryHadamardBlock_inl_one_inr_true, Finset.sum_const, Finset.card_univ,
              ZMod.card, nsmul_eq_mul, ↓reduceIte]
            have h1 : (⟨0, 1⟩ : GaussianInt) * star ⟨0, 1⟩ = 1 := by decide
            have h2 : (⟨0, -1⟩ : GaussianInt) * star ⟨0, -1⟩ = 1 := by decide
            have h3 : (-1 : GaussianInt) * star (-1 : GaussianInt) = 1 := by decide
            rw [h1, h2, h3]
            norm_cast
            ring
        · cases b₂
          · simp only [quaternaryHadamardBlock_inl_inl_one_zero,
              quaternaryHadamardBlock_inl_inl_one_one, quaternaryHadamardBlock_inr_false_inl_zero,
              quaternaryHadamardBlock_inr_false_inl_one, quaternaryHadamardBlock_inl_one_inr_false,
              quaternaryHadamardBlock_inl_one_inr_true,
              quaternaryHadamardBlock_inr_false_inr_false,
              quaternaryHadamardBlock_inr_false_inr_true, one_mul, ← Finset.mul_sum,
              reduceCtorEq, ↓reduceIte]
            have hstA : (∑ j : ZMod ℓ, star (A (j - i'))) = 0 := by
              rw [← star_sum, sum_sub_right_zmod, hA0, star_zero]
            have hstB : (∑ j : ZMod ℓ, star (B (j - i'))) = ⟨1, -1⟩ := by
              rw [← star_sum, sum_sub_right_zmod, hB0]; decide
            rw [hstA, hstB]
            decide
          · simp only [quaternaryHadamardBlock_inl_inl_one_zero,
              quaternaryHadamardBlock_inl_inl_one_one, quaternaryHadamardBlock_inr_true_inl_zero,
              quaternaryHadamardBlock_inr_true_inl_one, quaternaryHadamardBlock_inl_one_inr_false,
              quaternaryHadamardBlock_inl_one_inr_true,
              quaternaryHadamardBlock_inr_true_inr_false,
              quaternaryHadamardBlock_inr_true_inr_true, one_mul, star_star, star_neg,
              ← Finset.mul_sum, Finset.sum_neg_distrib, reduceCtorEq, ↓reduceIte]
            rw [sum_sub_left_zmod B i', sum_sub_left_zmod A i', hA0, hB0]
            decide
    · cases b₁
      · rcases s with b | ⟨b₂, i'⟩
        · exact False.elim hcond
        · cases b₂
          · simp only [quaternaryHadamardBlock_inr_false_inl_zero,
              quaternaryHadamardBlock_inr_false_inl_one,
              quaternaryHadamardBlock_inr_false_inr_false,
              quaternaryHadamardBlock_inr_false_inr_true, sum_mul_star_sub_right]
            have hfront : (⟨0, -1⟩ : GaussianInt) * star ⟨0, -1⟩ + (-1) * star (-1) = 2 := by
              decide
            rw [hfront]
            by_cases hii' : i = i'
            · subst hii'
              simp only [↓reduceIte, sub_self, hAB.periodicAutocorr_zero_add]
              norm_cast
              ring
            · simp only [Sum.inr.injEq, Prod.mk.injEq, true_and, hii', ↓reduceIte]
              rw [hAB.periodicAutocorr_add_eq (sub_ne_zero.mpr hii')]
              decide
          · simp only [quaternaryHadamardBlock_inr_false_inl_zero,
              quaternaryHadamardBlock_inr_false_inl_one,
              quaternaryHadamardBlock_inr_true_inl_zero,
              quaternaryHadamardBlock_inr_true_inl_one,
              quaternaryHadamardBlock_inr_false_inr_false,
              quaternaryHadamardBlock_inr_false_inr_true,
              quaternaryHadamardBlock_inr_true_inr_false,
              quaternaryHadamardBlock_inr_true_inr_true, star_star, star_neg, mul_neg,
              Finset.sum_neg_distrib, Sum.inr.injEq, Prod.mk.injEq, Bool.false_eq_true,
              false_and, ↓reduceIte]
            have hfront : (⟨0, -1⟩ : GaussianInt) * star ⟨0, 1⟩ + -(-1 * star (1 : GaussianInt)) =
                0 := by
              decide
            rw [hfront, zero_add, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
              sum_cross_sub_cancel]
      · rcases s with b | ⟨b₂, i'⟩
        · exact False.elim hcond
        · cases b₂
          · exact False.elim hcond
          · simp only [quaternaryHadamardBlock_inr_true_inl_zero,
              quaternaryHadamardBlock_inr_true_inl_one,
              quaternaryHadamardBlock_inr_true_inr_false,
              quaternaryHadamardBlock_inr_true_inr_true, star_star, star_neg, neg_mul, mul_neg,
              neg_neg, sum_star_sub_left_mul]
            have hfront : (⟨0, 1⟩ : GaussianInt) * star ⟨0, 1⟩ + 1 * star (1 : GaussianInt) =
                2 := by
              decide
            rw [hfront]
            by_cases hii' : i = i'
            · subst hii'
              simp only [↓reduceIte, sub_self, add_comm (Function.periodicAutocorr B 0),
                hAB.periodicAutocorr_zero_add]
              norm_cast
              ring
            · simp only [Sum.inr.injEq, Prod.mk.injEq, true_and, hii', ↓reduceIte]
              rw [add_comm (Function.periodicAutocorr B (i - i')),
                hAB.periodicAutocorr_add_eq (sub_ne_zero.mpr hii')]
              decide
  have hsymm : ∀ r s, (quaternaryHadamardBlock A B * (quaternaryHadamardBlock A B)ᴴ) s r =
      star ((quaternaryHadamardBlock A B * (quaternaryHadamardBlock A B)ᴴ) r s) := by
    intro r s
    calc (quaternaryHadamardBlock A B * (quaternaryHadamardBlock A B)ᴴ) s r
        = ((quaternaryHadamardBlock A B * (quaternaryHadamardBlock A B)ᴴ)ᴴ) s r := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = star ((quaternaryHadamardBlock A B * (quaternaryHadamardBlock A B)ᴴ) r s) := rfl
  rcases r with a | ⟨b₁, i⟩ <;> rcases s with b | ⟨b₂, i'⟩
  · rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · exact upper _ _ trivial
    · exact upper _ _ trivial
    · rw [hsymm]
      have h01 := upper (Sum.inl 0) (Sum.inl 1) trivial
      simp only [h01, Sum.inl.injEq, Fin.isValue, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
        ↓reduceIte, Fin.one_eq_zero_iff, star_zero]
    · exact upper _ _ trivial
  · rcases fin2_cases a with rfl | rfl
    · exact upper _ _ trivial
    · exact upper _ _ trivial
  · rw [hsymm]
    have hu := upper (Sum.inl b) (Sum.inr (b₁, i))
      (by rcases fin2_cases b with rfl | rfl <;> trivial)
    simpa [eq_comm] using congrArg star hu
  · cases b₁ <;> cases b₂
    · exact upper _ _ trivial
    · exact upper _ _ trivial
    · rw [hsymm]
      have hu := upper (Sum.inr (false, i')) (Sum.inr (true, i)) trivial
      simpa using congrArg star hu
    · exact upper _ _ trivial

/-- The block matrix `quaternaryHadamardBlock A B` is a Hadamard matrix over `GaussianInt`
whenever `(A, B)` is an even-length-normalized quaternary Legendre pair (`∑ j, A j = 0` and
`∑ j, B j = ⟨1, 1⟩`). -/
theorem isHadamard_quaternaryHadamardBlock {ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → GaussianInt}
    (hAB : ZMod.IsQuaternaryLegendrePair A B)
    (hA0 : (∑ j, A j) = 0) (hB0 : (∑ j, B j) = ⟨1, 1⟩) :
    (quaternaryHadamardBlock A B).IsHadamard := by
  refine Matrix.IsHadamard.of_mul_conjTranspose
    (quatBlock_apply_mem_unitary hAB.mem_unitary_left hAB.mem_unitary_right) ?_ ?_
  · refine Matrix.ext fun r s ↦ ?_
    rw [quatBlock_mul_conjTranspose_entry hAB hA0 hB0]
    have hcard : Fintype.card (Fin 2 ⊕ (Bool × ZMod ℓ)) = 2 * ℓ + 2 := by
      simp [Fintype.card_sum, Fintype.card_prod, ZMod.card]; ring
    rw [hcard]
    by_cases hrs : r = s <;> simp [hrs]
  · have hcard : Fintype.card (Fin 2 ⊕ (Bool × ZMod ℓ)) = 2 * ℓ + 2 := by
      simp [Fintype.card_sum, Fintype.card_prod, ZMod.card]; ring
    rw [hcard]
    exact isRegular_natCast_gaussianInt (by omega)

/-- The Kotsireas–Winterhof matrix `quaternaryHadamardMatrix A B` of order `2 * ℓ + 2` over
`GaussianInt` is a Hadamard matrix whenever `(A, B)` is a quaternary Legendre pair satisfying
`∑ j, A j = 0` and `∑ j, B j = ⟨1, 1⟩`. -/
theorem isHadamard_quaternaryHadamardMatrix {ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → GaussianInt}
    (hAB : ZMod.IsQuaternaryLegendrePair A B)
    (hA0 : (∑ j, A j) = 0) (hB0 : (∑ j, B j) = ⟨1, 1⟩) :
    (quaternaryHadamardMatrix A B).IsHadamard := by
  rw [quaternaryHadamardMatrix_def]
  exact (isHadamard_quaternaryHadamardBlock hAB hA0 hB0).reindex
    (quaternaryHadamardEquiv ℓ) (quaternaryHadamardEquiv ℓ)

/-- Every even-length quaternary Legendre pair `(A, B)` of length `ℓ` yields a quaternary Hadamard
matrix of order `2 * ℓ + 2` over `GaussianInt`. -/
theorem exists_quaternaryHadamard_of_isQuaternaryLegendrePair {ℓ : ℕ} [NeZero ℓ]
    (heven : Even ℓ) {A B : ZMod ℓ → GaussianInt} (hAB : ZMod.IsQuaternaryLegendrePair A B) :
    ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) GaussianInt, H.IsHadamard := by
  obtain ⟨A', B', _, hAB', hA', hB'⟩ := hAB.exists_qlpEquiv_normalized_even heven
  exact ⟨quaternaryHadamardMatrix A' B', isHadamard_quaternaryHadamardMatrix hAB' hA' hB'⟩

/-- Complex lift of `isHadamard_quaternaryHadamardMatrix`: mapping entries via
`GaussianInt.toComplex` yields a complex Hadamard matrix of order `2 * ℓ + 2`. -/
theorem isHadamard_map_toComplex_quaternaryHadamardMatrix {ℓ : ℕ} [NeZero ℓ]
    {A B : ZMod ℓ → GaussianInt} (hAB : ZMod.IsQuaternaryLegendrePair A B)
    (hA0 : (∑ j, A j) = 0) (hB0 : (∑ j, B j) = ⟨1, 1⟩) :
    ((quaternaryHadamardMatrix A B).map GaussianInt.toComplex).IsHadamard :=
  isHadamard_map_starRingHom GaussianInt.toComplex GaussianInt.toComplex_star
    (isHadamard_quaternaryHadamardMatrix hAB hA0 hB0)

/-- Every even-length quaternary Legendre pair `(A, B)` of length `ℓ` yields a fourth-root complex
Hadamard matrix `H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ` with `H i j ^ 4 = 1`. -/
theorem exists_complex_quaternaryHadamard_of_isQuaternaryLegendrePair {ℓ : ℕ} [NeZero ℓ]
    (heven : Even ℓ) {A B : ZMod ℓ → GaussianInt} (hAB : ZMod.IsQuaternaryLegendrePair A B) :
    ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ,
      H.IsHadamard ∧ ∀ i j, H i j ^ 4 = 1 := by
  obtain ⟨H, hH⟩ := exists_quaternaryHadamard_of_isQuaternaryLegendrePair heven hAB
  refine ⟨H.map GaussianInt.toComplex,
    isHadamard_map_starRingHom GaussianInt.toComplex GaussianInt.toComplex_star hH,
    fun i j ↦ ?_⟩
  rw [Matrix.map_apply, GaussianInt.toComplex_pow_four_eq_one_iff]
  exact hH.apply_mem i j

/-! ### Part 2: Binary Hadamard Matrix of Order `2 * n` from Quaternary Hadamard Matrix -/

/-- The `2 × 2` integer Gray-sign block matrix associated to `z : GaussianInt`:
`(0, 0) ↦ z.re + z.im`, `(0, 1) ↦ z.re - z.im`, `(1, 0) ↦ z.im - z.re`,
`(1, 1) ↦ z.re + z.im`. -/
def binaryHadamardBlock (z : GaussianInt) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun a b ↦
    if a = 0 then (if b = 0 then z.re + z.im else z.re - z.im)
    else (if b = 0 then z.im - z.re else z.re + z.im)

theorem binaryHadamardBlock_def (z : GaussianInt) :
    binaryHadamardBlock z =
      Matrix.of fun a b ↦
        if a = 0 then (if b = 0 then z.re + z.im else z.re - z.im)
        else (if b = 0 then z.im - z.re else z.re + z.im) := by
  rfl

@[simp, grind =]
theorem binaryHadamardBlock_zero_zero (z : GaussianInt) :
    binaryHadamardBlock z 0 0 = z.re + z.im := by
  rfl

@[simp, grind =]
theorem binaryHadamardBlock_zero_one (z : GaussianInt) :
    binaryHadamardBlock z 0 1 = z.re - z.im := by
  rfl

@[simp, grind =]
theorem binaryHadamardBlock_one_zero (z : GaussianInt) :
    binaryHadamardBlock z 1 0 = z.im - z.re := by
  rfl

@[simp, grind =]
theorem binaryHadamardBlock_one_one (z : GaussianInt) :
    binaryHadamardBlock z 1 1 = z.re + z.im := by
  rfl

/-- Canonical equivalence `(Fin n × Fin 2) ≃ Fin (2 * n)`. -/
def binaryHadamardEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

/-- Block matrix on `(Fin n × Fin 2)` obtained by replacing each entry `H i j` with
`binaryHadamardBlock (H i j)`. -/
def binaryHadamardBlockMatrix {n : ℕ} (H : Matrix (Fin n) (Fin n) GaussianInt) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℤ :=
  Matrix.of fun p q ↦ binaryHadamardBlock (H p.1 q.1) p.2 q.2

theorem binaryHadamardBlockMatrix_def {n : ℕ} (H : Matrix (Fin n) (Fin n) GaussianInt) :
    binaryHadamardBlockMatrix H =
      Matrix.of fun p q ↦ binaryHadamardBlock (H p.1 q.1) p.2 q.2 := by
  rfl

@[simp, grind =]
theorem binaryHadamardBlockMatrix_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) GaussianInt)
    (p q : Fin n × Fin 2) :
    binaryHadamardBlockMatrix H p q = binaryHadamardBlock (H p.1 q.1) p.2 q.2 := by
  rfl

/-- Binary integer Hadamard matrix of order `2 * n` obtained from a quaternary Hadamard matrix
`H` of order `n` over `GaussianInt`. -/
def binaryHadamardOfQuaternary {n : ℕ} (H : Matrix (Fin n) (Fin n) GaussianInt) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ :=
  Matrix.reindex (binaryHadamardEquiv n) (binaryHadamardEquiv n) (binaryHadamardBlockMatrix H)

theorem binaryHadamardOfQuaternary_def {n : ℕ} (H : Matrix (Fin n) (Fin n) GaussianInt) :
    binaryHadamardOfQuaternary H =
      Matrix.reindex (binaryHadamardEquiv n) (binaryHadamardEquiv n)
        (binaryHadamardBlockMatrix H) := by
  rfl

@[simp, grind =]
theorem binaryHadamardOfQuaternary_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) GaussianInt)
    (r c : Fin (2 * n)) :
    binaryHadamardOfQuaternary H r c =
      binaryHadamardBlockMatrix H ((binaryHadamardEquiv n).symm r)
        ((binaryHadamardEquiv n).symm c) := by
  rfl

private lemma binaryHadamardBlock_mem_unitary {z : GaussianInt} (hz : z ∈ unitary GaussianInt)
    (a b : Fin 2) : binaryHadamardBlock z a b ∈ unitary ℤ := by
  rw [GaussianInt.mem_unitary_iff] at hz
  rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
  rcases hz with rfl | rfl | rfl | rfl <;>
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> decide

private lemma binaryHadamardBlock_dot (z w : GaussianInt) (a₁ a₂ : Fin 2) :
    (∑ b : Fin 2, binaryHadamardBlock z a₁ b * binaryHadamardBlock w a₂ b) =
      if a₁ = a₂ then 2 * (z * star w).re
      else if a₁ = 0 then -(2 * (z * star w).im)
      else 2 * (z * star w).im := by
  rcases z with ⟨zr, zi⟩
  rcases w with ⟨wr, wi⟩
  have hstar : star ({ re := wr, im := wi } : GaussianInt) = ⟨wr, -wi⟩ := rfl
  rw [Fin.sum_univ_two, hstar]
  rcases fin2_cases a₁ with rfl | rfl <;> rcases fin2_cases a₂ with rfl | rfl <;>
    simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

private lemma isHadamard_binaryHadamardBlockMatrix {n : ℕ}
    {H : Matrix (Fin n) (Fin n) GaussianInt} (hH : H.IsHadamard) :
    (binaryHadamardBlockMatrix H).IsHadamard := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun p ↦ Fin.elim0 p.1, ?_, ?_⟩ <;> ext p <;> exact Fin.elim0 p.1
  · refine Matrix.IsHadamard.of_mul_conjTranspose
      (fun p q ↦ binaryHadamardBlock_mem_unitary (hH.apply_mem p.1 q.1) p.2 q.2) ?_ ?_
    · ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Matrix.conjTranspose_apply, star_trivial, binaryHadamardBlockMatrix_apply]
      have hswap :
          (∑ j : Fin n, ∑ b : Fin 2,
            binaryHadamardBlock (H i₁ j) a₁ b * binaryHadamardBlock (H i₂ j) a₂ b) =
          if a₁ = a₂ then 2 * ((H * Hᴴ) i₁ i₂).re
          else if a₁ = 0 then -(2 * ((H * Hᴴ) i₁ i₂).im)
          else 2 * ((H * Hᴴ) i₁ i₂).im := by
        simp_rw [binaryHadamardBlock_dot]
        have hre : (H * Hᴴ) i₁ i₂ = ∑ j : Fin n, H i₁ j * star (H i₂ j) := by
          simp [Matrix.mul_apply]
        let reHom : GaussianInt →+ ℤ := ⟨⟨Zsqrtd.re, Zsqrtd.re_zero⟩, Zsqrtd.re_add⟩
        let imHom : GaussianInt →+ ℤ := ⟨⟨Zsqrtd.im, Zsqrtd.im_zero⟩, Zsqrtd.im_add⟩
        rcases fin2_cases a₁ with rfl | rfl <;> rcases fin2_cases a₂ with rfl | rfl
        · simp only [↓reduceIte, ← Finset.mul_sum, hre]
          change 2 * (∑ j : Fin n, reHom (H i₁ j * star (H i₂ j))) =
            2 * reHom (∑ j : Fin n, H i₁ j * star (H i₂ j))
          rw [map_sum]
        · simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ↓reduceIte, Finset.sum_neg_distrib,
            ← Finset.mul_sum, hre]
          change -(2 * (∑ j : Fin n, imHom (H i₁ j * star (H i₂ j)))) =
            -(2 * imHom (∑ j : Fin n, H i₁ j * star (H i₂ j)))
          rw [map_sum]
        · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, ← Finset.mul_sum, hre]
          change 2 * (∑ j : Fin n, imHom (H i₁ j * star (H i₂ j))) =
            2 * imHom (∑ j : Fin n, H i₁ j * star (H i₂ j))
          rw [map_sum]
        · simp only [↓reduceIte, ← Finset.mul_sum, hre]
          change 2 * (∑ j : Fin n, reHom (H i₁ j * star (H i₂ j))) =
            2 * reHom (∑ j : Fin n, H i₁ j * star (H i₂ j))
          rw [map_sum]
      rw [hswap, hH.mul_conjTranspose]
      have hcard : Fintype.card (Fin n × Fin 2) = 2 * n := by simp [Fintype.card_prod, mul_comm]
      rw [hcard]
      have hre_nat : (Fintype.card (Fin n) : GaussianInt).re = n := by
        change (⟨⟨Zsqrtd.re, Zsqrtd.re_zero⟩, Zsqrtd.re_add⟩ : GaussianInt →+ ℤ)
          (Fintype.card (Fin n) : GaussianInt) = n
        rw [Fintype.card_fin, ← nsmul_one n, map_nsmul]
        change n • (1 : GaussianInt).re = (n : ℤ)
        simp
      have him_nat : (Fintype.card (Fin n) : GaussianInt).im = 0 := by
        change (⟨⟨Zsqrtd.im, Zsqrtd.im_zero⟩, Zsqrtd.im_add⟩ : GaussianInt →+ ℤ)
          (Fintype.card (Fin n) : GaussianInt) = 0
        rw [Fintype.card_fin, ← nsmul_one n, map_nsmul]
        change n • (1 : GaussianInt).im = 0
        simp
      by_cases hi : i₁ = i₂
      · subst hi
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hre_nat, him_nat,
          mul_zero, neg_zero]
        by_cases ha : a₁ = a₂
        · subst ha; simp
        · simp [ha, Prod.mk.injEq]
      · simp only [Matrix.smul_apply, Matrix.one_apply_ne hi, smul_zero, Zsqrtd.re_zero,
          Zsqrtd.im_zero, mul_zero, neg_zero, ite_self]
        simp [Prod.mk.injEq, hi]
    · have hcard : Fintype.card (Fin n × Fin 2) = 2 * n := by simp [Fintype.card_prod, mul_comm]
      rw [hcard]
      exact ⟨fun x y h ↦ mul_left_cancel₀ (by positivity) h,
        fun x y h ↦ mul_right_cancel₀ (by positivity) h⟩

/-- Doubling construction: replacing each entry of a quaternary Hadamard matrix `H` of order `n`
by its `2 × 2` signed-Gray integer block produces a binary Hadamard matrix
`binaryHadamardOfQuaternary H` of order `2 * n` over `ℤ`. -/
theorem isHadamard_binaryHadamardOfQuaternary {n : ℕ}
    {H : Matrix (Fin n) (Fin n) GaussianInt} (hH : H.IsHadamard) :
    (binaryHadamardOfQuaternary H).IsHadamard := by
  rw [binaryHadamardOfQuaternary_def]
  exact (isHadamard_binaryHadamardBlockMatrix hH).reindex
    (binaryHadamardEquiv n) (binaryHadamardEquiv n)

/-- Every even-length quaternary Legendre pair `(A, B)` of length `ℓ` yields a binary Hadamard
matrix of order `4 * ℓ + 4` over `ℤ`. -/
theorem exists_binaryHadamard_of_isQuaternaryLegendrePair {ℓ : ℕ} [NeZero ℓ]
    (heven : Even ℓ) {A B : ZMod ℓ → GaussianInt} (hAB : ZMod.IsQuaternaryLegendrePair A B) :
    ∃ K : Matrix (Fin (4 * ℓ + 4)) (Fin (4 * ℓ + 4)) ℤ, K.IsHadamard := by
  obtain ⟨H, hH⟩ := exists_quaternaryHadamard_of_isQuaternaryLegendrePair heven hAB
  let e : Fin (2 * (2 * ℓ + 2)) ≃ Fin (4 * ℓ + 4) := finCongr (by ring)
  exact ⟨Matrix.reindex e e (binaryHadamardOfQuaternary H),
    (isHadamard_binaryHadamardOfQuaternary hH).reindex e e⟩

/-- Casting an integer Hadamard matrix to `ℝ` preserves `Matrix.IsHadamard`. -/
theorem isHadamard_map_intCast_real {n : ℕ} {K : Matrix (Fin n) (Fin n) ℤ} (hK : K.IsHadamard) :
    (K.map (Int.cast : ℤ → ℝ)).IsHadamard :=
  isHadamard_map_starRingHom (Int.castRingHom ℝ) (fun _ ↦ rfl) hK

/-- Casting an integer Hadamard matrix to `ℂ` preserves `Matrix.IsHadamard`. -/
theorem isHadamard_map_intCast_complex {n : ℕ} {K : Matrix (Fin n) (Fin n) ℤ} (hK : K.IsHadamard) :
    (K.map (Int.cast : ℤ → ℂ)).IsHadamard :=
  isHadamard_map_starRingHom (Int.castRingHom ℂ) (fun k ↦ by simp) hK

/-- Every even-length quaternary Legendre pair `(A, B)` of length `ℓ` yields a real `±1`
Hadamard matrix of order `4 * ℓ + 4`. -/
theorem exists_real_binaryHadamard_of_isQuaternaryLegendrePair {ℓ : ℕ} [NeZero ℓ]
    (heven : Even ℓ) {A B : ZMod ℓ → GaussianInt} (hAB : ZMod.IsQuaternaryLegendrePair A B) :
    ∃ K : Matrix (Fin (4 * ℓ + 4)) (Fin (4 * ℓ + 4)) ℝ,
      K.IsHadamard ∧ ∀ i j, K i j = 1 ∨ K i j = -1 := by
  obtain ⟨K, hK⟩ := exists_binaryHadamard_of_isQuaternaryLegendrePair heven hAB
  refine ⟨K.map Int.cast, isHadamard_map_intCast_real hK, fun i j ↦ ?_⟩
  rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hK.apply_mem i j) with h1 | h1 <;>
    simp [h1]

/-- Every even-length quaternary Legendre pair `(A, B)` of length `ℓ` yields a complex `±1`
Hadamard matrix of order `4 * ℓ + 4`. -/
theorem exists_complex_binaryHadamard_of_isQuaternaryLegendrePair {ℓ : ℕ} [NeZero ℓ]
    (heven : Even ℓ) {A B : ZMod ℓ → GaussianInt} (hAB : ZMod.IsQuaternaryLegendrePair A B) :
    ∃ K : Matrix (Fin (4 * ℓ + 4)) (Fin (4 * ℓ + 4)) ℂ,
      K.IsHadamard ∧ ∀ i j, K i j = 1 ∨ K i j = -1 := by
  obtain ⟨K, hK⟩ := exists_binaryHadamard_of_isQuaternaryLegendrePair heven hAB
  refine ⟨K.map Int.cast, isHadamard_map_intCast_complex hK, fun i j ↦ ?_⟩
  rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hK.apply_mem i j) with h1 | h1 <;>
    simp [h1]

end Papers.arxiv_2609_04589
