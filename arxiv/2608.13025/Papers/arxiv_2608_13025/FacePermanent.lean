module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yair Lavi,
"A counterexample to the Foregger-Sinkhorn tie-point conjecture",
arXiv:2608.13025 (v1), https://arxiv.org/abs/2608.13025v1.
Original paper copyright (c) 2026 Yair Lavi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# The $8 \times 8$ Counterexample Support, Closed Face, and Permanent Identities

This module formalizes the $8 \times 8$ zero-one support matrix $D_8$, its six perfect matchings,
the six-parameter closed face $\Omega(D_8)$ of doubly stochastic matrices supported on $D_8$, the
bundle-invariant permanent formula on $\Omega(D_8)$, and the $7 \times 7$ permanental cofactor
along the symmetric diagonal family at the prescribed zero entry $(0, 4)$ (corresponding to
$(1, 5)$ in $1$-based indexing).

## Main declarations

* `Papers.arxiv_2608_13025.supportD8Set`: the $19$-element support set of $D_8$ in
  `Fin 8 × Fin 8`.
* `Papers.arxiv_2608_13025.supportD8`: the $8 \times 8$ zero-one real matrix $D_8$.
* `Papers.arxiv_2608_13025.matchingD8One` .. `Papers.arxiv_2608_13025.matchingD8Six`,
  `Papers.arxiv_2608_13025.matchingsD8`: the six perfect matchings of $D_8$ and their finset.
* `Papers.arxiv_2608_13025.forall_mem_supportD8Set_iff_mem_matchingsD8`: exact characterization
  of permutations supported on $D_8$.
* `Papers.arxiv_2608_13025.exists_mem_matchingsD8_of_mem_supportD8Set`: every support edge of
  $D_8$ belongs to one of the six perfect matchings.
* `Papers.arxiv_2608_13025.faceMatrix8`: the explicit $8 \times 8$ parameterization
  $A(a, b, c, d, z, h)$ of $\Omega(D_8)$.
* `Papers.arxiv_2608_13025.mem_doublyStochastic_and_support_le_supportD8_iff`: complete
  parameterization of the closed face $\Omega(D_8)$ of doubly stochastic matrices supported in
  $D_8$.
* `Papers.arxiv_2608_13025.permanent_faceMatrix8`: the bundle-invariant permanent identity on
  $\Omega(D_8)$.
* `Papers.arxiv_2608_13025.permanent_faceMatrix8_symm`: the degree-$7$ polynomial permanent
  formula along the symmetric diagonal $a = b = c = d = x / 2$, $z = h = (1 - x) / 2$.
* `Papers.arxiv_2608_13025.permanent_submatrix_zero_four_faceMatrix8_symm`: the factored
  permanent formula for the $7 \times 7$ minor deleting row $0$ and column $4$ along the symmetric
  diagonal.

## Source correspondence

* Section 1.1 (`D_8` display, lines 102--120): `Papers.arxiv_2608_13025.supportD8Set`,
  `Papers.arxiv_2608_13025.supportD8`, `Papers.arxiv_2608_13025.card_supportD8Set`,
  `Papers.arxiv_2608_13025.supportD8_zero_four`.
* Equation (2.1) and total-support union (lines 173--185):
  `Papers.arxiv_2608_13025.matchingD8One` .. `Papers.arxiv_2608_13025.matchingD8Six`,
  `Papers.arxiv_2608_13025.matchingsD8`, `Papers.arxiv_2608_13025.card_matchingsD8`,
  `Papers.arxiv_2608_13025.forall_mem_supportD8Set_iff_mem_matchingsD8`,
  `Papers.arxiv_2608_13025.forall_supportD8_ne_zero_iff_mem_matchingsD8`,
  `Papers.arxiv_2608_13025.exists_mem_matchingsD8_of_mem_supportD8Set`.
* Equations (3.1)--(3.2) (lines 241--293): `Papers.arxiv_2608_13025.faceMatrix8`,
  `Papers.arxiv_2608_13025.eq_of_faceMatrix8_eq`,
  `Papers.arxiv_2608_13025.mem_doublyStochastic_and_support_le_supportD8_iff`.
* Equation (3.5) and Equation (4.5) (lines 385--390, 575--578):
  `Papers.arxiv_2608_13025.permanent_faceMatrix8`,
  `Papers.arxiv_2608_13025.permanent_faceMatrix8_symm`.
* Equation (5.1) (lines 651--657):
  `Papers.arxiv_2608_13025.permanent_submatrix_zero_four_faceMatrix8`,
  `Papers.arxiv_2608_13025.permanent_submatrix_zero_four_faceMatrix8_symm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13025

open Matrix

/-! ### The $8 \times 8$ support matrix $D_8$ -/

/-- The $19$ zero-based positions `(i, j) : Fin 8 × Fin 8` of the $8 \times 8$ zero-one support
matrix $D_8$ with row strings
`11110000|10000010|01000010|00001110|00100001|00010001|00001001|00000101`. -/
def supportD8Set : Finset (Fin 8 × Fin 8) :=
  {(0, 0), (0, 1), (0, 2), (0, 3),
   (1, 0), (1, 6),
   (2, 1), (2, 6),
   (3, 4), (3, 5), (3, 6),
   (4, 2), (4, 7),
   (5, 3), (5, 7),
   (6, 4), (6, 7),
   (7, 5), (7, 7)}

theorem supportD8Set_def :
    supportD8Set =
      {(0, 0), (0, 1), (0, 2), (0, 3),
       (1, 0), (1, 6),
       (2, 1), (2, 6),
       (3, 4), (3, 5), (3, 6),
       (4, 2), (4, 7),
       (5, 3), (5, 7),
       (6, 4), (6, 7),
       (7, 5), (7, 7)} :=
  rfl

/-- The support set `supportD8Set` has cardinality $19$. -/
theorem card_supportD8Set : supportD8Set.card = 19 := by decide

/-- The $8 \times 8$ zero-one support matrix $D_8$ over `ℝ` whose entries equal $1$ on
`supportD8Set` and $0$ elsewhere. -/
def supportD8 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ supportD8Set then 1 else 0

theorem supportD8_def :
    supportD8 = Matrix.of fun i j ↦ if (i, j) ∈ supportD8Set then 1 else 0 :=
  rfl

@[simp, grind =]
theorem supportD8_apply (i j : Fin 8) :
    supportD8 i j = if (i, j) ∈ supportD8Set then 1 else 0 :=
  rfl

/-- Every entry of `supportD8` is nonnegative. -/
theorem supportD8_nonneg (i j : Fin 8) : 0 ≤ supportD8 i j := by
  rw [supportD8_apply]
  split_ifs <;> norm_num

@[grind =]
theorem supportD8_eq_zero_iff {i j : Fin 8} :
    supportD8 i j = 0 ↔ (i, j) ∉ supportD8Set := by
  rw [supportD8_apply]
  split_ifs with h <;> simp [h]

@[grind =]
theorem supportD8_ne_zero_iff {i j : Fin 8} :
    supportD8 i j ≠ 0 ↔ (i, j) ∈ supportD8Set := by
  rw [ne_eq, supportD8_eq_zero_iff, not_not]

@[grind =]
theorem supportD8_pos_iff {i j : Fin 8} :
    0 < supportD8 i j ↔ (i, j) ∈ supportD8Set := by
  rw [supportD8_apply]
  split_ifs with h <;> simp [h]

@[grind =]
theorem supportD8_eq_one_iff {i j : Fin 8} :
    supportD8 i j = 1 ↔ (i, j) ∈ supportD8Set := by
  rw [supportD8_apply]
  split_ifs with h <;> simp [h]

/-- Position `(0, 4)` (row $1$, column $5$ in $1$-based indexing) is a zero entry of $D_8$. -/
theorem supportD8_zero_four : supportD8 0 4 = 0 := by
  rw [supportD8_eq_zero_iff]
  decide

/-! ### Exhaustive perfect matchings of $D_8$ -/

/-- First perfect matching of $D_8$, corresponding to $1$-based column word `17253486`. -/
def matchingD8One : Equiv.Perm (Fin 8) where
  toFun := ![0, 6, 1, 4, 2, 3, 7, 5]
  invFun := ![0, 2, 4, 5, 3, 7, 1, 6]
  left_inv := by decide
  right_inv := by decide

/-- Second perfect matching of $D_8$, corresponding to $1$-based column word `17263458`. -/
def matchingD8Two : Equiv.Perm (Fin 8) where
  toFun := ![0, 6, 1, 5, 2, 3, 4, 7]
  invFun := ![0, 2, 4, 5, 6, 3, 1, 7]
  left_inv := by decide
  right_inv := by decide

/-- Third perfect matching of $D_8$, corresponding to $1$-based column word `21753486`. -/
def matchingD8Three : Equiv.Perm (Fin 8) where
  toFun := ![1, 0, 6, 4, 2, 3, 7, 5]
  invFun := ![1, 0, 4, 5, 3, 7, 2, 6]
  left_inv := by decide
  right_inv := by decide

/-- Fourth perfect matching of $D_8$, corresponding to $1$-based column word `21763458`. -/
def matchingD8Four : Equiv.Perm (Fin 8) where
  toFun := ![1, 0, 6, 5, 2, 3, 4, 7]
  invFun := ![1, 0, 4, 5, 6, 3, 2, 7]
  left_inv := by decide
  right_inv := by decide

/-- Fifth perfect matching of $D_8$, corresponding to $1$-based column word `31278456`. -/
def matchingD8Five : Equiv.Perm (Fin 8) where
  toFun := ![2, 0, 1, 6, 7, 3, 4, 5]
  invFun := ![1, 2, 0, 5, 6, 7, 3, 4]
  left_inv := by decide
  right_inv := by decide

/-- Sixth perfect matching of $D_8$, corresponding to $1$-based column word `41273856`. -/
def matchingD8Six : Equiv.Perm (Fin 8) where
  toFun := ![3, 0, 1, 6, 2, 7, 4, 5]
  invFun := ![1, 2, 4, 0, 6, 7, 3, 5]
  left_inv := by decide
  right_inv := by decide

@[simp, grind =]
theorem matchingD8One_apply (i : Fin 8) : matchingD8One i = ![0, 6, 1, 4, 2, 3, 7, 5] i := rfl

@[simp, grind =]
theorem matchingD8Two_apply (i : Fin 8) : matchingD8Two i = ![0, 6, 1, 5, 2, 3, 4, 7] i := rfl

@[simp, grind =]
theorem matchingD8Three_apply (i : Fin 8) : matchingD8Three i = ![1, 0, 6, 4, 2, 3, 7, 5] i := rfl

@[simp, grind =]
theorem matchingD8Four_apply (i : Fin 8) : matchingD8Four i = ![1, 0, 6, 5, 2, 3, 4, 7] i := rfl

@[simp, grind =]
theorem matchingD8Five_apply (i : Fin 8) : matchingD8Five i = ![2, 0, 1, 6, 7, 3, 4, 5] i := rfl

@[simp, grind =]
theorem matchingD8Six_apply (i : Fin 8) : matchingD8Six i = ![3, 0, 1, 6, 2, 7, 4, 5] i := rfl

/-- The finset of all six perfect matchings of $D_8$. -/
def matchingsD8 : Finset (Equiv.Perm (Fin 8)) :=
  {matchingD8One, matchingD8Two, matchingD8Three, matchingD8Four, matchingD8Five, matchingD8Six}

theorem matchingsD8_def :
    matchingsD8 =
      {matchingD8One, matchingD8Two, matchingD8Three,
        matchingD8Four, matchingD8Five, matchingD8Six} :=
  rfl

@[simp, grind =]
theorem mem_matchingsD8_iff {σ : Equiv.Perm (Fin 8)} :
    σ ∈ matchingsD8 ↔
      σ = matchingD8One ∨ σ = matchingD8Two ∨ σ = matchingD8Three ∨
        σ = matchingD8Four ∨ σ = matchingD8Five ∨ σ = matchingD8Six := by
  simp [matchingsD8]

/-- The six perfect matchings of $D_8$ are pairwise distinct, so `matchingsD8` has size $6$. -/
theorem card_matchingsD8 : matchingsD8.card = 6 := by decide

private lemma perm_fin8_eq_of_apply {σ τ : Equiv.Perm (Fin 8)}
    (h0 : σ 0 = τ 0) (h1 : σ 1 = τ 1) (h2 : σ 2 = τ 2) (h3 : σ 3 = τ 3)
    (h4 : σ 4 = τ 4) (h5 : σ 5 = τ 5) (h6 : σ 6 = τ 6) (h7 : σ 7 = τ 7) :
    σ = τ := by
  apply Equiv.ext
  intro i
  fin_cases i <;> assumption

private lemma row0_mem_supportD8Set_iff {j : Fin 8} :
    ((0 : Fin 8), j) ∈ supportD8Set ↔ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  revert j; decide

private lemma row1_mem_supportD8Set_iff {j : Fin 8} :
    ((1 : Fin 8), j) ∈ supportD8Set ↔ j = 0 ∨ j = 6 := by
  revert j; decide

private lemma row2_mem_supportD8Set_iff {j : Fin 8} :
    ((2 : Fin 8), j) ∈ supportD8Set ↔ j = 1 ∨ j = 6 := by
  revert j; decide

private lemma row3_mem_supportD8Set_iff {j : Fin 8} :
    ((3 : Fin 8), j) ∈ supportD8Set ↔ j = 4 ∨ j = 5 ∨ j = 6 := by
  revert j; decide

private lemma row4_mem_supportD8Set_iff {j : Fin 8} :
    ((4 : Fin 8), j) ∈ supportD8Set ↔ j = 2 ∨ j = 7 := by
  revert j; decide

private lemma row5_mem_supportD8Set_iff {j : Fin 8} :
    ((5 : Fin 8), j) ∈ supportD8Set ↔ j = 3 ∨ j = 7 := by
  revert j; decide

private lemma row6_mem_supportD8Set_iff {j : Fin 8} :
    ((6 : Fin 8), j) ∈ supportD8Set ↔ j = 4 ∨ j = 7 := by
  revert j; decide

private lemma row7_mem_supportD8Set_iff {j : Fin 8} :
    ((7 : Fin 8), j) ∈ supportD8Set ↔ j = 5 ∨ j = 7 := by
  revert j; decide

private lemma perm_ne_of_apply_eq {n : Type*} (σ : Equiv.Perm n) {i k : n} {v : n}
    (hik : i ≠ k) (hk : σ k = v) : σ i ≠ v := by
  intro hi
  exact hik (σ.injective (hi.trans hk.symm))

/-- A permutation of `Fin 8` selects a support entry of $D_8$ in every row if and only if it is
one of the six permutations in `matchingsD8`. -/
theorem forall_mem_supportD8Set_iff_mem_matchingsD8 (σ : Equiv.Perm (Fin 8)) :
    (∀ i : Fin 8, (i, σ i) ∈ supportD8Set) ↔ σ ∈ matchingsD8 := by
  constructor
  · intro h
    have h0 := row0_mem_supportD8Set_iff.mp (h 0)
    have h1 := row1_mem_supportD8Set_iff.mp (h 1)
    have h2 := row2_mem_supportD8Set_iff.mp (h 2)
    have h3 := row3_mem_supportD8Set_iff.mp (h 3)
    have h4 := row4_mem_supportD8Set_iff.mp (h 4)
    have h5 := row5_mem_supportD8Set_iff.mp (h 5)
    have h6 := row6_mem_supportD8Set_iff.mp (h 6)
    have h7 := row7_mem_supportD8Set_iff.mp (h 7)
    rw [mem_matchingsD8_iff]
    rcases h0 with s0 | s0 | s0 | s0
    · have s1 : σ 1 = 6 := h1.resolve_left (perm_ne_of_apply_eq σ (by decide) s0)
      have s2 : σ 2 = 1 := h2.resolve_right (perm_ne_of_apply_eq σ (by decide) s1)
      rcases h3 with s3 | s3 | s3
      · have s6 : σ 6 = 7 := h6.resolve_left (perm_ne_of_apply_eq σ (by decide) s3)
        have s4 : σ 4 = 2 := h4.resolve_right (perm_ne_of_apply_eq σ (by decide) s6)
        have s5 : σ 5 = 3 := h5.resolve_right (perm_ne_of_apply_eq σ (by decide) s6)
        have s7 : σ 7 = 5 := h7.resolve_right (perm_ne_of_apply_eq σ (by decide) s6)
        exact Or.inl (perm_fin8_eq_of_apply s0 s1 s2 s3 s4 s5 s6 s7)
      · have s7 : σ 7 = 7 := h7.resolve_left (perm_ne_of_apply_eq σ (by decide) s3)
        have s4 : σ 4 = 2 := h4.resolve_right (perm_ne_of_apply_eq σ (by decide) s7)
        have s5 : σ 5 = 3 := h5.resolve_right (perm_ne_of_apply_eq σ (by decide) s7)
        have s6 : σ 6 = 4 := h6.resolve_right (perm_ne_of_apply_eq σ (by decide) s7)
        exact Or.inr (Or.inl (perm_fin8_eq_of_apply s0 s1 s2 s3 s4 s5 s6 s7))
      · exact absurd s3 (perm_ne_of_apply_eq σ (by decide) s1)
    · have s2 : σ 2 = 6 := h2.resolve_left (perm_ne_of_apply_eq σ (by decide) s0)
      have s1 : σ 1 = 0 := h1.resolve_right (perm_ne_of_apply_eq σ (by decide) s2)
      rcases h3 with s3 | s3 | s3
      · have s6 : σ 6 = 7 := h6.resolve_left (perm_ne_of_apply_eq σ (by decide) s3)
        have s4 : σ 4 = 2 := h4.resolve_right (perm_ne_of_apply_eq σ (by decide) s6)
        have s5 : σ 5 = 3 := h5.resolve_right (perm_ne_of_apply_eq σ (by decide) s6)
        have s7 : σ 7 = 5 := h7.resolve_right (perm_ne_of_apply_eq σ (by decide) s6)
        exact Or.inr (Or.inr (Or.inl (perm_fin8_eq_of_apply s0 s1 s2 s3 s4 s5 s6 s7)))
      · have s7 : σ 7 = 7 := h7.resolve_left (perm_ne_of_apply_eq σ (by decide) s3)
        have s4 : σ 4 = 2 := h4.resolve_right (perm_ne_of_apply_eq σ (by decide) s7)
        have s5 : σ 5 = 3 := h5.resolve_right (perm_ne_of_apply_eq σ (by decide) s7)
        have s6 : σ 6 = 4 := h6.resolve_right (perm_ne_of_apply_eq σ (by decide) s7)
        exact Or.inr (Or.inr (Or.inr (Or.inl (perm_fin8_eq_of_apply s0 s1 s2 s3 s4 s5 s6 s7))))
      · exact absurd s3 (perm_ne_of_apply_eq σ (by decide) s2)
    · have s4 : σ 4 = 7 := h4.resolve_left (perm_ne_of_apply_eq σ (by decide) s0)
      have s5 : σ 5 = 3 := h5.resolve_right (perm_ne_of_apply_eq σ (by decide) s4)
      have s6 : σ 6 = 4 := h6.resolve_right (perm_ne_of_apply_eq σ (by decide) s4)
      have s7 : σ 7 = 5 := h7.resolve_right (perm_ne_of_apply_eq σ (by decide) s4)
      have s3 : σ 3 = 6 :=
        (h3.resolve_left (perm_ne_of_apply_eq σ (by decide) s6)).resolve_left
          (perm_ne_of_apply_eq σ (by decide) s7)
      have s1 : σ 1 = 0 := h1.resolve_right (perm_ne_of_apply_eq σ (by decide) s3)
      have s2 : σ 2 = 1 := h2.resolve_right (perm_ne_of_apply_eq σ (by decide) s3)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (perm_fin8_eq_of_apply s0 s1 s2 s3 s4 s5 s6 s7)))))
    · have s5 : σ 5 = 7 := h5.resolve_left (perm_ne_of_apply_eq σ (by decide) s0)
      have s4 : σ 4 = 2 := h4.resolve_right (perm_ne_of_apply_eq σ (by decide) s5)
      have s6 : σ 6 = 4 := h6.resolve_right (perm_ne_of_apply_eq σ (by decide) s5)
      have s7 : σ 7 = 5 := h7.resolve_right (perm_ne_of_apply_eq σ (by decide) s5)
      have s3 : σ 3 = 6 :=
        (h3.resolve_left (perm_ne_of_apply_eq σ (by decide) s6)).resolve_left
          (perm_ne_of_apply_eq σ (by decide) s7)
      have s1 : σ 1 = 0 := h1.resolve_right (perm_ne_of_apply_eq σ (by decide) s3)
      have s2 : σ 2 = 1 := h2.resolve_right (perm_ne_of_apply_eq σ (by decide) s3)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (perm_fin8_eq_of_apply s0 s1 s2 s3 s4 s5 s6 s7)))))
  · rw [mem_matchingsD8_iff]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- A permutation of `Fin 8` avoids every zero entry of `supportD8` if and only if it belongs to
`matchingsD8`. -/
theorem forall_supportD8_ne_zero_iff_mem_matchingsD8 (σ : Equiv.Perm (Fin 8)) :
    (∀ i : Fin 8, supportD8 i (σ i) ≠ 0) ↔ σ ∈ matchingsD8 := by
  simp_rw [supportD8_ne_zero_iff]
  exact forall_mem_supportD8Set_iff_mem_matchingsD8 σ

/-- The union of the six perfect matchings in `matchingsD8` covers all $19$ edges of
`supportD8Set`. -/
theorem exists_mem_matchingsD8_of_mem_supportD8Set :
    ∀ p ∈ supportD8Set, ∃ σ ∈ matchingsD8, σ p.1 = p.2 := by
  decide

/-- A position `(i, j)` belongs to `supportD8Set` if and only if some matching in `matchingsD8`
maps `i` to `j`. -/
theorem mem_supportD8Set_iff_exists_mem_matchingsD8 {i j : Fin 8} :
    (i, j) ∈ supportD8Set ↔ ∃ σ ∈ matchingsD8, σ i = j := by
  constructor
  · intro h
    exact exists_mem_matchingsD8_of_mem_supportD8Set (i, j) h
  · rintro ⟨σ, hσ, rfl⟩
    exact (forall_mem_supportD8Set_iff_mem_matchingsD8 σ).mpr hσ i

/-! ### Complete parameterization of the closed face $\Omega(D_8)$ -/

/-- The $8 \times 8$ matrix family $A(a, b, c, d, z, h)$ parameterizing the closed face
$\Omega(D_8)$ of doubly stochastic matrices supported on $D_8$. -/
def faceMatrix8 (a b c d z h : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => a
    | 0, 1 => b
    | 0, 2 => z
    | 0, 3 => h
    | 1, 0 => 1 - a
    | 1, 6 => a
    | 2, 1 => 1 - b
    | 2, 6 => b
    | 3, 4 => c
    | 3, 5 => d
    | 3, 6 => 1 - (a + b)
    | 4, 2 => 1 - z
    | 4, 7 => z
    | 5, 3 => 1 - h
    | 5, 7 => h
    | 6, 4 => 1 - c
    | 6, 7 => c
    | 7, 5 => 1 - d
    | 7, 7 => d
    | _, _ => 0

theorem faceMatrix8_def (a b c d z h : ℝ) :
    faceMatrix8 a b c d z h =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => a
        | 0, 1 => b
        | 0, 2 => z
        | 0, 3 => h
        | 1, 0 => 1 - a
        | 1, 6 => a
        | 2, 1 => 1 - b
        | 2, 6 => b
        | 3, 4 => c
        | 3, 5 => d
        | 3, 6 => 1 - (a + b)
        | 4, 2 => 1 - z
        | 4, 7 => z
        | 5, 3 => 1 - h
        | 5, 7 => h
        | 6, 4 => 1 - c
        | 6, 7 => c
        | 7, 5 => 1 - d
        | 7, 7 => d
        | _, _ => 0 :=
  rfl

@[simp, grind =]
theorem faceMatrix8_zero_apply (a b c d z h : ℝ) (j : Fin 8) :
    faceMatrix8 a b c d z h 0 j = ![a, b, z, h, 0, 0, 0, 0] j := by
  fin_cases j <;> rfl

@[simp, grind =]
theorem faceMatrix8_one_apply (a b c d z h : ℝ) (j : Fin 8) :
    faceMatrix8 a b c d z h 1 j = ![1 - a, 0, 0, 0, 0, 0, a, 0] j := by
  fin_cases j <;> rfl

@[simp, grind =]
theorem faceMatrix8_two_apply (a b c d z h : ℝ) (j : Fin 8) :
    faceMatrix8 a b c d z h 2 j = ![0, 1 - b, 0, 0, 0, 0, b, 0] j := by
  fin_cases j <;> rfl

@[simp, grind =]
theorem faceMatrix8_three_apply (a b c d z h : ℝ) (j : Fin 8) :
    faceMatrix8 a b c d z h 3 j = ![0, 0, 0, 0, c, d, 1 - (a + b), 0] j := by
  fin_cases j <;> rfl

@[simp, grind =]
theorem faceMatrix8_four_apply (a b c d z h : ℝ) (j : Fin 8) :
    faceMatrix8 a b c d z h 4 j = ![0, 0, 1 - z, 0, 0, 0, 0, z] j := by
  fin_cases j <;> rfl

@[simp, grind =]
theorem faceMatrix8_five_apply (a b c d z h : ℝ) (j : Fin 8) :
    faceMatrix8 a b c d z h 5 j = ![0, 0, 0, 1 - h, 0, 0, 0, h] j := by
  fin_cases j <;> rfl

@[simp, grind =]
theorem faceMatrix8_six_apply (a b c d z h : ℝ) (j : Fin 8) :
    faceMatrix8 a b c d z h 6 j = ![0, 0, 0, 0, 1 - c, 0, 0, c] j := by
  fin_cases j <;> rfl

@[simp, grind =]
theorem faceMatrix8_seven_apply (a b c d z h : ℝ) (j : Fin 8) :
    faceMatrix8 a b c d z h 7 j = ![0, 0, 0, 0, 0, 1 - d, 0, d] j := by
  fin_cases j <;> rfl

theorem faceMatrix8_zero_zero (a b c d z h : ℝ) : faceMatrix8 a b c d z h 0 0 = a := rfl
theorem faceMatrix8_zero_one (a b c d z h : ℝ) : faceMatrix8 a b c d z h 0 1 = b := rfl
theorem faceMatrix8_zero_two (a b c d z h : ℝ) : faceMatrix8 a b c d z h 0 2 = z := rfl
theorem faceMatrix8_zero_three (a b c d z h : ℝ) : faceMatrix8 a b c d z h 0 3 = h := rfl
theorem faceMatrix8_zero_four (a b c d z h : ℝ) : faceMatrix8 a b c d z h 0 4 = 0 := rfl
theorem faceMatrix8_one_zero (a b c d z h : ℝ) : faceMatrix8 a b c d z h 1 0 = 1 - a := rfl
theorem faceMatrix8_one_six (a b c d z h : ℝ) : faceMatrix8 a b c d z h 1 6 = a := rfl
theorem faceMatrix8_two_one (a b c d z h : ℝ) : faceMatrix8 a b c d z h 2 1 = 1 - b := rfl
theorem faceMatrix8_two_six (a b c d z h : ℝ) : faceMatrix8 a b c d z h 2 6 = b := rfl
theorem faceMatrix8_three_four (a b c d z h : ℝ) : faceMatrix8 a b c d z h 3 4 = c := rfl
theorem faceMatrix8_three_five (a b c d z h : ℝ) : faceMatrix8 a b c d z h 3 5 = d := rfl
theorem faceMatrix8_three_six (a b c d z h : ℝ) : faceMatrix8 a b c d z h 3 6 = 1 - (a + b) := rfl
theorem faceMatrix8_four_two (a b c d z h : ℝ) : faceMatrix8 a b c d z h 4 2 = 1 - z := rfl
theorem faceMatrix8_four_seven (a b c d z h : ℝ) : faceMatrix8 a b c d z h 4 7 = z := rfl
theorem faceMatrix8_five_three (a b c d z h : ℝ) : faceMatrix8 a b c d z h 5 3 = 1 - h := rfl
theorem faceMatrix8_five_seven (a b c d z h : ℝ) : faceMatrix8 a b c d z h 5 7 = h := rfl
theorem faceMatrix8_six_four (a b c d z h : ℝ) : faceMatrix8 a b c d z h 6 4 = 1 - c := rfl
theorem faceMatrix8_six_seven (a b c d z h : ℝ) : faceMatrix8 a b c d z h 6 7 = c := rfl
theorem faceMatrix8_seven_five (a b c d z h : ℝ) : faceMatrix8 a b c d z h 7 5 = 1 - d := rfl
theorem faceMatrix8_seven_seven (a b c d z h : ℝ) : faceMatrix8 a b c d z h 7 7 = d := rfl

/-- Outside `supportD8Set`, every entry of `faceMatrix8` vanishes. -/
theorem faceMatrix8_eq_zero_of_not_mem_supportD8Set {a b c d z h : ℝ} {i j : Fin 8}
    (h_not : (i, j) ∉ supportD8Set) :
    faceMatrix8 a b c d z h i j = 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd (by decide) h_not

/-- Wherever `supportD8` vanishes, `faceMatrix8` also vanishes. -/
theorem faceMatrix8_eq_zero_of_supportD8_eq_zero {a b c d z h : ℝ} {i j : Fin 8}
    (h0 : supportD8 i j = 0) :
    faceMatrix8 a b c d z h i j = 0 :=
  faceMatrix8_eq_zero_of_not_mem_supportD8Set (supportD8_eq_zero_iff.mp h0)

/-- When all six parameters and their complementary weights are strictly positive, an entry of
`faceMatrix8` is strictly positive if and only if its position lies in `supportD8Set`. -/
theorem faceMatrix8_pos_iff_mem_supportD8Set {a b c d z h : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hz : 0 < z) (hh : 0 < h)
    (hab : a + b < 1) (hc1 : c < 1) (hd1 : d < 1) (hz1 : z < 1) (hh1 : h < 1)
    {i j : Fin 8} :
    0 < faceMatrix8 a b c d z h i j ↔ (i, j) ∈ supportD8Set := by
  by_cases hij : (i, j) ∈ supportD8Set
  · refine iff_of_true ?_ hij
    have ha1 : 0 < 1 - a := by linarith
    have hb1 : 0 < 1 - b := by linarith
    have hab1 : 0 < 1 - (a + b) := by linarith
    have hc1' : 0 < 1 - c := by linarith
    have hd1' : 0 < 1 - d := by linarith
    have hz1' : 0 < 1 - z := by linarith
    have hh1' : 0 < 1 - h := by linarith
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | simp [ha, hb, hc, hd, hz, hh, ha1, hb1, hab1, hc1', hd1', hz1', hh1']
  · rw [faceMatrix8_eq_zero_of_not_mem_supportD8Set hij]
    simp [hij]

/-- When all six parameters and their complementary weights are strictly positive, an entry of
`faceMatrix8` is nonzero if and only if its position lies in `supportD8Set`. -/
theorem faceMatrix8_ne_zero_iff_mem_supportD8Set {a b c d z h : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hz : 0 < z) (hh : 0 < h)
    (hab : a + b < 1) (hc1 : c < 1) (hd1 : d < 1) (hz1 : z < 1) (hh1 : h < 1)
    {i j : Fin 8} :
    faceMatrix8 a b c d z h i j ≠ 0 ↔ (i, j) ∈ supportD8Set := by
  by_cases hij : (i, j) ∈ supportD8Set
  · exact iff_of_true
      ((faceMatrix8_pos_iff_mem_supportD8Set ha hb hc hd hz hh hab hc1 hd1 hz1 hh1).mpr hij).ne' hij
  · rw [faceMatrix8_eq_zero_of_not_mem_supportD8Set hij]
    simp [hij]

/-- Coordinate uniqueness for `faceMatrix8`: equality of matrices implies equality of all six
parameters. -/
theorem eq_of_faceMatrix8_eq {a b c d z h a' b' c' d' z' h' : ℝ}
    (hM : faceMatrix8 a b c d z h = faceMatrix8 a' b' c' d' z' h') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ z = z' ∧ h = h' :=
  ⟨congr_fun₂ hM 0 0, congr_fun₂ hM 0 1, congr_fun₂ hM 3 4,
   congr_fun₂ hM 3 5, congr_fun₂ hM 0 2, congr_fun₂ hM 0 3⟩

@[simp, grind =]
theorem faceMatrix8_inj_iff {a b c d z h a' b' c' d' z' h' : ℝ} :
    faceMatrix8 a b c d z h = faceMatrix8 a' b' c' d' z' h' ↔
      a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ z = z' ∧ h = h' := by
  refine ⟨eq_of_faceMatrix8_eq, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

/-- Under the closed-face conditions `0 ≤ a, b, c, d, z, h`, `a + b = c + d`, and
`z + h = 1 - (a + b)` (which in particular force `a + b ≤ 1`), the matrix
`faceMatrix8 a b c d z h` is doubly stochastic. -/
theorem faceMatrix8_mem_doublyStochastic {a b c d z h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hz : 0 ≤ z) (hh : 0 ≤ h)
    (hcd : a + b = c + d) (hzh : z + h = 1 - (a + b)) :
    faceMatrix8 a b c d z h ∈ doublyStochastic ℝ (Fin 8) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have ha1 : 0 ≤ 1 - a := by linarith
    have hb1 : 0 ≤ 1 - b := by linarith
    have hab1 : 0 ≤ 1 - (a + b) := by linarith
    have hc1 : 0 ≤ 1 - c := by linarith
    have hd1 : 0 ≤ 1 - d := by linarith
    have hz1 : 0 ≤ 1 - z := by linarith
    have hh1 : 0 ≤ 1 - h := by linarith
    fin_cases i <;> fin_cases j <;>
      simp [ha, hb, hc, hd, hz, hh, ha1, hb1, hab1, hc1, hd1, hz1, hh1]
  · intro i
    rw [Fin.sum_univ_eight]
    fin_cases i
    · change a + b + z + h + 0 + 0 + 0 + 0 = 1; linarith
    · change (1 - a) + 0 + 0 + 0 + 0 + 0 + a + 0 = 1; ring
    · change 0 + (1 - b) + 0 + 0 + 0 + 0 + b + 0 = 1; ring
    · change 0 + 0 + 0 + 0 + c + d + (1 - (a + b)) + 0 = 1; linarith
    · change 0 + 0 + (1 - z) + 0 + 0 + 0 + 0 + z = 1; ring
    · change 0 + 0 + 0 + (1 - h) + 0 + 0 + 0 + h = 1; ring
    · change 0 + 0 + 0 + 0 + (1 - c) + 0 + 0 + c = 1; ring
    · change 0 + 0 + 0 + 0 + 0 + (1 - d) + 0 + d = 1; ring
  · intro j
    rw [Fin.sum_univ_eight]
    fin_cases j
    · change a + (1 - a) + 0 + 0 + 0 + 0 + 0 + 0 = 1; ring
    · change b + 0 + (1 - b) + 0 + 0 + 0 + 0 + 0 = 1; ring
    · change z + 0 + 0 + 0 + (1 - z) + 0 + 0 + 0 = 1; ring
    · change h + 0 + 0 + 0 + 0 + (1 - h) + 0 + 0 = 1; ring
    · change 0 + 0 + 0 + c + 0 + 0 + (1 - c) + 0 = 1; ring
    · change 0 + 0 + 0 + d + 0 + 0 + 0 + (1 - d) = 1; ring
    · change 0 + a + b + (1 - (a + b)) + 0 + 0 + 0 + 0 = 1; ring
    · change 0 + 0 + 0 + 0 + z + h + c + d = 1; linarith

private lemma sum_row_filter_supportD8Set {M : Matrix (Fin 8) (Fin 8) ℝ}
    (hsupp : ∀ i j, supportD8 i j = 0 → M i j = 0) (i : Fin 8) :
    (∑ j ∈ Finset.univ.filter (fun j ↦ (i, j) ∈ supportD8Set), M i j) = ∑ j, M i j :=
  Finset.sum_filter_of_ne fun j _ hj ↦
    not_not.mp (mt (fun h ↦ hsupp i j (supportD8_eq_zero_iff.mpr h)) hj)

private lemma sum_col_filter_supportD8Set {M : Matrix (Fin 8) (Fin 8) ℝ}
    (hsupp : ∀ i j, supportD8 i j = 0 → M i j = 0) (j : Fin 8) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ (i, j) ∈ supportD8Set), M i j) = ∑ i, M i j :=
  Finset.sum_filter_of_ne fun i _ hi ↦
    not_not.mp (mt (fun h ↦ hsupp i j (supportD8_eq_zero_iff.mpr h)) hi)

/-- Complete parameterization of the closed face $\Omega(D_8)$: an $8 \times 8$ real matrix $M$ is
doubly stochastic and vanishes outside `supportD8` if and only if $M = A(a, b, c, d, z, h)$ for
nonnegative real parameters satisfying $a + b = c + d \le 1$ and $z + h = 1 - (a + b)$. -/
theorem mem_doublyStochastic_and_support_le_supportD8_iff {M : Matrix (Fin 8) (Fin 8) ℝ} :
    (M ∈ doublyStochastic ℝ (Fin 8) ∧ ∀ i j, supportD8 i j = 0 → M i j = 0) ↔
      ∃ a b c d z h : ℝ,
        0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ z ∧ 0 ≤ h ∧
        a + b = c + d ∧ z + h = 1 - (a + b) ∧ a + b ≤ 1 ∧
        M = faceMatrix8 a b c d z h := by
  constructor
  · rintro ⟨hM, hsupp⟩
    have hr := fun i ↦ (sum_row_filter_supportD8Set hsupp i).trans
      (sum_row_of_mem_doublyStochastic hM i)
    have hc := fun j ↦ (sum_col_filter_supportD8Set hsupp j).trans
      (sum_col_of_mem_doublyStochastic hM j)
    have hr0 : M 0 0 + M 0 1 + M 0 2 + M 0 3 = 1 := by
      have h := hr 0
      rw [show Finset.univ.filter (fun j : Fin 8 ↦ ((0 : Fin 8), j) ∈ supportD8Set) =
        {0, 1, 2, 3} by decide] at h
      simpa [add_assoc] using h
    have hr1 : M 1 0 + M 1 6 = 1 := by
      have h := hr 1
      rw [show Finset.univ.filter (fun j : Fin 8 ↦ ((1 : Fin 8), j) ∈ supportD8Set) =
        {0, 6} by decide] at h
      simpa using h
    have hr2 : M 2 1 + M 2 6 = 1 := by
      have h := hr 2
      rw [show Finset.univ.filter (fun j : Fin 8 ↦ ((2 : Fin 8), j) ∈ supportD8Set) =
        {1, 6} by decide] at h
      simpa using h
    have hr3 : M 3 4 + M 3 5 + M 3 6 = 1 := by
      have h := hr 3
      rw [show Finset.univ.filter (fun j : Fin 8 ↦ ((3 : Fin 8), j) ∈ supportD8Set) =
        {4, 5, 6} by decide] at h
      simpa [add_assoc] using h
    have hr4 : M 4 2 + M 4 7 = 1 := by
      have h := hr 4
      rw [show Finset.univ.filter (fun j : Fin 8 ↦ ((4 : Fin 8), j) ∈ supportD8Set) =
        {2, 7} by decide] at h
      simpa using h
    have hr5 : M 5 3 + M 5 7 = 1 := by
      have h := hr 5
      rw [show Finset.univ.filter (fun j : Fin 8 ↦ ((5 : Fin 8), j) ∈ supportD8Set) =
        {3, 7} by decide] at h
      simpa using h
    have hr6 : M 6 4 + M 6 7 = 1 := by
      have h := hr 6
      rw [show Finset.univ.filter (fun j : Fin 8 ↦ ((6 : Fin 8), j) ∈ supportD8Set) =
        {4, 7} by decide] at h
      simpa using h
    have hr7 : M 7 5 + M 7 7 = 1 := by
      have h := hr 7
      rw [show Finset.univ.filter (fun j : Fin 8 ↦ ((7 : Fin 8), j) ∈ supportD8Set) =
        {5, 7} by decide] at h
      simpa using h
    have hc0 : M 0 0 + M 1 0 = 1 := by
      have h := hc 0
      rw [show Finset.univ.filter (fun i : Fin 8 ↦ (i, (0 : Fin 8)) ∈ supportD8Set) =
        {0, 1} by decide] at h
      simpa using h
    have hc1 : M 0 1 + M 2 1 = 1 := by
      have h := hc 1
      rw [show Finset.univ.filter (fun i : Fin 8 ↦ (i, (1 : Fin 8)) ∈ supportD8Set) =
        {0, 2} by decide] at h
      simpa using h
    have hc2 : M 0 2 + M 4 2 = 1 := by
      have h := hc 2
      rw [show Finset.univ.filter (fun i : Fin 8 ↦ (i, (2 : Fin 8)) ∈ supportD8Set) =
        {0, 4} by decide] at h
      simpa using h
    have hc3 : M 0 3 + M 5 3 = 1 := by
      have h := hc 3
      rw [show Finset.univ.filter (fun i : Fin 8 ↦ (i, (3 : Fin 8)) ∈ supportD8Set) =
        {0, 5} by decide] at h
      simpa using h
    have hc4 : M 3 4 + M 6 4 = 1 := by
      have h := hc 4
      rw [show Finset.univ.filter (fun i : Fin 8 ↦ (i, (4 : Fin 8)) ∈ supportD8Set) =
        {3, 6} by decide] at h
      simpa using h
    have hc5 : M 3 5 + M 7 5 = 1 := by
      have h := hc 5
      rw [show Finset.univ.filter (fun i : Fin 8 ↦ (i, (5 : Fin 8)) ∈ supportD8Set) =
        {3, 7} by decide] at h
      simpa using h
    have hc6 : M 1 6 + M 2 6 + M 3 6 = 1 := by
      have h := hc 6
      rw [show Finset.univ.filter (fun i : Fin 8 ↦ (i, (6 : Fin 8)) ∈ supportD8Set) =
        {1, 2, 3} by decide] at h
      simpa [add_assoc] using h
    have h36_nn : 0 ≤ M 3 6 := nonneg_of_mem_doublyStochastic hM
    have h10 : M 1 0 = 1 - M 0 0 := by linarith
    have h16 : M 1 6 = M 0 0 := by linarith
    have h21 : M 2 1 = 1 - M 0 1 := by linarith
    have h26 : M 2 6 = M 0 1 := by linarith
    have h36 : M 3 6 = 1 - (M 0 0 + M 0 1) := by linarith
    have h42 : M 4 2 = 1 - M 0 2 := by linarith
    have h47 : M 4 7 = M 0 2 := by linarith
    have h53 : M 5 3 = 1 - M 0 3 := by linarith
    have h57 : M 5 7 = M 0 3 := by linarith
    have h64 : M 6 4 = 1 - M 3 4 := by linarith
    have h67 : M 6 7 = M 3 4 := by linarith
    have h75 : M 7 5 = 1 - M 3 5 := by linarith
    have h77 : M 7 7 = M 3 5 := by linarith
    refine ⟨M 0 0, M 0 1, M 3 4, M 3 5, M 0 2, M 0 3,
      nonneg_of_mem_doublyStochastic hM, nonneg_of_mem_doublyStochastic hM,
      nonneg_of_mem_doublyStochastic hM, nonneg_of_mem_doublyStochastic hM,
      nonneg_of_mem_doublyStochastic hM, nonneg_of_mem_doublyStochastic hM,
      by linarith, by linarith, by linarith, ?_⟩
    ext i j
    by_cases hij : (i, j) ∈ supportD8Set
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | rfl
        | exact h10 | exact h16 | exact h21 | exact h26 | exact h36
        | exact h42 | exact h47 | exact h53 | exact h57
        | exact h64 | exact h67 | exact h75 | exact h77
    · rw [hsupp i j (supportD8_eq_zero_iff.mpr hij),
        faceMatrix8_eq_zero_of_not_mem_supportD8Set hij]
  · rintro ⟨a, b, c, d, z, h, ha, hb, hc, hd, hz, hh, hcd, hzh, -, rfl⟩
    exact ⟨faceMatrix8_mem_doublyStochastic ha hb hc hd hz hh hcd hzh,
      fun _ _ h0 ↦ faceMatrix8_eq_zero_of_supportD8_eq_zero h0⟩

/-! ### Permanent formula on $\Omega(D_8)$ and $7 \times 7$ minor permanent -/

private lemma permanent_eq_sum_prod_apply {n R : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring R] (M : Matrix n n R) :
    M.permanent = ∑ σ : Equiv.Perm n, ∏ i, M i (σ i) := by
  rw [Matrix.permanent]
  refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm n)) (fun τ ↦ ∏ j, M (τ j) j)).symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact Fintype.prod_equiv σ.symm _ _ fun j ↦ by simp

/-- Bundle-invariant permanent formula on the closed face $\Omega(D_8)$: whenever
$a + b = t$, $c + d = t$, and $z + h = 1 - t$, the permanent of `faceMatrix8 a b c d z h` is
given by the polynomial in $t$, $ab$, $cd$, and $zh$ from Equation (3.5). -/
theorem permanent_faceMatrix8 {a b c d z h t : ℝ}
    (hab : a + b = t) (hcd : c + d = t) (hzh : z + h = 1 - t) :
    (faceMatrix8 a b c d z h).permanent =
      (t ^ 2 - (t + 2) * (a * b)) * (t ^ 2 - (t + 2) * (c * d)) * (t + z * h) +
        (1 - t) * (1 - t + a * b) * (1 - t + c * d) *
          ((1 - t) ^ 2 - (3 - t) * (z * h)) := by
  let M := faceMatrix8 a b c d z h
  change M.permanent = _
  rw [permanent_eq_sum_prod_apply]
  have hsub : (∑ σ : Equiv.Perm (Fin 8), ∏ i, M i (σ i)) =
      ∑ σ ∈ matchingsD8, ∏ i, M i (σ i) := by
    refine (Finset.sum_subset (Finset.subset_univ matchingsD8) ?_).symm
    intro σ _ hσ
    have hnot : ¬ ∀ i : Fin 8, (i, σ i) ∈ supportD8Set :=
      mt (forall_mem_supportD8Set_iff_mem_matchingsD8 σ).mp hσ
    push Not at hnot
    rcases hnot with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (faceMatrix8_eq_zero_of_not_mem_supportD8Set hi)
  rw [hsub, matchingsD8_def]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Fin.prod_univ_eight]
  simp only [M, matchingD8One_apply, matchingD8Two_apply, matchingD8Three_apply,
    matchingD8Four_apply, matchingD8Five_apply, matchingD8Six_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    faceMatrix8_zero_apply, faceMatrix8_one_apply, faceMatrix8_two_apply,
    faceMatrix8_three_apply, faceMatrix8_four_apply, faceMatrix8_five_apply,
    faceMatrix8_six_apply, faceMatrix8_seven_apply]
  have hb : b = t - a := by linarith
  have hd : d = t - c := by linarith
  have hh : h = 1 - t - z := by linarith
  rw [hb, hd, hh]
  ring

/-- Along the symmetric slice $a = b = c = d = x / 2$ and $z = h = (1 - x) / 2$, the permanent of
`faceMatrix8` simplifies to the factored degree-$7$ polynomial $q_8(x)$ of Equation (4.5). -/
theorem permanent_faceMatrix8_symm (x : ℝ) :
    (faceMatrix8 (x / 2) (x / 2) (x / 2) (x / 2) ((1 - x) / 2) ((1 - x) / 2)).permanent =
      (x - 2) ^ 2 * (x + 1) * (8 * x ^ 4 - 19 * x ^ 3 + 25 * x ^ 2 - 16 * x + 4) / 64 := by
  rw [permanent_faceMatrix8 (t := x) (by ring) (by ring) (by ring)]
  ring

/-- Unique permutation of `Fin 7` contributing to the permanent of the $7 \times 7$ minor obtained
by deleting row `0` and column `4` of $D_8$. -/
private def minorZeroFourPerm : Equiv.Perm (Fin 7) where
  toFun := ![0, 1, 5, 2, 3, 6, 4]
  invFun := ![0, 1, 3, 4, 6, 2, 5]
  left_inv := by decide
  right_inv := by decide

private lemma minor_row0_iff {j : Fin 7} :
    ((0 : Fin 8).succAbove 0, (4 : Fin 8).succAbove j) ∈ supportD8Set ↔ j = 0 ∨ j = 5 := by
  revert j; decide

private lemma minor_row1_iff {j : Fin 7} :
    ((0 : Fin 8).succAbove 1, (4 : Fin 8).succAbove j) ∈ supportD8Set ↔ j = 1 ∨ j = 5 := by
  revert j; decide

private lemma minor_row2_iff {j : Fin 7} :
    ((0 : Fin 8).succAbove 2, (4 : Fin 8).succAbove j) ∈ supportD8Set ↔ j = 4 ∨ j = 5 := by
  revert j; decide

private lemma minor_row3_iff {j : Fin 7} :
    ((0 : Fin 8).succAbove 3, (4 : Fin 8).succAbove j) ∈ supportD8Set ↔ j = 2 ∨ j = 6 := by
  revert j; decide

private lemma minor_row4_iff {j : Fin 7} :
    ((0 : Fin 8).succAbove 4, (4 : Fin 8).succAbove j) ∈ supportD8Set ↔ j = 3 ∨ j = 6 := by
  revert j; decide

private lemma minor_row5_iff {j : Fin 7} :
    ((0 : Fin 8).succAbove 5, (4 : Fin 8).succAbove j) ∈ supportD8Set ↔ j = 6 := by
  revert j; decide

private lemma minor_row6_iff {j : Fin 7} :
    ((0 : Fin 8).succAbove 6, (4 : Fin 8).succAbove j) ∈ supportD8Set ↔ j = 4 ∨ j = 6 := by
  revert j; decide

private lemma eq_minorZeroFourPerm_of_forall_mem_supportD8Set {τ : Equiv.Perm (Fin 7)}
    (h : ∀ i : Fin 7, ((0 : Fin 8).succAbove i, (4 : Fin 8).succAbove (τ i)) ∈ supportD8Set) :
    τ = minorZeroFourPerm := by
  have t5 : τ 5 = 6 := minor_row5_iff.mp (h 5)
  have t3 : τ 3 = 2 :=
    (minor_row3_iff.mp (h 3)).resolve_right (perm_ne_of_apply_eq τ (by decide) t5)
  have t4 : τ 4 = 3 :=
    (minor_row4_iff.mp (h 4)).resolve_right (perm_ne_of_apply_eq τ (by decide) t5)
  have t6 : τ 6 = 4 :=
    (minor_row6_iff.mp (h 6)).resolve_right (perm_ne_of_apply_eq τ (by decide) t5)
  have t2 : τ 2 = 5 :=
    (minor_row2_iff.mp (h 2)).resolve_left (perm_ne_of_apply_eq τ (by decide) t6)
  have t0 : τ 0 = 0 :=
    (minor_row0_iff.mp (h 0)).resolve_right (perm_ne_of_apply_eq τ (by decide) t2)
  have t1 : τ 1 = 1 :=
    (minor_row1_iff.mp (h 1)).resolve_right (perm_ne_of_apply_eq τ (by decide) t2)
  apply Equiv.ext
  intro i
  fin_cases i
  · exact t0
  · exact t1
  · exact t2
  · exact t3
  · exact t4
  · exact t5
  · exact t6

/-- Exact permanent of the $7 \times 7$ minor obtained from `faceMatrix8 a b c d z h` by deleting
row `0` and column `4` (row $1$ and column $5$ in $1$-based indexing). -/
theorem permanent_submatrix_zero_four_faceMatrix8 (a b c d z h : ℝ) :
    ((faceMatrix8 a b c d z h).submatrix
      (0 : Fin 8).succAbove (4 : Fin 8).succAbove).permanent =
      (1 - a) * (1 - b) * (1 - (a + b)) * (1 - z) * (1 - h) * c * (1 - d) := by
  let N := (faceMatrix8 a b c d z h).submatrix (0 : Fin 8).succAbove (4 : Fin 8).succAbove
  change N.permanent = _
  rw [permanent_eq_sum_prod_apply]
  rw [Finset.sum_eq_single minorZeroFourPerm]
  · rw [Fin.prod_univ_seven]
    rfl
  · intro τ _ hτ
    have hnot :
        ¬ ∀ i : Fin 7, ((0 : Fin 8).succAbove i, (4 : Fin 8).succAbove (τ i)) ∈ supportD8Set :=
      mt eq_minorZeroFourPerm_of_forall_mem_supportD8Set hτ
    push Not at hnot
    rcases hnot with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (faceMatrix8_eq_zero_of_not_mem_supportD8Set hi)
  · intro h_abs
    exact absurd (Finset.mem_univ minorZeroFourPerm) h_abs

/-- Along the symmetric slice $a = b = c = d = x / 2$ and $z = h = (1 - x) / 2$, the permanent of
the $7 \times 7$ minor deleting row `0` and column `4` equals
$x (x - 2)^3 (x - 1) (x + 1)^2 / 64$. -/
theorem permanent_submatrix_zero_four_faceMatrix8_symm (x : ℝ) :
    ((faceMatrix8 (x / 2) (x / 2) (x / 2) (x / 2) ((1 - x) / 2) ((1 - x) / 2)).submatrix
      (0 : Fin 8).succAbove (4 : Fin 8).succAbove).permanent =
      x * (x - 2) ^ 3 * (x - 1) * (x + 1) ^ 2 / 64 := by
  rw [permanent_submatrix_zero_four_faceMatrix8]
  ring

end Papers.arxiv_2608_13025
