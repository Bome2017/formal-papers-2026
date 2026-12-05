module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mai Hoang Bien, Peter Vassilev Danchev,
   Mojtaba Ramezan-Nassab, "Generalized $t$-Fine and Quasi $t$-Fine Rings", arXiv:2609.19882,
   https://arxiv.org/abs/2609.19882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.ColFiniteMatrix.Ring
public import Mathlib.Algebra.Ring.Subring.Basic
public import Papers.arxiv_2609_19882.Defs

import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Papers.arxiv_2609_19882.FineMatrix

/-!
# Dyadic Column-Finite Block Matrix Subrings

Recursive dyadic block-upper-triangular subrings $S \le \mathrm{M}_{\mathrm{cf}}(R)$ inside the
column-finite infinite matrix ring `Matrix.ColFinite ℕ R` ($\simeq \mathrm{End}_{R^{\mathrm{op}}}
(\mathbb{N} \to_0 R^{\mathrm{op}})$ via `Matrix.ColFinite.ringEquivEnd`), finite-scale truncation
homomorphisms, block-diagonal embeddings, unit and nilpotent lifting across dyadic scales, fine ring
structure over arbitrary fields, vanishing Jacobson radical, non-locality, and torsion-unit plus
quasinilpotent decompositions over locally finite fields from Mai Hoang Bien, Peter Vassilev
Danchev, and Mojtaba Ramezan-Nassab, *Generalized $t$-Fine and Quasi $t$-Fine Rings*
(`arXiv:2609.19882`), proved under standard Lean axioms.

## Main declarations

* `IsDyadicBlockLevel`, `IsDyadicBlockLevel.isColFinite`, `IsDyadicBlockLevel.succ`,
  `IsDyadicBlockLevel.mono`: level-$n$ recursive dyadic block predicate, automatic column
  finiteness, and scale-refinement monotonicity.
* `dyadicPrefix`, `ofDyadicBlocks`, `eq_ofDyadicBlocks_of_isDyadicBlockLevel`,
  `isDyadicBlockLevel_iff_exists_ofDyadicBlocks`: explicit recursive block-sequence constructor
  $[n; A_1, A_2, A_3, \dots]$ and exact equivalence with `IsDyadicBlockLevel n`.
* `dyadicLevelSubring`, `dyadicBlockSubring`: level-$n$ dyadic subrings and their directed union
  $S \le \mathrm{Matrix.ColFinite}\;\mathbb{N}\;R$.
* `truncLevelHom`, `truncHom`, `blockDiagColFinite`, `blockDiagDyadic`,
  `blockDiagDyadic_injective`, `isUnit_dyadicBlockSubring_of_isUnit_trunc`,
  `isNilpotent_truncHom`: truncation ring homomorphisms onto $\mathbb{M}_{2^m}(R)$, injective
  $2^n$-block-diagonal ring homomorphisms $[n; M, 0, 0, \dots]$, two-sided unit lifting from the
  head $2^n \times 2^n$ block, and nilpotency propagation across dyadic scales.
* `exists_ne_zero_nilpotent_dyadicBlockSubring`, `isFineRing_dyadicBlockSubring`,
  `jacobson_dyadicBlockSubring_eq_bot`, `not_isLocalRing_dyadicBlockSubring`,
  `exists_torsionUnit_add_commute_isUnit_dyadicBlockSubring`: nonzero nilpotent witness,
  `IsFineRing` structure over any field $F$, $\mathrm{J}(S) = 0$, non-locality, and decomposition
  of nonzero elements into a torsion unit and a quasinilpotent element over locally finite fields.

## Source correspondence

In `Generalized_t-Fine_Rings__final.tex`: Section 3, lines 880–967,
covering the construction of $S \le \mathrm{M}_{\mathrm{cf}}(F) \cong \mathrm{End}_F(V)$ via
$[n_A; A_1, A_2, \dots]$ (lines 882–931) and Example 3.4 (`\label{ex 33}`, lines 938–967).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19882

/-! ### 1. Recursive dyadic block predicate, block-sequence constructor, and subrings -/

section DyadicPredicateAndConstructor

/-- A matrix $A \in \mathrm{Matrix}\;\mathbb{N}\;\mathbb{N}\;R$ has *dyadic block level $n$* if:
1. $A$ is $2^n$-block upper-triangular (`j / 2 ^ n < i / 2 ^ n → A i j = 0`),
2. its diagonal $2^n \times 2^n$ blocks repeat periodically along the main diagonal, and
3. for every scale $k \in \mathbb{N}$, its superdiagonal $2^{n+k} \times 2^{n+k}$ blocks inside the
   diagonal $2^{n+k+1} \times 2^{n+k+1}$ blocks repeat periodically. -/
def IsDyadicBlockLevel {R : Type*} [Zero R] (n : ℕ) (A : Matrix ℕ ℕ R) : Prop :=
  (∀ i j : ℕ, j / 2 ^ n < i / 2 ^ n → A i j = 0) ∧
  (∀ t r s : ℕ, r < 2 ^ n → s < 2 ^ n → A (t * 2 ^ n + r) (t * 2 ^ n + s) = A r s) ∧
  (∀ k t r s : ℕ, r < 2 ^ (n + k) → s < 2 ^ (n + k) →
    A (t * 2 ^ (n + k + 1) + r) (t * 2 ^ (n + k + 1) + 2 ^ (n + k) + s) = A r (2 ^ (n + k) + s))

/-- Explicit conjunction definition of `IsDyadicBlockLevel`. -/
theorem isDyadicBlockLevel_def {R : Type*} [Zero R] (n : ℕ) (A : Matrix ℕ ℕ R) :
    IsDyadicBlockLevel n A =
      ((∀ i j : ℕ, j / 2 ^ n < i / 2 ^ n → A i j = 0) ∧
      (∀ t r s : ℕ, r < 2 ^ n → s < 2 ^ n → A (t * 2 ^ n + r) (t * 2 ^ n + s) = A r s) ∧
      (∀ k t r s : ℕ, r < 2 ^ (n + k) → s < 2 ^ (n + k) →
        A (t * 2 ^ (n + k + 1) + r) (t * 2 ^ (n + k + 1) + 2 ^ (n + k) + s) =
          A r (2 ^ (n + k) + s))) := by rfl

/-- Defining equivalence for `IsDyadicBlockLevel`. -/
@[simp, grind =]
theorem isDyadicBlockLevel_iff {R : Type*} [Zero R] {n : ℕ} {A : Matrix ℕ ℕ R} :
    IsDyadicBlockLevel n A ↔
      (∀ i j : ℕ, j / 2 ^ n < i / 2 ^ n → A i j = 0) ∧
      (∀ t r s : ℕ, r < 2 ^ n → s < 2 ^ n → A (t * 2 ^ n + r) (t * 2 ^ n + s) = A r s) ∧
      (∀ k t r s : ℕ, r < 2 ^ (n + k) → s < 2 ^ (n + k) →
        A (t * 2 ^ (n + k + 1) + r) (t * 2 ^ (n + k + 1) + 2 ^ (n + k) + s) =
          A r (2 ^ (n + k) + s)) := by rfl

private lemma mul_add_div_two_pow (t m r : ℕ) (hr : r < 2 ^ m) :
    (t * 2 ^ m + r) / 2 ^ m = t := by
  rw [mul_comm t (2 ^ m), Nat.mul_add_div (pow_pos zero_lt_two m), Nat.div_eq_of_lt hr, add_zero]

private lemma mul_add_mod_two_pow (t m r : ℕ) (hr : r < 2 ^ m) :
    (t * 2 ^ m + r) % 2 ^ m = r := by
  rw [mul_comm t (2 ^ m), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- Every matrix of dyadic block level $n$ is column-finite. -/
theorem IsDyadicBlockLevel.isColFinite {R : Type*} [Zero R] {n : ℕ} {A : Matrix ℕ ℕ R}
    (hA : IsDyadicBlockLevel n A) : A.IsColFinite := by
  rw [Matrix.isColFinite_iff]; intro j
  have hpos : 0 < 2 ^ n := pow_pos zero_lt_two n
  refine (Set.finite_lt_nat ((j / 2 ^ n + 1) * 2 ^ n)).subset fun i hi ↦ ?_
  rw [Set.mem_ofPred_eq] at hi ⊢
  by_contra hle; push Not at hle
  have hdiv : j / 2 ^ n + 1 ≤ i / 2 ^ n := by
    simpa [Nat.mul_div_cancel _ hpos] using Nat.div_le_div_right (c := 2 ^ n) hle
  exact hi (hA.1 i j (Nat.lt_of_succ_le hdiv))

/-- Scale refinement by one step: a matrix of dyadic block level $n$ also has dyadic block level
$n + 1$. -/
theorem IsDyadicBlockLevel.succ {R : Type*} [Zero R] {n : ℕ} {A : Matrix ℕ ℕ R}
    (hA : IsDyadicBlockLevel n A) : IsDyadicBlockLevel (n + 1) A := by
  obtain ⟨h1, h2, h3⟩ := hA
  have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
  have ht2 : ∀ t : ℕ, t * 2 ^ (n + 1) = (2 * t) * 2 ^ n := fun t ↦ by rw [pow_succ]; ring
  refine ⟨fun i j hij ↦ ?_, fun t r s hr hs ↦ ?_, fun k t r s hr hs ↦ ?_⟩
  · rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hij
    exact h1 i j (by omega)
  · by_cases hr' : r < 2 ^ n
    · by_cases hs' : s < 2 ^ n
      · rw [ht2 t]; exact h2 (2 * t) r s hr' hs'
      · push Not at hs'
        have hs_sub : s - 2 ^ n < 2 ^ n := by omega
        have hcol : t * 2 ^ (n + 1) + s = t * 2 ^ (n + 0 + 1) + 2 ^ (n + 0) + (s - 2 ^ n) := by
          simp only [add_zero]; omega
        have hs_eq : s = 2 ^ (n + 0) + (s - 2 ^ n) := by simp only [add_zero]; omega
        rw [hcol, show t * 2 ^ (n + 1) + r = t * 2 ^ (n + 0 + 1) + r from rfl,
          h3 0 t r (s - 2 ^ n) hr' hs_sub, ← hs_eq]
    · push Not at hr'
      have hr_sub : r - 2 ^ n < 2 ^ n := by omega
      have hrow_t : t * 2 ^ (n + 1) + r = (2 * t + 1) * 2 ^ n + (r - 2 ^ n) := by
        rw [ht2 t, add_mul, one_mul]; omega
      have hr0 : r = 1 * 2 ^ n + (r - 2 ^ n) := by omega
      by_cases hs' : s < 2 ^ n
      · have hi1 : (t * 2 ^ (n + 1) + r) / 2 ^ n = 2 * t + 1 :=
          hrow_t ▸ mul_add_div_two_pow (2 * t + 1) n (r - 2 ^ n) hr_sub
        have hj1 : (t * 2 ^ (n + 1) + s) / 2 ^ n = 2 * t :=
          ht2 t ▸ mul_add_div_two_pow (2 * t) n s hs'
        have hi0 : r / 2 ^ n = 1 := by
          conv_lhs => rw [hr0]
          exact mul_add_div_two_pow 1 n (r - 2 ^ n) hr_sub
        have hj0 : s / 2 ^ n = 0 := Nat.div_eq_of_lt hs'
        rw [h1 _ _ (by omega), h1 _ _ (by omega)]
      · push Not at hs'
        have hs_sub : s - 2 ^ n < 2 ^ n := by omega
        have hcol_t : t * 2 ^ (n + 1) + s = (2 * t + 1) * 2 ^ n + (s - 2 ^ n) := by
          rw [ht2 t, add_mul, one_mul]; omega
        have hs0 : s = 1 * 2 ^ n + (s - 2 ^ n) := by omega
        rw [hrow_t, hcol_t, h2 (2 * t + 1) _ _ hr_sub hs_sub]
        conv_rhs => rw [hr0, hs0]
        exact (h2 1 _ _ hr_sub hs_sub).symm
  · have hnk : n + 1 + k = n + (k + 1) := by omega
    have hnk1 : n + 1 + k + 1 = n + (k + 1) + 1 := by omega
    rw [hnk] at hr hs
    simpa [hnk, hnk1] using h3 (k + 1) t r s hr hs

/-- Scale-refinement monotonicity: if $n \le m$, any matrix of dyadic block level $n$ also has
dyadic block level $m$. -/
theorem IsDyadicBlockLevel.mono {R : Type*} [Zero R] {n m : ℕ} (hnm : n ≤ m) {A : Matrix ℕ ℕ R}
    (hA : IsDyadicBlockLevel n A) : IsDyadicBlockLevel m A := by
  induction hnm with
  | refl => exact hA
  | step _ ih => exact ih.succ

private lemma colFinite_apply_eq_zero {R : Type*} [Ring R] {n : ℕ} {A : Matrix.ColFinite ℕ R}
    (hA : IsDyadicBlockLevel n A.toMatrix) {i j : ℕ} (hij : j / 2 ^ n < i / 2 ^ n) :
    A i j = 0 := hA.1 i j hij

private lemma colFinite_diag_shift {R : Type*} [Ring R] {n : ℕ} {A : Matrix.ColFinite ℕ R}
    (hA : IsDyadicBlockLevel n A.toMatrix) (t : ℕ) {r s : ℕ} (hr : r < 2 ^ n) (hs : s < 2 ^ n) :
    A (t * 2 ^ n + r) (t * 2 ^ n + s) = A r s := hA.2.1 t r s hr hs

private lemma colFinite_offDiag_shift {R : Type*} [Ring R] {n : ℕ} {A : Matrix.ColFinite ℕ R}
    (hA : IsDyadicBlockLevel n A.toMatrix) (k t : ℕ) {r s : ℕ}
    (hr : r < 2 ^ (n + k)) (hs : s < 2 ^ (n + k)) :
    A (t * 2 ^ (n + k + 1) + r) (t * 2 ^ (n + k + 1) + 2 ^ (n + k) + s) =
      A r (2 ^ (n + k) + s) := hA.2.2 k t r s hr hs

private lemma fin_sub_two_pow_lt {m : ℕ} (i : Fin (2 ^ (m + 1))) (hi : ¬ i.1 < 2 ^ m) :
    i.1 - 2 ^ m < 2 ^ m := by
  have hi2 : i.1 < 2 ^ m * 2 := by simpa [pow_succ] using i.2
  omega

private lemma sub_two_pow_div (n k x : ℕ) (hx : 2 ^ (n + k) ≤ x) :
    x / 2 ^ n = 2 ^ k + (x - 2 ^ (n + k)) / 2 ^ n := by
  have hpow : 2 ^ (n + k) = 2 ^ k * 2 ^ n := by rw [pow_add, mul_comm]
  conv_lhs => rw [show x = 2 ^ k * 2 ^ n + (x - 2 ^ (n + k)) by omega]
  rw [mul_comm (2 ^ k) (2 ^ n), Nat.mul_add_div (pow_pos zero_lt_two n)]

/-- Finite $2^{n+k} \times 2^{n+k}$ top-left prefix matrices generated recursively from a head
block $A_1 \in \mathbb{M}_{2^n}(R)$ and superdiagonal blocks $B_k \in \mathbb{M}_{2^{n+k}}(R)$
(corresponding to $A_{k+2}$ in $[n; A_1, A_2, A_3, \dots]$). -/
def dyadicPrefix {R : Type*} [Zero R] (n : ℕ) (A₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (B : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R) :
    ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R
  | 0 => A₁
  | k + 1 => Matrix.of fun i j ↦
      if hi : i.1 < 2 ^ (n + k) then
        if hj : j.1 < 2 ^ (n + k) then dyadicPrefix n A₁ B k ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else B k ⟨i.1, hi⟩ ⟨j.1 - 2 ^ (n + k), fin_sub_two_pow_lt j hj⟩
      else
        if hj : j.1 < 2 ^ (n + k) then 0
        else dyadicPrefix n A₁ B k ⟨i.1 - 2 ^ (n + k), fin_sub_two_pow_lt i hi⟩
          ⟨j.1 - 2 ^ (n + k), fin_sub_two_pow_lt j hj⟩

/-- Base step `k = 0` of `dyadicPrefix`. -/
@[simp, grind =]
theorem dyadicPrefix_zero {R : Type*} [Zero R] (n : ℕ) (A₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (B : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R) :
    dyadicPrefix n A₁ B 0 = A₁ := by rfl

private lemma dyadicPrefix_succ_apply {R : Type*} [Zero R] (n : ℕ)
    (A₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (B : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R)
    (k : ℕ) (i j : Fin (2 ^ (n + (k + 1)))) :
    dyadicPrefix n A₁ B (k + 1) i j =
      if hi : i.1 < 2 ^ (n + k) then
        if hj : j.1 < 2 ^ (n + k) then dyadicPrefix n A₁ B k ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else B k ⟨i.1, hi⟩ ⟨j.1 - 2 ^ (n + k), fin_sub_two_pow_lt j hj⟩
      else
        if hj : j.1 < 2 ^ (n + k) then 0
        else dyadicPrefix n A₁ B k ⟨i.1 - 2 ^ (n + k), fin_sub_two_pow_lt i hi⟩
          ⟨j.1 - 2 ^ (n + k), fin_sub_two_pow_lt j hj⟩ := rfl

private lemma dyadicPrefix_eq_of_le {R : Type*} [Zero R] (n : ℕ)
    (A₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (B : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {i j : ℕ} (hi₁ : i < 2 ^ (n + k₁)) (hj₁ : j < 2 ^ (n + k₁))
    (hi₂ : i < 2 ^ (n + k₂)) (hj₂ : j < 2 ^ (n + k₂)) :
    dyadicPrefix n A₁ B k₂ ⟨i, hi₂⟩ ⟨j, hj₂⟩ = dyadicPrefix n A₁ B k₁ ⟨i, hi₁⟩ ⟨j, hj₁⟩ := by
  induction hk with
  | refl => rfl
  | @step m hm ih =>
    have him : i < 2 ^ (n + m) :=
      lt_of_lt_of_le hi₁ (Nat.pow_le_pow_right zero_lt_two (Nat.add_le_add_left hm n))
    have hjm : j < 2 ^ (n + m) :=
      lt_of_lt_of_le hj₁ (Nat.pow_le_pow_right zero_lt_two (Nat.add_le_add_left hm n))
    have hstep : dyadicPrefix n A₁ B (m + 1) ⟨i, hi₂⟩ ⟨j, hj₂⟩ =
        dyadicPrefix n A₁ B m ⟨i, him⟩ ⟨j, hjm⟩ := by rw [dyadicPrefix_succ_apply]; simp [him, hjm]
    exact hstep.trans (ih him hjm)

private lemma lt_two_pow_add_max_succ_left (n i j : ℕ) : i < 2 ^ (n + (max i j + 1)) :=
  lt_of_le_of_lt (le_max_left i j)
    (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right zero_lt_two (by omega)))

private lemma lt_two_pow_add_max_succ_right (n i j : ℕ) : j < 2 ^ (n + (max i j + 1)) :=
  lt_of_le_of_lt (le_max_right i j)
    (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right zero_lt_two (by omega)))

private def ofDyadicBlocksMatrix {R : Type*} [Zero R] (n : ℕ)
    (A₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (B : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ dyadicPrefix n A₁ B (max i j + 1)
    ⟨i, lt_two_pow_add_max_succ_left n i j⟩ ⟨j, lt_two_pow_add_max_succ_right n i j⟩

private lemma ofDyadicBlocksMatrix_apply_of_lt {R : Type*} [Zero R] (n : ℕ)
    (A₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (B : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R)
    (k : ℕ) {i j : ℕ} (hi : i < 2 ^ (n + k)) (hj : j < 2 ^ (n + k)) :
    ofDyadicBlocksMatrix n A₁ B i j = dyadicPrefix n A₁ B k ⟨i, hi⟩ ⟨j, hj⟩ := by
  let K := max (max i j + 1) k
  have hiK : i < 2 ^ (n + K) :=
    lt_of_lt_of_le hi (Nat.pow_le_pow_right zero_lt_two (Nat.add_le_add_left (le_max_right _ _) n))
  have hjK : j < 2 ^ (n + K) :=
    lt_of_lt_of_le hj (Nat.pow_le_pow_right zero_lt_two (Nat.add_le_add_left (le_max_right _ _) n))
  exact (dyadicPrefix_eq_of_le n A₁ B (le_max_left _ _) _ _ hiK hjK).symm.trans
    (dyadicPrefix_eq_of_le n A₁ B (le_max_right _ _) hi hj hiK hjK)

private lemma dyadicPrefix_eq_zero_of_div_lt {R : Type*} [Zero R] (n : ℕ)
    (A₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (B : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R) :
    ∀ (k : ℕ) (i j : Fin (2 ^ (n + k))), j.1 / 2 ^ n < i.1 / 2 ^ n →
      dyadicPrefix n A₁ B k i j = 0
  | 0, i, j, hij => by
    have hi0 : i.1 < 2 ^ n := i.2; have hj0 : j.1 < 2 ^ n := j.2
    rw [Nat.div_eq_of_lt hj0, Nat.div_eq_of_lt hi0] at hij; exact False.elim (lt_irrefl 0 hij)
  | k + 1, i, j, hij => by
    rw [dyadicPrefix_succ_apply]; split_ifs with hi hj hj'
    · exact dyadicPrefix_eq_zero_of_div_lt n A₁ B k ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
    · exact False.elim (not_le_of_gt hij (Nat.div_le_div_right (le_trans hi.le (le_of_not_gt hj))))
    · rfl
    · have hi_div := sub_two_pow_div n k i.1 (le_of_not_gt hi)
      have hj_div := sub_two_pow_div n k j.1 (le_of_not_gt hj')
      rw [hi_div, hj_div] at hij
      exact dyadicPrefix_eq_zero_of_div_lt n A₁ B k ⟨i.1 - 2 ^ (n + k), fin_sub_two_pow_lt i hi⟩
        ⟨j.1 - 2 ^ (n + k), fin_sub_two_pow_lt j hj'⟩ (Nat.add_lt_add_iff_left.mp hij)

private lemma ofDyadicBlocksMatrix_shift_pow {R : Type*} [Zero R] (n : ℕ)
    (A₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (B : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R)
    (k : ℕ) {i j : ℕ} (hi : i < 2 ^ (n + k)) (hj : j < 2 ^ (n + k)) :
    ofDyadicBlocksMatrix n A₁ B (2 ^ (n + k) + i) (2 ^ (n + k) + j) =
      ofDyadicBlocksMatrix n A₁ B i j := by
  have hi1 : 2 ^ (n + k) + i < 2 ^ (n + (k + 1)) := by rw [← Nat.add_assoc, pow_succ]; omega
  have hj1 : 2 ^ (n + k) + j < 2 ^ (n + (k + 1)) := by rw [← Nat.add_assoc, pow_succ]; omega
  rw [ofDyadicBlocksMatrix_apply_of_lt n A₁ B (k + 1) hi1 hj1,
    ofDyadicBlocksMatrix_apply_of_lt n A₁ B k hi hj, dyadicPrefix_succ_apply]
  have hni : ¬ 2 ^ (n + k) + i < 2 ^ (n + k) := by omega
  have hnj : ¬ 2 ^ (n + k) + j < 2 ^ (n + k) := by omega
  simp [hni, hnj]

private lemma ofDyadicBlocksMatrix_diag_periodic {R : Type*} [Zero R] (n : ℕ)
    (A₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (B : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R) (m : ℕ) (hm : n ≤ m) :
    ∀ (d : ℕ) {t r s : ℕ}, t < 2 ^ d → r < 2 ^ m → s < 2 ^ m →
      ofDyadicBlocksMatrix n A₁ B (t * 2 ^ m + r) (t * 2 ^ m + s) =
        ofDyadicBlocksMatrix n A₁ B r s
  | 0, t, _, _, ht, _, _ => by simp [show t = 0 by omega]
  | d + 1, t, r, s, ht, hr, hs => by
    by_cases htd : t < 2 ^ d
    · exact ofDyadicBlocksMatrix_diag_periodic n A₁ B m hm d htd hr hs
    · push Not at htd
      let k := (m - n) + d
      have ht_sub : t - 2 ^ d < 2 ^ d := by rw [pow_succ] at ht; omega
      have hpow : 2 ^ (n + k) = 2 ^ d * 2 ^ m := by rw [show n + k = m + d by omega, pow_add]; ring
      have hmul : t * 2 ^ m = 2 ^ (n + k) + (t - 2 ^ d) * 2 ^ m := by
        rw [hpow, ← add_mul, Nat.add_sub_of_le htd]
      have hle : (t - 2 ^ d + 1) * 2 ^ m ≤ 2 ^ (n + k) :=
        hpow ▸ Nat.mul_le_mul_right _ ht_sub
      rw [add_mul, one_mul] at hle
      rw [show t * 2 ^ m + r = 2 ^ (n + k) + ((t - 2 ^ d) * 2 ^ m + r) by omega,
        show t * 2 ^ m + s = 2 ^ (n + k) + ((t - 2 ^ d) * 2 ^ m + s) by omega,
        ofDyadicBlocksMatrix_shift_pow n A₁ B k (by omega) (by omega)]
      exact ofDyadicBlocksMatrix_diag_periodic n A₁ B m hm d ht_sub hr hs

private lemma isDyadicBlockLevel_ofDyadicBlocksMatrix {R : Type*} [Zero R] (n : ℕ)
    (A₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (B : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R) :
    IsDyadicBlockLevel n (ofDyadicBlocksMatrix n A₁ B) := by
  refine ⟨fun i j hij ↦ dyadicPrefix_eq_zero_of_div_lt n A₁ B (max i j + 1)
    ⟨i, lt_two_pow_add_max_succ_left n i j⟩ ⟨j, lt_two_pow_add_max_succ_right n i j⟩ hij,
    fun t r s hr hs ↦ ofDyadicBlocksMatrix_diag_periodic n A₁ B n le_rfl (t + 1)
      (lt_of_lt_of_le (Nat.lt_succ_self t) Nat.lt_two_pow_self.le) hr hs,
    fun k t r s hr hs ↦ ?_⟩
  rw [Nat.add_assoc (t * 2 ^ (n + k + 1)) (2 ^ (n + k)) s]
  exact ofDyadicBlocksMatrix_diag_periodic n A₁ B (n + k + 1) (by omega) (t + 1)
    (lt_of_lt_of_le (Nat.lt_succ_self t) Nat.lt_two_pow_self.le)
    (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)

/-- Construct the column-finite matrix $[n; A_1, A_2, A_3, \dots] \in \mathrm{Matrix.ColFinite}\;
\mathbb{N}\;R$ from a head block $A_1 \in \mathbb{M}_{2^n}(R)$ and recursive off-diagonal block
sequence $B_k = A_{k+2} \in \mathbb{M}_{2^{n+k}}(R)$ ($k \in \mathbb{N}$). -/
def ofDyadicBlocks {R : Type*} [Ring R] (n : ℕ) (A₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (B : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R) : Matrix.ColFinite ℕ R :=
  Matrix.ColFinite.ofMatrix (ofDyadicBlocksMatrix n A₁ B)
    (isDyadicBlockLevel_ofDyadicBlocksMatrix n A₁ B).isColFinite

/-- Entrywise stabilization formula for `ofDyadicBlocks` on any $2^{n+k} \times 2^{n+k}$ top-left
corner. -/
theorem ofDyadicBlocks_apply_of_lt {R : Type*} [Ring R] (n : ℕ)
    (A₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (B : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R)
    (k : ℕ) {i j : ℕ} (hi : i < 2 ^ (n + k)) (hj : j < 2 ^ (n + k)) :
    ofDyadicBlocks n A₁ B i j = dyadicPrefix n A₁ B k ⟨i, hi⟩ ⟨j, hj⟩ :=
  ofDyadicBlocksMatrix_apply_of_lt n A₁ B k hi hj

/-- Evaluation of `ofDyadicBlocks n A₁ B` on the head $2^n \times 2^n$ block recovers $A_1$. -/
@[simp, grind =]
theorem ofDyadicBlocks_apply_head {R : Type*} [Ring R] (n : ℕ)
    (A₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (B : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R) (r s : Fin (2 ^ n)) :
    ofDyadicBlocks n A₁ B r.1 s.1 = A₁ r s :=
  ofDyadicBlocks_apply_of_lt n A₁ B 0 r.2 s.2

/-- Evaluation of `ofDyadicBlocks n A₁ B` on the $k$-th superdiagonal $2^{n+k} \times 2^{n+k}$
block recovers $B_k$. -/
@[simp, grind =]
theorem ofDyadicBlocks_apply_offDiag {R : Type*} [Ring R] (n : ℕ)
    (A₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (B : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R)
    (k : ℕ) (r s : Fin (2 ^ (n + k))) :
    ofDyadicBlocks n A₁ B r.1 (2 ^ (n + k) + s.1) = B k r s := by
  have hr1 : r.1 < 2 ^ (n + (k + 1)) := by rw [← Nat.add_assoc, pow_succ]; have := r.2; omega
  have hs1 : 2 ^ (n + k) + s.1 < 2 ^ (n + (k + 1)) := by
    rw [← Nat.add_assoc, pow_succ]; have := s.2; omega
  rw [ofDyadicBlocks_apply_of_lt n A₁ B (k + 1) hr1 hs1, dyadicPrefix_succ_apply]
  have hns : ¬ 2 ^ (n + k) + s.1 < 2 ^ (n + k) := by omega
  simp [r.2, hns]

/-- Every matrix constructed via `ofDyadicBlocks n A₁ B` has dyadic block level $n$. -/
theorem isDyadicBlockLevel_ofDyadicBlocks {R : Type*} [Ring R] (n : ℕ)
    (A₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (B : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R) :
    IsDyadicBlockLevel n (ofDyadicBlocks n A₁ B).toMatrix :=
  isDyadicBlockLevel_ofDyadicBlocksMatrix n A₁ B

/-- Canonical reconstruction of any column-finite matrix $A$ of dyadic block level $n$ as
`ofDyadicBlocks n` applied to its head $2^n \times 2^n$ block and recursive off-diagonal blocks. -/
theorem eq_ofDyadicBlocks_of_isDyadicBlockLevel {R : Type*} [Ring R] {n : ℕ}
    {A : Matrix.ColFinite ℕ R} (hA : IsDyadicBlockLevel n A.toMatrix) :
    A = ofDyadicBlocks n (Matrix.of fun r s ↦ A r.1 s.1)
      (fun k ↦ Matrix.of fun r s ↦ A r.1 (2 ^ (n + k) + s.1)) := by
  have hprefix : ∀ (k : ℕ) (i j : Fin (2 ^ (n + k))),
      A i.1 j.1 = dyadicPrefix n (Matrix.of fun r s ↦ A r.1 s.1)
        (fun m ↦ Matrix.of fun r s ↦ A r.1 (2 ^ (n + m) + s.1)) k i j := by
    intro k; induction k with
    | zero => intro i j; rfl
    | succ k ih =>
      intro i j
      have hAk : IsDyadicBlockLevel (n + k) A.toMatrix := hA.mono (Nat.le_add_right n k)
      rw [dyadicPrefix_succ_apply]; split_ifs with hi hj hj'
      · exact ih ⟨i.1, hi⟩ ⟨j.1, hj⟩
      · change A i.1 j.1 = A i.1 (2 ^ (n + k) + (j.1 - 2 ^ (n + k)))
        rw [Nat.add_sub_of_le (le_of_not_gt hj)]
      · have hi_le : 2 ^ (n + k) ≤ i.1 := le_of_not_gt hi
        have hi_sub : i.1 - 2 ^ (n + k) < 2 ^ (n + k) := fin_sub_two_pow_lt i hi
        have hi_div : i.1 / 2 ^ (n + k) = 1 := by
          conv_lhs => rw [show i.1 = 1 * 2 ^ (n + k) + (i.1 - 2 ^ (n + k)) by omega]
          exact mul_add_div_two_pow 1 (n + k) _ hi_sub
        exact colFinite_apply_eq_zero hAk (by rw [Nat.div_eq_of_lt hj', hi_div]; exact zero_lt_one)
      · have hi_sub : i.1 - 2 ^ (n + k) < 2 ^ (n + k) := fin_sub_two_pow_lt i hi
        have hj_sub : j.1 - 2 ^ (n + k) < 2 ^ (n + k) := fin_sub_two_pow_lt j hj'
        have hshift := colFinite_diag_shift hAk 1 hi_sub hj_sub
        rw [one_mul, Nat.add_sub_of_le (le_of_not_gt hi),
          Nat.add_sub_of_le (le_of_not_gt hj')] at hshift
        exact hshift.trans (ih ⟨i.1 - 2 ^ (n + k), hi_sub⟩ ⟨j.1 - 2 ^ (n + k), hj_sub⟩)
  ext i j
  rw [ofDyadicBlocks_apply_of_lt n _ _ (max i j + 1)
    (lt_two_pow_add_max_succ_left n i j) (lt_two_pow_add_max_succ_right n i j)]
  exact hprefix (max i j + 1) ⟨i, _⟩ ⟨j, _⟩

/-- Exact equivalence between `IsDyadicBlockLevel n A.toMatrix` and presentation in the block form
$[n; A_1, A_2, A_3, \dots]$ via `ofDyadicBlocks`. -/
theorem isDyadicBlockLevel_iff_exists_ofDyadicBlocks {R : Type*} [Ring R] (n : ℕ)
    (A : Matrix.ColFinite ℕ R) :
    IsDyadicBlockLevel n A.toMatrix ↔
      ∃ (A₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
        (B : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R),
        A = ofDyadicBlocks n A₁ B :=
  ⟨fun hA ↦ ⟨_, _, eq_ofDyadicBlocks_of_isDyadicBlockLevel hA⟩,
   fun ⟨A₁, B, hEq⟩ ↦ hEq ▸ isDyadicBlockLevel_ofDyadicBlocks n A₁ B⟩

private lemma mul_apply_eq_sum_of_isDyadicBlockLevel {R : Type*} [Ring R] {m : ℕ}
    {A B : Matrix.ColFinite ℕ R}
    (hA : IsDyadicBlockLevel m A.toMatrix) (hB : IsDyadicBlockLevel m B.toMatrix)
    (t : ℕ) {r s : ℕ} (hr : r < 2 ^ m) (hs : s < 2 ^ m) :
    (A * B) (t * 2 ^ m + r) (t * 2 ^ m + s) = ∑ u : Fin (2 ^ m), A r u.1 * B u.1 s := by
  let emb : Fin (2 ^ m) ↪ ℕ :=
    ⟨fun u ↦ t * 2 ^ m + u.1, fun u v huv ↦ Fin.ext (by dsimp at huv; omega)⟩
  rw [Matrix.ColFinite.mul_apply, finsum_eq_sum_of_support_subset (s := Finset.univ.map emb)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change A (t * 2 ^ m + r) (t * 2 ^ m + u.1) * B (t * 2 ^ m + u.1) (t * 2 ^ m + s) = _
    rw [colFinite_diag_shift hA t hr u.2, colFinite_diag_shift hB t u.2 hs]
  · intro k hk
    rw [Function.mem_support] at hk
    have hAk : A (t * 2 ^ m + r) k ≠ 0 := fun h0 ↦ hk (by rw [h0, zero_mul])
    have hBk : B k (t * 2 ^ m + s) ≠ 0 := fun h0 ↦ hk (by rw [h0, mul_zero])
    have hle1 : t ≤ k / 2 ^ m := by
      by_contra hlt; push Not at hlt
      exact hAk (colFinite_apply_eq_zero hA (by rwa [mul_add_div_two_pow t m r hr]))
    have hle2 : k / 2 ^ m ≤ t := by
      by_contra hlt; push Not at hlt
      exact hBk (colFinite_apply_eq_zero hB (by rwa [mul_add_div_two_pow t m s hs]))
    rw [Finset.mem_coe, Finset.mem_map]
    refine ⟨⟨k % 2 ^ m, Nat.mod_lt k (pow_pos zero_lt_two m)⟩, Finset.mem_univ _, ?_⟩
    change t * 2 ^ m + k % 2 ^ m = k
    rw [← le_antisymm hle2 hle1, mul_comm, Nat.div_add_mod]

private lemma isDyadicBlockLevel_mul {R : Type*} [Ring R] {n : ℕ} {A B : Matrix.ColFinite ℕ R}
    (hA : IsDyadicBlockLevel n A.toMatrix) (hB : IsDyadicBlockLevel n B.toMatrix) :
    IsDyadicBlockLevel n (A * B).toMatrix := by
  refine ⟨fun i j hij ↦ ?_, fun t r s hr hs ↦ ?_, fun k t r s hr hs ↦ ?_⟩
  · rw [Matrix.ColFinite.toMatrix_apply, Matrix.ColFinite.mul_apply]
    refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
    by_cases hik : k / 2 ^ n < i / 2 ^ n
    · rw [colFinite_apply_eq_zero hA hik, zero_mul]
    · rw [colFinite_apply_eq_zero hB (by omega), mul_zero]
  · change (A * B) (t * 2 ^ n + r) (t * 2 ^ n + s) = (A * B) r s
    have h0 := mul_apply_eq_sum_of_isDyadicBlockLevel hA hB 0 hr hs
    rw [zero_mul, zero_add, zero_add] at h0
    exact (mul_apply_eq_sum_of_isDyadicBlockLevel hA hB t hr hs).trans h0.symm
  · change (A * B) (t * 2 ^ (n + k + 1) + r) (t * 2 ^ (n + k + 1) + 2 ^ (n + k) + s) =
      (A * B) r (2 ^ (n + k) + s)
    have hm : n ≤ n + k + 1 := by omega
    have hr' : r < 2 ^ (n + k + 1) := by rw [pow_succ]; omega
    have hs' : 2 ^ (n + k) + s < 2 ^ (n + k + 1) := by rw [pow_succ]; omega
    have h0 := mul_apply_eq_sum_of_isDyadicBlockLevel (hA.mono hm) (hB.mono hm) 0 hr' hs'
    rw [zero_mul, zero_add, zero_add] at h0
    rw [Nat.add_assoc (t * 2 ^ (n + k + 1)) (2 ^ (n + k)) s]
    exact (mul_apply_eq_sum_of_isDyadicBlockLevel (hA.mono hm) (hB.mono hm) t hr' hs').trans h0.symm

private lemma isDyadicBlockLevel_one (R : Type*) [Ring R] (n : ℕ) :
    IsDyadicBlockLevel n (1 : Matrix.ColFinite ℕ R).toMatrix := by
  refine ⟨fun i j hij ↦ ?_, fun t r s hr hs ↦ ?_, fun k t r s hr hs ↦ ?_⟩
  · rw [Matrix.ColFinite.toMatrix_apply]
    exact Matrix.ColFinite.one_apply_ne fun h ↦ by subst h; exact lt_irrefl _ hij
  · by_cases hrs : r = s
    · subst hrs; simp
    · rw [Matrix.ColFinite.toMatrix_apply, Matrix.ColFinite.one_apply_ne (by omega),
        Matrix.ColFinite.toMatrix_apply, Matrix.ColFinite.one_apply_ne hrs]
  · rw [Matrix.ColFinite.toMatrix_apply, Matrix.ColFinite.one_apply_ne (by omega),
      Matrix.ColFinite.toMatrix_apply, Matrix.ColFinite.one_apply_ne (by omega)]

/-- Unital subring of `Matrix.ColFinite ℕ R` consisting of matrices of fixed dyadic block level
$n$. -/
noncomputable def dyadicLevelSubring (n : ℕ) (R : Type*) [Ring R] :
    Subring (Matrix.ColFinite ℕ R) where
  carrier := {A : Matrix.ColFinite ℕ R | IsDyadicBlockLevel n A.toMatrix}
  mul_mem' {A B} hA hB := isDyadicBlockLevel_mul hA hB
  one_mem' := isDyadicBlockLevel_one R n
  add_mem' {A B} hA hB :=
    ⟨fun i j hij ↦ by
      change A i j + B i j = 0
      rw [colFinite_apply_eq_zero hA hij, colFinite_apply_eq_zero hB hij, add_zero],
     fun t r s hr hs ↦ by
      change A _ _ + B _ _ = A r s + B r s
      rw [colFinite_diag_shift hA t hr hs, colFinite_diag_shift hB t hr hs],
     fun k t r s hr hs ↦ by
      change A _ _ + B _ _ = A _ _ + B _ _
      rw [colFinite_offDiag_shift hA k t hr hs, colFinite_offDiag_shift hB k t hr hs]⟩
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩
  neg_mem' {A} hA :=
    ⟨fun i j hij ↦ by change -A i j = 0; rw [colFinite_apply_eq_zero hA hij, neg_zero],
     fun t r s hr hs ↦ by change -A _ _ = -A r s; rw [colFinite_diag_shift hA t hr hs],
     fun k t r s hr hs ↦ by change -A _ _ = -A _ _; rw [colFinite_offDiag_shift hA k t hr hs]⟩

/-- Underlying carrier of `dyadicLevelSubring n R`. -/
theorem dyadicLevelSubring_def (n : ℕ) (R : Type*) [Ring R] :
    (dyadicLevelSubring n R : Set (Matrix.ColFinite ℕ R)) =
      {A : Matrix.ColFinite ℕ R | IsDyadicBlockLevel n A.toMatrix} := by rfl

/-- Membership equivalence for `dyadicLevelSubring n R`. -/
@[simp, grind =]
theorem mem_dyadicLevelSubring_iff {R : Type*} [Ring R] {n : ℕ} {A : Matrix.ColFinite ℕ R} :
    A ∈ dyadicLevelSubring n R ↔ IsDyadicBlockLevel n A.toMatrix := by rfl

/-- Monotonicity of `dyadicLevelSubring` in the dyadic scale parameter $n$. -/
theorem dyadicLevelSubring_mono (R : Type*) [Ring R] {n m : ℕ} (hnm : n ≤ m) :
    dyadicLevelSubring n R ≤ dyadicLevelSubring m R := fun _ hA ↦ hA.mono hnm

/-- The unital subring $S \le \mathrm{Matrix.ColFinite}\;\mathbb{N}\;R$ of recursive dyadic
block-upper-triangular matrices $[n_A; A_1, A_2, A_3, \dots]$ across all levels $n_A \in
\mathbb{N}$. -/
noncomputable def dyadicBlockSubring (R : Type*) [Ring R] : Subring (Matrix.ColFinite ℕ R) where
  carrier := {A : Matrix.ColFinite ℕ R | ∃ n : ℕ, IsDyadicBlockLevel n A.toMatrix}
  mul_mem' := fun ⟨nA, hA⟩ ⟨nB, hB⟩ ↦ ⟨max nA nB, (dyadicLevelSubring (max nA nB) R).mul_mem
    (hA.mono (le_max_left _ _)) (hB.mono (le_max_right _ _))⟩
  one_mem' := ⟨0, (dyadicLevelSubring 0 R).one_mem⟩
  add_mem' := fun ⟨nA, hA⟩ ⟨nB, hB⟩ ↦ ⟨max nA nB, (dyadicLevelSubring (max nA nB) R).add_mem
    (hA.mono (le_max_left _ _)) (hB.mono (le_max_right _ _))⟩
  zero_mem' := ⟨0, (dyadicLevelSubring 0 R).zero_mem⟩
  neg_mem' := fun ⟨n, hA⟩ ↦ ⟨n, (dyadicLevelSubring n R).neg_mem hA⟩

/-- Underlying carrier of `dyadicBlockSubring R`. -/
theorem dyadicBlockSubring_def (R : Type*) [Ring R] :
    (dyadicBlockSubring R : Set (Matrix.ColFinite ℕ R)) =
      {A : Matrix.ColFinite ℕ R | ∃ n : ℕ, IsDyadicBlockLevel n A.toMatrix} := by rfl

/-- Membership equivalence for `dyadicBlockSubring R`. -/
@[simp, grind =]
theorem mem_dyadicBlockSubring_iff {R : Type*} [Ring R] {A : Matrix.ColFinite ℕ R} :
    A ∈ dyadicBlockSubring R ↔ ∃ n : ℕ, IsDyadicBlockLevel n A.toMatrix := by rfl

/-- Every level-$n$ dyadic subring is contained in `dyadicBlockSubring R`. -/
theorem dyadicLevelSubring_le_dyadicBlockSubring (R : Type*) [Ring R] (n : ℕ) :
    dyadicLevelSubring n R ≤ dyadicBlockSubring R := fun _ hA ↦ ⟨n, hA⟩

end DyadicPredicateAndConstructor

/-! ### 2. Truncation homomorphisms, block-diagonal embeddings, and unit lifting -/

section TruncationAndLifting

/-- Unital ring homomorphism restricting `dyadicLevelSubring n R` to its top-left
$2^n \times 2^n$ matrix block. -/
noncomputable def truncLevelHom (R : Type*) [Ring R] (n : ℕ) :
    dyadicLevelSubring n R →+* Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R where
  toFun A := Matrix.of fun i j ↦ A.1 i.1 j.1
  map_one' := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · change (1 : Matrix.ColFinite ℕ R) i.1 j.1 = (1 : Matrix _ _ R) i j
      rw [Matrix.ColFinite.one_apply_ne (fun h ↦ hij (Fin.ext h)), Matrix.one_apply_ne hij]
  map_mul' A B := by
    ext i j
    have h := mul_apply_eq_sum_of_isDyadicBlockLevel A.2 B.2 0 i.2 j.2
    rwa [zero_mul, zero_add, zero_add] at h
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Explicit definition of `truncLevelHom`. -/
theorem truncLevelHom_def (R : Type*) [Ring R] (n : ℕ) (A : dyadicLevelSubring n R) :
    truncLevelHom R n A = Matrix.of fun i j ↦ A.1 i.1 j.1 := by rfl

/-- Entrywise evaluation of `truncLevelHom`. -/
@[simp, grind =]
theorem truncLevelHom_apply (R : Type*) [Ring R] (n : ℕ) (A : dyadicLevelSubring n R)
    (i j : Fin (2 ^ n)) : truncLevelHom R n A i j = A.1 i.1 j.1 := by rfl

/-- Unital ring homomorphism restricting `dyadicLevelSubring n R` to the top-left
$2^m \times 2^m$ matrix block for any scale $m \ge n$. -/
noncomputable def truncHom (R : Type*) [Ring R] {n m : ℕ} (hnm : n ≤ m) :
    dyadicLevelSubring n R →+* Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R :=
  (truncLevelHom R m).comp (Subring.inclusion (dyadicLevelSubring_mono R hnm))

/-- Explicit definition of `truncHom`. -/
theorem truncHom_def (R : Type*) [Ring R] {n m : ℕ} (hnm : n ≤ m) :
    truncHom R hnm =
      (truncLevelHom R m).comp (Subring.inclusion (dyadicLevelSubring_mono R hnm)) := by rfl

/-- Entrywise evaluation of `truncHom`. -/
@[simp, grind =]
theorem truncHom_apply (R : Type*) [Ring R] {n m : ℕ} (hnm : n ≤ m) (A : dyadicLevelSubring n R)
    (i j : Fin (2 ^ m)) : truncHom R hnm A i j = A.1 i.1 j.1 := by rfl

private def dyadicSplitEquiv (m : ℕ) : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))

@[simp] private lemma dyadicSplitEquiv_inl_val (m : ℕ) (r : Fin (2 ^ m)) :
    (dyadicSplitEquiv m (Sum.inl r)).1 = r.1 := by simp [dyadicSplitEquiv]

@[simp] private lemma dyadicSplitEquiv_inr_val (m : ℕ) (s : Fin (2 ^ m)) :
    (dyadicSplitEquiv m (Sum.inr s)).1 = 2 ^ m + s.1 := by simp [dyadicSplitEquiv, Nat.add_comm]

private lemma truncLevelHom_succ_eq_reindex_fromBlocks {R : Type*} [Ring R] {n : ℕ}
    {A : Matrix.ColFinite ℕ R} (hA : IsDyadicBlockLevel n A.toMatrix) (k : ℕ) :
    truncLevelHom R (n + (k + 1))
        ⟨A, mem_dyadicLevelSubring_iff.mpr (hA.mono (Nat.le_add_right n (k + 1)))⟩ =
      Matrix.reindex (dyadicSplitEquiv (n + k)) (dyadicSplitEquiv (n + k))
        (Matrix.fromBlocks
          (truncLevelHom R (n + k)
            ⟨A, mem_dyadicLevelSubring_iff.mpr (hA.mono (Nat.le_add_right n k))⟩)
          (Matrix.of fun r s ↦ A r.1 (2 ^ (n + k) + s.1)) 0
          (truncLevelHom R (n + k)
            ⟨A, mem_dyadicLevelSubring_iff.mpr (hA.mono (Nat.le_add_right n k))⟩)) := by
  have hAk : IsDyadicBlockLevel (n + k) A.toMatrix := hA.mono (Nat.le_add_right n k)
  ext i j
  obtain ⟨i', rfl⟩ := (dyadicSplitEquiv (n + k)).surjective i
  obtain ⟨j', rfl⟩ := (dyadicSplitEquiv (n + k)).surjective j
  rcases i' with r | r <;> rcases j' with s | s
  · simp
  · simp
  · have hr_div : (2 ^ (n + k) + r.1) / 2 ^ (n + k) = 1 := by
      rw [show 2 ^ (n + k) + r.1 = 1 * 2 ^ (n + k) + r.1 by ring]
      exact mul_add_div_two_pow 1 (n + k) r.1 r.2
    have h0 : A (2 ^ (n + k) + r.1) s.1 = 0 :=
      colFinite_apply_eq_zero hAk (by rw [Nat.div_eq_of_lt s.2, hr_div]; exact zero_lt_one)
    simpa using h0
  · have hshift := colFinite_diag_shift hAk 1 r.2 s.2
    rw [one_mul] at hshift
    simpa using hshift

private lemma dyadicPrefix_succ_eq_reindex_fromBlocks {R : Type*} [Ring R] (n : ℕ)
    (A₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (B : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R) (k : ℕ) :
    dyadicPrefix n A₁ B (k + 1) =
      Matrix.reindex (dyadicSplitEquiv (n + k)) (dyadicSplitEquiv (n + k))
        (Matrix.fromBlocks (dyadicPrefix n A₁ B k) (B k) 0 (dyadicPrefix n A₁ B k)) := by
  ext i j
  obtain ⟨i', rfl⟩ := (dyadicSplitEquiv (n + k)).surjective i
  obtain ⟨j', rfl⟩ := (dyadicSplitEquiv (n + k)).surjective j
  rw [dyadicPrefix_succ_apply]
  rcases i' with r | r <;> rcases j' with s | s
  · simp [r.2, s.2]
  · have hns : ¬ 2 ^ (n + k) + s.1 < 2 ^ (n + k) := by omega
    simp [r.2, hns]
  · have hnr : ¬ 2 ^ (n + k) + r.1 < 2 ^ (n + k) := by omega
    simp [hnr, s.2]
  · have hnr : ¬ 2 ^ (n + k) + r.1 < 2 ^ (n + k) := by omega
    have hns : ¬ 2 ^ (n + k) + s.1 < 2 ^ (n + k) := by omega
    simp [hnr, hns]

/-- The $2^n$-block-diagonal column-finite matrix $[n; M, 0, 0, \dots]$ repeating a finite block
$M \in \mathbb{M}_{2^n}(R)$ along the main diagonal. -/
noncomputable def blockDiagColFinite {R : Type*} [Ring R] (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) : Matrix.ColFinite ℕ R :=
  ofDyadicBlocks n M (fun _ ↦ 0)

/-- Explicit definition of `blockDiagColFinite`. -/
theorem blockDiagColFinite_def {R : Type*} [Ring R] (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    blockDiagColFinite n M = ofDyadicBlocks n M (fun _ ↦ 0) := by rfl

/-- Every `blockDiagColFinite n M` has dyadic block level $n$. -/
theorem isDyadicBlockLevel_blockDiagColFinite {R : Type*} [Ring R] (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    IsDyadicBlockLevel n (blockDiagColFinite n M).toMatrix :=
  isDyadicBlockLevel_ofDyadicBlocks n M (fun _ ↦ 0)

private lemma div_two_pow_lt_of_lt_add (n k r : ℕ) (hr : r < 2 ^ (n + k)) :
    r / 2 ^ n < 2 ^ k := by
  rwa [Nat.div_lt_iff_lt_mul (pow_pos zero_lt_two n), mul_comm, ← pow_add]

private lemma add_pow_div_two_pow (n k s : ℕ) :
    (2 ^ (n + k) + s) / 2 ^ n = 2 ^ k + s / 2 ^ n := by
  rw [pow_add, mul_comm (2 ^ n) (2 ^ k), mul_comm (2 ^ k) (2 ^ n),
    Nat.mul_add_div (pow_pos zero_lt_two n)]

/-- Explicit quotient-remainder entrywise formula for `blockDiagColFinite n M`. -/
theorem blockDiagColFinite_apply {R : Type*} [Ring R] (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) (i j : ℕ) :
    blockDiagColFinite n M i j =
      if i / 2 ^ n = j / 2 ^ n then
        M ⟨i % 2 ^ n, Nat.mod_lt i (pow_pos zero_lt_two n)⟩
          ⟨j % 2 ^ n, Nat.mod_lt j (pow_pos zero_lt_two n)⟩
      else 0 := by
  let hpos : 0 < 2 ^ n := pow_pos zero_lt_two n
  let Q : Matrix ℕ ℕ R := Matrix.of fun p q ↦
    if p / 2 ^ n = q / 2 ^ n then
      M ⟨p % 2 ^ n, Nat.mod_lt p hpos⟩ ⟨q % 2 ^ n, Nat.mod_lt q hpos⟩
    else 0
  have hQ : IsDyadicBlockLevel n Q := by
    refine ⟨fun p q hpq ↦ ?_, fun t r s hr hs ↦ ?_, fun k t r s hr hs ↦ ?_⟩
    · change (if p / 2 ^ n = q / 2 ^ n then _ else 0) = 0; simp [ne_of_gt hpq]
    · change (if _ = _ then _ else 0) = (if _ = _ then _ else 0)
      simp [mul_add_div_two_pow _ _ _ hr, mul_add_div_two_pow _ _ _ hs,
        mul_add_mod_two_pow _ _ _ hr, mul_add_mod_two_pow _ _ _ hs,
        Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs]
    · have h1 : (t * 2 ^ (n + k + 1) + r) / 2 ^ n = (t * 2 ^ (k + 1)) + r / 2 ^ n := by
        rw [show t * 2 ^ (n + k + 1) = (t * 2 ^ (k + 1)) * 2 ^ n by
              rw [Nat.add_assoc, pow_add]; ring,
            mul_comm _ (2 ^ n), Nat.mul_add_div hpos]
      have h2 : (t * 2 ^ (n + k + 1) + 2 ^ (n + k) + s) / 2 ^ n =
          (t * 2 ^ (k + 1) + 2 ^ k) + s / 2 ^ n := by
        rw [show t * 2 ^ (n + k + 1) + 2 ^ (n + k) = (t * 2 ^ (k + 1) + 2 ^ k) * 2 ^ n by
          rw [Nat.add_assoc n k 1, pow_add, pow_add]; ring,
          mul_comm _ (2 ^ n), Nat.mul_add_div hpos]
      have hr_div : r / 2 ^ n < 2 ^ k := div_two_pow_lt_of_lt_add n k r hr
      have hne1 : (t * 2 ^ (n + k + 1) + r) / 2 ^ n ≠
          (t * 2 ^ (n + k + 1) + 2 ^ (n + k) + s) / 2 ^ n := by
        rw [h1, h2]
        exact ne_of_lt (lt_of_lt_of_le (Nat.add_lt_add_left hr_div _) (Nat.le_add_right _ _))
      have hne0 : r / 2 ^ n ≠ (2 ^ (n + k) + s) / 2 ^ n := by
        rw [add_pow_div_two_pow]
        exact ne_of_lt (lt_of_lt_of_le hr_div (Nat.le_add_right _ _))
      change (if _ = _ then _ else 0) = (if _ = _ then _ else 0); simp [hne1, hne0]
  let Qcf : Matrix.ColFinite ℕ R := Matrix.ColFinite.ofMatrix Q hQ.isColFinite
  have hQ_eq : Qcf = blockDiagColFinite n M := by
    rw [eq_ofDyadicBlocks_of_isDyadicBlockLevel (A := Qcf) hQ, blockDiagColFinite_def]
    congr 1
    · ext r s; change (if r.1 / 2 ^ n = s.1 / 2 ^ n then _ else 0) = M r s
      simp [Nat.div_eq_of_lt r.2, Nat.div_eq_of_lt s.2, Nat.mod_eq_of_lt r.2, Nat.mod_eq_of_lt s.2]
    · funext k; ext r s
      have hr_div : r.1 / 2 ^ n < 2 ^ k := div_two_pow_lt_of_lt_add n k r.1 r.2
      have hne : r.1 / 2 ^ n ≠ (2 ^ (n + k) + s.1) / 2 ^ n := by
        rw [add_pow_div_two_pow]; exact ne_of_lt (lt_of_lt_of_le hr_div (Nat.le_add_right _ _))
      change (if r.1 / 2 ^ n = (2 ^ (n + k) + s.1) / 2 ^ n then _ else 0) = 0; simp [hne]
  exact (congrFun (congrFun (congrArg DFunLike.coe hQ_eq) i) j).symm

/-- Unital ring homomorphism $M \mapsto [n; M, 0, 0, \dots]$ embedding $\mathbb{M}_{2^n}(R)$ into
`dyadicBlockSubring R` by repeating $M$ along the $2^n \times 2^n$ diagonal blocks. -/
noncomputable def blockDiagDyadic (R : Type*) [Ring R] (n : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R →+* dyadicBlockSubring R where
  toFun M := ⟨blockDiagColFinite n M, n, isDyadicBlockLevel_blockDiagColFinite n M⟩
  map_one' := by
    ext i j; change blockDiagColFinite n 1 i j = (1 : Matrix.ColFinite ℕ R) i j
    rw [blockDiagColFinite_apply]; split_ifs with hdiv
    · by_cases hij : i = j
      · subst hij; simp
      · have hmod : i % 2 ^ n ≠ j % 2 ^ n := fun hm ↦ hij <| by
          rw [← Nat.div_add_mod i (2 ^ n), ← Nat.div_add_mod j (2 ^ n), hdiv, hm]
        rw [Matrix.ColFinite.one_apply_ne hij,
          Matrix.one_apply_ne (fun h ↦ hmod (Fin.ext_iff.mp h))]
    · exact (Matrix.ColFinite.one_apply_ne fun h ↦ hdiv (by rw [h])).symm
  map_mul' M N := by
    have hpos : 0 < 2 ^ n := pow_pos zero_lt_two n
    ext i j
    change blockDiagColFinite n (M * N) i j =
      (blockDiagColFinite n M * blockDiagColFinite n N) i j
    rw [blockDiagColFinite_apply]; split_ifs with hdiv
    · let t := i / 2 ^ n
      have hi_eq : i = t * 2 ^ n + i % 2 ^ n := by rw [mul_comm, Nat.div_add_mod]
      have hj_eq : j = t * 2 ^ n + j % 2 ^ n := by
        calc j = 2 ^ n * (j / 2 ^ n) + j % 2 ^ n := (Nat.div_add_mod j (2 ^ n)).symm
          _ = t * 2 ^ n + j % 2 ^ n := by rw [← hdiv, mul_comm]
      have hprod := mul_apply_eq_sum_of_isDyadicBlockLevel
        (isDyadicBlockLevel_blockDiagColFinite n M) (isDyadicBlockLevel_blockDiagColFinite n N)
        t (Nat.mod_lt i hpos) (Nat.mod_lt j hpos)
      rw [← hi_eq, ← hj_eq] at hprod
      rw [hprod, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      let imod : Fin (2 ^ n) := ⟨i % 2 ^ n, Nat.mod_lt i hpos⟩
      let jmod : Fin (2 ^ n) := ⟨j % 2 ^ n, Nat.mod_lt j hpos⟩
      exact (congrArg₂ (· * ·) (ofDyadicBlocks_apply_head n M (fun _ ↦ 0) imod u)
        (ofDyadicBlocks_apply_head n N (fun _ ↦ 0) u jmod)).symm
    · symm; rw [Matrix.ColFinite.mul_apply]
      refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
      rw [blockDiagColFinite_apply, blockDiagColFinite_apply]
      by_cases hik : i / 2 ^ n = k / 2 ^ n
      · simp [hik, show k / 2 ^ n ≠ j / 2 ^ n from fun h ↦ hdiv (hik.trans h)]
      · simp [hik]
  map_zero' := by
    ext i j; change blockDiagColFinite n 0 i j = 0; rw [blockDiagColFinite_apply]; split_ifs <;> rfl
  map_add' M N := by
    ext i j
    change blockDiagColFinite n (M + N) i j =
      blockDiagColFinite n M i j + blockDiagColFinite n N i j
    rw [blockDiagColFinite_apply, blockDiagColFinite_apply, blockDiagColFinite_apply]
    split_ifs <;> simp

/-- Underlying column-finite matrix of `blockDiagDyadic R n M`. -/
theorem blockDiagDyadic_def (R : Type*) [Ring R] (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    (blockDiagDyadic R n M).1 = blockDiagColFinite n M := by rfl

/-- Evaluation of `blockDiagDyadic R n M` on the head $2^n \times 2^n$ block recovers $M$. -/
@[simp, grind =]
theorem blockDiagDyadic_head_apply (R : Type*) [Ring R] (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) (r s : Fin (2 ^ n)) :
    (blockDiagDyadic R n M).1 r.1 s.1 = M r s :=
  ofDyadicBlocks_apply_head n M (fun _ ↦ 0) r s

/-- Every image element `blockDiagDyadic R n M` has dyadic block level $n$. -/
theorem isDyadicBlockLevel_blockDiagDyadic (R : Type*) [Ring R] (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    IsDyadicBlockLevel n (blockDiagDyadic R n M).1.toMatrix :=
  isDyadicBlockLevel_blockDiagColFinite n M

/-- The block-diagonal embedding `blockDiagDyadic R n` is injective. -/
theorem blockDiagDyadic_injective (R : Type*) [Ring R] (n : ℕ) :
    Function.Injective (blockDiagDyadic R n) := by
  intro M N hMN; ext r s
  simpa using congrFun (congrFun
    (congrArg (fun x : dyadicBlockSubring R ↦ (x.1 : ℕ → ℕ → R)) hMN) r.1) s.1

private def invDyadicPrefix {R : Type*} [Ring R] (n : ℕ)
    (Y₀ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (C : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R) :
    ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R
  | 0 => Y₀
  | k + 1 =>
    Matrix.reindex (dyadicSplitEquiv (n + k)) (dyadicSplitEquiv (n + k))
      (Matrix.fromBlocks (invDyadicPrefix n Y₀ C k)
        (-(invDyadicPrefix n Y₀ C k * C k * invDyadicPrefix n Y₀ C k)) 0
        (invDyadicPrefix n Y₀ C k))

private lemma dyadicPrefix_eq_invDyadicPrefix {R : Type*} [Ring R] (n : ℕ)
    (Y₀ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (C : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R) :
    ∀ k : ℕ,
      dyadicPrefix n Y₀ (fun m ↦ -(invDyadicPrefix n Y₀ C m * C m * invDyadicPrefix n Y₀ C m)) k =
        invDyadicPrefix n Y₀ C k
  | 0 => rfl
  | k + 1 => by
    rw [dyadicPrefix_succ_eq_reindex_fromBlocks, dyadicPrefix_eq_invDyadicPrefix n Y₀ C k]; rfl

private lemma eq_one_of_forall_truncLevelHom_eq_one {R : Type*} [Ring R] {n : ℕ}
    {P : dyadicBlockSubring R} (hP : IsDyadicBlockLevel n P.1.toMatrix)
    (h : ∀ k : ℕ, truncLevelHom R (n + k)
      ⟨P.1, mem_dyadicLevelSubring_iff.mpr (hP.mono (Nat.le_add_right n k))⟩ = 1) : P = 1 := by
  ext i j
  let k := max i j + 1
  have hi : i < 2 ^ (n + k) := lt_two_pow_add_max_succ_left n i j
  have hj : j < 2 ^ (n + k) := lt_two_pow_add_max_succ_right n i j
  have hij := congrFun (congrFun (h k) ⟨i, hi⟩) ⟨j, hj⟩
  have h1 := congrFun (congrFun (map_one (truncLevelHom R (n + k))) ⟨i, hi⟩) ⟨j, hj⟩
  exact hij.trans h1.symm

/-- **Dyadic unit-lifting theorem**: over any associative unital ring $R$, if an element
$W \in \mathrm{dyadicBlockSubring}\;R$ has dyadic block level $n$ and its head $2^n \times 2^n$
block is a two-sided unit in $\mathbb{M}_{2^n}(R)$, then $W$ is a two-sided unit in
`dyadicBlockSubring R`. -/
theorem isUnit_dyadicBlockSubring_of_isUnit_trunc {R : Type*} [Ring R] {W : dyadicBlockSubring R}
    {n : ℕ} (hW : IsDyadicBlockLevel n W.1.toMatrix)
    (hU : IsUnit (Matrix.of fun i j : Fin (2 ^ n) ↦ W.1 i.1 j.1)) : IsUnit W := by
  obtain ⟨U₀, hU₀⟩ := hU
  let Y₀ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R := ((U₀⁻¹ : (Matrix _ _ R)ˣ) : Matrix _ _ R)
  let C : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R :=
    fun k ↦ Matrix.of fun r s ↦ W.1 r.1 (2 ^ (n + k) + s.1)
  let Yseq := invDyadicPrefix n Y₀ C
  let D : ∀ k : ℕ, Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) R :=
    fun k ↦ -(Yseq k * C k * Yseq k)
  let Ycf : Matrix.ColFinite ℕ R := ofDyadicBlocks n Y₀ D
  have hYcf : IsDyadicBlockLevel n Ycf.toMatrix := isDyadicBlockLevel_ofDyadicBlocks n Y₀ D
  have htrunc_Y : ∀ k : ℕ,
      truncLevelHom R (n + k)
        ⟨Ycf, mem_dyadicLevelSubring_iff.mpr (hYcf.mono (Nat.le_add_right n k))⟩ = Yseq k := by
    intro k; ext i j; change ofDyadicBlocks n Y₀ D i.1 j.1 = Yseq k i j
    rw [ofDyadicBlocks_apply_of_lt n Y₀ D k i.2 j.2, dyadicPrefix_eq_invDyadicPrefix n Y₀ C k]
  have hmul_inv : ∀ k : ℕ,
      truncLevelHom R (n + k)
        ⟨W.1, mem_dyadicLevelSubring_iff.mpr (hW.mono (Nat.le_add_right n k))⟩ * Yseq k = 1 ∧
      Yseq k * truncLevelHom R (n + k)
        ⟨W.1, mem_dyadicLevelSubring_iff.mpr (hW.mono (Nat.le_add_right n k))⟩ = 1 := by
    intro k; induction k with
    | zero =>
      have hW0 : truncLevelHom R n ⟨W.1, mem_dyadicLevelSubring_iff.mpr hW⟩ =
          (U₀ : Matrix _ _ R) := hU₀.symm
      exact ⟨by simp [Yseq, invDyadicPrefix, Y₀, hW0], by simp [Yseq, invDyadicPrefix, Y₀, hW0]⟩
    | succ k ih =>
      obtain ⟨hWY, hYW⟩ := ih
      let e := Matrix.reindexRingEquiv R (dyadicSplitEquiv (n + k))
      let Wk := truncLevelHom R (n + k)
        ⟨W.1, mem_dyadicLevelSubring_iff.mpr (hW.mono (Nat.le_add_right n k))⟩
      have hWk1 := truncLevelHom_succ_eq_reindex_fromBlocks hW k
      have hYk1 : Yseq (k + 1) =
          e (Matrix.fromBlocks (Yseq k) (-(Yseq k * C k * Yseq k)) 0 (Yseq k)) := rfl
      have htop_r : Wk * -(Yseq k * C k * Yseq k) + C k * Yseq k = 0 := by
        rw [Matrix.mul_neg, ← Matrix.mul_assoc Wk (Yseq k * C k) (Yseq k),
          ← Matrix.mul_assoc Wk (Yseq k) (C k), hWY, Matrix.one_mul, neg_add_cancel]
      have htop_l : Yseq k * C k + -(Yseq k * C k * Yseq k) * Wk = 0 := by
        rw [Matrix.neg_mul, Matrix.mul_assoc (Yseq k * C k) (Yseq k) Wk, hYW, Matrix.mul_one,
          add_neg_cancel]
      exact ⟨by rw [hWk1]; change e _ * _ = 1
                rw [hYk1, ← map_mul, Matrix.fromBlocks_multiply, hWY, htop_r]
                simp [Matrix.fromBlocks_one],
             by rw [hWk1]; change _ * e _ = 1
                rw [hYk1, ← map_mul, Matrix.fromBlocks_multiply, hYW, htop_l]
                simp [Matrix.fromBlocks_one]⟩
  let Y : dyadicBlockSubring R := ⟨Ycf, mem_dyadicBlockSubring_iff.mpr ⟨n, hYcf⟩⟩
  have hWY_n : IsDyadicBlockLevel n (W * Y).1.toMatrix :=
    mem_dyadicLevelSubring_iff.mp ((dyadicLevelSubring n R).mul_mem
      (mem_dyadicLevelSubring_iff.mpr hW) (mem_dyadicLevelSubring_iff.mpr hYcf))
  have hYW_n : IsDyadicBlockLevel n (Y * W).1.toMatrix :=
    mem_dyadicLevelSubring_iff.mp ((dyadicLevelSubring n R).mul_mem
      (mem_dyadicLevelSubring_iff.mpr hYcf) (mem_dyadicLevelSubring_iff.mpr hW))
  refine ⟨⟨W, Y, eq_one_of_forall_truncLevelHom_eq_one hWY_n fun k ↦ ?_,
    eq_one_of_forall_truncLevelHom_eq_one hYW_n fun k ↦ ?_⟩, rfl⟩
  · let W' : dyadicLevelSubring (n + k) R :=
      ⟨W.1, mem_dyadicLevelSubring_iff.mpr (hW.mono (Nat.le_add_right n k))⟩
    let Y' : dyadicLevelSubring (n + k) R :=
      ⟨Ycf, mem_dyadicLevelSubring_iff.mpr (hYcf.mono (Nat.le_add_right n k))⟩
    change truncLevelHom R (n + k) (W' * Y') = 1
    rw [map_mul, htrunc_Y k, (hmul_inv k).1]
  · let W' : dyadicLevelSubring (n + k) R :=
      ⟨W.1, mem_dyadicLevelSubring_iff.mpr (hW.mono (Nat.le_add_right n k))⟩
    let Y' : dyadicLevelSubring (n + k) R :=
      ⟨Ycf, mem_dyadicLevelSubring_iff.mpr (hYcf.mono (Nat.le_add_right n k))⟩
    change truncLevelHom R (n + k) (Y' * W') = 1
    rw [map_mul, htrunc_Y k, (hmul_inv k).2]

/-- **Dyadic nilpotent-propagation lemma**: if $Q \in \mathrm{dyadicLevelSubring}\;n\;R$ has a
nilpotent head $2^n \times 2^n$ block, then its $2^m \times 2^m$ truncation `truncHom R hnm Q` is
nilpotent for every scale $m \ge n$. -/
theorem isNilpotent_truncHom {R : Type*} [Ring R] {n m : ℕ} (hnm : n ≤ m)
    (Q : dyadicLevelSubring n R) (hNil : IsNilpotent (truncLevelHom R n Q)) :
    IsNilpotent (truncHom R hnm Q) := by
  have hQ : IsDyadicBlockLevel n Q.1.toMatrix := mem_dyadicLevelSubring_iff.mp Q.2
  suffices h : ∀ d : ℕ, IsNilpotent (truncLevelHom R (n + d)
      ⟨Q.1, mem_dyadicLevelSubring_iff.mpr (hQ.mono (Nat.le_add_right n d))⟩) by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm; exact h d
  intro d; induction d with
  | zero => exact hNil
  | succ d ih =>
    let e := Matrix.reindexRingEquiv R (dyadicSplitEquiv (n + d))
    rw [truncLevelHom_succ_eq_reindex_fromBlocks hQ d]
    exact (isNilpotent_fromBlocks_upper _ ih ih).map e.toRingHom

end TruncationAndLifting

/-! ### 3. Fine ring structure, vanishing radical, non-locality, and quasinilpotent engine -/

section DyadicFineAndQuasiTFine

private lemma exists_level_and_trunc_ne_zero {R : Type*} [Ring R] {A : dyadicBlockSubring R}
    (hA : A ≠ 0) :
    ∃ (n : ℕ) (hAn : IsDyadicBlockLevel n A.1.toMatrix),
      truncLevelHom R n ⟨A.1, mem_dyadicLevelSubring_iff.mpr hAn⟩ ≠ 0 := by
  obtain ⟨n₀, hn₀⟩ := mem_dyadicBlockSubring_iff.mp A.2
  have hne : ∃ i j : ℕ, A.1 i j ≠ 0 := by
    by_contra! hall; exact hA (Subtype.ext (Matrix.ColFinite.ext hall))
  obtain ⟨i₀, j₀, hij₀⟩ := hne
  let n := max n₀ (max i₀ j₀ + 1)
  have hAn : IsDyadicBlockLevel n A.1.toMatrix := hn₀.mono (le_max_left _ _)
  have hi₀ : i₀ < 2 ^ n := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left i₀ j₀) (Nat.lt_succ_self _))
    (le_trans (le_max_right _ _) Nat.lt_two_pow_self.le)
  have hj₀ : j₀ < 2 ^ n := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right i₀ j₀) (Nat.lt_succ_self _))
    (le_trans (le_max_right _ _) Nat.lt_two_pow_self.le)
  exact ⟨n, hAn, fun h0 ↦ hij₀ (by simpa using congrFun (congrFun h0 ⟨i₀, hi₀⟩) ⟨j₀, hj₀⟩)⟩

private instance instNontrivialDyadicBlockSubring (R : Type*) [Ring R] [Nontrivial R] :
    Nontrivial (dyadicBlockSubring R) :=
  ⟨⟨1, 0, fun h ↦ by
    have h00 := congrFun (congrFun
      (congrArg (fun x : dyadicBlockSubring R ↦ (x.1 : ℕ → ℕ → R)) h) 0) 0
    simp at h00⟩⟩

/-- Over any field $F$, `dyadicBlockSubring F` contains a nonzero nilpotent element (witnessed by
the $2$-block-diagonal matrix $[1; E_{01}, 0, 0, \dots]$). -/
theorem exists_ne_zero_nilpotent_dyadicBlockSubring (F : Type*) [Field F] :
    ∃ Q : dyadicBlockSubring F, Q ≠ 0 ∧ IsNilpotent Q := by
  let i0 : Fin (2 ^ 1) := ⟨0, by decide⟩
  let i1 : Fin (2 ^ 1) := ⟨1, by decide⟩
  let E : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) F := Matrix.single i0 i1 1
  have hE_ne : E ≠ 0 :=
    fun h0 ↦ one_ne_zero (α := F) (by simpa [E] using congrFun (congrFun h0 i0) i1)
  have hE_nil : IsNilpotent E :=
    ⟨2, by rw [sq]; exact Matrix.single_mul_single_of_ne 1 i0 i1 i0 (by decide) 1⟩
  refine ⟨blockDiagDyadic F 1 E, fun h0 ↦ hE_ne ?_, hE_nil.map (blockDiagDyadic F 1)⟩
  exact blockDiagDyadic_injective F 1 (h0.trans (map_zero (blockDiagDyadic F 1)).symm)

/-- Over any field $F$, the recursive dyadic column-finite matrix subring `dyadicBlockSubring F`
is a fine ring. -/
theorem isFineRing_dyadicBlockSubring (F : Type*) [Field F] :
    IsFineRing (dyadicBlockSubring F) := by
  refine isFineRing_iff.mpr ⟨inferInstance, fun A hA ↦ ?_⟩
  obtain ⟨n, hAn, hA₁_ne⟩ := exists_level_and_trunc_ne_zero hA
  have hFineMat : IsFineRing (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) F) :=
    Field.isFineRing_matrix F (pow_pos zero_lt_two n)
  obtain ⟨U₁, N₁, hN₁_nil, hU₁N₁⟩ :=
    isFineElement_iff.mp ((isFineRing_iff.mp hFineMat).2 _ hA₁_ne)
  let N : dyadicBlockSubring F := blockDiagDyadic F n N₁
  let W : dyadicBlockSubring F := A - N
  have hWn : IsDyadicBlockLevel n W.1.toMatrix :=
    mem_dyadicLevelSubring_iff.mp <| (dyadicLevelSubring n F).sub_mem
      (mem_dyadicLevelSubring_iff.mpr hAn)
      (mem_dyadicLevelSubring_iff.mpr (isDyadicBlockLevel_blockDiagDyadic F n N₁))
  have hW_trunc : (Matrix.of fun i j : Fin (2 ^ n) ↦ W.1 i.1 j.1) = (U₁ : Matrix _ _ F) := by
    ext i j
    have hij := congrFun (congrFun hU₁N₁ i) j
    change A.1 i.1 j.1 - (blockDiagDyadic F n N₁).1 i.1 j.1 = (U₁ : Matrix _ _ F) i j
    rw [blockDiagDyadic_head_apply]
    change (U₁ : Matrix _ _ F) i j + N₁ i j = A.1 i.1 j.1 at hij
    exact sub_eq_of_eq_add hij.symm
  obtain ⟨u, hu⟩ := isUnit_dyadicBlockSubring_of_isUnit_trunc hWn (hW_trunc ▸ U₁.isUnit)
  exact isFineElement_iff.mpr ⟨u, N, hN₁_nil.map (blockDiagDyadic F n), by rw [hu, sub_add_cancel]⟩

/-- Over any field $F$, the Jacobson radical of `dyadicBlockSubring F` is zero. -/
theorem jacobson_dyadicBlockSubring_eq_bot (F : Type*) [Field F] :
    Ring.jacobson (dyadicBlockSubring F) = ⊥ := by
  have : IsFineRing (dyadicBlockSubring F) := isFineRing_dyadicBlockSubring F
  exact jacobson_eq_bot_of_isSimpleRing

/-- Over any field $F$, `dyadicBlockSubring F` is not a local ring. -/
theorem not_isLocalRing_dyadicBlockSubring (F : Type*) [Field F] :
    ¬ IsLocalRing (dyadicBlockSubring F) := by
  intro hloc
  have : IsLocalRing (dyadicBlockSubring F) := hloc
  obtain ⟨Q, hQ_ne, k, hQk⟩ := exists_ne_zero_nilpotent_dyadicBlockSubring F
  have hQJ : Q ∈ Ring.jacobson (dyadicBlockSubring F) :=
    TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr fun hu ↦ not_isUnit_zero (hQk ▸ hu.pow k)
  rw [jacobson_dyadicBlockSubring_eq_bot F, Ideal.mem_bot] at hQJ
  exact hQ_ne hQJ

/-- Over any locally finite field $F$, every nonzero element $A \in \mathrm{dyadicBlockSubring}\;F$
decomposes as $A = u + Q$ where $u$ is a unit of finite multiplicative order and $Q$ satisfies
$\mathrm{IsUnit}(1 - X Q)$ for every $X \in \mathrm{dyadicBlockSubring}\;F$ commuting with $Q$. -/
theorem exists_torsionUnit_add_commute_isUnit_dyadicBlockSubring (F : Type*) [Field F]
    [IsLocallyFiniteField F] {A : dyadicBlockSubring F} (hA : A ≠ 0) :
    ∃ u : (dyadicBlockSubring F)ˣ, IsOfFinOrder u ∧
      ∃ Q : dyadicBlockSubring F,
        (∀ X : dyadicBlockSubring F, Commute X Q → IsUnit (1 - X * Q)) ∧
        (u : dyadicBlockSubring F) + Q = A := by
  obtain ⟨n, hAn, hA₁_ne⟩ := exists_level_and_trunc_ne_zero hA
  have hTFineMat : IsTFineRing (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) F) :=
    IsLocallyFiniteField.isTFineRing_matrix F (pow_pos zero_lt_two n)
  obtain ⟨U₁, hU₁_fin, N₁, hN₁_nil, hU₁N₁⟩ :=
    isTFineElement_iff.mp ((isTFineRing_iff.mp hTFineMat).2 _ hA₁_ne)
  let φ := blockDiagDyadic F n
  let u : (dyadicBlockSubring F)ˣ := Units.map φ.toMonoidHom U₁
  have hu_fin : IsOfFinOrder u := (Units.map φ.toMonoidHom).isOfFinOrder hU₁_fin
  have hu_val : (u : dyadicBlockSubring F) = blockDiagDyadic F n (U₁ : Matrix _ _ F) := rfl
  let Q : dyadicBlockSubring F := A - (u : dyadicBlockSubring F)
  have hQn : IsDyadicBlockLevel n Q.1.toMatrix := by
    rw [show Q = A - blockDiagDyadic F n (U₁ : Matrix _ _ F) by rfl]
    exact mem_dyadicLevelSubring_iff.mp <| (dyadicLevelSubring n F).sub_mem
      (mem_dyadicLevelSubring_iff.mpr hAn)
      (mem_dyadicLevelSubring_iff.mpr (isDyadicBlockLevel_blockDiagDyadic F n (U₁ : Matrix _ _ F)))
  let Qn : dyadicLevelSubring n F := ⟨Q.1, mem_dyadicLevelSubring_iff.mpr hQn⟩
  have hQ_trunc : truncLevelHom F n Qn = N₁ := by
    ext i j
    have hij := congrFun (congrFun hU₁N₁ i) j
    change A.1 i.1 j.1 - (blockDiagDyadic F n (U₁ : Matrix _ _ F)).1 i.1 j.1 = N₁ i j
    rw [blockDiagDyadic_head_apply]
    change (U₁ : Matrix _ _ F) i j + N₁ i j = A.1 i.1 j.1 at hij
    exact sub_eq_of_eq_add' hij.symm
  refine ⟨u, hu_fin, Q, fun X hcomm ↦ ?_, add_sub_cancel _ _⟩
  obtain ⟨nX, hXnX⟩ := mem_dyadicBlockSubring_iff.mp X.2
  let m := max n nX
  have hnm : n ≤ m := le_max_left n nX
  let Xm : dyadicLevelSubring m F :=
    ⟨X.1, mem_dyadicLevelSubring_iff.mpr (hXnX.mono (le_max_right n nX))⟩
  let Qm : dyadicLevelSubring m F := ⟨Q.1, mem_dyadicLevelSubring_iff.mpr (hQn.mono hnm)⟩
  have hXQ_val : X.1 * Q.1 = Q.1 * X.1 :=
    congrArg (Subtype.val : dyadicBlockSubring F → Matrix.ColFinite ℕ F) hcomm.eq
  have hcomm_m : Commute Xm Qm := Subtype.ext hXQ_val
  have hQm_nil : IsNilpotent (truncLevelHom F m Qm) :=
    isNilpotent_truncHom hnm Qn (hQ_trunc ▸ hN₁_nil)
  have hprod_nil : IsNilpotent (-(truncLevelHom F m Xm) * truncLevelHom F m Qm) :=
    ((hcomm_m.map (truncLevelHom F m)).neg_left).isNilpotent_mul_left hQm_nil
  have hunit_trunc : IsUnit (truncLevelHom F m (1 - Xm * Qm)) := by
    rw [map_sub, map_one, map_mul, sub_eq_add_neg, ← neg_mul]
    exact hprod_nil.isUnit_one_add
  rw [truncLevelHom_def] at hunit_trunc
  have h1XQ_m : IsDyadicBlockLevel m (1 - X * Q).1.toMatrix :=
    mem_dyadicLevelSubring_iff.mp (1 - Xm * Qm).2
  exact isUnit_dyadicBlockSubring_of_isUnit_trunc h1XQ_m hunit_trunc

end DyadicFineAndQuasiTFine

end Papers.arxiv_2609_19882
