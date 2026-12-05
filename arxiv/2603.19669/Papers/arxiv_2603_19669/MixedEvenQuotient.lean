module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural and Spectral Properties of Prime Order Element Graph of Finite
   Abelian Groups", arXiv:2603.19669, https://arxiv.org/abs/2603.19669v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2603_19669.MixedEven

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant

/-!
# Equitable Partition and Quotient Spectrum of $\Gamma(\mathbb{Z}_{2p_2})$

Formalizes the equitable-partition quotient theory and irrational quadratic roots of
$\Gamma(\mathbb{Z}_{2p_2})$ (`p₂` odd prime) in Section 7 of `arXiv:2603.19669v1` (*Structural
and Spectral Properties of Prime Order Element Graph of Finite Abelian Groups*):

1. **Equitable partitions of finite simple graphs**: `IsGraphEquitablePartition` bridged to
   `Matrix.IsEquitablePartition` and quotient characteristic-polynomial divisibility.
2. **Explicit 4-cell equitable partition of $\Gamma(\mathbb{Z}_2 \times \mathbb{Z}_{p_2})$**:
   `mixedEvenQuotientMap` and quotient matrices `mixedEvenQuotientNatMatrix` /
   `mixedEvenQuotientMatrix`.
3. **Quotient characteristic polynomial and four irrational roots**: `2 × 2` block determinant
   factorization via `Matrix.det_fromBlocks_of_commute_bottom`, linear factorizations, pairwise
   distinctness, irrationality for `3 ≤ p₂`, and characteristic-root membership.

## Source correspondence

- `POE_GROUP_WISE.tex`, Section 7, lines 1604–1694 (`\label{equitable_partitions}`, 4-cell
  partition table, block-determinant calculation,
  and irrational spectrum theorem for $\Gamma(\mathbb{Z}_{2p_2})$).
-/

public section

namespace Papers.arxiv_2603_19669

open Polynomial SimpleGraph
open scoped Matrix Papers.arxiv_2603_19669

/-! ### 1. Graph Equitable Partitions and Quotient Divisibility -/

section GraphEquitablePartition

/-- A partition `π : V → k` of a finite simple graph `G` is **equitable** with natural-number
quotient matrix `Q : Matrix k k ℕ` if every vertex `v : V` has `Q (π v) j` neighbors in cell
`π⁻¹({j})`. -/
def IsGraphEquitablePartition {V k : Type*} [Fintype V] [DecidableEq k]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → k) (Q : Matrix k k ℕ) : Prop :=
  ∀ (v : V) (j : k), ((G.neighborFinset v).filter fun w ↦ π w = j).card = Q (π v) j

/-- Definitional unfolding of `IsGraphEquitablePartition`. -/
theorem isGraphEquitablePartition_def {V k : Type*} [Fintype V] [DecidableEq k]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → k) (Q : Matrix k k ℕ) :
    IsGraphEquitablePartition G π Q ↔
      ∀ (v : V) (j : k), ((G.neighborFinset v).filter fun w ↦ π w = j).card = Q (π v) j :=
  Iff.rfl

@[simp, grind =]
theorem isGraphEquitablePartition_iff {V k : Type*} [Fintype V] [DecidableEq k]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → k) (Q : Matrix k k ℕ) :
    IsGraphEquitablePartition G π Q ↔
      ∀ (v : V) (j : k), ((G.neighborFinset v).filter fun w ↦ π w = j).card = Q (π v) j :=
  Iff.rfl

/-- Bridge from `IsGraphEquitablePartition` on `G` to `Matrix.IsEquitablePartition` on
`G.adjMatrix R` over any semiring `R`. -/
theorem IsGraphEquitablePartition.toMatrix {V k R : Type*} [Fintype V] [DecidableEq k]
    [Semiring R] {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k} {Q : Matrix k k ℕ}
    (h : IsGraphEquitablePartition G π Q) :
    Matrix.IsEquitablePartition π (Q.map Nat.cast) (G.adjMatrix R) := by
  intro v j
  have hcard :
      ((Finset.univ.filter (fun w ↦ π w = j)).filter (G.Adj v)).card =
        ((G.neighborFinset v).filter fun w ↦ π w = j).card :=
    Finset.card_bij (fun w _ ↦ w)
      (fun w hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_neighborFinset] at hw ⊢
        exact ⟨hw.2, hw.1⟩)
      (fun _ _ _ _ h ↦ h)
      (fun w hw ↦ ⟨w, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_neighborFinset] at hw ⊢
        exact ⟨hw.2, hw.1⟩, rfl⟩)
  have hsum :
      ∑ w ∈ Finset.univ.filter (fun w ↦ π w = j), G.adjMatrix R v w =
        (((G.neighborFinset v).filter fun w ↦ π w = j).card : R) := by
    have hs1 :
        ∑ w ∈ Finset.univ.filter (fun w ↦ π w = j), (if G.Adj v w then (1 : R) else 0) =
          ∑ _w ∈ (Finset.univ.filter fun w ↦ π w = j).filter (G.Adj v), (1 : R) :=
      (Finset.sum_filter _ _).symm
    calc
      ∑ w ∈ Finset.univ.filter (fun w ↦ π w = j), G.adjMatrix R v w
          = ∑ w ∈ Finset.univ.filter (fun w ↦ π w = j), if G.Adj v w then (1 : R) else 0 :=
            Finset.sum_congr rfl fun w _ ↦ by simp [SimpleGraph.adjMatrix_apply]
      _ = ∑ _w ∈ (Finset.univ.filter (fun w ↦ π w = j)).filter (G.Adj v), (1 : R) := hs1
      _ = (((G.neighborFinset v).filter fun w ↦ π w = j).card : R) := by
          rw [Finset.sum_const, nsmul_one, hcard]
  rw [hsum, h v j, Matrix.map_apply]

/-- Matrix-quotient variant of `IsGraphEquitablePartition.toMatrix` when `M` agrees with `Q`
cast to `R`. -/
theorem IsGraphEquitablePartition.toMatrix_of_eq {V k R : Type*} [Fintype V] [DecidableEq k]
    [Semiring R] {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → k} {Q : Matrix k k ℕ}
    {M : Matrix k k R} (h : IsGraphEquitablePartition G π Q)
    (hM : Q.map (Nat.cast : ℕ → R) = M) :
    Matrix.IsEquitablePartition π M (G.adjMatrix R) :=
  hM ▸ h.toMatrix

/-- `\label{equitable_partition_theorem}` (`POE_GROUP_WISE.tex`, lines 1610–1612):
the characteristic polynomial of the quotient matrix of a surjective equitable partition divides
`(G.adjMatrix K).charpoly` over any field `K`. -/
theorem IsGraphEquitablePartition.charpoly_dvd {V k K : Type*} [Fintype V] [DecidableEq V]
    [Fintype k] [DecidableEq k] [Field K] {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : V → k} (hπ : Function.Surjective π) {Q : Matrix k k ℕ}
    (h : IsGraphEquitablePartition G π Q) :
    (Q.map (Nat.cast : ℕ → K)).charpoly ∣ (G.adjMatrix K).charpoly :=
  h.toMatrix.charpoly_dvd hπ

/-- Root-multiset inclusion for a surjective graph equitable partition over any field `K`. -/
theorem IsGraphEquitablePartition.roots_charpoly_le {V k K : Type*} [Fintype V] [DecidableEq V]
    [Fintype k] [DecidableEq k] [Field K] {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : V → k} (hπ : Function.Surjective π) {Q : Matrix k k ℕ}
    (h : IsGraphEquitablePartition G π Q) :
    (Q.map (Nat.cast : ℕ → K)).charpoly.roots ≤ (G.adjMatrix K).charpoly.roots :=
  h.toMatrix.roots_charpoly_le hπ

/-- Every characteristic root of a surjective graph equitable quotient matrix is a characteristic
root of `G.adjMatrix K`. -/
theorem IsGraphEquitablePartition.isRoot_charpoly {V k K : Type*} [Fintype V] [DecidableEq V]
    [Fintype k] [DecidableEq k] [Field K] {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : V → k} (hπ : Function.Surjective π) {Q : Matrix k k ℕ}
    (h : IsGraphEquitablePartition G π Q) {μ : K}
    (hμ : (Q.map (Nat.cast : ℕ → K)).charpoly.IsRoot μ) :
    (G.adjMatrix K).charpoly.IsRoot μ :=
  h.toMatrix.isRoot_charpoly hπ hμ

/-- Real spectrum membership from a root of a surjective graph equitable quotient matrix. -/
theorem IsGraphEquitablePartition.mem_spectrumMultiset_of_isRoot {V k : Type*} [Fintype V]
    [DecidableEq V] [Fintype k] [DecidableEq k] {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : V → k} (hπ : Function.Surjective π) {Q : Matrix k k ℕ}
    (h : IsGraphEquitablePartition G π Q) {μ : ℝ}
    (hμ : (Q.map (Nat.cast : ℕ → ℝ)).charpoly.IsRoot μ) :
    μ ∈ G.spectrumMultiset :=
  (G.mem_spectrumMultiset_iff_eval_charpoly_eq_zero μ).mpr (h.isRoot_charpoly hπ hμ).eq_zero

end GraphEquitablePartition

/-! ### 2. Explicit 4-Cell Equitable Partition of $\Gamma(\mathbb{Z}_2 \times \mathbb{Z}_{p_2})$ -/

section FourCellPartition

/-- The 4-cell vertex partition `π : ZMod 2 × ZMod p₂ → Fin 4` of
`poeAddGraph (ZMod 2 × ZMod p₂)`: `0` on `(0, 0)`, `1` on `(1, 0)`, `2` on `(0, b)` (`b ≠ 0`),
and `3` on `(1, b)` (`b ≠ 0`). -/
def mixedEvenQuotientMap (p₂ : ℕ) (x : ZMod 2 × ZMod p₂) : Fin 4 :=
  if x.1 = 0 then (if x.2 = 0 then 0 else 2) else (if x.2 = 0 then 1 else 3)

/-- Unfolding lemma for `mixedEvenQuotientMap`. -/
@[simp, grind =]
theorem mixedEvenQuotientMap_apply (p₂ : ℕ) (x : ZMod 2 × ZMod p₂) :
    mixedEvenQuotientMap p₂ x =
      if x.1 = 0 then (if x.2 = 0 then 0 else 2) else (if x.2 = 0 then 1 else 3) := by
  rfl

/-- Natural-number 4×4 equitable quotient matrix for `poeAddGraph (ZMod 2 × ZMod p₂)`. -/
def mixedEvenQuotientNatMatrix (p₂ : ℕ) : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 0, 2 => p₂ - 1
    | 1, 0 => 1
    | 1, 3 => p₂ - 1
    | 2, 0 => 1
    | 2, 2 => p₂ - 3
    | 2, 3 => 1
    | 3, 1 => 1
    | 3, 2 => 1
    | 3, 3 => p₂ - 3
    | _, _ => 0

/-- Polymorphic 4×4 equitable quotient matrix over any ring `R` for
`poeAddGraph (ZMod 2 × ZMod p₂)`. -/
def mixedEvenQuotientMatrix (R : Type*) [Ring R] (p₂ : ℕ) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 0, 2 => (p₂ : R) - 1
    | 1, 0 => 1
    | 1, 3 => (p₂ : R) - 1
    | 2, 0 => 1
    | 2, 2 => (p₂ : R) - 3
    | 2, 3 => 1
    | 3, 1 => 1
    | 3, 2 => 1
    | 3, 3 => (p₂ : R) - 3
    | _, _ => 0

/-- For `3 ≤ p₂`, casting `mixedEvenQuotientNatMatrix p₂` into any ring `R` recovers
`mixedEvenQuotientMatrix R p₂`. -/
theorem mixedEvenQuotientNatMatrix_map_eq (R : Type*) [Ring R] {p₂ : ℕ} (hp : 3 ≤ p₂) :
    (mixedEvenQuotientNatMatrix p₂).map (Nat.cast : ℕ → R) = mixedEvenQuotientMatrix R p₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixedEvenQuotientNatMatrix, mixedEvenQuotientMatrix,
      Nat.cast_sub (by omega : 1 ≤ p₂), Nat.cast_sub (by omega : 3 ≤ p₂)]

/-- For `2 < p₂`, `mixedEvenQuotientMap p₂` is surjective onto `Fin 4`. -/
theorem mixedEvenQuotientMap_surjective {p₂ : ℕ} (hp2 : 2 < p₂) :
    Function.Surjective (mixedEvenQuotientMap p₂) := by
  have : Fact (1 < p₂) := ⟨by omega⟩
  have hne : (1 : ZMod p₂) ≠ 0 := one_ne_zero
  intro j
  fin_cases j
  · exact ⟨(0, 0), by simp⟩
  · exact ⟨(1, 0), by simp⟩
  · exact ⟨(0, 1), by simp [hne]⟩
  · exact ⟨(1, 1), by simp [hne]⟩

/-- Adjacency characterization in `poeAddGraph (ZMod 2 × ZMod p₂)` (`p₂` odd prime). -/
theorem poeAddGraph_zmod_two_prod_prime_adj_iff {p₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    (x y : ZMod 2 × ZMod p₂) :
    (poeAddGraph (ZMod 2 × ZMod p₂)).Adj x y ↔
      x ≠ y ∧ ((x.1 + y.1 = 1 ∧ x.2 + y.2 = 0) ∨ (x.1 + y.1 = 0 ∧ x.2 + y.2 ≠ 0)) := by
  have hgen : ∀ (a b : ℕ), a = 2 ^ 1 → b = p₂ ^ 1 → ∀ u v : ZMod a × ZMod b,
      (poeAddGraph (ZMod a × ZMod b)).Adj u v ↔
        u ≠ v ∧ ((u.1 + v.1 = 1 ∧ u.2 + v.2 = 0) ∨ (u.1 + v.1 = 0 ∧ u.2 + v.2 ≠ 0)) := by
    rintro _ _ rfl rfl u v
    have hadj := poeAddGraph_two_pow_prod_prime_pow_adj_iff (n₁ := 1) (n₂ := 1)
      hp₂ hp2 le_rfl u v
    simp only [Nat.sub_self, pow_zero, Nat.cast_one] at hadj
    rw [hadj]
    refine and_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl ?_))
    have hpz : p₂ • (u.2 + v.2) = 0 := by
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
      simpa [Nat.card_zmod] using addOrderOf_dvd_natCard (u.2 + v.2)
    rw [addOrderOf_eq_prime_iff_zmod hp₂]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hpz⟩⟩
  exact hgen 2 p₂ (pow_one 2).symm (pow_one p₂).symm x y

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod_prime_neg_ne_self {p₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    {b : ZMod p₂} (hb : b ≠ 0) : -b ≠ b := fun h ↦ by
  have h2 : addOrderOf b ∣ 2 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp h.symm)
  have hp : addOrderOf b ∣ p₂ := by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard b
  have hcop : Nat.Coprime 2 p₂ := by simpa using coprime_two_pow_prime_pow hp₂ hp2 1 1
  exact hb (AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd h2 hp)))

private lemma fiber_quotient_eq_filter {p₂ : ℕ} [NeZero p₂] (j : Fin 4) :
    (Finset.univ.filter fun w : ZMod 2 × ZMod p₂ ↦ mixedEvenQuotientMap p₂ w = j) =
      match j with
      | 0 => {(0, 0)}
      | 1 => {(1, 0)}
      | 2 => Finset.image (fun b ↦ (0, b)) (Finset.univ.erase 0)
      | 3 => Finset.image (fun b ↦ (1, b)) (Finset.univ.erase 0) := by
  fin_cases j <;> ext ⟨a, b⟩ <;> rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    by_cases hb : b = 0 <;> simp [hb, eq_comm]

private lemma card_filter_adj_prod_erase {p₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂]
    (v₂ : ZMod p₂) (hv₂ : v₂ ≠ 0) :
    ((Finset.univ.erase (0 : ZMod p₂)).filter fun b ↦ b ≠ v₂ ∧ v₂ + b ≠ 0).card = p₂ - 3 := by
  have hfil :
      (Finset.univ.erase (0 : ZMod p₂)).filter (fun b ↦ b ≠ v₂ ∧ v₂ + b ≠ 0) =
        ((Finset.univ.erase (0 : ZMod p₂)).erase v₂).erase (-v₂) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨hb0, hbv, hadd⟩ ↦ ⟨fun h ↦ hadd (h ▸ add_neg_cancel v₂), hbv, hb0⟩,
      fun ⟨hneg, hbv, hb0⟩ ↦ ⟨hb0, hbv, fun h ↦ hneg (eq_neg_of_add_eq_zero_right h)⟩⟩
  have hv_mem : v₂ ∈ Finset.univ.erase (0 : ZMod p₂) :=
    Finset.mem_erase.mpr ⟨hv₂, Finset.mem_univ _⟩
  have hnv_mem : -v₂ ∈ (Finset.univ.erase (0 : ZMod p₂)).erase v₂ :=
    Finset.mem_erase.mpr ⟨zmod_prime_neg_ne_self hp₂ hp2 hv₂,
      Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hv₂, Finset.mem_univ _⟩⟩
  rw [hfil, Finset.card_erase_of_mem hnv_mem, Finset.card_erase_of_mem hv_mem,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  omega

private lemma card_filter_adj_neg_single {p₂ : ℕ} [NeZero p₂] (v₂ : ZMod p₂) (hv₂ : v₂ ≠ 0) :
    ((Finset.univ.erase (0 : ZMod p₂)).filter fun b ↦ v₂ + b = 0).card = 1 := by
  have hfil : (Finset.univ.erase (0 : ZMod p₂)).filter (fun b ↦ v₂ + b = 0) = {-v₂} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
    exact ⟨fun h ↦ eq_neg_of_add_eq_zero_right h.2,
      fun h ↦ ⟨h ▸ neg_ne_zero.mpr hv₂, h ▸ add_neg_cancel v₂⟩⟩
  rw [hfil, Finset.card_singleton]

private lemma zmod_two_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ x = y := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y with rfl | rfl <;> decide

private lemma zmod_two_add_eq_one_iff (x y : ZMod 2) : x + y = 1 ↔ x ≠ y := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y with rfl | rfl <;> decide

private lemma card_equitable_pt {p₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    [DecidableRel (poeAddGraph (ZMod 2 × ZMod p₂)).Adj] (a c : ZMod 2) (b : ZMod p₂) :
    (({(c, 0)} : Finset (ZMod 2 × ZMod p₂)).filter
        fun w ↦ (poeAddGraph (ZMod 2 × ZMod p₂)).Adj (a, b) w).card =
      if a = c then (if b = 0 then 0 else 1) else (if b = 0 then 1 else 0) := by
  have hiff : (poeAddGraph (ZMod 2 × ZMod p₂)).Adj (a, b) (c, 0) ↔
      (a = c ∧ b ≠ 0) ∨ (a ≠ c ∧ b = 0) := by
    rw [poeAddGraph_zmod_two_prod_prime_adj_iff hp₂ hp2, zmod_two_add_eq_one_iff,
      zmod_two_add_eq_zero_iff]
    by_cases hac : a = c <;> by_cases hb : b = 0 <;> simp [hac, hb]
  rw [Finset.filter_singleton]
  by_cases hac : a = c <;> by_cases hb : b = 0
  · have hna : ¬(poeAddGraph (ZMod 2 × ZMod p₂)).Adj (a, b) (c, 0) := fun h ↦
      (hiff.mp h).elim (fun h1 ↦ h1.2 hb) (fun h2 ↦ h2.1 hac)
    simp only [eq_false hna, ↓reduceIte, Finset.card_empty, eq_true hac, eq_true hb]
  · have ha : (poeAddGraph (ZMod 2 × ZMod p₂)).Adj (a, b) (c, 0) :=
      hiff.mpr (Or.inl ⟨hac, hb⟩)
    simp only [eq_true ha, ↓reduceIte, Finset.card_singleton, eq_true hac, eq_false hb]
  · have ha : (poeAddGraph (ZMod 2 × ZMod p₂)).Adj (a, b) (c, 0) :=
      hiff.mpr (Or.inr ⟨hac, hb⟩)
    simp only [eq_true ha, ↓reduceIte, Finset.card_singleton, eq_false hac, eq_true hb]
  · have hna : ¬(poeAddGraph (ZMod 2 × ZMod p₂)).Adj (a, b) (c, 0) := fun h ↦
      (hiff.mp h).elim (fun h1 ↦ hac h1.1) (fun h2 ↦ hb h2.2)
    simp only [eq_false hna, ↓reduceIte, Finset.card_empty, eq_false hac, eq_false hb]

private lemma card_equitable_z_nz {p₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂]
    [DecidableRel (poeAddGraph (ZMod 2 × ZMod p₂)).Adj] (a c : ZMod 2) :
    ((Finset.univ.erase (0 : ZMod p₂)).filter
        fun w ↦ (poeAddGraph (ZMod 2 × ZMod p₂)).Adj (a, 0) (c, w)).card =
      if a = c then p₂ - 1 else 0 := by
  by_cases hac : a = c
  · subst hac
    have haa : a + a = 0 := (zmod_two_add_eq_zero_iff a a).mpr rfl
    have hfil : (Finset.univ.erase (0 : ZMod p₂)).filter
        (fun w ↦ (poeAddGraph (ZMod 2 × ZMod p₂)).Adj (a, 0) (a, w)) =
        Finset.univ.erase (0 : ZMod p₂) :=
      Finset.filter_true_of_mem fun w hw ↦
        (poeAddGraph_zmod_two_prod_prime_adj_iff hp₂ hp2 _ _).mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hw).1 (congrArg Prod.snd h).symm,
            Or.inr ⟨haa, by simpa using (Finset.mem_erase.mp hw).1⟩⟩
    rw [hfil, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    simp
  · have hfil : (Finset.univ.erase (0 : ZMod p₂)).filter
        (fun w ↦ (poeAddGraph (ZMod 2 × ZMod p₂)).Adj (a, 0) (c, w)) = ∅ :=
      Finset.filter_false_of_mem fun w hw hadj ↦ by
        rw [poeAddGraph_zmod_two_prod_prime_adj_iff hp₂ hp2, zmod_two_add_eq_zero_iff] at hadj
        rcases hadj.2 with ⟨_, hw0⟩ | ⟨h1, _⟩
        · exact (Finset.mem_erase.mp hw).1 (by simpa using hw0)
        · exact hac h1
    rw [hfil, Finset.card_empty]
    simp [hac]

private lemma card_equitable_nz_nz {p₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂]
    [DecidableRel (poeAddGraph (ZMod 2 × ZMod p₂)).Adj]
    (a c : ZMod 2) {b : ZMod p₂} (hb : b ≠ 0) :
    ((Finset.univ.erase (0 : ZMod p₂)).filter
        fun w ↦ (poeAddGraph (ZMod 2 × ZMod p₂)).Adj (a, b) (c, w)).card =
      if a = c then p₂ - 3 else 1 := by
  by_cases hac : a = c
  · subst hac
    have hfil : (Finset.univ.erase (0 : ZMod p₂)).filter
        (fun w ↦ (poeAddGraph (ZMod 2 × ZMod p₂)).Adj (a, b) (a, w)) =
        (Finset.univ.erase (0 : ZMod p₂)).filter (fun w ↦ w ≠ b ∧ b + w ≠ 0) := by
      ext w
      simp_rw [poeAddGraph_zmod_two_prod_prime_adj_iff hp₂ hp2, zmod_two_add_eq_one_iff,
        zmod_two_add_eq_zero_iff]
      simp [eq_comm]
    rw [hfil, card_filter_adj_prod_erase hp₂ hp2 b hb]
    simp
  · have hfil : (Finset.univ.erase (0 : ZMod p₂)).filter
        (fun w ↦ (poeAddGraph (ZMod 2 × ZMod p₂)).Adj (a, b) (c, w)) =
        (Finset.univ.erase (0 : ZMod p₂)).filter (fun w ↦ b + w = 0) := by
      ext w
      simp_rw [poeAddGraph_zmod_two_prod_prime_adj_iff hp₂ hp2, zmod_two_add_eq_one_iff,
        zmod_two_add_eq_zero_iff]
      simp [hac]
    rw [hfil, card_filter_adj_neg_single b hb]
    simp [hac]

/-- `\label{equitable_partitions}` (`POE_GROUP_WISE.tex`, lines 1604–1636):
`mixedEvenQuotientMap p₂` is an equitable partition of `poeAddGraph (ZMod 2 × ZMod p₂)` with
natural-number quotient matrix `mixedEvenQuotientNatMatrix p₂`. -/
theorem isGraphEquitablePartition_poeAddGraph_zmod_two_prod_prime {p₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂]
    [DecidableRel (poeAddGraph (ZMod 2 × ZMod p₂)).Adj] :
    IsGraphEquitablePartition (poeAddGraph (ZMod 2 × ZMod p₂))
      (mixedEvenQuotientMap p₂) (mixedEvenQuotientNatMatrix p₂) := by
  intro ⟨a, b⟩ j
  have hset :
      ((poeAddGraph (ZMod 2 × ZMod p₂)).neighborFinset (a, b)).filter
          (fun w ↦ mixedEvenQuotientMap p₂ w = j) =
        (Finset.univ.filter fun w ↦ mixedEvenQuotientMap p₂ w = j).filter
          (fun w ↦ (poeAddGraph (ZMod 2 × ZMod p₂)).Adj (a, b) w) := by
    ext w; simp [SimpleGraph.mem_neighborFinset, and_comm]
  have hinj : ∀ c : ZMod 2, Function.Injective (fun y : ZMod p₂ ↦ (c, y)) :=
    fun _ _ _ h ↦ (Prod.ext_iff.mp h).2
  rw [hset, fiber_quotient_eq_filter]
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> by_cases hb : b = 0
  · subst hb; fin_cases j
    · rw [card_equitable_pt hp₂ hp2 0 0 0]; simp [mixedEvenQuotientNatMatrix]
    · rw [card_equitable_pt hp₂ hp2 0 1 0]; simp [mixedEvenQuotientNatMatrix,
        show (0 : ZMod 2) ≠ 1 by decide]
    · rw [Finset.filter_image, Finset.card_image_of_injective _ (hinj 0),
        card_equitable_z_nz hp₂ hp2 0 0]; simp [mixedEvenQuotientNatMatrix]
    · rw [Finset.filter_image, Finset.card_image_of_injective _ (hinj 1),
        card_equitable_z_nz hp₂ hp2 0 1]; simp [mixedEvenQuotientNatMatrix,
        show (0 : ZMod 2) ≠ 1 by decide]
  · fin_cases j
    · rw [card_equitable_pt hp₂ hp2 0 0 b]; simp [mixedEvenQuotientNatMatrix, hb]
    · rw [card_equitable_pt hp₂ hp2 0 1 b]; simp [mixedEvenQuotientNatMatrix, hb,
        show (0 : ZMod 2) ≠ 1 by decide]
    · rw [Finset.filter_image, Finset.card_image_of_injective _ (hinj 0),
        card_equitable_nz_nz hp₂ hp2 0 0 hb]; simp [mixedEvenQuotientNatMatrix, hb]
    · rw [Finset.filter_image, Finset.card_image_of_injective _ (hinj 1),
        card_equitable_nz_nz hp₂ hp2 0 1 hb]; simp [mixedEvenQuotientNatMatrix, hb,
        show (0 : ZMod 2) ≠ 1 by decide]
  · subst hb; fin_cases j
    · rw [card_equitable_pt hp₂ hp2 1 0 0]; simp [mixedEvenQuotientNatMatrix,
        show (1 : ZMod 2) ≠ 0 by decide]
    · rw [card_equitable_pt hp₂ hp2 1 1 0]; simp [mixedEvenQuotientNatMatrix]
    · rw [Finset.filter_image, Finset.card_image_of_injective _ (hinj 0),
        card_equitable_z_nz hp₂ hp2 1 0]; simp [mixedEvenQuotientNatMatrix,
        show (1 : ZMod 2) ≠ 0 by decide]
    · rw [Finset.filter_image, Finset.card_image_of_injective _ (hinj 1),
        card_equitable_z_nz hp₂ hp2 1 1]; simp [mixedEvenQuotientNatMatrix]
  · fin_cases j
    · rw [card_equitable_pt hp₂ hp2 1 0 b]; simp [mixedEvenQuotientNatMatrix, hb,
        show (1 : ZMod 2) ≠ 0 by decide]
    · rw [card_equitable_pt hp₂ hp2 1 1 b]; simp [mixedEvenQuotientNatMatrix, hb]
    · rw [Finset.filter_image, Finset.card_image_of_injective _ (hinj 0),
        card_equitable_nz_nz hp₂ hp2 1 0 hb]; simp [mixedEvenQuotientNatMatrix, hb,
        show (1 : ZMod 2) ≠ 0 by decide]
    · rw [Finset.filter_image, Finset.card_image_of_injective _ (hinj 1),
        card_equitable_nz_nz hp₂ hp2 1 1 hb]; simp [mixedEvenQuotientNatMatrix, hb]

/-- Matrix-level equitable partition statement for `poeAddGraph (ZMod 2 × ZMod p₂)` over any
ring `R` (in particular `R = ℝ`). -/
theorem isEquitablePartition_poeAddGraph_zmod_two_prod_prime (R : Type*) [Ring R] {p₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂]
    [DecidableRel (poeAddGraph (ZMod 2 × ZMod p₂)).Adj] :
    Matrix.IsEquitablePartition (mixedEvenQuotientMap p₂) (mixedEvenQuotientMatrix R p₂)
      ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix R) :=
  (isGraphEquitablePartition_poeAddGraph_zmod_two_prod_prime hp₂ hp2).toMatrix_of_eq
    (mixedEvenQuotientNatMatrix_map_eq R (by omega))

end FourCellPartition

/-! ### 3. Quotient Characteristic Polynomial and Four Irrational Quadratic Roots -/

section QuotientCharpolyAndIrrationalRoots

/-- Quotient characteristic polynomial (`POE_GROUP_WISE.tex`, lines 1639–1692), proved over any
commutative ring `R` using `Matrix.det_fromBlocks_of_commute_bottom` on 2×2 blocks. -/
theorem charpoly_mixedEvenQuotientMatrix (R : Type*) [CommRing R] (p₂ : ℕ) :
    (mixedEvenQuotientMatrix R p₂).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C ((p₂ : R) - 1) * Polynomial.X - 1) *
        (Polynomial.X ^ 2 - Polynomial.C ((p₂ : R) - 5) * Polynomial.X -
          Polynomial.C (2 * (p₂ : R) - 5)) := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have he0 : e (.inl 0) = 0 := by decide
  have he1 : e (.inl 1) = 1 := by decide
  have he2 : e (.inr 0) = 2 := by decide
  have he3 : e (.inr 1) = 3 := by decide
  let A : Matrix (Fin 2) (Fin 2) R[X] :=
    Matrix.of fun i j ↦ if i = j then Polynomial.X else -1
  let B : Matrix (Fin 2) (Fin 2) R[X] :=
    Matrix.of fun i j ↦ if i = j then -Polynomial.C ((p₂ : R) - 1) else 0
  let Cmat : Matrix (Fin 2) (Fin 2) R[X] := (-1 : Matrix (Fin 2) (Fin 2) R[X])
  let D : Matrix (Fin 2) (Fin 2) R[X] :=
    Matrix.of fun i j ↦ if i = j then Polynomial.X - Polynomial.C ((p₂ : R) - 3) else -1
  have hcm :
      ((mixedEvenQuotientMatrix R p₂).reindex e.symm e.symm).charmatrix =
        Matrix.fromBlocks A B Cmat D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.charmatrix, mixedEvenQuotientMatrix, A, B, Cmat, D,
        he0, he1, he2, he3, sub_eq_add_neg]
  have hcomm : Commute Cmat D := Commute.neg_left (Commute.one_left D)
  rw [← Matrix.charpoly_reindex e.symm (mixedEvenQuotientMatrix R p₂)]
  change (((mixedEvenQuotientMatrix R p₂).reindex e.symm e.symm).charmatrix).det = _
  rw [hcm, Matrix.det_fromBlocks_of_commute_bottom hcomm, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, A, B, Cmat, D,
    Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply]
  simp only [Fin.reduceEq, ↓reduceIte, mul_zero, neg_mul, neg_neg,
    mul_neg, mul_one, one_mul, map_sub, map_mul, map_one, Polynomial.C_ofNat]
  ring

/-- Larger root `((p₂ - 1) + √((p₂ - 1)² + 4)) / 2` of `X ^ 2 - (p₂ - 1) * X - 1`. -/
noncomputable def mixedEvenQuadRoot1Pos (p₂ : ℕ) : ℝ :=
  (((p₂ : ℝ) - 1) + Real.sqrt (((p₂ : ℝ) - 1) ^ 2 + 4)) / 2

/-- Definitional unfolding of `mixedEvenQuadRoot1Pos`. -/
theorem mixedEvenQuadRoot1Pos_def (p₂ : ℕ) :
    mixedEvenQuadRoot1Pos p₂ = (((p₂ : ℝ) - 1) + Real.sqrt (((p₂ : ℝ) - 1) ^ 2 + 4)) / 2 := by
  rfl

/-- Smaller root `((p₂ - 1) - √((p₂ - 1)² + 4)) / 2` of `X ^ 2 - (p₂ - 1) * X - 1`. -/
noncomputable def mixedEvenQuadRoot1Neg (p₂ : ℕ) : ℝ :=
  (((p₂ : ℝ) - 1) - Real.sqrt (((p₂ : ℝ) - 1) ^ 2 + 4)) / 2

/-- Definitional unfolding of `mixedEvenQuadRoot1Neg`. -/
theorem mixedEvenQuadRoot1Neg_def (p₂ : ℕ) :
    mixedEvenQuadRoot1Neg p₂ = (((p₂ : ℝ) - 1) - Real.sqrt (((p₂ : ℝ) - 1) ^ 2 + 4)) / 2 := by
  rfl

/-- Larger root `((p₂ - 5) + √((p₂ - 1)² + 4)) / 2` of `X ^ 2 - (p₂ - 5) * X - (2 * p₂ - 5)`. -/
noncomputable def mixedEvenQuadRoot2Pos (p₂ : ℕ) : ℝ :=
  (((p₂ : ℝ) - 5) + Real.sqrt (((p₂ : ℝ) - 1) ^ 2 + 4)) / 2

/-- Definitional unfolding of `mixedEvenQuadRoot2Pos`. -/
theorem mixedEvenQuadRoot2Pos_def (p₂ : ℕ) :
    mixedEvenQuadRoot2Pos p₂ = (((p₂ : ℝ) - 5) + Real.sqrt (((p₂ : ℝ) - 1) ^ 2 + 4)) / 2 := by
  rfl

/-- Smaller root `((p₂ - 5) - √((p₂ - 1)² + 4)) / 2` of `X ^ 2 - (p₂ - 5) * X - (2 * p₂ - 5)`. -/
noncomputable def mixedEvenQuadRoot2Neg (p₂ : ℕ) : ℝ :=
  (((p₂ : ℝ) - 5) - Real.sqrt (((p₂ : ℝ) - 1) ^ 2 + 4)) / 2

/-- Definitional unfolding of `mixedEvenQuadRoot2Neg`. -/
theorem mixedEvenQuadRoot2Neg_def (p₂ : ℕ) :
    mixedEvenQuadRoot2Neg p₂ = (((p₂ : ℝ) - 5) - Real.sqrt (((p₂ : ℝ) - 1) ^ 2 + 4)) / 2 := by
  rfl

private lemma quadPoly_eq_mul_of_sum_prod (s pr r₁ r₂ : ℝ) (hs : r₁ + r₂ = s)
    (hp : r₁ * r₂ = -pr) :
    Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X - Polynomial.C pr =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
  have hpr : pr = -(r₁ * r₂) := by linarith
  rw [← hs, hpr, map_neg, map_add, map_mul]
  ring

/-- Linear factorization of `X ^ 2 - C ((p₂ : ℝ) - 1) * X - 1`. -/
theorem mixedEvenQuadPoly1_eq_mul (p₂ : ℕ) :
    Polynomial.X ^ 2 - Polynomial.C ((p₂ : ℝ) - 1) * Polynomial.X - 1 =
      (Polynomial.X - Polynomial.C (mixedEvenQuadRoot1Pos p₂)) *
        (Polynomial.X - Polynomial.C (mixedEvenQuadRoot1Neg p₂)) := by
  have hsq : Real.sqrt (((p₂ : ℝ) - 1) ^ 2 + 4) ^ 2 = ((p₂ : ℝ) - 1) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  simpa using quadPoly_eq_mul_of_sum_prod ((p₂ : ℝ) - 1) 1
    (mixedEvenQuadRoot1Pos p₂) (mixedEvenQuadRoot1Neg p₂)
    (by dsimp [mixedEvenQuadRoot1Pos, mixedEvenQuadRoot1Neg]; ring)
    (by dsimp [mixedEvenQuadRoot1Pos, mixedEvenQuadRoot1Neg]; nlinarith)

/-- Linear factorization of `X ^ 2 - C ((p₂ : ℝ) - 5) * X - C (2 * (p₂ : ℝ) - 5)`. -/
theorem mixedEvenQuadPoly2_eq_mul (p₂ : ℕ) :
    Polynomial.X ^ 2 - Polynomial.C ((p₂ : ℝ) - 5) * Polynomial.X -
        Polynomial.C (2 * (p₂ : ℝ) - 5) =
      (Polynomial.X - Polynomial.C (mixedEvenQuadRoot2Pos p₂)) *
        (Polynomial.X - Polynomial.C (mixedEvenQuadRoot2Neg p₂)) := by
  have hsq : Real.sqrt (((p₂ : ℝ) - 1) ^ 2 + 4) ^ 2 = ((p₂ : ℝ) - 1) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  exact quadPoly_eq_mul_of_sum_prod ((p₂ : ℝ) - 5) (2 * (p₂ : ℝ) - 5)
    (mixedEvenQuadRoot2Pos p₂) (mixedEvenQuadRoot2Neg p₂)
    (by dsimp [mixedEvenQuadRoot2Pos, mixedEvenQuadRoot2Neg]; ring)
    (by dsimp [mixedEvenQuadRoot2Pos, mixedEvenQuadRoot2Neg]; nlinarith)

private lemma sqrt_disc_irrational {p₂ : ℕ} (hp : 3 ≤ p₂) :
    Irrational (Real.sqrt (((p₂ : ℝ) - 1) ^ 2 + 4)) := by
  let m : ℕ := (p₂ - 1) ^ 2 + 4
  have hm_cast : (m : ℝ) = ((p₂ : ℝ) - 1) ^ 2 + 4 := by
    dsimp [m]; rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ p₂), Nat.cast_one]
    norm_num
  rw [← hm_cast, irrational_sqrt_natCast_iff]
  rintro ⟨r, hr⟩
  have hsq : p₂ ^ 2 = (p₂ - 1) ^ 2 + 2 * (p₂ - 1) + 1 := by zify [show 1 ≤ p₂ by omega]; ring
  have h1 : (p₂ - 1) ^ 2 < r * r := by dsimp [m] at hr; omega
  have h2 : r * r < p₂ ^ 2 := by dsimp [m] at hr; omega
  have : p₂ - 1 < r := by nlinarith
  have : r < p₂ := by nlinarith
  omega

private lemma irrational_rat_pm_sqrt {p₂ : ℕ} (hp : 3 ≤ p₂) (q : ℚ) (add_flag : Bool) :
    Irrational ((if add_flag then (q : ℝ) + Real.sqrt (((p₂ : ℝ) - 1) ^ 2 + 4)
      else (q : ℝ) - Real.sqrt (((p₂ : ℝ) - 1) ^ 2 + 4)) / 2) := by
  have h := sqrt_disc_irrational hp
  cases add_flag
  · simpa using (h.ratCast_sub q).div_ratCast (by norm_num : (2 : ℚ) ≠ 0)
  · simpa using (h.ratCast_add q).div_ratCast (by norm_num : (2 : ℚ) ≠ 0)

/-- For `3 ≤ p₂`, `mixedEvenQuadRoot1Pos p₂` is irrational. -/
theorem irrational_mixedEvenQuadRoot1Pos {p₂ : ℕ} (hp : 3 ≤ p₂) :
    Irrational (mixedEvenQuadRoot1Pos p₂) := by
  simpa [mixedEvenQuadRoot1Pos] using irrational_rat_pm_sqrt hp ((p₂ : ℚ) - 1) true

/-- For `3 ≤ p₂`, `mixedEvenQuadRoot1Neg p₂` is irrational. -/
theorem irrational_mixedEvenQuadRoot1Neg {p₂ : ℕ} (hp : 3 ≤ p₂) :
    Irrational (mixedEvenQuadRoot1Neg p₂) := by
  simpa [mixedEvenQuadRoot1Neg] using irrational_rat_pm_sqrt hp ((p₂ : ℚ) - 1) false

/-- For `3 ≤ p₂`, `mixedEvenQuadRoot2Pos p₂` is irrational. -/
theorem irrational_mixedEvenQuadRoot2Pos {p₂ : ℕ} (hp : 3 ≤ p₂) :
    Irrational (mixedEvenQuadRoot2Pos p₂) := by
  simpa [mixedEvenQuadRoot2Pos] using irrational_rat_pm_sqrt hp ((p₂ : ℚ) - 5) true

/-- For `3 ≤ p₂`, `mixedEvenQuadRoot2Neg p₂` is irrational. -/
theorem irrational_mixedEvenQuadRoot2Neg {p₂ : ℕ} (hp : 3 ≤ p₂) :
    Irrational (mixedEvenQuadRoot2Neg p₂) := by
  simpa [mixedEvenQuadRoot2Neg] using irrational_rat_pm_sqrt hp ((p₂ : ℚ) - 5) false

/-- Strict ordering `r₂⁻ < r₁⁻ < r₂⁺ < r₁⁺` of the four quadratic roots for `3 ≤ p₂`. -/
theorem mixedEvenQuadRoots_strict_chain {p₂ : ℕ} (hp : 3 ≤ p₂) :
    mixedEvenQuadRoot2Neg p₂ < mixedEvenQuadRoot1Neg p₂ ∧
      mixedEvenQuadRoot1Neg p₂ < mixedEvenQuadRoot2Pos p₂ ∧
      mixedEvenQuadRoot2Pos p₂ < mixedEvenQuadRoot1Pos p₂ := by
  have hpR : (3 : ℝ) ≤ p₂ := by exact_mod_cast hp
  have hgt : (4 : ℝ) < ((p₂ : ℝ) - 1) ^ 2 + 4 := by nlinarith
  have hs : (2 : ℝ) < Real.sqrt (((p₂ : ℝ) - 1) ^ 2 + 4) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  dsimp [mixedEvenQuadRoot1Pos, mixedEvenQuadRoot1Neg, mixedEvenQuadRoot2Pos,
    mixedEvenQuadRoot2Neg]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- All four quadratic roots are pairwise distinct when `3 ≤ p₂`. -/
theorem mixedEvenQuadRoots_pairwise_distinct {p₂ : ℕ} (hp : 3 ≤ p₂) :
    mixedEvenQuadRoot1Pos p₂ ≠ mixedEvenQuadRoot1Neg p₂ ∧
      mixedEvenQuadRoot1Pos p₂ ≠ mixedEvenQuadRoot2Pos p₂ ∧
      mixedEvenQuadRoot1Pos p₂ ≠ mixedEvenQuadRoot2Neg p₂ ∧
      mixedEvenQuadRoot1Neg p₂ ≠ mixedEvenQuadRoot2Pos p₂ ∧
      mixedEvenQuadRoot1Neg p₂ ≠ mixedEvenQuadRoot2Neg p₂ ∧
      mixedEvenQuadRoot2Pos p₂ ≠ mixedEvenQuadRoot2Neg p₂ := by
  obtain ⟨h1, h2, h3⟩ := mixedEvenQuadRoots_strict_chain hp
  exact ⟨(lt_trans h2 h3).ne', h3.ne', (lt_trans h1 (lt_trans h2 h3)).ne',
    h2.ne, h1.ne', (lt_trans h1 h2).ne'⟩

/-- All four quadratic roots are characteristic roots of `poeAddGraph (ZMod 2 × ZMod p₂)` and
`poeAddGraph (ZMod (2 * p₂))`, deduced via `IsGraphEquitablePartition.isRoot_charpoly`. -/
theorem mixedEvenQuadRoots_isRoot_charpoly {p₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    [NeZero p₂] [DecidableRel (poeAddGraph (ZMod 2 × ZMod p₂)).Adj]
    [DecidableRel (poeAddGraph (ZMod (2 * p₂))).Adj] :
    (((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).charpoly.IsRoot
        (mixedEvenQuadRoot1Pos p₂) ∧
      ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).charpoly.IsRoot
        (mixedEvenQuadRoot1Neg p₂) ∧
      ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).charpoly.IsRoot
        (mixedEvenQuadRoot2Pos p₂) ∧
      ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).charpoly.IsRoot
        (mixedEvenQuadRoot2Neg p₂)) ∧
    (((poeAddGraph (ZMod (2 * p₂))).adjMatrix ℝ).charpoly.IsRoot
        (mixedEvenQuadRoot1Pos p₂) ∧
      ((poeAddGraph (ZMod (2 * p₂))).adjMatrix ℝ).charpoly.IsRoot
        (mixedEvenQuadRoot1Neg p₂) ∧
      ((poeAddGraph (ZMod (2 * p₂))).adjMatrix ℝ).charpoly.IsRoot
        (mixedEvenQuadRoot2Pos p₂) ∧
      ((poeAddGraph (ZMod (2 * p₂))).adjMatrix ℝ).charpoly.IsRoot
        (mixedEvenQuadRoot2Neg p₂)) := by
  have hEq := isGraphEquitablePartition_poeAddGraph_zmod_two_prod_prime hp₂ hp2
  have hsurj := mixedEvenQuotientMap_surjective hp2
  have hQ : ((mixedEvenQuotientNatMatrix p₂).map (Nat.cast : ℕ → ℝ)).charpoly =
      ((Polynomial.X - Polynomial.C (mixedEvenQuadRoot1Pos p₂)) *
        (Polynomial.X - Polynomial.C (mixedEvenQuadRoot1Neg p₂))) *
      ((Polynomial.X - Polynomial.C (mixedEvenQuadRoot2Pos p₂)) *
        (Polynomial.X - Polynomial.C (mixedEvenQuadRoot2Neg p₂))) := by
    rw [mixedEvenQuotientNatMatrix_map_eq ℝ (by omega), charpoly_mixedEvenQuotientMatrix,
      mixedEvenQuadPoly1_eq_mul, mixedEvenQuadPoly2_eq_mul]
  have hroots :
      ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).charpoly.IsRoot
          (mixedEvenQuadRoot1Pos p₂) ∧
        ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).charpoly.IsRoot
          (mixedEvenQuadRoot1Neg p₂) ∧
        ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).charpoly.IsRoot
          (mixedEvenQuadRoot2Pos p₂) ∧
        ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).charpoly.IsRoot
          (mixedEvenQuadRoot2Neg p₂) :=
    ⟨hEq.isRoot_charpoly hsurj (by simp [Polynomial.IsRoot.def, hQ]),
     hEq.isRoot_charpoly hsurj (by simp [Polynomial.IsRoot.def, hQ]),
     hEq.isRoot_charpoly hsurj (by simp [Polynomial.IsRoot.def, hQ]),
     hEq.isRoot_charpoly hsurj (by simp [Polynomial.IsRoot.def, hQ])⟩
  have hcop : Nat.Coprime 2 p₂ := by simpa using coprime_two_pow_prime_pow hp₂ hp2 1 1
  have hchar : ((poeAddGraph (ZMod (2 * p₂))).adjMatrix ℝ).charpoly =
      ((poeAddGraph (ZMod 2 × ZMod p₂)).adjMatrix ℝ).charpoly :=
    (poeAddGraphZModProdIso hcop).charpoly_adjMatrix_eq ℝ
  exact ⟨hroots, by simpa [hchar] using hroots⟩

end QuotientCharpolyAndIrrationalRoots

end Papers.arxiv_2603_19669
