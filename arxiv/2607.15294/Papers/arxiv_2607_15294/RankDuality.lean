module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caden Young, "Sharp Exponential Asymptotics
   for Normal Sign Matrices", arXiv:2607.15294, https://arxiv.org/abs/2607.15294. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15294.LinearFilter
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Rank Duality and Commuting Symmetric Matrix Pairs

This module formalizes the rank-duality transformation from the modulo-4 linear filter to pairs of
commuting symmetric matrices over `𝔽₂` under standard Lean axioms (`arXiv:2607.15294`):

* Explicit closed-form entries `filterMatrix_inl` and `filterMatrix_inr` of `filterMatrix t`.
* Left nullspace `leftNullFinset t`, rank-nullity identity `card_leftNullFinset`, real-power
  duality `two_zpow_neg_filterRank`, and the left-nullspace counting bound
  `card_normalSignMatrixFinset_le_two_pow_mul_card_leftNull`.
* Symmetric matrix encodings `zeroDiagSymm` and `laplacianSymm` over `𝔽₂`, the commutation
  characterization `vecMul_filterMatrix_eq_zero_iff` of the left nullspace condition `hᵀ R_t = 0`,
  and the reduction `card_normalSignMatrixFinset_le_two_pow_mul_commutingSymmPairsCount` to
  `commutingSymmPairsCount n`.

## Source correspondence
* `normal_sign_matrices_arxiv_zero_one.tex`, Section 4 (`arXiv:2607.15294`).
-/

public section

namespace Papers.arxiv_2607_15294

open scoped Matrix

private theorem zmod2_add_self (u : ZMod 2) : u + u = 0 := by
  fin_cases u <;> decide

private theorem zmod2_ite_ne_one_zero (u v : ZMod 2) :
    (if u ≠ v then (1 : ZMod 2) else 0) = u + v := by
  fin_cases u <;> fin_cases v <;> decide

/-! ## Explicit entries of the filter matrix -/

private theorem offDiagLookup_single_eq_ite {n : ℕ} (q : UpperPair n) (u k : Fin n) :
    offDiagLookup (Pi.single q (1 : ZMod 2)) u k =
      if (u = q.1.1 ∧ k = q.1.2) ∨ (u = q.1.2 ∧ k = q.1.1) then 1 else 0 := by
  rcases lt_trichotomy u k with hlt | rfl | hgt
  · rw [offDiagLookup_of_lt _ hlt, Pi.single_apply]
    have hfalse : ¬(u = q.1.2 ∧ k = q.1.1) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hlt q.2
    have heq : (⟨(u, k), hlt⟩ : UpperPair n) = q ↔ u = q.1.1 ∧ k = q.1.2 :=
      ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨hu, hk⟩ ↦ Subtype.ext (Prod.ext hu hk)⟩
    simp [hfalse, heq]
  · rw [offDiagLookup_self]
    have h1 : ¬(u = q.1.1 ∧ u = q.1.2) := fun ⟨h1, h2⟩ ↦ q.2.ne (h1.symm.trans h2)
    have h2 : ¬(u = q.1.2 ∧ u = q.1.1) := fun ⟨h1, h2⟩ ↦ q.2.ne (h2.symm.trans h1)
    simp [h1, h2]
  · rw [offDiagLookup_of_gt _ hgt, Pi.single_apply]
    have hfalse : ¬(u = q.1.1 ∧ k = q.1.2) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hgt q.2
    have heq : (⟨(k, u), hgt⟩ : UpperPair n) = q ↔ u = q.1.2 ∧ k = q.1.1 :=
      ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨hu, hk⟩ ↦ Subtype.ext (Prod.ext hk hu)⟩
    simp [hfalse, heq]

/-- Explicit closed-form entry of `filterMatrix` on a left-summand column `Sum.inl q`. -/
@[simp]
theorem filterMatrix_inl {n : ℕ} (t : UpperPair n → ZMod 2) (p q : UpperPair n) :
    filterMatrix t p (Sum.inl q) =
      (if (q.1.1 = p.1.1 ∨ q.1.1 = p.1.2) ∧ q.1.2 ≠ p.1.1 ∧ q.1.2 ≠ p.1.2 then
        offDiagLookup t p.1.1 q.1.2 + offDiagLookup t p.1.2 q.1.2
      else 0) +
      (if (q.1.2 = p.1.1 ∨ q.1.2 = p.1.2) ∧ q.1.1 ≠ p.1.1 ∧ q.1.1 ≠ p.1.2 then
        offDiagLookup t p.1.1 q.1.1 + offDiagLookup t p.1.2 q.1.1
      else 0) := by
  rw [filterMatrix_apply_inl, linearFilterForm_apply]
  simp only [Pi.zero_apply, add_zero, mul_zero, Finset.sum_filter]
  have hterm : ∀ k : Fin n,
      (if k ≠ p.1.1 ∧ k ≠ p.1.2 ∧ offDiagLookup t p.1.1 k ≠ offDiagLookup t p.1.2 k then
        offDiagLookup (Pi.single q (1 : ZMod 2)) p.1.1 k +
          offDiagLookup (Pi.single q (1 : ZMod 2)) p.1.2 k
      else 0) =
      (if q.1.2 = k then
        if (q.1.1 = p.1.1 ∨ q.1.1 = p.1.2) ∧ q.1.2 ≠ p.1.1 ∧ q.1.2 ≠ p.1.2 then
          offDiagLookup t p.1.1 q.1.2 + offDiagLookup t p.1.2 q.1.2
        else 0
      else 0) +
      (if q.1.1 = k then
        if (q.1.2 = p.1.1 ∨ q.1.2 = p.1.2) ∧ q.1.1 ≠ p.1.1 ∧ q.1.1 ≠ p.1.2 then
          offDiagLookup t p.1.1 q.1.1 + offDiagLookup t p.1.2 q.1.1
        else 0
      else 0) := by
    intro k
    rw [offDiagLookup_single_eq_ite, offDiagLookup_single_eq_ite,
      ← zmod2_ite_ne_one_zero (offDiagLookup t p.1.1 q.1.2) (offDiagLookup t p.1.2 q.1.2),
      ← zmod2_ite_ne_one_zero (offDiagLookup t p.1.1 q.1.1) (offDiagLookup t p.1.2 q.1.1)]
    have hqp : q.1.1 ≠ q.1.2 := q.2.ne
    have hpij : p.1.1 ≠ p.1.2 := p.2.ne
    rcases eq_or_ne q.1.2 k with rfl | hqk2
    · split_ifs <;> simp_all [eq_comm]
    · rcases eq_or_ne q.1.1 k with rfl | hqk1
      · split_ifs <;> simp_all [eq_comm]
      · simp [hqk1, hqk2, hqk1.symm, hqk2.symm]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp

/-- Explicit closed-form entry of `filterMatrix` on a right-summand column `Sum.inr a`. -/
@[simp]
theorem filterMatrix_inr {n : ℕ} (t : UpperPair n → ZMod 2) (p : UpperPair n) (a : Fin n) :
    filterMatrix t p (Sum.inr a) = if a = p.1.1 ∨ a = p.1.2 then t p else 0 := by
  rw [filterMatrix_apply_inr, linearFilterForm_apply]
  simp only [offDiagLookup_zero, add_zero, Finset.sum_const_zero, zero_add, Pi.single_apply]
  have hpij : p.1.1 ≠ p.1.2 := p.2.ne
  by_cases h1 : p.1.1 = a
  · subst h1; simp [hpij.symm]
  · by_cases h2 : p.1.2 = a
    · subst h2; simp [h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-! ## Left nullspace rank-nullity -/

/-- The finite set of row-combination vectors `h : UpperPair n → ZMod 2` in the left nullspace of
`filterMatrix t`. -/
def leftNullFinset {n : ℕ} (t : UpperPair n → ZMod 2) : Finset (UpperPair n → ZMod 2) :=
  Finset.univ.filter fun h ↦ Matrix.vecMul h (filterMatrix t) = 0

/-- Definitional unfolding of `leftNullFinset`. -/
theorem leftNullFinset_def {n : ℕ} (t : UpperPair n → ZMod 2) :
    leftNullFinset t = Finset.univ.filter fun h ↦ Matrix.vecMul h (filterMatrix t) = 0 := by rfl

/-- Membership characterization for `leftNullFinset t`. -/
@[simp]
theorem mem_leftNullFinset_iff {n : ℕ} {t h : UpperPair n → ZMod 2} :
    h ∈ leftNullFinset t ↔ Matrix.vecMul h (filterMatrix t) = 0 := by simp [leftNullFinset_def]

/-- The filter rank `filterRank t` is at most the number of rows `n.choose 2`. -/
theorem filterRank_le_choose {n : ℕ} (t : UpperPair n → ZMod 2) :
    filterRank t ≤ Nat.choose n 2 := by
  rw [filterRank_def]
  exact (Matrix.rank_le_card_height (filterMatrix t)).trans_eq (card_upperPair n)

/-- By rank-nullity on `(filterMatrix t)ᵀ`, the left nullspace `leftNullFinset t` has cardinality
`2 ^ (n.choose 2 - filterRank t)`. -/
theorem card_leftNullFinset {n : ℕ} (t : UpperPair n → ZMod 2) :
    (leftNullFinset t).card = 2 ^ (Nat.choose n 2 - filterRank t) := by
  classical
  have hset : leftNullFinset t =
      Finset.univ.filter fun h ↦ h ∈ LinearMap.ker (Matrix.mulVecLin (filterMatrix t)ᵀ) := by
    ext h; simp [LinearMap.mem_ker]
  have hcard : (leftNullFinset t).card =
      Nat.card (LinearMap.ker (Matrix.mulVecLin (filterMatrix t)ᵀ)) := by
    rw [hset, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
  rw [hcard, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  congr 1
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (filterMatrix t)ᵀ)
  rw [Module.finrank_pi, card_upperPair, Matrix.range_mulVecLin,
    ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose, ← filterRank_def] at hrn
  omega

/-- Real-power rank-nullity identity relating `2 ^ (-filterRank t)` and
`(leftNullFinset t).card`. -/
theorem two_zpow_neg_filterRank {n : ℕ} (t : UpperPair n → ZMod 2) :
    (2 : ℝ) ^ (-(filterRank t : ℤ)) =
      (2 : ℝ) ^ (-(Nat.choose n 2 : ℤ)) * ((leftNullFinset t).card : ℝ) := by
  rw [card_leftNullFinset t, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; have hle := filterRank_le_choose t; omega

/-- Upper bound on the number of normal `n × n` sign matrices in terms of pairs `(t, h)` with `h`
in the left nullspace of `filterMatrix t`. -/
theorem card_normalSignMatrixFinset_le_two_pow_mul_card_leftNull (n : ℕ) :
    (normalSignMatrixFinset n).card ≤
      2 ^ n *
        (Finset.univ.filter
          fun th : (UpperPair n → ZMod 2) × (UpperPair n → ZMod 2) ↦
            Matrix.vecMul th.2 (filterMatrix th.1) = 0).card := by
  have hpair_card :
      (Finset.univ.filter
        fun th : (UpperPair n → ZMod 2) × (UpperPair n → ZMod 2) ↦
          Matrix.vecMul th.2 (filterMatrix th.1) = 0).card =
      ∑ t : UpperPair n → ZMod 2, (leftNullFinset t).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := Prod.fst) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    refine Finset.card_bij (fun th _ ↦ th.2) ?_ ?_ ?_
    · intro th hth
      rcases Finset.mem_filter.mp hth with ⟨hth_f, rfl⟩
      exact mem_leftNullFinset_iff.mpr (Finset.mem_filter.mp hth_f).2
    · intro th₁ h₁ th₂ h₂ heq
      have ht₁ : th₁.1 = t := (Finset.mem_filter.mp h₁).2
      have ht₂ : th₂.1 = t := (Finset.mem_filter.mp h₂).2
      exact Prod.ext (ht₁.trans ht₂.symm) heq
    · intro h hh
      exact ⟨(t, h), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_leftNullFinset_iff.mp hh⟩, rfl⟩, rfl⟩
  suffices hreal :
      ((normalSignMatrixFinset n).card : ℝ) ≤
        ((2 ^ n * ∑ t : UpperPair n → ZMod 2, (leftNullFinset t).card : ℕ) : ℝ) by
    rw [hpair_card]
    exact Nat.cast_le.mp hreal
  refine (card_normalSignMatrixFinset_le_sum_filterRank n).trans_eq ?_
  simp_rw [two_zpow_neg_filterRank, ← Finset.mul_sum, ← mul_assoc]
  have hpow : (2 : ℝ) ^ (Nat.choose n 2 + n) * (2 : ℝ) ^ (-(Nat.choose n 2 : ℤ)) = (2 : ℝ) ^ n := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : ((Nat.choose n 2 + n : ℕ) : ℤ) + -(Nat.choose n 2 : ℤ) = (n : ℕ) := by omega
    rw [hexp, zpow_natCast]
  rw [hpow]
  push_cast
  rfl

/-! ## Symmetric matrix encodings and rank duality -/

/-- Zero-diagonal symmetric `n × n` matrix over `𝔽₂` determined by `f : UpperPair n → ZMod 2`. -/
def zeroDiagSymm {n : ℕ} (f : UpperPair n → ZMod 2) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun a b ↦ offDiagLookup f a b

/-- Definitional unfolding of `zeroDiagSymm`. -/
theorem zeroDiagSymm_def {n : ℕ} (f : UpperPair n → ZMod 2) :
    zeroDiagSymm f = Matrix.of fun a b ↦ offDiagLookup f a b := by rfl

/-- Entrywise evaluation of `zeroDiagSymm`. -/
@[simp]
theorem zeroDiagSymm_apply {n : ℕ} (f : UpperPair n → ZMod 2) (a b : Fin n) :
    zeroDiagSymm f a b = offDiagLookup f a b := by rfl

/-- `zeroDiagSymm f` is symmetric. -/
theorem isSymm_zeroDiagSymm {n : ℕ} (f : UpperPair n → ZMod 2) :
    (zeroDiagSymm f).IsSymm := by
  ext a b; exact offDiagLookup_comm f b a

/-- Diagonal entries of `zeroDiagSymm f` vanish. -/
theorem zeroDiagSymm_diag {n : ℕ} (f : UpperPair n → ZMod 2) (a : Fin n) :
    zeroDiagSymm f a a = 0 := by simp

/-- `zeroDiagSymm` is injective because `f` is recovered from strict upper-triangular entries. -/
theorem zeroDiagSymm_injective {n : ℕ} :
    Function.Injective (zeroDiagSymm (n := n)) := by
  intro f₁ f₂ heq
  ext p
  have hp := congr_fun₂ heq p.1.1 p.1.2
  simpa using hp

/-- The symmetric `n × n` matrix `L_H` over `𝔽₂` with off-diagonal entries `h` and diagonal row
sums. -/
def laplacianSymm {n : ℕ} (h : UpperPair n → ZMod 2) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun a b ↦
    if a = b then ∑ c ∈ Finset.univ.erase a, offDiagLookup h a c else offDiagLookup h a b

/-- Definitional unfolding of `laplacianSymm`. -/
theorem laplacianSymm_def {n : ℕ} (h : UpperPair n → ZMod 2) :
    laplacianSymm h = Matrix.of fun a b ↦
      if a = b then ∑ c ∈ Finset.univ.erase a, offDiagLookup h a c
      else offDiagLookup h a b := by rfl

/-- Entrywise formula for `laplacianSymm`. -/
theorem laplacianSymm_apply {n : ℕ} (h : UpperPair n → ZMod 2) (a b : Fin n) :
    laplacianSymm h a b =
      if a = b then ∑ c ∈ Finset.univ.erase a, offDiagLookup h a c
      else offDiagLookup h a b := by rfl

/-- Diagonal entry of `laplacianSymm`. -/
@[simp]
theorem laplacianSymm_apply_diag {n : ℕ} (h : UpperPair n → ZMod 2) (a : Fin n) :
    laplacianSymm h a a = ∑ c ∈ Finset.univ.erase a, offDiagLookup h a c := by
  simp [laplacianSymm_apply]

/-- Off-diagonal entry of `laplacianSymm`. -/
@[simp]
theorem laplacianSymm_apply_of_ne {n : ℕ} (h : UpperPair n → ZMod 2)
    {a b : Fin n} (hab : a ≠ b) :
    laplacianSymm h a b = offDiagLookup h a b := by
  simp [laplacianSymm_apply, hab]

/-- `laplacianSymm h` is symmetric. -/
theorem isSymm_laplacianSymm {n : ℕ} (h : UpperPair n → ZMod 2) :
    (laplacianSymm h).IsSymm := by
  ext a b
  by_cases hab : a = b
  · subst hab; rfl
  · rw [Matrix.transpose_apply, laplacianSymm_apply_of_ne h (Ne.symm hab),
      laplacianSymm_apply_of_ne h hab, offDiagLookup_comm]

/-- `laplacianSymm` is injective because `h` is recovered from off-diagonal entries. -/
theorem laplacianSymm_injective {n : ℕ} :
    Function.Injective (laplacianSymm (n := n)) := by
  intro h₁ h₂ heq
  ext p
  have hp := congr_fun₂ heq p.1.1 p.1.2
  rwa [laplacianSymm_apply_of_ne h₁ p.2.ne, laplacianSymm_apply_of_ne h₂ p.2.ne,
    offDiagLookup_upperPair, offDiagLookup_upperPair] at hp

private def pairOfNe {n : ℕ} {a c : Fin n} (hac : c ≠ a) : UpperPair n :=
  if hlt : a < c then ⟨(a, c), hlt⟩ else ⟨(c, a), lt_of_le_of_ne (not_lt.mp hlt) hac⟩

private theorem pairOfNe_mem_incident {n : ℕ} {a c : Fin n} (hac : c ≠ a) :
    a = (pairOfNe hac).1.1 ∨ a = (pairOfNe hac).1.2 := by
  dsimp [pairOfNe]; split_ifs <;> simp

private theorem offDiagLookup_pairOfNe {n : ℕ} (f : UpperPair n → ZMod 2)
    {a c : Fin n} (hac : c ≠ a) :
    f (pairOfNe hac) = offDiagLookup f a c := by
  dsimp [pairOfNe]
  split_ifs with hlt
  · exact (offDiagLookup_of_lt f hlt).symm
  · exact (offDiagLookup_of_gt f (lt_of_le_of_ne (not_lt.mp hlt) hac)).symm

private theorem sum_incident_upperPair {n : ℕ} (a : Fin n) (F : UpperPair n → ZMod 2)
    (G : Fin n → ZMod 2)
    (hFG : ∀ (c : Fin n) (hac : c ≠ a), F (pairOfNe hac) = G c) :
    (∑ p ∈ Finset.univ.filter (fun p : UpperPair n ↦ a = p.1.1 ∨ a = p.1.2), F p) =
      ∑ c ∈ Finset.univ.erase a, G c := by
  symm
  refine Finset.sum_bij (fun c hc ↦ pairOfNe (Finset.mem_erase.mp hc).1) ?_ ?_ ?_ ?_
  · intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pairOfNe_mem_incident _⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    have h1 := (Finset.mem_erase.mp hc₁).1
    have h2 := (Finset.mem_erase.mp hc₂).1
    dsimp [pairOfNe] at heq
    split_ifs at heq with hlt1 hlt2 hlt2
    · exact (Prod.mk.inj (Subtype.mk.inj heq)).2
    · exact absurd (Prod.mk.inj (Subtype.mk.inj heq)).1.symm h2
    · exact absurd (Prod.mk.inj (Subtype.mk.inj heq)).1 h1
    · exact (Prod.mk.inj (Subtype.mk.inj heq)).1
  · intro p hp
    rcases (Finset.mem_filter.mp hp).2 with rfl | rfl
    · refine ⟨p.1.2, Finset.mem_erase.mpr ⟨p.2.ne.symm, Finset.mem_univ _⟩, ?_⟩
      simp [pairOfNe, p.2]
    · refine ⟨p.1.1, Finset.mem_erase.mpr ⟨p.2.ne, Finset.mem_univ _⟩, ?_⟩
      have hnot : ¬p.1.2 < p.1.1 := lt_asymm p.2
      simp [pairOfNe, hnot]
  · intro c hc
    exact (hFG c (Finset.mem_erase.mp hc).1).symm

private theorem vecMul_filterMatrix_inr_eq_diag {n : ℕ} (t h : UpperPair n → ZMod 2) (a : Fin n) :
    Matrix.vecMul h (filterMatrix t) (Sum.inr a) =
      Matrix.diag (zeroDiagSymm h * zeroDiagSymm t) a := by
  simp only [Matrix.vecMul, dotProduct, filterMatrix_inr, mul_ite, mul_zero,
    ← Finset.sum_filter, Matrix.diag_apply, Matrix.mul_apply, zeroDiagSymm_apply]
  rw [sum_incident_upperPair a (fun p ↦ h p * t p)
    (fun c ↦ offDiagLookup h a c * offDiagLookup t c a)]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), offDiagLookup_self, zero_mul, zero_add]
  · intro c hac
    rw [offDiagLookup_pairOfNe h hac, offDiagLookup_pairOfNe t hac, offDiagLookup_comm t a c]

private theorem vecMul_filterMatrix_inl_eq_anticomm {n : ℕ}
    (t h : UpperPair n → ZMod 2) (q : UpperPair n) :
    Matrix.vecMul h (filterMatrix t) (Sum.inl q) =
      (laplacianSymm h * zeroDiagSymm t + zeroDiagSymm t * laplacianSymm h) q.1.1 q.1.2 := by
  set a := q.1.1; set b := q.1.2; have hab : a ≠ b := q.2.ne
  simp only [Matrix.vecMul, dotProduct, filterMatrix_inl, mul_add, Finset.sum_add_distrib]
  have hsum1 :
      (∑ p : UpperPair n,
        h p * (if (a = p.1.1 ∨ a = p.1.2) ∧ b ≠ p.1.1 ∧ b ≠ p.1.2 then
          offDiagLookup t p.1.1 b + offDiagLookup t p.1.2 b else 0)) =
      ∑ c ∈ (Finset.univ.erase a).erase b,
        offDiagLookup h a c * (offDiagLookup t a b + offDiagLookup t c b) := by
    have hrew : ∀ p : UpperPair n,
        h p * (if (a = p.1.1 ∨ a = p.1.2) ∧ b ≠ p.1.1 ∧ b ≠ p.1.2 then
          offDiagLookup t p.1.1 b + offDiagLookup t p.1.2 b else 0) =
        if a = p.1.1 ∨ a = p.1.2 then
          (if b ≠ p.1.1 ∧ b ≠ p.1.2 then
            h p * (offDiagLookup t p.1.1 b + offDiagLookup t p.1.2 b) else 0)
        else 0 := fun p ↦ by split_ifs <;> simp_all
    simp_rw [hrew]; rw [← Finset.sum_filter]
    rw [sum_incident_upperPair a _
      (fun c ↦ if c ≠ b then offDiagLookup h a c * (offDiagLookup t a b + offDiagLookup t c b)
        else 0)]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun c hc ↦ by simp [(Finset.mem_erase.mp hc).1]
    · intro c hac
      rw [offDiagLookup_pairOfNe h hac]; dsimp [pairOfNe]
      by_cases hlt : a < c
      · simp only [hlt, ↓reduceDIte]
        by_cases hcb : c = b
        · subst hcb; simp
        · simp [hab.symm, Ne.symm hcb, hcb]
      · simp only [hlt, ↓reduceDIte]
        by_cases hcb : c = b
        · subst hcb; simp
        · simp [hab.symm, Ne.symm hcb, hcb, add_comm]
  have hsum2 :
      (∑ p : UpperPair n,
        h p * (if (b = p.1.1 ∨ b = p.1.2) ∧ a ≠ p.1.1 ∧ a ≠ p.1.2 then
          offDiagLookup t p.1.1 a + offDiagLookup t p.1.2 a else 0)) =
      ∑ c ∈ (Finset.univ.erase a).erase b,
        offDiagLookup h b c * (offDiagLookup t a b + offDiagLookup t a c) := by
    have hrew : ∀ p : UpperPair n,
        h p * (if (b = p.1.1 ∨ b = p.1.2) ∧ a ≠ p.1.1 ∧ a ≠ p.1.2 then
          offDiagLookup t p.1.1 a + offDiagLookup t p.1.2 a else 0) =
        if b = p.1.1 ∨ b = p.1.2 then
          (if a ≠ p.1.1 ∧ a ≠ p.1.2 then
            h p * (offDiagLookup t p.1.1 a + offDiagLookup t p.1.2 a) else 0)
        else 0 := fun p ↦ by split_ifs <;> simp_all
    simp_rw [hrew]; rw [← Finset.sum_filter]
    rw [sum_incident_upperPair b _
      (fun c ↦ if c ≠ a then offDiagLookup h b c * (offDiagLookup t a b + offDiagLookup t a c)
        else 0)]
    · have herase : (Finset.univ.erase b).erase a = (Finset.univ.erase a).erase b := by
        ext c; simp [and_comm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩), herase]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      simp [(Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1]
    · intro c hbc
      rw [offDiagLookup_pairOfNe h hbc]; dsimp [pairOfNe]
      by_cases hlt : b < c
      · simp only [hlt, ↓reduceDIte]
        by_cases hca : c = a
        · subst hca; simp
        · simp [hab, Ne.symm hca, hca, offDiagLookup_comm t b a, offDiagLookup_comm t c a]
      · simp only [hlt, ↓reduceDIte]
        by_cases hca : c = a
        · subst hca; simp
        · simp [hab, Ne.symm hca, hca, offDiagLookup_comm t c a, offDiagLookup_comm t b a,
            add_comm]
  rw [hsum1, hsum2]
  let S := (Finset.univ.erase a).erase b
  have hrhs :
      (laplacianSymm h * zeroDiagSymm t + zeroDiagSymm t * laplacianSymm h) a b =
        laplacianSymm h a a * offDiagLookup t a b + offDiagLookup t a b * laplacianSymm h b b +
          ∑ c ∈ S, (offDiagLookup h a c * offDiagLookup t c b +
            offDiagLookup t a c * offDiagLookup h b c) := by
    simp only [Matrix.add_apply, Matrix.mul_apply, zeroDiagSymm_apply]
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    simp only [offDiagLookup_self, zero_mul, mul_zero, add_zero, zero_add, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1
    rw [laplacianSymm_apply_of_ne h hca.symm, laplacianSymm_apply_of_ne h hcb,
      offDiagLookup_comm h c b]
  have hda : laplacianSymm h a a = offDiagLookup h a b + ∑ c ∈ S, offDiagLookup h a c := by
    rw [laplacianSymm_apply_diag,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have hdb : laplacianSymm h b b = offDiagLookup h a b + ∑ c ∈ S, offDiagLookup h b c := by
    have herase : (Finset.univ.erase b).erase a = S := by ext c; simp [S, and_comm]
    rw [laplacianSymm_apply_diag,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩), herase,
      offDiagLookup_comm h b a]
  rw [hrhs, hda, hdb]
  have hcancel :
      (offDiagLookup h a b + ∑ c ∈ S, offDiagLookup h a c) * offDiagLookup t a b +
        offDiagLookup t a b * (offDiagLookup h a b + ∑ c ∈ S, offDiagLookup h b c) =
      (∑ c ∈ S, offDiagLookup h a c * offDiagLookup t a b) +
        ∑ c ∈ S, offDiagLookup h b c * offDiagLookup t a b := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hdup : offDiagLookup h a b * offDiagLookup t a b +
        offDiagLookup h a b * offDiagLookup t a b = 0 := zmod2_add_self _
    linear_combination hdup
  rw [hcancel, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem symm_zmod2_comm_iff_upperPair {n : ℕ}
    {X Y : Matrix (Fin n) (Fin n) (ZMod 2)} (hX : X.IsSymm) (hY : Y.IsSymm) :
    (∀ q : UpperPair n, (X * Y + Y * X) q.1.1 q.1.2 = 0) ↔ X * Y = Y * X := by
  have hsymm : (X * Y + Y * X).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hX.eq,
      hY.eq, add_comm]
  have hdiag : ∀ a : Fin n, (X * Y + Y * X) a a = 0 := by
    intro a; simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hXa : X c a = X a c := by simpa using congr_fun₂ hX.eq a c
    have hYa : Y c a = Y a c := by simpa using congr_fun₂ hY.eq a c
    rw [hXa, hYa, mul_comm (Y a c) (X a c)]
    exact zmod2_add_self _
  constructor
  · intro hupper
    have hzero : X * Y + Y * X = 0 := by
      ext a b; rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact hupper ⟨(a, b), hlt⟩
      · exact hdiag a
      · have hba : (X * Y + Y * X) a b = (X * Y + Y * X) b a := by
          simpa using congr_fun₂ hsymm.eq b a
        rw [hba]; exact hupper ⟨(b, a), hgt⟩
    ext a b
    have hab := congr_fun₂ hzero a b
    simp only [Matrix.add_apply, Matrix.zero_apply] at hab
    linear_combination hab - zmod2_add_self ((Y * X) a b)
  · intro hcomm q; rw [hcomm]; exact zmod2_add_self _

/-- For fixed `t` and `h`, the left nullspace condition `Matrix.vecMul h (filterMatrix t) = 0` is
equivalent to `Matrix.diag (zeroDiagSymm h * zeroDiagSymm t) = 0` together with the commutation
relation `laplacianSymm h * zeroDiagSymm t = zeroDiagSymm t * laplacianSymm h`. -/
theorem vecMul_filterMatrix_eq_zero_iff {n : ℕ} (t h : UpperPair n → ZMod 2) :
    Matrix.vecMul h (filterMatrix t) = 0 ↔
      Matrix.diag (zeroDiagSymm h * zeroDiagSymm t) = 0 ∧
        laplacianSymm h * zeroDiagSymm t = zeroDiagSymm t * laplacianSymm h := by
  have hsplit : Matrix.vecMul h (filterMatrix t) = 0 ↔
      (∀ a : Fin n, Matrix.vecMul h (filterMatrix t) (Sum.inr a) = 0) ∧
        (∀ q : UpperPair n, Matrix.vecMul h (filterMatrix t) (Sum.inl q) = 0) :=
    ⟨fun h0 ↦ ⟨fun a ↦ congr_fun h0 (Sum.inr a), fun q ↦ congr_fun h0 (Sum.inl q)⟩,
      fun ⟨hr, hl⟩ ↦ funext fun | Sum.inl q => hl q | Sum.inr a => hr a⟩
  rw [hsplit]
  refine and_congr ?_ ?_
  · constructor
    · intro ha; ext a; rw [← vecMul_filterMatrix_inr_eq_diag]; exact ha a
    · intro hd a; rw [vecMul_filterMatrix_inr_eq_diag]; exact congr_fun hd a
  · rw [← symm_zmod2_comm_iff_upperPair (isSymm_laplacianSymm h) (isSymm_zeroDiagSymm t)]
    exact forall_congr' fun q ↦ by rw [vecMul_filterMatrix_inl_eq_anticomm]

/-- The number of pairs `(t, h)` satisfying `Matrix.vecMul h (filterMatrix t) = 0` is at most the
number `commutingSymmPairsCount n` of commuting pairs of `n × n` symmetric matrices over `𝔽₂`. -/
theorem card_leftNullPairs_le_commutingSymmPairsCount (n : ℕ) :
    (Finset.univ.filter
      fun th : (UpperPair n → ZMod 2) × (UpperPair n → ZMod 2) ↦
        Matrix.vecMul th.2 (filterMatrix th.1) = 0).card ≤
      commutingSymmPairsCount n := by
  rw [commutingSymmPairsCount_def]
  refine Finset.card_le_card_of_injOn
    (fun th ↦ (zeroDiagSymm th.1, laplacianSymm th.2)) ?_ ?_
  · intro th hth
    have h0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hth)).2
    have hcomm := (vecMul_filterMatrix_eq_zero_iff th.1 th.2).mp h0
    exact Finset.mem_coe.mpr (mem_commutingSymmPairsFinset_iff.mpr
      ⟨isSymm_zeroDiagSymm th.1, isSymm_laplacianSymm th.2, hcomm.2.symm⟩)
  · intro th₁ _ th₂ _ heq
    exact Prod.ext
      (zeroDiagSymm_injective (Prod.mk.inj heq).1)
      (laplacianSymm_injective (Prod.mk.inj heq).2)

/-- The number of normal `n × n` real sign matrices is bounded above by
`2 ^ n * commutingSymmPairsCount n`. -/
theorem card_normalSignMatrixFinset_le_two_pow_mul_commutingSymmPairsCount (n : ℕ) :
    (normalSignMatrixFinset n).card ≤ 2 ^ n * commutingSymmPairsCount n :=
  (card_normalSignMatrixFinset_le_two_pow_mul_card_leftNull n).trans
    (Nat.mul_le_mul_left (2 ^ n) (card_leftNullPairs_le_commutingSymmPairsCount n))

end Papers.arxiv_2607_15294
