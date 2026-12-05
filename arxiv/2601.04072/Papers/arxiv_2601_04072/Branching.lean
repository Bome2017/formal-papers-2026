module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Gurumukhani, Daniel Kleber, Ramamohan
   Paturi, Christopher Rosin, Michael Saks, Navid Talebanfard, "The Exact Complexity of Majority
   in Depth-Three Circuits with Bottom Fan-in Three", arXiv:2601.04072,
   https://arxiv.org/abs/2601.04072. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04072.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formula Types, Potential Bounds `Φ_i(s, t)`, and Branching Reduction Framework

This module defines the six monotone 3-CNF classes `Ξ_i` (`i ∈ {0, 1, 2o, 2d, 3, 4}`), the
exact piecewise rational upper-bound functions `phiBound i s t` (`UpperBounds/upperbounds.tex`),
the unified branching certificate `BranchSpec`, and computable anchor-search helpers used by both
the inductive upper-bound proof and the deterministic enumeration algorithm.

## Main definitions

- `FormulaType`, `MonotoneCNF.twoClauses`, `MonotoneCNF.HasType`, `MonotoneCNF.NoPairInThree`,
  `MonotoneCNF.InFamily`, `phiMax`.
- `phiCoeff`, `phiBound`, `phiRatio`: exact piecewise rational upper bounds and shift ratios.
- `Branch`, `Branch.Exclusive`, `ValidBranch`, `BranchSpec`, `UpperBoundIH`: branching step
  abstraction.
- `findFinset`, `findPair`, `MonotoneCNF.deg`, `MonotoneCNF.codeg`: computable search and degree
  primitives.

## Main results

- `phiBound_shift`, `sum_phiBound_le_of_sum_phiRatio_le`, `phiBound_mono_s`,
  `phiBound_one_clause_le`, `one_le_phiBound_zero_base`, `one_le_three_mul_phiBound`: complete
  algebraic API for `phiBound`.
- `bound_of_has_small_clause`, `numTransversals_le_of_branchSpec`: single-step inductive reduction
  from any valid `BranchSpec` to `θ_t(F) ≤ phiBound i (3t - n) t`.
- `one_le_card_add_of_mem_left`, `one_le_card_add_of_mem_right`: cardinality progress witnesses for
  branch steps.
- `MonotoneCNF.clauses_card_le_cube`: every monotone 3-CNF on `n` variables has at most
  `(n + 1) ^ 3` clauses.
-/

public section

namespace Papers.arxiv_2601_04072

open Finset MonotoneCNF

variable {α : Type*}

/-! ### Formula Types `Ξ_i` and `NoPairInThree` -/

/-- The six structural classes `i ∈ {0, 1, 2o, 2d, 3, 4}` of monotone 3-CNFs used in the
simultaneous induction of Theorem `thm:upperbounds` (`UpperBounds/upperbounds.tex:5-13`). -/
inductive FormulaType : Type
  /-- Unrestricted monotone 3-CNFs (`type 0`). -/
  | zero
  /-- Monotone 3-CNFs with at least one 2-clause (`type 1`). -/
  | one
  /-- Monotone 3-CNFs with two 2-clauses sharing one variable (`type 2o`). -/
  | twoO
  /-- Monotone 3-CNFs with two disjoint 2-clauses (`type 2d`). -/
  | twoD
  /-- Monotone 3-CNFs with three 2-clauses having no common variable (`type 3`). -/
  | three
  /-- Monotone 3-CNFs with at least four 2-clauses (`type 4`). -/
  | four
  deriving DecidableEq, Repr

/-- Well-founded rank used to break ties when promoting a formula to a stronger type at the same
number of variables (`three < {four, twoO, twoD, one} < zero`). -/
@[expose] def FormulaType.rank : FormulaType → ℕ
  | .three => 0
  | .four  => 1
  | .twoO  => 1
  | .twoD  => 1
  | .one   => 1
  | .zero  => 2

/-- Rank of `FormulaType.three`. -/
@[simp] theorem FormulaType.rank_three : FormulaType.three.rank = 0 := rfl

/-- Rank of `FormulaType.four`. -/
@[simp] theorem FormulaType.rank_four : FormulaType.four.rank = 1 := rfl

/-- Rank of `FormulaType.twoO`. -/
@[simp] theorem FormulaType.rank_twoO : FormulaType.twoO.rank = 1 := rfl

/-- Rank of `FormulaType.twoD`. -/
@[simp] theorem FormulaType.rank_twoD : FormulaType.twoD.rank = 1 := rfl

/-- Rank of `FormulaType.one`. -/
@[simp] theorem FormulaType.rank_one : FormulaType.one.rank = 1 := rfl

/-- Rank of `FormulaType.zero`. -/
@[simp] theorem FormulaType.rank_zero : FormulaType.zero.rank = 2 := rfl

namespace MonotoneCNF

/-- The set of 2-clauses of `F`. -/
def twoClauses (F : MonotoneCNF α) : Finset (Finset α) :=
  F.clauses.filter (fun C ↦ C.card = 2)

/-- Membership in `F.twoClauses`. -/
theorem mem_twoClauses {F : MonotoneCNF α} {C : Finset α} :
    C ∈ F.twoClauses ↔ C ∈ F.clauses ∧ C.card = 2 :=
  mem_filter

/-- Structural type predicate `F ∈ Ξ_i` (`UpperBounds/upperbounds.tex:5-10`). -/
def HasType [DecidableEq α] (F : MonotoneCNF α) : FormulaType → Prop
  | .zero  => True
  | .one   => 1 ≤ F.twoClauses.card
  | .twoO  => ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {a, b} ∈ F.clauses ∧ {a, c} ∈ F.clauses
  | .twoD  => ∃ a b c d : α, a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
      {a, b} ∈ F.clauses ∧ {c, d} ∈ F.clauses
  | .three => ∃ C₁ ∈ F.twoClauses, ∃ C₂ ∈ F.twoClauses, ∃ C₃ ∈ F.twoClauses,
      C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃ ∧ ∀ x : α, ¬ (x ∈ C₁ ∧ x ∈ C₂ ∧ x ∈ C₃)
  | .four  => 4 ≤ F.twoClauses.card

/-- Characterization of `HasType .zero`. -/
theorem hasType_zero [DecidableEq α] (F : MonotoneCNF α) : F.HasType .zero := by trivial

/-- Characterization of `HasType .one`. -/
theorem hasType_one_iff [DecidableEq α] {F : MonotoneCNF α} :
    F.HasType .one ↔ 1 ≤ F.twoClauses.card := by rfl

/-- Characterization of `HasType .twoO`. -/
theorem hasType_twoO_iff [DecidableEq α] {F : MonotoneCNF α} :
    F.HasType .twoO ↔
      ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {a, b} ∈ F.clauses ∧ {a, c} ∈ F.clauses := by rfl

/-- Characterization of `HasType .twoD`. -/
theorem hasType_twoD_iff [DecidableEq α] {F : MonotoneCNF α} :
    F.HasType .twoD ↔
      ∃ a b c d : α, a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
        {a, b} ∈ F.clauses ∧ {c, d} ∈ F.clauses := by rfl

/-- Characterization of `HasType .three`. -/
theorem hasType_three_iff [DecidableEq α] {F : MonotoneCNF α} :
    F.HasType .three ↔
      ∃ C₁ ∈ F.twoClauses, ∃ C₂ ∈ F.twoClauses, ∃ C₃ ∈ F.twoClauses,
        C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃ ∧ ∀ x : α, ¬ (x ∈ C₁ ∧ x ∈ C₂ ∧ x ∈ C₃) := by rfl

/-- Characterization of `HasType .four`. -/
theorem hasType_four_iff [DecidableEq α] {F : MonotoneCNF α} :
    F.HasType .four ↔ 4 ≤ F.twoClauses.card := by rfl

/-- Condition that no pair of distinct variables appears in three distinct clauses of `F`
(`UpperBounds/upperbounds.tex:11`). -/
def NoPairInThree [DecidableEq α] (F : MonotoneCNF α) : Prop :=
  ∀ u v : α, u ≠ v → (F.clauses.filter (fun C ↦ u ∈ C ∧ v ∈ C)).card ≤ 2

/-- Characterization of `NoPairInThree`. -/
theorem noPairInThree_iff [DecidableEq α] {F : MonotoneCNF α} :
    F.NoPairInThree ↔
      ∀ u v : α, u ≠ v → (F.clauses.filter (fun C ↦ u ∈ C ∧ v ∈ C)).card ≤ 2 := by rfl

/-- `NoPairInThree` is preserved by taking any subcollection of clauses. -/
theorem NoPairInThree.mono_clauses [DecidableEq α] {F G : MonotoneCNF α}
    (h : F.NoPairInThree) (hsub : G.clauses ⊆ F.clauses) : G.NoPairInThree := by
  intro u v huv
  exact (card_le_card (filter_subset_filter _ hsub)).trans (h u v huv)

/-- `NoPairInThree` is preserved by `minClauses`. -/
theorem NoPairInThree.minClauses [DecidableEq α] {F : MonotoneCNF α} (h : F.NoPairInThree) :
    F.minClauses.NoPairInThree :=
  h.mono_clauses F.minClauses_clauses_subset

/-- `NoPairInThree` is preserved by every restriction `F.restrict T₁ T₀`. -/
theorem NoPairInThree.restrict [DecidableEq α] {F : MonotoneCNF α} (h : F.NoPairInThree)
    (T₁ T₀ : Finset α) : (F.restrict T₁ T₀).NoPairInThree := by
  intro u v huv
  let S := (F.restrict T₁ T₀).clauses.filter (fun D ↦ u ∈ D ∧ v ∈ D)
  have hsub : S ⊆ (F.clauses.filter (fun C ↦ u ∈ C ∧ v ∈ C)).image (fun C ↦ C \ T₀) := by
    intro D hD
    rw [mem_filter] at hD
    obtain ⟨C, hC, -, rfl⟩ := mem_restrict_clauses.mp hD.1
    exact mem_image.mpr ⟨C, mem_filter.mpr
      ⟨hC, (mem_sdiff.mp hD.2.1).1, (mem_sdiff.mp hD.2.2).1⟩, rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (h u v huv))

/-- Membership in the family defining `Φ_i(s, t)` (`UpperBounds/upperbounds.tex:11`): types `0` and
`1` are unrestricted, while types `2o, 2d, 3, 4` require `NoPairInThree`. -/
def InFamily [DecidableEq α] (F : MonotoneCNF α) : FormulaType → Prop
  | .zero  => True
  | .one   => F.HasType .one
  | .twoO  => F.HasType .twoO ∧ F.NoPairInThree
  | .twoD  => F.HasType .twoD ∧ F.NoPairInThree
  | .three => F.HasType .three ∧ F.NoPairInThree
  | .four  => F.HasType .four ∧ F.NoPairInThree

/-- Every formula belongs to family `0`. -/
theorem inFamily_zero [DecidableEq α] (F : MonotoneCNF α) : F.InFamily .zero := by trivial

/-- Characterization of `InFamily .one`. -/
theorem inFamily_one_iff [DecidableEq α] {F : MonotoneCNF α} :
    F.InFamily .one ↔ F.HasType .one := by rfl

/-- Characterization of `InFamily .twoO`. -/
theorem inFamily_twoO_iff [DecidableEq α] {F : MonotoneCNF α} :
    F.InFamily .twoO ↔ F.HasType .twoO ∧ F.NoPairInThree := by rfl

/-- Characterization of `InFamily .twoD`. -/
theorem inFamily_twoD_iff [DecidableEq α] {F : MonotoneCNF α} :
    F.InFamily .twoD ↔ F.HasType .twoD ∧ F.NoPairInThree := by rfl

/-- Characterization of `InFamily .three`. -/
theorem inFamily_three_iff [DecidableEq α] {F : MonotoneCNF α} :
    F.InFamily .three ↔ F.HasType .three ∧ F.NoPairInThree := by rfl

/-- Characterization of `InFamily .four`. -/
theorem inFamily_four_iff [DecidableEq α] {F : MonotoneCNF α} :
    F.InFamily .four ↔ F.HasType .four ∧ F.NoPairInThree := by rfl

/-- `HasType` is preserved by `minClauses` whenever `F` has no clauses of size at most `1`. -/
theorem HasType.minClauses [DecidableEq α] {F : MonotoneCNF α} {i : FormulaType}
    (hge2 : ∀ C ∈ F.clauses, 2 ≤ C.card) (hi : F.HasType i) : F.minClauses.HasType i := by
  have h2eq : F.minClauses.twoClauses = F.twoClauses := by
    ext C
    simp only [twoClauses, mem_filter]
    constructor
    · rintro ⟨hC, h2⟩; exact ⟨F.minClauses_clauses_subset hC, h2⟩
    · rintro ⟨hC, h2⟩; exact ⟨mem_minClauses_of_card_two hge2 hC h2, h2⟩
  cases i with
  | zero => trivial
  | one => simpa [HasType, h2eq] using hi
  | twoO =>
    obtain ⟨a, b, c, hab, hac, hbc, h1, h2⟩ := hi
    exact ⟨a, b, c, hab, hac, hbc,
      mem_minClauses_of_card_two hge2 h1 (card_pair hab),
      mem_minClauses_of_card_two hge2 h2 (card_pair hac)⟩
  | twoD =>
    obtain ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, h1, h2⟩ := hi
    exact ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd,
      mem_minClauses_of_card_two hge2 h1 (card_pair hab),
      mem_minClauses_of_card_two hge2 h2 (card_pair hcd)⟩
  | three => simpa [HasType, h2eq] using hi
  | four => simpa [HasType, h2eq] using hi

/-- `InFamily` is preserved by `minClauses` whenever `F` has no clauses of size at most `1`. -/
theorem InFamily.minClauses [DecidableEq α] {F : MonotoneCNF α} {i : FormulaType}
    (hge2 : ∀ C ∈ F.clauses, 2 ≤ C.card) (hi : F.InFamily i) : F.minClauses.InFamily i := by
  cases i with
  | zero => trivial
  | one => exact HasType.minClauses (i := .one) hge2 hi
  | twoO => exact ⟨HasType.minClauses (i := .twoO) hge2 hi.1, hi.2.minClauses⟩
  | twoD => exact ⟨HasType.minClauses (i := .twoD) hge2 hi.1, hi.2.minClauses⟩
  | three => exact ⟨HasType.minClauses (i := .three) hge2 hi.1, hi.2.minClauses⟩
  | four => exact ⟨HasType.minClauses (i := .four) hge2 hi.1, hi.2.minClauses⟩

/-- Any two distinct 2-clauses put `F` into either `HasType .twoO` or `HasType .twoD`. -/
theorem hasType_twoO_or_twoD_of_two_twoClauses [DecidableEq α] {F : MonotoneCNF α}
    {C₁ C₂ : Finset α} (h₁ : C₁ ∈ F.twoClauses) (h₂ : C₂ ∈ F.twoClauses) (hne : C₁ ≠ C₂) :
    F.HasType .twoO ∨ F.HasType .twoD := by
  obtain ⟨h₁F, hc₁⟩ := mem_twoClauses.mp h₁
  obtain ⟨h₂F, hc₂⟩ := mem_twoClauses.mp h₂
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc₁
  obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.mp hc₂
  by_cases hac : a = c
  · subst hac
    have hbd : b ≠ d := fun h ↦ hne (by rw [h])
    exact Or.inl ⟨a, b, d, hab, hcd, hbd, h₁F, h₂F⟩
  · by_cases had : a = d
    · subst had
      have hbc : b ≠ c := fun h ↦ hne (by rw [h, pair_comm])
      rw [pair_comm c a] at h₂F
      exact Or.inl ⟨a, b, c, hab, hcd.symm, hbc, h₁F, h₂F⟩
    · by_cases hbc : b = c
      · subst hbc
        rw [pair_comm a b] at h₁F
        exact Or.inl ⟨b, a, d, hab.symm, hcd, had, h₁F, h₂F⟩
      · by_cases hbd : b = d
        · subst hbd
          rw [pair_comm a b] at h₁F
          rw [pair_comm c b] at h₂F
          exact Or.inl ⟨b, a, c, hab.symm, hcd.symm, hac, h₁F, h₂F⟩
        · exact Or.inr ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, h₁F, h₂F⟩

/-- Number of clauses in `F` containing variable `x`. -/
def deg [DecidableEq α] (F : MonotoneCNF α) (x : α) : ℕ :=
  (F.clauses.filter (fun C ↦ x ∈ C)).card

/-- Explicit cardinality formula for `MonotoneCNF.deg`. -/
theorem deg_eq [DecidableEq α] (F : MonotoneCNF α) (x : α) :
    F.deg x = (F.clauses.filter (fun C ↦ x ∈ C)).card := by rfl

/-- Number of clauses in `F` containing both `x` and `y`. -/
def codeg [DecidableEq α] (F : MonotoneCNF α) (x y : α) : ℕ :=
  (F.clauses.filter (fun C ↦ x ∈ C ∧ y ∈ C)).card

/-- Explicit cardinality formula for `MonotoneCNF.codeg`. -/
theorem codeg_eq [DecidableEq α] (F : MonotoneCNF α) (x y : α) :
    F.codeg x y = (F.clauses.filter (fun C ↦ x ∈ C ∧ y ∈ C)).card := by rfl

/-- Every monotone 3-CNF on `n` variables has at most `(n + 1) ^ 3` clauses. -/
theorem clauses_card_le_cube {F : MonotoneCNF α} (hk : F.IsKCNF 3) :
    F.clauses.card ≤ (F.vars.card + 1) ^ 3 := by
  classical
  have hsub : F.clauses ⊆
      F.vars.powersetCard 0 ∪ F.vars.powersetCard 1 ∪
      F.vars.powersetCard 2 ∪ F.vars.powersetCard 3 := by
    intro C hC
    have hcv := F.clauses_subset C hC
    have hle := hk.card_le hC
    have hc : C.card = 0 ∨ C.card = 1 ∨ C.card = 2 ∨ C.card = 3 := by omega
    simp only [mem_union, mem_powersetCard]
    rcases hc with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨hcv, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hcv, h⟩))
    · exact Or.inl (Or.inr ⟨hcv, h⟩)
    · exact Or.inr ⟨hcv, h⟩
  have hle1 := card_le_card hsub
  have hle2 : (F.vars.powersetCard 0 ∪ F.vars.powersetCard 1 ∪
      F.vars.powersetCard 2 ∪ F.vars.powersetCard 3).card ≤
      F.vars.card.choose 0 + F.vars.card.choose 1 +
      F.vars.card.choose 2 + F.vars.card.choose 3 := by
    calc _ ≤ (F.vars.powersetCard 0 ∪ F.vars.powersetCard 1 ∪ F.vars.powersetCard 2).card +
            (F.vars.powersetCard 3).card := card_union_le _ _
      _ ≤ (F.vars.powersetCard 0 ∪ F.vars.powersetCard 1).card +
            (F.vars.powersetCard 2).card + (F.vars.powersetCard 3).card :=
          Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ (F.vars.powersetCard 0).card + (F.vars.powersetCard 1).card +
            (F.vars.powersetCard 2).card + (F.vars.powersetCard 3).card :=
          Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
      _ = _ := by simp [card_powersetCard]
  have hch : ∀ m : ℕ, m.choose 0 + m.choose 1 + m.choose 2 + m.choose 3 ≤ (m + 1) ^ 3 := by
    intro m
    have h2 : m.choose 2 ≤ m ^ 2 := by
      rw [Nat.choose_two_right]
      have hmul : m * (m - 1) ≤ m ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_left m (Nat.sub_le m 1)
      exact (Nat.div_le_self _ _).trans hmul
    have h3 : m.choose 3 ≤ m ^ 3 := by
      have hfac := Nat.descFactorial_eq_factorial_mul_choose m 3
      have hdesc := Nat.descFactorial_le_pow m 3
      have h6 : Nat.factorial 3 = 6 := rfl
      rw [h6] at hfac
      omega
    simp only [Nat.choose_zero_right, Nat.choose_one_right]
    have hexp : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
    omega
  exact (hle1.trans hle2).trans (hch F.vars.card)

end MonotoneCNF

/-! ### `phiMax` and Potential Function `phiBound` -/

/-- `phiMax i s t` is `Φ_i(s, t)`: the maximum number of `t`-transversals over all `t`-threshold
monotone 3-CNFs in family `i` on `n = 3t - s` variables (`UpperBounds/upperbounds.tex:11`). -/
noncomputable def phiMax (i : FormulaType) (s : ℤ) (t : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ F : MonotoneCNF (Fin (3 * (t : ℤ) - s).toNat),
    F.vars = Finset.univ ∧ F.IsKCNF 3 ∧ F.IsThreshold t ∧ F.InFamily i ∧
      F.numTransversals t = m}

/-- Supremum characterization of `phiMax`. -/
theorem phiMax_eq_sSup (i : FormulaType) (s : ℤ) (t : ℕ) :
    phiMax i s t = sSup {m : ℕ | ∃ F : MonotoneCNF (Fin (3 * (t : ℤ) - s).toNat),
      F.vars = Finset.univ ∧ F.IsKCNF 3 ∧ F.IsThreshold t ∧ F.InFamily i ∧
        F.numTransversals t = m} := by
  rfl

/-- `phiMax .zero s t` equals `Θ(3t - s, t, 3)`. -/
theorem phiMax_zero_eq_maxTransversals (s : ℤ) (t : ℕ) :
    phiMax .zero s t = maxTransversals (3 * (t : ℤ) - s).toNat t 3 := by
  rw [maxTransversals_eq_sSup]
  simp [phiMax, InFamily]

/-- Rational leading coefficient of the upper bound `Φ_i(s, t)` for even (`true`) and odd
(`false`) deficit `s` (`UpperBounds/upperbounds.tex:22-167`). -/
@[expose] def phiCoeff : FormulaType → Bool → ℚ
  | .zero,  true  => 1
  | .zero,  false => 7 / 9
  | .one,   true  => 5 / 6
  | .one,   false => 2 / 3
  | .twoO,  true  => 2 / 3
  | .twoO,  false => 5 / 9
  | .twoD,  true  => 25 / 36
  | .twoD,  false => 5 / 9
  | .three, true  => 7 / 12
  | .three, false => 1 / 2
  | .four,  true  => 7 / 12
  | .four,  false => 17 / 36

/-- Leading coefficient of `Φ_0` for even `s`. -/
@[simp] theorem phiCoeff_zero_true : phiCoeff .zero true = 1 := rfl

/-- Leading coefficient of `Φ_0` for odd `s`. -/
@[simp] theorem phiCoeff_zero_false : phiCoeff .zero false = 7 / 9 := rfl

/-- Leading coefficient of `Φ_1` for even `s`. -/
@[simp] theorem phiCoeff_one_true : phiCoeff .one true = 5 / 6 := rfl

/-- Leading coefficient of `Φ_1` for odd `s`. -/
@[simp] theorem phiCoeff_one_false : phiCoeff .one false = 2 / 3 := rfl

/-- Leading coefficient of `Φ_{2o}` for even `s`. -/
@[simp] theorem phiCoeff_twoO_true : phiCoeff .twoO true = 2 / 3 := rfl

/-- Leading coefficient of `Φ_{2o}` for odd `s`. -/
@[simp] theorem phiCoeff_twoO_false : phiCoeff .twoO false = 5 / 9 := rfl

/-- Leading coefficient of `Φ_{2d}` for even `s`. -/
@[simp] theorem phiCoeff_twoD_true : phiCoeff .twoD true = 25 / 36 := rfl

/-- Leading coefficient of `Φ_{2d}` for odd `s`. -/
@[simp] theorem phiCoeff_twoD_false : phiCoeff .twoD false = 5 / 9 := rfl

/-- Leading coefficient of `Φ_3` for even `s`. -/
@[simp] theorem phiCoeff_three_true : phiCoeff .three true = 7 / 12 := rfl

/-- Leading coefficient of `Φ_3` for odd `s`. -/
@[simp] theorem phiCoeff_three_false : phiCoeff .three false = 1 / 2 := rfl

/-- Leading coefficient of `Φ_4` for even `s`. -/
@[simp] theorem phiCoeff_four_true : phiCoeff .four true = 7 / 12 := rfl

/-- Leading coefficient of `Φ_4` for odd `s`. -/
@[simp] theorem phiCoeff_four_false : phiCoeff .four false = 17 / 36 := rfl

/-- The piecewise rational upper bound function for `Φ_i(s, t)` on all `s, t : ℤ`:
`phiCoeff i (s % 2 == 0) * (2 / 3) ^ (s / 2) * 3 ^ t` (using Euclidean division `s / 2` and
remainder `s % 2` on `ℤ`). -/
@[expose] def phiBound (i : FormulaType) (s t : ℤ) : ℚ :=
  phiCoeff i (s % 2 == 0) * ((2 : ℚ) / 3) ^ (s / 2) * (3 : ℚ) ^ t

/-- Value of `phiBound` at even deficit `s`. -/
theorem phiBound_of_even (i : FormulaType) {s : ℤ} (h : s % 2 = 0) (t : ℤ) :
    phiBound i s t = phiCoeff i true * ((2 : ℚ) / 3) ^ (s / 2) * (3 : ℚ) ^ t := by
  simp [phiBound, h]

/-- Value of `phiBound` at odd deficit `s`. -/
theorem phiBound_of_odd (i : FormulaType) {s : ℤ} (h : s % 2 = 1) (t : ℤ) :
    phiBound i s t = phiCoeff i false * ((2 : ℚ) / 3) ^ (s / 2) * (3 : ℚ) ^ t := by
  have hf : (s % 2 == 0) = false := by simp [h]
  simp [phiBound, hf]

/-- Exact ratio `phiBound i' (s + ds) (t + dt) / phiBound i s t` depending only on the parity of
`s`. -/
@[expose] def phiRatio (i' i : FormulaType) (ds dt : ℤ) (isEven : Bool) : ℚ :=
  if isEven then
    (phiCoeff i' (ds % 2 == 0) / phiCoeff i true) *
      ((2 : ℚ) / 3) ^ (ds / 2) * (3 : ℚ) ^ dt
  else
    (phiCoeff i' ((ds + 1) % 2 == 0) / phiCoeff i false) *
      ((2 : ℚ) / 3) ^ ((ds + 1) / 2) * (3 : ℚ) ^ dt

/-- Value of `phiRatio` for even deficit (`isEven = true`). -/
theorem phiRatio_true (i' i : FormulaType) (ds dt : ℤ) :
    phiRatio i' i ds dt true =
      (phiCoeff i' (ds % 2 == 0) / phiCoeff i true) *
        ((2 : ℚ) / 3) ^ (ds / 2) * (3 : ℚ) ^ dt := rfl

/-- Value of `phiRatio` for odd deficit (`isEven = false`). -/
theorem phiRatio_false (i' i : FormulaType) (ds dt : ℤ) :
    phiRatio i' i ds dt false =
      (phiCoeff i' ((ds + 1) % 2 == 0) / phiCoeff i false) *
        ((2 : ℚ) / 3) ^ ((ds + 1) / 2) * (3 : ℚ) ^ dt := rfl

/-- Every `phiCoeff` is strictly positive. -/
theorem phiCoeff_pos (i : FormulaType) (b : Bool) : 0 < phiCoeff i b := by
  cases i <;> cases b <;> norm_num [phiCoeff]

/-- `phiBound i s t` is strictly positive for all `i`, `s`, `t`. -/
theorem phiBound_pos (i : FormulaType) (s t : ℤ) : 0 < phiBound i s t := by
  unfold phiBound
  have hc := phiCoeff_pos i (s % 2 == 0)
  have h1 : (0 : ℚ) < ((2 : ℚ) / 3) ^ (s / 2) := zpow_pos (by norm_num) _
  have h2 : (0 : ℚ) < (3 : ℚ) ^ t := zpow_pos (by norm_num) _
  positivity

/-- Exact shift identity: `phiBound i' (s + ds) (t + dt) = phiRatio i' i ds dt (s % 2 == 0) *
phiBound i s t`. -/
theorem phiBound_shift (i' i : FormulaType) (s t ds dt : ℤ) :
    phiBound i' (s + ds) (t + dt) =
      phiRatio i' i ds dt (s % 2 == 0) * phiBound i s t := by
  have hmod : s % 2 = 0 ∨ s % 2 = 1 := by omega
  have h23 : ((2 : ℚ) / 3) ≠ 0 := by norm_num
  have h3 : (3 : ℚ) ≠ 0 := by norm_num
  rcases hmod with he | ho
  · have hadd_div : (s + ds) / 2 = s / 2 + ds / 2 := by omega
    have hadd_mod : (s + ds) % 2 = ds % 2 := by omega
    simp only [phiBound, phiRatio, he, beq_self_eq_true, ↓reduceIte, hadd_div, hadd_mod,
      zpow_add₀ h23, zpow_add₀ h3]
    have hci : phiCoeff i true ≠ 0 := (phiCoeff_pos i true).ne'
    field_simp [hci]
  · have hadd_div : (s + ds) / 2 = s / 2 + (ds + 1) / 2 := by omega
    have hadd_mod : (s + ds) % 2 = (ds + 1) % 2 := by omega
    have hne : ((1 : ℤ) == 0) = false := rfl
    simp only [phiBound, phiRatio, ho, hne, Bool.false_eq_true, ↓reduceIte, hadd_div, hadd_mod,
      zpow_add₀ h23, zpow_add₀ h3]
    have hci : phiCoeff i false ≠ 0 := (phiCoeff_pos i false).ne'
    field_simp [hci]

/-- Stepwise monotonicity of `phiBound` in `s`: increasing `s` by `1` does not increase
`phiBound`. -/
theorem phiBound_succ_s_le (i : FormulaType) (s t : ℤ) :
    phiBound i (s + 1) t ≤ phiBound i s t := by
  have hs := phiBound_shift i i s t 1 0
  rw [add_zero] at hs
  rw [hs]
  have hpos := (phiBound_pos i s t).le
  have hr : phiRatio i i 1 0 (s % 2 == 0) ≤ 1 := by
    cases (s % 2 == 0) <;> cases i <;> norm_num [phiRatio, phiCoeff]
  nlinarith

/-- Monotonicity of `phiBound` in `s`: larger deficit `s` yields a smaller upper bound. -/
theorem phiBound_mono_s (i : FormulaType) {s₁ s₂ : ℤ} (h : s₁ ≤ s₂) (t : ℤ) :
    phiBound i s₂ t ≤ phiBound i s₁ t := by
  have hnn : 0 ≤ s₂ - s₁ := sub_nonneg.mpr h
  lift (s₂ - s₁) to ℕ using hnn with d hd
  have heq : s₂ = s₁ + (d : ℤ) := by omega
  rw [heq]
  clear hd heq h s₂
  induction d with
  | zero => simp
  | succ d ih =>
    push_cast
    rw [← add_assoc]
    exact (phiBound_succ_s_le i (s₁ + d) t).trans ih

/-- Type hierarchy: `phiBound .four ≤ phiBound .three`. -/
theorem phiBound_four_le_three (s t : ℤ) : phiBound .four s t ≤ phiBound .three s t := by
  unfold phiBound
  have h1 : (0 : ℚ) ≤ ((2 : ℚ) / 3) ^ (s / 2) := (zpow_pos (by norm_num) _).le
  have h2 : (0 : ℚ) ≤ (3 : ℚ) ^ t := (zpow_pos (by norm_num) _).le
  have hc : phiCoeff .four (s % 2 == 0) ≤ phiCoeff .three (s % 2 == 0) := by
    cases (s % 2 == 0) <;> norm_num [phiCoeff]
  gcongr

/-- For even `s`, `phiBound .four s t = phiBound .three s t`. -/
theorem phiBound_four_eq_three_of_even {s : ℤ} (he : s % 2 = 0) (t : ℤ) :
    phiBound .four s t = phiBound .three s t := by
  simp [phiBound, he, phiCoeff]

/-- `phiBound .three ≤ phiBound .twoO`. -/
theorem phiBound_three_le_twoO (s t : ℤ) : phiBound .three s t ≤ phiBound .twoO s t := by
  unfold phiBound
  have h1 : (0 : ℚ) ≤ ((2 : ℚ) / 3) ^ (s / 2) := (zpow_pos (by norm_num) _).le
  have h2 : (0 : ℚ) ≤ (3 : ℚ) ^ t := (zpow_pos (by norm_num) _).le
  have hc : phiCoeff .three (s % 2 == 0) ≤ phiCoeff .twoO (s % 2 == 0) := by
    cases (s % 2 == 0) <;> norm_num [phiCoeff]
  gcongr

/-- `phiBound .twoO ≤ phiBound .twoD`. -/
theorem phiBound_twoO_le_twoD (s t : ℤ) : phiBound .twoO s t ≤ phiBound .twoD s t := by
  unfold phiBound
  have h1 : (0 : ℚ) ≤ ((2 : ℚ) / 3) ^ (s / 2) := (zpow_pos (by norm_num) _).le
  have h2 : (0 : ℚ) ≤ (3 : ℚ) ^ t := (zpow_pos (by norm_num) _).le
  have hc : phiCoeff .twoO (s % 2 == 0) ≤ phiCoeff .twoD (s % 2 == 0) := by
    cases (s % 2 == 0) <;> norm_num [phiCoeff]
  gcongr

/-- `phiBound .three ≤ phiBound .twoD`. -/
theorem phiBound_three_le_twoD (s t : ℤ) : phiBound .three s t ≤ phiBound .twoD s t :=
  (phiBound_three_le_twoO s t).trans (phiBound_twoO_le_twoD s t)

/-- `phiBound .twoD ≤ phiBound .one`. -/
theorem phiBound_twoD_le_one (s t : ℤ) : phiBound .twoD s t ≤ phiBound .one s t := by
  unfold phiBound
  have h1 : (0 : ℚ) ≤ ((2 : ℚ) / 3) ^ (s / 2) := (zpow_pos (by norm_num) _).le
  have h2 : (0 : ℚ) ≤ (3 : ℚ) ^ t := (zpow_pos (by norm_num) _).le
  have hc : phiCoeff .twoD (s % 2 == 0) ≤ phiCoeff .one (s % 2 == 0) := by
    cases (s % 2 == 0) <;> norm_num [phiCoeff]
  gcongr

/-- `phiBound .one ≤ phiBound .zero`. -/
theorem phiBound_one_le_zero (s t : ℤ) : phiBound .one s t ≤ phiBound .zero s t := by
  unfold phiBound
  have h1 : (0 : ℚ) ≤ ((2 : ℚ) / 3) ^ (s / 2) := (zpow_pos (by norm_num) _).le
  have h2 : (0 : ℚ) ≤ (3 : ℚ) ^ t := (zpow_pos (by norm_num) _).le
  have hc : phiCoeff .one (s % 2 == 0) ≤ phiCoeff .zero (s % 2 == 0) := by
    cases (s % 2 == 0) <;> norm_num [phiCoeff]
  gcongr

/-- Every type's bound is at most `phiBound .zero`. -/
theorem phiBound_le_zero (i : FormulaType) (s t : ℤ) : phiBound i s t ≤ phiBound .zero s t := by
  cases i with
  | zero => exact le_rfl
  | one => exact phiBound_one_le_zero s t
  | twoO =>
    exact (phiBound_twoO_le_twoD s t).trans
      ((phiBound_twoD_le_one s t).trans (phiBound_one_le_zero s t))
  | twoD =>
    exact (phiBound_twoD_le_one s t).trans (phiBound_one_le_zero s t)
  | three =>
    exact (phiBound_three_le_twoD s t).trans
      ((phiBound_twoD_le_one s t).trans (phiBound_one_le_zero s t))
  | four =>
    exact (phiBound_four_le_three s t).trans
      ((phiBound_three_le_twoD s t).trans
        ((phiBound_twoD_le_one s t).trans (phiBound_one_le_zero s t)))

/-- Setting the variable of a unit clause to `1` beats every type `i ∈ {0, 1, 2o, 2d, 3, 4}`. -/
theorem phiBound_one_clause_le (i : FormulaType) (s t : ℤ) :
    phiBound .zero (s - 2) (t - 1) ≤ phiBound i s t := by
  have hs := phiBound_shift .zero i s t (-2) (-1)
  have hsub1 : s - 2 = s + (-2) := sub_eq_add_neg s 2
  have hsub2 : t - 1 = t + (-1) := sub_eq_add_neg t 1
  rw [hsub1, hsub2, hs]
  have hr : phiRatio .zero i (-2) (-1) (s % 2 == 0) ≤ 1 := by
    cases (s % 2 == 0) <;> cases i <;> norm_num [phiRatio, phiCoeff]
  have hpos := (phiBound_pos i s t).le
  nlinarith

/-- Base case `t = 0`: for any `n : ℕ`, `1 ≤ phiBound .zero (-n) 0`. -/
theorem one_le_phiBound_zero_base (n : ℕ) : (1 : ℚ) ≤ phiBound .zero (-(n : ℤ)) 0 := by
  have hle : -(n : ℤ) ≤ 0 := by omega
  have h0 : phiBound .zero 0 0 = 1 := by norm_num [phiBound, phiCoeff]
  exact h0 ▸ phiBound_mono_s .zero hle 0

/-- Uniform lower bound for all `n, t : ℕ` and all `i`: `1 ≤ 3 * phiBound i (3 * t - n) t`. -/
theorem one_le_three_mul_phiBound (i : FormulaType) (n t : ℕ) :
    (1 : ℚ) ≤ 3 * phiBound i (3 * (t : ℤ) - (n : ℤ)) (t : ℤ) := by
  have hmono : phiBound i (3 * (t : ℤ)) (t : ℤ) ≤
      phiBound i (3 * (t : ℤ) - (n : ℤ)) (t : ℤ) :=
    phiBound_mono_s i (by omega) (t : ℤ)
  have h1 : (1 : ℚ) ≤ 3 * phiBound i (3 * (t : ℤ)) (t : ℤ) := by
    unfold phiBound
    have hc : (17 : ℚ) / 36 ≤ phiCoeff i ((3 * (t : ℤ)) % 2 == 0) := by
      cases i <;> cases ((3 * (t : ℤ)) % 2 == 0) <;> norm_num [phiCoeff]
    have hpow : (1 : ℚ) ≤ ((2 : ℚ) / 3) ^ ((3 * (t : ℤ)) / 2) * (3 : ℚ) ^ (t : ℤ) := by
      have he : (3 * (t : ℤ)) / 2 = ((3 * t / 2 : ℕ) : ℤ) := by omega
      rw [he, zpow_natCast, zpow_natCast]
      have hdiv : (3 : ℚ) ^ t = (3 : ℚ) ^ (3 * t / 2) / (3 : ℚ) ^ (3 * t / 2 - t) := by
        rw [eq_div_iff (by positivity), ← pow_add]
        congr 1; omega
      have hstep : ((2 : ℚ) / 3) ^ (3 * t / 2) * (3 : ℚ) ^ t =
          (2 : ℚ) ^ (3 * t / 2) / (3 : ℚ) ^ (3 * t / 2 - t) := by
        rw [div_pow, hdiv]
        field_simp
      rw [hstep, one_le_div (by positivity)]
      have hnat : 3 ^ (3 * t / 2 - t) ≤ 2 ^ (3 * t / 2) := by
        have hk : 3 * t / 2 - t ≤ t / 2 := by omega
        have hm : 3 * (t / 2) ≤ 3 * t / 2 := by omega
        calc 3 ^ (3 * t / 2 - t)
            ≤ 3 ^ (t / 2) := Nat.pow_le_pow_right (by omega) hk
          _ ≤ 8 ^ (t / 2) := Nat.pow_le_pow_left (by omega) _
          _ = (2 ^ 3) ^ (t / 2) := rfl
          _ = 2 ^ (3 * (t / 2)) := by rw [← pow_mul]
          _ ≤ 2 ^ (3 * t / 2) := Nat.pow_le_pow_right (by omega) hm
      exact_mod_cast hnat
    have hpos : (0 : ℚ) ≤ ((2 : ℚ) / 3) ^ ((3 * (t : ℤ)) / 2) * (3 : ℚ) ^ (t : ℤ) := by
      positivity
    rw [mul_assoc]
    nlinarith
  linarith

/-- `phiRatio` with child type `.twoO` is at most `phiRatio` with child type `.twoD`. -/
theorem phiRatio_twoO_le_twoD (i : FormulaType) (ds dt : ℤ) (isEven : Bool) :
    phiRatio .twoO i ds dt isEven ≤ phiRatio .twoD i ds dt isEven := by
  unfold phiRatio
  have h1 : (0 : ℚ) ≤ ((2 : ℚ) / 3) ^ (ds / 2) := (zpow_pos (by norm_num) _).le
  have h2 : (0 : ℚ) ≤ ((2 : ℚ) / 3) ^ ((ds + 1) / 2) := (zpow_pos (by norm_num) _).le
  have h3 : (0 : ℚ) ≤ (3 : ℚ) ^ dt := (zpow_pos (by norm_num) _).le
  have hci : (0 : ℚ) < phiCoeff i isEven := phiCoeff_pos i isEven
  cases isEven <;> simp only [↓reduceIte, Bool.false_eq_true]
  · have hc : phiCoeff .twoO ((ds + 1) % 2 == 0) ≤ phiCoeff .twoD ((ds + 1) % 2 == 0) := by
      cases ((ds + 1) % 2 == 0) <;> norm_num [phiCoeff]
    gcongr
  · have hc : phiCoeff .twoO (ds % 2 == 0) ≤ phiCoeff .twoD (ds % 2 == 0) := by
      cases (ds % 2 == 0) <;> norm_num [phiCoeff]
    gcongr

/-- Generic potential-sum inequality for a list of shifted bounds. -/
theorem sum_phiBound_le_of_sum_phiRatio_le
    (shifts : List (FormulaType × ℤ × ℤ)) (i : FormulaType) (s t : ℤ)
    (h : (shifts.map fun b ↦ phiRatio b.1 i b.2.1 b.2.2 (s % 2 == 0)).sum ≤ 1) :
    (shifts.map fun b ↦ phiBound b.1 (s + b.2.1) (t + b.2.2)).sum ≤ phiBound i s t := by
  have hsum : ∀ l : List (FormulaType × ℤ × ℤ),
      (l.map fun b ↦ phiBound b.1 (s + b.2.1) (t + b.2.2)).sum =
      (l.map fun b ↦ phiRatio b.1 i b.2.1 b.2.2 (s % 2 == 0)).sum * phiBound i s t := by
    intro l
    induction l with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul]
      rw [phiBound_shift b.1 i s t b.2.1 b.2.2]
  rw [hsum shifts]
  have hpos := (phiBound_pos i s t).le
  nlinarith

/-! ### Branching Decomposition Framework -/

/-- A single branching step setting variables `pos` to `1` and `neg` to `0`, targeting a child
formula of type `childType`. -/
@[ext]
structure Branch (α : Type*) where
  /-- Variables fixed to `1` (included in the transversal). -/
  pos : Finset α
  /-- Variables fixed to `0` (excluded from the transversal). -/
  neg : Finset α
  /-- Target formula type for the restricted CNF. -/
  childType : FormulaType

/-- Projection lemma for `Branch.pos`. -/
@[simp]
theorem Branch.pos_mk (p n : Finset α) (c : FormulaType) : (Branch.mk p n c).pos = p := rfl

/-- Projection lemma for `Branch.neg`. -/
@[simp]
theorem Branch.neg_mk (p n : Finset α) (c : FormulaType) : (Branch.mk p n c).neg = n := rfl

/-- Projection lemma for `Branch.childType`. -/
@[simp]
theorem Branch.childType_mk (p n : Finset α) (c : FormulaType) :
    (Branch.mk p n c).childType = c := rfl

/-- Helper: if `x ∈ s`, then `1 ≤ s.card + t.card`. -/
theorem one_le_card_add_of_mem_left {s t : Finset α} {x : α} (hx : x ∈ s) :
    1 ≤ s.card + t.card :=
  Nat.le_add_right_of_le (card_pos.mpr ⟨x, hx⟩)

/-- Helper: if `x ∈ t`, then `1 ≤ s.card + t.card`. -/
theorem one_le_card_add_of_mem_right {s t : Finset α} {x : α} (hx : x ∈ t) :
    1 ≤ s.card + t.card :=
  Nat.le_add_left_of_le (card_pos.mpr ⟨x, hx⟩)

/-- Deficit shift `s' - s = |neg| - 2 * |pos|` induced by a branch `b`. -/
@[expose] def Branch.ds (b : Branch α) : ℤ := (b.neg.card : ℤ) - 2 * (b.pos.card : ℤ)

/-- Deficit shift on an explicit branch constructor `Branch.mk p n c`. -/
@[simp] theorem Branch.ds_mk (p n : Finset α) (c : FormulaType) :
    (Branch.mk p n c).ds = (n.card : ℤ) - 2 * (p.card : ℤ) := rfl

/-- Linear identity relating `b.ds`, `b.pos.card`, and `b.neg.card`. -/
theorem Branch.ds_add_two_pos (b : Branch α) :
    b.ds + 2 * (b.pos.card : ℤ) = (b.neg.card : ℤ) := by
  simp [Branch.ds]

/-- Threshold shift `t' - t = -|pos|` induced by a branch `b`. -/
@[expose] def Branch.dt (b : Branch α) : ℤ := -(b.pos.card : ℤ)

/-- Threshold shift on an explicit branch constructor `Branch.mk p n c`. -/
@[simp] theorem Branch.dt_mk (p n : Finset α) (c : FormulaType) :
    (Branch.mk p n c).dt = -(p.card : ℤ) := rfl

/-- Linear identity relating `b.dt` and `b.pos.card`. -/
theorem Branch.dt_add_pos (b : Branch α) : b.dt + (b.pos.card : ℤ) = 0 := by
  simp [Branch.dt]

/-- If `{a, b}` is a clause of `F`, both `a` and `b` belong to `F.vars`. -/
theorem MonotoneCNF.pair_mem_vars [DecidableEq α] {F : MonotoneCNF α} {a b : α}
    (hC : {a, b} ∈ F.clauses) : a ∈ F.vars ∧ b ∈ F.vars :=
  ⟨F.clauses_subset _ hC (by simp), F.clauses_subset _ hC (by simp)⟩

/-- If `γ` is a transversal of `F`, `{a, b} ∈ F.clauses`, and `a ∉ γ`, then `b ∈ γ`. -/
theorem MonotoneCNF.IsTransversal.mem_other_of_pair [DecidableEq α] {F : MonotoneCNF α}
    {γ : Finset α} (hTr : F.IsTransversal γ) {a b : α} (hC : {a, b} ∈ F.clauses) (ha : a ∉ γ) :
    b ∈ γ := by
  obtain ⟨x, hxγ, hxC⟩ := hTr.hits hC
  simp only [mem_insert, mem_singleton] at hxC
  rcases hxC with rfl | rfl
  · exact (ha hxγ).elim
  · exact hxγ

/-- If `γ` is a transversal of `F`, `{a, b, c} ∈ F.clauses`, and `a, b ∉ γ`, then `c ∈ γ`. -/
theorem MonotoneCNF.IsTransversal.mem_third_of_triple [DecidableEq α] {F : MonotoneCNF α}
    {γ : Finset α} (hTr : F.IsTransversal γ) {a b c : α} (hC : {a, b, c} ∈ F.clauses)
    (ha : a ∉ γ) (hb : b ∉ γ) : c ∈ γ := by
  obtain ⟨x, hxγ, hxC⟩ := hTr.hits hC
  simp only [mem_insert, mem_singleton] at hxC
  rcases hxC with rfl | rfl | rfl
  · exact (ha hxγ).elim
  · exact (hb hxγ).elim
  · exact hxγ

/-- Whether two branches are mutually exclusive (some variable is fixed to `1` in one and `0`
in the other). -/
def Branch.Exclusive [DecidableEq α] (b₁ b₂ : Branch α) : Prop :=
  (b₁.pos ∩ b₂.neg).Nonempty ∨ (b₂.pos ∩ b₁.neg).Nonempty

/-- Characterization of `Branch.Exclusive`. -/
theorem Branch.exclusive_iff [DecidableEq α] {b₁ b₂ : Branch α} :
    b₁.Exclusive b₂ ↔ (b₁.pos ∩ b₂.neg).Nonempty ∨ (b₂.pos ∩ b₁.neg).Nonempty := by rfl

/-- Constructor for `Branch.Exclusive` from a witness fixed to `1` in `b₁` and `0` in `b₂`. -/
theorem Branch.exclusive_left [DecidableEq α] {b₁ b₂ : Branch α} {x : α}
    (h1 : x ∈ b₁.pos) (h2 : x ∈ b₂.neg) : b₁.Exclusive b₂ := by
  exact Or.inl ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩

/-- Constructor for `Branch.Exclusive` from a witness fixed to `1` in `b₂` and `0` in `b₁`. -/
theorem Branch.exclusive_right [DecidableEq α] {b₁ b₂ : Branch α} {x : α}
    (h2 : x ∈ b₂.pos) (h1 : x ∈ b₁.neg) : b₁.Exclusive b₂ := by
  exact Or.inr ⟨x, mem_inter.mpr ⟨h2, h1⟩⟩

/-- Mutually exclusive branches cannot both match the same transversal `γ`. -/
theorem Branch.not_both_match_of_exclusive [DecidableEq α] {b₁ b₂ : Branch α}
    (hex : b₁.Exclusive b₂) {γ : Finset α}
    (h1 : b₁.pos ⊆ γ ∧ Disjoint b₁.neg γ) (h2 : b₂.pos ⊆ γ ∧ Disjoint b₂.neg γ) : False := by
  rcases hex with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [mem_inter] at hx
    exact Finset.disjoint_left.mp h2.2 hx.2 (h1.1 hx.1)
  · rw [mem_inter] at hx
    exact Finset.disjoint_left.mp h1.2 hx.2 (h2.1 hx.1)

/-- A branch is valid for `F` if `pos, neg ⊆ F.vars` are disjoint, remove at least one variable,
and the restricted formula either contains a clause of size `≤ 1` or belongs to `b.childType`. -/
def ValidBranch [DecidableEq α] (F : MonotoneCNF α) (b : Branch α) : Prop :=
  b.pos ⊆ F.vars ∧ b.neg ⊆ F.vars ∧ Disjoint b.pos b.neg ∧
  1 ≤ b.pos.card + b.neg.card ∧
  ((∃ C ∈ (F.restrict b.pos b.neg).clauses, C.card ≤ 1) ∨
    (F.restrict b.pos b.neg).InFamily b.childType)

/-- Characterization of `ValidBranch`. -/
theorem validBranch_iff [DecidableEq α] {F : MonotoneCNF α} {b : Branch α} :
    ValidBranch F b ↔
      b.pos ⊆ F.vars ∧ b.neg ⊆ F.vars ∧ Disjoint b.pos b.neg ∧
      1 ≤ b.pos.card + b.neg.card ∧
      ((∃ C ∈ (F.restrict b.pos b.neg).clauses, C.card ≤ 1) ∨
        (F.restrict b.pos b.neg).InFamily b.childType) := by rfl

/-- Constructor for a Type-`0` `ValidBranch` (since every restricted formula is in
`InFamily .zero`). -/
theorem validBranch_zero [DecidableEq α] {F : MonotoneCNF α} {pos neg : Finset α}
    (hpos : pos ⊆ F.vars) (hneg : neg ⊆ F.vars) (hdisj : Disjoint pos neg)
    (hprog : 1 ≤ pos.card + neg.card) :
    ValidBranch F ⟨pos, neg, .zero⟩ := by
  exact ⟨hpos, hneg, hdisj, hprog, Or.inr trivial⟩

/-- Helper to show `ValidBranch` when `b.childType = .one` from a clause `C ∈ F.clauses` disjoint
from `b.pos` with `(C \ b.neg).card ≤ 2`. -/
theorem validBranch_one_of_clause [DecidableEq α] {F : MonotoneCNF α} {pos neg : Finset α}
    (hpos : pos ⊆ F.vars) (hneg : neg ⊆ F.vars) (hdisj : Disjoint pos neg)
    (hprog : 1 ≤ pos.card + neg.card) {C : Finset α} (hC : C ∈ F.clauses)
    (hCdisj : Disjoint C pos) (hCcard : (C \ neg).card ≤ 2) :
    ValidBranch F ⟨pos, neg, .one⟩ := by
  refine ⟨hpos, hneg, hdisj, hprog, ?_⟩
  have hmem : C \ neg ∈ (F.restrict pos neg).clauses :=
    mem_restrict_clauses.mpr ⟨C, hC, hCdisj, rfl⟩
  by_cases hle1 : (C \ neg).card ≤ 1
  · exact Or.inl ⟨C \ neg, hmem, hle1⟩
  · have h2 : (C \ neg).card = 2 := by omega
    exact Or.inr (Finset.card_pos.mpr ⟨C \ neg, mem_twoClauses.mpr ⟨hmem, h2⟩⟩)

/-- Helper for `ValidBranch` with `b.childType = .twoO` from two clauses of `F` reducing to
overlapping 2-clauses `{x, y}, {x, z}` (or any clause shrinking to size `≤ 1`). -/
theorem validBranch_twoO_of_clauses [DecidableEq α] {F : MonotoneCNF α} {pos neg : Finset α}
    (hpos : pos ⊆ F.vars) (hneg : neg ⊆ F.vars) (hdisj : Disjoint pos neg)
    (hprog : 1 ≤ pos.card + neg.card) (hnp : F.NoPairInThree)
    {C₁ C₂ : Finset α} {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hC₁ : C₁ ∈ F.clauses) (hd₁ : Disjoint C₁ pos) (he₁ : C₁ \ neg = {x, y})
    (hC₂ : C₂ ∈ F.clauses) (hd₂ : Disjoint C₂ pos) (he₂ : C₂ \ neg = {x, z}) :
    ValidBranch F ⟨pos, neg, .twoO⟩ := by
  exact ⟨hpos, hneg, hdisj, hprog, Or.inr ⟨⟨x, y, z, hxy, hxz, hyz,
    mem_restrict_clauses.mpr ⟨C₁, hC₁, hd₁, he₁⟩,
    mem_restrict_clauses.mpr ⟨C₂, hC₂, hd₂, he₂⟩⟩, hnp.restrict pos neg⟩⟩

/-- Helper for `ValidBranch` with `b.childType = .twoD` from two clauses of `F` reducing to
disjoint 2-clauses `{x, y}, {u, v}`. -/
theorem validBranch_twoD_of_clauses [DecidableEq α] {F : MonotoneCNF α} {pos neg : Finset α}
    (hpos : pos ⊆ F.vars) (hneg : neg ⊆ F.vars) (hdisj : Disjoint pos neg)
    (hprog : 1 ≤ pos.card + neg.card) (hnp : F.NoPairInThree)
    {C₁ C₂ : Finset α} {x y u v : α}
    (hxy : x ≠ y) (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hC₁ : C₁ ∈ F.clauses) (hd₁ : Disjoint C₁ pos) (he₁ : C₁ \ neg = {x, y})
    (hC₂ : C₂ ∈ F.clauses) (hd₂ : Disjoint C₂ pos) (he₂ : C₂ \ neg = {u, v}) :
    ValidBranch F ⟨pos, neg, .twoD⟩ := by
  exact ⟨hpos, hneg, hdisj, hprog, Or.inr ⟨⟨x, y, u, v, hxy, huv, hxu, hxv, hyu, hyv,
    mem_restrict_clauses.mpr ⟨C₁, hC₁, hd₁, he₁⟩,
    mem_restrict_clauses.mpr ⟨C₂, hC₂, hd₂, he₂⟩⟩, hnp.restrict pos neg⟩⟩

/-- Helper for `ValidBranch` with `b.childType = .three` from three distinct 2-clauses in
`F.restrict pos neg` having no common variable. -/
theorem validBranch_three_of_clauses [DecidableEq α] {F : MonotoneCNF α} {pos neg : Finset α}
    (hpos : pos ⊆ F.vars) (hneg : neg ⊆ F.vars) (hdisj : Disjoint pos neg)
    (hprog : 1 ≤ pos.card + neg.card) (hnp : F.NoPairInThree)
    {D₁ D₂ D₃ : Finset α}
    (h₁ : D₁ ∈ (F.restrict pos neg).twoClauses)
    (h₂ : D₂ ∈ (F.restrict pos neg).twoClauses)
    (h₃ : D₃ ∈ (F.restrict pos neg).twoClauses)
    (h12 : D₁ ≠ D₂) (h13 : D₁ ≠ D₃) (h23 : D₂ ≠ D₃)
    (hno : ∀ w : α, ¬ (w ∈ D₁ ∧ w ∈ D₂ ∧ w ∈ D₃)) :
    ValidBranch F ⟨pos, neg, .three⟩ := by
  exact ⟨hpos, hneg, hdisj, hprog, Or.inr ⟨⟨D₁, h₁, D₂, h₂, D₃, h₃, h12, h13, h23, hno⟩,
    hnp.restrict pos neg⟩⟩

/-- Helper for `ValidBranch` with `b.childType = .four` from four pairwise distinct 2-clauses in
`F.restrict pos neg`. -/
theorem validBranch_four_of_clauses [DecidableEq α] {F : MonotoneCNF α} {pos neg : Finset α}
    (hpos : pos ⊆ F.vars) (hneg : neg ⊆ F.vars) (hdisj : Disjoint pos neg)
    (hprog : 1 ≤ pos.card + neg.card) (hnp : F.NoPairInThree)
    {D₁ D₂ D₃ D₄ : Finset α}
    (h₁ : D₁ ∈ (F.restrict pos neg).twoClauses)
    (h₂ : D₂ ∈ (F.restrict pos neg).twoClauses)
    (h₃ : D₃ ∈ (F.restrict pos neg).twoClauses)
    (h₄ : D₄ ∈ (F.restrict pos neg).twoClauses)
    (h12 : D₁ ≠ D₂) (h13 : D₁ ≠ D₃) (h14 : D₁ ≠ D₄)
    (h23 : D₂ ≠ D₃) (h24 : D₂ ≠ D₄) (h34 : D₃ ≠ D₄) :
    ValidBranch F ⟨pos, neg, .four⟩ := by
  refine ⟨hpos, hneg, hdisj, hprog, Or.inr ⟨?_, hnp.restrict pos neg⟩⟩
  have hsub : ({D₁, D₂, D₃, D₄} : Finset (Finset α)) ⊆ (F.restrict pos neg).twoClauses := by
    intro D hD
    simp only [mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({D₁, D₂, D₃, D₄} : Finset (Finset α)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [h34]
    · simp [h23, h24]
    · simp [h12, h13, h14]
  rw [hasType_four_iff]
  exact hcard ▸ card_le_card hsub

/-- Complete soundness certificate for a list of branches `bs` on a `t`-threshold monotone 3-CNF
`F` in family `i`. -/
structure BranchSpec [DecidableEq α] (F : MonotoneCNF α) (i : FormulaType) (t : ℕ)
    (bs : List (Branch α)) : Prop where
  /-- Every branch is valid and decreases the variable count. -/
  valid : ∀ b ∈ bs, ValidBranch F b
  /-- Every `t`-transversal of `F` matches at least one branch. -/
  covers : ∀ γ ∈ F.transversals t, ∃ b ∈ bs, b.pos ⊆ γ ∧ Disjoint b.neg γ
  /-- Distinct branches in `bs` are pairwise mutually exclusive. -/
  exclusive : bs.Pairwise Branch.Exclusive
  /-- The branching ratios sum to at most `1` for the parity of `s = 3t - n`. -/
  ratio_le :
    (bs.map fun b ↦
      phiRatio b.childType i b.ds b.dt ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0)).sum ≤ 1

/-- Inductive hypothesis predicate on a fixed ambient type `α`: every `t'`-threshold monotone 3-CNF
on fewer than `n` variables in family `j` has at most `phiBound j (3 * t' - m) t'`
`t'`-transversals. -/
def UpperBoundIH (α : Type*) [DecidableEq α] (n : ℕ) : Prop :=
  ∀ (G : MonotoneCNF α) (j : FormulaType) (t' : ℕ),
    G.vars.card < n → G.IsKCNF 3 → G.IsThreshold t' → G.InFamily j →
    (G.numTransversals t' : ℚ) ≤ phiBound j (3 * (t' : ℤ) - (G.vars.card : ℤ)) (t' : ℤ)

/-- Any formula on `≤ n` variables containing a clause of size `≤ 1` satisfies `phiBound j` for
every type `j` under `UpperBoundIH α n`. -/
theorem bound_of_has_small_clause [DecidableEq α] {n : ℕ} (ih : UpperBoundIH α n)
    {G : MonotoneCNF α} (hcard : G.vars.card ≤ n) (hk : G.IsKCNF 3) {t' : ℕ}
    (ht : G.IsThreshold t') (j : FormulaType)
    (hsmall : ∃ C ∈ G.clauses, C.card ≤ 1) :
    (G.numTransversals t' : ℚ) ≤ phiBound j (3 * (t' : ℤ) - (G.vars.card : ℤ)) (t' : ℤ) := by
  obtain ⟨C, hC, hle1⟩ := hsmall
  have hc01 : C.card = 0 ∨ C.card = 1 := by omega
  rcases hc01 with hc0 | hc1
  · have h0 : C = ∅ := card_eq_zero.mp hc0
    rw [numTransversals_eq_zero_of_empty_mem (h0 ▸ hC) t']
    exact (phiBound_pos j _ _).le
  · obtain ⟨x, rfl⟩ := card_eq_one.mp hc1
    cases t' with
    | zero =>
      rw [numTransversals_zero_of_clauses_nonempty ⟨{x}, hC⟩]
      exact (phiBound_pos j _ _).le
    | succ t'' =>
      have hxV : x ∈ G.vars := G.clauses_subset {x} hC (mem_singleton_self x)
      have hxsub : ({x} : Finset α) ⊆ G.vars := singleton_subset_iff.mpr hxV
      have hall : G.transversals (t'' + 1) =
          (G.transversals (t'' + 1)).filter (fun γ ↦ ({x} : Finset α) ⊆ γ ∧ Disjoint ∅ γ) := by
        ext γ
        simp only [mem_filter, singleton_subset_iff, disjoint_empty_left, and_true, iff_self_and]
        intro hγ
        obtain ⟨y, hyγ, hyx⟩ := (mem_transversals.mp hγ).1.hits hC
        rwa [mem_singleton.mp hyx] at hyγ
      have hnum : G.numTransversals (t'' + 1) = (G.restrict {x} ∅).numTransversals t'' := by
        rw [numTransversals_eq_card_transversals, hall,
          card_transversals_filter_restrict hxsub (disjoint_empty_right {x}) (by simp)]
        simp
      have hvc : (G.restrict {x} ∅).vars.card = G.vars.card - 1 := by
        rw [restrict_vars, union_empty, card_sdiff_of_subset hxsub, card_singleton]
      have hvpos : 1 ≤ G.vars.card := card_pos.mpr ⟨x, hxV⟩
      have hlt : (G.restrict {x} ∅).vars.card < n := by omega
      have ht' : (G.restrict {x} ∅).IsThreshold t'' := by
        have h := restrict_isThreshold ht (T₁ := {x}) (T₀ := ∅) hxsub
        simpa using h
      have hbound := ih (G.restrict {x} ∅) .zero t'' hlt (restrict_isKCNF hk {x} ∅) ht' trivial
      rw [hnum]
      refine hbound.trans ?_
      have heq1 : 3 * (t'' : ℤ) - ((G.restrict {x} ∅).vars.card : ℤ) =
          (3 * ((t'' + 1 : ℕ) : ℤ) - (G.vars.card : ℤ)) - 2 := by
        rw [hvc]; omega
      have heq2 : (t'' : ℤ) = ((t'' + 1 : ℕ) : ℤ) - 1 := by omega
      rw [heq1, heq2]
      exact phiBound_one_clause_le j _ _

/-- Bound for a single valid branch under `UpperBoundIH α F.vars.card`. -/
theorem branch_filter_le_phiBound [DecidableEq α] {F : MonotoneCNF α}
    (ih : UpperBoundIH α F.vars.card) (hk : F.IsKCNF 3) {t : ℕ} (ht : F.IsThreshold t)
    {b : Branch α} (hb : ValidBranch F b) :
    (((F.transversals t).filter (fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ)).card : ℚ) ≤
      phiBound b.childType
        ((3 * (t : ℤ) - (F.vars.card : ℤ)) + b.ds) ((t : ℤ) + b.dt) := by
  obtain ⟨hposV, hnegV, hdisj, hprog, hsmall_or_fam⟩ := hb
  by_cases hle : b.pos.card ≤ t
  · rw [card_transversals_filter_restrict hposV hdisj hle]
    have hsub : b.pos ∪ b.neg ⊆ F.vars := union_subset hposV hnegV
    have hcardle : b.pos.card + b.neg.card ≤ F.vars.card := by
      rw [← card_union_of_disjoint hdisj]; exact card_le_card hsub
    have hvc : (F.restrict b.pos b.neg).vars.card = F.vars.card - (b.pos.card + b.neg.card) := by
      rw [restrict_vars, card_sdiff_of_subset hsub, card_union_of_disjoint hdisj]
    have hlt : (F.restrict b.pos b.neg).vars.card < F.vars.card := by omega
    have hk' := restrict_isKCNF hk b.pos b.neg
    have ht' := restrict_isThreshold ht (T₀ := b.neg) hposV
    have hchild : ((F.restrict b.pos b.neg).numTransversals (t - b.pos.card) : ℚ) ≤
        phiBound b.childType
          (3 * ((t - b.pos.card : ℕ) : ℤ) - ((F.restrict b.pos b.neg).vars.card : ℤ))
          ((t - b.pos.card : ℕ) : ℤ) := by
      rcases hsmall_or_fam with hsmall | hfam
      · exact bound_of_has_small_clause ih hlt.le hk' ht' b.childType hsmall
      · exact ih (F.restrict b.pos b.neg) b.childType (t - b.pos.card) hlt hk' ht' hfam
    have heqs : 3 * ((t - b.pos.card : ℕ) : ℤ) - ((F.restrict b.pos b.neg).vars.card : ℤ) =
        (3 * (t : ℤ) - (F.vars.card : ℤ)) + b.ds := by
      rw [hvc, Branch.ds]; omega
    have heqt : ((t - b.pos.card : ℕ) : ℤ) = (t : ℤ) + b.dt := by
      rw [Branch.dt]; omega
    rwa [heqs, heqt] at hchild
  · push Not at hle
    rw [card_transversals_filter_eq_zero_of_lt F hle]
    exact (phiBound_pos _ _ _).le

/-- Master branching reduction: a `BranchSpec F i t bs` together with `UpperBoundIH α F.vars.card`
implies `θ_t(F) ≤ phiBound i (3 * t - n) t`. -/
theorem numTransversals_le_of_branchSpec [DecidableEq α] {F : MonotoneCNF α}
    {i : FormulaType} {t : ℕ} {bs : List (Branch α)}
    (ih : UpperBoundIH α F.vars.card) (hk : F.IsKCNF 3) (ht : F.IsThreshold t)
    (hspec : BranchSpec F i t bs) :
    (F.numTransversals t : ℚ) ≤ phiBound i (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) := by
  have hcover : (F.numTransversals t : ℚ) ≤
      (bs.map fun b ↦
        (((F.transversals t).filter (fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ)).card : ℚ)).sum := by
    have hnat : F.numTransversals t ≤
        (bs.map fun b ↦
          ((F.transversals t).filter (fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ)).card).sum := by
      have hmem_fold : ∀ (l : List (Branch α)) {γ : Finset α},
          γ ∈ F.transversals t → (∃ b ∈ l, b.pos ⊆ γ ∧ Disjoint b.neg γ) →
          γ ∈ l.foldr (fun b acc ↦
            (F.transversals t).filter (fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ) ∪ acc) ∅ := by
        intro l γ hγ hex
        induction l with
        | nil => obtain ⟨b, hb, -⟩ := hex; simp at hb
        | cons b' bs' ihb =>
          simp only [List.foldr_cons, mem_union]
          obtain ⟨b, hb, h1, h0⟩ := hex
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact Or.inl (mem_filter.mpr ⟨hγ, h1, h0⟩)
          · exact Or.inr (ihb ⟨b, hb', h1, h0⟩)
      have hsub : F.transversals t ⊆
          bs.foldr (fun b acc ↦
            (F.transversals t).filter (fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ) ∪ acc) ∅ :=
        fun γ hγ ↦ hmem_fold bs hγ (hspec.covers γ hγ)
      have hfold : ∀ l : List (Branch α),
          (l.foldr (fun b acc ↦
            (F.transversals t).filter (fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ) ∪ acc) ∅).card ≤
          (l.map fun b ↦
            ((F.transversals t).filter (fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ)).card).sum := by
        intro l
        induction l with
        | nil => simp
        | cons b' bs' ihl =>
          simp only [List.foldr_cons, List.map_cons, List.sum_cons]
          exact (card_union_le _ _).trans (Nat.add_le_add_left ihl _)
      rw [numTransversals_eq_card_transversals]
      exact (card_le_card hsub).trans (hfold bs)
    have hcast : ∀ l : List (Branch α),
        (((l.map fun b ↦
          ((F.transversals t).filter (fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ)).card).sum : ℕ) : ℚ) =
        (l.map fun b ↦
          (((F.transversals t).filter
            (fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ)).card : ℚ)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons b' bs' ihc => simp [ihc]
    rw [← hcast bs]
    exact_mod_cast hnat
  have hterm :
      (bs.map fun b ↦
        (((F.transversals t).filter (fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ)).card : ℚ)).sum ≤
      (bs.map fun b ↦
        phiBound b.childType
          ((3 * (t : ℤ) - (F.vars.card : ℤ)) + b.ds) ((t : ℤ) + b.dt)).sum := by
    have haux : ∀ l : List (Branch α), (∀ b ∈ l, ValidBranch F b) →
        (l.map fun b ↦
          (((F.transversals t).filter (fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ)).card : ℚ)).sum ≤
        (l.map fun b ↦
          phiBound b.childType
            ((3 * (t : ℤ) - (F.vars.card : ℤ)) + b.ds) ((t : ℤ) + b.dt)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons b' bs' ihb =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := branch_filter_le_phiBound ih hk ht (hl b' List.mem_cons_self)
        have h2 := ihb (fun b hb ↦ hl b (List.mem_cons_of_mem _ hb))
        linarith
    exact haux bs hspec.valid
  have hpot :
      (bs.map fun b ↦
        phiBound b.childType
          ((3 * (t : ℤ) - (F.vars.card : ℤ)) + b.ds) ((t : ℤ) + b.dt)).sum ≤
      phiBound i (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) := by
    have hr := sum_phiBound_le_of_sum_phiRatio_le
      (bs.map fun b ↦ (b.childType, b.ds, b.dt)) i (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ)
      (by simpa [List.map_map, Function.comp_def] using hspec.ratio_le)
    simpa [List.map_map, Function.comp_def] using hr
  exact hcover.trans (hterm.trans hpot)

/-! ### Computable Anchor-Search Helpers -/

/-- Computably find the first element of `s` (in sorted order) satisfying `p`. -/
def findFinset [LinearOrder α] (s : Finset α) (p : α → Bool) : Option α :=
  (s.sort (· ≤ ·)).find? p

/-- Specification of `findFinset` returning `some x`. -/
theorem findFinset_eq_some [LinearOrder α] {s : Finset α} {p : α → Bool} {x : α}
    (h : findFinset s p = some x) : x ∈ s ∧ p x = true := by
  unfold findFinset at h
  exact ⟨(mem_sort (· ≤ ·)).mp (List.mem_of_find?_eq_some h), List.find?_some h⟩

/-- Specification of `findFinset` returning `none`. -/
theorem findFinset_eq_none [LinearOrder α] {s : Finset α} {p : α → Bool}
    (h : findFinset s p = none) {x : α} (hx : x ∈ s) : p x = false := by
  unfold findFinset at h
  exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp h x ((mem_sort (· ≤ ·)).mpr hx))

/-- Computably find an ordered pair `(a, b) ∈ s × s` satisfying `p a b`. -/
def findPair [LinearOrder α] (s : Finset α) (p : α → α → Bool) : Option (α × α) :=
  match findFinset s (fun a ↦ (findFinset s (fun b ↦ p a b)).isSome) with
  | none => none
  | some a =>
    match findFinset s (fun b ↦ p a b) with
    | none => none
    | some b => some (a, b)

/-- Specification of `findPair` returning `some (a, b)`. -/
theorem findPair_eq_some [LinearOrder α] {s : Finset α} {p : α → α → Bool} {a b : α}
    (h : findPair s p = some (a, b)) : a ∈ s ∧ b ∈ s ∧ p a b = true := by
  unfold findPair at h
  cases h1 : findFinset s (fun a ↦ (findFinset s (fun b ↦ p a b)).isSome) with
  | none => simp [h1] at h
  | some a' =>
    simp only [h1] at h
    cases h2 : findFinset s (fun b ↦ p a' b) with
    | none => simp [h2] at h
    | some b' =>
      simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨(findFinset_eq_some h1).1, (findFinset_eq_some h2).1, (findFinset_eq_some h2).2⟩

/-- Specification of `findPair` returning `none`. -/
theorem findPair_eq_none [LinearOrder α] {s : Finset α} {p : α → α → Bool}
    (h : findPair s p = none) {a b : α} (ha : a ∈ s) (hb : b ∈ s) : p a b = false := by
  unfold findPair at h
  cases h1 : findFinset s (fun a ↦ (findFinset s (fun b ↦ p a b)).isSome) with
  | none =>
    have hfa := findFinset_eq_none h1 ha
    cases h2 : findFinset s (fun b ↦ p a b) with
    | none => exact findFinset_eq_none h2 hb
    | some b' => simp [h2] at hfa
  | some a' =>
    have hfa := (findFinset_eq_some h1).2
    simp only [h1] at h
    cases h2 : findFinset s (fun b ↦ p a' b) with
    | none => simp [h2] at hfa
    | some b' => simp [h2] at h

/-- A monotone CNF is a clutter (antichain) if no clause is a proper subset of another clause. -/
def MonotoneCNF.IsClutter (F : MonotoneCNF α) : Prop :=
  ∀ C₁ ∈ F.clauses, ∀ C₂ ∈ F.clauses, C₁ ⊆ C₂ → C₁ = C₂

/-- Characterization of `IsClutter`. -/
theorem MonotoneCNF.isClutter_iff {F : MonotoneCNF α} :
    F.IsClutter ↔ ∀ C₁ ∈ F.clauses, ∀ C₂ ∈ F.clauses, C₁ ⊆ C₂ → C₁ = C₂ := by rfl

/-- `F.minClauses` is always a clutter. -/
theorem MonotoneCNF.minClauses_isClutter [DecidableEq α] (F : MonotoneCNF α) :
    F.minClauses.IsClutter := by
  intro C₁ hC₁ C₂ hC₂ hsub
  have hmem2 := F.minClauses_clauses_subset hC₂
  have hmem1 := F.minClauses_clauses_subset hC₁
  exact (mem_minClauses.mp hC₂).2 C₁ hmem1 hsub

/-- A cleaned monotone 3-CNF has clauses of size `2` or `3` and is inclusion-minimal
(`IsClutter`). -/
def MonotoneCNF.IsClean3 (F : MonotoneCNF α) : Prop :=
  F.IsKCNF 3 ∧ (∀ C ∈ F.clauses, 2 ≤ C.card) ∧ F.IsClutter

/-- Characterization of `IsClean3`. -/
theorem MonotoneCNF.isClean3_iff {F : MonotoneCNF α} :
    F.IsClean3 ↔ F.IsKCNF 3 ∧ (∀ C ∈ F.clauses, 2 ≤ C.card) ∧ F.IsClutter := by rfl

/-- If `F` is a monotone 3-CNF with no clauses of size `≤ 1`, then `F.minClauses` satisfies
`IsClean3`. -/
theorem MonotoneCNF.minClauses_isClean3 [DecidableEq α] {F : MonotoneCNF α}
    (hk : F.IsKCNF 3) (hge2 : ∀ C ∈ F.clauses, 2 ≤ C.card) : F.minClauses.IsClean3 :=
  ⟨minClauses_isKCNF hk, fun C hC ↦ hge2 C (F.minClauses_clauses_subset hC), F.minClauses_isClutter⟩

/-- Action chosen by a type-specific branching selector: either promote `F` to a stronger
`FormulaType` with strictly smaller `rank`, or split via a list of branches. -/
inductive BranchAction (α : Type*) : Type _
  /-- Promote `F` to a stronger type `j` without removing variables. -/
  | promote (j : FormulaType)
  /-- Split `F` along a list of mutually exclusive branches. -/
  | branch (bs : List (Branch α))

/-- Soundness certificate for a `BranchAction` on `(F, i, t)`. -/
def BranchActionSpec [DecidableEq α] (F : MonotoneCNF α) (i : FormulaType) (t : ℕ) :
    BranchAction α → Prop
  | .promote j =>
      j.rank < i.rank ∧ F.InFamily j ∧
        phiBound j (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) ≤
          phiBound i (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ)
  | .branch bs => BranchSpec F i t bs

/-- Characterization of `BranchActionSpec` for `.promote`. -/
theorem branchActionSpec_promote_iff [DecidableEq α] {F : MonotoneCNF α} {i j : FormulaType}
    {t : ℕ} :
    BranchActionSpec F i t (.promote j) ↔
      j.rank < i.rank ∧ F.InFamily j ∧
        phiBound j (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) ≤
          phiBound i (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) := by rfl

/-- Characterization of `BranchActionSpec` for `.branch`. -/
theorem branchActionSpec_branch_iff [DecidableEq α] {F : MonotoneCNF α} {i : FormulaType}
    {t : ℕ} {bs : List (Branch α)} :
    BranchActionSpec F i t (.branch bs) ↔ BranchSpec F i t bs := by rfl

/-- Computably find an ordered triple `(a, b, c) ∈ s^3` satisfying `p a b c`. -/
def findTriple [LinearOrder α] (s : Finset α) (p : α → α → α → Bool) : Option (α × α × α) :=
  match findFinset s (fun a ↦ (findPair s (fun b c ↦ p a b c)).isSome) with
  | none => none
  | some a =>
    match findPair s (fun b c ↦ p a b c) with
    | none => none
    | some (b, c) => some (a, b, c)

/-- Specification of `findTriple` returning `some (a, b, c)`. -/
theorem findTriple_eq_some [LinearOrder α] {s : Finset α} {p : α → α → α → Bool} {a b c : α}
    (h : findTriple s p = some (a, b, c)) : a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ p a b c = true := by
  unfold findTriple at h
  cases h1 : findFinset s (fun a ↦ (findPair s (fun b c ↦ p a b c)).isSome) with
  | none => simp [h1] at h
  | some a' =>
    simp only [h1] at h
    cases h2 : findPair s (fun b c ↦ p a' b c) with
    | none => simp [h2] at h
    | some bc =>
      obtain ⟨b', c'⟩ := bc
      simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have h1s := findFinset_eq_some h1
      have h2s := findPair_eq_some h2
      exact ⟨h1s.1, h2s.1, h2s.2.1, h2s.2.2⟩

/-- Specification of `findTriple` returning `none`. -/
theorem findTriple_eq_none [LinearOrder α] {s : Finset α} {p : α → α → α → Bool}
    (h : findTriple s p = none) {a b c : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    p a b c = false := by
  unfold findTriple at h
  cases h1 : findFinset s (fun a ↦ (findPair s (fun b c ↦ p a b c)).isSome) with
  | none =>
    have hfa := findFinset_eq_none h1 ha
    cases h2 : findPair s (fun b c ↦ p a b c) with
    | none => exact findPair_eq_none h2 hb hc
    | some bc => simp [h2] at hfa
  | some a' =>
    have hfa := (findFinset_eq_some h1).2
    simp only [h1] at h
    cases h2 : findPair s (fun b c ↦ p a' b c) with
    | none => simp [h2] at hfa
    | some bc => simp [h2] at h

/-- Computably extract the unique element of a singleton `Finset`. -/
def oneElem [LinearOrder α] (s : Finset α) : Option α :=
  match s.sort (· ≤ ·) with
  | [a] => some a
  | _ => none

/-- Specification of `oneElem` on a finset of cardinality `1`. -/
theorem oneElem_of_card_one [LinearOrder α] {s : Finset α} (h : s.card = 1) :
    ∃ a : α, oneElem s = some a ∧ s = {a} := by
  obtain ⟨a, rfl⟩ := card_eq_one.mp h
  refine ⟨a, ?_, rfl⟩
  simp [oneElem]

/-- Specification of `oneElem` returning `some a`. -/
theorem oneElem_eq_some [LinearOrder α] {s : Finset α} {a : α} (h : oneElem s = some a) :
    s = {a} := by
  unfold oneElem at h
  cases hs : s.sort (· ≤ ·) with
  | nil => simp [hs] at h
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [hs, Option.some.injEq] at h
      subst h
      ext y
      rw [← mem_sort (· ≤ ·), hs]
      simp
    | cons y ys => simp [hs] at h

/-- Computably extract the two sorted elements `(a, b)` of a 2-element `Finset`. -/
def twoElems [LinearOrder α] (s : Finset α) : Option (α × α) :=
  match s.sort (· ≤ ·) with
  | [a, b] => some (a, b)
  | _ => none

/-- Specification of `twoElems` returning `some (a, b)`. -/
theorem twoElems_eq_some [LinearOrder α] {s : Finset α} {a b : α} (h : twoElems s = some (a, b)) :
    a < b ∧ s = {a, b} := by
  unfold twoElems at h
  cases hs : s.sort (· ≤ ·) with
  | nil => simp [hs] at h
  | cons x xs =>
    cases xs with
    | nil => simp [hs] at h
    | cons y ys =>
      cases ys with
      | nil =>
        have hpw : (s.sort (· ≤ ·)).Pairwise (· < ·) := s.sortedLT_sort.pairwise
        rw [hs] at hpw
        simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hab : x < y := by simpa using hpw
        refine ⟨hab, ?_⟩
        ext z
        rw [← mem_sort (· ≤ ·), hs]
        simp
      | cons z zs => simp [hs] at h

/-- Specification of `twoElems` on a finset of cardinality `2`. -/
theorem twoElems_of_card_two [LinearOrder α] {s : Finset α} (h : s.card = 2) :
    ∃ a b : α, twoElems s = some (a, b) ∧ a < b ∧ s = {a, b} := by
  have hlen : (s.sort (· ≤ ·)).length = 2 := by rw [length_sort, h]
  cases hs : s.sort (· ≤ ·) with
  | nil => simp [hs] at hlen
  | cons a xs =>
    cases xs with
    | nil => simp [hs] at hlen
    | cons b ys =>
      cases ys with
      | nil =>
        have hte : twoElems s = some (a, b) := by simp [twoElems, hs]
        exact ⟨a, b, hte, twoElems_eq_some hte⟩
      | cons c zs => simp [hs] at hlen

/-- Computably find a clause `C ∈ F.clauses` (of size `≤ 3`) satisfying `p`. -/
def findClause [LinearOrder α] (F : MonotoneCNF α) (p : Finset α → Bool) : Option (Finset α) :=
  if ∅ ∈ F.clauses ∧ p ∅ then some ∅
  else match findFinset F.vars (fun a ↦ decide ({a} ∈ F.clauses) && p {a}) with
  | some a => some {a}
  | none =>
    match findPair F.vars (fun a b ↦ decide (a < b ∧ {a, b} ∈ F.clauses) && p {a, b}) with
    | some (a, b) => some {a, b}
    | none =>
      match findTriple F.vars
          (fun a b c ↦ decide (a < b ∧ b < c ∧ {a, b, c} ∈ F.clauses) && p {a, b, c}) with
      | some (a, b, c) => some {a, b, c}
      | none => none

/-- Specification of `findClause` returning `some C`. -/
theorem findClause_eq_some [LinearOrder α] {F : MonotoneCNF α} {p : Finset α → Bool}
    {C : Finset α} (h : findClause F p = some C) : C ∈ F.clauses ∧ p C = true := by
  unfold findClause at h
  by_cases h0 : ∅ ∈ F.clauses ∧ p ∅ = true
  · simp only [h0, and_self, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact h0
  · simp only [h0, ↓reduceIte] at h
    cases h1 : findFinset F.vars (fun a ↦ decide ({a} ∈ F.clauses) && p {a}) with
    | some a =>
      rw [h1] at h
      simp only [Option.some.injEq] at h
      subst h
      have hs := (findFinset_eq_some h1).2
      simpa [Bool.and_eq_true] using hs
    | none =>
      rw [h1] at h
      dsimp only at h
      cases h2 : findPair F.vars (fun a b ↦ decide (a < b ∧ {a, b} ∈ F.clauses) && p {a, b}) with
      | some ab =>
        rw [h2] at h
        obtain ⟨a, b⟩ := ab
        simp only [Option.some.injEq] at h
        subst h
        have hs := (findPair_eq_some h2).2.2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        exact ⟨hs.1.2, hs.2⟩
      | none =>
        rw [h2] at h
        dsimp only at h
        cases h3 : findTriple F.vars
            (fun a b c ↦ decide (a < b ∧ b < c ∧ {a, b, c} ∈ F.clauses) && p {a, b, c}) with
        | some abc =>
          rw [h3] at h
          obtain ⟨a, b, c⟩ := abc
          simp only [Option.some.injEq] at h
          subst h
          have hs := (findTriple_eq_some h3).2.2.2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
          exact ⟨hs.1.2.2, hs.2⟩
        | none =>
          rw [h3] at h
          simp at h

/-- Specification of `findClause` returning `none` on a monotone 3-CNF `F`. -/
theorem findClause_eq_none [LinearOrder α] {F : MonotoneCNF α} (hk : F.IsKCNF 3)
    {p : Finset α → Bool} (h : findClause F p = none) {C : Finset α} (hC : C ∈ F.clauses) :
    p C = false := by
  unfold findClause at h
  by_cases h0 : ∅ ∈ F.clauses ∧ p ∅ = true
  · simp only [h0, and_self, ↓reduceIte, reduceCtorEq] at h
  · simp only [h0, ↓reduceIte] at h
    cases h1 : findFinset F.vars (fun a ↦ decide ({a} ∈ F.clauses) && p {a}) with
    | some a => rw [h1] at h; simp at h
    | none =>
      rw [h1] at h
      dsimp only at h
      cases h2 : findPair F.vars (fun a b ↦ decide (a < b ∧ {a, b} ∈ F.clauses) && p {a, b}) with
      | some ab => rw [h2] at h; simp at h
      | none =>
        rw [h2] at h
        dsimp only at h
        cases h3 : findTriple F.vars
            (fun a b c ↦ decide (a < b ∧ b < c ∧ {a, b, c} ∈ F.clauses) && p {a, b, c}) with
        | some abc => rw [h3] at h; simp at h
        | none =>
          have hcard := hk.card_le hC
          have hc : C.card = 0 ∨ C.card = 1 ∨ C.card = 2 ∨ C.card = 3 := by omega
          rcases hc with hc0 | hc1 | hc2 | hc3
          · have hCe : C = ∅ := card_eq_zero.mp hc0
            subst hCe
            cases hp : p ∅
            · rfl
            · exact (h0 ⟨hC, hp⟩).elim
          · obtain ⟨a, rfl⟩ := card_eq_one.mp hc1
            have ha := F.clauses_subset {a} hC (mem_singleton_self a)
            have hf := findFinset_eq_none h1 ha
            simpa [hC] using hf
          · obtain ⟨a, b, -, hab, rfl⟩ := twoElems_of_card_two hc2
            have ha := F.clauses_subset {a, b} hC (mem_insert_self a {b})
            have hb := F.clauses_subset {a, b} hC (mem_insert_of_mem (mem_singleton_self b))
            have hf := findPair_eq_none h2 ha hb
            simpa [hab, hC] using hf
          · have hlen : (C.sort (· ≤ ·)).length = 3 := by rw [length_sort, hc3]
            cases hs : C.sort (· ≤ ·) with
            | nil => simp [hs] at hlen
            | cons a xs =>
              cases xs with
              | nil => simp [hs] at hlen
              | cons b ys =>
                cases ys with
                | nil => simp [hs] at hlen
                | cons c zs =>
                  cases zs with
                  | cons d ds => simp [hs] at hlen
                  | nil =>
                    have hpw : (C.sort (· ≤ ·)).Pairwise (· < ·) := C.sortedLT_sort.pairwise
                    rw [hs] at hpw
                    have hab : a < b := by simpa using (List.pairwise_cons.mp hpw).1 b (by simp)
                    have hbc : b < c := by
                      simpa using (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 c
                        (by simp)
                    have hCeq : C = {a, b, c} := by
                      ext z
                      rw [← mem_sort (· ≤ ·), hs]
                      simp
                    subst hCeq
                    have ha : a ∈ F.vars := F.clauses_subset _ hC (by simp)
                    have hb : b ∈ F.vars := F.clauses_subset _ hC (by simp)
                    have hc' : c ∈ F.vars := F.clauses_subset _ hC (by simp)
                    have hf := findTriple_eq_none h3 ha hb hc'
                    simpa [hab, hbc, hC] using hf

end Papers.arxiv_2601_04072
