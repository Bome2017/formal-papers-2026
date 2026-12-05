module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinzhang Cheng, "DASH: A Dimensionality
   Reduction Method for Large-scale Convex MIQP with Applications in Subset Portfolio
   Selection", arXiv:2606.20141, https://arxiv.org/abs/2606.20141. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2606_20141.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Abstract Subset Selection Framework and Order-Theoretic Properties

This module formalizes Section 4.3 and Appendix C of `arXiv:2606.20141`:
- **Appendix C (Preliminary Definitions)**: Preorders (`IsPreorderRel`) and total preorders
  (`IsTotalPreorderRel`), including the fact that strong connectedness implies reflexivity.
- **Section 4.3 Definitions**: Subset selection space (`SubsetSelectionSpace`), non-empty
  and `k`-sparse subset collections (`nonEmptySubsets`, `kSparseSubsets`), filters
  (`SubsetFilter`), and preference relations (`preferenceRel`).
- **Cardinality & Dimensionality Reduction** (Sections 1 & 4.3): `|𝒫^(k)| = C(p, k)` and
  restricting to a filtered subset `S ⊆ U` of size `m` (`k ≤ m < p`) strictly reduces the
  combinatorial search space from `C(p, k)` to `C(m, k)`.
- **Lemma 2 (`lem2`)**: The preference relation `R` induced by `f*` is a total preorder on `𝒫`
  (and on `𝒫^(k)`), and is a total order whenever `f*` is injective, yielding a unique optimal
  `k`-sparse subset.

## Main definitions

- `Papers.arxiv_2606_20141.IsPreorderRel`
- `Papers.arxiv_2606_20141.IsTotalPreorderRel`
- `Papers.arxiv_2606_20141.IsTotalOrderRel`
- `Papers.arxiv_2606_20141.NonEmptySubset`
- `Papers.arxiv_2606_20141.kSparseSubsets`
- `Papers.arxiv_2606_20141.SubsetSelectionSpace`
- `Papers.arxiv_2606_20141.SubsetFilter`
- `Papers.arxiv_2606_20141.preferenceRel`

## Main results

- `Papers.arxiv_2606_20141.card_kSparseSubsets`
- `Papers.arxiv_2606_20141.card_filtered_kSparseSubsets_lt`
- `Papers.arxiv_2606_20141.binarySliceEquivKSparse`
- `Papers.arxiv_2606_20141.lemma2_preference_totalPreorder`
- `Papers.arxiv_2606_20141.lemma2_preference_totalOrder`
- `Papers.arxiv_2606_20141.lemma2_kSparse_existsUnique_min`
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2606_20141

/-! ### Appendix C: Preliminary Definitions (Preorder and Total Preorder) -/

/-- **Preliminary Definition 1 (Appendix C)**: A binary relation `R` on `X` is a preorder if it
is reflexive and transitive. -/
structure IsPreorderRel {α : Type*} (R : α → α → Prop) : Prop where
  /-- Reflexivity: `R a a` for all `a`. -/
  refl : ∀ a, R a a
  /-- Transitivity: `R a b → R b c → R a c`. -/
  trans : ∀ {a b c}, R a b → R b c → R a c

/-- **Preliminary Definition 2 (Appendix C)**: A binary relation `R` on `X` is a total preorder
if it is transitive and strongly connected (total). -/
structure IsTotalPreorderRel {α : Type*} (R : α → α → Prop) : Prop where
  /-- Transitivity: `R x y → R y z → R x z`. -/
  trans : ∀ {x y z}, R x y → R y z → R x z
  /-- Strong connectedness: `R x y ∨ R y x` for all `x, y`. -/
  total : ∀ x y, R x y ∨ R y x

/-- Strong connectedness implies reflexivity (Appendix C, item 3). -/
theorem IsTotalPreorderRel.refl {α : Type*} {R : α → α → Prop} (h : IsTotalPreorderRel R) (a : α) :
    R a a :=
  (h.total a a).elim id id

/-- Every total preorder is a preorder. -/
theorem IsTotalPreorderRel.isPreorderRel {α : Type*} {R : α → α → Prop}
    (h : IsTotalPreorderRel R) : IsPreorderRel R :=
  ⟨h.refl, fun hab hbc ↦ h.trans hab hbc⟩

/-- A binary relation `R` on `X` is a total order if it is a total preorder that is also
antisymmetric. -/
structure IsTotalOrderRel {α : Type*} (R : α → α → Prop) : Prop extends IsTotalPreorderRel R where
  /-- Antisymmetry: `R a b → R b a → a = b`. -/
  antisymm : ∀ {a b}, R a b → R b a → a = b

/-! ### Section 4.3: Subset Selection Space, Filter, and Preference -/

/-- Type of non-empty candidate subsets `𝒫 = 2^U \ {∅}` of the universe `U = Fin p`. -/
abbrev NonEmptySubset (p : ℕ) := {s : Finset (Fin p) // s.Nonempty}

/-- Collection `𝒫^(k)` of all `k`-sparse subsets of `U = Fin p`. -/
def kSparseSubsets (p k : ℕ) : Finset (Finset (Fin p)) :=
  (Finset.univ : Finset (Fin p)).powersetCard k

/-- Collection `𝒫` of all non-empty subsets of `U = Fin p`. -/
def nonEmptySubsets (p : ℕ) : Finset (Finset (Fin p)) :=
  (Finset.univ : Finset (Finset (Fin p))).erase ∅

/-- **Definition (Subset Selection Space, Section 4.3)**: A universe `U = Fin p` together with
an objective function `f* : 𝒫 → ℝ` evaluating every non-empty candidate subset. -/
@[ext]
structure SubsetSelectionSpace (p : ℕ) where
  /-- Objective function `f* : 𝒫 → ℝ` evaluating the quality of each non-empty subset. -/
  obj : NonEmptySubset p → ℝ

/-- **Definition (Filter, Section 4.3)**: A map `ℱ : 2^U → 2^U` satisfying `ℱ(S) ⊆ S` for all
`S ⊆ U`. -/
@[ext]
structure SubsetFilter (p : ℕ) where
  /-- Underlying subset-filtering map `ℱ : 2^U → 2^U`. -/
  toFun : Finset (Fin p) → Finset (Fin p)
  /-- Contraction property: `ℱ(S) ⊆ S` for every `S ⊆ U`. -/
  subset_self : ∀ S : Finset (Fin p), toFun S ⊆ S

instance {p : ℕ} : FunLike (SubsetFilter p) (Finset (Fin p)) (Finset (Fin p)) where
  coe F := F.toFun
  coe_injective _ _ h := SubsetFilter.ext h

/-- **Definition (Preference, Section 4.3)**: The binary preference relation `R` on `𝒫` defined
by `a R b ↔ f*(a) ≤ f*(b)`. -/
def preferenceRel {p : ℕ} (X : SubsetSelectionSpace p) (a b : NonEmptySubset p) : Prop :=
  X.obj a ≤ X.obj b

/-- Semantic characterization of `preferenceRel`. -/
theorem preferenceRel_iff {p : ℕ} (X : SubsetSelectionSpace p) (a b : NonEmptySubset p) :
    preferenceRel X a b ↔ X.obj a ≤ X.obj b := by
  exact Iff.rfl

/-- Membership characterization for `kSparseSubsets`. -/
theorem mem_kSparseSubsets_iff {p k : ℕ} {s : Finset (Fin p)} :
    s ∈ kSparseSubsets p k ↔ s.card = k := by
  simp [kSparseSubsets, Finset.mem_powersetCard]

/-- Membership characterization for `nonEmptySubsets`. -/
theorem mem_nonEmptySubsets_iff {p : ℕ} {s : Finset (Fin p)} :
    s ∈ nonEmptySubsets p ↔ s.Nonempty := by
  simp [nonEmptySubsets, Finset.nonempty_iff_ne_empty]

/-! ### Cardinality and Binary-Vector Correspondence -/

/-- The collection `𝒫^(k)` has cardinality `C(p, k)` (Section 4.3, line 437). -/
theorem card_kSparseSubsets (p k : ℕ) :
    (kSparseSubsets p k).card = Nat.choose p k := by
  simp [kSparseSubsets]

/-- For `1 ≤ k`, every `k`-sparse subset is non-empty, so `𝒫^(k) ⊆ 𝒫`. -/
theorem kSparseSubsets_subset_nonEmptySubsets {p k : ℕ} (hk : 1 ≤ k) :
    kSparseSubsets p k ⊆ nonEmptySubsets p := by
  intro s hs
  rw [kSparseSubsets, Finset.mem_powersetCard] at hs
  rw [nonEmptySubsets, Finset.mem_erase]
  refine ⟨?_, Finset.mem_univ s⟩
  intro h0
  rw [h0, Finset.card_empty] at hs
  omega

/-- Every non-empty subset belongs to `𝒫^(k)` for some `1 ≤ k ≤ p`, so `𝒫 = ⋃_{k=1}^p 𝒫^(k)`. -/
theorem mem_nonEmptySubsets_iff_exists_kSparse {p : ℕ} {s : Finset (Fin p)} :
    s ∈ nonEmptySubsets p ↔ ∃ k, 1 ≤ k ∧ k ≤ p ∧ s ∈ kSparseSubsets p k := by
  constructor
  · intro hs
    rw [nonEmptySubsets, Finset.mem_erase] at hs
    refine ⟨s.card, Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hs.1), ?_, ?_⟩
    · simpa using s.card_le_univ
    · rw [kSparseSubsets, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ s, rfl⟩
  · rintro ⟨k, hk1, _, hs⟩
    exact kSparseSubsets_subset_nonEmptySubsets hk1 hs

/-- Applying a filter `ℱ` to `U` with `|ℱ(U)| = m` yields `C(m, k)` candidate `k`-sparse
subsets, strictly fewer than `C(p, k)` whenever `1 ≤ k ≤ m < p` (Introduction, line 80). -/
theorem card_filtered_kSparseSubsets_lt {p k : ℕ} (F : SubsetFilter p)
    (hk : 1 ≤ k) (hkm : k ≤ (F Finset.univ).card) (hmp : (F Finset.univ).card < p) :
    ((F Finset.univ).powersetCard k).card = Nat.choose (F Finset.univ).card k ∧
      ((F Finset.univ).powersetCard k).card < (kSparseSubsets p k).card := by
  rw [Finset.card_powersetCard, card_kSparseSubsets]
  refine ⟨rfl, ?_⟩
  have hstep : ∀ n, k ≤ n → Nat.choose n k < Nat.choose (n + 1) k := fun n hkn ↦ by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.choose_succ_succ]
    have hpos : 0 < Nat.choose n k' := Nat.choose_pos (by omega)
    omega
  have hmono : ∀ d, Nat.choose (F Finset.univ).card k <
      Nat.choose ((F Finset.univ).card + d + 1) k := fun d ↦ by
    induction d with
    | zero => exact hstep _ hkm
    | succ d ih =>
      exact lt_trans ih (hstep _ (by omega))
  obtain ⟨d, hd⟩ : ∃ d, p = (F Finset.univ).card + d + 1 :=
    ⟨p - (F Finset.univ).card - 1, by omega⟩
  have hlt := hmono d
  rwa [← hd] at hlt

/-- Indicator vector in `{0, 1}^p` associated to a subset `S : Finset (Fin p)`. -/
def indicatorVec {p : ℕ} (S : Finset (Fin p)) : Fin p → ℝ :=
  fun i ↦ if i ∈ S then 1 else 0

/-- Coordinate evaluation of `indicatorVec`. -/
theorem indicatorVec_apply {p : ℕ} (S : Finset (Fin p)) (i : Fin p) :
    indicatorVec S i = if i ∈ S then 1 else 0 := by
  rfl

/-- Bijection between `binarySlice p k` (`{s ∈ {0, 1}^p : ∑ᵢ sᵢ = k}`) and `kSparseSubsets p k`. -/
noncomputable def binarySliceEquivKSparse (p k : ℕ) :
    binarySlice p k ≃ kSparseSubsets p k where
  toFun s :=
    ⟨Finset.univ.filter (fun i ↦ s.1 i = 1), by
      rw [kSparseSubsets, Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hs := mem_binarySlice_iff.mp s.2
      have hsum : ∑ i : Fin p, s.1 i =
          ((Finset.univ.filter (fun i ↦ s.1 i = 1)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases hs.1 i with h0 | h1
        · simp [h0]
        · simp [h1]
      exact Nat.cast_injective (R := ℝ) (by linarith [hs.2, hsum])⟩
  invFun S :=
    ⟨indicatorVec S.1, by
      rw [mem_binarySlice_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · simp only [indicatorVec]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      · have hcard : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
        simp only [indicatorVec, Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.univ_inter, hcard]⟩
  left_inv s := by
    ext i
    have hs := mem_binarySlice_iff.mp s.2
    simp only [indicatorVec, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hs.1 i with h0 | h1
    · simp [h0]
    · simp [h1]
  right_inv S := by
    ext i
    simp [indicatorVec]

/-! ### Lemma 2 (`lem2`, Section 4.3 & Appendix A.5) -/

/-- **Lemma 2(1) (`lem2`)**: Given a subset selection space `(U, f*)`, the preference relation
`R` is a total preorder on `𝒫`. -/
theorem lemma2_preference_totalPreorder {p : ℕ} (X : SubsetSelectionSpace p) :
    IsTotalPreorderRel (preferenceRel X) :=
  ⟨fun hab hbc ↦ le_trans hab hbc, fun a b ↦ le_total (X.obj a) (X.obj b)⟩

/-- **Lemma 2(2) (`lem2`)**: If `f*` is injective (`a ≠ b → f*(a) ≠ f*(b)`), then `(𝒫, R)` is
totally ordered. -/
theorem lemma2_preference_totalOrder {p : ℕ} (X : SubsetSelectionSpace p)
    (hinj : ∀ a b : NonEmptySubset p, a ≠ b → X.obj a ≠ X.obj b) :
    IsTotalOrderRel (preferenceRel X) :=
  { toIsTotalPreorderRel := lemma2_preference_totalPreorder X
    antisymm := fun {a b} hab hba ↦ by
      by_contra hne
      exact hinj a b hne (le_antisymm hab hba) }

/-- **Corollary to Lemma 2 (line 459)**: For `1 ≤ k ≤ p`, if `f*` is injective on `k`-sparse
subsets, there exists a unique best `k`-sparse subset minimizing `f*`. -/
theorem lemma2_kSparse_existsUnique_min {p k : ℕ} (X : SubsetSelectionSpace p)
    (hk1 : 1 ≤ k) (hkp : k ≤ p)
    (hinj : ∀ a b : NonEmptySubset p, a.1.card = k → b.1.card = k → a ≠ b → X.obj a ≠ X.obj b) :
    ∃! a : NonEmptySubset p, a.1.card = k ∧
      ∀ b : NonEmptySubset p, b.1.card = k → preferenceRel X a b := by
  let S : Finset (NonEmptySubset p) := Finset.univ.filter fun a : NonEmptySubset p ↦ a.1.card = k
  have hSne : S.Nonempty := by
    have hcard_pos : 0 < (kSparseSubsets p k).card := by
      rw [card_kSparseSubsets]
      exact Nat.choose_pos hkp
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hcard_pos
    have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨⟨s, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩⟩
  obtain ⟨a, haS, hamin⟩ := S.exists_min_image X.obj hSne
  have ha_card : a.1.card = k := (Finset.mem_filter.mp haS).2
  refine ⟨a, ⟨ha_card, fun b hb ↦ hamin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)⟩,
    fun b ⟨hb_card, hbmin⟩ ↦ ?_⟩
  by_contra hne
  have h1 : X.obj a ≤ X.obj b := hamin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_card⟩)
  have h2 : X.obj b ≤ X.obj a := hbmin a ha_card
  exact hinj b a hb_card ha_card hne (le_antisymm h2 h1)

end Papers.arxiv_2606_20141
