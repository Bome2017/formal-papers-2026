module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas H Hamel, "Extended real number
   arithmetics via Dedekind cuts", arXiv:2601.02229, https://arxiv.org/abs/2601.02229. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.CompleteLattice.Defs
public import Papers.arxiv_2601_02229.Cuts
public import Papers.arxiv_2601_02229.InteriorOperators

import Mathlib.Tactic.Linarith

/-!
# Ordering Extended Dedekind Cuts

This module formalizes Section 4 of Andreas H. Hamel, *Extended real number arithmetics via
Dedekind cuts* (`arXiv:2601.02229`):

- **Linear orders and rational order embeddings**: extending $\leq$ from $\mathbb{Q}$ to
  $\mathcal{L}$ via $A \leq A' \iff A \subseteq A'$ and to $\mathcal{U}$ via
  $B \leq B' \iff B \supseteq B'$, together with the order embeddings $\mathbb{Q} \hookrightarrow
  \mathcal{L}$ and $\mathbb{Q} \hookrightarrow \mathcal{U}$ and the order isomorphism
  $\mathcal{L} \simeq_o \mathcal{U}$.
- **Set-relation characterization (Remark 4.1)**: coincidence of the orders on
  $\mathcal{P}(\mathbb{Q}, -\mathbb{Q}_+)$ and $\mathcal{P}(\mathbb{Q}, \mathbb{Q}_+)$ (and hence
  on $\mathcal{L}$ and $\mathcal{U}$) with the set-optimization relations
  $A \subseteq A' - \mathbb{Q}_+$ and $B' \subseteq B + \mathbb{Q}_+$.
- **Complete lattices (Theorem 4.2 and Remark 4.3)**: complete linear order structures on
  $(\mathcal{L}, \subseteq)$ with $\sup \mathcal{X} = \bigcup \mathcal{X}$ and
  $\inf \mathcal{X} = I(\bigcap \mathcal{X})$, and on $(\mathcal{U}, \supseteq)$ with
  $\sup \mathcal{X} = J(\bigcap \mathcal{X})$ and $\inf \mathcal{X} = \bigcup \mathcal{X}$.

## Main declarations

- `Papers.arxiv_2601_02229.LowerCut.instCompleteLinearOrder`,
  `Papers.arxiv_2601_02229.UpperCut.instCompleteLinearOrder`
- `Papers.arxiv_2601_02229.LowerCut.orderEmbeddingRat`,
  `Papers.arxiv_2601_02229.UpperCut.orderEmbeddingRat`,
  `Papers.arxiv_2601_02229.lowerCutOrderIsoUpperCut`
- `Papers.arxiv_2601_02229.lowerSetQ_le_iff_setRel`,
  `Papers.arxiv_2601_02229.upperSetQ_le_iff_setRel`,
  `Papers.arxiv_2601_02229.lowerCut_le_iff_setRel`,
  `Papers.arxiv_2601_02229.upperCut_le_iff_setRel`

## Source correspondence

From `ExtendedDedekind01-26.tex`:

- Section 4, opening: `LowerCut.le_iff_subset`, `UpperCut.le_iff_superset`,
  `LowerCut.orderEmbeddingRat`, `UpperCut.orderEmbeddingRat`, `lowerCutOrderIsoUpperCut`
- `\label{RemSetRelations}`: `LowerSetQ.instPartialOrder`, `UpperSetQ.instPartialOrder`,
  `lowerSetQ_le_iff_setRel`, `upperSetQ_le_iff_setRel`, `lowerCut_le_iff_setRel`,
  `upperCut_le_iff_setRel`
- `\label{ThmMeetSL}`, `\label{EqExtendedDo}`: `LowerCut.instCompleteLattice`,
  `LowerCut.instCompleteLinearOrder`, `LowerCut.coe_sSup`, `LowerCut.sInf_eq`
- `\label{RemUpperSetsOrder}`, `\label{EqExtendedUp}` (repaired): `UpperCut.instCompleteLattice`,
  `UpperCut.instCompleteLinearOrder`, `UpperCut.sSup_eq`, `UpperCut.coe_sInf`

## Formalization Notes

In Remark 4.2 (`\label{RemUpperSetsOrder}`, Eq. `\eqref{EqExtendedUp}`), the source writes
$\sup_{B \in \mathcal{X}} B = \bigcap_{B \in \mathcal{X}} B$ and
$\inf_{B \in \mathcal{X}} B = J(\bigcup_{B \in \mathcal{X}} B)$ on $(\mathcal{U}, \supseteq)$.
Because the intersection of upper cuts can acquire a least element, the interior operator $J$ is
required on the intersection (supremum in $(\mathcal{U}, \supseteq)$), whereas the union (infimum
in $(\mathcal{U}, \supseteq)$) already satisfies (B3); see `ErrataWitnesses.lean` and
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2601_02229

open Set
open scoped Pointwise

noncomputable section

/-! ### Partial orders and set-relation characterization -/

section SetRelations

/-- Partial order on $\mathcal{P}(\mathbb{Q}, -\mathbb{Q}_+)$ given by inclusion $A \subseteq A'$.
-/
instance LowerSetQ.instPartialOrder : PartialOrder LowerSetQ :=
  PartialOrder.lift (fun A : LowerSetQ ↦ (A : Set ℚ)) SetLike.coe_injective

theorem LowerSetQ.le_iff_subset (A A' : LowerSetQ) : A ≤ A' ↔ (A : Set ℚ) ⊆ A' :=
  Iff.rfl

/-- Partial order on $\mathcal{P}(\mathbb{Q}, \mathbb{Q}_+)$ given by reverse inclusion
$B \supseteq B'$. -/
instance UpperSetQ.instPartialOrder : PartialOrder UpperSetQ where
  le B B' := (B' : Set ℚ) ⊆ B
  lt B B' := (B' : Set ℚ) ⊂ B
  le_refl _ := Subset.rfl
  le_trans _ _ _ h1 h2 := h2.trans h1
  lt_iff_le_not_ge _ _ := ssubset_iff_subset_ne.trans (and_congr_right fun h ↦
    ⟨fun hne h2 ↦ hne (h.antisymm h2), fun h2 heq ↦ h2 (heq ▸ Subset.rfl)⟩)
  le_antisymm _ _ h1 h2 := SetLike.coe_injective (h2.antisymm h1)

theorem UpperSetQ.le_iff_superset (B B' : UpperSetQ) : B ≤ B' ↔ (B' : Set ℚ) ⊆ B :=
  Iff.rfl

/-- Remark `\label{RemSetRelations}` on $\mathcal{P}(\mathbb{Q}, -\mathbb{Q}_+)$: $A \leq A'$
coincides with the upper set-optimization relation $A \subseteq A' - \mathbb{Q}_+$. -/
theorem lowerSetQ_le_iff_setRel (A A' : LowerSetQ) :
    A ≤ A' ↔ (A : Set ℚ) ⊆ (A' : Set ℚ) + negRatCone := by
  have hcone : (A' : Set ℚ) + negRatCone = A' := by
    apply Subset.antisymm
    · exact (downward_iff_add_negRatCone A').1 A'.downward
    · intro x hx
      have h0 : (0 : ℚ) ∈ negRatCone := by change (0 : ℚ) ≤ 0; exact le_rfl
      simpa using Set.add_mem_add hx h0
  rw [LowerSetQ.le_iff_subset, hcone]

/-- Remark `\label{RemSetRelations}` on $\mathcal{P}(\mathbb{Q}, \mathbb{Q}_+)$: $B \leq B'$
coincides with the lower set-optimization relation $B' \subseteq B + \mathbb{Q}_+$. -/
theorem upperSetQ_le_iff_setRel (B B' : UpperSetQ) :
    B ≤ B' ↔ (B' : Set ℚ) ⊆ (B : Set ℚ) + posRatCone := by
  have hcone : (B : Set ℚ) + posRatCone = B := by
    apply Subset.antisymm
    · exact (upward_iff_add_posRatCone B).1 B.upward
    · intro x hx
      have h0 : (0 : ℚ) ∈ posRatCone := by change (0 : ℚ) ≤ 0; exact le_rfl
      simpa using Set.add_mem_add hx h0
  rw [UpperSetQ.le_iff_superset, hcone]

end SetRelations

/-! ### Complete linear orders on $\mathcal{L}$ and $\mathcal{U}$ -/

section CompleteLattices

/-- Binary join in $\mathcal{L}$, given by set union $A \cup A'$. -/
def LowerCut.union (A A' : LowerCut) : LowerCut where
  carrier := (A : Set ℚ) ∪ A'
  downward _ _ ha'a h := h.elim (fun ha ↦ Or.inl (A.downward ha'a ha))
    (fun ha' ↦ Or.inr (A'.downward ha'a ha'))
  no_greatest a h := by
    rcases h with ha | ha'
    · obtain ⟨b, hb, hab⟩ := A.no_greatest a ha
      exact ⟨b, Or.inl hb, hab⟩
    · obtain ⟨b, hb, hab⟩ := A'.no_greatest a ha'
      exact ⟨b, Or.inr hb, hab⟩

/-- Binary meet in $\mathcal{L}$, given by set intersection $A \cap A'$. -/
def LowerCut.inter (A A' : LowerCut) : LowerCut where
  carrier := (A : Set ℚ) ∩ A'
  downward _ _ ha'a h := ⟨A.downward ha'a h.1, A'.downward ha'a h.2⟩
  no_greatest a h := by
    obtain ⟨b, hb, hab⟩ := A.no_greatest a h.1
    obtain ⟨b', hb', hab'⟩ := A'.no_greatest a h.2
    refine ⟨min b b', ⟨?_, ?_⟩, lt_min hab hab'⟩
    · rcases le_total b b' with hle | hle
      · rwa [min_eq_left hle]
      · rw [min_eq_right hle]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hb
        · exact A.downward hlt hb
    · rcases le_total b b' with hle | hle
      · rw [min_eq_left hle]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hb'
        · exact A'.downward hlt hb'
      · rwa [min_eq_right hle]

/-- Theorem `\label{ThmMeetSL}` (complete lattice on $\mathcal{L}$):
$(\mathcal{L}, \subseteq)$ is a complete lattice with least element $\emptyset$, greatest
element $\mathbb{Q}$, $\sup \mathcal{X} = \bigcup_{A \in \mathcal{X}} A$, and
$\inf \mathcal{X} = I(\bigcap_{A \in \mathcal{X}} A)$. -/
instance LowerCut.instCompleteLattice : CompleteLattice LowerCut where
  le A A' := (A : Set ℚ) ⊆ A'
  lt A A' := (A : Set ℚ) ⊂ A'
  le_refl _ := Subset.rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  lt_iff_le_not_ge _ _ := ssubset_iff_subset_ne.trans (and_congr_right fun h ↦
    ⟨fun hne h2 ↦ hne (h.antisymm h2), fun h2 heq ↦ h2 (heq ▸ Subset.rfl)⟩)
  le_antisymm _ _ h1 h2 := SetLike.coe_injective (h1.antisymm h2)
  sup := LowerCut.union
  le_sup_left _ _ _ h := Or.inl h
  le_sup_right _ _ _ h := Or.inr h
  sup_le _ _ _ h1 h2 _ h := h.elim (fun ha ↦ h1 ha) (fun ha' ↦ h2 ha')
  inf := LowerCut.inter
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h1 h2 _ h := ⟨h1 h, h2 h⟩
  bot := LowerCut.empty
  bot_le _ _ h := h.elim
  top := LowerCut.univ
  le_top _ _ _ := Set.mem_univ _
  sSup X :=
    { carrier := ⋃ A ∈ X, (A : Set ℚ)
      downward := fun _ _ ha'a h ↦ by
        simp only [Set.mem_iUnion, exists_prop] at h ⊢
        obtain ⟨A, hAX, haA⟩ := h
        exact ⟨A, hAX, A.downward ha'a haA⟩
      no_greatest := fun a h ↦ by
        simp only [Set.mem_iUnion, exists_prop] at h
        obtain ⟨A, hAX, haA⟩ := h
        obtain ⟨a', ha'A, haa'⟩ := A.no_greatest a haA
        refine ⟨a', ?_, haa'⟩
        simp only [Set.mem_iUnion, exists_prop]
        exact ⟨A, hAX, ha'A⟩ }
  isLUB_sSup X := by
    refine ⟨fun A hAX q hqA ↦ ?_, fun U hU q hq ↦ ?_⟩
    · change q ∈ ⋃ A' ∈ X, (A' : Set ℚ)
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨A, hAX, hqA⟩
    · change q ∈ ⋃ A ∈ X, (A : Set ℚ) at hq
      simp only [Set.mem_iUnion, exists_prop] at hq
      obtain ⟨A, hAX, hqA⟩ := hq
      exact hU hAX hqA
  sInf X := lowerInterior
    ⟨⋂ A ∈ X, (A : Set ℚ), fun _ _ ha'a h ↦ by
      simp only [Set.mem_iInter] at h ⊢
      exact fun A hAX ↦ A.downward ha'a (h A hAX)⟩
  isGLB_sInf X := by
    refine ⟨fun A hAX q hq ↦ ?_, fun L hL q hqL ↦ ?_⟩
    · change q ∈ lowerInterior _ at hq
      obtain ⟨a, ha, hqa⟩ := (mem_lowerInterior _ q).1 hq
      change a ∈ ⋂ A' ∈ X, (A' : Set ℚ) at ha
      simp only [Set.mem_iInter] at ha
      exact A.downward hqa (ha A hAX)
    · obtain ⟨q', hq'L, hqq'⟩ := L.no_greatest q hqL
      change q ∈ lowerInterior _
      rw [mem_lowerInterior]
      refine ⟨q', ?_, hqq'⟩
      change q' ∈ ⋂ A ∈ X, (A : Set ℚ)
      simp only [Set.mem_iInter]
      exact fun A hAX ↦ hL hAX hq'L

/-- Totality of $\subseteq$ on $\mathcal{L}$. -/
theorem lowerCut_le_total (A A' : LowerCut) : A ≤ A' ∨ A' ≤ A := by
  by_cases h : (A : Set ℚ) ⊆ A'
  · exact Or.inl h
  · right
    rw [Set.not_subset] at h
    obtain ⟨a, haA, haA'⟩ := h
    intro x hxA'
    by_cases hxa : x < a
    · exact A.downward hxa haA
    · push Not at hxa
      rcases eq_or_lt_of_le hxa with rfl | hax
      · exact (haA' hxA').elim
      · exact (haA' (A'.downward hax hxA')).elim

/-- Complete linear order on $(\mathcal{L}, \subseteq)$. -/
instance LowerCut.instCompleteLinearOrder : CompleteLinearOrder LowerCut where
  __ := LowerCut.instCompleteLattice
  le_total := lowerCut_le_total
  toDecidableLE := Classical.decRel _
  himp a b := @ite _ (a ≤ b) (Classical.propDecidable _) ⊤ b
  compl a := @ite _ (a = ⊥) (Classical.propDecidable _) ⊤ ⊥
  le_himp_iff a b c := by
    classical
    split_ifs with h
    · exact iff_of_true le_top (inf_le_of_right_le h)
    · refine ⟨fun h' ↦ inf_le_of_left_le h', fun h' ↦ ?_⟩
      rcases lowerCut_le_total a b with hab | hba
      · rwa [inf_of_le_left hab] at h'
      · exact (h (inf_of_le_right hba ▸ h')).elim
  himp_bot a := by
    classical
    simp [le_bot_iff]
  sdiff a b := @ite _ (a ≤ b) (Classical.propDecidable _) ⊥ a
  hnot a := @ite _ (a = ⊤) (Classical.propDecidable _) ⊥ ⊤
  sdiff_le_iff a b c := by
    classical
    split_ifs with h
    · exact iff_of_true bot_le (le_sup_of_le_left h)
    · refine ⟨fun h' ↦ le_sup_of_le_right h', fun h' ↦ ?_⟩
      rcases lowerCut_le_total b c with hbc | hcb
      · rwa [sup_of_le_right hbc] at h'
      · exact (h (h'.trans (sup_of_le_left hcb).le)).elim
  top_sdiff a := by
    classical
    simp [top_le_iff]

theorem LowerCut.le_iff_subset (A A' : LowerCut) :
    A ≤ A' ↔ (A : Set ℚ) ⊆ A' :=
  Iff.rfl

theorem LowerCut.lt_iff_ssubset (A A' : LowerCut) :
    A < A' ↔ (A : Set ℚ) ⊂ A' :=
  Iff.rfl

/-- Remark `\label{RemSetRelations}` on $\mathcal{L}$:
$A \leq A' \iff A \subseteq A' - \mathbb{Q}_+$. -/
theorem lowerCut_le_iff_setRel (A A' : LowerCut) :
    A ≤ A' ↔ (A : Set ℚ) ⊆ (A' : Set ℚ) + negRatCone :=
  lowerSetQ_le_iff_setRel A.toLowerSetQ A'.toLowerSetQ

@[simp]
theorem LowerCut.bot_eq : (⊥ : LowerCut) = LowerCut.empty := rfl

@[simp]
theorem LowerCut.top_eq : (⊤ : LowerCut) = LowerCut.univ := rfl

@[simp]
theorem LowerCut.coe_sup (A A' : LowerCut) :
    ((A ⊔ A' : LowerCut) : Set ℚ) = (A : Set ℚ) ∪ A' :=
  rfl

@[simp]
theorem LowerCut.coe_inf (A A' : LowerCut) :
    ((A ⊓ A' : LowerCut) : Set ℚ) = (A : Set ℚ) ∩ A' :=
  rfl

/-- Equation `\eqref{EqExtendedDo}` (supremum): `(sSup X : Set ℚ) = ⋃ A ∈ X, (A : Set ℚ)`. -/
@[simp]
theorem LowerCut.coe_sSup (X : Set LowerCut) :
    ((sSup X : LowerCut) : Set ℚ) = ⋃ A ∈ X, (A : Set ℚ) :=
  rfl

/-- Equation `\eqref{EqExtendedDo}` (infimum): `sInf X = I(⋂ A ∈ X, A)`. -/
theorem LowerCut.sInf_eq (X : Set LowerCut) :
    sInf X = lowerInterior ⟨⋂ A ∈ X, (A : Set ℚ), fun _ _ ha'a h ↦ by
      simp only [Set.mem_iInter] at h ⊢
      exact fun A hAX ↦ A.downward ha'a (h A hAX)⟩ :=
  rfl

/-- Also `sSup X = I(⋃ A ∈ X, A)` since unions of elements of $\mathcal{L}$ already satisfy (A3).
-/
theorem LowerCut.sSup_eq_lowerInterior_biUnion (X : Set LowerCut) :
    sSup X = lowerInterior ⟨⋃ A ∈ X, (A : Set ℚ), fun _ _ ha'a h ↦
      (sSup X).downward ha'a h⟩ :=
  (lowerInterior_of_lowerCut (sSup X)).symm

/-- Binary join in $\mathcal{U}$ (with respect to $\supseteq$), given by $B \cap B'$. -/
def UpperCut.inter (B B' : UpperCut) : UpperCut where
  carrier := (B : Set ℚ) ∩ B'
  upward _ _ hbb' h := ⟨B.upward hbb' h.1, B'.upward hbb' h.2⟩
  no_least b h := by
    obtain ⟨c, hc, hcb⟩ := B.no_least b h.1
    obtain ⟨c', hc', hc'b⟩ := B'.no_least b h.2
    refine ⟨max c c', ⟨?_, ?_⟩, max_lt hcb hc'b⟩
    · rcases le_total c c' with hle | hle
      · rw [max_eq_right hle]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hc
        · exact B.upward hlt hc
      · rwa [max_eq_left hle]
    · rcases le_total c c' with hle | hle
      · rwa [max_eq_right hle]
      · rw [max_eq_left hle]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hc'
        · exact B'.upward hlt hc'

/-- Binary meet in $\mathcal{U}$ (with respect to $\supseteq$), given by $B \cup B'$. -/
def UpperCut.union (B B' : UpperCut) : UpperCut where
  carrier := (B : Set ℚ) ∪ B'
  upward _ _ hbb' h := h.elim (fun hb ↦ Or.inl (B.upward hbb' hb))
    (fun hb' ↦ Or.inr (B'.upward hbb' hb'))
  no_least b h := by
    rcases h with hb | hb'
    · obtain ⟨c, hc, hcb⟩ := B.no_least b hb
      exact ⟨c, Or.inl hc, hcb⟩
    · obtain ⟨c, hc, hcb⟩ := B'.no_least b hb'
      exact ⟨c, Or.inr hc, hcb⟩

/-- Remark `\label{RemUpperSetsOrder}` (repaired): $(\mathcal{U}, \supseteq)$ is a complete lattice
with least element $\mathbb{Q}$, greatest element $\emptyset$,
$\sup \mathcal{X} = J(\bigcap_{B \in \mathcal{X}} B)$, and
$\inf \mathcal{X} = \bigcup_{B \in \mathcal{X}} B$. -/
instance UpperCut.instCompleteLattice : CompleteLattice UpperCut where
  le B B' := (B' : Set ℚ) ⊆ B
  lt B B' := (B' : Set ℚ) ⊂ B
  le_refl _ := Subset.rfl
  le_trans _ _ _ h1 h2 := h2.trans h1
  lt_iff_le_not_ge _ _ := ssubset_iff_subset_ne.trans (and_congr_right fun h ↦
    ⟨fun hne h2 ↦ hne (h.antisymm h2), fun h2 heq ↦ h2 (heq ▸ Subset.rfl)⟩)
  le_antisymm _ _ h1 h2 := SetLike.coe_injective (h2.antisymm h1)
  sup := UpperCut.inter
  le_sup_left _ _ _ h := h.1
  le_sup_right _ _ _ h := h.2
  sup_le _ _ _ h1 h2 _ h := ⟨h1 h, h2 h⟩
  inf := UpperCut.union
  inf_le_left _ _ _ h := Or.inl h
  inf_le_right _ _ _ h := Or.inr h
  le_inf _ _ _ h1 h2 _ h := h.elim (fun hb ↦ h1 hb) (fun hb' ↦ h2 hb')
  bot := UpperCut.univ
  bot_le _ _ _ := Set.mem_univ _
  top := UpperCut.empty
  le_top _ _ h := h.elim
  sSup X := upperInterior
    ⟨⋂ B ∈ X, (B : Set ℚ), fun _ _ hbb' h ↦ by
      simp only [Set.mem_iInter] at h ⊢
      exact fun B hBX ↦ B.upward hbb' (h B hBX)⟩
  isLUB_sSup X := by
    refine ⟨fun B hBX q hq ↦ ?_, fun U hU q hqU ↦ ?_⟩
    · change q ∈ upperInterior _ at hq
      obtain ⟨b, hb, hbq⟩ := (mem_upperInterior _ q).1 hq
      change b ∈ ⋂ B' ∈ X, (B' : Set ℚ) at hb
      simp only [Set.mem_iInter] at hb
      exact B.upward hbq (hb B hBX)
    · obtain ⟨q', hq'U, hq'q⟩ := U.no_least q hqU
      change q ∈ upperInterior _
      rw [mem_upperInterior]
      refine ⟨q', ?_, hq'q⟩
      change q' ∈ ⋂ B ∈ X, (B : Set ℚ)
      simp only [Set.mem_iInter]
      exact fun B hBX ↦ hU hBX hq'U
  sInf X :=
    { carrier := ⋃ B ∈ X, (B : Set ℚ)
      upward := fun _ _ hbb' h ↦ by
        simp only [Set.mem_iUnion, exists_prop] at h ⊢
        obtain ⟨B, hBX, hbB⟩ := h
        exact ⟨B, hBX, B.upward hbb' hbB⟩
      no_least := fun b h ↦ by
        simp only [Set.mem_iUnion, exists_prop] at h
        obtain ⟨B, hBX, hbB⟩ := h
        obtain ⟨b', hb'B, hb'b⟩ := B.no_least b hbB
        refine ⟨b', ?_, hb'b⟩
        simp only [Set.mem_iUnion, exists_prop]
        exact ⟨B, hBX, hb'B⟩ }
  isGLB_sInf X := by
    refine ⟨fun B hBX q hqB ↦ ?_, fun L hL q hq ↦ ?_⟩
    · change q ∈ ⋃ B' ∈ X, (B' : Set ℚ)
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨B, hBX, hqB⟩
    · change q ∈ ⋃ B ∈ X, (B : Set ℚ) at hq
      simp only [Set.mem_iUnion, exists_prop] at hq
      obtain ⟨B, hBX, hqB⟩ := hq
      exact hL hBX hqB

/-- Totality of $\supseteq$ on $\mathcal{U}$. -/
theorem upperCut_le_total (B B' : UpperCut) : B ≤ B' ∨ B' ≤ B := by
  by_cases h : (B' : Set ℚ) ⊆ B
  · exact Or.inl h
  · right
    rw [Set.not_subset] at h
    obtain ⟨b', hb'B', hb'B⟩ := h
    intro x hxB
    by_cases hbx : b' < x
    · exact B'.upward hbx hb'B'
    · push Not at hbx
      rcases eq_or_lt_of_le hbx with rfl | hxb
      · exact (hb'B hxB).elim
      · exact (hb'B (B.upward hxb hxB)).elim

/-- Complete linear order on $(\mathcal{U}, \supseteq)$. -/
instance UpperCut.instCompleteLinearOrder : CompleteLinearOrder UpperCut where
  __ := UpperCut.instCompleteLattice
  le_total := upperCut_le_total
  toDecidableLE := Classical.decRel _
  himp a b := @ite _ (a ≤ b) (Classical.propDecidable _) ⊤ b
  compl a := @ite _ (a = ⊥) (Classical.propDecidable _) ⊤ ⊥
  le_himp_iff a b c := by
    classical
    split_ifs with h
    · exact iff_of_true le_top (inf_le_of_right_le h)
    · refine ⟨fun h' ↦ inf_le_of_left_le h', fun h' ↦ ?_⟩
      rcases upperCut_le_total a b with hab | hba
      · rwa [inf_of_le_left hab] at h'
      · exact (h (inf_of_le_right hba ▸ h')).elim
  himp_bot a := by
    classical
    simp [le_bot_iff]
  sdiff a b := @ite _ (a ≤ b) (Classical.propDecidable _) ⊥ a
  hnot a := @ite _ (a = ⊤) (Classical.propDecidable _) ⊥ ⊤
  sdiff_le_iff a b c := by
    classical
    split_ifs with h
    · exact iff_of_true bot_le (le_sup_of_le_left h)
    · refine ⟨fun h' ↦ le_sup_of_le_right h', fun h' ↦ ?_⟩
      rcases upperCut_le_total b c with hbc | hcb
      · rwa [sup_of_le_right hbc] at h'
      · exact (h (h'.trans (sup_of_le_left hcb).le)).elim
  top_sdiff a := by
    classical
    simp [top_le_iff]

theorem UpperCut.le_iff_superset (B B' : UpperCut) :
    B ≤ B' ↔ (B' : Set ℚ) ⊆ B :=
  Iff.rfl

theorem UpperCut.lt_iff_ssuperset (B B' : UpperCut) :
    B < B' ↔ (B' : Set ℚ) ⊂ B :=
  Iff.rfl

/-- Remark `\label{RemSetRelations}` on $\mathcal{U}$:
$B \leq B' \iff B' \subseteq B + \mathbb{Q}_+$. -/
theorem upperCut_le_iff_setRel (B B' : UpperCut) :
    B ≤ B' ↔ (B' : Set ℚ) ⊆ (B : Set ℚ) + posRatCone :=
  upperSetQ_le_iff_setRel B.toUpperSetQ B'.toUpperSetQ

@[simp]
theorem UpperCut.bot_eq : (⊥ : UpperCut) = UpperCut.univ := rfl

@[simp]
theorem UpperCut.top_eq : (⊤ : UpperCut) = UpperCut.empty := rfl

@[simp]
theorem UpperCut.coe_sup (B B' : UpperCut) :
    ((B ⊔ B' : UpperCut) : Set ℚ) = (B : Set ℚ) ∩ B' :=
  rfl

@[simp]
theorem UpperCut.coe_inf (B B' : UpperCut) :
    ((B ⊓ B' : UpperCut) : Set ℚ) = (B : Set ℚ) ∪ B' :=
  rfl

/-- Equation `\eqref{EqExtendedUp}` (repaired supremum): `sSup X = J(⋂ B ∈ X, B)`. -/
theorem UpperCut.sSup_eq (X : Set UpperCut) :
    sSup X = upperInterior ⟨⋂ B ∈ X, (B : Set ℚ), fun _ _ hbb' h ↦ by
      simp only [Set.mem_iInter] at h ⊢
      exact fun B hBX ↦ B.upward hbb' (h B hBX)⟩ :=
  rfl

/-- Equation `\eqref{EqExtendedUp}` (infimum): `(sInf X : Set ℚ) = ⋃ B ∈ X, (B : Set ℚ)`. -/
@[simp]
theorem UpperCut.coe_sInf (X : Set UpperCut) :
    ((sInf X : UpperCut) : Set ℚ) = ⋃ B ∈ X, (B : Set ℚ) :=
  rfl

/-- Also `sInf X = J(⋃ B ∈ X, B)` since unions of elements of $\mathcal{U}$ already satisfy (B3).
-/
theorem UpperCut.sInf_eq_upperInterior_biUnion (X : Set UpperCut) :
    sInf X = upperInterior ⟨⋃ B ∈ X, (B : Set ℚ), fun _ _ hbb' h ↦
      (sInf X).upward hbb' h⟩ :=
  (upperInterior_of_upperCut (sInf X)).symm

end CompleteLattices

/-! ### Order embeddings and order isomorphism -/

section OrderEmbeddings

/-- Order embedding $q \mapsto \{p \in \mathbb{Q} \mid p < q\}$ of $(\mathbb{Q}, \leq)$ into
$(\mathcal{L}, \leq)$. -/
def LowerCut.orderEmbeddingRat : ℚ ↪o LowerCut where
  toFun := LowerCut.ofRat
  inj' p q h := by
    by_contra hpq
    rcases lt_trichotomy p q with hlt | heq | hgt
    · have hm : (p + q) / 2 ∈ LowerCut.ofRat q := by
        change (p + q) / 2 < q
        linarith
      rw [← h] at hm
      change (p + q) / 2 < p at hm
      linarith
    · exact hpq heq
    · have hm : (p + q) / 2 ∈ LowerCut.ofRat p := by
        change (p + q) / 2 < p
        linarith
      rw [h] at hm
      change (p + q) / 2 < q at hm
      linarith
  map_rel_iff' {p q} := by
    refine ⟨fun h ↦ ?_, fun hpq ↦ (LowerCut.le_iff_subset _ _).2 fun a ha ↦ lt_of_lt_of_le ha hpq⟩
    by_contra! hqp
    have hm : (p + q) / 2 ∈ LowerCut.ofRat p := by
      change (p + q) / 2 < p
      linarith
    have hm' : (p + q) / 2 < q := (LowerCut.le_iff_subset _ _).1 h hm
    linarith

@[simp]
theorem LowerCut.coe_orderEmbeddingRat : ⇑LowerCut.orderEmbeddingRat = LowerCut.ofRat :=
  rfl

/-- Order embedding $q \mapsto \{p \in \mathbb{Q} \mid q < p\}$ of $(\mathbb{Q}, \leq)$ into
$(\mathcal{U}, \leq)$. -/
def UpperCut.orderEmbeddingRat : ℚ ↪o UpperCut where
  toFun := UpperCut.ofRat
  inj' p q h := by
    by_contra hpq
    rcases lt_trichotomy p q with hlt | heq | hgt
    · have hm : (p + q) / 2 ∈ UpperCut.ofRat p := by
        change p < (p + q) / 2
        linarith
      rw [h] at hm
      change q < (p + q) / 2 at hm
      linarith
    · exact hpq heq
    · have hm : (p + q) / 2 ∈ UpperCut.ofRat q := by
        change q < (p + q) / 2
        linarith
      rw [← h] at hm
      change p < (p + q) / 2 at hm
      linarith
  map_rel_iff' {p q} := by
    refine ⟨fun h ↦ ?_, fun hpq ↦ (UpperCut.le_iff_superset _ _).2 fun a ha ↦ lt_of_le_of_lt hpq ha⟩
    by_contra! hqp
    have hm : (p + q) / 2 ∈ UpperCut.ofRat q := by
      change q < (p + q) / 2
      linarith
    have hm' : p < (p + q) / 2 := (UpperCut.le_iff_superset _ _).1 h hm
    linarith

@[simp]
theorem UpperCut.coe_orderEmbeddingRat : ⇑UpperCut.orderEmbeddingRat = UpperCut.ofRat :=
  rfl

/-- The bijection $A \mapsto J(\mathbb{Q} \setminus A)$ from Theorem `\label{ThmOneToOneStructures}`
is an order isomorphism $(\mathcal{L}, \leq) \simeq_o (\mathcal{U}, \leq)$. -/
def lowerCutOrderIsoUpperCut : LowerCut ≃o UpperCut where
  toEquiv := lowerCutEquivUpperCut
  map_rel_iff' {A A'} := by
    refine ⟨fun h ↦ (LowerCut.le_iff_subset _ _).2 fun q hqA ↦ ?_,
      fun h ↦ (UpperCut.le_iff_superset _ _).2 fun q hq ↦ ?_⟩
    · by_contra hqA'
      obtain ⟨q', hq'A, hqq'⟩ := A.no_greatest q hqA
      have hq'_in : q' ∈ lowerCutEquivUpperCut A' := by
        change q' ∈ upperInterior _
        rw [mem_upperInterior]
        exact ⟨q, hqA', hqq'⟩
      have hq'_in' : q' ∈ lowerCutEquivUpperCut A := (UpperCut.le_iff_superset _ _).1 h hq'_in
      change q' ∈ upperInterior _ at hq'_in'
      rw [mem_upperInterior] at hq'_in'
      obtain ⟨b, hb_not, hbq'⟩ := hq'_in'
      exact hb_not (A.downward hbq' hq'A)
    · change q ∈ upperInterior _ at hq ⊢
      rw [mem_upperInterior] at hq ⊢
      obtain ⟨b, hb_not, hbq⟩ := hq
      exact ⟨b, fun hbA ↦ hb_not ((LowerCut.le_iff_subset _ _).1 h hbA), hbq⟩

end OrderEmbeddings

end

end Papers.arxiv_2601_02229
