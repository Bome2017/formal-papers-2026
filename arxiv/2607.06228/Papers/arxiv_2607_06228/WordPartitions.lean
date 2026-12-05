module

/- Source paper attribution (adapted work):
   Creators: Bill Jackson, Shin-ichi Tanigawa
   Title: Symmetric Powers of Matroids
   Source: arXiv:2607.06228 (https://arxiv.org/abs/2607.06228), arXiv math.CO (2026)
   Copyright: Copyright © 2026 Bill Jackson, Shin-ichi Tanigawa
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Distributed without warranties of any kind (CC BY 4.0 Section 5).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source.
   Non-endorsement: Neither the authors nor licensors endorse this adaptation. -/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Multiset.Sort
public import Papers.arxiv_2607_06228.Words

import Mathlib.Data.Fintype.Card
import Mathlib.Order.Prod.Lex.Basic

/-!
# Lexicographic Word Orders, Subset Orders, and Initial-Segment Linear Orders

This module develops the lexicographic order $<_{\mathrm{lex}}$ on unordered $k$-words
`Sym V k` induced by a total order on `V`, the induced lexicographic order on equal-size finite
subsets of `Sym V k`, and initial-segment ($B$-first) linear orders on a finite ground set `V`
used for lex-minimum canonical subsets.

## Main declarations

- Word lexicographic order: `symToSortedList`, `symLexLinearOrder`, `symLexLt`,
  `symLexLt_of_mem_of_forall_lt`.
- Subset lexicographic order: `symSortedWords`, `symFinsetLexLt`, `symSetLexLt`,
  `symFinsetLexLt_of_card_eq_of_forall_lt`, `symSetLexLt_of_ncard_eq_of_forall_lt`.
- Initial-segment orders: `IsFirstSubset`, `isFirstSubset_iff_lt_ncard_iff_mem`,
  `symLexLt_of_isFirstSubset`, `exists_linearOrder_isFirstSubset_of_subset`,
  `exists_linearOrder_isFirstSubset`.
-/

@[expose] public section

open Set Function

namespace Papers.arxiv_2607_06228

section WordLexOrder

variable {V : Type*} {k : ℕ}

/-- The nondecreasing sorted list of letters of an unordered `k`-word `s : Sym V k` under a
linear order on `V`. -/
noncomputable def symToSortedList [LinearOrder V] (s : Sym V k) : List V :=
  (s : Multiset V).sort (· ≤ ·)

lemma coe_symToSortedList [LinearOrder V] (s : Sym V k) :
    ((symToSortedList s : List V) : Multiset V) = (s : Multiset V) :=
  Multiset.sort_eq _ _

@[simp]
lemma mem_symToSortedList [LinearOrder V] {s : Sym V k} {v : V} :
    v ∈ symToSortedList s ↔ v ∈ s :=
  Multiset.mem_sort _

@[simp]
lemma length_symToSortedList [LinearOrder V] (s : Sym V k) :
    (symToSortedList s).length = k :=
  (Multiset.length_sort _).trans Sym.card_coe

lemma pairwise_symToSortedList [LinearOrder V] (s : Sym V k) :
    (symToSortedList s).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

lemma sortedLE_symToSortedList [LinearOrder V] (s : Sym V k) :
    (symToSortedList s).SortedLE :=
  (pairwise_symToSortedList s).sortedLE

lemma symToSortedList_injective [LinearOrder V] :
    Injective (symToSortedList (V := V) (k := k)) := fun s t h ↦ by
  apply Sym.coe_injective
  rw [← coe_symToSortedList s, ← coe_symToSortedList t, h]

@[simp]
lemma symToSortedList_inj [LinearOrder V] {s t : Sym V k} :
    symToSortedList s = symToSortedList t ↔ s = t :=
  symToSortedList_injective.eq_iff

/-- Linear order on `Sym V k` obtained by lifting lexicographic order on sorted letter lists. -/
@[instance_reducible]
noncomputable def symLexLinearOrder (V : Type*) [LinearOrder V] (k : ℕ) :
    LinearOrder (Sym V k) :=
  LinearOrder.lift' (symToSortedList (V := V) (k := k)) symToSortedList_injective

/-- Strict lexicographic order $<_{\mathrm{lex}}$ on `Sym V k` induced by a linear order on
`V`. -/
def symLexLt [LinearOrder V] (s t : Sym V k) : Prop :=
  List.Lex (· < ·) (symToSortedList s) (symToSortedList t)

lemma symLexLt_def [LinearOrder V] (s t : Sym V k) :
    symLexLt s t ↔ List.Lex (· < ·) (symToSortedList s) (symToSortedList t) := Iff.rfl

lemma symLexLt_iff_lt [LinearOrder V] (s t : Sym V k) :
    symLexLt s t ↔ (symLexLinearOrder V k).lt s t :=
  (List.lt_iff_lex_lt _ _).symm

lemma symLexLt_irrefl [LinearOrder V] (s : Sym V k) : ¬ symLexLt s s := by
  rw [symLexLt_iff_lt]
  exact @lt_irrefl (Sym V k) (symLexLinearOrder V k).toPreorder s

lemma symLexLt_trans [LinearOrder V] {a b c : Sym V k}
    (hab : symLexLt a b) (hbc : symLexLt b c) : symLexLt a c := by
  rw [symLexLt_iff_lt] at hab hbc ⊢
  exact @lt_trans (Sym V k) (symLexLinearOrder V k).toPreorder a b c hab hbc

/-- If `e` contains `b` and every letter of `f` exceeds `b`, then `symLexLt e f`. -/
lemma symLexLt_of_mem_of_forall_lt [LinearOrder V] (hk : 1 ≤ k) {e f : Sym V k} {b : V}
    (hb : b ∈ e) (hf : ∀ y ∈ f, b < y) : symLexLt e f := by
  have hle : (symToSortedList e).length = k := length_symToSortedList e
  have hlf : (symToSortedList f).length = k := length_symToSortedList f
  rcases heq : symToSortedList e with - | ⟨a, t₁⟩
  · simp [heq] at hle
    omega
  · rcases hfq : symToSortedList f with - | ⟨b', t₂⟩
    · simp [hfq] at hlf
      omega
    · have hb_list : b ∈ a :: t₁ := by
        rw [← heq]
        exact mem_symToSortedList.mpr hb
      have hsort : List.SortedLE (a :: t₁) := by
        rw [← heq]
        exact sortedLE_symToSortedList e
      have hab : a ≤ b := by
        rcases List.mem_cons.mp hb_list with rfl | hb_t
        · exact le_rfl
        · exact (List.sortedLE_cons.mp hsort).1 b hb_t
      have hb'f : b' ∈ f := by
        rw [← mem_symToSortedList, hfq]
        exact List.mem_cons_self
      have hbb' : b < b' := hf b' hb'f
      rw [symLexLt_def, heq, hfq]
      exact List.Lex.rel (lt_of_le_of_lt hab hbb')

end WordLexOrder

section SubsetLexOrder

private lemma list_lex_of_sortedLT_of_forall_sdiff_lt {α : Type*} [LinearOrder α]
    (l₁ : List α) : ∀ l₂ : List α, l₁.SortedLT → l₂.SortedLT → l₁.length = l₂.length → l₁ ≠ l₂ →
      (∀ e ∈ l₁, e ∉ l₂ → ∀ f ∈ l₂, f ∉ l₁ → e < f) → List.Lex (· < ·) l₁ l₂ := by
  induction l₁ with
  | nil =>
    intro l₂ _ _ hlen hne _
    rcases l₂ with - | ⟨b, t₂⟩
    · exact (hne rfl).elim
    · simp at hlen
  | cons a t₁ ih =>
    intro l₂ hs₁ hs₂ hlen hne hlt
    rcases l₂ with - | ⟨b, t₂⟩
    · simp at hlen
    · rcases lt_trichotomy a b with hab | rfl | hba
      · exact List.Lex.rel hab
      · have ht₁ : t₁.SortedLT := (List.sortedLT_cons.mp hs₁).2
        have ht₂ : t₂.SortedLT := (List.sortedLT_cons.mp hs₂).2
        have hlen' : t₁.length = t₂.length := by simpa using hlen
        have hne' : t₁ ≠ t₂ := fun h ↦ hne (congrArg (List.cons a) h)
        refine List.Lex.cons (ih t₂ ht₁ ht₂ hlen' hne' ?_)
        intro e he₁ he₂ f hf₂ hf₁
        have hea : e ≠ a := fun h ↦ by
          subst h
          exact lt_irrefl e ((List.sortedLT_cons.mp hs₁).1 e he₁)
        have hfa : f ≠ a := fun h ↦ by
          subst h
          exact lt_irrefl f ((List.sortedLT_cons.mp hs₂).1 f hf₂)
        exact hlt e (List.mem_cons_of_mem a he₁) (by simp [hea, he₂])
          f (List.mem_cons_of_mem a hf₂) (by simp [hfa, hf₁])
      · exfalso
        have hb_not_l₁ : b ∉ a :: t₁ := by
          intro hb
          rcases List.mem_cons.mp hb with rfl | hb_t
          · exact lt_irrefl b hba
          · have hab : a < b := (List.sortedLT_cons.mp hs₁).1 b hb_t
            exact lt_asymm hab hba
        classical
        have hex : ∃ e ∈ a :: t₁, e ∉ b :: t₂ := by
          by_contra hsub
          push Not at hsub
          have hsub_fin : (a :: t₁).toFinset ⊆ (b :: t₂).toFinset := fun x hx ↦
            List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
          have hcard_eq : (a :: t₁).toFinset.card = (b :: t₂).toFinset.card := by
            rw [List.toFinset_card_of_nodup hs₁.nodup, List.toFinset_card_of_nodup hs₂.nodup, hlen]
          have heq_fin := Finset.eq_of_subset_of_card_le hsub_fin hcard_eq.ge
          have hb_fin : b ∈ (a :: t₁).toFinset := by
            rw [heq_fin, List.mem_toFinset]
            exact List.mem_cons_self
          exact hb_not_l₁ (List.mem_toFinset.mp hb_fin)
        obtain ⟨e, he₁, he₂⟩ := hex
        have hae : a ≤ e := by
          rcases List.mem_cons.mp he₁ with rfl | he_t
          · exact le_rfl
          · exact ((List.sortedLT_cons.mp hs₁).1 e he_t).le
        have heb : e < b := hlt e he₁ he₂ b List.mem_cons_self hb_not_l₁
        exact lt_asymm (lt_of_le_of_lt hae heb) hba

variable {V : Type*} {k : ℕ}

/-- Words of a finite subset `E : Finset (Sym V k)` listed in increasing `<_lex` order. -/
noncomputable def symSortedWords [LinearOrder V] (E : Finset (Sym V k)) : List (Sym V k) :=
  let _ : LinearOrder (Sym V k) := symLexLinearOrder V k
  E.sort (· ≤ ·)

@[simp]
lemma mem_symSortedWords [LinearOrder V] {E : Finset (Sym V k)} {s : Sym V k} :
    s ∈ symSortedWords E ↔ s ∈ E := by
  let _ : LinearOrder (Sym V k) := symLexLinearOrder V k
  exact Finset.mem_sort (· ≤ ·)

@[simp]
lemma length_symSortedWords [LinearOrder V] (E : Finset (Sym V k)) :
    (symSortedWords E).length = E.card := by
  let _ : LinearOrder (Sym V k) := symLexLinearOrder V k
  exact Finset.length_sort (· ≤ ·)

/-- Induced lexicographic order on finite subsets of `Sym V k` via sorted word lists. -/
def symFinsetLexLt [LinearOrder V] (E F : Finset (Sym V k)) : Prop :=
  List.Lex symLexLt (symSortedWords E) (symSortedWords F)

/-- Induced lexicographic order on finite `Set (Sym V k)` subsets. -/
def symSetLexLt [LinearOrder V] (E F : Set (Sym V k)) (hE : E.Finite) (hF : F.Finite) : Prop :=
  symFinsetLexLt hE.toFinset hF.toFinset

/-- Symmetric-difference criterion for `symFinsetLexLt E F` on distinct equal-card finsets. -/
lemma symFinsetLexLt_of_card_eq_of_forall_lt [LinearOrder V] {E F : Finset (Sym V k)}
    (hcard : E.card = F.card) (hne : E ≠ F)
    (h : ∀ e ∈ E, e ∉ F → ∀ f ∈ F, f ∉ E → symLexLt e f) :
    symFinsetLexLt E F := by
  let _ : LinearOrder (Sym V k) := symLexLinearOrder V k
  have hsE : (symSortedWords E).SortedLT := Finset.sortedLT_sort E
  have hsF : (symSortedWords F).SortedLT := Finset.sortedLT_sort F
  have hlen : (symSortedWords E).length = (symSortedWords F).length := by
    rw [length_symSortedWords, length_symSortedWords, hcard]
  have hnel : symSortedWords E ≠ symSortedWords F := by
    intro heq
    apply hne
    ext s
    rw [← mem_symSortedWords (E := E), heq, mem_symSortedWords]
  have hlt : List.Lex (· < ·) (symSortedWords E) (symSortedWords F) := by
    refine list_lex_of_sortedLT_of_forall_sdiff_lt (symSortedWords E) (symSortedWords F)
      hsE hsF hlen hnel ?_
    intro e heE heF f hfF hfE
    rw [← symLexLt_iff_lt]
    exact h e (mem_symSortedWords.mp heE) (mt mem_symSortedWords.mpr heF)
      f (mem_symSortedWords.mp hfF) (mt mem_symSortedWords.mpr hfE)
  exact List.Lex.imp (fun a b hab ↦ (symLexLt_iff_lt a b).mpr hab) _ _ hlt

/-- Symmetric-difference criterion for `symSetLexLt E F` on distinct equal-card finite sets. -/
lemma symSetLexLt_of_ncard_eq_of_forall_lt [LinearOrder V] {E F : Set (Sym V k)}
    (hE : E.Finite) (hF : F.Finite) (hcard : E.ncard = F.ncard) (hne : E ≠ F)
    (h : ∀ e ∈ E \ F, ∀ f ∈ F \ E, symLexLt e f) :
    symSetLexLt E F hE hF := by
  refine symFinsetLexLt_of_card_eq_of_forall_lt ?_ ?_ ?_
  · rw [← Set.ncard_coe_finset hE.toFinset, ← Set.ncard_coe_finset hF.toFinset,
      hE.coe_toFinset, hF.coe_toFinset, hcard]
  · intro heq
    apply hne
    rw [← hE.coe_toFinset, ← hF.coe_toFinset, heq]
  · intro e heE heF f hfF hfE
    exact h e ⟨hE.mem_toFinset.mp heE, mt hF.mem_toFinset.mpr heF⟩
      f ⟨hF.mem_toFinset.mp hfF, mt hE.mem_toFinset.mpr hfE⟩

end SubsetLexOrder

section FirstSubsetOrder

variable {V : Type*}

/-- A subset `B ⊆ V` is initial (`B`-first) for `<` if every element of `B` precedes every
element outside `B`. -/
def IsFirstSubset [LT V] (B : Set V) : Prop :=
  ∀ ⦃b⦄, b ∈ B → ∀ ⦃y⦄, y ∉ B → b < y

lemma isFirstSubset_def [LT V] (B : Set V) :
    IsFirstSubset B ↔ ∀ ⦃b⦄, b ∈ B → ∀ ⦃y⦄, y ∉ B → b < y := Iff.rfl

/-- On a finite linearly ordered ground set `V`, `IsFirstSubset B` holds iff `B` consists of the
first `B.ncard` elements in the linear order. -/
lemma isFirstSubset_iff_lt_ncard_iff_mem [Finite V] [LinearOrder V] (B : Set V) :
    IsFirstSubset B ↔ ∀ v : V, { w : V | w < v }.ncard < B.ncard ↔ v ∈ B := by
  classical
  cases nonempty_fintype V
  have hBfin : B.Finite := Set.toFinite B
  constructor
  · intro h v
    constructor
    · intro hlt
      by_contra hv
      have hsub : B ⊆ { w : V | w < v } := fun b hb ↦ h hb hv
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    · intro hv
      have hsub : { w : V | w < v } ⊆ B \ {v} := by
        intro w hw
        refine ⟨?_, ne_of_lt hw⟩
        by_contra hwB
        exact lt_asymm hw (h hv hwB)
      have hlt : ({ w : V | w < v } : Set V).ncard ≤ (B \ {v}).ncard :=
        Set.ncard_le_ncard hsub hBfin.sdiff
      have hdiff : (B \ {v}).ncard + 1 = B.ncard := by
        rw [Set.ncard_sdiff_singleton_of_mem hv]
        have hpos := (Set.ncard_pos hBfin).mpr ⟨v, hv⟩
        omega
      omega
  · intro h b hb y hy
    have hlt_b : { w : V | w < b }.ncard < B.ncard := (h b).mpr hb
    have hge_y : B.ncard ≤ { w : V | w < y }.ncard := by
      by_contra hlt
      exact hy ((h y).mp (not_le.mp hlt))
    by_contra hnot
    have hyb : y ≤ b := not_lt.mp hnot
    have hsub : { w : V | w < y } ⊆ { w : V | w < b } := fun w hw ↦ lt_of_lt_of_le hw hyb
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega

/-- Under a `B`-first order, any word containing an element of `B` precedes any word disjoint
from `B`. -/
lemma symLexLt_of_isFirstSubset [LinearOrder V] {k : ℕ} (hk : 1 ≤ k) {B : Set V}
    (hB : IsFirstSubset B) {e f : Sym V k} (he : ∃ b ∈ e, b ∈ B) (hf : ∀ y ∈ f, y ∉ B) :
    symLexLt e f := by
  obtain ⟨b, hbe, hbB⟩ := he
  exact symLexLt_of_mem_of_forall_lt hk hbe fun y hyf ↦ hB hbB (hf y hyf)

/-- For nested subsets `B₁ ⊆ B₂` of a finite type `V`, there exists a linear order on `V` that is
simultaneously `B₁`-first and `B₂`-first. -/
lemma exists_linearOrder_isFirstSubset_of_subset [Finite V] {B₁ B₂ : Set V} (hsub : B₁ ⊆ B₂) :
    ∃ o : LinearOrder V, @IsFirstSubset V o.toLT B₁ ∧ @IsFirstSubset V o.toLT B₂ := by
  classical
  cases nonempty_fintype V
  let e := Fintype.equivFin V
  let score : V → ℕ ×ₗ ℕ := fun v ↦
    toLex (if v ∈ B₁ then 0 else if v ∈ B₂ then 1 else 2, (e v).1)
  have hinj : Injective score := fun u v huv ↦ by
    have hpair : (if u ∈ B₁ then 0 else if u ∈ B₂ then 1 else 2, (e u).1) =
        (if v ∈ B₁ then 0 else if v ∈ B₂ then 1 else 2, (e v).1) :=
      congrArg ofLex huv
    exact e.injective (Fin.ext (Prod.mk.inj hpair).2)
  let o : LinearOrder V := LinearOrder.lift' score hinj
  refine ⟨o, ?_, ?_⟩
  · intro b hb y hy
    change score b < score y
    rw [Prod.Lex.toLex_lt_toLex]
    left
    by_cases hy2 : y ∈ B₂ <;> simp [hb, hy, hy2]
  · intro b hb y hy
    have hy1 : y ∉ B₁ := fun h ↦ hy (hsub h)
    change score b < score y
    rw [Prod.Lex.toLex_lt_toLex]
    left
    by_cases hb1 : b ∈ B₁ <;> simp [hb, hb1, hy, hy1]

/-- Any subset `B` of a finite type `V` admits a `B`-first linear order on `V`. -/
lemma exists_linearOrder_isFirstSubset [Finite V] (B : Set V) :
    ∃ o : LinearOrder V, @IsFirstSubset V o.toLT B := by
  obtain ⟨o, ho, -⟩ := exists_linearOrder_isFirstSubset_of_subset (Subset.refl B)
  exact ⟨o, ho⟩

end FirstSubsetOrder

end Papers.arxiv_2607_06228
