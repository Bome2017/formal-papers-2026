module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.SignotopeBasics
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# Felsner–Weil Graph Acyclicity, Block-Colored Arrangements, and Linear Extensions

This module formalizes Felsner–Weil Lemma 10 (`felsnerWeilArc_acyclic`), block-colored
pseudoline arrangement signotopes (`BlockColoredArrangement`), the crossing index
`crossingIndex`, monochromatic flip equivalence (`MonochromaticFlipEquiv`), the Figure 4
benchmark (`fig4BlockSignotope`), and the linear extension characterization for Theorem 2 from
Sections 2 and 3 of Sandro M. Roch, *Signotopes Induce Unique Sink Orientations on Grids*
(`arXiv:2604.04097v1`).

## Main declarations

* `Papers.arxiv_2604_04097.LexLt`, `Papers.arxiv_2604_04097.FelsnerWeilArc`,
  `Papers.arxiv_2604_04097.felsnerWeilArc_acyclic`: lexicographic order on finite sets and
  **Felsner–Weil Lemma 10** proving acyclicity of $G_\chi$.
* `Papers.arxiv_2604_04097.plaBlockPartition`,
  `Papers.arxiv_2604_04097.BlockColoredArrangement`: red/blue block partitions and 3-signotope
  arrangements.
* `Papers.arxiv_2604_04097.crossingIndex`, `Papers.arxiv_2604_04097.MonochromaticFlipEquiv`,
  `Papers.arxiv_2604_04097.fig3RefinedIndex`, `Papers.arxiv_2604_04097.fig4BlockSignotope`:
  crossing index, flip equivalence, and the Figures 3–4 benchmark.
* `Papers.arxiv_2604_04097.IsLinearExtensionOf`,
  `Papers.arxiv_2604_04097.AvoidsDoubleCrossings`,
  `Papers.arxiv_2604_04097.avoidsDoubleCrossings_iff_isLinearExtensionOf`: linear extension
  characterization for **Theorem 2**.

## Source correspondence

* Section 2.1, lines 137–158 and Figure 4: `BlockColoredArrangement`, `crossingIndex`,
  `MonochromaticFlipEquiv`, `fig3RefinedIndex`, `fig4BlockSignotope`.
* Section 2.2, lines 183–195:
  `IsLinearExtensionOf`, `AvoidsDoubleCrossings`,
  `avoidsDoubleCrossings_iff_isLinearExtensionOf`.
* Section 3, line 219 (Felsner–Weil Lemma 10): `LexLt`, `FelsnerWeilArc`,
  `felsnerWeilArc_acyclic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset

/-! ### Felsner–Weil graph $G_\chi$ and acyclicity -/

/-- Lexicographic order on finite subsets of $\mathbb{N}$, defined by comparing their increasing
enumerations (`sortedList`). -/
def LexLt (R R' : Finset ℕ) : Prop :=
  List.Lex (· < ·) (sortedList R) (sortedList R')

lemma lexLt_def (R R' : Finset ℕ) :
    LexLt R R' ↔ List.Lex (· < ·) (sortedList R) (sortedList R') := Iff.rfl

private lemma sdiff_eq_singleton_of_card_inter {r : ℕ} {R R' : Finset ℕ}
    (hR : #R = r) (hinter : #(R ∩ R') = r - 1) {x : ℕ} (hx : x ∈ R \ R') :
    R \ R' = {x} := by
  have hpos : 0 < #R := Finset.card_pos.mpr ⟨x, (Finset.mem_sdiff.mp hx).1⟩
  have hsum := Finset.card_sdiff_add_card_inter R R'
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by omega : #(R \ R') = 1)
  have hxz : x = z := Finset.mem_singleton.mp (hz ▸ hx)
  rwa [hxz]

private lemma union_eq_insert_of_sdiff_eq_singleton {R R' : Finset ℕ} {y : ℕ}
    (h : R' \ R = {y}) : R ∪ R' = insert y R := by
  rw [← Finset.union_sdiff_self_eq_union, h, Finset.union_comm, Finset.singleton_union]

private lemma list_lex_iff_lt_of_symmDiff {l₁ l₂ : List ℕ} {x y : ℕ}
    (hl₁ : l₁.Pairwise (· < ·)) (hl₂ : l₂.Pairwise (· < ·))
    (hx₁ : x ∈ l₁) (hx₂ : x ∉ l₂) (hy₂ : y ∈ l₂) (hy₁ : y ∉ l₁)
    (hother : ∀ z, (z ∈ l₁ ∧ z ≠ x) ↔ (z ∈ l₂ ∧ z ≠ y)) :
    List.Lex (· < ·) l₁ l₂ ↔ x < y := by
  induction l₁ generalizing l₂ with
  | nil => exact False.elim (List.not_mem_nil hx₁)
  | cons a l₁' ih =>
    cases l₂ with
    | nil => exact False.elim (List.not_mem_nil hy₂)
    | cons b l₂' =>
      have hl₁_cons := List.pairwise_cons.mp hl₁
      have hl₂_cons := List.pairwise_cons.mp hl₂
      rcases lt_trichotomy a b with hab | h_eq | hba
      · refine ⟨fun _ ↦ ?_, fun _ ↦ List.Lex.rel hab⟩
        have hax : a = x := by
          by_contra hne
          rcases List.mem_cons.mp (((hother a).mp ⟨List.mem_cons_self, hne⟩).1) with h_ab | ha'
          · exact lt_irrefl a (h_ab ▸ hab)
          · exact lt_asymm hab (hl₂_cons.1 a ha')
        have hby : b ≤ y := by
          rcases List.mem_cons.mp hy₂ with h_yb | hy'
          · exact le_of_eq h_yb.symm
          · exact (hl₂_cons.1 y hy').le
        omega
      · subst h_eq
        rw [List.lex_cons_iff]
        have hxa : x ≠ a := fun h ↦ hx₂ (h ▸ List.mem_cons_self)
        have hya : y ≠ a := fun h ↦ hy₁ (h ▸ List.mem_cons_self)
        refine ih hl₁_cons.2 hl₂_cons.2 ((List.mem_cons.mp hx₁).resolve_left hxa)
          (fun h ↦ hx₂ (List.mem_cons_of_mem a h)) ((List.mem_cons.mp hy₂).resolve_left hya)
          (fun h ↦ hy₁ (List.mem_cons_of_mem a h)) (fun z ↦ ⟨fun ⟨hz₁, hzx⟩ ↦ ?_,
            fun ⟨hz₂, hzy⟩ ↦ ?_⟩)
        · obtain ⟨hz₂, hzy⟩ := (hother z).mp ⟨List.mem_cons_of_mem a hz₁, hzx⟩
          exact ⟨(List.mem_cons.mp hz₂).resolve_left (ne_of_gt (hl₁_cons.1 z hz₁)), hzy⟩
        · obtain ⟨hz₁, hzx⟩ := (hother z).mpr ⟨List.mem_cons_of_mem a hz₂, hzy⟩
          exact ⟨(List.mem_cons.mp hz₁).resolve_left (ne_of_gt (hl₂_cons.1 z hz₂)), hzx⟩
      · refine ⟨fun hlex ↦ ?_, fun hxy ↦ False.elim ?_⟩
        · cases hlex with
          | rel hlt => exact False.elim (lt_asymm hba hlt)
          | cons _ => exact False.elim (lt_irrefl a hba)
        · have hby : b = y := by
            by_contra hne
            rcases List.mem_cons.mp (((hother b).mpr ⟨List.mem_cons_self, hne⟩).1) with h_ba | hb'
            · exact lt_irrefl a (h_ba ▸ hba)
            · exact lt_asymm hba (hl₁_cons.1 b hb')
          have hax : a ≤ x := by
            rcases List.mem_cons.mp hx₁ with h_xa | hx'
            · exact le_of_eq h_xa.symm
            · exact (hl₁_cons.1 x hx').le
          omega

/-- When two $r$-subsets $R$ and $R'$ satisfy $|R \cap R'| = r - 1$ with $x \in R \setminus R'$ and
$y \in R' \setminus R$, $R$ is lexicographically smaller than $R'$ if and only if $x < y$. -/
theorem lexLt_iff_lt {r : ℕ} {R R' : Finset ℕ}
    (hR : #R = r) (hR' : #R' = r) (hinter : #(R ∩ R') = r - 1)
    {x y : ℕ} (hx : x ∈ R \ R') (hy : y ∈ R' \ R) :
    LexLt R R' ↔ x < y := by
  have hRR' : R \ R' = {x} := sdiff_eq_singleton_of_card_inter hR hinter hx
  have hR'R : R' \ R = {y} :=
    sdiff_eq_singleton_of_card_inter hR' (by rw [Finset.inter_comm]; exact hinter) hy
  obtain ⟨hxR, hxR'⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyR', hyR⟩ := Finset.mem_sdiff.mp hy
  refine list_lex_iff_lt_of_symmDiff (pairwise_lt_sortedList R) (pairwise_lt_sortedList R')
    (mem_sortedList.mpr hxR) (fun h ↦ hxR' (mem_sortedList.mp h))
    (mem_sortedList.mpr hyR') (fun h ↦ hyR (mem_sortedList.mp h)) (fun z ↦ ?_)
  simp only [mem_sortedList]
  refine ⟨fun ⟨hzR, hzx⟩ ↦ ⟨?_, fun hzy ↦ hyR (hzy ▸ hzR)⟩,
    fun ⟨hzR', hzy⟩ ↦ ⟨?_, fun hzx ↦ hxR' (hzx ▸ hzR')⟩⟩
  · by_contra hnot
    exact hzx (Finset.mem_singleton.mp (hRR' ▸ Finset.mem_sdiff.mpr ⟨hzR, hnot⟩))
  · by_contra hnot
    exact hzy (Finset.mem_singleton.mp (hR'R ▸ Finset.mem_sdiff.mpr ⟨hzR', hnot⟩))

/-- Directed edge relation of the Felsner–Weil graph $G_\chi$ on $r$-subsets (Section 3, line 219):
two $r$-subsets $R, R'$ with $|R \cap R'| = r - 1$ have an edge $R \to R'$ when the unique elements
$x \in R \setminus R'$ and $y \in R' \setminus R$ satisfy either $x < y$ and $\chi(R \cup R') = +$,
or $y < x$ and $\chi(R \cup R') = -$. -/
def FelsnerWeilArc (r : ℕ) (χ : Finset ℕ → Bool) (R R' : Finset ℕ) : Prop :=
  #R = r ∧ #R' = r ∧ #(R ∩ R') = r - 1 ∧
    ∃ x ∈ R \ R', ∃ y ∈ R' \ R,
      (x < y ∧ χ (R ∪ R') = true) ∨ (y < x ∧ χ (R ∪ R') = false)

lemma felsnerWeilArc_def (r : ℕ) (χ : Finset ℕ → Bool) (R R' : Finset ℕ) :
    FelsnerWeilArc r χ R R' ↔
      #R = r ∧ #R' = r ∧ #(R ∩ R') = r - 1 ∧
        ∃ x ∈ R \ R', ∃ y ∈ R' \ R,
          (x < y ∧ χ (R ∪ R') = true) ∨ (y < x ∧ χ (R ∪ R') = false) := Iff.rfl

/-- Equivalence between `FelsnerWeilArc` and the lexicographic orientation definition on line 219:
an edge is oriented from the lexicographically smaller to the lexicographically larger $r$-subset
when $\chi(R \cup R') = +$, and reversed when $\chi(R \cup R') = -$. -/
theorem felsnerWeilArc_iff_lexLt (r : ℕ) (χ : Finset ℕ → Bool) (R R' : Finset ℕ) :
    FelsnerWeilArc r χ R R' ↔
      #R = r ∧ #R' = r ∧ #(R ∩ R') = r - 1 ∧
        ∃ x ∈ R \ R', ∃ y ∈ R' \ R,
          (LexLt R R' ∧ χ (R ∪ R') = true) ∨ (LexLt R' R ∧ χ (R ∪ R') = false) := by
  refine ⟨fun ⟨hR, hR', hinter, x, hx, y, hy, hor⟩ ↦ ⟨hR, hR', hinter, x, hx, y, hy, ?_⟩,
    fun ⟨hR, hR', hinter, x, hx, y, hy, hor⟩ ↦ ⟨hR, hR', hinter, x, hx, y, hy, ?_⟩⟩
  · rwa [lexLt_iff_lt hR hR' hinter hx hy,
      lexLt_iff_lt hR' hR (by rw [Finset.inter_comm]; exact hinter) hy hx]
  · rwa [lexLt_iff_lt hR hR' hinter hx hy,
      lexLt_iff_lt hR' hR (by rw [Finset.inter_comm]; exact hinter) hy hx] at hor

/-- Potential function on $r$-subsets partitioning vertices of $G_\chi$ relative to the maximum
element $m = \max U$ into $\mathcal{V}_0^+$ (`0`), $\mathcal{V}_1$ (`1`), and $\mathcal{V}_0^-$
(`2`). -/
private def partIdx (χ : Finset ℕ → Bool) (m : ℕ) (R : Finset ℕ) : ℕ :=
  if m ∈ R then 1
  else if χ (insert m R) = true then 0
  else 2

private lemma sublist_signSeq_of_lt_lt (χ : Finset ℕ → Bool) {B : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hab : a < b) (hbc : b < c) :
    [χ (B.erase a), χ (B.erase b), χ (B.erase c)].Sublist (signSeq χ B) := by
  rw [signSeq_eq_map_sortedList]
  have hsub : [a, b, c].Sublist (sortedList B) :=
    pairwise_lt_sublist_of_subset (by simp [hab, hbc, hab.trans hbc]) (pairwise_lt_sortedList B)
      (by simp [ha, hb, hc])
  exact hsub.map (fun z ↦ χ (B.erase z))

private lemma partIdx_mono_of_felsnerWeilArc {r : ℕ} {U : Finset ℕ} {χ : Finset ℕ → Bool}
    (hχ : IsSignotope (r + 1) U χ) {m : ℕ} (hmU : m ∈ U) (hmax : ∀ u ∈ U, u ≤ m)
    {R R' : Finset ℕ} (hRU : R ⊆ U) (hR'U : R' ⊆ U) (harc : FelsnerWeilArc r χ R R') :
    partIdx χ m R ≤ partIdx χ m R' := by
  obtain ⟨hR, hR', hinter, x, hx, y, hy, hor⟩ := harc
  have hRR' : R \ R' = {x} := sdiff_eq_singleton_of_card_inter hR hinter hx
  have hR'R : R' \ R = {y} :=
    sdiff_eq_singleton_of_card_inter hR' (by rw [Finset.inter_comm]; exact hinter) hy
  have hunionR : R ∪ R' = insert y R := union_eq_insert_of_sdiff_eq_singleton hR'R
  have hunionR' : R ∪ R' = insert x R' :=
    Finset.union_comm R R' ▸ union_eq_insert_of_sdiff_eq_singleton hRR'
  obtain ⟨hxR, hxR'⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyR', hyR⟩ := Finset.mem_sdiff.mp hy
  by_cases hmR : m ∈ R
  · by_cases hmR' : m ∈ R'
    · simp [partIdx, hmR, hmR']
    · have hxm : m = x :=
        Finset.mem_singleton.mp (hRR' ▸ Finset.mem_sdiff.mpr ⟨hmR, hmR'⟩)
      have hym : y < x := by
        have := hmax y (hR'U hyR')
        have : y ≠ m := fun h ↦ hmR' (h ▸ hyR')
        omega
      have hchi : χ (R ∪ R') = false :=
        hor.elim (fun h ↦ False.elim (lt_asymm h.1 hym)) And.right
      rw [hunionR', ← hxm] at hchi
      simp [partIdx, hmR, hmR', hchi]
  · by_cases hmR' : m ∈ R'
    · have hym : m = y :=
        Finset.mem_singleton.mp (hR'R ▸ Finset.mem_sdiff.mpr ⟨hmR', hmR⟩)
      have hxm : x < y := by
        have := hmax x (hRU hxR)
        have : x ≠ m := fun h ↦ hmR (h ▸ hxR)
        omega
      have hchi : χ (R ∪ R') = true :=
        hor.elim And.right (fun h ↦ False.elim (lt_asymm hxm h.1))
      rw [hunionR, ← hym] at hchi
      simp [partIdx, hmR, hmR', hchi]
    · by_cases hchiR : χ (insert m R) = true
      · simp [partIdx, hmR, hmR', hchiR]
      · by_cases hchiR' : χ (insert m R') = true
        · exfalso
          have hchiR_false : χ (insert m R) = false := Bool.eq_false_iff.mpr hchiR
          let B : Finset ℕ := insert m (R ∪ R')
          have hBU : B ⊆ U :=
            Finset.insert_subset_iff.mpr ⟨hmU, Finset.union_subset hRU hR'U⟩
          have hmRR' : m ∉ R ∪ R' := by simp [hmR, hmR']
          have hcardB : #B = r + 1 + 1 := by
            rw [Finset.card_insert_of_notMem hmRR', hunionR, Finset.card_insert_of_notMem hyR, hR]
          have hmono : IsMonotoneSignSeq (signSeq χ B) := hχ B hBU hcardB
          have hxB : x ∈ B := Finset.mem_insert_of_mem (Finset.mem_union_left R' hxR)
          have hyB : y ∈ B := Finset.mem_insert_of_mem (Finset.mem_union_right R hyR')
          have hmB : m ∈ B := Finset.mem_insert_self m (R ∪ R')
          have hxm : x < m := lt_of_le_of_ne (hmax x (hRU hxR)) (fun h ↦ hmR (h ▸ hxR))
          have hym : y < m := lt_of_le_of_ne (hmax y (hR'U hyR')) (fun h ↦ hmR' (h ▸ hyR'))
          have herase_m : B.erase m = R ∪ R' := Finset.erase_insert hmRR'
          have herase_y : B.erase y = insert m R := by
            have hB : B = insert y (insert m R) := by
              change insert m (R ∪ R') = insert y (insert m R)
              rw [hunionR, Finset.insert_comm]
            rw [hB, Finset.erase_insert (by simp [hyR, ne_of_lt hym])]
          have herase_x : B.erase x = insert m R' := by
            have hB : B = insert x (insert m R') := by
              change insert m (R ∪ R') = insert x (insert m R')
              rw [hunionR', Finset.insert_comm]
            rw [hB, Finset.erase_insert (by simp [hxR', ne_of_lt hxm])]
          rcases hor with ⟨hxy, hchiU⟩ | ⟨hyx, hchiU⟩
          · have hsub := sublist_signSeq_of_lt_lt χ hxB hyB hmB hxy hym
            rw [herase_x, herase_y, herase_m, hchiR', hchiR_false, hchiU] at hsub
            exact not_isMonotoneSignSeq_of_sublist_alt (by decide) hsub hmono
          · have hsub := sublist_signSeq_of_lt_lt χ hyB hxB hmB hyx hxm
            rw [herase_y, herase_x, herase_m, hchiR_false, hchiR', hchiU] at hsub
            exact not_isMonotoneSignSeq_of_sublist_alt (by decide) hsub hmono
        · simp [partIdx, hmR, hmR', hchiR, hchiR']

private lemma transGen_first {α : Type*} {Rel : α → α → Prop} {a b : α}
    (h : Relation.TransGen Rel a b) : ∃ c, Rel a c := by
  induction h with
  | single hab => exact ⟨_, hab⟩
  | tail _ _ ih => exact ih

private lemma transGen_map {α β : Type*} {R₁ : α → α → Prop} {R₂ : β → β → Prop}
    (f : α → β) (hf : ∀ a b, R₁ a b → R₂ (f a) (f b)) {a b : α}
    (h : Relation.TransGen R₁ a b) : Relation.TransGen R₂ (f a) (f b) := by
  induction h with
  | single hab => exact Relation.TransGen.single (hf _ _ hab)
  | tail _ hbc ih => exact Relation.TransGen.tail ih (hf _ _ hbc)

private lemma transGen_le_of_mono {α : Type*} {Rel : α → α → Prop} {f : α → ℕ}
    (hmono : ∀ a b, Rel a b → f a ≤ f b) {a b : α} (h : Relation.TransGen Rel a b) :
    f a ≤ f b := by
  induction h with
  | single hab => exact hmono _ _ hab
  | tail _ hcb ih => exact ih.trans (hmono _ _ hcb)

private lemma transGen_level_of_mono {α : Type*} {Rel : α → α → Prop} {f : α → ℕ}
    (hmono : ∀ a b, Rel a b → f a ≤ f b) {a b : α} (h : Relation.TransGen Rel a b)
    (hba : f b ≤ f a) :
    Relation.TransGen (fun x y ↦ f x = f a ∧ f y = f a ∧ Rel x y) a b := by
  induction h with
  | single hab =>
    have := hmono _ _ hab
    exact Relation.TransGen.single ⟨rfl, by omega, hab⟩
  | @tail c d hac hcd ih =>
    have := transGen_le_of_mono hmono hac
    have := hmono _ _ hcd
    exact Relation.TransGen.tail (ih (by omega)) ⟨by omega, by omega, hcd⟩

private lemma felsnerWeilArc_erase_of_mem {r : ℕ} {χ : Finset ℕ → Bool} {m : ℕ}
    {A B : Finset ℕ} (hmA : m ∈ A) (hmB : m ∈ B) (harc : FelsnerWeilArc r χ A B) :
    FelsnerWeilArc (r - 1) (contractSignotope χ {m}) (A.erase m) (B.erase m) := by
  obtain ⟨hA, hB, hinter, x, hx, y, hy, hor⟩ := harc
  obtain ⟨hxA, hxB⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyB, hyA⟩ := Finset.mem_sdiff.mp hy
  refine ⟨by rw [Finset.card_erase_of_mem hmA, hA], by rw [Finset.card_erase_of_mem hmB, hB],
    ?_, x, ?_, y, ?_, ?_⟩
  · have hinter_erase : A.erase m ∩ B.erase m = (A ∩ B).erase m := by
      ext z; simp only [Finset.mem_inter, Finset.mem_erase]; grind
    rw [hinter_erase, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hmA, hmB⟩), hinter]
  · rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_erase]
    exact ⟨⟨fun h ↦ hxB (h ▸ hmB), hxA⟩, fun h ↦ hxB h.2⟩
  · rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_erase]
    exact ⟨⟨fun h ↦ hyA (h ▸ hmA), hyB⟩, fun h ↦ hyA h.2⟩
  · have hunion : (A.erase m ∪ B.erase m) ∪ {m} = A ∪ B := by
      rw [← Finset.erase_union_distrib, Finset.union_comm, Finset.singleton_union,
        Finset.insert_erase (Finset.mem_union_left B hmA)]
    simpa only [contractSignotope_apply, hunion] using hor

/-- **Felsner–Weil Lemma 10** (`\cite[Lemma 10]{felsnerWeil01}`, Section 3, line 219):
For any $(r + 1)$-signotope $\chi$ on a finite ground set $U \subseteq \mathbb{N}$, the Felsner–Weil
directed graph $G_\chi$ on $r$-subsets of $U$ is acyclic. -/
theorem felsnerWeilArc_acyclic {r : ℕ} {U : Finset ℕ} {χ : Finset ℕ → Bool}
    (hχ : IsSignotope (r + 1) U χ) {R : Finset ℕ} (hR : R ⊆ U) :
    ¬Relation.TransGen (fun A B ↦ A ⊆ U ∧ B ⊆ U ∧ FelsnerWeilArc r χ A B) R R := by
  generalize hn : #U = n
  induction n generalizing r U χ R with
  | zero =>
    intro hcyc
    have hR0 : R = ∅ := Finset.subset_empty.mp (Finset.card_eq_zero.mp hn ▸ hR)
    obtain ⟨_, _, _, _, _, _, x, hx, _⟩ := transGen_first hcyc
    exact Finset.notMem_empty x (hR0 ▸ (Finset.mem_sdiff.mp hx).1)
  | succ n ih =>
    intro hcyc
    have hUnonempty : U.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℕ := U.max' hUnonempty
    have hmU : m ∈ U := Finset.max'_mem U hUnonempty
    have hmax : ∀ u ∈ U, u ≤ m := fun u hu ↦ Finset.le_max' U u hu
    let U' : Finset ℕ := U.erase m
    have hcardU' : #U' = n := by rw [Finset.card_erase_of_mem hmU, hn]; rfl
    have hU'sub : U' ⊆ U := Finset.erase_subset m U
    have hmono : ∀ A B, (A ⊆ U ∧ B ⊆ U ∧ FelsnerWeilArc r χ A B) →
        partIdx χ m A ≤ partIdx χ m B :=
      fun _ _ ⟨hA, hB, harc⟩ ↦ partIdx_mono_of_felsnerWeilArc hχ hmU hmax hA hB harc
    have hlevel := transGen_level_of_mono hmono hcyc le_rfl
    by_cases hmR : m ∈ R
    · have hpR : partIdx χ m R = 1 := by simp [partIdx, hmR]
      have hr : 1 ≤ r := by
        obtain ⟨_, _, _, hcardR, _⟩ := transGen_first hcyc
        have : 0 < #R := Finset.card_pos.mpr ⟨m, hmR⟩
        omega
      have hlift : Relation.TransGen
          (fun A B ↦ A ⊆ U' ∧ B ⊆ U' ∧
            FelsnerWeilArc (r - 1) (contractSignotope χ {m}) A B)
          (R.erase m) (R.erase m) := by
        refine transGen_map (fun A : Finset ℕ ↦ A.erase m) ?_ hlevel
        rintro A B ⟨hpA, hpB, hAU, hBU, harc⟩
        have hmA : m ∈ A := by
          by_contra hnot; rw [hpR] at hpA
          by_cases hchi : χ (insert m A) = true <;> simp [partIdx, hnot, hchi] at hpA
        have hmB : m ∈ B := by
          by_contra hnot; rw [hpR] at hpB
          by_cases hchi : χ (insert m B) = true <;> simp [partIdx, hnot, hchi] at hpB
        exact ⟨Finset.erase_subset_erase m hAU, Finset.erase_subset_erase m hBU,
          felsnerWeilArc_erase_of_mem hmA hmB harc⟩
      have hχ' : IsSignotope (r - 1 + 1) U' (contractSignotope χ {m}) := by
        have hχ_eq : IsSignotope ((r - 1 + 1) + #{m}) U χ := by
          simpa [Nat.sub_add_cancel hr] using hχ
        exact hχ_eq.contract (Finset.singleton_subset_iff.mpr hmU) hU'sub
          (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase m U))
      exact ih hχ' (Finset.erase_subset_erase m hR) hcardU' hlift
    · have hpR : partIdx χ m R ≠ 1 := by
        by_cases hchi : χ (insert m R) = true <;> simp [partIdx, hmR, hchi]
      have hcyc' : Relation.TransGen (fun A B ↦ A ⊆ U' ∧ B ⊆ U' ∧ FelsnerWeilArc r χ A B) R R := by
        refine transGen_map id ?_ hlevel
        rintro A B ⟨hpA, hpB, hAU, hBU, harc⟩
        have hmA : m ∉ A := fun hmA ↦ hpR (by simpa [partIdx, hmA] using hpA.symm)
        have hmB : m ∉ B := fun hmB ↦ hpR (by simpa [partIdx, hmB] using hpB.symm)
        exact ⟨Finset.subset_erase.mpr ⟨hAU, hmA⟩, Finset.subset_erase.mpr ⟨hBU, hmB⟩, harc⟩
      exact ih (hχ.mono hU'sub) (Finset.subset_erase.mpr ⟨hR, hmR⟩) hcardU' hcyc'


/-- The red pseudoline block $\{1, \ldots, r\}$ of a block-colored pseudoline arrangement
(Section 2.1, line 137). -/
def redBlock (r : ℕ) : Finset ℕ := Finset.Icc 1 r

theorem redBlock_def (r : ℕ) : redBlock r = Finset.Icc 1 r := rfl

/-- The blue pseudoline block $\{r + 1, \ldots, r + b\}$ of a block-colored pseudoline arrangement
(Section 2.1, line 137). -/
def blueBlock (r b : ℕ) : Finset ℕ := Finset.Icc (r + 1) (r + b)

theorem blueBlock_def (r b : ℕ) : blueBlock r b = Finset.Icc (r + 1) (r + b) := rfl

@[simp] theorem card_redBlock (r : ℕ) : #(redBlock r) = r := by simp [redBlock]
@[simp] theorem card_blueBlock (r b : ℕ) : #(blueBlock r b) = b := by simp [blueBlock]

/-- The ordered 2-block partition $(\{1, \ldots, r\}, \{r + 1, \ldots, r + b\})$ of
$\{1, \ldots, r + b\}$ into $r \ge 1$ red and $b \ge 1$ blue pseudolines (Section 2.1, line 137 &
Section 3, line 202). -/
def plaBlockPartition (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) : BlockPartition 2 where
  blocks := ![redBlock r, blueBlock r b]
  nonempty i := by
    fin_cases i
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩
    · exact ⟨r + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  block_lt {i j} hij c hc c' hc' := by
    fin_cases i <;> fin_cases j
    · exact False.elim (lt_irrefl _ hij)
    · dsimp [redBlock, blueBlock] at hc hc'; rw [Finset.mem_Icc] at hc hc'; omega
    · exact False.elim (not_lt_of_gt (by decide : (0 : Fin 2) < 1) hij)
    · exact False.elim (lt_irrefl _ hij)

@[simp] theorem plaBlockPartition_groundSet (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) :
    (plaBlockPartition r b hr hb).groundSet = Finset.Icc 1 (r + b) := by
  ext x
  simp only [BlockPartition.mem_groundSet, Fin.exists_fin_two, plaBlockPartition,
    Matrix.cons_val_zero, Matrix.cons_val_one, redBlock, blueBlock, Finset.mem_Icc]
  omega

/-- A block-colored pseudoline arrangement of $r \ge 1$ red pseudolines $\{1, \ldots, r\}$ and
$b \ge 1$ blue pseudolines $\{r + 1, \ldots, r + b\}$, represented by its triple-orientation
3-signotope $\chi : \mathrm{Finset}\ \mathbb{N} \to \mathrm{Bool}$ on $\{1, \ldots, r + b\}$
(Felsner–Weil Theorem 7, Section 2, lines 128, 137 & Section 3, lines 200–204). -/
@[ext]
structure BlockColoredArrangement (r b : ℕ) where
  /-- There is at least one red pseudoline. -/
  hr : 1 ≤ r
  /-- There is at least one blue pseudoline. -/
  hb : 1 ≤ b
  /-- The triple-orientation sign map $\chi_{\mathcal{A}}$. -/
  chi : Finset ℕ → Bool
  /-- $\chi_{\mathcal{A}}$ is a 3-signotope on $\{1, \ldots, r + b\}$. -/
  isSignotope : IsSignotope 3 (Finset.Icc 1 (r + b)) chi

/-- View a block-colored pseudoline arrangement of $r$ red and $b$ blue pseudolines as a rank-3
block signotope `BlockSignotope 2` on `plaBlockPartition r b`. -/
def BlockColoredArrangement.toBlockSignotope {r b : ℕ}
    (A : BlockColoredArrangement r b) : BlockSignotope 2 where
  toBlockPartition := plaBlockPartition r b A.hr A.hb
  chi := A.chi
  isSignotope := by rw [plaBlockPartition_groundSet]; exact A.isSignotope

/-- The crossing index $\mathrm{cri}_{\mathcal{A}}(p, q) = (x, y)$ of a red pseudoline
$p \in A.\mathrm{blocks}\ 0$ and a blue pseudoline $q \in A.\mathrm{blocks}\ 1$ (Section 2.1,
lines 151–158 & Section 3, line 200). -/
def crossingIndex (A : BlockSignotope 2) (p q : ℕ) : ℕ × ℕ :=
  (#{q' ∈ A.blocks 1 | q' < q ∧ A.chi {p, q', q} = true} +
     #{q' ∈ A.blocks 1 | q < q' ∧ A.chi {p, q, q'} = false},
   #{p' ∈ A.blocks 0 | p' < p ∧ A.chi {p', p, q} = true} +
     #{p' ∈ A.blocks 0 | p < p' ∧ A.chi {p, p', q} = false})

theorem crossingIndex_def (A : BlockSignotope 2) (p q : ℕ) :
    crossingIndex A p q =
      (#{q' ∈ A.blocks 1 | q' < q ∧ A.chi {p, q', q} = true} +
         #{q' ∈ A.blocks 1 | q < q' ∧ A.chi {p, q, q'} = false},
       #{p' ∈ A.blocks 0 | p' < p ∧ A.chi {p', p, q} = true} +
         #{p' ∈ A.blocks 0 | p < p' ∧ A.chi {p, p', q} = false}) := rfl

/-- A 3-element subset $T$ is a heterochromatic triple for a 2-block partition $P$ if it consists
either of two red elements and one blue element, or of one red element and two blue elements
(Section 2.1, lines 139–140 & Section 3, line 200). -/
def IsHeterochromaticTriple (P : BlockPartition 2) (T : Finset ℕ) : Prop :=
  (∃ p₁ ∈ P.blocks 0, ∃ p₂ ∈ P.blocks 0, ∃ q ∈ P.blocks 1, p₁ < p₂ ∧ T = {p₁, p₂, q}) ∨
    (∃ p ∈ P.blocks 0, ∃ q₁ ∈ P.blocks 1, ∃ q₂ ∈ P.blocks 1, q₁ < q₂ ∧ T = {p, q₁, q₂})

/-- Two rank-3 block signotopes $A_1, A_2$ are equivalent up to monochromatic triangle flips if
they have the same block partition and agree on all heterochromatic triples (Section 2.1,
lines 139–140 & Section 3, line 200). -/
def MonochromaticFlipEquiv (A₁ A₂ : BlockSignotope 2) : Prop :=
  A₁.toBlockPartition = A₂.toBlockPartition ∧
    ∀ T, IsHeterochromaticTriple A₁.toBlockPartition T → A₁.chi T = A₂.chi T

/-- The concrete $5 \times 5$ refined index table from Figure 3(b) (`\label{fig:pla2uso:uso}`,
Section 2, lines 157–158 & 175–180). -/
def fig3RefinedIndex : Fin 5 → Fin 5 → Fin 2 → ℕ
  | 0, 0 => ![4, 2] | 0, 1 => ![0, 0] | 0, 2 => ![2, 1] | 0, 3 => ![4, 4] | 0, 4 => ![4, 3]
  | 1, 0 => ![1, 4] | 1, 1 => ![1, 0] | 1, 2 => ![0, 2] | 1, 3 => ![0, 3] | 1, 4 => ![0, 1]
  | 2, 0 => ![3, 2] | 2, 1 => ![2, 0] | 2, 2 => ![3, 1] | 2, 3 => ![3, 4] | 2, 4 => ![3, 3]
  | 3, 0 => ![2, 3] | 3, 1 => ![3, 0] | 3, 2 => ![1, 1] | 3, 3 => ![2, 4] | 3, 4 => ![1, 2]
  | 4, 0 => ![0, 4] | 4, 1 => ![4, 0] | 4, 2 => ![4, 1] | 4, 3 => ![1, 3] | 4, 4 => ![2, 2]

/-- Helper evaluating the triple sign on sorted triples $(a, b, c)$ of $\{1, \ldots, 10\}$ for the
Figure 4(a) block-colored pseudoline arrangement. -/
def fig4TripleSign (a b c : ℕ) : Bool :=
  if h1 : 1 ≤ a ∧ a < b ∧ b ≤ 5 ∧ 6 ≤ c ∧ c ≤ 10 then
    decide (fig3RefinedIndex ⟨c - 6, by omega⟩ ⟨a - 1, by omega⟩ 1 <
      fig3RefinedIndex ⟨c - 6, by omega⟩ ⟨b - 1, by omega⟩ 1)
  else if h2 : 1 ≤ a ∧ a ≤ 5 ∧ 6 ≤ b ∧ b < c ∧ c ≤ 10 then
    decide (fig3RefinedIndex ⟨b - 6, by omega⟩ ⟨a - 1, by omega⟩ 0 <
      fig3RefinedIndex ⟨c - 6, by omega⟩ ⟨a - 1, by omega⟩ 0)
  else if b ≤ 5 then decide (2 ≤ a ∨ (a = 1 ∧ b = 4 ∧ c = 5))
  else decide ((a = 6 ∧ b = 7) ∨ (a ≠ 7 ∧ b = 9 ∧ c = 10))

/-- The 3-signotope sign map $\chi$ of the Figure 4(a) block-colored pseudoline arrangement of 5
red pseudolines $\{1, \ldots, 5\}$ and 5 blue pseudolines $\{6, \ldots, 10\}$. -/
def fig4Chi (T : Finset ℕ) : Bool :=
  match ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ).filter (· ∈ T) with
  | [a, b, c] => fig4TripleSign a b c
  | _ => false

/-- The monochromatic-flip variant of `fig4Chi` obtained by flipping $\{2, 3, 4\}$. -/
def fig4ChiFlip (T : Finset ℕ) : Bool := if T = {2, 3, 4} then !fig4Chi T else fig4Chi T

private lemma length_eq_four_iff {α : Type*} {l : List α} :
    l.length = 4 ↔ ∃ a₁ a₂ a₃ a₄, l = [a₁, a₂, a₃, a₄] := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, _, _, h⟩ ↦ by rw [h]; rfl⟩
  rcases l with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, _ | _⟩⟩⟩⟩ <;> simp_all

theorem isSignotope_three_of_forall_quad (U : Finset ℕ) (χ : Finset ℕ → Bool)
    (h : ∀ a₁ ∈ U, ∀ a₂ ∈ U, ∀ a₃ ∈ U, ∀ a₄ ∈ U, a₁ < a₂ → a₂ < a₃ → a₃ < a₄ →
      IsMonotoneSignSeq [χ {a₂, a₃, a₄}, χ {a₁, a₃, a₄}, χ {a₁, a₂, a₄}, χ {a₁, a₂, a₃}]) :
    IsSignotope 3 U χ := by
  intro A hAU hcard
  have hlen : (sortedList A).length = 4 := (length_sortedList A).trans hcard
  rcases length_eq_four_iff.mp hlen with ⟨a₁, a₂, a₃, a₄, hlist⟩
  have hpw := pairwise_lt_sortedList A; rw [hlist] at hpw
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true,
    List.Pairwise.nil, and_true] at hpw
  obtain ⟨⟨h₁₂, _, _⟩, ⟨h₂₃, _⟩, h₃₄⟩ := hpw
  have hA : A = {a₁, a₂, a₃, a₄} := by rw [← sortedList_toFinset A, hlist]; ext x; simp
  have hmem : ∀ x ∈ ({a₁, a₂, a₃, a₄} : Finset ℕ), x ∈ U := hA ▸ hAU
  rw [hA, signSeq_quad χ h₁₂ h₂₃ h₃₄]
  exact h a₁ (hmem a₁ (by simp)) a₂ (hmem a₂ (by simp))
    a₃ (hmem a₃ (by simp)) a₄ (hmem a₄ (by simp)) h₁₂ h₂₃ h₃₄

/-- `fig4Chi` is a 3-signotope on $\{1, \ldots, 10\}$. -/
theorem isSignotope_fig4Chi : IsSignotope 3 (Finset.Icc 1 10) fig4Chi := by
  apply isSignotope_three_of_forall_quad; decide

/-- `fig4ChiFlip` is a 3-signotope on $\{1, \ldots, 10\}$. -/
theorem isSignotope_fig4ChiFlip : IsSignotope 3 (Finset.Icc 1 10) fig4ChiFlip := by
  apply isSignotope_three_of_forall_quad; decide

/-- The rank-3 block signotope of the Figure 4(a) arrangement of 5 red and 5 blue pseudolines. -/
def fig4BlockSignotope : BlockSignotope 2 :=
  BlockColoredArrangement.toBlockSignotope (r := 5) (b := 5)
    { hr := by decide, hb := by decide, chi := fig4Chi, isSignotope := isSignotope_fig4Chi }

/-- The rank-3 block signotope obtained from `fig4BlockSignotope` by a monochromatic red triangle
flip on $\{2, 3, 4\}$. -/
def fig4BlockSignotopeFlip : BlockSignotope 2 :=
  BlockColoredArrangement.toBlockSignotope (r := 5) (b := 5)
    { hr := by decide, hb := by decide, chi := fig4ChiFlip, isSignotope := isSignotope_fig4ChiFlip }

/-- `fig4BlockSignotope` and `fig4BlockSignotopeFlip` are distinct signotopes that are equivalent
up to monochromatic triangle flips (Section 2.1, lines 139–140). -/
theorem monochromaticFlipEquiv_fig4BlockSignotope :
    fig4BlockSignotope.chi {2, 3, 4} ≠ fig4BlockSignotopeFlip.chi {2, 3, 4} ∧
      MonochromaticFlipEquiv fig4BlockSignotope fig4BlockSignotopeFlip := by
  refine ⟨by decide, rfl, fun T hT ↦ ?_⟩
  have hne : T ≠ {2, 3, 4} := by
    rintro rfl
    rcases hT with ⟨p₁, _, p₂, _, q, hq, _, hEq⟩ | ⟨p, _, q₁, hq₁, q₂, _, _, hEq⟩
    · have hq_mem : q ∈ ({2, 3, 4} : Finset ℕ) := hEq ▸ by simp
      have hq_blue : q ∈ Finset.Icc 6 10 := hq
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hq_mem hq_blue; omega
    · have hq₁_mem : q₁ ∈ ({2, 3, 4} : Finset ℕ) := hEq ▸ by simp
      have hq₁_blue : q₁ ∈ Finset.Icc 6 10 := hq₁
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hq₁_mem hq₁_blue; omega
  change fig4Chi T = fig4ChiFlip T; simp [fig4ChiFlip, hne]

/-- Every entry of the crossing index table of `fig4BlockSignotope` matches Figure 3(b)
(`fig3RefinedIndex`, Section 2.1, lines 157–158). -/
theorem crossingIndex_fig4BlockSignotope_eq (p q : Fin 5) :
    crossingIndex fig4BlockSignotope (p.1 + 1) (q.1 + 6) =
      (fig3RefinedIndex q p 0, fig3RefinedIndex q p 1) := by revert p q; decide

/-- Concrete crossing index example from Section 2.1, line 158: $\mathrm{cri}_{\mathcal{A}}(1, 6) =
(4, 2)$. -/
theorem crossingIndex_fig4BlockSignotope_one_six :
    crossingIndex fig4BlockSignotope 1 6 = (4, 2) := crossingIndex_fig4BlockSignotope_eq 0 0

/-- A boundary labeling $L : \mathrm{Fin}\ n \to \mathbb{N}$ is a linear extension of `prec` if it
is injective and preserves all precedence pairs (Section 2.2, lines 183–195). -/
def IsLinearExtensionOf {n : ℕ} (prec : ℕ → ℕ → Prop) (L : Fin n → ℕ) : Prop :=
  Function.Injective L ∧ ∀ i₁ i₂ : Fin n, prec i₁.1 i₂.1 → L i₁ < L i₂

/-- A boundary labeling $L : \mathrm{Fin}\ n \to \mathbb{N}$ of curves avoids double crossings when
completing the arrangement outside the grid if it is injective and no two curves $i_1 < i_2$ with
$\mathrm{prec}\ i_1\ i_2$ are assigned reversed labels $L(i_2) < L(i_1)$ (Section 2.2,
lines 187–195). -/
def AvoidsDoubleCrossings {n : ℕ} (prec : ℕ → ℕ → Prop) (L : Fin n → ℕ) : Prop :=
  Function.Injective L ∧ ∀ i₁ i₂ : Fin n, i₁ < i₂ → ¬(prec i₁.1 i₂.1 ∧ L i₂ < L i₁)

/-- **Theorem 2 (Linear Extension Characterization of Valid Curve Identifications)**
(`\label{thm:felsner_gaertner_tschirschnitz_bij}`, Section 2.2, lines 183–195):
For any precedence relation `prec` ordered compatibly with index order
($\mathrm{prec}\ i_1\ i_2 \Rightarrow i_1 < i_2$, such as `bluePrec O S₀` and `redPrec O S₀`), a
boundary labeling $L : \mathrm{Fin}\ n \to \mathbb{N}$ avoids double crossings when completing the
grid curves outside the grid if and only if $L$ is a linear extension of `prec`. -/
theorem avoidsDoubleCrossings_iff_isLinearExtensionOf {n : ℕ}
    {prec : ℕ → ℕ → Prop} (hord : ∀ i₁ i₂, prec i₁ i₂ → i₁ < i₂) (L : Fin n → ℕ) :
    AvoidsDoubleCrossings prec L ↔ IsLinearExtensionOf prec L := by
  refine ⟨fun ⟨hinj, hno⟩ ↦ ⟨hinj, fun i₁ i₂ hprec ↦ ?_⟩,
    fun ⟨hinj, hlin⟩ ↦ ⟨hinj, fun i₁ i₂ _ ⟨hprec, hlt⟩ ↦ lt_asymm (hlin i₁ i₂ hprec) hlt⟩⟩
  have hij : i₁ < i₂ := hord i₁.1 i₂.1 hprec
  rcases lt_trichotomy (L i₁) (L i₂) with hlt | hEq | hgt
  · exact hlt
  · exact False.elim (ne_of_lt hij (hinj hEq))
  · exact False.elim (hno i₁ i₂ hij ⟨hprec, hgt⟩)


end Papers.arxiv_2604_04097
