module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna B. Romanowska, Jonathan D. H. Smith,
   Anna Zamojska-Dzienio, "On the intrinsic geometry of polyhedra: Convex polygon coordinates",
   arXiv:2603.08757, https://arxiv.org/abs/2603.08757v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08757.ChordalDecompositions
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Data.Tree.Basic

/-!
# Coproduct Parsing Trees and Catalan Enumeration of Chordal Decompositions

Recursive subpolygon decomposition, gluing inverses, coproduct parsing tree bijections, and
Catalan enumeration of non-crossing chordal decompositions of convex `n`-gons from Section 4.2
(Sections 4.2.1--4.2.3) of Romanowska, Smith, and Zamojska-Dzienio (`arXiv:2603.08757v1`).

## Main declarations

* `Papers.arxiv_2603_08757.ChordalDecomposition.leftDecomp`, `rightDecomp`,
  `left_right_chords_partition`, `mem_edgeSet_fullGraph_leftDecomp`,
  `mem_edgeSet_fullGraph_rightDecomp`, `fullGraph_edge_trichotomy`.
* `Papers.arxiv_2603_08757.ChordalDecomposition.castCongr`, `glueDecomp`,
  `glueDecomp_left_right`, `baseApex_glueDecomp`, `leftDecomp_glueDecomp`,
  `rightDecomp_glueDecomp`.
* `Papers.arxiv_2603_08757.ChordalDecomposition.toBinaryTree`, `numNodes_toBinaryTree`,
  `ofBinaryTree`, `toBinaryTree_ofBinaryTree`, `ofBinaryTree_toBinaryTree`.
* `Papers.arxiv_2603_08757.parsingTree`, `parsingTree_three`, `card_chordalDecomposition`.

## Source correspondence

* `arXiv:2603.08757v1` (`BACPCem_4.tex`, Sections 4.2.1--4.2.3):
  `\label{SSS:ChDePaTr}`, `\label{E:rechordt}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_08757

open Finset SimpleGraph

namespace ChordalDecomposition

private lemma val_one_fin {m : ℕ} : (1 : Fin (m + 3)).val = 1 := by
  rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)

private lemma sym2_map_isDiag_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (e : Sym2 α) : (e.map f).IsDiag ↔ e.IsDiag := by
  induction e using Sym2.ind with | _ a b => simp [Sym2.mk_isDiag_iff, hf.eq_iff]

/-! ### Subpolygon Chord Partition and Induced Decompositions -/

private lemma leftSub_isChord_iff {m : ℕ} {d : Fin (m + 3)} (hd : 1 < d.val)
    (e : Sym2 (Fin (m + 4 - d.val))) :
    IsPolygonChord e ↔
      e.map (leftSubVert d) ≠ s(0, d) ∧ IsPolygonChord (e.map (leftSubVert d)) := by
  suffices ∀ a b : Fin (m + 4 - d.val), a < b → (IsPolygonChord s(a, b) ↔
      s(leftSubVert d a, leftSubVert d b) ≠ s(0, d) ∧
        IsPolygonChord s(leftSubVert d a, leftSubVert d b)) by
    induction e using Sym2.ind with | _ a b =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact this a b hab
      · simp [isPolygonChord_iff]
      · rw [Sym2.eq_swap (a := a), Sym2.map_mk]; exact this b a hba
  intro a b hab
  have ha := a.isLt; have hb := b.isLt; have hdlt := d.isLt; have hlt : a.val < b.val := hab
  by_cases hdm : d.val = m + 2
  · refine ⟨fun h ↦ (not_isPolygonChord_of_le_three (by omega) _ h).elim, fun ⟨hne, _⟩ ↦ ?_⟩
    exfalso; apply hne; apply congrArg₂ Sym2.mk <;>
      (ext; simp only [val_leftSubVert, Fin.val_zero]; split_ifs <;> omega)
  · rw [isPolygonChord_mk_iff_of_lt (by omega) hab,
      isPolygonChord_mk_iff_of_lt (by omega) (leftSubVert_strictMono (by omega) hab)]
    have hne : s(leftSubVert d a, leftSubVert d b) ≠ s(0, d) ↔ ¬ (a.val = 0 ∧ b.val = 1) := by
      rw [ne_eq, Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
      simp only [val_leftSubVert, Fin.val_zero]; split_ifs <;> omega
    rw [hne]; simp only [val_leftSubVert]; split_ifs <;> omega

private lemma rightSub_isChord_iff {m : ℕ} {d : Fin (m + 3)} (hd : 1 < d.val)
    (e : Sym2 (Fin d.val)) :
    IsPolygonChord e ↔
      e.map (rightSubVert d) ≠ s(1, d) ∧ IsPolygonChord (e.map (rightSubVert d)) := by
  suffices ∀ a b : Fin d.val, a < b → (IsPolygonChord s(a, b) ↔
      s(rightSubVert d a, rightSubVert d b) ≠ s(1, d) ∧
        IsPolygonChord s(rightSubVert d a, rightSubVert d b)) by
    induction e using Sym2.ind with | _ a b =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact this a b hab
      · simp [isPolygonChord_iff]
      · rw [Sym2.eq_swap (a := a), Sym2.map_mk]; exact this b a hba
  intro a b hab
  have ha := a.isLt; have hb := b.isLt; have hdlt := d.isLt; have hlt : a.val < b.val := hab
  by_cases hd2 : d.val = 2
  · refine ⟨fun h ↦ (not_isPolygonChord_of_le_three (by omega) _ h).elim, fun ⟨hne, _⟩ ↦ ?_⟩
    exfalso; apply hne; rw [Sym2.eq_swap]; apply congrArg₂ Sym2.mk <;>
      (ext; simp only [val_rightSubVert, val_one_fin]; split_ifs <;> omega)
  · rw [isPolygonChord_mk_iff_of_lt (by omega) hab]
    have hne : s(rightSubVert d a, rightSubVert d b) ≠ s(1, d) ↔ ¬ (a.val = 0 ∧ b.val = 1) := by
      rw [ne_eq, Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
      simp only [val_rightSubVert, val_one_fin]; split_ifs <;> omega
    rw [hne]; by_cases ha0 : a.val = 0
    · rw [Sym2.eq_swap (a := rightSubVert d a), isPolygonChord_mk_iff_of_lt (by omega)
        (Fin.lt_def.mpr (by simp only [val_rightSubVert]; split_ifs <;> omega))]
      simp only [val_rightSubVert]; split_ifs <;> omega
    · rw [isPolygonChord_mk_iff_of_lt (by omega)
        (Fin.lt_def.mpr (by simp only [val_rightSubVert]; split_ifs <;> omega))]
      simp only [val_rightSubVert]; split_ifs <;> omega

private def leftChordSet {m : ℕ} (δ : ChordalDecomposition (m + 3)) :
    Finset (Sym2 (Fin (m + 4 - δ.baseApex.val))) :=
  univ.filter fun e ↦ e.map (leftSubVert δ.baseApex) ∈ δ.chords.erase s(0, δ.baseApex)

private def rightChordSet {m : ℕ} (δ : ChordalDecomposition (m + 3)) :
    Finset (Sym2 (Fin δ.baseApex.val)) :=
  univ.filter fun e ↦ e.map (rightSubVert δ.baseApex) ∈ δ.chords.erase s(1, δ.baseApex)

private lemma left_right_card_eq {m : ℕ} (δ : ChordalDecomposition (m + 3)) :
    (leftChordSet δ).card = m + 1 - δ.baseApex.val ∧
      (rightChordSet δ).card = δ.baseApex.val - 3 ∧
      (δ.chords.erase s(0, δ.baseApex)).erase s(1, δ.baseApex) =
        (leftChordSet δ).image (Sym2.map (leftSubVert δ.baseApex)) ∪
          (rightChordSet δ).image (Sym2.map (rightSubVert δ.baseApex)) := by
  obtain ⟨hd, h0, h1⟩ := δ.baseApex_spec; set d := δ.baseApex; have hdlt := d.isLt
  have hL_le := card_noncrossing_chords_le (leftChordSet δ)
    (fun e he ↦ (leftSub_isChord_iff hd e).mpr
      ⟨(mem_erase.mp (mem_filter.mp he).2).1, δ.isChord _ (mem_erase.mp (mem_filter.mp he).2).2⟩)
    (fun _ h₁ _ h₂ hc ↦ δ.pairwise_noncrossing _ (mem_erase.mp (mem_filter.mp h₁).2).2
      _ (mem_erase.mp (mem_filter.mp h₂).2).2
      ((chordsCross_map_strictMono (leftSubVert_strictMono (by omega))).mpr hc))
  have hR_le := card_noncrossing_chords_le (rightChordSet δ)
    (fun e he ↦ (rightSub_isChord_iff hd e).mpr
      ⟨(mem_erase.mp (mem_filter.mp he).2).1, δ.isChord _ (mem_erase.mp (mem_filter.mp he).2).2⟩)
    (fun _ h₁ _ h₂ hc ↦ δ.pairwise_noncrossing _ (mem_erase.mp (mem_filter.mp h₁).2).2
      _ (mem_erase.mp (mem_filter.mp h₂).2).2 (chordsCross_rightSubVert.mpr hc))
  let rest := (δ.chords.erase s(0, d)).erase s(1, d)
  have hcov : rest ⊆ (leftChordSet δ).image (Sym2.map (leftSubVert d)) ∪
      (rightChordSet δ).image (Sym2.map (rightSubVert d)) := fun e he ↦ by
    obtain ⟨hne1, he'⟩ := mem_erase.mp he; obtain ⟨hne0, hec⟩ := mem_erase.mp he'
    obtain ⟨x, y, hxy, rfl⟩ :=
      exists_lt_mk_of_not_isDiag (isPolygonChord_iff.mp (δ.isChord _ hec)).1
    have : x.val < y.val := hxy; have := y.isLt
    rcases chords_partition_of_apex δ hd h0 h1 hxy hec hne0 with ⟨hx0, hdy⟩ | hdx | ⟨_, _⟩
    · let p : Sym2 (Fin (m + 4 - d.val)) := s(⟨0, by omega⟩, ⟨y.val - d.val + 1, by omega⟩)
      have hp : p.map (leftSubVert d) = s(x, y) := by
        rw [Sym2.map_mk]; exact congrArg₂ Sym2.mk (Fin.ext (by simp [val_leftSubVert, hx0]))
          (Fin.ext (by simp only [val_leftSubVert, Nat.add_one_ne_zero, ↓reduceIte]; omega))
      exact mem_union_left _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hp.symm ▸ he'⟩, hp⟩)
    · let p : Sym2 (Fin (m + 4 - d.val)) :=
        s(⟨x.val - d.val + 1, by omega⟩, ⟨y.val - d.val + 1, by omega⟩)
      have hp : p.map (leftSubVert d) = s(x, y) := by
        rw [Sym2.map_mk]; apply congrArg₂ Sym2.mk <;>
          (ext; simp only [val_leftSubVert, Nat.add_one_ne_zero, ↓reduceIte]; omega)
      exact mem_union_left _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hp.symm ▸ he'⟩, hp⟩)
    · let p : Sym2 (Fin d.val) :=
        s(⟨x.val, by omega⟩, ⟨if y.val = d.val then 0 else y.val, by split_ifs <;> omega⟩)
      have hp : p.map (rightSubVert d) = s(x, y) := by
        rw [Sym2.map_mk]; apply congrArg₂ Sym2.mk <;>
          (ext; simp only [val_rightSubVert]; split_ifs <;> omega)
      exact mem_union_right _ (mem_image.mpr ⟨p, mem_filter.mpr
        ⟨mem_univ _, mem_erase.mpr ⟨hp ▸ hne1, hp ▸ hec⟩⟩, hp⟩)
  have hsub : (leftChordSet δ).image (Sym2.map (leftSubVert d)) ∪
      (rightChordSet δ).image (Sym2.map (rightSubVert d)) ⊆ rest :=
    union_subset (image_subset_iff.mpr fun e he ↦
      mem_erase.mpr ⟨map_leftSubVert_ne_one_mk hd d e, (mem_filter.mp he).2⟩)
      (image_subset_iff.mpr fun e he ↦ mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp he).2).1,
        mem_erase.mpr ⟨map_rightSubVert_ne_zero_mk hd d e, (mem_erase.mp (mem_filter.mp he).2).2⟩⟩)
  have hle_sum : rest.card ≤ (leftChordSet δ).card + (rightChordSet δ).card :=
    (card_le_card hcov).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have hrest_card : rest.card = m + 1 - d.val + (d.val - 3) := by
    have hneq01 : (s(1, d) : Sym2 (Fin (m + 3))) ≠ s(0, d) := by
      rw [ne_eq, Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff,
        Fin.val_zero, val_one_fin]; omega
    rcases δ.baseApex_cases with
      ⟨rfl, hd2⟩ | ⟨_, _, hc0, hc1⟩ | ⟨_, _, hnc0, hc1⟩ | ⟨_, _, hc0, hnc1⟩
    · change ((δ.chords.erase s(0, d)).erase s(1, d)).card = _
      rw [card_eq_zero.mp δ.card_chords]; simp [show d.val = 2 from hd2]
    · have c1 : rest.card = (δ.chords.erase s(0, d)).card - 1 :=
        card_erase_of_mem (mem_erase.mpr ⟨hneq01, hc1⟩)
      rw [card_erase_of_mem hc0, δ.card_chords] at c1; omega
    · have c1 : rest.card = δ.chords.card - 1 := by
        change ((δ.chords.erase s(0, d)).erase s(1, d)).card = _
        rw [erase_eq_of_notMem hnc0, card_erase_of_mem hc1]
      rw [δ.card_chords] at c1; omega
    · have c0 : rest.card = δ.chords.card - 1 := by
        change ((δ.chords.erase s(0, d)).erase s(1, d)).card = _
        rw [erase_eq_of_notMem (fun h ↦ hnc1 (mem_of_mem_erase h)), card_erase_of_mem hc0]
      rw [δ.card_chords] at c0; omega
  exact ⟨by omega, by omega, Subset.antisymm hcov hsub⟩

/-- Induced chordal decomposition on the left subpolygon `[0, d, d+1, ..., m+2]` where
`d = δ.baseApex`. -/
def leftDecomp {m : ℕ} (δ : ChordalDecomposition (m + 3)) :
    ChordalDecomposition (m + 4 - δ.baseApex.val) where
  chords := leftChordSet δ
  isChord e he := (leftSub_isChord_iff δ.baseApex_spec.1 e).mpr
    ⟨(mem_erase.mp (mem_filter.mp he).2).1, δ.isChord _ (mem_erase.mp (mem_filter.mp he).2).2⟩
  pairwise_noncrossing _ h₁ _ h₂ hc :=
    δ.pairwise_noncrossing _ (mem_erase.mp (mem_filter.mp h₁).2).2
      _ (mem_erase.mp (mem_filter.mp h₂).2).2
      ((chordsCross_map_strictMono
        (leftSubVert_strictMono (by have := δ.baseApex_spec.1; omega))).mpr hc)
  card_chords := by have := (left_right_card_eq δ).1; have := δ.baseApex.isLt; omega

/-- Membership in `δ.leftDecomp.chords`. -/
@[simp] theorem mem_chords_leftDecomp {m : ℕ} (δ : ChordalDecomposition (m + 3))
    (e : Sym2 (Fin (m + 4 - δ.baseApex.val))) :
    e ∈ δ.leftDecomp.chords ↔ e.map (leftSubVert δ.baseApex) ∈ δ.chords.erase s(0, δ.baseApex) := by
  simp [leftDecomp, leftChordSet]

/-- Induced chordal decomposition on the right subpolygon `[d, 1, 2, ..., d-1]` where
`d = δ.baseApex`. -/
def rightDecomp {m : ℕ} (δ : ChordalDecomposition (m + 3)) :
    ChordalDecomposition δ.baseApex.val where
  chords := rightChordSet δ
  isChord e he := (rightSub_isChord_iff δ.baseApex_spec.1 e).mpr
    ⟨(mem_erase.mp (mem_filter.mp he).2).1, δ.isChord _ (mem_erase.mp (mem_filter.mp he).2).2⟩
  pairwise_noncrossing _ h₁ _ h₂ hc :=
    δ.pairwise_noncrossing _ (mem_erase.mp (mem_filter.mp h₁).2).2
      _ (mem_erase.mp (mem_filter.mp h₂).2).2 (chordsCross_rightSubVert.mpr hc)
  card_chords := (left_right_card_eq δ).2.1

/-- Membership in `δ.rightDecomp.chords`. -/
@[simp] theorem mem_chords_rightDecomp {m : ℕ} (δ : ChordalDecomposition (m + 3))
    (e : Sym2 (Fin δ.baseApex.val)) :
    e ∈ δ.rightDecomp.chords ↔
      e.map (rightSubVert δ.baseApex) ∈ δ.chords.erase s(1, δ.baseApex) := by
  simp [rightDecomp, rightChordSet]

/-- Partition of the internal chords of `δ` outside `{s(0, d), s(1, d)}` (`d = δ.baseApex`) into
the embedded chords of `δ.leftDecomp` and `δ.rightDecomp`. -/
theorem left_right_chords_partition {m : ℕ} (δ : ChordalDecomposition (m + 3)) :
    (δ.chords.erase s(0, δ.baseApex)).erase s(1, δ.baseApex) =
      δ.leftDecomp.chords.image (Sym2.map (leftSubVert δ.baseApex)) ∪
        δ.rightDecomp.chords.image (Sym2.map (rightSubVert δ.baseApex)) := by
  exact (left_right_card_eq δ).2.2

private lemma fullGraph_left_iff {m : ℕ} (δ : ChordalDecomposition (m + 3))
    {a b : Fin (m + 4 - δ.baseApex.val)} (hab : a < b) :
    δ.leftDecomp.fullGraph.Adj a b ↔
      δ.fullGraph.Adj (leftSubVert δ.baseApex a) (leftSubVert δ.baseApex b) := by
  have hd := δ.baseApex_spec.1; have hdlt := δ.baseApex.isLt
  have ha := a.isLt; have hb := b.isLt; have hlt : a.val < b.val := hab
  by_cases hdm : δ.baseApex.val = m + 2
  · have h1 : leftSubVert δ.baseApex a = 0 := by
      ext; simp only [val_leftSubVert, Fin.val_zero]; split_ifs <;> omega
    have h2 : leftSubVert δ.baseApex b = δ.baseApex := by
      ext; simp only [val_leftSubVert]; split_ifs <;> omega
    rw [h1, h2, fullGraph_adj, fullGraph_adj_zero_iff δ hd, cycleGraph_eq_top_iff.mpr (by omega)]
    simp [ne_of_lt hab, hdm]
  · rw [fullGraph_adj, fullGraph_adj, cycleGraph_adj_iff_val (by omega) hab,
      cycleGraph_adj_iff_val (by omega) (leftSubVert_strictMono (by omega) hab),
      mem_chords_leftDecomp, mem_erase, Sym2.map_mk]
    have h0d : s(leftSubVert δ.baseApex a, leftSubVert δ.baseApex b) = s(0, δ.baseApex) ↔
        a.val = 0 ∧ b.val = 1 := by
      rw [Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.val_zero]
      simp only [val_leftSubVert]; split_ifs <;> omega
    have hch0 := ((fullGraph_adj_zero_iff δ hd).mp δ.baseApex_spec.2.1).resolve_left hdm
    refine ⟨?_, ?_⟩
    · rintro ((_ | ⟨ha0, _⟩) | ⟨_, hmem⟩)
      · by_cases ha0 : a.val = 0
        · rw [h0d.mpr ⟨ha0, by omega⟩]; exact Or.inr hch0
        · exact Or.inl (Or.inl (by simp only [val_leftSubVert]; split_ifs <;> omega))
      · exact Or.inl (Or.inr ⟨by simp [val_leftSubVert, ha0],
          by simp only [val_leftSubVert]; split_ifs <;> omega⟩)
      · exact Or.inr hmem
    · rintro ((hb' | ⟨ha0, hb'⟩) | hmem)
      · simp only [val_leftSubVert] at hb'; split_ifs at hb' <;> omega
      · simp only [val_leftSubVert] at ha0 hb'; split_ifs at ha0 hb' <;> omega
      · exact if heq : s(leftSubVert δ.baseApex a, leftSubVert δ.baseApex b) = s(0, δ.baseApex)
          then Or.inl (Or.inl (by have := h0d.mp heq; omega)) else Or.inr ⟨heq, hmem⟩

private lemma fullGraph_right_iff {m : ℕ} (δ : ChordalDecomposition (m + 3))
    {a b : Fin δ.baseApex.val} (hab : a < b) :
    δ.rightDecomp.fullGraph.Adj a b ↔
      δ.fullGraph.Adj (rightSubVert δ.baseApex a) (rightSubVert δ.baseApex b) := by
  have hd := δ.baseApex_spec.1; have hdlt := δ.baseApex.isLt
  have ha := a.isLt; have hb := b.isLt; have hlt : a.val < b.val := hab
  by_cases hd2 : δ.baseApex.val = 2
  · have h1 : rightSubVert δ.baseApex a = δ.baseApex := by
      ext; simp only [val_rightSubVert]; split_ifs <;> omega
    have h2 : rightSubVert δ.baseApex b = 1 := by
      ext; simp only [val_rightSubVert, val_one_fin]; split_ifs <;> omega
    rw [h1, h2, SimpleGraph.adj_comm (G := δ.fullGraph), fullGraph_adj, fullGraph_adj_one_iff δ hd,
      cycleGraph_eq_top_iff.mpr (by omega)]; simp [ne_of_lt hab, hd2]
  · rw [fullGraph_adj, cycleGraph_adj_iff_val (by omega) hab,
      mem_chords_rightDecomp, mem_erase, Sym2.map_mk]
    have h1d : s(rightSubVert δ.baseApex a, rightSubVert δ.baseApex b) = s(1, δ.baseApex) ↔
        a.val = 0 ∧ b.val = 1 := by
      rw [Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, val_one_fin]
      simp only [val_rightSubVert]; split_ifs <;> omega
    have hch1 := ((fullGraph_adj_one_iff δ hd).mp δ.baseApex_spec.2.2).resolve_left hd2
    by_cases ha0 : a.val = 0
    · rw [SimpleGraph.adj_comm, fullGraph_adj, cycleGraph_adj_iff_val (by omega)
        (Fin.lt_def.mpr (by simp only [val_rightSubVert]; split_ifs <;> omega)),
        Sym2.eq_swap (a := rightSubVert δ.baseApex b)]
      refine ⟨?_, ?_⟩
      · rintro ((_ | ⟨_, _⟩) | ⟨_, hmem⟩)
        · rw [h1d.mpr ⟨ha0, by omega⟩]; exact Or.inr hch1
        · exact Or.inl (Or.inl (by simp only [val_rightSubVert]; split_ifs <;> omega))
        · exact Or.inr hmem
      · rintro ((hb' | ⟨hb0, _⟩) | hmem)
        · simp only [val_rightSubVert] at hb'; split_ifs at hb' <;> omega
        · simp only [val_rightSubVert] at hb0; split_ifs at hb0 <;> omega
        · exact if heq : s(rightSubVert δ.baseApex a, rightSubVert δ.baseApex b) = s(1, δ.baseApex)
            then Or.inl (Or.inl (by have := h1d.mp heq; omega)) else Or.inr ⟨heq, hmem⟩
    · rw [fullGraph_adj, cycleGraph_adj_iff_val (by omega)
        (Fin.lt_def.mpr (by simp only [val_rightSubVert]; split_ifs <;> omega)),
        show (rightSubVert δ.baseApex a).val = a.val by simp [val_rightSubVert, ha0],
        show (rightSubVert δ.baseApex b).val = b.val by
          simp [val_rightSubVert, show b.val ≠ 0 by omega]]
      exact ⟨fun h ↦ h.elim (fun _ ↦ Or.inl (Or.inl (by omega))) (fun ⟨_, h2⟩ ↦ Or.inr h2),
        fun h ↦ h.elim (fun _ ↦ Or.inl (Or.inl (by omega)))
          (fun h2 ↦ Or.inr ⟨fun h1 ↦ ha0 (h1d.mp h1).1, h2⟩)⟩

/-- Edge-set compatibility of `leftSubVert` between `δ.leftDecomp.fullGraph` and `δ.fullGraph`. -/
theorem mem_edgeSet_fullGraph_leftDecomp {m : ℕ} (δ : ChordalDecomposition (m + 3))
    (q : Sym2 (Fin (m + 4 - δ.baseApex.val))) :
    q ∈ δ.leftDecomp.fullGraph.edgeSet ↔
      q.map (leftSubVert δ.baseApex) ∈ δ.fullGraph.edgeSet := by
  induction q using Sym2.ind with | _ a b =>
    rcases lt_trichotomy a b with h | rfl | h
    · rw [Sym2.map_mk, mem_edgeSet, mem_edgeSet]; exact fullGraph_left_iff δ h
    · rw [Sym2.map_mk, mem_edgeSet, mem_edgeSet]; simp
    · rw [Sym2.map_mk, Sym2.eq_swap (a := a), Sym2.eq_swap (a := leftSubVert δ.baseApex a),
        mem_edgeSet, mem_edgeSet]; exact fullGraph_left_iff δ h

/-- Edge-set compatibility of `rightSubVert` between `δ.rightDecomp.fullGraph` and `δ.fullGraph`. -/
theorem mem_edgeSet_fullGraph_rightDecomp {m : ℕ} (δ : ChordalDecomposition (m + 3))
    (q : Sym2 (Fin δ.baseApex.val)) :
    q ∈ δ.rightDecomp.fullGraph.edgeSet ↔
      q.map (rightSubVert δ.baseApex) ∈ δ.fullGraph.edgeSet := by
  induction q using Sym2.ind with | _ a b =>
    rcases lt_trichotomy a b with h | rfl | h
    · rw [Sym2.map_mk, mem_edgeSet, mem_edgeSet]; exact fullGraph_right_iff δ h
    · rw [Sym2.map_mk, mem_edgeSet, mem_edgeSet]; simp
    · rw [Sym2.map_mk, Sym2.eq_swap (a := a), Sym2.eq_swap (a := rightSubVert δ.baseApex a),
        mem_edgeSet, mem_edgeSet]; exact fullGraph_right_iff δ h

/-- No edge of `δ.fullGraph` crosses the base region `(0, 1, δ.baseApex)`. -/
theorem fullGraph_adj_no_cross {m : ℕ} (δ : ChordalDecomposition (m + 3))
    {u v : Fin (m + 3)} (huv : u < v) (hadj : δ.fullGraph.Adj u v) :
    ¬ (0 < u.val ∧ u.val < δ.baseApex.val ∧ δ.baseApex.val < v.val) ∧
    ¬ (u.val = 0 ∧ 1 < v.val ∧ v.val < δ.baseApex.val) := by
  have : u.val < v.val := huv; have := v.isLt; have hd := δ.baseApex_spec.1
  rcases (δ.fullGraph_adj u v).mp hadj with hcyc | hch
  · rw [cycleGraph_adj_iff_val (by omega) huv] at hcyc; omega
  · by_cases h0d : s(u, v) = s(0, δ.baseApex)
    · rw [Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.val_zero] at h0d
      omega
    · have := chords_partition_of_apex δ hd δ.baseApex_spec.2.1 δ.baseApex_spec.2.2 huv hch h0d
      omega

/-- Every edge of `δ.fullGraph` is either the base edge `s(0, 1)`, lifted from `δ.leftDecomp`, or
lifted from `δ.rightDecomp`. -/
theorem fullGraph_edge_trichotomy {m : ℕ} (δ : ChordalDecomposition (m + 3))
    {e : Sym2 (Fin (m + 3))} (he : e ∈ δ.fullGraph.edgeSet) :
    e = s(0, 1) ∨
    (∃ q ∈ δ.leftDecomp.fullGraph.edgeSet, q.map (leftSubVert δ.baseApex) = e) ∨
    (∃ q ∈ δ.rightDecomp.fullGraph.edgeSet, q.map (rightSubVert δ.baseApex) = e) := by
  have hnd : ¬ e.IsDiag := by
    induction e using Sym2.ind with | _ a b =>
      rw [Sym2.mk_isDiag_iff]; rintro rfl; rw [mem_edgeSet] at he
      exact δ.fullGraph.loopless.irrefl a he
  obtain ⟨u, v, huv, rfl⟩ := exists_lt_mk_of_not_isDiag hnd
  have hnc := fullGraph_adj_no_cross δ huv ((mem_edgeSet (G := δ.fullGraph)).mp he)
  have hd := δ.baseApex_spec.1; have : u.val < v.val := huv; have := v.isLt
  by_cases h01 : u.val = 0 ∧ v.val = 1
  · exact Or.inl (congrArg₂ Sym2.mk (Fin.ext h01.1) (Fin.ext (by rw [val_one_fin]; exact h01.2)))
  · by_cases hL : (u.val = 0 ∨ δ.baseApex.val ≤ u.val) ∧ δ.baseApex.val ≤ v.val
    · let q : Sym2 (Fin (m + 4 - δ.baseApex.val)) :=
        s(⟨if u.val = 0 then 0 else u.val - δ.baseApex.val + 1, by split_ifs <;> omega⟩,
          ⟨v.val - δ.baseApex.val + 1, by omega⟩)
      have hq : q.map (leftSubVert δ.baseApex) = s(u, v) := by
        rw [Sym2.map_mk]; apply congrArg₂ Sym2.mk
        · ext; rw [val_leftSubVert]; dsimp only
          by_cases hu0 : u.val = 0; · simp [hu0]
          simp only [hu0, ↓reduceIte, Nat.add_one_ne_zero]; omega
        · ext; simp only [val_leftSubVert, Nat.add_one_ne_zero, ↓reduceIte]; omega
      exact Or.inr (Or.inl ⟨q, (mem_edgeSet_fullGraph_leftDecomp δ q).mpr (hq ▸ he), hq⟩)
    · let q : Sym2 (Fin δ.baseApex.val) :=
        s(⟨u.val, by omega⟩, ⟨if v.val = δ.baseApex.val then 0 else v.val, by split_ifs <;> omega⟩)
      have hq : q.map (rightSubVert δ.baseApex) = s(u, v) := by
        rw [Sym2.map_mk]; apply congrArg₂ Sym2.mk <;>
          (ext; simp only [val_rightSubVert]; split_ifs <;> omega)
      exact Or.inr (Or.inr ⟨q, (mem_edgeSet_fullGraph_rightDecomp δ q).mpr (hq ▸ he), hq⟩)

/-- Transport a `ChordalDecomposition` across an equality of vertex counts. -/
def castCongr {a b : ℕ} (h : a = b) (δ : ChordalDecomposition a) : ChordalDecomposition b :=
  h ▸ δ

private def boundaryApexChords {m : ℕ} (d : Fin (m + 3)) : Finset (Sym2 (Fin (m + 3))) :=
  ({s(0, d), s(1, d)} : Finset (Sym2 (Fin (m + 3)))).filter IsPolygonChord

private lemma not_cross_zero_one {k : ℕ} (hk : 2 ≤ k) (e : Sym2 (Fin k)) :
    ¬ ChordsCross s(⟨0, by omega⟩, ⟨1, by omega⟩) e := by
  induction e using Sym2.ind with | _ a b =>
    rw [chordsCross_mk_iff]; dsimp only
    simp only [Fin.lt_def, Fin.val_min, Fin.val_max]; omega

/-- Reconstruct a `ChordalDecomposition (m + 3)` from an apex `d` (`1 < d.val`) and chordal
decompositions on the left and right subpolygons. -/
def glueDecomp {m : ℕ} (d : Fin (m + 3)) (hd : 1 < d.val)
    (δL : ChordalDecomposition (m + 4 - d.val)) (δR : ChordalDecomposition d.val) :
    ChordalDecomposition (m + 3) where
  chords := boundaryApexChords d ∪
    δL.chords.image (Sym2.map (leftSubVert d)) ∪ δR.chords.image (Sym2.map (rightSubVert d))
  isChord e he := by
    rcases mem_union.mp he with heL | heR
    · rcases mem_union.mp heL with hb | hL
      · exact (mem_filter.mp hb).2
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp hL
        exact ((leftSub_isChord_iff hd p).mp (δL.isChord p hp)).2
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp heR
      exact ((rightSub_isChord_iff hd p).mp (δR.isChord p hp)).2
  pairwise_noncrossing := by
    have hdlt := d.isLt
    let allC := boundaryApexChords d ∪
      δL.chords.image (Sym2.map (leftSubVert d)) ∪ δR.chords.image (Sym2.map (rightSubVert d))
    have hsub_nc : ∀ e ∈ allC,
        (∃ p : Sym2 (Fin (m + 4 - d.val)), (p = s(⟨0, by omega⟩, ⟨1, by omega⟩) ∨ p ∈ δL.chords) ∧
          e = p.map (leftSubVert d)) ∨
        (∃ p : Sym2 (Fin d.val), (p = s(⟨0, by omega⟩, ⟨1, by omega⟩) ∨ p ∈ δR.chords) ∧
          e = p.map (rightSubVert d)) := fun e he ↦ by
      rcases mem_union.mp he with heL | heR
      · rcases mem_union.mp heL with hb | hL
        · rcases mem_insert.mp (mem_filter.mp hb).1 with rfl | h1
          · refine Or.inl ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), Or.inl rfl, ?_⟩
            rw [Sym2.map_mk]; apply congrArg₂ Sym2.mk
            · ext; simp only [val_leftSubVert, Fin.val_zero, ↓reduceIte]
            · ext; simp only [val_leftSubVert, one_ne_zero, ↓reduceIte]; omega
          · rw [mem_singleton.mp h1]
            refine Or.inr ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), Or.inl rfl, ?_⟩
            rw [Sym2.map_mk, Sym2.eq_swap]; apply congrArg₂ Sym2.mk <;>
              (ext; simp only [val_rightSubVert, val_one_fin, one_ne_zero, ↓reduceIte])
        · obtain ⟨p, hp, rfl⟩ := mem_image.mp hL; exact Or.inl ⟨p, Or.inr hp, rfl⟩
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp heR; exact Or.inr ⟨p, Or.inr hp, rfl⟩
    intro e₁ h₁ e₂ h₂ hcr
    rcases hsub_nc e₁ h₁ with ⟨p₁, hp₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩ <;>
      rcases hsub_nc e₂ h₂ with ⟨p₂, hp₂, rfl⟩ | ⟨p₂, hp₂, rfl⟩
    · have hcr' := (chordsCross_map_strictMono (leftSubVert_strictMono (by omega))).mp hcr
      rcases hp₁ with rfl | hp₁ <;> rcases hp₂ with rfl | hp₂
      · exact not_chordsCross_self _ hcr'
      · exact not_cross_zero_one (by omega) p₂ hcr'
      · exact not_cross_zero_one (by omega) p₁ hcr'.symm
      · exact δL.pairwise_noncrossing _ hp₁ _ hp₂ hcr'
    · exact left_right_not_cross p₁ p₂ hcr
    · exact left_right_not_cross p₂ p₁ hcr.symm
    · have hcr' := chordsCross_rightSubVert.mp hcr
      rcases hp₁ with rfl | hp₁ <;> rcases hp₂ with rfl | hp₂
      · exact not_chordsCross_self _ hcr'
      · exact not_cross_zero_one (by omega) p₂ hcr'
      · exact not_cross_zero_one (by omega) p₁ hcr'.symm
      · exact δR.pairwise_noncrossing _ hp₁ _ hp₂ hcr'
  card_chords := by
    have hdlt := d.isLt
    have hd1 : Disjoint (boundaryApexChords d) (δL.chords.image (Sym2.map (leftSubVert d))) := by
      rw [Finset.disjoint_left]; intro e hb hL; obtain ⟨p, hp, rfl⟩ := mem_image.mp hL
      rcases mem_insert.mp (mem_filter.mp hb).1 with h0 | h1
      · exact ((leftSub_isChord_iff hd p).mp (δL.isChord p hp)).1 h0
      · exact map_leftSubVert_ne_one_mk hd d p (mem_singleton.mp h1)
    have hd2 : Disjoint (boundaryApexChords d ∪ δL.chords.image (Sym2.map (leftSubVert d)))
        (δR.chords.image (Sym2.map (rightSubVert d))) := by
      rw [Finset.disjoint_left]; intro e hbL hR; obtain ⟨pR, hpR, rfl⟩ := mem_image.mp hR
      rcases mem_union.mp hbL with hb | hL
      · rcases mem_insert.mp (mem_filter.mp hb).1 with h0 | h1
        · exact map_rightSubVert_ne_zero_mk hd d pR h0
        · exact ((rightSub_isChord_iff hd pR).mp (δR.isChord pR hpR)).1 (mem_singleton.mp h1)
      · obtain ⟨pL, hpL, heq⟩ := mem_image.mp hL
        exact left_right_map_ne (isPolygonChord_iff.mp (δL.isChord pL hpL)).1
          (isPolygonChord_iff.mp (δR.isChord pR hpR)).1 heq
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1,
      card_image_of_injective _ (Sym2.map.injective (leftSubVert_strictMono (by omega)).injective),
      card_image_of_injective _ (Sym2.map.injective (rightSubVert_injective d)),
      δL.card_chords, δR.card_chords]
    have hc0 : IsPolygonChord (s(0, d) : Sym2 (Fin (m + 3))) ↔ d.val < m + 2 := by
      rw [isPolygonChord_mk_iff_of_lt (by omega) (Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)),
        Fin.val_zero]; omega
    have hc1 : IsPolygonChord (s(1, d) : Sym2 (Fin (m + 3))) ↔ 2 < d.val := by
      rw [isPolygonChord_mk_iff_of_lt (by omega) (Fin.lt_def.mpr (by rw [val_one_fin]; omega)),
        val_one_fin]; omega
    have hne : (s(0, d) : Sym2 (Fin (m + 3))) ≠ s(1, d) := by
      rw [ne_eq, Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff,
        Fin.val_zero, val_one_fin]; omega
    simp only [boundaryApexChords, filter_insert, filter_singleton]
    split_ifs with h0c h1c h1c'
    · rw [card_insert_of_notMem (by simp [hne]), card_singleton]
      have := hc0.mp h0c; have := hc1.mp h1c; omega
    · simp only [insert_empty_eq, card_singleton]; have := hc0.mp h0c; have := hc1.not.mp h1c; omega
    · rw [card_singleton]; have := hc0.not.mp h0c; have := hc1.mp h1c'; omega
    · rw [card_empty]; have := hc0.not.mp h0c; have := hc1.not.mp h1c'; omega

/-- Gluing `δ.leftDecomp` and `δ.rightDecomp` at `δ.baseApex` recovers `δ`. -/
theorem glueDecomp_left_right {m : ℕ} (δ : ChordalDecomposition (m + 3)) :
    glueDecomp δ.baseApex δ.baseApex_spec.1 δ.leftDecomp δ.rightDecomp = δ := by
  ext e; have hd := δ.baseApex_spec.1
  change e ∈ boundaryApexChords δ.baseApex ∪
    δ.leftDecomp.chords.image _ ∪ δ.rightDecomp.chords.image _ ↔ _
  rw [union_assoc, ← left_right_chords_partition δ]
  simp only [mem_union, mem_erase, boundaryApexChords, mem_filter, mem_insert, mem_singleton]
  refine ⟨?_, fun he ↦ ?_⟩
  · rintro (⟨rfl | rfl, hch⟩ | ⟨_, _, he⟩)
    · exact ((fullGraph_adj_zero_iff δ hd).mp δ.baseApex_spec.2.1).resolve_left (by
        have := (isPolygonChord_mk_iff_of_lt (by omega)
          (Fin.lt_def.mpr (by rw [Fin.val_zero]; omega))).mp hch
        rw [Fin.val_zero] at this; omega)
    · exact ((fullGraph_adj_one_iff δ hd).mp δ.baseApex_spec.2.2).resolve_left (by
        have := (isPolygonChord_mk_iff_of_lt (by omega)
          (Fin.lt_def.mpr (by rw [val_one_fin]; omega))).mp hch
        rw [val_one_fin] at this; omega)
    · exact he
  · by_cases h0 : e = s(0, δ.baseApex); · exact Or.inl ⟨Or.inl h0, δ.isChord _ he⟩
    by_cases h1 : e = s(1, δ.baseApex); · exact Or.inl ⟨Or.inr h1, δ.isChord _ he⟩
    exact Or.inr ⟨h1, h0, he⟩

/-- The base apex of `glueDecomp d hd δL δR` equals `d`. -/
theorem baseApex_glueDecomp {m : ℕ} (d : Fin (m + 3)) (hd : 1 < d.val)
    (δL : ChordalDecomposition (m + 4 - d.val)) (δR : ChordalDecomposition d.val) :
    (glueDecomp d hd δL δR).baseApex = d := by
  symm; rw [eq_baseApex_iff]; refine ⟨hd, ?_, ?_⟩
  · rw [fullGraph_adj_zero_iff _ hd]
    by_cases hdm : d.val = m + 2; · exact Or.inl hdm
    refine Or.inr (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨by simp, ?_⟩)))
    rw [isPolygonChord_mk_iff_of_lt (by omega) (Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)),
      Fin.val_zero]; have := d.isLt; omega
  · rw [fullGraph_adj_one_iff _ hd]
    by_cases hd2 : d.val = 2; · exact Or.inl hd2
    refine Or.inr (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨by simp, ?_⟩)))
    rw [isPolygonChord_mk_iff_of_lt (by omega) (Fin.lt_def.mpr (by rw [val_one_fin]; omega)),
      val_one_fin]; have := d.isLt; omega

/-- Taking `leftDecomp` of `glueDecomp d hd δL δR` recovers `δL`. -/
theorem leftDecomp_glueDecomp {m : ℕ} (d : Fin (m + 3)) (hd : 1 < d.val)
    (δL : ChordalDecomposition (m + 4 - d.val)) (δR : ChordalDecomposition d.val) :
    castCongr (congrArg (fun k ↦ m + 4 - k.val) (baseApex_glueDecomp d hd δL δR))
      (glueDecomp d hd δL δR).leftDecomp = δL := by
  refine ChordalDecomposition.ext (Finset.ext fun e ↦ ?_)
  have hstep : ∀ (G : ChordalDecomposition (m + 3)) (hba : G.baseApex = d),
      e ∈ (castCongr (congrArg (fun k ↦ m + 4 - k.val) hba) G.leftDecomp).chords ↔
        e.map (leftSubVert d) ∈ G.chords.erase s(0, d) := by
    rintro G rfl; exact mem_chords_leftDecomp G e
  have hinjL := (leftSubVert_strictMono (d := d) (by omega)).injective
  rw [hstep _ (baseApex_glueDecomp d hd δL δR)]
  simp only [mem_erase, glueDecomp, mem_union, mem_image, boundaryApexChords,
    mem_filter, mem_insert, mem_singleton]
  refine ⟨?_, fun he ↦
    ⟨((leftSub_isChord_iff hd e).mp (δL.isChord e he)).1, Or.inl (Or.inr ⟨e, he, rfl⟩)⟩⟩
  rintro ⟨hne0, (⟨h0 | h1, _⟩ | ⟨p, hp, hpe⟩) | ⟨p, hp, hpe⟩⟩
  · exact (hne0 h0).elim
  · exact (map_leftSubVert_ne_one_mk hd d e h1).elim
  · rwa [Sym2.map.injective hinjL hpe] at hp
  · have hndR := (isPolygonChord_iff.mp (δR.isChord p hp)).1
    exact (left_right_map_ne (by
      rw [← sym2_map_isDiag_iff hinjL, ← hpe, sym2_map_isDiag_iff (rightSubVert_injective d)]
      exact hndR) hndR hpe.symm).elim

/-- Taking `rightDecomp` of `glueDecomp d hd δL δR` recovers `δR`. -/
theorem rightDecomp_glueDecomp {m : ℕ} (d : Fin (m + 3)) (hd : 1 < d.val)
    (δL : ChordalDecomposition (m + 4 - d.val)) (δR : ChordalDecomposition d.val) :
    castCongr (congrArg Fin.val (baseApex_glueDecomp d hd δL δR))
      (glueDecomp d hd δL δR).rightDecomp = δR := by
  refine ChordalDecomposition.ext (Finset.ext fun e ↦ ?_)
  have hstep : ∀ (G : ChordalDecomposition (m + 3)) (hba : G.baseApex = d),
      e ∈ (castCongr (congrArg Fin.val hba) G.rightDecomp).chords ↔
        e.map (rightSubVert d) ∈ G.chords.erase s(1, d) := by
    rintro G rfl; exact mem_chords_rightDecomp G e
  have hinjL := (leftSubVert_strictMono (d := d) (by omega)).injective
  rw [hstep _ (baseApex_glueDecomp d hd δL δR)]
  simp only [mem_erase, glueDecomp, mem_union, mem_image, boundaryApexChords,
    mem_filter, mem_insert, mem_singleton]
  refine ⟨?_, fun he ↦
    ⟨((rightSub_isChord_iff hd e).mp (δR.isChord e he)).1, Or.inr ⟨e, he, rfl⟩⟩⟩
  rintro ⟨hne1, (⟨h0 | h1, _⟩ | ⟨p, hp, hpe⟩) | ⟨p, hp, hpe⟩⟩
  · exact (map_rightSubVert_ne_zero_mk hd d e h0).elim
  · exact (hne1 h1).elim
  · have hndL := (isPolygonChord_iff.mp (δL.isChord p hp)).1
    exact (left_right_map_ne hndL (by
      rw [← sym2_map_isDiag_iff (rightSubVert_injective d), ← hpe, sym2_map_isDiag_iff hinjL]
      exact hndL) hpe).elim
  · rwa [Sym2.map.injective (rightSubVert_injective d) hpe] at hp

/-! ### Coproduct Parsing Trees and Catalan Enumeration -/

/-- Recursive map sending a chordal decomposition of an `n`-gon to its coproduct parsing tree. -/
def toBinaryTree : (n : ℕ) → ChordalDecomposition n → BinaryTree Unit
  | 0, _ | 1, _ | 2, _ => .nil
  | m + 3, δ =>
    .node () (toBinaryTree (m + 4 - δ.baseApex.val) δ.leftDecomp)
      (toBinaryTree δ.baseApex.val δ.rightDecomp)
termination_by n => n
decreasing_by all_goals have := δ.baseApex_spec.1; have := δ.baseApex.isLt; omega

/-- `toBinaryTree` on `0` vertices is the empty binary tree. -/
@[simp] theorem toBinaryTree_zero (δ : ChordalDecomposition 0) : toBinaryTree 0 δ = .nil := by
  simp [toBinaryTree]

/-- `toBinaryTree` on `1` vertex is the empty binary tree. -/
@[simp] theorem toBinaryTree_one (δ : ChordalDecomposition 1) : toBinaryTree 1 δ = .nil := by
  simp [toBinaryTree]

/-- `toBinaryTree` on `2` vertices is the empty binary tree. -/
@[simp] theorem toBinaryTree_two (δ : ChordalDecomposition 2) : toBinaryTree 2 δ = .nil := by
  simp [toBinaryTree]

/-- Recursive unfolding of `toBinaryTree` on `m + 3` vertices into left and right subtrees. -/
@[simp] theorem toBinaryTree_add_three {m : ℕ} (δ : ChordalDecomposition (m + 3)) :
    toBinaryTree (m + 3) δ =
      .node () (toBinaryTree (m + 4 - δ.baseApex.val) δ.leftDecomp)
        (toBinaryTree δ.baseApex.val δ.rightDecomp) := by rw [toBinaryTree]

/-- `toBinaryTree` is invariant under vertex-count casts `castCongr`. -/
@[simp] theorem toBinaryTree_castCongr {a b : ℕ} (h : a = b) (δ : ChordalDecomposition a) :
    toBinaryTree b (castCongr h δ) = toBinaryTree a δ := by subst h; rfl

/-- Number of internal nodes in `toBinaryTree n δ` equals `n - 2` for `2 ≤ n`. -/
theorem numNodes_toBinaryTree : ∀ {n : ℕ} (_ : 2 ≤ n) (δ : ChordalDecomposition n),
    (toBinaryTree n δ).numNodes = n - 2
  | 0, hn, _ | 1, hn, _ => by omega
  | 2, _, _ => by simp [BinaryTree.numNodes]
  | m + 3, _, δ => by
    have hd := δ.baseApex_spec.1; have hdlt := δ.baseApex.isLt
    rw [toBinaryTree_add_three, BinaryTree.numNodes,
      numNodes_toBinaryTree (by omega) δ.leftDecomp,
      numNodes_toBinaryTree (by omega) δ.rightDecomp]; omega
termination_by n => n
decreasing_by all_goals have := δ.baseApex_spec.1; have := δ.baseApex.isLt; omega

/-- Inverse map reconstructing a chordal decomposition of a `(t.numNodes + 2)`-gon from a rooted
binary parsing tree `t : BinaryTree Unit`. -/
def ofBinaryTree : (t : BinaryTree Unit) → ChordalDecomposition (t.numNodes + 2)
  | .nil => ⟨∅, fun _ h ↦ (notMem_empty _ h).elim, fun _ h ↦ (notMem_empty _ h).elim, rfl⟩
  | .node () l r =>
    let d : Fin ((l.numNodes + r.numNodes) + 3) := ⟨r.numNodes + 2, by omega⟩
    have hd_val : d.val = r.numNodes + 2 := rfl
    castCongr (show (l.numNodes + r.numNodes) + 3 = (BinaryTree.node () l r).numNodes + 2 by
      simp [BinaryTree.numNodes]) (glueDecomp d (by omega)
        (castCongr (by omega) (ofBinaryTree l)) (castCongr (by omega) (ofBinaryTree r)))

/-- Left inverse: `toBinaryTree` after `ofBinaryTree` is the identity on `BinaryTree Unit`. -/
theorem toBinaryTree_ofBinaryTree : ∀ t : BinaryTree Unit,
    toBinaryTree (t.numNodes + 2) (ofBinaryTree t) = t
  | .nil => by simp [ofBinaryTree]
  | .node () l r => by
    unfold ofBinaryTree; rw [toBinaryTree_castCongr, toBinaryTree_add_three]
    set d : Fin (l.numNodes + r.numNodes + 3) := ⟨r.numNodes + 2, by omega⟩
    have hd_val : d.val = r.numNodes + 2 := rfl; have hd : 1 < d.val := by omega
    set δL := castCongr (by omega : l.numNodes + 2 = l.numNodes + r.numNodes + 4 - d.val)
      (ofBinaryTree l)
    set δR := castCongr (by omega : r.numNodes + 2 = d.val) (ofBinaryTree r)
    congr 1
    · rw [← toBinaryTree_castCongr (congrArg (fun k ↦ l.numNodes + r.numNodes + 4 - k.val)
        (baseApex_glueDecomp d hd δL δR)),
        leftDecomp_glueDecomp, toBinaryTree_castCongr, toBinaryTree_ofBinaryTree l]
    · rw [← toBinaryTree_castCongr (congrArg Fin.val (baseApex_glueDecomp d hd δL δR)),
        rightDecomp_glueDecomp, toBinaryTree_castCongr, toBinaryTree_ofBinaryTree r]

/-- Right inverse: `ofBinaryTree` after `toBinaryTree` recovers `δ` (up to vertex-count cast). -/
theorem ofBinaryTree_toBinaryTree : ∀ {n : ℕ} (hn : 2 ≤ n) (δ : ChordalDecomposition n),
    castCongr (by rw [numNodes_toBinaryTree hn δ]; omega) (ofBinaryTree (toBinaryTree n δ)) = δ
  | 0, hn, _ | 1, hn, _ => by omega
  | 2, _, δ => by
    ext e
    have h0 : ∀ (t : BinaryTree Unit) (_ : t = .nil) (h : t.numNodes + 2 = 2),
        (castCongr h (ofBinaryTree t)).chords = ∅ := by rintro _ rfl _; rfl
    rw [h0 _ (toBinaryTree_two δ)]; simp only [notMem_empty, false_iff]
    exact fun he ↦ not_isPolygonChord_of_le_three (by omega) e (δ.isChord e he)
  | m + 3, _, δ => by
    have hd := δ.baseApex_spec.1; have hdlt := δ.baseApex.isLt
    have ihL := ofBinaryTree_toBinaryTree (by omega) δ.leftDecomp
    have ihR := ofBinaryTree_toBinaryTree (by omega) δ.rightDecomp
    have hcast_trans : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : ChordalDecomposition a),
        castCongr h2 (castCongr h1 x) = castCongr (h1.trans h2) x := by rintro _ _ _ rfl rfl _; rfl
    have hglue_congr : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (d₁ : Fin (m₁ + 3)) (d₂ : Fin (m₂ + 3))
        (hd₁ : 1 < d₁.val) (hd₂ : 1 < d₂.val) (hdv : d₁.val = d₂.val)
        (δL₁ : ChordalDecomposition (m₁ + 4 - d₁.val))
        (δL₂ : ChordalDecomposition (m₂ + 4 - d₂.val))
        (δR₁ : ChordalDecomposition d₁.val) (δR₂ : ChordalDecomposition d₂.val),
        castCongr (by omega) δL₁ = δL₂ → castCongr hdv δR₁ = δR₂ →
        castCongr (by omega) (glueDecomp d₁ hd₁ δL₁ δR₁) = glueDecomp d₂ hd₂ δL₂ δR₂ := by
      rintro m₁ _ rfl d₁ d₂ hd₁ hd₂ hdv δL₁ δL₂ δR₁ δR₂ hL hR
      have : d₁ = d₂ := Fin.ext hdv; subst this; cases hL; cases hR; rfl
    have hnumL := numNodes_toBinaryTree (by omega) δ.leftDecomp
    have hnumR := numNodes_toBinaryTree (by omega) δ.rightDecomp
    have hcast_eq : ∀ {t₁ t₂ : BinaryTree Unit} (_ : t₁ = t₂) (h1 : t₁.numNodes + 2 = m + 3)
        (h2 : t₂.numNodes + 2 = m + 3),
        castCongr h1 (ofBinaryTree t₁) = castCongr h2 (ofBinaryTree t₂) := by
      rintro _ _ rfl _ _; rfl
    rw [hcast_eq (toBinaryTree_add_three δ) _ (by simp [BinaryTree.numNodes, hnumL, hnumR]; omega)]
    unfold ofBinaryTree; rw [hcast_trans]
    refine (hglue_congr (by omega) _ δ.baseApex _ hd (by change _ + 2 = _; omega) _
      δ.leftDecomp _ δ.rightDecomp ?_ ?_).trans (glueDecomp_left_right δ)
    · rw [hcast_trans]; exact ihL
    · rw [hcast_trans]; exact ihR
termination_by n => n
decreasing_by all_goals have := δ.baseApex_spec.1; have := δ.baseApex.isLt; omega

end ChordalDecomposition

/-- Canonical bijection between chordal decompositions of an `n`-gon (`3 ≤ n`) and rooted binary
parsing trees with `n - 2` internal nodes (`BinaryTree.treesOfNumNodesEq (n - 2)`). -/
def parsingTree {n : ℕ} (hn : 3 ≤ n) :
    ChordalDecomposition n ≃ BinaryTree.treesOfNumNodesEq (n - 2) where
  toFun δ := ⟨ChordalDecomposition.toBinaryTree n δ,
    BinaryTree.mem_treesOfNumNodesEq.mpr (ChordalDecomposition.numNodes_toBinaryTree (by omega) δ)⟩
  invFun t := ChordalDecomposition.castCongr
    (by have := BinaryTree.mem_treesOfNumNodesEq.mp t.2; omega)
    (ChordalDecomposition.ofBinaryTree t.1)
  left_inv δ := ChordalDecomposition.ofBinaryTree_toBinaryTree (by omega) δ
  right_inv t := Subtype.ext (by
    dsimp only; rw [ChordalDecomposition.toBinaryTree_castCongr,
      ChordalDecomposition.toBinaryTree_ofBinaryTree])

/-- Underlying binary tree of `parsingTree hn δ`. -/
@[simp] theorem coe_parsingTree {n : ℕ} (hn : 3 ≤ n) (δ : ChordalDecomposition n) :
    (parsingTree hn δ).1 = ChordalDecomposition.toBinaryTree n δ := by rfl

/-- On a triangle (`n = 3`), `parsingTree` yields the single-node binary tree. -/
theorem parsingTree_three (δ : ChordalDecomposition 3) :
    (parsingTree (le_refl 3) δ).1 = .node () .nil .nil := by
  have h2 : δ.baseApex.val = 2 := by
    rcases δ.baseApex_cases with ⟨_, h⟩ | ⟨_, _, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ <;> omega
  rw [coe_parsingTree, ChordalDecomposition.toBinaryTree_add_three,
    ← ChordalDecomposition.toBinaryTree_castCongr (show 0 + 4 - δ.baseApex.val = 2 by omega),
    ← ChordalDecomposition.toBinaryTree_castCongr h2,
    ChordalDecomposition.toBinaryTree_two, ChordalDecomposition.toBinaryTree_two]

/-- Catalan enumeration theorem: the number of chordal decompositions of an `n`-gon (`3 ≤ n`)
equals `catalan (n - 2)`. -/
theorem card_chordalDecomposition {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (ChordalDecomposition n) = catalan (n - 2) := by
  rw [Fintype.card_congr (parsingTree hn), Fintype.card_coe,
    BinaryTree.treesOfNumNodesEq_card_eq_catalan]

end Papers.arxiv_2603_08757

end
