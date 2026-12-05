module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Yamada, "Forman--Ricci Curvature on
   Contact-Sequence Temporal Networks via Spatiotemporal Prism Complexes", arXiv:2605.15685,
   https://arxiv.org/abs/2605.15685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Original and Augmented Forman–Ricci Curvature on Simplicial Complexes

Formalization of the general weighted simplicial curvature definitions, parallel-cell reduction,
uniform-weight agreement, weighted discrepancy formulas, and the time-gap modulation factor
$h(g) = (1 - g)\sqrt{g}$ from Taiki Yamada, *Forman--Ricci Curvature on Contact-Sequence Temporal
Networks via Spatiotemporal Prism Complexes* (`arXiv:2605.15685`), under standard Lean axioms.

## Main declarations

- `IsParallel`, `isParallel_def`, `isParallel_symm`, `isParallel_comm`, `isParallel_irrefl`,
  `isParallel_one_simplex_iff`, `card_inter_eq_one_of_isParallel`, `sharedVertex`,
  `sharedVertex_mem_left`, `sharedVertex_mem_right`, `singleton_sharedVertex_eq_inter`.
- `cof₂Finset`, `parallelFinset`, `codimOneCofacesFinset`, `codimOneFacesFinset`,
  `commonCodimOneCofacesFinset`, `commonCodimOneFacesFinset`.
- `formanCurvature`, `formanCurvature_eq_sum`, `formanCurvature_one_simplex_eq`,
  `augmentedFormanCurvature`, `augmentedFormanCurvature_eq_sum`.
- `formanCurvature_eq_augmentedFormanCurvature_of_const`, `formanCurvature_eq_of_const`.
- `formanCurvature_sub_augmentedFormanCurvature_eq`,
  `formanCurvature_sub_augmentedFormanCurvature_eq_factored`,
  `formanCurvature_eq_augmentedFormanCurvature_of_parallel_empty`,
  `abs_formanCurvature_sub_augmentedFormanCurvature_le`.
- `hGapFactor`, `hGapFactor_one_third`, `hGapFactor_one_third_eq`, `hGapFactor_le_max`,
  `hGapFactor_lt_max`, `hGapFactor_strictMonoOn`, `hGapFactor_strictAntiOn`,
  `abs_formanCurvature_sub_augmentedFormanCurvature_eq_hGapFactor`.

## Source correspondence

- `main.tex`:
  - `\label{def:parallel}`, `\label{lem:reduction}`: `IsParallel`, `isParallel_one_simplex_iff`,
    `card_inter_eq_one_of_isParallel`, `sharedVertex`.
  - `\label{def:forman_orig}`, `\label{def:forman_aug}`: `formanCurvature`,
    `augmentedFormanCurvature`.
  - `\label{lem:agreement}`: `formanCurvature_eq_augmentedFormanCurvature_of_const`,
    `formanCurvature_eq_of_const`.
  - `\label{prop:discrepancy}`, `\label{cor:bound}`:
    `formanCurvature_sub_augmentedFormanCurvature_eq`,
    `formanCurvature_sub_augmentedFormanCurvature_eq_factored`,
    `formanCurvature_eq_augmentedFormanCurvature_of_parallel_empty`,
    `abs_formanCurvature_sub_augmentedFormanCurvature_le`.
  - `\label{eq:hg_decomp}` and analysis of $h(g) = (1 - g)\sqrt{g}$: `hGapFactor`,
    `hGapFactor_le_max`, `hGapFactor_lt_max`, `hGapFactor_strictMonoOn`,
    `hGapFactor_strictAntiOn`, `hGapFactor_one_third`,
    `abs_formanCurvature_sub_augmentedFormanCurvature_eq_hGapFactor`.

## Formalization Notes

- In `main.tex`, the intermediate
  expansion of $\mathcal{F}(e)$ has a `+` sign before the parallel-edge sum instead of `-`,
  yielding the negated difference
  $\sqrt{w(e)\,w(v(\hat e))^2 / w(\hat e)} - w(e)\sqrt{w(e)/w(\hat e)}$. The corrected identity
  and factored form $\sqrt{w(e)/w(\hat e)}(w(e) - w(v(\hat e)))$ are proved in
  `formanCurvature_sub_augmentedFormanCurvature_eq` and
  `formanCurvature_sub_augmentedFormanCurvature_eq_factored`, matching the empirical behavior
  $\mathcal{F}(e) - \mathcal{F}_{\mathrm{aug}}(e) < 0$ when $w(e) < w(v(\hat e)) = 1$.
-/

@[expose] public section

namespace Papers.arxiv_2605_15685

/-! ### Parallel cells and 1-simplex reduction -/

section ParallelCells

variable {ι : Type*}

/-- Two simplices `α` and `α'` in `K` are parallel if both lie in `K`, they have equal
cardinality, `α' ≠ α`, and exclusively either they share a codimension-one coface in `K` or they
share a codimension-one face in `K`. -/
def IsParallel (K : PreAbstractSimplicialComplex ι) (α α' : Finset ι) : Prop :=
  α ∈ K ∧ α' ∈ K ∧ α.card = α'.card ∧ α' ≠ α ∧
    Xor (∃ β ∈ K, α ⊂ β ∧ α' ⊂ β ∧ β.card = α.card + 1)
        (∃ γ ∈ K, γ ⊂ α ∧ γ ⊂ α' ∧ γ.card + 1 = α.card)

/-- Definitional characterization of `IsParallel`. -/
theorem isParallel_def (K : PreAbstractSimplicialComplex ι) (α α' : Finset ι) :
    IsParallel K α α' ↔
      α ∈ K ∧ α' ∈ K ∧ α.card = α'.card ∧ α' ≠ α ∧
        Xor (∃ β ∈ K, α ⊂ β ∧ α' ⊂ β ∧ β.card = α.card + 1)
            (∃ γ ∈ K, γ ⊂ α ∧ γ ⊂ α' ∧ γ.card + 1 = α.card) :=
  Iff.rfl

/-- Left simplex membership extracted from `IsParallel`. -/
theorem IsParallel.mem_left {K : PreAbstractSimplicialComplex ι} {α α' : Finset ι}
    (h : IsParallel K α α') : α ∈ K :=
  h.1

/-- Right simplex membership extracted from `IsParallel`. -/
theorem IsParallel.mem_right {K : PreAbstractSimplicialComplex ι} {α α' : Finset ι}
    (h : IsParallel K α α') : α' ∈ K :=
  h.2.1

/-- Equal cardinality extracted from `IsParallel`. -/
theorem IsParallel.card_eq {K : PreAbstractSimplicialComplex ι} {α α' : Finset ι}
    (h : IsParallel K α α') : α.card = α'.card :=
  h.2.2.1

/-- Distinctness (`α' ≠ α`) extracted from `IsParallel`. -/
theorem IsParallel.ne {K : PreAbstractSimplicialComplex ι} {α α' : Finset ι}
    (h : IsParallel K α α') : α' ≠ α :=
  h.2.2.2.1

/-- Distinctness (`α ≠ α'`) extracted from `IsParallel`. -/
theorem IsParallel.ne' {K : PreAbstractSimplicialComplex ι} {α α' : Finset ι}
    (h : IsParallel K α α') : α ≠ α' :=
  h.2.2.2.1.symm

/-- No simplex is parallel to itself. -/
theorem isParallel_irrefl (K : PreAbstractSimplicialComplex ι) (α : Finset ι) :
    ¬ IsParallel K α α :=
  fun h ↦ h.2.2.2.1 rfl

/-- Parallelism of simplices is symmetric. -/
theorem isParallel_symm {K : PreAbstractSimplicialComplex ι} {α α' : Finset ι}
    (h : IsParallel K α α') : IsParallel K α' α := by
  obtain ⟨hα, hα', hcard, hne, hxor⟩ := h
  refine ⟨hα', hα, hcard.symm, hne.symm, ?_⟩
  have hA : (∃ β ∈ K, α ⊂ β ∧ α' ⊂ β ∧ β.card = α.card + 1) ↔
      (∃ β ∈ K, α' ⊂ β ∧ α ⊂ β ∧ β.card = α'.card + 1) := by
    simp only [hcard]
    exact exists_congr fun β ↦ by constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h3, h2, h4⟩
  have hB : (∃ γ ∈ K, γ ⊂ α ∧ γ ⊂ α' ∧ γ.card + 1 = α.card) ↔
      (∃ γ ∈ K, γ ⊂ α' ∧ γ ⊂ α ∧ γ.card + 1 = α'.card) := by
    simp only [hcard]
    exact exists_congr fun γ ↦ by constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h3, h2, h4⟩
  rcases hxor with ⟨h1, hn2⟩ | ⟨h2, hn1⟩
  · exact Or.inl ⟨hA.mp h1, fun h ↦ hn2 (hB.mpr h)⟩
  · exact Or.inr ⟨hB.mp h2, fun h ↦ hn1 (hA.mpr h)⟩

/-- Dot-notation alias for `isParallel_symm`. -/
theorem IsParallel.symm {K : PreAbstractSimplicialComplex ι} {α α' : Finset ι}
    (h : IsParallel K α α') : IsParallel K α' α :=
  isParallel_symm h

/-- Symmetry equivalence for `IsParallel`. -/
theorem isParallel_comm {K : PreAbstractSimplicialComplex ι} {α α' : Finset ι} :
    IsParallel K α α' ↔ IsParallel K α' α :=
  ⟨isParallel_symm, isParallel_symm⟩

/-- On a simplicial complex, two distinct `1`-simplices `α` and `α'` are parallel if and only if
they share at least one vertex and are not contained in a common `2`-simplex. -/
theorem isParallel_one_simplex_iff [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {α α' : Finset ι} (hα : α ∈ K) (hα' : α' ∈ K) (hcα : α.card = 2) (hcα' : α'.card = 2)
    (hne : α ≠ α') :
    IsParallel K α α' ↔ (α ∩ α').Nonempty ∧ ¬ ∃ β ∈ K, β.card = 3 ∧ α ⊂ β ∧ α' ⊂ β := by
  have hA_to_B : (∃ β ∈ K, α ⊂ β ∧ α' ⊂ β ∧ β.card = α.card + 1) →
      (∃ γ ∈ K, γ ⊂ α ∧ γ ⊂ α' ∧ γ.card + 1 = α.card) := by
    rintro ⟨β, _, hαβ, hα'β, hβc⟩
    have hunion : (α ∪ α') ⊆ β := Finset.union_subset hαβ.subset hα'β.subset
    have hcard_le : (α ∪ α').card ≤ β.card := Finset.card_le_card hunion
    have hsum := Finset.card_union_add_card_inter α α'
    have hinter_pos : 0 < (α ∩ α').card := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hinter_pos
    rw [Finset.mem_inter] at hv
    refine ⟨{v}, ?_, ?_, ?_, ?_⟩
    · exact (K.isRelLowerSet_faces hα).2 (Finset.singleton_subset_iff.mpr hv.1)
        (Finset.singleton_nonempty v)
    · rw [Finset.ssubset_iff_subset_ne]
      exact ⟨Finset.singleton_subset_iff.mpr hv.1, fun h ↦ by
        have := congrArg Finset.card h; simp at this; omega⟩
    · rw [Finset.ssubset_iff_subset_ne]
      exact ⟨Finset.singleton_subset_iff.mpr hv.2, fun h ↦ by
        have := congrArg Finset.card h; simp at this; omega⟩
    · simp [hcα]
  constructor
  · intro hpar
    rcases hpar.2.2.2.2 with ⟨hA, hnB⟩ | ⟨hB, hnA⟩
    · exact (hnB (hA_to_B hA)).elim
    · obtain ⟨γ, _, hγα, hγα', hγc⟩ := hB
      have hγ_pos : 0 < γ.card := by omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hγ_pos
      refine ⟨⟨v, Finset.mem_inter.mpr ⟨hγα.subset hv, hγα'.subset hv⟩⟩, ?_⟩
      rintro ⟨β, hβK, hβc, hαβ, hα'β⟩
      exact hnA ⟨β, hβK, hαβ, hα'β, by omega⟩
  · rintro ⟨⟨v, hv⟩, hnβ⟩
    rw [Finset.mem_inter] at hv
    refine ⟨hα, hα', by omega, hne.symm, Or.inr ⟨?_, ?_⟩⟩
    · refine ⟨{v}, ?_, ?_, ?_, by simp [hcα]⟩
      · exact (K.isRelLowerSet_faces hα).2 (Finset.singleton_subset_iff.mpr hv.1)
          (Finset.singleton_nonempty v)
      · rw [Finset.ssubset_iff_subset_ne]
        exact ⟨Finset.singleton_subset_iff.mpr hv.1, fun h ↦ by
          have := congrArg Finset.card h; simp at this; omega⟩
      · rw [Finset.ssubset_iff_subset_ne]
        exact ⟨Finset.singleton_subset_iff.mpr hv.2, fun h ↦ by
          have := congrArg Finset.card h; simp at this; omega⟩
    · rintro ⟨β, hβK, hαβ, hα'β, hβc⟩
      exact hnβ ⟨β, hβK, by omega, hαβ, hα'β⟩

/-- Any two parallel `1`-simplices share exactly one vertex. -/
theorem card_inter_eq_one_of_isParallel [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {e e' : Finset ι} (hpar : IsParallel K e e') (he : e.card = 2) : (e ∩ e').card = 1 := by
  have he' : e'.card = 2 := by rw [← hpar.card_eq, he]
  have hinter : (e ∩ e').Nonempty :=
    ((isParallel_one_simplex_iff hpar.mem_left hpar.mem_right he he' hpar.ne').mp hpar).1
  have hpos : 0 < (e ∩ e').card := Finset.Nonempty.card_pos hinter
  have hle : (e ∩ e').card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq he
  by_contra hne1
  have hcard2 : (e ∩ e').card = 2 := by omega
  have heq_left : e ∩ e' = e :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have hsub : e ⊆ e' := by rw [← heq_left]; exact Finset.inter_subset_right
  exact hpar.ne' (Finset.eq_of_subset_of_card_le hsub (by omega))

/-- Canonical choice of a vertex shared by two edges `e` and `e'`, returning the chosen element of
`e ∩ e'` when the intersection is nonempty. -/
noncomputable def sharedVertex [DecidableEq ι] [Nonempty ι] (e e' : Finset ι) : ι :=
  if h : (e ∩ e').Nonempty then h.choose else Classical.arbitrary ι

/-- Definitional equation for `sharedVertex`. -/
theorem sharedVertex_def [DecidableEq ι] [Nonempty ι] (e e' : Finset ι) :
    sharedVertex e e' = if h : (e ∩ e').Nonempty then h.choose else Classical.arbitrary ι :=
  rfl

/-- When `e ∩ e'` is nonempty, `sharedVertex e e'` lies in `e ∩ e'`. -/
theorem sharedVertex_mem_inter [DecidableEq ι] [Nonempty ι] {e e' : Finset ι}
    (h : (e ∩ e').Nonempty) : sharedVertex e e' ∈ e ∩ e' := by
  rw [sharedVertex_def, dite_eq_left h]
  exact h.choose_spec

/-- When `e ∩ e'` is nonempty, `sharedVertex e e'` lies in `e`. -/
@[simp]
theorem sharedVertex_mem_left [DecidableEq ι] [Nonempty ι] {e e' : Finset ι}
    (h : (e ∩ e').Nonempty) : sharedVertex e e' ∈ e :=
  (Finset.mem_inter.mp (sharedVertex_mem_inter h)).1

/-- When `e ∩ e'` is nonempty, `sharedVertex e e'` lies in `e'`. -/
@[simp]
theorem sharedVertex_mem_right [DecidableEq ι] [Nonempty ι] {e e' : Finset ι}
    (h : (e ∩ e').Nonempty) : sharedVertex e e' ∈ e' :=
  (Finset.mem_inter.mp (sharedVertex_mem_inter h)).2

/-- When `(e ∩ e').card = 1`, `{sharedVertex e e'} = e ∩ e'`. -/
theorem singleton_sharedVertex_eq_inter [DecidableEq ι] [Nonempty ι] {e e' : Finset ι}
    (h : (e ∩ e').card = 1) : ({sharedVertex e e'} : Finset ι) = e ∩ e' := by
  have hne : (e ∩ e').Nonempty := Finset.card_pos.mp (by omega)
  have hmem : sharedVertex e e' ∈ e ∩ e' := sharedVertex_mem_inter hne
  exact (Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun x hx ↦
    Finset.card_le_one.mp h.le x hx (sharedVertex e e') hmem⟩).symm

/-- For parallel `1`-simplices `e` and `e'`, `{sharedVertex e e'}` is a `0`-simplex of `K`. -/
theorem IsParallel.singleton_sharedVertex_mem [DecidableEq ι] [Nonempty ι]
    {K : PreAbstractSimplicialComplex ι} {e e' : Finset ι} (hpar : IsParallel K e e')
    (he : e.card = 2) : ({sharedVertex e e'} : Finset ι) ∈ K := by
  have hcard : (e ∩ e').card = 1 := card_inter_eq_one_of_isParallel hpar he
  have hne : (e ∩ e').Nonempty := Finset.card_pos.mp (by omega)
  exact (K.isRelLowerSet_faces hpar.mem_left).2
    (Finset.singleton_subset_iff.mpr (sharedVertex_mem_left hne)) (Finset.singleton_nonempty _)

end ParallelCells

/-! ### Finite coface, face, and parallel sets -/

section FiniteSets

variable {ι : Type*}

/-- Finite set of `2`-simplex cofaces containing an edge `e` in a finite complex `K`. -/
noncomputable def cof₂Finset (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (e : Finset ι) : Finset (Finset ι) := by
  classical
  exact hK.toFinset.filter fun T ↦ e ⊂ T ∧ T.card = 3

/-- Membership characterization for `cof₂Finset`. -/
@[simp, grind =]
theorem mem_cof₂Finset {K : PreAbstractSimplicialComplex ι} {hK : K.faces.Finite}
    {e T : Finset ι} :
    T ∈ cof₂Finset K hK e ↔ T ∈ K ∧ e ⊂ T ∧ T.card = 3 := by
  classical
  change T ∈ hK.toFinset.filter (fun T ↦ e ⊂ T ∧ T.card = 3) ↔ _
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Finite set of simplices parallel to `e` in a finite complex `K`. -/
noncomputable def parallelFinset (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (e : Finset ι) : Finset (Finset ι) := by
  classical
  exact hK.toFinset.filter fun e' ↦ IsParallel K e e'

/-- Membership characterization for `parallelFinset`. -/
@[simp, grind =]
theorem mem_parallelFinset {K : PreAbstractSimplicialComplex ι} {hK : K.faces.Finite}
    {e e' : Finset ι} :
    e' ∈ parallelFinset K hK e ↔ IsParallel K e e' := by
  classical
  change e' ∈ hK.toFinset.filter (fun e' ↦ IsParallel K e e') ↔ _
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.mem_right, h⟩⟩

/-- Finite set of codimension-one cofaces of `α` in a finite complex `K`. -/
noncomputable def codimOneCofacesFinset (K : PreAbstractSimplicialComplex ι)
    (hK : K.faces.Finite) (α : Finset ι) : Finset (Finset ι) := by
  classical
  exact hK.toFinset.filter fun β ↦ α ⊂ β ∧ β.card = α.card + 1

/-- Membership characterization for `codimOneCofacesFinset`. -/
@[simp, grind =]
theorem mem_codimOneCofacesFinset {K : PreAbstractSimplicialComplex ι} {hK : K.faces.Finite}
    {α β : Finset ι} :
    β ∈ codimOneCofacesFinset K hK α ↔ β ∈ K ∧ α ⊂ β ∧ β.card = α.card + 1 := by
  classical
  change β ∈ hK.toFinset.filter (fun β ↦ α ⊂ β ∧ β.card = α.card + 1) ↔ _
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Finite set of codimension-one faces of `α` in a finite complex `K`. -/
noncomputable def codimOneFacesFinset (K : PreAbstractSimplicialComplex ι)
    (hK : K.faces.Finite) (α : Finset ι) : Finset (Finset ι) := by
  classical
  exact hK.toFinset.filter fun γ ↦ γ ⊂ α ∧ γ.card + 1 = α.card

/-- Membership characterization for `codimOneFacesFinset`. -/
@[simp, grind =]
theorem mem_codimOneFacesFinset {K : PreAbstractSimplicialComplex ι} {hK : K.faces.Finite}
    {α γ : Finset ι} :
    γ ∈ codimOneFacesFinset K hK α ↔ γ ∈ K ∧ γ ⊂ α ∧ γ.card + 1 = α.card := by
  classical
  change γ ∈ hK.toFinset.filter (fun γ ↦ γ ⊂ α ∧ γ.card + 1 = α.card) ↔ _
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Finite set of common codimension-one cofaces of `α` and `α'` in a finite complex `K`. -/
noncomputable def commonCodimOneCofacesFinset (K : PreAbstractSimplicialComplex ι)
    (hK : K.faces.Finite) (α α' : Finset ι) : Finset (Finset ι) := by
  classical
  exact hK.toFinset.filter fun β ↦ α ⊂ β ∧ α' ⊂ β ∧ β.card = α.card + 1

/-- Membership characterization for `commonCodimOneCofacesFinset`. -/
@[simp, grind =]
theorem mem_commonCodimOneCofacesFinset {K : PreAbstractSimplicialComplex ι}
    {hK : K.faces.Finite} {α α' β : Finset ι} :
    β ∈ commonCodimOneCofacesFinset K hK α α' ↔
      β ∈ K ∧ α ⊂ β ∧ α' ⊂ β ∧ β.card = α.card + 1 := by
  classical
  change β ∈ hK.toFinset.filter (fun β ↦ α ⊂ β ∧ α' ⊂ β ∧ β.card = α.card + 1) ↔ _
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Finite set of common codimension-one faces of `α` and `α'` in a finite complex `K`. -/
noncomputable def commonCodimOneFacesFinset (K : PreAbstractSimplicialComplex ι)
    (hK : K.faces.Finite) (α α' : Finset ι) : Finset (Finset ι) := by
  classical
  exact hK.toFinset.filter fun γ ↦ γ ⊂ α ∧ γ ⊂ α' ∧ γ.card + 1 = α.card

/-- Membership characterization for `commonCodimOneFacesFinset`. -/
@[simp, grind =]
theorem mem_commonCodimOneFacesFinset {K : PreAbstractSimplicialComplex ι}
    {hK : K.faces.Finite} {α α' γ : Finset ι} :
    γ ∈ commonCodimOneFacesFinset K hK α α' ↔
      γ ∈ K ∧ γ ⊂ α ∧ γ ⊂ α' ∧ γ.card + 1 = α.card := by
  classical
  change γ ∈ hK.toFinset.filter (fun γ ↦ γ ⊂ α ∧ γ ⊂ α' ∧ γ.card + 1 = α.card) ↔ _
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- For a `1`-simplex `e`, `codimOneCofacesFinset` coincides with `cof₂Finset`. -/
theorem codimOneCofacesFinset_eq_cof₂Finset {K : PreAbstractSimplicialComplex ι}
    {hK : K.faces.Finite} {e : Finset ι} (he : e.card = 2) :
    codimOneCofacesFinset K hK e = cof₂Finset K hK e := by
  ext T
  simp [he]

end FiniteSets

/-! ### Original and augmented Forman–Ricci curvatures -/

section FormanDefinitions

variable {ι : Type*}

/-- Original weighted Forman–Ricci curvature of a simplex `α` in a simplicial complex `K`,
evaluated using the general CW formula via `finsum`. -/
noncomputable def formanCurvature (K : PreAbstractSimplicialComplex ι) (w : Finset ι → ℝ)
    (α : Finset ι) : ℝ :=
  w α *
    ((∑ᶠ β : { β : Finset ι // β ∈ K ∧ α ⊂ β ∧ β.card = α.card + 1 }, w α / w β.1) +
     (∑ᶠ γ : { γ : Finset ι // γ ∈ K ∧ γ ⊂ α ∧ γ.card + 1 = α.card }, w γ.1 / w α) -
     ∑ᶠ α' : { α' : Finset ι // IsParallel K α α' },
       |(∑ᶠ β : { β : Finset ι // β ∈ K ∧ α ⊂ β ∧ α'.1 ⊂ β ∧ β.card = α.card + 1 },
            Real.sqrt (w α * w α'.1) / w β.1) -
        (∑ᶠ γ : { γ : Finset ι // γ ∈ K ∧ γ ⊂ α ∧ γ ⊂ α'.1 ∧ γ.card + 1 = α.card },
            w γ.1 / Real.sqrt (w α * w α'.1))|)

/-- Definitional equation for `formanCurvature`. -/
theorem formanCurvature_def (K : PreAbstractSimplicialComplex ι) (w : Finset ι → ℝ)
    (α : Finset ι) :
    formanCurvature K w α =
      w α *
        ((∑ᶠ β : { β : Finset ι // β ∈ K ∧ α ⊂ β ∧ β.card = α.card + 1 }, w α / w β.1) +
         (∑ᶠ γ : { γ : Finset ι // γ ∈ K ∧ γ ⊂ α ∧ γ.card + 1 = α.card }, w γ.1 / w α) -
         ∑ᶠ α' : { α' : Finset ι // IsParallel K α α' },
           |(∑ᶠ β : { β : Finset ι // β ∈ K ∧ α ⊂ β ∧ α'.1 ⊂ β ∧ β.card = α.card + 1 },
                Real.sqrt (w α * w α'.1) / w β.1) -
            (∑ᶠ γ : { γ : Finset ι // γ ∈ K ∧ γ ⊂ α ∧ γ ⊂ α'.1 ∧ γ.card + 1 = α.card },
                w γ.1 / Real.sqrt (w α * w α'.1))|) :=
  rfl

/-- Augmented Forman–Ricci curvature of a `1`-simplex `e` in a simplicial complex `K`. -/
noncomputable def augmentedFormanCurvature (K : PreAbstractSimplicialComplex ι)
    (w : Finset ι → ℝ) (e : Finset ι) : ℝ :=
  w e *
    ((∑ v ∈ e, w {v} / w e) +
     (∑ᶠ T : { T : Finset ι // T ∈ K ∧ e ⊂ T ∧ T.card = 3 }, w e / w T.1) -
     ∑ᶠ e' : { e' : Finset ι // IsParallel K e e' }, Real.sqrt (w e / w e'.1))

/-- Definitional equation for `augmentedFormanCurvature`. -/
theorem augmentedFormanCurvature_def (K : PreAbstractSimplicialComplex ι) (w : Finset ι → ℝ)
    (e : Finset ι) :
    augmentedFormanCurvature K w e =
      w e *
        ((∑ v ∈ e, w {v} / w e) +
         (∑ᶠ T : { T : Finset ι // T ∈ K ∧ e ⊂ T ∧ T.card = 3 }, w e / w T.1) -
         ∑ᶠ e' : { e' : Finset ι // IsParallel K e e' }, Real.sqrt (w e / w e'.1)) :=
  rfl

private lemma finsum_subtype_eq_sum_of_iff {α : Type*} {P : α → Prop} {S : Finset α}
    (hSP : ∀ x, x ∈ S ↔ P x) (f : α → ℝ) :
    (∑ᶠ x : { x : α // P x }, f x.1) = ∑ x ∈ S, f x := by
  have hset : {x | P x} = (S : Set α) := by
    ext x
    exact (hSP x).symm
  rw [finsum_subtype_eq_finsum_cond]
  simpa [finsum_mem_def] using by
    have : (∑ᶠ (i : α) (_ : P i), f i) = ∑ᶠ i ∈ (S : Set α), f i :=
      finsum_mem_congr hset fun _ _ ↦ rfl
    rw [this, finsum_mem_coe_finset]

/-- On a finite simplicial complex `K`, the `finsum` terms in `formanCurvature` evaluate to
finite sums over the corresponding helper finsets. -/
theorem formanCurvature_eq_sum (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (w : Finset ι → ℝ) (α : Finset ι) :
    formanCurvature K w α =
      w α *
        ((∑ β ∈ codimOneCofacesFinset K hK α, w α / w β) +
         (∑ γ ∈ codimOneFacesFinset K hK α, w γ / w α) -
         ∑ α' ∈ parallelFinset K hK α,
           |(∑ β ∈ commonCodimOneCofacesFinset K hK α α',
                Real.sqrt (w α * w α') / w β) -
            (∑ γ ∈ commonCodimOneFacesFinset K hK α α',
                w γ / Real.sqrt (w α * w α'))|) := by
  rw [formanCurvature_def]
  have h1 := finsum_subtype_eq_sum_of_iff
    (fun β ↦ mem_codimOneCofacesFinset (K := K) (hK := hK) (α := α) (β := β)) (fun β ↦ w α / w β)
  have h2 := finsum_subtype_eq_sum_of_iff
    (fun γ ↦ mem_codimOneFacesFinset (K := K) (hK := hK) (α := α) (γ := γ)) (fun γ ↦ w γ / w α)
  have h3 := finsum_subtype_eq_sum_of_iff
    (fun α' ↦ mem_parallelFinset (K := K) (hK := hK) (e := α) (e' := α'))
    (fun α' ↦
      |(∑ᶠ β : { β : Finset ι // β ∈ K ∧ α ⊂ β ∧ α' ⊂ β ∧ β.card = α.card + 1 },
            Real.sqrt (w α * w α') / w β.1) -
        (∑ᶠ γ : { γ : Finset ι // γ ∈ K ∧ γ ⊂ α ∧ γ ⊂ α' ∧ γ.card + 1 = α.card },
            w γ.1 / Real.sqrt (w α * w α'))|)
  rw [h1, h2, h3]
  congr 2
  refine Finset.sum_congr rfl fun α' _ ↦ ?_
  have h3a := finsum_subtype_eq_sum_of_iff
    (fun β ↦ mem_commonCodimOneCofacesFinset (K := K) (hK := hK) (α := α) (α' := α') (β := β))
    (fun β ↦ Real.sqrt (w α * w α') / w β)
  have h3b := finsum_subtype_eq_sum_of_iff
    (fun γ ↦ mem_commonCodimOneFacesFinset (K := K) (hK := hK) (α := α) (α' := α') (γ := γ))
    (fun γ ↦ w γ / Real.sqrt (w α * w α'))
  rw [h3a, h3b]

/-- On a finite simplicial complex `K`, the `finsum` terms in `augmentedFormanCurvature` evaluate
to finite sums over `cof₂Finset` and `parallelFinset`. -/
theorem augmentedFormanCurvature_eq_sum (K : PreAbstractSimplicialComplex ι)
    (hK : K.faces.Finite) (w : Finset ι → ℝ) (e : Finset ι) :
    augmentedFormanCurvature K w e =
      w e *
        ((∑ v ∈ e, w {v} / w e) +
         (∑ T ∈ cof₂Finset K hK e, w e / w T) -
         ∑ e' ∈ parallelFinset K hK e, Real.sqrt (w e / w e')) := by
  rw [augmentedFormanCurvature_def]
  have h1 := finsum_subtype_eq_sum_of_iff
    (fun T ↦ mem_cof₂Finset (K := K) (hK := hK) (e := e) (T := T)) (fun T ↦ w e / w T)
  have h2 := finsum_subtype_eq_sum_of_iff
    (fun e' ↦ mem_parallelFinset (K := K) (hK := hK) (e := e) (e' := e'))
    (fun e' ↦ Real.sqrt (w e / w e'))
  rw [h1, h2]

private lemma codimOneFacesFinset_one_simplex [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {hK : K.faces.Finite} {e : Finset ι}
    (he : e ∈ K) (he2 : e.card = 2) :
    codimOneFacesFinset K hK e = e.image (fun v ↦ ({v} : Finset ι)) := by
  ext γ
  rw [mem_codimOneFacesFinset, Finset.mem_image]
  constructor
  · rintro ⟨_, hγe, hγc⟩
    have hcard1 : γ.card = 1 := by omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
    exact ⟨v, hγe.subset (Finset.mem_singleton_self v), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(K.isRelLowerSet_faces he).2 (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v), ?_, by simp [he2]⟩
    rw [Finset.ssubset_iff_subset_ne]
    exact ⟨Finset.singleton_subset_iff.mpr hv, fun h ↦ by
      have := congrArg Finset.card h; simp at this; omega⟩

/-- Reduction of the original Forman–Ricci curvature on a `1`-simplex `e` with positive weights:
the parallel-edge absolute value has no common `2`-coface contribution and collapses to the single
shared-vertex term `w {sharedVertex e e'} / Real.sqrt (w e * w e')`. -/
theorem formanCurvature_one_simplex_eq [DecidableEq ι] [Nonempty ι]
    (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite) (w : Finset ι → ℝ)
    (hw : ∀ σ ∈ K, 0 < w σ) {e : Finset ι} (he : e ∈ K) (he2 : e.card = 2) :
    formanCurvature K w e =
      w e *
        ((∑ v ∈ e, w {v} / w e) +
         (∑ T ∈ cof₂Finset K hK e, w e / w T) -
         ∑ e' ∈ parallelFinset K hK e,
           w {sharedVertex e e'} / Real.sqrt (w e * w e')) := by
  rw [formanCurvature_eq_sum K hK w e]
  rw [codimOneCofacesFinset_eq_cof₂Finset he2]
  rw [codimOneFacesFinset_one_simplex he he2]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
  rw [add_comm (∑ T ∈ cof₂Finset K hK e, w e / w T) (∑ v ∈ e, w {v} / w e)]
  congr 2
  refine Finset.sum_congr rfl fun e' he' ↦ ?_
  rw [mem_parallelFinset] at he'
  have he'2 : e'.card = 2 := by rw [← he'.card_eq, he2]
  have hred := (isParallel_one_simplex_iff he he'.mem_right he2 he'2 he'.ne').mp he'
  have hcof_empty : commonCodimOneCofacesFinset K hK e e' = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro β hβ
    rw [mem_commonCodimOneCofacesFinset] at hβ
    exact hred.2 ⟨β, hβ.1, by omega, hβ.2.1, hβ.2.2.1⟩
  have hinter_card : (e ∩ e').card = 1 := card_inter_eq_one_of_isParallel he' he2
  have hinter_ne : (e ∩ e').Nonempty := Finset.card_pos.mp (by omega)
  have hsing_eq : ({sharedVertex e e'} : Finset ι) = e ∩ e' :=
    singleton_sharedVertex_eq_inter hinter_card
  have hface_sing : commonCodimOneFacesFinset K hK e e' = {{sharedVertex e e'}} := by
    ext γ
    rw [mem_commonCodimOneFacesFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hγe, hγe', hγc⟩
      have hsub : γ ⊆ e ∩ e' := Finset.subset_inter hγe.subset hγe'.subset
      have hcard1 : γ.card = 1 := by omega
      rw [← hsing_eq] at hsub
      exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard1])
    · rintro rfl
      refine ⟨he'.singleton_sharedVertex_mem he2, ?_, ?_, by simp [he2]⟩
      · rw [Finset.ssubset_iff_subset_ne]
        exact ⟨Finset.singleton_subset_iff.mpr (sharedVertex_mem_left hinter_ne), fun h ↦ by
          have := congrArg Finset.card h; simp at this; omega⟩
      · rw [Finset.ssubset_iff_subset_ne]
        exact ⟨Finset.singleton_subset_iff.mpr (sharedVertex_mem_right hinter_ne), fun h ↦ by
          have := congrArg Finset.card h; simp at this; omega⟩
  rw [hcof_empty, Finset.sum_empty, hface_sing, Finset.sum_singleton, zero_sub, abs_neg]
  have hpos_v : 0 < w {sharedVertex e e'} := hw _ (he'.singleton_sharedVertex_mem he2)
  exact abs_of_nonneg (div_nonneg hpos_v.le (Real.sqrt_nonneg _))

end FormanDefinitions

/-! ### Agreement under uniform weights and weighted discrepancy -/

section Comparison

variable {ι : Type*}

/-- Under positive constant simplex weights, the original and augmented Forman–Ricci curvatures
coincide on every `1`-simplex `e ∈ K`. -/
theorem formanCurvature_eq_augmentedFormanCurvature_of_const
    (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite) (w : Finset ι → ℝ)
    {w₀ : ℝ} (hw₀ : 0 < w₀) (hw : ∀ σ ∈ K, w σ = w₀)
    {e : Finset ι} (he : e ∈ K) (he2 : e.card = 2) :
    formanCurvature K w e = augmentedFormanCurvature K w e := by
  classical
  have hne_ι : Nonempty ι :=
    ⟨(Finset.card_pos.mp (by omega : 0 < e.card)).choose⟩
  have hw_pos : ∀ σ ∈ K, 0 < w σ := fun σ hσ ↦ (hw σ hσ).symm ▸ hw₀
  rw [formanCurvature_one_simplex_eq K hK w hw_pos he he2,
    augmentedFormanCurvature_eq_sum K hK w e]
  congr 2
  refine Finset.sum_congr rfl fun e' he' ↦ ?_
  rw [mem_parallelFinset] at he'
  have hw_e : w e = w₀ := hw e he
  have hw_e' : w e' = w₀ := hw e' he'.mem_right
  have hw_v : w {sharedVertex e e'} = w₀ := hw _ (he'.singleton_sharedVertex_mem he2)
  rw [hw_e, hw_e', hw_v, div_self hw₀.ne', Real.sqrt_one, ← sq, Real.sqrt_sq hw₀.le,
    div_self hw₀.ne']

/-- Explicit combinatorial evaluation of `formanCurvature` under positive constant weights `w₀`. -/
theorem formanCurvature_eq_of_const (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (w : Finset ι → ℝ) {w₀ : ℝ} (hw₀ : 0 < w₀) (hw : ∀ σ ∈ K, w σ = w₀)
    {e : Finset ι} (he : e ∈ K) (he2 : e.card = 2) :
    formanCurvature K w e =
      w₀ * (2 + ((cof₂Finset K hK e).card : ℝ) - ((parallelFinset K hK e).card : ℝ)) := by
  classical
  rw [formanCurvature_eq_augmentedFormanCurvature_of_const K hK w hw₀ hw he he2]
  rw [augmentedFormanCurvature_eq_sum K hK w e]
  have hw_e : w e = w₀ := hw e he
  have hv_sum : ∑ v ∈ e, w {v} / w e = (2 : ℝ) := by
    have hterm : ∀ v ∈ e, w {v} / w e = (1 : ℝ) := fun v hv ↦ by
      have hvK : ({v} : Finset ι) ∈ K :=
        (K.isRelLowerSet_faces he).2 (Finset.singleton_subset_iff.mpr hv)
          (Finset.singleton_nonempty v)
      rw [hw {v} hvK, hw_e, div_self hw₀.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, he2, nsmul_eq_mul, mul_one]
    norm_num
  have hcof_sum : ∑ T ∈ cof₂Finset K hK e, w e / w T = ((cof₂Finset K hK e).card : ℝ) := by
    have hterm : ∀ T ∈ cof₂Finset K hK e, w e / w T = (1 : ℝ) := fun T hT ↦ by
      rw [mem_cof₂Finset] at hT
      rw [hw_e, hw T hT.1, div_self hw₀.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpar_sum :
      ∑ e' ∈ parallelFinset K hK e, Real.sqrt (w e / w e') =
        ((parallelFinset K hK e).card : ℝ) := by
    have hterm : ∀ e' ∈ parallelFinset K hK e, Real.sqrt (w e / w e') = (1 : ℝ) := fun e' he' ↦ by
      rw [mem_parallelFinset] at he'
      rw [hw_e, hw e' he'.mem_right, div_self hw₀.ne', Real.sqrt_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hv_sum, hcof_sum, hpar_sum, hw_e]

private lemma mul_div_sqrt_mul_eq_sqrt_mul_sq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a * (c / Real.sqrt (a * b)) = Real.sqrt (a * c ^ 2 / b) := by
  have ha_sq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  rw [Real.sqrt_mul ha.le, Real.sqrt_div (mul_nonneg ha.le (sq_nonneg c)),
    Real.sqrt_mul ha.le, Real.sqrt_sq hc.le]
  have hsqa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsqb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  field_simp [hsqa, hsqb]
  rw [sq, ha_sq]

private lemma mul_sqrt_div_sub_sqrt_eq_factored {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    a * Real.sqrt (a / b) - Real.sqrt (a * c ^ 2 / b) = Real.sqrt (a / b) * (a - c) := by
  have hdiv : a * c ^ 2 / b = (a / b) * c ^ 2 := by ring
  rw [hdiv, Real.sqrt_mul (div_nonneg ha.le hb.le), Real.sqrt_sq hc.le]
  ring

private lemma sub_mul_add_cancel_aux {α : Type*} {c : ℝ} {s : Finset α} {f g : α → ℝ}
    (x : ℝ) :
    c * (x - ∑ i ∈ s, f i) - c * (x - ∑ i ∈ s, g i) =
      (∑ i ∈ s, c * g i) - ∑ i ∈ s, c * f i := by
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Closed-form pointwise discrepancy between original and augmented Forman–Ricci curvature on any
`1`-simplex `e` with positive weights (with signs repaired relative to the source typo). -/
theorem formanCurvature_sub_augmentedFormanCurvature_eq [DecidableEq ι] [Nonempty ι]
    (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite) (w : Finset ι → ℝ)
    (hw : ∀ σ ∈ K, 0 < w σ) {e : Finset ι} (he : e ∈ K) (he2 : e.card = 2) :
    formanCurvature K w e - augmentedFormanCurvature K w e =
      ∑ e' ∈ parallelFinset K hK e,
        (w e * Real.sqrt (w e / w e') - Real.sqrt (w e * w {sharedVertex e e'} ^ 2 / w e')) := by
  rw [formanCurvature_one_simplex_eq K hK w hw he he2,
    augmentedFormanCurvature_eq_sum K hK w e]
  rw [sub_mul_add_cancel_aux, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e' he' ↦ ?_
  rw [mem_parallelFinset] at he'
  rw [mul_div_sqrt_mul_eq_sqrt_mul_sq (hw e he) (hw e' he'.mem_right)
    (hw _ (he'.singleton_sharedVertex_mem he2))]

/-- Factored form of the pointwise discrepancy between original and augmented Forman–Ricci
curvatures on a `1`-simplex `e`. -/
theorem formanCurvature_sub_augmentedFormanCurvature_eq_factored [DecidableEq ι] [Nonempty ι]
    (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite) (w : Finset ι → ℝ)
    (hw : ∀ σ ∈ K, 0 < w σ) {e : Finset ι} (he : e ∈ K) (he2 : e.card = 2) :
    formanCurvature K w e - augmentedFormanCurvature K w e =
      ∑ e' ∈ parallelFinset K hK e,
        Real.sqrt (w e / w e') * (w e - w {sharedVertex e e'}) := by
  rw [formanCurvature_sub_augmentedFormanCurvature_eq K hK w hw he he2]
  refine Finset.sum_congr rfl fun e' he' ↦ ?_
  rw [mem_parallelFinset] at he'
  exact mul_sqrt_div_sub_sqrt_eq_factored (hw e he) (hw e' he'.mem_right)
    (hw _ (he'.singleton_sharedVertex_mem he2))

/-- If a `1`-simplex `e` has no parallel `1`-simplices, its original and augmented Forman–Ricci
curvatures agree regardless of the positive weights. -/
theorem formanCurvature_eq_augmentedFormanCurvature_of_parallel_empty
    (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite) (w : Finset ι → ℝ)
    (hw : ∀ σ ∈ K, 0 < w σ) {e : Finset ι} (he : e ∈ K) (he2 : e.card = 2)
    (hpar : parallelFinset K hK e = ∅) :
    formanCurvature K w e = augmentedFormanCurvature K w e := by
  classical
  have hne_ι : Nonempty ι :=
    ⟨(Finset.card_pos.mp (by omega : 0 < e.card)).choose⟩
  have hdiff := formanCurvature_sub_augmentedFormanCurvature_eq_factored K hK w hw he he2
  rw [hpar, Finset.sum_empty] at hdiff
  exact sub_eq_zero.mp hdiff

/-- Triangle-inequality upper bound on the absolute discrepancy between original and augmented
Forman–Ricci curvatures on a `1`-simplex `e`. -/
theorem abs_formanCurvature_sub_augmentedFormanCurvature_le [DecidableEq ι] [Nonempty ι]
    (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite) (w : Finset ι → ℝ)
    (hw : ∀ σ ∈ K, 0 < w σ) {e : Finset ι} (he : e ∈ K) (he2 : e.card = 2) :
    |formanCurvature K w e - augmentedFormanCurvature K w e| ≤
      ∑ e' ∈ parallelFinset K hK e,
        Real.sqrt (w e / w e') * |w {sharedVertex e e'} - w e| := by
  rw [formanCurvature_sub_augmentedFormanCurvature_eq_factored K hK w hw he he2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_sub_comm]

end Comparison

/-! ### Time-gap modulation factor $h(g) = (1 - g)\sqrt{g}$ -/

section TimeGapFactor

variable {ι : Type*}

/-- Time-gap modulation factor $h(g) = (1 - g)\sqrt{g}$ governing the magnitude of the
temporal/diagonal edge discrepancy as a function of edge weight $g$. -/
noncomputable def hGapFactor (g : ℝ) : ℝ :=
  (1 - g) * Real.sqrt g

/-- Definitional equation for `hGapFactor`. -/
theorem hGapFactor_def (g : ℝ) : hGapFactor g = (1 - g) * Real.sqrt g :=
  rfl

/-- `hGapFactor g` is nonnegative on `[0, 1]`. -/
theorem hGapFactor_nonneg {g : ℝ} (_hg₀ : 0 ≤ g) (hg₁ : g ≤ 1) : 0 ≤ hGapFactor g :=
  mul_nonneg (sub_nonneg.mpr hg₁) (Real.sqrt_nonneg g)

/-- Square of `hGapFactor g` for `0 ≤ g`. -/
theorem hGapFactor_sq {g : ℝ} (hg₀ : 0 ≤ g) : hGapFactor g ^ 2 = (1 - g) ^ 2 * g := by
  rw [hGapFactor_def, mul_pow, Real.sq_sqrt hg₀]

/-- Algebraic expansion of `hGapFactor g ^ 2` around the unique interior maximizer `g = 1 / 3`. -/
theorem hGapFactor_sq_eq_max_sub {g : ℝ} (hg₀ : 0 ≤ g) :
    hGapFactor g ^ 2 = 4 / 27 - (g - 1 / 3) ^ 2 * (4 / 3 - g) := by
  rw [hGapFactor_sq hg₀]
  ring

/-- Value of `hGapFactor` at `g = 1 / 3` in the form `2 / (3 * Real.sqrt 3)`. -/
theorem hGapFactor_one_third : hGapFactor (1 / 3) = 2 / (3 * Real.sqrt 3) := by
  rw [hGapFactor_def, one_div, Real.sqrt_inv]
  ring

/-- Value of `hGapFactor` at `g = 1 / 3` in the rationalized form `2 * Real.sqrt 3 / 9`. -/
theorem hGapFactor_one_third_eq : hGapFactor (1 / 3) = 2 * Real.sqrt 3 / 9 := by
  rw [hGapFactor_one_third]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]
  linarith [hsq]

/-- On `[0, 1]`, `hGapFactor` attains its global maximum at `1 / 3`. -/
theorem hGapFactor_le_max {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    hGapFactor g ≤ hGapFactor (1 / 3) := by
  have hg₀ : 0 ≤ g := hg.1
  have hg₁ : g ≤ 1 := hg.2
  have hnonneg : 0 ≤ hGapFactor (1 / 3) := hGapFactor_nonneg (by norm_num) (by norm_num)
  have hsq_le : hGapFactor g ^ 2 ≤ hGapFactor (1 / 3) ^ 2 := by
    rw [hGapFactor_sq_eq_max_sub hg₀, hGapFactor_sq_eq_max_sub (by norm_num)]
    have hprod : 0 ≤ (g - 1 / 3) ^ 2 * (4 / 3 - g) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  nlinarith

/-- On `[0, 1]`, `hGapFactor g` is strictly less than `hGapFactor (1 / 3)` whenever `g ≠ 1 / 3`. -/
theorem hGapFactor_lt_max {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) (hne : g ≠ 1 / 3) :
    hGapFactor g < hGapFactor (1 / 3) := by
  have hg₀ : 0 ≤ g := hg.1
  have hg₁ : g ≤ 1 := hg.2
  have hnonneg_g : 0 ≤ hGapFactor g := hGapFactor_nonneg hg₀ hg₁
  have hnonneg_m : 0 ≤ hGapFactor (1 / 3) := hGapFactor_nonneg (by norm_num) (by norm_num)
  have hsq_lt : hGapFactor g ^ 2 < hGapFactor (1 / 3) ^ 2 := by
    rw [hGapFactor_sq_eq_max_sub hg₀, hGapFactor_sq_eq_max_sub (by norm_num)]
    have hdiff_ne : g - 1 / 3 ≠ 0 := sub_ne_zero.mpr hne
    have hprod : 0 < (g - 1 / 3) ^ 2 * (4 / 3 - g) :=
      mul_pos (sq_pos_of_ne_zero hdiff_ne) (by linarith)
    linarith
  nlinarith

/-- `hGapFactor` is strictly increasing on `[0, 1 / 3]`. -/
theorem hGapFactor_strictMonoOn : StrictMonoOn hGapFactor (Set.Icc (0 : ℝ) (1 / 3)) := by
  intro x hx y hy hxy
  have hx₀ : 0 ≤ x := hx.1
  have hx₁ : x ≤ 1 / 3 := hx.2
  have hy₀ : 0 ≤ y := hy.1
  have hy₁ : y ≤ 1 / 3 := hy.2
  have hnx : 0 ≤ hGapFactor x := hGapFactor_nonneg hx₀ (by linarith)
  have hny : 0 ≤ hGapFactor y := hGapFactor_nonneg hy₀ (by linarith)
  have hdiff_sq :
      hGapFactor y ^ 2 - hGapFactor x ^ 2 =
        (y - x) * ((1 / 3 - x) + (1 / 3 - y) + (1 / 3 - x) ^ 2 +
          (1 / 3 - x) * (1 / 3 - y) + (1 / 3 - y) ^ 2) := by
    rw [hGapFactor_sq hx₀, hGapFactor_sq hy₀]
    ring
  have hfac_pos :
      0 < (1 / 3 - x) + (1 / 3 - y) + (1 / 3 - x) ^ 2 +
        (1 / 3 - x) * (1 / 3 - y) + (1 / 3 - y) ^ 2 := by
    have h1 : 0 < 1 / 3 - x := by linarith
    have h2 : 0 ≤ 1 / 3 - y := by linarith
    nlinarith
  have hsq_lt : hGapFactor x ^ 2 < hGapFactor y ^ 2 := by
    have : 0 < hGapFactor y ^ 2 - hGapFactor x ^ 2 := by
      rw [hdiff_sq]
      exact mul_pos (sub_pos.mpr hxy) hfac_pos
    linarith
  nlinarith

/-- `hGapFactor` is strictly decreasing on `[1 / 3, 1]`. -/
theorem hGapFactor_strictAntiOn : StrictAntiOn hGapFactor (Set.Icc (1 / 3 : ℝ) 1) := by
  intro x hx y hy hxy
  have hx₀ : 1 / 3 ≤ x := hx.1
  have hx₁ : x ≤ 1 := hx.2
  have hy₀ : 1 / 3 ≤ y := hy.1
  have hy₁ : y ≤ 1 := hy.2
  have hnx : 0 ≤ hGapFactor x := hGapFactor_nonneg (by linarith) hx₁
  have hny : 0 ≤ hGapFactor y := hGapFactor_nonneg (by linarith) hy₁
  have hdiff_sq :
      3 * (hGapFactor x ^ 2 - hGapFactor y ^ 2) =
        (y - x) * ((x - 1 / 3) * (2 - 3 * (x - 1 / 3)) +
          (y - 1 / 3) * (2 - 3 * (y - 1 / 3)) +
          (x - 1 / 3) * (1 - 3 / 2 * (y - 1 / 3)) +
          (y - 1 / 3) * (1 - 3 / 2 * (x - 1 / 3))) := by
    rw [hGapFactor_sq (by linarith), hGapFactor_sq (by linarith)]
    ring
  have ht1 : 0 ≤ (x - 1 / 3) * (2 - 3 * (x - 1 / 3)) := by nlinarith
  have ht2 : 0 ≤ (y - 1 / 3) * (2 - 3 * (y - 1 / 3)) := by nlinarith
  have ht3 : 0 ≤ (x - 1 / 3) * (1 - 3 / 2 * (y - 1 / 3)) := by nlinarith
  have ht4 : 0 < (y - 1 / 3) * (1 - 3 / 2 * (x - 1 / 3)) := by
    exact mul_pos (by linarith) (by linarith)
  have hsq_lt : hGapFactor y ^ 2 < hGapFactor x ^ 2 := by
    have : 0 < 3 * (hGapFactor x ^ 2 - hGapFactor y ^ 2) := by
      rw [hdiff_sq]
      exact mul_pos (sub_pos.mpr hxy) (by linarith)
    linarith
  nlinarith

/-- Factorization of the absolute discrepancy for a `1`-simplex `e` with `w e ≤ 1` when all
shared vertices carry unit weight `w {v} = 1`. -/
theorem abs_formanCurvature_sub_augmentedFormanCurvature_eq_hGapFactor [DecidableEq ι] [Nonempty ι]
    (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite) (w : Finset ι → ℝ)
    (hw : ∀ σ ∈ K, 0 < w σ) {e : Finset ι} (he : e ∈ K) (he2 : e.card = 2)
    (hle : w e ≤ 1) (hwv : ∀ e' ∈ parallelFinset K hK e, w {sharedVertex e e'} = 1) :
    |formanCurvature K w e - augmentedFormanCurvature K w e| =
      hGapFactor (w e) * ∑ e' ∈ parallelFinset K hK e, (1 / Real.sqrt (w e')) := by
  rw [formanCurvature_sub_augmentedFormanCurvature_eq_factored K hK w hw he he2]
  have he_pos : 0 < w e := hw e he
  have hrew :
      (∑ e' ∈ parallelFinset K hK e, Real.sqrt (w e / w e') * (w e - w {sharedVertex e e'})) =
        -(hGapFactor (w e) * ∑ e' ∈ parallelFinset K hK e, (1 / Real.sqrt (w e'))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e' he' ↦ ?_
    rw [hwv e' he']
    rw [mem_parallelFinset] at he'
    rw [hGapFactor_def, Real.sqrt_div he_pos.le]
    ring
  rw [hrew, abs_neg, abs_of_nonneg]
  refine mul_nonneg (hGapFactor_nonneg he_pos.le hle) ?_
  exact Finset.sum_nonneg fun e' _ ↦ div_nonneg zero_le_one (Real.sqrt_nonneg _)

end TimeGapFactor

end Papers.arxiv_2605_15685
