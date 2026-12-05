module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Rutschmann, "Small and Large
   Quasi-Kernels in General Digraphs", arXiv:2610.29659, https://arxiv.org/abs/2610.29659.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29659.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weak `n^{3/5}` Bound for Large Closed Out-Neighborhoods of Quasi-Kernels

This module formalizes the first part of Section 3 of Rutschmann's paper on quasi-kernels in
general digraphs under standard Lean axioms. Assuming every quasi-kernel `Q` of a finite loopless
digraph `D` satisfies `|N^+[Q]| ≤ A`, we establish:

1. **Maximal quasi-kernel in-neighborhood partition**: for every inclusion-maximal quasi-kernel `Q`,
   `N^-(Q) \ N^+(Q)` equals the Chvátal–Lovász step complement `V \ N^+[Q]`, yielding
   `|N^-(Q) \ N^+(Q)| ≥ n - A`.
2. **Disjoint extendable sets in `N^+[Q]`**: for any `X ≤ n`, some quasi-kernel `Q` has `⌊X / A⌋`
   pairwise disjoint nonempty extendable subsets of `N^+[Q]`, each with at least `n - X`
   in-neighbors in `D`.
3. **Quadratic lower bound on extendable vertices**: `D` possesses at least
   `1 + (n / A) (n / A - 1) / 2 ≥ n^2 / (3 A^2)` extendable vertices.
4. **Iterated Chvátal–Lovász double-counting engine and cubic out-degree bound**: a reusable
   iterated CL double-counting lemma producing an extendable vertex with many extendable
   out-neighbors, instantiated to yield an extendable vertex with at least
   `n^3 / (81 A^4) - n / (6 A)` extendable out-neighbors.
5. **The `n^{3/5}` large quasi-kernel bound**: every nonempty finite loopless digraph `D` admits a
   quasi-kernel `Q` with `|N^+[Q]| ≥ (1 / 3) n^{3/5}`.

## Main declarations

- `Papers.arxiv_2610_29659.ncard_reverse_extBoundary_sdiff_add_closedOutImage`,
  `Papers.arxiv_2610_29659.out_edges`,
  `Papers.arxiv_2610_29659.sub_le_ncard_reverse_extBoundary`
- `Papers.arxiv_2610_29659.lemma_one`
- `Papers.arxiv_2610_29659.weak_extendable_vertices`
- `Papers.arxiv_2610_29659.exists_extendableVert_outDeg_of_iterated_cl`,
  `Papers.arxiv_2610_29659.weak_extendable_out`
- `Papers.arxiv_2610_29659.three_fifths_large_bound`,
  `Papers.arxiv_2610_29659.exists_isStepKernel_two_three_fifths`

## Source correspondence

- `arxiv.tex` (Section 3, lines 315–421):
  - `\label{lemm:out_edges}` (lines 328–338):
    `reverse_extBoundary_sdiff_extBoundary_eq_clStepSet`,
    `ncard_reverse_extBoundary_sdiff_add_closedOutImage`, `out_edges`,
    `sub_le_ncard_reverse_extBoundary_sdiff`, `sub_le_ncard_reverse_extBoundary`.
  - `\label{lemm:lemma_one}` (lines 340–357): `lemma_one`.
  - `\label{lemm:weak_extendable_vertices}` (lines 363–383): `weak_extendable_vertices`.
  - `\label{lemm:weak_extendable_in}` (lines 385–406):
    `exists_extendableVert_outDeg_of_iterated_cl`, `weak_extendable_out`.
  - Corollary on lines 408–420: `three_fifths_large_bound`,
    `exists_isStepKernel_two_three_fifths`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_29659

open Function

/-! ### 1. Maximal Quasi-Kernel In-Neighborhood Partition -/

section OutEdges

variable {V : Type*}

/-- For an inclusion-maximal quasi-kernel `Q` of a loopless digraph `D`, the union of the open
in-neighborhood `D.reverse.extBoundary Q` and the closed out-neighborhood `D.closedOutImage Q`
covers the entire vertex set. -/
theorem reverse_extBoundary_union_closedOutImage_eq_univ {D : Digraph V} (hD : D.IsLoopless)
    {Q : Set V} (hQ : Maximal (D.IsStepKernel 2) Q) :
    D.reverse.extBoundary Q ∪ D.closedOutImage Q = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  by_contra hv
  rw [Set.mem_union, not_or] at hv
  obtain ⟨hv_in, hv_out⟩ := hv
  have hvQ : v ∉ Q := fun hmem ↦ hv_out (D.subset_closedOutImage Q hmem)
  have hno_from : ∀ q ∈ Q, ¬ D.Adj q v := fun q hq hqv ↦
    hv_out (Digraph.mem_closedOutImage_iff.mpr (.inr ⟨q, hq, hqv⟩))
  have hno_to : ∀ q ∈ Q, ¬ D.Adj v q := fun q hq hvq ↦
    hv_in (mem_reverse_extBoundary_iff.mpr ⟨hvQ, q, hq, hvq⟩)
  have hins : D.IsStepKernel 2 (insert v Q) := by
    rw [Digraph.isStepKernel_iff]
    refine ⟨Digraph.isStableSet_iff.mpr fun a ha b hb hab ↦ ?_,
      hQ.prop.stepCovers.mono_left (Set.subset_insert v Q)⟩
    rcases Set.mem_insert_iff.mp ha with rfl | haQ <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbQ
    · exact hD _ hab
    · exact hno_to b hbQ hab
    · exact hno_from a haQ hab
    · exact hQ.prop.isStableSet haQ hbQ hab
  exact hvQ (hQ.le_of_ge hins (Set.subset_insert v Q) (Set.mem_insert v Q))

/-- For an inclusion-maximal quasi-kernel `Q` of a loopless digraph `D`, `N^-(Q) \ N^+(Q)` coincides
with `clStepSet D Q` ($V \setminus N^+[Q]$). -/
theorem reverse_extBoundary_sdiff_extBoundary_eq_clStepSet {D : Digraph V} (hD : D.IsLoopless)
    {Q : Set V} (hQ : Maximal (D.IsStepKernel 2) Q) :
    D.reverse.extBoundary Q \ D.extBoundary Q = clStepSet D Q := by
  have huniv := reverse_extBoundary_union_closedOutImage_eq_univ hD hQ
  ext v
  rw [Set.mem_sdiff, mem_reverse_extBoundary_iff, Digraph.mem_extBoundary_iff,
    Digraph.mem_outImage_iff, mem_clStepSet_iff, Digraph.mem_closedOutImage_iff]
  refine ⟨fun ⟨⟨hvQ, _⟩, hv_not_ext⟩ hcl ↦ hcl.elim hvQ fun hex ↦ hv_not_ext ⟨hex, hvQ⟩,
    fun hv_not_cl ↦ ?_⟩
  rcases (huniv ▸ Set.mem_univ v : v ∈ D.reverse.extBoundary Q ∪ D.closedOutImage Q) with
    hv_in | hv_cl
  · exact ⟨mem_reverse_extBoundary_iff.mp hv_in, fun ⟨hex, _⟩ ↦ hv_not_cl (.inr hex)⟩
  · exact (hv_not_cl (Digraph.mem_closedOutImage_iff.mp hv_cl)).elim

/-- Partition of `Nat.card V` between `D.reverse.extBoundary Q \ D.extBoundary Q` and
`D.closedOutImage Q` for any inclusion-maximal quasi-kernel `Q` of a finite loopless digraph `D`. -/
theorem ncard_reverse_extBoundary_sdiff_add_closedOutImage [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {Q : Set V} (hQ : Maximal (D.IsStepKernel 2) Q) :
    (D.reverse.extBoundary Q \ D.extBoundary Q).ncard + (D.closedOutImage Q).ncard =
      Nat.card V := by
  rw [reverse_extBoundary_sdiff_extBoundary_eq_clStepSet hD hQ]
  exact ncard_clStepSet D Q

/-- Integer lower bound `n - A ≤ |N^-(Q) \ N^+(Q)|` for every inclusion-maximal quasi-kernel `Q` of
a finite loopless digraph `D` in which every quasi-kernel has closed out-neighborhood of size at
most `A`. -/
theorem out_edges [Finite V] {D : Digraph V} (hD : D.IsLoopless) {A : ℕ}
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A)
    {Q : Set V} (hQ : Maximal (D.IsStepKernel 2) Q) :
    (Nat.card V : ℤ) - (A : ℤ) ≤ ((D.reverse.extBoundary Q \ D.extBoundary Q).ncard : ℤ) := by
  have hpart := ncard_reverse_extBoundary_sdiff_add_closedOutImage hD hQ
  have hle := hQA Q hQ.prop
  omega

/-- Natural-number lower bound `Nat.card V - A ≤ (D.reverse.extBoundary Q \ D.extBoundary Q).ncard`
for an inclusion-maximal quasi-kernel `Q`. -/
theorem sub_le_ncard_reverse_extBoundary_sdiff [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {A : ℕ} (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A)
    {Q : Set V} (hQ : Maximal (D.IsStepKernel 2) Q) :
    Nat.card V - A ≤ (D.reverse.extBoundary Q \ D.extBoundary Q).ncard := by
  have h := out_edges hD hQA hQ
  omega

/-- Natural-number lower bound `Nat.card V - A ≤ (D.reverse.extBoundary Q).ncard` for an
inclusion-maximal quasi-kernel `Q`. -/
theorem sub_le_ncard_reverse_extBoundary [Finite V] {D : Digraph V} (hD : D.IsLoopless) {A : ℕ}
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A)
    {Q : Set V} (hQ : Maximal (D.IsStepKernel 2) Q) :
    Nat.card V - A ≤ (D.reverse.extBoundary Q).ncard :=
  (sub_le_ncard_reverse_extBoundary_sdiff hD hQA hQ).trans
    (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _))

end OutEdges

/-! ### 2. Disjoint Extendable Subsets in `N^+[Q]` -/

section DisjointExtendableSets

universe u

private lemma image_reverse_extBoundary_induce_subset {V : Type u} (D : Digraph V) (U : Set V)
    (S : Set U) :
    ((↑) '' ((D.induce U).reverse.extBoundary S)) ⊆ D.reverse.extBoundary ((↑) '' S) := by
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_reverse_extBoundary_iff] at hu ⊢
  obtain ⟨huS, s, hsS, hus⟩ := hu
  refine ⟨?_, s.1, ⟨s, hsS, rfl⟩, Digraph.induce_adj.mp hus⟩
  rintro ⟨t, htS, htu⟩
  exact huS (Subtype.ext htu ▸ htS)

private lemma lemma_one_aux {A : ℕ} (hA : 0 < A) :
    ∀ (X : ℕ) {W : Type u} [Finite W] {D : Digraph W},
      D.IsLoopless →
      (∀ Q : Set W, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) →
      X ≤ Nat.card W →
      ∃ (Q : Set W) (S : Fin (X / A) → Set W),
        D.IsStepKernel 2 Q ∧
        Pairwise (Disjoint on S) ∧
        ∀ i : Fin (X / A),
          S i ⊆ D.closedOutImage Q ∧
          (S i).Nonempty ∧
          IsExtendableSet D (S i) ∧
          Nat.card W - X ≤ (D.reverse.extBoundary (S i)).ncard := by
  intro X
  induction X using Nat.strongRecOn with
  | ind X ih =>
    intro W _ D hD hQA hX
    by_cases hXA : X < A
    · have hdiv0 : X / A = 0 := Nat.div_eq_of_lt hXA
      obtain ⟨Q, hQ⟩ := hD.exists_isStepKernel_two
      refine ⟨Q, fun i ↦ (i.cast hdiv0).elim0, hQ, fun i _ _ ↦ (i.cast hdiv0).elim0,
        fun i ↦ (i.cast hdiv0).elim0⟩
    · have hAX : A ≤ X := Nat.le_of_not_lt hXA
      have hcard_pos : 0 < Nat.card W := by omega
      have hneW : Nonempty W := (Nat.card_pos_iff.mp hcard_pos).1
      obtain ⟨S_top, hS_top_max⟩ := IsLoopless.exists_maximal_isStepKernel_two hD
      have hS_top : D.IsStepKernel 2 S_top := hS_top_max.prop
      have hS_top_ne : S_top.Nonempty := by
        obtain ⟨v₀⟩ := hneW
        obtain ⟨q, hq, -⟩ := hS_top.stepCovers (Set.mem_univ v₀)
        exact ⟨q, hq⟩
      have hS_top_in : Nat.card W - X ≤ (D.reverse.extBoundary S_top).ncard := by
        have h1 := sub_le_ncard_reverse_extBoundary hD hQA hS_top_max
        omega
      let U : Set W := clStepSet D S_top
      have hU_cl : IsCLSubset D U := IsCLSubset.clStepSet hS_top.isStableSet
      have hpart : U.ncard + (D.closedOutImage S_top).ncard = Nat.card W :=
        ncard_clStepSet D S_top
      have hS_top_le : (D.closedOutImage S_top).ncard ≤ A := hQA S_top hS_top
      have hcardU : Nat.card U = U.ncard := Nat.card_coe_set_eq U
      have hX'_lt : X - A < X := by omega
      have hX'_le : X - A ≤ Nat.card U := by omega
      have hQA' : ∀ Q' : Set U, (D.induce U).IsStepKernel 2 Q' →
          ((D.induce U).closedOutImage Q').ncard ≤ A :=
        fun Q' hQ' ↦ hU_cl.ncard_closedOutImage_induce_le hD hQA hQ'
      obtain ⟨Q', S', hQ', hdisj', hS'⟩ := ih (X - A) hX'_lt (hD.induce U) hQA' hX'_le
      let Q : Set W := clUnstepSet D S_top Q'
      have hQ : D.IsStepKernel 2 Q := isStepKernel_two_clUnstepSet hS_top.isStableSet hQ'
      have hk : (X - A) / A + 1 = X / A := (Nat.div_eq_sub_div hA hAX).symm
      let S₀ : Fin ((X - A) / A + 1) → Set W :=
        Fin.cases S_top (fun j ↦ (↑) '' S' j)
      have hdisj_top : ∀ j : Fin ((X - A) / A), Disjoint S_top ((↑) '' S' j) := by
        intro j
        refine Set.disjoint_left.mpr ?_
        rintro _ hw ⟨u, -, rfl⟩
        exact (mem_clStepSet_iff.mp u.2) (D.subset_closedOutImage S_top hw)
      have hS₀_disj : Pairwise (Disjoint on S₀) := by
        intro j₁ j₂ hne
        revert hne
        cases j₁ using Fin.cases with
        | zero =>
          cases j₂ using Fin.cases with
          | zero => exact fun h ↦ (h rfl).elim
          | succ j₂ => exact fun _ ↦ hdisj_top j₂
        | succ j₁ =>
          cases j₂ using Fin.cases with
          | zero => exact fun _ ↦ (hdisj_top j₁).symm
          | succ j₂ =>
            intro hj
            have hj12 : j₁ ≠ j₂ := fun h ↦ hj (congrArg Fin.succ h)
            refine Set.disjoint_left.mpr ?_
            rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
            exact Set.disjoint_left.mp (hdisj' hj12) ha (Subtype.ext hab ▸ hb)
      have hS₀_props : ∀ j : Fin ((X - A) / A + 1),
          S₀ j ⊆ D.closedOutImage Q ∧ (S₀ j).Nonempty ∧ IsExtendableSet D (S₀ j) ∧
            Nat.card W - X ≤ (D.reverse.extBoundary (S₀ j)).ncard := by
        intro j
        cases j using Fin.cases with
        | zero =>
          exact ⟨subset_closedOutImage_clUnstepSet D S_top Q', hS_top_ne,
            IsStepKernel.isExtendableSet hS_top, hS_top_in⟩
        | succ j =>
          obtain ⟨hsub_j, hne_j, hext_j, hin_j⟩ := hS' j
          refine ⟨(Set.image_mono hsub_j).trans
            (image_closedOutImage_induce_subset_clUnstepSet D S_top Q'),
            hne_j.image _, hU_cl.isExtendableSet_image hD hext_j, ?_⟩
          have hnc_le :
              ((D.induce U).reverse.extBoundary (S' j)).ncard ≤
                (D.reverse.extBoundary ((↑) '' S' j)).ncard := by
            rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
            exact Set.ncard_le_ncard (image_reverse_extBoundary_induce_subset D U (S' j))
              (Set.toFinite _)
          dsimp only [S₀, Fin.cases_succ]
          omega
      refine ⟨Q, fun i ↦ S₀ (i.cast hk.symm), hQ,
        fun i₁ i₂ hne ↦ hS₀_disj fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h)),
        fun i ↦ hS₀_props (i.cast hk.symm)⟩

/-- If every quasi-kernel of a finite loopless digraph `D` has closed out-neighborhood of size at
most `A > 0`, then for any `X ≤ Nat.card V` there exist a quasi-kernel `Q` and `X / A` pairwise
disjoint nonempty extendable subsets of `D.closedOutImage Q`, each with open in-neighborhood of
size at least `Nat.card V - X`. -/
theorem lemma_one {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {A : ℕ} (hA : 0 < A)
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A)
    {X : ℕ} (hX : X ≤ Nat.card V) :
    ∃ (Q : Set V) (S : Fin (X / A) → Set V),
      D.IsStepKernel 2 Q ∧
      Pairwise (Disjoint on S) ∧
      ∀ i : Fin (X / A),
        S i ⊆ D.closedOutImage Q ∧
        (S i).Nonempty ∧
        IsExtendableSet D (S i) ∧
        Nat.card V - X ≤ (D.reverse.extBoundary (S i)).ncard :=
  lemma_one_aux hA X hD hQA hX

end DisjointExtendableSets

/-! ### 3. Quadratic Lower Bound on Extendable Vertices -/

section WeakExtendableVertices

universe u

private lemma weak_extendable_vertices_aux {A : ℕ} (hA : 1 ≤ A) :
    ∀ (n : ℕ) {W : Type u} [Finite W] {D : Digraph W},
      Nat.card W = n → 1 ≤ n → D.IsLoopless →
      (∀ Q : Set W, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) →
      1 + ((n : ℝ) / (A : ℝ)) * ((n : ℝ) / (A : ℝ) - 1) / 2 ≤
        ((extendableVertSet D).ncard : ℝ) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ D hn_eq hn1 hD hQA
    have hA_pos : 0 < A := by omega
    have hA_real : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
    have hneW : Nonempty W := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card W)).1
    have hext_pos : 1 ≤ (extendableVertSet D).ncard := by
      obtain ⟨u, hu⟩ := IsLoopless.exists_isExtendableVert hD
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, mem_extendableVertSet_iff.mpr hu⟩
    by_cases hnA : n ≤ A
    · have hx_pos : 0 ≤ (n : ℝ) / (A : ℝ) := by positivity
      have hx_le1 : (n : ℝ) / (A : ℝ) ≤ 1 := (div_le_one hA_real).mpr (by exact_mod_cast hnA)
      have hquad_nonpos : ((n : ℝ) / (A : ℝ)) * ((n : ℝ) / (A : ℝ) - 1) / 2 ≤ 0 := by nlinarith
      have h1 : (1 : ℝ) ≤ ((extendableVertSet D).ncard : ℝ) := by exact_mod_cast hext_pos
      linarith
    · have hAn : A < n := Nat.lt_of_not_ge hnA
      obtain ⟨Q, S, hQ, hdisj, hS⟩ := lemma_one hD hA_pos hQA (hn_eq.symm.le : n ≤ Nat.card W)
      let f : Fin (n / A) → W := fun i ↦ (hS i).2.1.some
      have hf_inj : Function.Injective f := fun i j hij ↦ by
        by_contra hne
        have hfi : f i ∈ S i := (hS i).2.1.some_mem
        have hfj : f j ∈ S j := (hS j).2.1.some_mem
        exact Set.disjoint_left.mp (hdisj hne) hfi (hij.symm ▸ hfj)
      have hf_sub : Set.range f ⊆ extendableVertSet D ∩ D.closedOutImage Q := by
        rintro _ ⟨i, rfl⟩
        exact ⟨(hS i).2.2.1.subset_extendableVertSet (hS i).2.1.some_mem,
          (hS i).1 (hS i).2.1.some_mem⟩
      have hk_le : n / A ≤ (extendableVertSet D ∩ D.closedOutImage Q).ncard := by
        have h1 := Set.ncard_le_ncard hf_sub (Set.toFinite _)
        rwa [Set.ncard_range_of_injective hf_inj, Nat.card_fin] at h1
      let U : Set W := clStepSet D Q
      have hU_cl : IsCLSubset D U := IsCLSubset.clStepSet hQ.isStableSet
      have hpart : U.ncard + (D.closedOutImage Q).ncard = n := hn_eq ▸ ncard_clStepSet D Q
      have hQ_le : (D.closedOutImage Q).ncard ≤ A := hQA Q hQ
      have hk_pos : 1 ≤ n / A := Nat.div_pos hAn.le hA_pos
      have hQ_pos : 1 ≤ (D.closedOutImage Q).ncard := by
        have h1 := Set.ncard_le_ncard (Set.inter_subset_right (s := extendableVertSet D))
          (Set.toFinite (D.closedOutImage Q))
        omega
      have hU_lt : U.ncard < n := by omega
      have hU_pos : 1 ≤ U.ncard := by omega
      have hcardU : Nat.card U = U.ncard := Nat.card_coe_set_eq U
      have hQA' : ∀ Q' : Set U, (D.induce U).IsStepKernel 2 Q' →
          ((D.induce U).closedOutImage Q').ncard ≤ A :=
        fun Q' hQ' ↦ hU_cl.ncard_closedOutImage_induce_le hD hQA hQ'
      have hih := ih U.ncard hU_lt hcardU hU_pos (hD.induce U) hQA'
      have hU_ext_sub : ((↑) '' extendableVertSet (D.induce U)) ⊆ extendableVertSet D ∩ U := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨mem_extendableVertSet_iff.mpr
          (hU_cl.isExtendableVert_val hD (mem_extendableVertSet_iff.mp hu)), u.2⟩
      have hE'_le : (extendableVertSet (D.induce U)).ncard ≤ (extendableVertSet D ∩ U).ncard := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        exact Set.ncard_le_ncard hU_ext_sub (Set.toFinite _)
      have hdisj_inter :
          Disjoint (extendableVertSet D ∩ D.closedOutImage Q) (extendableVertSet D ∩ U) :=
        Set.disjoint_left.mpr fun _ ⟨_, hvQ⟩ ⟨_, hvU⟩ ↦ (mem_clStepSet_iff.mp hvU) hvQ
      have hsum_ext :
          n / A + (extendableVertSet (D.induce U)).ncard ≤ (extendableVertSet D).ncard := by
        have h1 := Set.ncard_le_ncard
          (Set.union_subset (Set.inter_subset_left (t := D.closedOutImage Q))
            (Set.inter_subset_left (t := U))) (Set.toFinite (extendableVertSet D))
        rw [Set.ncard_union_eq hdisj_inter (Set.toFinite _) (Set.toFinite _)] at h1
        omega
      have hsum_real :
          ((n / A : ℕ) : ℝ) + ((extendableVertSet (D.induce U)).ncard : ℝ) ≤
            ((extendableVertSet D).ncard : ℝ) := by exact_mod_cast hsum_ext
      by_cases hn2A : n ≤ 2 * A
      · have hneU : Nonempty U := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card U)).1
        have hE'_pos : 1 ≤ (extendableVertSet (D.induce U)).ncard := by
          obtain ⟨u, hu⟩ := IsLoopless.exists_isExtendableVert (hD.induce U)
          exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, mem_extendableVertSet_iff.mpr hu⟩
        have htwo_le :
            (2 : ℝ) ≤ ((n / A : ℕ) : ℝ) + ((extendableVertSet (D.induce U)).ncard : ℝ) := by
          exact_mod_cast (by omega : 2 ≤ n / A + (extendableVertSet (D.induce U)).ncard)
        have hx_gt1 : 1 < (n : ℝ) / (A : ℝ) := (one_lt_div hA_real).mpr (by exact_mod_cast hAn)
        have hx_le2 : (n : ℝ) / (A : ℝ) ≤ 2 := (div_le_iff₀ hA_real).mpr (by exact_mod_cast hn2A)
        nlinarith
      · have h2An : 2 * A < n := Nat.lt_of_not_ge hn2A
        let x : ℝ := (n : ℝ) / (A : ℝ)
        let x' : ℝ := (U.ncard : ℝ) / (A : ℝ)
        have hx_gt2 : 2 < x := by
          change 2 < (n : ℝ) / (A : ℝ)
          exact (lt_div_iff₀ hA_real).mpr (by exact_mod_cast h2An)
        have hx'_ge : x - 1 ≤ x' := by
          change (n : ℝ) / (A : ℝ) - 1 ≤ (U.ncard : ℝ) / (A : ℝ)
          rw [sub_le_iff_le_add, div_le_iff₀ hA_real]
          have hsub : (n : ℝ) ≤ (U.ncard : ℝ) + (A : ℝ) := by
            exact_mod_cast (by omega : n ≤ U.ncard + A)
          have hcalc : ((U.ncard : ℝ) / (A : ℝ) + 1) * (A : ℝ) = (U.ncard : ℝ) + (A : ℝ) := by
            field_simp
          linarith
        have hk_ge : x - 1 ≤ ((n / A : ℕ) : ℝ) := by
          change (n : ℝ) / (A : ℝ) - 1 ≤ ((n / A : ℕ) : ℝ)
          rw [sub_le_iff_le_add, div_le_iff₀ hA_real]
          have hdiv_mod : n < (n / A + 1) * A := by
            have h1 := Nat.div_add_mod n A
            have h2 := Nat.mod_lt n hA_pos
            have h3 : (n / A + 1) * A = A * (n / A) + A := by ring
            omega
          exact_mod_cast hdiv_mod.le
        have hparab : (x - 1) * (x - 2) ≤ x' * (x' - 1) := by nlinarith
        have hid : 1 + x * (x - 1) / 2 = 1 + (x - 1) * (x - 2) / 2 + (x - 1) := by ring
        linarith

/-- Every finite loopless digraph `D` with `1 ≤ Nat.card V` in which every quasi-kernel has closed
out-neighborhood of size at most `A` contains at least
`1 + (n / A) * (n / A - 1) / 2 ≥ n^2 / (3 * A^2)` extendable vertices. -/
theorem weak_extendable_vertices {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    (hn : 1 ≤ Nat.card V) {A : ℕ}
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) :
    (Nat.card V : ℝ) ^ 2 / (3 * (A : ℝ) ^ 2) ≤
      1 + ((Nat.card V : ℝ) / (A : ℝ)) * ((Nat.card V : ℝ) / (A : ℝ) - 1) / 2 ∧
    1 + ((Nat.card V : ℝ) / (A : ℝ)) * ((Nat.card V : ℝ) / (A : ℝ) - 1) / 2 ≤
      ((extendableVertSet D).ncard : ℝ) := by
  have hne : Nonempty V := (Nat.card_pos_iff.mp hn).1
  have hA : 1 ≤ A := IsLoopless.one_le_of_forall_ncard_closedOutImage_le hD hQA
  refine ⟨?_, weak_extendable_vertices_aux hA (Nat.card V) rfl hn hD hQA⟩
  let x : ℝ := (Nat.card V : ℝ) / (A : ℝ)
  have hdiv : (Nat.card V : ℝ) ^ 2 / (3 * (A : ℝ) ^ 2) = x ^ 2 / 3 := by
    rw [div_pow _ _ 2]
    ring
  rw [hdiv]
  nlinarith [sq_nonneg (x - 3 / 2)]

end WeakExtendableVertices

/-! ### 4. Iterated CL Double-Counting Engine and Cubic Extendable Out-Degree Bound -/

section IteratedCLAndWeakOut

universe u

private lemma cl_step_extendable_family {V : Type u} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {A : ℕ} (hA : 0 < A)
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A)
    {U : Set V} (hU : IsCLSubset D U) {X : ℕ} (hX : X ≤ U.ncard) :
    ∃ (U' : Set V) (S : Fin (X / A) → Set V),
      U' ⊆ U ∧
      IsCLSubset D U' ∧
      U.ncard - A ≤ U'.ncard ∧
      Pairwise (Disjoint on S) ∧
      ∀ i : Fin (X / A),
        S i ⊆ U \ U' ∧
        (S i).Nonempty ∧
        IsExtendableSet D (S i) ∧
        (U \ D.reverse.extBoundary (S i)).ncard ≤ X := by
  have hcardU : Nat.card U = U.ncard := Nat.card_coe_set_eq U
  have hQA' : ∀ Q' : Set U, (D.induce U).IsStepKernel 2 Q' →
      ((D.induce U).closedOutImage Q').ncard ≤ A :=
    fun Q' hQ' ↦ hU.ncard_closedOutImage_induce_le hD hQA hQ'
  obtain ⟨Q', S', hQ', hdisj', hS'⟩ :=
    lemma_one (hD.induce U) hA hQA' (hcardU ▸ hX)
  let W' : Set U := clStepSet (D.induce U) Q'
  have hW'_cl : IsCLSubset (D.induce U) W' := IsCLSubset.clStepSet hQ'.isStableSet
  let U' : Set V := (↑) '' W'
  have hU'_sub : U' ⊆ U := by
    rintro _ ⟨u, -, rfl⟩
    exact u.2
  have hU'_cl : IsCLSubset D U' := hU.trans_induce hW'_cl
  have hU'_ncard : U.ncard - A ≤ U'.ncard := by
    have hpart : W'.ncard + ((D.induce U).closedOutImage Q').ncard = Nat.card U :=
      ncard_clStepSet (D.induce U) Q'
    have hle := hQA' Q' hQ'
    have himg : U'.ncard = W'.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
    omega
  refine ⟨U', fun i ↦ (↑) '' S' i, hU'_sub, hU'_cl, hU'_ncard, ?_, ?_⟩
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact Set.disjoint_left.mp (hdisj' hij) ha (Subtype.ext hab ▸ hb)
  · intro i
    obtain ⟨hsub_i, hne_i, hext_i, hin_i⟩ := hS' i
    refine ⟨?_, hne_i.image _, hU.isExtendableSet_image hD hext_i, ?_⟩
    · rintro _ ⟨u, huS, rfl⟩
      refine ⟨u.2, ?_⟩
      rintro ⟨w, hwW, hwu⟩
      exact (mem_clStepSet_iff.mp (Subtype.ext hwu ▸ hwW)) (hsub_i huS)
    · dsimp only
      let B' : Set U := (D.induce U).reverse.extBoundary (S' i)
      have hin_B' : Nat.card U - X ≤ B'.ncard := hin_i
      have hB'_sub_U : ((↑) '' B' : Set V) ⊆ U := by rintro _ ⟨u, -, rfl⟩; exact u.2
      have hB'_sub_ext : ((↑) '' B' : Set V) ⊆ D.reverse.extBoundary ((↑) '' S' i) :=
        image_reverse_extBoundary_induce_subset D U (S' i)
      have hsdiff_eq : (U \ ((↑) '' B')).ncard + ((↑) '' B' : Set V).ncard = U.ncard := by
        rw [Set.ncard_sdiff hB'_sub_U (Set.toFinite _)]
        have hle_nc := Set.ncard_le_ncard hB'_sub_U (Set.toFinite U)
        omega
      have hB'_nc : ((↑) '' B' : Set V).ncard = B'.ncard :=
        Set.ncard_image_of_injective _ Subtype.val_injective
      have hsdiff_le :
          (U \ D.reverse.extBoundary ((↑) '' S' i)).ncard ≤ (U \ ((↑) '' B')).ncard :=
        Set.ncard_le_ncard (Set.sdiff_subset_sdiff le_rfl hB'_sub_ext) (Set.toFinite _)
      omega

private lemma iterated_cl_chain {V : Type u} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {A : ℕ} (hA : 0 < A)
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) {r X : ℕ}
    (hrem_ext : ∀ U : Set V, IsCLSubset D U → Nat.card V - r * A ≤ U.ncard →
      2 * X ≤ (extendableVertSet (D.induce U)).ncard) :
    ∀ j : ℕ, j ≤ r →
      ∃ (U : Set V) (S : Fin j × Fin (X / A) → Set V),
        IsCLSubset D U ∧ Nat.card V - j * A ≤ U.ncard ∧ Pairwise (Disjoint on S) ∧
        ∀ p : Fin j × Fin (X / A),
          Disjoint (S p) U ∧ (S p).Nonempty ∧ IsExtendableSet D (S p) ∧
          (U \ D.reverse.extBoundary (S p)).ncard ≤ X := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨Set.univ, fun p ↦ p.1.elim0, IsCLSubset.refl, ?_,
      fun p _ _ ↦ p.1.elim0, fun p ↦ p.1.elim0⟩
    simp [Set.ncard_univ]
  | succ j ih =>
    intro hjr
    obtain ⟨U₀, S₀, hU₀_cl, hU₀_nc, hdisj₀, hS₀⟩ := ih (by omega)
    have hU₀_ge : Nat.card V - r * A ≤ U₀.ncard := by
      have hmul : j * A ≤ r * A := Nat.mul_le_mul_right A (by omega)
      omega
    have hX_le : X ≤ U₀.ncard := by
      have h2X := hrem_ext U₀ hU₀_cl hU₀_ge
      have h1 := Set.ncard_le_ncard (Set.subset_univ (extendableVertSet (D.induce U₀)))
        Set.finite_univ
      rw [Set.ncard_univ, Nat.card_coe_set_eq] at h1
      omega
    obtain ⟨U₁, S_new, hU₁_sub, hU₁_cl, hU₁_nc, hdisj_new, hS_new⟩ :=
      cl_step_extendable_family hD hA hQA hU₀_cl hX_le
    let S₁ : Fin (j + 1) × Fin (X / A) → Set V := fun p ↦
      Fin.cases (S_new p.2) (fun j₀ ↦ S₀ (j₀, p.2)) p.1
    have hU₁_card : Nat.card V - (j + 1) * A ≤ U₁.ncard := by
      have hmul : (j + 1) * A = j * A + A := Nat.succ_mul j A
      omega
    refine ⟨U₁, S₁, hU₁_cl, hU₁_card, ?_, ?_⟩
    · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hne
      revert hne
      cases a₁ using Fin.cases with
      | zero =>
        cases a₂ using Fin.cases with
        | zero => exact fun hne ↦ hdisj_new fun h ↦ hne (Prod.ext rfl h)
        | succ j₂ =>
          exact fun _ ↦ ((hS₀ (j₂, b₂)).1.mono_right ((hS_new b₁).1.trans Set.sdiff_subset)).symm
      | succ j₁ =>
        cases a₂ using Fin.cases with
        | zero =>
          exact fun _ ↦ (hS₀ (j₁, b₁)).1.mono_right ((hS_new b₂).1.trans Set.sdiff_subset)
        | succ j₂ =>
          exact fun hne ↦ @hdisj₀ (j₁, b₁) (j₂, b₂) fun h ↦
            hne (Prod.ext (congrArg Fin.succ (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    · rintro ⟨a, b⟩
      cases a using Fin.cases with
      | zero =>
        obtain ⟨hsub, hne, hext, hbad⟩ := hS_new b
        exact ⟨Set.disjoint_left.mpr fun _ hv hvU₁ ↦ (hsub hv).2 hvU₁, hne, hext,
          (Set.ncard_le_ncard (Set.sdiff_subset_sdiff hU₁_sub le_rfl) (Set.toFinite _)).trans hbad⟩
      | succ j₀ =>
        obtain ⟨hdisj_U₀, hne, hext, hbad⟩ := hS₀ (j₀, b)
        exact ⟨hdisj_U₀.mono_right hU₁_sub, hne, hext,
          (Set.ncard_le_ncard (Set.sdiff_subset_sdiff hU₁_sub le_rfl) (Set.toFinite _)).trans hbad⟩

/-- **Reusable iterated Chvátal–Lovász double-counting lemma**: if `R ≥ 1` CL repetitions leave a
vertex subset `U` of size at least `Nat.card V - (R - 1) * A ≥ 1` on which `D.induce U` always has
at least `2 * X` extendable vertices, then `D` contains an extendable vertex `u` with
`R * (X / A) ≤ 2 * (D.outNeighborSet u ∩ extendableVertSet D).ncard`. -/
theorem exists_extendableVert_outDeg_of_iterated_cl {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {A : ℕ} (hA : 0 < A)
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A)
    {R X : ℕ} (hR : 1 ≤ R) (hrem : (R - 1) * A < Nat.card V)
    (hrem_ext : ∀ U : Set V, IsCLSubset D U → Nat.card V - (R - 1) * A ≤ U.ncard →
      2 * X ≤ (extendableVertSet (D.induce U)).ncard) :
    ∃ u : V, IsExtendableVert D u ∧
      R * (X / A) ≤ 2 * (D.outNeighborSet u ∩ extendableVertSet D).ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let r : ℕ := R - 1
  have hrR : r + 1 = R := Nat.sub_add_cancel hR
  have hr_rem : r * A < Nat.card V := hrem
  obtain ⟨U_r, S_prev, hU_r_cl, hU_r_nc, hdisj_prev, hS_prev⟩ :=
    iterated_cl_chain hD hA hQA hrem_ext r le_rfl
  have h2X_le : 2 * X ≤ (extendableVertSet (D.induce U_r)).ncard := hrem_ext U_r hU_r_cl hU_r_nc
  have hX_le_Ur : X ≤ U_r.ncard := by
    have h1 := Set.ncard_le_ncard (Set.subset_univ (extendableVertSet (D.induce U_r)))
      Set.finite_univ
    rw [Set.ncard_univ, Nat.card_coe_set_eq] at h1
    omega
  obtain ⟨U_end, S_last, -, -, -, hdisj_last, hS_last⟩ :=
    cl_step_extendable_family hD hA hQA hU_r_cl hX_le_Ur
  let S_all : Fin (r + 1) × Fin (X / A) → Set V := fun p ↦
    Fin.cases (S_last p.2) (fun j ↦ S_prev (j, p.2)) p.1
  have hS_all_disj : Pairwise (Disjoint on S_all) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hne
    revert hne
    cases a₁ using Fin.cases with
    | zero =>
      cases a₂ using Fin.cases with
      | zero => exact fun hne ↦ hdisj_last fun h ↦ hne (Prod.ext rfl h)
      | succ j₂ =>
        exact fun _ ↦ ((hS_prev (j₂, b₂)).1.mono_right ((hS_last b₁).1.trans Set.sdiff_subset)).symm
    | succ j₁ =>
      cases a₂ using Fin.cases with
      | zero =>
        exact fun _ ↦ (hS_prev (j₁, b₁)).1.mono_right ((hS_last b₂).1.trans Set.sdiff_subset)
      | succ j₂ =>
        exact fun hne ↦ @hdisj_prev (j₁, b₁) (j₂, b₂) fun h ↦
          hne (Prod.ext (congrArg Fin.succ (Prod.mk.inj h).1) (Prod.mk.inj h).2)
  have hS_all_props : ∀ p : Fin (r + 1) × Fin (X / A),
      IsExtendableSet D (S_all p) ∧ (U_r \ D.reverse.extBoundary (S_all p)).ncard ≤ X := by
    rintro ⟨a, b⟩
    cases a using Fin.cases with
    | zero => exact ⟨(hS_last b).2.2.1, (hS_last b).2.2.2⟩
    | succ j => exact ⟨(hS_prev (j, b)).2.2.1, (hS_prev (j, b)).2.2.2⟩
  let T : Set V := (↑) '' extendableVertSet (D.induce U_r)
  have hT_sub : T ⊆ U_r := by rintro _ ⟨u, -, rfl⟩; exact u.2
  have hT_ext : ∀ t ∈ T, IsExtendableVert D t := by
    rintro _ ⟨u, hu, rfl⟩
    exact hU_r_cl.isExtendableVert_val hD (mem_extendableVertSet_iff.mp hu)
  have hT_ncard : T.ncard = (extendableVertSet (D.induce U_r)).ncard :=
    Set.ncard_image_of_injective _ Subtype.val_injective
  have hUr_pos : 1 ≤ U_r.ncard := by omega
  have hneUr : Nonempty U_r :=
    (Nat.card_pos_iff.mp (by rw [Nat.card_coe_set_eq]; omega : 0 < Nat.card U_r)).1
  have hT_pos : 1 ≤ T.ncard := by
    rw [hT_ncard]
    obtain ⟨u, hu⟩ := IsLoopless.exists_isExtendableVert (hD.induce U_r)
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, mem_extendableVertSet_iff.mpr hu⟩
  let TF : Finset V := T.toFinset
  have hTF_card : TF.card = T.ncard := (Set.ncard_eq_toFinset_card' T).symm
  have hTF_ne : TF.Nonempty := Finset.card_pos.mp (by omega)
  let BF : Fin (r + 1) × Fin (X / A) → Finset V :=
    fun p ↦ (D.reverse.extBoundary (S_all p)).toFinset
  have hp_good : ∀ p : Fin (r + 1) × Fin (X / A), TF.card ≤ 2 * (TF ∩ BF p).card := by
    intro p
    have hsdiff_le : (T \ D.reverse.extBoundary (S_all p)).ncard ≤ X :=
      (Set.ncard_le_ncard (Set.sdiff_subset_sdiff hT_sub le_rfl) (Set.toFinite _)).trans
        (hS_all_props p).2
    have hpartT :
        (T ∩ D.reverse.extBoundary (S_all p)).ncard +
          (T \ D.reverse.extBoundary (S_all p)).ncard = T.ncard :=
      Set.ncard_inter_add_ncard_sdiff_eq_ncard T (D.reverse.extBoundary (S_all p))
        (Set.toFinite T)
    have hinter_card : (TF ∩ BF p).card = (T ∩ D.reverse.extBoundary (S_all p)).ncard := by
      rw [← Set.toFinset_inter, Set.ncard_eq_toFinset_card']
    omega
  have ht_deg : ∀ t ∈ TF,
      (Finset.univ.filter fun p : Fin (r + 1) × Fin (X / A) ↦ t ∈ BF p).card ≤
        (D.outNeighborSet t ∩ extendableVertSet D).ncard := by
    intro t _
    let P_t := Finset.univ.filter fun p : Fin (r + 1) × Fin (X / A) ↦ t ∈ BF p
    have hex_s : ∀ p ∈ P_t, ∃ s ∈ S_all p, D.Adj t s := fun p hp ↦
      (mem_reverse_extBoundary_iff.mp (Set.mem_toFinset.mp (Finset.mem_filter.mp hp).2)).2
    let g : Fin (r + 1) × Fin (X / A) → V := fun p ↦
      if hp : p ∈ P_t then (hex_s p hp).choose else t
    have hg_maps : Set.MapsTo g P_t (D.outNeighborSet t ∩ extendableVertSet D).toFinset := by
      intro p hp
      have hp' : p ∈ P_t := hp
      have hspec := (hex_s p hp').choose_spec
      rw [Finset.mem_coe, Set.mem_toFinset, show g p = (hex_s p hp').choose from dite_eq_left hp']
      exact ⟨Digraph.mem_outNeighborSet_iff.mpr hspec.2,
        (hS_all_props p).1.subset_extendableVertSet hspec.1⟩
    have hg_inj : Set.InjOn g P_t := by
      intro p₁ hp₁ p₂ hp₂ heq
      by_contra hne
      have hp₁' : p₁ ∈ P_t := hp₁
      have hp₂' : p₂ ∈ P_t := hp₂
      have hs₁ : g p₁ ∈ S_all p₁ := by
        rw [show g p₁ = (hex_s p₁ hp₁').choose from dite_eq_left hp₁']
        exact (hex_s p₁ hp₁').choose_spec.1
      have hs₂ : g p₂ ∈ S_all p₂ := by
        rw [show g p₂ = (hex_s p₂ hp₂').choose from dite_eq_left hp₂']
        exact (hex_s p₂ hp₂').choose_spec.1
      exact Set.disjoint_left.mp (hS_all_disj hne) hs₁ (heq ▸ hs₂)
    exact (Finset.card_le_card_of_injOn g hg_maps hg_inj).trans_eq
      (Set.ncard_eq_toFinset_card' _).symm
  have hsum_swap :
      (∑ p : Fin (r + 1) × Fin (X / A), (TF ∩ BF p).card) =
        ∑ t ∈ TF, (Finset.univ.filter fun p : Fin (r + 1) × Fin (X / A) ↦ t ∈ BF p).card := by
    have h1 : ∀ p : Fin (r + 1) × Fin (X / A),
        (TF ∩ BF p).card = ∑ t ∈ TF, if t ∈ BF p then 1 else 0 := by
      intro p
      have hflt : TF ∩ BF p = TF.filter (· ∈ BF p) := by ext; simp
      rw [hflt, Finset.card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ (Finset.card_filter _ _).symm
  have htotal :
      ∑ _t ∈ TF, R * (X / A) ≤
        ∑ t ∈ TF, 2 * (D.outNeighborSet t ∩ extendableVertSet D).ncard := by
    calc
      ∑ _t ∈ TF, R * (X / A) = (R * (X / A)) * TF.card := by simp [Nat.mul_comm]
      _ = ∑ _p : Fin (r + 1) × Fin (X / A), TF.card := by simp [Fintype.card_prod, hrR]
      _ ≤ ∑ p : Fin (r + 1) × Fin (X / A), 2 * (TF ∩ BF p).card :=
          Finset.sum_le_sum fun p _ ↦ hp_good p
      _ = 2 * ∑ t ∈ TF,
            (Finset.univ.filter fun p : Fin (r + 1) × Fin (X / A) ↦ t ∈ BF p).card := by
          rw [← Finset.mul_sum, hsum_swap]
      _ ≤ 2 * ∑ t ∈ TF, (D.outNeighborSet t ∩ extendableVertSet D).ncard :=
          Nat.mul_le_mul_left 2 (Finset.sum_le_sum ht_deg)
      _ = ∑ t ∈ TF, 2 * (D.outNeighborSet t ∩ extendableVertSet D).ncard := Finset.mul_sum _ _ _
  by_contra hnot
  push Not at hnot
  have hlt := Finset.sum_lt_sum_of_nonempty hTF_ne fun u hu ↦
    hnot u (hT_ext u (Set.mem_toFinset.mp hu))
  omega

/-- Every finite loopless digraph `D` with `1 ≤ Nat.card V` in which every quasi-kernel has closed
out-neighborhood of size at most `A` contains an extendable vertex with at least
`n^3 / (81 * A^4) - n / (6 * A)` extendable out-neighbors. -/
theorem weak_extendable_out {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    (hn : 1 ≤ Nat.card V) {A : ℕ}
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) :
    ∃ u : V, IsExtendableVert D u ∧
      (Nat.card V : ℝ) ^ 3 / (81 * (A : ℝ) ^ 4) - (Nat.card V : ℝ) / (6 * (A : ℝ)) ≤
        (((D.outNeighborSet u ∩ extendableVertSet D).ncard : ℕ) : ℝ) := by
  let n : ℕ := Nat.card V
  have hne : Nonempty V := (Nat.card_pos_iff.mp hn).1
  have hA1 : 1 ≤ A := IsLoopless.one_le_of_forall_ncard_closedOutImage_le hD hQA
  have hA_pos : 0 < A := by omega
  have hA_real : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let B : ℝ := (n : ℝ) ^ 3 / (81 * (A : ℝ) ^ 4) - (n : ℝ) / (6 * (A : ℝ))
  by_cases hB : B ≤ 0
  · obtain ⟨u, hu⟩ := IsLoopless.exists_isExtendableVert hD
    exact ⟨u, hu, hB.trans (Nat.cast_nonneg _)⟩
  · have hB_pos : 0 < B := lt_of_not_ge hB
    have h2n2 : 27 * (A : ℝ) ^ 3 < 2 * (n : ℝ) ^ 2 := by
      have hmul : 0 < B * (162 * (A : ℝ) ^ 4) := mul_pos hB_pos (by positivity)
      have hexp :
          B * (162 * (A : ℝ) ^ 4) = (n : ℝ) * (2 * (n : ℝ) ^ 2 - 27 * (A : ℝ) ^ 3) := by
        change ((n : ℝ) ^ 3 / (81 * (A : ℝ) ^ 4) - (n : ℝ) / (6 * (A : ℝ))) *
          (162 * (A : ℝ) ^ 4) = _
        field_simp
        ring
      rw [hexp] at hmul
      linarith [(mul_pos_iff_of_pos_left hn_real).mp hmul]
    have h3A_lt_n : 3 * A < n := by
      by_contra hle
      have hn_le : (n : ℝ) ≤ 3 * (A : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hle)
      have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
      have hA2_le_A3 : (A : ℝ) ^ 2 ≤ (A : ℝ) ^ 3 := by nlinarith
      nlinarith
    let R : ℕ := Nat.ceil ((n : ℝ) / (3 * (A : ℝ)))
    let y : ℝ := (2 / 27 : ℝ) * (n : ℝ) ^ 2 / (A : ℝ) ^ 2
    let X : ℕ := Nat.floor y
    have hdiv_pos : 0 < (n : ℝ) / (3 * (A : ℝ)) := by positivity
    have hR1 : 1 ≤ R := Nat.ceil_pos.mpr hdiv_pos
    have hR_lt : (R : ℝ) < (n : ℝ) / (3 * (A : ℝ)) + 1 := Nat.ceil_lt_add_one hdiv_pos.le
    have hrem_real : (((R - 1) * A : ℕ) : ℝ) < (n : ℝ) / 3 := by
      rw [Nat.cast_mul, Nat.cast_sub hR1, Nat.cast_one]
      have hmul := mul_lt_mul_of_pos_right (by linarith : (R : ℝ) - 1 < (n : ℝ) / (3 * (A : ℝ)))
        hA_real
      have hsimp : (n : ℝ) / (3 * (A : ℝ)) * (A : ℝ) = (n : ℝ) / 3 := by field_simp
      linarith
    have hrem : (R - 1) * A < n := by
      exact_mod_cast (by linarith : (((R - 1) * A : ℕ) : ℝ) < (n : ℝ))
    have hrem_ext : ∀ U : Set V, IsCLSubset D U → n - (R - 1) * A ≤ U.ncard →
        2 * X ≤ (extendableVertSet (D.induce U)).ncard := by
      intro U hU hU_nc
      have hU_pos : 1 ≤ Nat.card U := by rw [Nat.card_coe_set_eq]; omega
      have hQA' : ∀ Q' : Set U, (D.induce U).IsStepKernel 2 Q' →
          ((D.induce U).closedOutImage Q').ncard ≤ A :=
        fun Q' hQ' ↦ hU.ncard_closedOutImage_induce_le hD hQA hQ'
      have hweak := weak_extendable_vertices (hD.induce U) hU_pos hQA'
      have hU_ge_23 : (2 / 3 : ℝ) * (n : ℝ) ≤ (Nat.card U : ℝ) := by
        rw [Nat.card_coe_set_eq]
        have hsub_r : (n : ℝ) ≤ (U.ncard : ℝ) + (((R - 1) * A : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n ≤ U.ncard + (R - 1) * A)
        linarith
      have hsq_ge : ((2 / 3 : ℝ) * (n : ℝ)) ^ 2 ≤ (Nat.card U : ℝ) ^ 2 := by nlinarith
      have hX_le : (X : ℝ) ≤ y := Nat.floor_le (by positivity)
      have h2X_real : ((2 * X : ℕ) : ℝ) ≤ ((extendableVertSet (D.induce U)).ncard : ℝ) := by
        calc
          ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
          _ ≤ 2 * y := by linarith
          _ = ((2 / 3 : ℝ) * (n : ℝ)) ^ 2 / (3 * (A : ℝ) ^ 2) := by
              change 2 * ((2 / 27 : ℝ) * (n : ℝ) ^ 2 / (A : ℝ) ^ 2) = _
              ring
          _ ≤ (Nat.card U : ℝ) ^ 2 / (3 * (A : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right hsq_ge (by positivity)
          _ ≤ ((extendableVertSet (D.induce U)).ncard : ℝ) := hweak.1.trans hweak.2
      exact_mod_cast h2X_real
    obtain ⟨u, hu, hout⟩ :=
      exists_extendableVert_outDeg_of_iterated_cl hD hA_pos hQA hR1 hrem hrem_ext
    refine ⟨u, hu, ?_⟩
    have hy_lt : y < (((X / A + 1) * A : ℕ) : ℝ) := by
      have h1 : y < (X : ℝ) + 1 := Nat.lt_floor_add_one y
      have h2 : X + 1 ≤ (X / A + 1) * A := by
        have hd := Nat.div_add_mod X A
        have hm := Nat.mod_lt X hA_pos
        have hr : (X / A + 1) * A = A * (X / A) + A := by ring
        omega
      have h2_r : (X : ℝ) + 1 ≤ (((X / A + 1) * A : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    have hk_ge : y / (A : ℝ) - 1 ≤ ((X / A : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hA_real]
      have hcast : (((X / A + 1) * A : ℕ) : ℝ) = (((X / A : ℕ) : ℝ) + 1) * (A : ℝ) := by
        push_cast; ring
      linarith
    have hout_r :
        (R : ℝ) * ((X / A : ℕ) : ℝ) ≤
          2 * (((D.outNeighborSet u ∩ extendableVertSet D).ncard : ℕ) : ℝ) := by
      exact_mod_cast hout
    have hprod1 :
        ((n : ℝ) / (3 * (A : ℝ))) * (y / (A : ℝ) - 1) ≤
          ((n : ℝ) / (3 * (A : ℝ))) * ((X / A : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hk_ge hdiv_pos.le
    have hprod2 :
        ((n : ℝ) / (3 * (A : ℝ))) * ((X / A : ℕ) : ℝ) ≤ (R : ℝ) * ((X / A : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
    have hident : ((n : ℝ) / (3 * (A : ℝ))) * (y / (A : ℝ) - 1) = 2 * B := by
      change ((n : ℝ) / (3 * (A : ℝ))) *
          (((2 / 27 : ℝ) * (n : ℝ) ^ 2 / (A : ℝ) ^ 2) / (A : ℝ) - 1) =
        2 * ((n : ℝ) ^ 3 / (81 * (A : ℝ) ^ 4) - (n : ℝ) / (6 * (A : ℝ)))
      field_simp
      ring
    linarith

end IteratedCLAndWeakOut

/-! ### 5. The `n^{3/5}` Large Quasi-Kernel Bound -/

section ThreeFifthsBound

/-- If `1 ≤ Nat.card V` and every quasi-kernel `Q` of a finite loopless digraph `D` satisfies
`(D.closedOutImage Q).ncard ≤ A`, then `(1 / 3) * (Nat.card V)^{3/5} ≤ A`. -/
theorem three_fifths_large_bound {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    (hn : 1 ≤ Nat.card V) {A : ℕ}
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) :
    (1 / 3 : ℝ) * (Nat.card V : ℝ) ^ ((3 : ℝ) / 5) ≤ (A : ℝ) := by
  let n : ℕ := Nat.card V
  have hne : Nonempty V := (Nat.card_pos_iff.mp hn).1
  have hA1 : 1 ≤ A := IsLoopless.one_le_of_forall_ncard_closedOutImage_le hD hQA
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  obtain ⟨u, hu, hout⟩ := weak_extendable_out hD hn hQA
  obtain ⟨Q, huQ, hQ⟩ := isExtendableVert_iff.mp hu
  have hout_sub : D.outNeighborSet u ∩ extendableVertSet D ⊆ D.closedOutImage Q := fun w ⟨huw, _⟩ ↦
    Digraph.mem_closedOutImage_iff.mpr (.inr ⟨u, huQ, Digraph.mem_outNeighborSet_iff.mp huw⟩)
  have hout_le_A : (D.outNeighborSet u ∩ extendableVertSet D).ncard ≤ A :=
    (Set.ncard_le_ncard hout_sub (Set.toFinite _)).trans (hQA Q hQ)
  have hineq : (n : ℝ) ^ 3 / (81 * (A : ℝ) ^ 4) - (n : ℝ) / (6 * (A : ℝ)) ≤ (A : ℝ) :=
    hout.trans (by exact_mod_cast hout_le_A)
  let c : ℝ := (n : ℝ) ^ ((1 : ℝ) / 5)
  have hc_ge1 : 1 ≤ c := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hc_pos : 0 < c := by linarith
  have hc5 : c ^ (5 : ℕ) = (n : ℝ) := by
    rw [← Real.rpow_natCast c 5, ← Real.rpow_mul (by positivity)]
    norm_num
  have hc3 : c ^ (3 : ℕ) = (n : ℝ) ^ ((3 : ℝ) / 5) := by
    rw [← Real.rpow_natCast c 3, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [← hc3]
  by_contra hlt
  have h3a_lt : 3 * (A : ℝ) < c ^ 3 := by linarith
  have hpoly : 2 * c ^ 15 - 27 * c ^ 5 * (A : ℝ) ^ 3 ≤ 162 * (A : ℝ) ^ 5 := by
    have hm := mul_le_mul_of_nonneg_right hineq (by positivity : (0 : ℝ) ≤ 162 * (A : ℝ) ^ 4)
    rw [← hc5] at hm
    have hexp :
        ((c ^ 5) ^ 3 / (81 * (A : ℝ) ^ 4) - c ^ 5 / (6 * (A : ℝ))) * (162 * (A : ℝ) ^ 4) =
          2 * c ^ 15 - 27 * c ^ 5 * (A : ℝ) ^ 3 := by
      field_simp
      ring
    linarith
  have hpow3 : (3 * (A : ℝ)) ^ 3 < (c ^ 3) ^ 3 :=
    pow_lt_pow_left₀ h3a_lt (by positivity) (by norm_num)
  have hpow5 : (3 * (A : ℝ)) ^ 5 < (c ^ 3) ^ 5 :=
    pow_lt_pow_left₀ h3a_lt (by positivity) (by norm_num)
  have hc14_15 : c ^ 14 ≤ c ^ 15 := pow_le_pow_right₀ hc_ge1 (by omega)
  have hterm1 : 27 * c ^ 5 * (A : ℝ) ^ 3 < c ^ 15 := by
    linarith [mul_lt_mul_of_pos_left hpow3 (by positivity : 0 < c ^ 5)]
  have hterm2 : 162 * (A : ℝ) ^ 5 < c ^ 15 := by
    linarith [show 0 < (A : ℝ) ^ 5 by positivity]
  linarith

/-- Every finite loopless digraph `D` with `1 ≤ Nat.card V` admits a quasi-kernel `Q` whose closed
out-neighborhood has size at least `(1 / 3) * (Nat.card V)^{3/5}`. -/
theorem exists_isStepKernel_two_three_fifths {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) (hn : 1 ≤ Nat.card V) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧
      (1 / 3 : ℝ) * (Nat.card V : ℝ) ^ ((3 : ℝ) / 5) ≤ ((D.closedOutImage Q).ncard : ℝ) := by
  let B : ℝ := (1 / 3 : ℝ) * (Nat.card V : ℝ) ^ ((3 : ℝ) / 5)
  have hn_pos : (0 : ℝ) < (Nat.card V : ℝ) := by exact_mod_cast hn
  have hB_pos : 0 < B := by positivity
  have hceil_pos : 1 ≤ Nat.ceil B := Nat.ceil_pos.mpr hB_pos
  by_contra hnot
  push Not at hnot
  let A : ℕ := Nat.ceil B - 1
  have hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A := by
    intro Q hQ
    have hlt_B : ((D.closedOutImage Q).ncard : ℝ) < B := hnot Q hQ
    have hlt_ceil : ((D.closedOutImage Q).ncard : ℝ) < (Nat.ceil B : ℝ) :=
      hlt_B.trans_le (Nat.le_ceil B)
    have hlt_nat : (D.closedOutImage Q).ncard < Nat.ceil B := Nat.cast_lt.mp hlt_ceil
    omega
  have hge : B ≤ (A : ℝ) := three_fifths_large_bound hD hn hQA
  have hA_lt : (A : ℝ) < B := by
    have hcast : (A : ℝ) = (Nat.ceil B : ℝ) - 1 := by
      rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    have hceil_lt : (Nat.ceil B : ℝ) < B + 1 := Nat.ceil_lt_add_one hB_pos.le
    linarith
  linarith

end ThreeFifthsBound

end Papers.arxiv_2610_29659
