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

public import PaperLib.Combinatorics.Digraph.IsCLSubset.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Preliminaries: Chvátal–Lovász Steps, Extendable Sets, and Root-`n` Bounds

This module re-exports the general Chvátal–Lovász (CL) step/unstep, extendable-set, and CL-subgraph
foundations from `PaperLib.Combinatorics.Digraph.IsCLSubset.Basic` inside
`namespace Papers.arxiv_2610_29659`, and proves the paper's root-`n` baseline bounds
(`large_root_n`, `small_root_n`) for large and small quasi-kernels under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_29659.closedOutImage_sdiff_self`,
  `Papers.arxiv_2610_29659.disjoint_self_extBoundary`,
  `Papers.arxiv_2610_29659.mem_reverse_extBoundary_iff`,
  `Papers.arxiv_2610_29659.two_le_card_of_isLoopless_of_not_isSource`
- `Papers.arxiv_2610_29659.isStepKernel_two_iff_closedOutImage`,
  `Papers.arxiv_2610_29659.IsStepKernel.exists_maximal_superset`,
  `Papers.arxiv_2610_29659.IsLoopless.exists_maximal_isStepKernel_two`,
  `Papers.arxiv_2610_29659.IsLoopless.one_le_of_forall_ncard_closedOutImage_le`
- `Papers.arxiv_2610_29659.clStepSet`, `Papers.arxiv_2610_29659.clUnstepSet`,
  `Papers.arxiv_2610_29659.isStepKernel_two_clUnstepSet`
- `Papers.arxiv_2610_29659.large_root_n`, `Papers.arxiv_2610_29659.small_root_n`
- `Papers.arxiv_2610_29659.IsExtendableSet`, `Papers.arxiv_2610_29659.IsExtendableVert`,
  `Papers.arxiv_2610_29659.extendableVertSet`, `Papers.arxiv_2610_29659.IsCLSubset`

## Source correspondence

- `arxiv.tex` (Section 1–2):
  - Neighborhoods, source-freeness, and quasi-kernels (lines 135–143):
    `closedOutImage_sdiff_self`, `disjoint_self_extBoundary`, `mem_reverse_extBoundary_iff`,
    `two_le_card_of_isLoopless_of_not_isSource`, `isStepKernel_two_iff_closedOutImage`,
    `IsStepKernel.exists_maximal_superset`, `IsLoopless.exists_maximal_isStepKernel_two`,
    `IsLoopless.one_le_of_forall_ncard_closedOutImage_le`.
  - Chvátal–Lovász steps and unsteps (lines 221–235, 287–295):
    `clStepSet`, `clUnstepSet`, `clUnstepSet_singleton_eq`, `isStepKernel_two_clUnstepSet`.
  - `\label{lemm:large_root_n}`: `large_root_n`.
  - `\label{lemm:small_root_n}`: `small_root_n`.
  - Extendable sets, extendable vertices, and CL subgraphs (lines 298–312):
    `IsExtendableSet`, `IsExtendableVert`, `extendableVertSet`, `IsCLSubset`,
    `IsCLSubset.step_stableSet`, `IsCLSubset.clStepSet`, `IsCLSubset.trans_induce`,
    `IsCLSubset.exists_isStepKernel_superset`, `IsCLSubset.isExtendableSet_image`,
    `IsCLSubset.isExtendableVert_val`, `IsCLSubset.ncard_closedOutImage_induce_le`,
    `IsCLSubset.ncard_closedOutImage_of_isExtendableSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29659

/-! ### 1. Neighborhoods, Source-Freeness, and Maximal Quasi-Kernels -/

section NeighborhoodsAndQuasiKernels

variable {V : Type*}

/-- Removing `S` from its closed out-neighborhood `D.closedOutImage S` yields the open exterior
out-boundary `D.extBoundary S`. -/
theorem closedOutImage_sdiff_self (D : Digraph V) (S : Set V) :
    D.closedOutImage S \ S = D.extBoundary S :=
  D.closedOutImage_sdiff_self S

/-- Every vertex set `S` is disjoint from its open out-neighborhood `D.extBoundary S`. -/
theorem disjoint_self_extBoundary (D : Digraph V) (S : Set V) :
    Disjoint S (D.extBoundary S) :=
  D.disjoint_self_extBoundary S

/-- Membership in the open in-neighborhood `D.reverse.extBoundary S` ($N^-_D(S)$) holds if and only
if `v ∉ S` and some `s ∈ S` receives a directed arc from `v`. -/
theorem mem_reverse_extBoundary_iff {D : Digraph V} {S : Set V} {v : V} :
    v ∈ D.reverse.extBoundary S ↔ v ∉ S ∧ ∃ s ∈ S, D.Adj v s :=
  Digraph.mem_reverse_extBoundary_iff

/-- Every nonempty finite loopless digraph with no source vertex has at least two vertices. -/
theorem two_le_card_of_isLoopless_of_not_isSource [Finite V] [Nonempty V] {D : Digraph V}
    (hD : D.IsLoopless) (hsrc : ∀ v : V, ¬ D.IsSource v) : 2 ≤ Nat.card V :=
  Digraph.two_le_card_of_isLoopless_of_not_isSource hD hsrc

/-- A vertex subset `Q` is a quasi-kernel (`D.IsStepKernel 2 Q`) if and only if `Q` is a stable set
and the two-step closed out-image `D.closedOutImage (D.closedOutImage Q)` covers `Set.univ`. -/
theorem isStepKernel_two_iff_closedOutImage {D : Digraph V} {Q : Set V} :
    D.IsStepKernel 2 Q ↔
      D.IsStableSet Q ∧ D.closedOutImage (D.closedOutImage Q) = Set.univ :=
  Digraph.isStepKernel_two_iff_closedOutImage

/-- Every quasi-kernel of a finite digraph extends to an inclusion-maximal quasi-kernel. -/
theorem IsStepKernel.exists_maximal_superset [Finite V] {D : Digraph V} {Q₀ : Set V}
    (hQ₀ : D.IsStepKernel 2 Q₀) : ∃ Q : Set V, Q₀ ⊆ Q ∧ Maximal (D.IsStepKernel 2) Q :=
  Digraph.IsStepKernel.exists_maximal_superset hQ₀

/-- Every finite loopless digraph possesses at least one inclusion-maximal quasi-kernel. -/
theorem IsLoopless.exists_maximal_isStepKernel_two [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) : ∃ Q : Set V, Maximal (D.IsStepKernel 2) Q :=
  Digraph.IsLoopless.exists_maximal_isStepKernel_two hD

/-- In a nonempty finite loopless digraph where every quasi-kernel `Q` satisfies
`(D.closedOutImage Q).ncard ≤ A`, one has `1 ≤ A`. -/
theorem IsLoopless.one_le_of_forall_ncard_closedOutImage_le [Finite V] [Nonempty V]
    {D : Digraph V} (hD : D.IsLoopless) {A : ℕ}
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) : 1 ≤ A :=
  Digraph.IsLoopless.one_le_of_forall_ncard_closedOutImage_le hD hQA

end NeighborhoodsAndQuasiKernels

/-! ### 2. Chvátal–Lovász Steps and Unsteps -/

section CLSteps

variable {V : Type*}

/-- The vertex set remaining after performing a Chvátal–Lovász step at `S`, namely the complement
`(D.closedOutImage S)ᶜ` ($V(D) \setminus N^+_D[S]$). -/
abbrev clStepSet (D : Digraph V) (S : Set V) : Set V := D.clStepSet S

/-- Definitional unfolding of `clStepSet`. -/
lemma clStepSet_def (D : Digraph V) (S : Set V) :
    clStepSet D S = (D.closedOutImage S)ᶜ :=
  D.clStepSet_def S

/-- Membership characterization for `clStepSet`. -/
theorem mem_clStepSet_iff {D : Digraph V} {S : Set V} {v : V} :
    v ∈ clStepSet D S ↔ v ∉ D.closedOutImage S :=
  Digraph.mem_clStepSet_iff

/-- Performing a Chvátal–Lovász step at a singleton `{u}` leaves `(D.closedOutNeighborhood u)ᶜ`. -/
theorem clStepSet_singleton (D : Digraph V) (u : V) :
    clStepSet D {u} = (D.closedOutNeighborhood u)ᶜ :=
  D.clStepSet_singleton u

/-- Partition of `Nat.card V` between `clStepSet D S` and `D.closedOutImage S`. -/
theorem ncard_clStepSet [Finite V] (D : Digraph V) (S : Set V) :
    (clStepSet D S).ncard + (D.closedOutImage S).ncard = Nat.card V :=
  D.ncard_clStepSet S

/-- The Chvátal–Lovász unstep operation lifting a subset `Q'` of `clStepSet D S` to `D` by adjoining
all vertices of `S` not already covered in one step from `Q'`. -/
abbrev clUnstepSet (D : Digraph V) (S : Set V) (Q' : Set (clStepSet D S)) : Set V :=
  D.clUnstepSet S Q'

/-- Definitional unfolding of `clUnstepSet`. -/
lemma clUnstepSet_def (D : Digraph V) (S : Set V) (Q' : Set (clStepSet D S)) :
    clUnstepSet D S Q' = ((↑) '' Q') ∪ (S \ D.closedOutImage ((↑) '' Q')) :=
  D.clUnstepSet_def S Q'

/-- Membership characterization for `clUnstepSet`. -/
theorem mem_clUnstepSet_iff {D : Digraph V} {S : Set V}
    {Q' : Set (clStepSet D S)} {v : V} :
    v ∈ clUnstepSet D S Q' ↔
      v ∈ ((↑) '' Q') ∨ (v ∈ S ∧ v ∉ D.closedOutImage ((↑) '' Q')) :=
  Digraph.mem_clUnstepSet_iff

/-- The lifted set `(↑) '' Q'` is contained in `clUnstepSet D S Q'`. -/
theorem image_subset_clUnstepSet (D : Digraph V) (S : Set V) (Q' : Set (clStepSet D S)) :
    ((↑) '' Q') ⊆ clUnstepSet D S Q' :=
  D.image_subset_clUnstepSet S Q'

/-- `clUnstepSet D S Q'` is contained in `((↑) '' Q') ∪ S`. -/
theorem clUnstepSet_subset_union (D : Digraph V) (S : Set V) (Q' : Set (clStepSet D S)) :
    clUnstepSet D S Q' ⊆ ((↑) '' Q') ∪ S :=
  D.clUnstepSet_subset_union S Q'

/-- `clUnstepSet D S Q'` is disjoint from the open out-neighborhood `D.extBoundary S`. -/
theorem disjoint_clUnstepSet_extBoundary (D : Digraph V) (S : Set V)
    (Q' : Set (clStepSet D S)) : Disjoint (clUnstepSet D S Q') (D.extBoundary S) :=
  D.disjoint_clUnstepSet_extBoundary S Q'

/-- Every vertex of `S` lies in the closed out-image of `clUnstepSet D S Q'`. -/
theorem subset_closedOutImage_clUnstepSet (D : Digraph V) (S : Set V)
    (Q' : Set (clStepSet D S)) : S ⊆ D.closedOutImage (clUnstepSet D S Q') :=
  D.subset_closedOutImage_clUnstepSet S Q'

/-- Monotonicity of closed out-images from `(↑) '' Q'` to `clUnstepSet D S Q'`. -/
theorem closedOutImage_image_subset_clUnstepSet (D : Digraph V) (S : Set V)
    (Q' : Set (clStepSet D S)) :
    D.closedOutImage ((↑) '' Q') ⊆ D.closedOutImage (clUnstepSet D S Q') :=
  D.closedOutImage_image_subset_clUnstepSet S Q'

/-- The ambient image of the induced closed out-image of `Q'` in `D.induce (clStepSet D S)` is
contained in `D.closedOutImage (clUnstepSet D S Q')`. -/
theorem image_closedOutImage_induce_subset_clUnstepSet (D : Digraph V) (S : Set V)
    (Q' : Set (clStepSet D S)) :
    ((↑) '' ((D.induce (clStepSet D S)).closedOutImage Q')) ⊆
      D.closedOutImage (clUnstepSet D S Q') :=
  D.image_closedOutImage_induce_subset_clUnstepSet S Q'

/-- Cardinality upper bound `(clUnstepSet D S Q').ncard ≤ Q'.ncard + S.ncard` on finite types. -/
theorem ncard_clUnstepSet_le [Finite V] (D : Digraph V) (S : Set V)
    (Q' : Set (clStepSet D S)) : (clUnstepSet D S Q').ncard ≤ Q'.ncard + S.ncard :=
  D.ncard_clUnstepSet_le S Q'

/-- Single-vertex Chvátal–Lovász unstep formula: unstepping `Q'` at `{u}` yields `(↑) '' Q'` if `u`
is already in `D.closedOutImage ((↑) '' Q')`, and `insert u ((↑) '' Q')` otherwise. -/
theorem clUnstepSet_singleton_eq (D : Digraph V) (u : V) (Q' : Set (clStepSet D {u}))
    [Decidable (u ∈ D.closedOutImage ((↑) '' Q'))] :
    clUnstepSet D {u} Q' =
      if u ∈ D.closedOutImage ((↑) '' Q') then (↑) '' Q' else insert u ((↑) '' Q') :=
  D.clUnstepSet_singleton_eq u Q'

/-- **Chvátal–Lovász unstep theorem**: if `S` is a stable set of `D` and `Q'` is a quasi-kernel of
`D.induce (clStepSet D S)`, then `clUnstepSet D S Q'` is a quasi-kernel of `D`. -/
theorem isStepKernel_two_clUnstepSet {D : Digraph V} {S : Set V} (hS : D.IsStableSet S)
    {Q' : Set (clStepSet D S)} (hQ' : (D.induce (clStepSet D S)).IsStepKernel 2 Q') :
    D.IsStepKernel 2 (clUnstepSet D S Q') :=
  Digraph.isStepKernel_two_clUnstepSet hS hQ'

end CLSteps

private def isoInduceUniv {V : Type*} (D : Digraph V) : (D.induce Set.univ).Iso D where
  toFun := Subtype.val
  invFun v := ⟨v, Set.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    simp only [Digraph.induce_adj]
    rfl

/-! ### 3. Baseline Root-`n` Bounds for Large and Small Quasi-Kernels -/

section RootNBounds

universe u

private lemma large_root_n_aux :
    ∀ (m : ℕ) {W : Type u} [Finite W] {E : Digraph W} (B : ℝ),
      0 < B → Nat.card W = m → E.IsLoopless →
        ∃ Q : Set W, E.IsStepKernel 2 Q ∧
          min B ((Nat.card W : ℝ) / B) ≤ ((E.closedOutImage Q).ncard : ℝ) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro W _ E B hB hm hE
    by_cases hne : Nonempty W
    · by_cases hall : ∀ u : W, B ≤ ((E.closedOutNeighborhood u).ncard : ℝ)
      · obtain ⟨Q, hQ⟩ := hE.exists_isStepKernel_two
        obtain ⟨v₀⟩ := hne
        obtain ⟨q, hq, -⟩ := hQ.stepCovers (Set.mem_univ v₀)
        have hsub : E.closedOutNeighborhood q ⊆ E.closedOutImage Q := by
          rw [← E.closedOutImage_singleton]
          exact E.closedOutImage_mono_right (Set.singleton_subset_iff.mpr hq)
        have hle_nc : (E.closedOutNeighborhood q).ncard ≤ (E.closedOutImage Q).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
        exact ⟨Q, hQ, (min_le_left _ _).trans ((hall q).trans (by exact_mod_cast hle_nc))⟩
      · push Not at hall
        obtain ⟨u, huB⟩ := hall
        let S : Set W := clStepSet E {u}
        have hu_pos : 1 ≤ (E.closedOutNeighborhood u).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, E.self_mem_closedOutNeighborhood u⟩
        have hpart : S.ncard + (E.closedOutNeighborhood u).ncard = Nat.card W := by
          simpa only [E.closedOutImage_singleton] using ncard_clStepSet E {u}
        have hcardS : Nat.card S = S.ncard := Nat.card_coe_set_eq S
        have hlt : Nat.card S < m := by omega
        obtain ⟨Q', hQ', hQ'B⟩ := ih (Nat.card S) hlt B hB rfl (hE.induce S)
        let Q : Set W := clUnstepSet E {u} Q'
        have hQ : E.IsStepKernel 2 Q :=
          isStepKernel_two_clUnstepSet (hE.isStableSet_singleton u) hQ'
        have hu_mem : u ∈ E.closedOutImage Q :=
          subset_closedOutImage_clUnstepSet E {u} Q' (Set.mem_singleton u)
        have hu_not_img : u ∉ ((↑) '' ((E.induce S).closedOutImage Q') : Set W) := by
          rintro ⟨x, -, hxu⟩
          exact x.2 (hxu ▸ by simp)
        have hins_sub :
            insert u ((↑) '' ((E.induce S).closedOutImage Q')) ⊆ E.closedOutImage Q :=
          Set.insert_subset hu_mem (image_closedOutImage_induce_subset_clUnstepSet E {u} Q')
        have hnc_ge : ((E.induce S).closedOutImage Q').ncard + 1 ≤ (E.closedOutImage Q).ncard := by
          have h1 := Set.ncard_le_ncard hins_sub (Set.toFinite _)
          rw [Set.ncard_insert_of_notMem hu_not_img (Set.toFinite _),
            Set.ncard_image_of_injective _ Subtype.val_injective] at h1
          omega
        refine ⟨Q, hQ, ?_⟩
        have hnc_real :
            (((E.induce S).closedOutImage Q').ncard : ℝ) + 1 ≤ ((E.closedOutImage Q).ncard : ℝ) :=
          by exact_mod_cast hnc_ge
        rcases le_total B ((Nat.card S : ℝ) / B) with hmin | hmin
        · rw [min_eq_left hmin] at hQ'B
          exact (min_le_left _ _).trans (by linarith)
        · rw [min_eq_right hmin] at hQ'B
          have hS_real :
              (Nat.card S : ℝ) + ((E.closedOutNeighborhood u).ncard : ℝ) = (Nat.card W : ℝ) := by
            rw [hcardS]
            exact_mod_cast hpart
          have hdiv : (Nat.card W : ℝ) / B ≤ (Nat.card S : ℝ) / B + 1 := by
            rw [show (Nat.card W : ℝ) =
                (Nat.card S : ℝ) + ((E.closedOutNeighborhood u).ncard : ℝ) by linarith,
              add_div]
            have hle1 : ((E.closedOutNeighborhood u).ncard : ℝ) / B ≤ 1 :=
              (div_le_one hB).mpr huB.le
            linarith
          exact (min_le_right _ _).trans (by linarith)
    · have : IsEmpty W := not_nonempty_iff.mp hne
      have hcard0 : Nat.card W = 0 := Nat.card_eq_zero.mpr (.inl ‹IsEmpty W›)
      refine ⟨∅, ⟨Digraph.isStableSet_empty E, fun w ↦ isEmptyElim w⟩, ?_⟩
      rw [hcard0, Nat.cast_zero, zero_div, min_eq_right hB.le, E.closedOutImage_empty,
        Set.ncard_empty, Nat.cast_zero]

/-- Every finite loopless digraph `D` admits a quasi-kernel `Q` whose closed out-neighborhood
has size at least `√(Nat.card V)`. -/
theorem large_root_n {V : Type u} [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧
      Real.sqrt (Nat.card V) ≤ ((D.closedOutImage Q).ncard : ℝ) := by
  by_cases hne : Nonempty V
  · have hpos : (0 : ℝ) < Nat.card V := Nat.cast_pos.mpr Nat.card_pos
    have hB : 0 < Real.sqrt (Nat.card V) := Real.sqrt_pos.mpr hpos
    obtain ⟨Q, hQ, hle⟩ := large_root_n_aux (Nat.card V) (Real.sqrt (Nat.card V)) hB rfl hD
    have hdiv : (Nat.card V : ℝ) / Real.sqrt (Nat.card V) = Real.sqrt (Nat.card V) :=
      Real.div_sqrt
    rw [hdiv, min_self] at hle
    exact ⟨Q, hQ, hle⟩
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have hcard0 : Nat.card V = 0 := Nat.card_eq_zero.mpr (.inl ‹IsEmpty V›)
    refine ⟨∅, ⟨Digraph.isStableSet_empty D, fun w ↦ isEmptyElim w⟩, ?_⟩
    rw [hcard0, Nat.cast_zero, Real.sqrt_zero, D.closedOutImage_empty,
      Set.ncard_empty, Nat.cast_zero]

private lemma small_root_n_decomp {V : Type u} [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    ∀ (m : ℕ) (U : Set V), U.ncard = m →
      ∃ (R G : Set V), R ⊆ U ∧ G ⊆ U ∧ Disjoint R G ∧
        (∀ z ∈ R, ∀ y ∈ U \ G, ¬ D.Adj y z) ∧
        (U \ (R ∪ G)).ncard ≤ G.ncard ∧
        (∃ Q : Set U, (D.induce U).IsStepKernel 2 Q ∧ Disjoint ((↑) '' Q) G) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro U hm
    by_cases hadj : ∃ x ∈ U, ∃ y ∈ U, D.Adj x y
    · obtain ⟨x, hxU, y, hyU, hxy⟩ := hadj
      let Nx : Set V := {w ∈ U | D.Adj x w}
      have hyNx : y ∈ Nx := ⟨hyU, hxy⟩
      have hx_not_Nx : x ∉ Nx := fun hx ↦ hD x hx.2
      have hNx_sub : Nx ⊆ U := fun _ hw ↦ hw.1
      have hins_sub : insert x Nx ⊆ U := Set.insert_subset hxU hNx_sub
      let U' : Set V := U \ insert x Nx
      have hU'_lt : U'.ncard < m := by
        rw [← hm]
        exact Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun hsub ↦ (hsub hxU).2 (.inl rfl)⟩
          (Set.toFinite _)
      obtain ⟨R, G', hRU', hG'U', hdisjRG', hnoAdj, hrem, Q', hQ', hdisjQ'G'⟩ :=
        ih U'.ncard hU'_lt U' rfl
      let G : Set V := Nx ∪ G'
      have hRU : R ⊆ U := hRU'.trans Set.sdiff_subset
      have hGU : G ⊆ U := Set.union_subset hNx_sub (hG'U'.trans Set.sdiff_subset)
      have hdisjNxU' : Disjoint Nx U' :=
        Set.disjoint_left.mpr fun _ hw hU' ↦ hU'.2 (.inr hw)
      have hdisjNxG' : Disjoint Nx G' := hdisjNxU'.mono_right hG'U'
      have hdisjRG : Disjoint R G :=
        Disjoint.union_right (hdisjNxU'.symm.mono_left hRU') hdisjRG'
      have hnoAdjG : ∀ z ∈ R, ∀ v ∈ U \ G, ¬ D.Adj v z := by
        intro z hzR v hvUG hvz
        have hzU' : z ∈ U' := hRU' hzR
        by_cases hvx : v = x
        · subst hvx
          exact hzU'.2 (.inr ⟨hzU'.1, hvz⟩)
        · have hvU' : v ∈ U' := by
            refine ⟨hvUG.1, ?_⟩
            rintro (rfl | hvNx)
            · exact hvx rfl
            · exact hvUG.2 (.inl hvNx)
          exact hnoAdj z hzR v ⟨hvU', fun hvG' ↦ hvUG.2 (.inr hvG')⟩ hvz
      have hrem_sub : U \ (R ∪ G) ⊆ insert x (U' \ (R ∪ G')) := by
        intro w ⟨hwU, hwNot⟩
        by_cases hwx : w = x
        · exact .inl hwx
        · refine .inr ⟨⟨hwU, ?_⟩, fun hwRG' ↦ hwNot ?_⟩
          · rintro (rfl | hwNx)
            · exact hwx rfl
            · exact hwNot (.inr (.inl hwNx))
          · exact hwRG'.elim .inl (fun h ↦ .inr (.inr h))
      have hNx_pos : 1 ≤ Nx.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hyNx⟩
      have hrem_le : (U \ (R ∪ G)).ncard ≤ G.ncard := by
        have h1 : (U \ (R ∪ G)).ncard ≤ (insert x (U' \ (R ∪ G'))).ncard :=
          Set.ncard_le_ncard hrem_sub (Set.toFinite _)
        have h2 : (insert x (U' \ (R ∪ G'))).ncard ≤ (U' \ (R ∪ G')).ncard + 1 :=
          Set.ncard_insert_le _ _
        have h3 : G.ncard = Nx.ncard + G'.ncard :=
          Set.ncard_union_eq hdisjNxG' (Set.toFinite _) (Set.toFinite _)
        omega
      let xU : U := ⟨x, hxU⟩
      let Sx : Set U := clStepSet (D.induce U) {xU}
      have hval_Sx : ∀ a : Sx, a.1.1 ∈ U' := by
        intro a
        refine ⟨a.1.2, ?_⟩
        rintro (heq | haNx)
        · have heqU : a.1 = xU := Subtype.ext heq
          exact a.2 (heqU ▸ by simp)
        · exact a.2 (.inr ⟨xU, Set.mem_singleton xU, Digraph.induce_adj.mpr haNx.2⟩)
      let φ : (D.induce U').Iso ((D.induce U).induce Sx) :=
        { toFun := fun a ↦ ⟨⟨a.1, a.2.1⟩, by
            rw [mem_clStepSet_iff, Digraph.closedOutImage_singleton,
              Digraph.mem_closedOutNeighborhood_iff]
            rintro (heq | hadj_xa)
            · exact a.2.2 (.inl (congrArg Subtype.val heq))
            · exact a.2.2 (.inr ⟨a.2.1, Digraph.induce_adj.mp hadj_xa⟩)⟩
          invFun := fun b ↦ ⟨b.1.1, hval_Sx b⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := by
            intro a b
            simp only [Digraph.induce_adj]
            rfl }
      have hQ'' : ((D.induce U).induce Sx).IsStepKernel 2 (φ '' Q') :=
        (Digraph.Iso.isStepKernel_image_iff φ).mpr hQ'
      let QU : Set U := clUnstepSet (D.induce U) {xU} (φ '' Q')
      have hQU : (D.induce U).IsStepKernel 2 QU :=
        isStepKernel_two_clUnstepSet ((hD.induce U).isStableSet_singleton xU) hQ''
      have hdisjQU : Disjoint ((↑) '' QU) G := by
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨w, hwQU, rfl⟩ hwG
        rcases hwQU with ⟨_, ⟨z, hzQ', rfl⟩, rfl⟩ | ⟨hw_eq, -⟩
        · have hz_val : (φ z).1.1 = z.1 := rfl
          rw [hz_val] at hwG
          rcases hwG with hzNx | hzG'
          · exact z.2.2 (.inr hzNx)
          · exact Set.disjoint_left.mp hdisjQ'G' ⟨z, hzQ', rfl⟩ hzG'
        · have hwx : w.1 = x := congrArg Subtype.val (Set.mem_singleton_iff.mp hw_eq)
          rw [hwx] at hwG
          rcases hwG with hxNx | hxG'
          · exact hx_not_Nx hxNx
          · exact (hG'U' hxG').2 (.inl rfl)
      exact ⟨R, G, hRU, hGU, hdisjRG, hnoAdjG, hrem_le, QU, hQU, hdisjQU⟩
    · push Not at hadj
      refine ⟨U, ∅, le_rfl, Set.empty_subset _, disjoint_bot_right,
        fun _ _ _ hv ↦ hadj _ hv.1 _ ‹_›, ?_, Set.univ, ?_, disjoint_bot_right⟩
      · simp
      · refine ⟨fun a _ b _ hab ↦ hadj a.1 a.2 b.1 b.2 (Digraph.induce_adj.mp hab), ?_⟩
        rw [Digraph.stepCovers_two_iff]
        exact fun y _ ↦ .inl (Set.mem_univ y)

/-- Every source-free finite loopless digraph `D` admits a quasi-kernel `Q` of size at most
`Nat.card V - √(Nat.card V) + 1`. -/
theorem small_root_n {V : Type u} [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    (hsrc : ∀ v : V, ¬ D.IsSource v) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧
      (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) - Real.sqrt (Nat.card V) + 1 := by
  by_cases hne : Nonempty V
  · let n : ℕ := Nat.card V
    have hn2 : 2 ≤ n := two_le_card_of_isLoopless_of_not_isSource hD hsrc
    let c : ℕ := Nat.ceil (Real.sqrt n)
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have hc_pos : 1 ≤ c := Nat.ceil_pos.mpr hsqrt_pos
    let t : ℕ := c - 1
    have ht_ge : Real.sqrt n - 1 ≤ (t : ℝ) := by
      have hle : Real.sqrt n ≤ (c : ℝ) := Nat.le_ceil _
      have hcast : (t : ℝ) = (c : ℝ) - 1 := by
        rw [Nat.cast_sub hc_pos, Nat.cast_one]
      linarith
    by_cases hex : ∃ u : V, t ≤ (D.outNeighborSet u).ncard
    · obtain ⟨u, hu⟩ := hex
      obtain ⟨Q', hQ'⟩ := (hD.induce (clStepSet D {u})).exists_isStepKernel_two
      let Q : Set V := clUnstepSet D {u} Q'
      have hQ : D.IsStepKernel 2 Q :=
        isStepKernel_two_clUnstepSet (hD.isStableSet_singleton u) hQ'
      have hext_eq : D.extBoundary {u} = D.outNeighborSet u := by
        ext w
        simp only [Digraph.mem_extBoundary_iff, Digraph.outImage_singleton,
          Digraph.mem_outNeighborSet_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
        intro huw hwu
        exact hD u (hwu ▸ huw)
      have hdisj : Disjoint Q (D.outNeighborSet u) :=
        hext_eq ▸ disjoint_clUnstepSet_extBoundary D {u} Q'
      have hsum_le : Q.ncard + (D.outNeighborSet u).ncard ≤ n := by
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
        simpa only [Set.ncard_univ] using
          Set.ncard_le_ncard (Set.subset_univ (Q ∪ D.outNeighborSet u)) Set.finite_univ
      have hQ_le : Q.ncard ≤ n - t := by omega
      have hQ_real : (Q.ncard : ℝ) ≤ (n : ℝ) - (t : ℝ) := by
        have h1 : (Q.ncard : ℝ) + (t : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : Q.ncard + t ≤ n)
        linarith
      exact ⟨Q, hQ, by linarith⟩
    · push Not at hex
      have ht_pos : 1 ≤ t := by
        obtain ⟨v₀⟩ := hne
        exact (Nat.zero_le _).trans_lt (hex v₀)
      have hc2 : 2 ≤ c := by omega
      have hout_le : ∀ w : V, (D.outNeighborSet w).ncard ≤ c - 2 := fun w ↦ by
        have hw := hex w
        omega
      obtain ⟨R, G, -, -, hdisjRG, hnoAdj, hrem, Q_univ, hQ_univ, hdisjQG⟩ :=
        small_root_n_decomp hD (Set.univ : Set V).ncard Set.univ rfl
      have hR_sub : R ⊆ ⋃ y ∈ G, D.outNeighborSet y := by
        intro z hzR
        have hz_nsrc := hsrc z
        rw [Digraph.isSource_iff] at hz_nsrc
        push Not at hz_nsrc
        obtain ⟨y, hyz⟩ := hz_nsrc
        have hyG : y ∈ G := by
          by_contra hyNotG
          exact hnoAdj z hzR y ⟨Set.mem_univ y, hyNotG⟩ hyz
        exact Set.mem_biUnion hyG hyz
      have hR_le : R.ncard ≤ G.ncard * (c - 2) := by
        calc
          R.ncard ≤ (⋃ y ∈ G, D.outNeighborSet y).ncard :=
            Set.ncard_le_ncard hR_sub (Set.toFinite _)
          _ ≤ G.ncard * (c - 2) := by
            classical
            let _ : Fintype V := Fintype.ofFinite V
            have hfinG := Set.toFinite G
            have hfinOut : ∀ y : V, (D.outNeighborSet y).Finite := fun _ ↦ Set.toFinite _
            have hbiUnion_eq :
                (⋃ y ∈ G, D.outNeighborSet y) =
                  ((hfinG.toFinset.biUnion fun y ↦ (hfinOut y).toFinset) : Set V) := by
              ext w
              simp
            rw [hbiUnion_eq, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card G hfinG]
            calc
              (hfinG.toFinset.biUnion fun y ↦ (hfinOut y).toFinset).card
                  ≤ ∑ y ∈ hfinG.toFinset, (hfinOut y).toFinset.card := Finset.card_biUnion_le
              _ ≤ ∑ _y ∈ hfinG.toFinset, (c - 2) := Finset.sum_le_sum fun y _ ↦ by
                rw [← Set.ncard_eq_toFinset_card _ (hfinOut y)]
                exact hout_le y
              _ = hfinG.toFinset.card * (c - 2) := by simp
      have hn_le : n ≤ G.ncard * c := by
        have huniv_part :
            R.ncard + G.ncard + (Set.univ \ (R ∪ G)).ncard = n := by
          have h1 : (R ∪ G).ncard = R.ncard + G.ncard :=
            Set.ncard_union_eq hdisjRG (Set.toFinite _) (Set.toFinite _)
          have h2 : (Set.univ \ (R ∪ G)).ncard + (R ∪ G).ncard = n := by
            simpa only [Set.compl_eq_univ_sdiff] using Set.ncard_compl_add_ncard (R ∪ G)
          omega
        calc
          n = R.ncard + G.ncard + (Set.univ \ (R ∪ G)).ncard := huniv_part.symm
          _ ≤ G.ncard * (c - 2) + G.ncard + G.ncard := by omega
          _ = G.ncard * ((c - 2) + 2) := by ring
          _ = G.ncard * c := by rw [Nat.sub_add_cancel hc2]
      have hc_lt : (c : ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one hsqrt_pos.le
      have hG_gt : Real.sqrt n - 1 < (G.ncard : ℝ) := by
        have hn_real : (n : ℝ) ≤ (G.ncard : ℝ) * (c : ℝ) := by exact_mod_cast hn_le
        have hG_nonneg : (0 : ℝ) ≤ G.ncard := Nat.cast_nonneg _
        have h1 : (n : ℝ) ≤ (G.ncard : ℝ) * (Real.sqrt n + 1) :=
          hn_real.trans (mul_le_mul_of_nonneg_left hc_lt.le hG_nonneg)
        have hsq : (Real.sqrt n - 1) * (Real.sqrt n + 1) = (n : ℝ) - 1 := by
          have hsq0 : Real.sqrt n * Real.sqrt n = (n : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg n)
          linarith
        have hlt_prod :
            (Real.sqrt n - 1) * (Real.sqrt n + 1) < (G.ncard : ℝ) * (Real.sqrt n + 1) := by
          linarith
        exact lt_of_mul_lt_mul_right hlt_prod (by linarith)
      let φ_univ := isoInduceUniv D
      let Q : Set V := φ_univ '' Q_univ
      have hQ : D.IsStepKernel 2 Q := (Digraph.Iso.isStepKernel_image_iff φ_univ).mpr hQ_univ
      have hdisjQG' : Disjoint Q G := hdisjQG
      have hQG_le : Q.ncard + G.ncard ≤ n := by
        rw [← Set.ncard_union_eq hdisjQG' (Set.toFinite _) (Set.toFinite _)]
        simpa only [Set.ncard_univ] using
          Set.ncard_le_ncard (Set.subset_univ (Q ∪ G)) Set.finite_univ
      have hQG_real : (Q.ncard : ℝ) + (G.ncard : ℝ) ≤ (n : ℝ) := by exact_mod_cast hQG_le
      exact ⟨Q, hQ, by linarith⟩
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have hcard0 : Nat.card V = 0 := Nat.card_eq_zero.mpr (.inl ‹IsEmpty V›)
    refine ⟨∅, ⟨Digraph.isStableSet_empty D, fun w ↦ isEmptyElim w⟩, ?_⟩
    rw [hcard0, Nat.cast_zero, Real.sqrt_zero, Set.ncard_empty, Nat.cast_zero]
    linarith

end RootNBounds

/-! ### 4. Extendable Sets, Extendable Vertices, and CL Subgraphs -/

section ExtendableAndCLSubgraphs

variable {V W : Type*}

/-- A vertex subset `S` of `D` is extendable if it is contained in some quasi-kernel of `D`. -/
abbrev IsExtendableSet (D : Digraph V) (S : Set V) : Prop :=
  D.IsExtendableSet S

/-- Definitional unfolding of `IsExtendableSet`. -/
lemma isExtendableSet_def (D : Digraph V) (S : Set V) :
    IsExtendableSet D S = ∃ Q : Set V, S ⊆ Q ∧ D.IsStepKernel 2 Q :=
  D.isExtendableSet_def S

/-- Characterization of `IsExtendableSet`. -/
theorem isExtendableSet_iff {D : Digraph V} {S : Set V} :
    IsExtendableSet D S ↔ ∃ Q : Set V, S ⊆ Q ∧ D.IsStepKernel 2 Q :=
  Digraph.isExtendableSet_iff

/-- Every quasi-kernel of `D` is an extendable set. -/
theorem IsStepKernel.isExtendableSet {D : Digraph V} {Q : Set V} (hQ : D.IsStepKernel 2 Q) :
    IsExtendableSet D Q :=
  Digraph.IsStepKernel.isExtendableSet hQ

/-- Every extendable set of `D` is a stable set. -/
theorem IsExtendableSet.isStableSet {D : Digraph V} {S : Set V} (hS : IsExtendableSet D S) :
    D.IsStableSet S :=
  Digraph.IsExtendableSet.isStableSet hS

/-- Downward monotonicity of `IsExtendableSet` under subset inclusion. -/
theorem IsExtendableSet.mono {D : Digraph V} {S T : Set V} (hT : IsExtendableSet D T)
    (hST : S ⊆ T) : IsExtendableSet D S :=
  Digraph.IsExtendableSet.mono hT hST

/-- Digraph isomorphisms preserve and reflect extendable sets under set image. -/
theorem Iso.isExtendableSet_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {S : Set V} : IsExtendableSet E (φ '' S) ↔ IsExtendableSet D S :=
  Digraph.Iso.isExtendableSet_image_iff φ

/-- A vertex `u` of `D` is extendable if `{u}` is an extendable set, i.e., `u` belongs to some
quasi-kernel of `D`. -/
abbrev IsExtendableVert (D : Digraph V) (u : V) : Prop :=
  D.IsExtendableVert u

/-- Definitional unfolding of `IsExtendableVert`. -/
lemma isExtendableVert_def (D : Digraph V) (u : V) :
    IsExtendableVert D u = IsExtendableSet D {u} :=
  D.isExtendableVert_def u

/-- Membership characterization for `IsExtendableVert`. -/
theorem isExtendableVert_iff {D : Digraph V} {u : V} :
    IsExtendableVert D u ↔ ∃ Q : Set V, u ∈ Q ∧ D.IsStepKernel 2 Q :=
  Digraph.isExtendableVert_iff

/-- Every member of an extendable set is an extendable vertex. -/
theorem IsExtendableSet.isExtendableVert_of_mem {D : Digraph V} {S : Set V}
    (hS : IsExtendableSet D S) {u : V} (hu : u ∈ S) : IsExtendableVert D u :=
  Digraph.IsExtendableSet.isExtendableVert_of_mem hS hu

/-- Every nonempty finite loopless digraph possesses at least one extendable vertex. -/
theorem IsLoopless.exists_isExtendableVert [Finite V] [Nonempty V] {D : Digraph V}
    (hD : D.IsLoopless) : ∃ u : V, IsExtendableVert D u :=
  Digraph.IsLoopless.exists_isExtendableVert hD

/-- Digraph isomorphisms preserve and reflect extendable vertices. -/
theorem Iso.isExtendableVert_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {u : V} :
    IsExtendableVert E (φ u) ↔ IsExtendableVert D u :=
  Digraph.Iso.isExtendableVert_iff φ

/-- The set of all extendable vertices of `D`. -/
abbrev extendableVertSet (D : Digraph V) : Set V :=
  D.extendableVertSet

/-- Definitional unfolding of `extendableVertSet`. -/
lemma extendableVertSet_def (D : Digraph V) :
    extendableVertSet D = {u : V | IsExtendableVert D u} :=
  D.extendableVertSet_def

/-- Membership characterization for `extendableVertSet`. -/
theorem mem_extendableVertSet_iff {D : Digraph V} {u : V} :
    u ∈ extendableVertSet D ↔ IsExtendableVert D u :=
  Digraph.mem_extendableVertSet_iff

/-- Digraph isomorphisms intertwine `extendableVertSet` with set image. -/
theorem Iso.image_extendableVertSet {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    φ '' extendableVertSet D = extendableVertSet E :=
  Digraph.Iso.image_extendableVertSet φ

/-- Every extendable set is contained in `extendableVertSet D`. -/
theorem IsExtendableSet.subset_extendableVertSet {D : Digraph V} {S : Set V}
    (hS : IsExtendableSet D S) : S ⊆ extendableVertSet D :=
  Digraph.IsExtendableSet.subset_extendableVertSet hS

/-- Inductive predicate characterizing vertex subsets `U ⊆ V` whose induced subdigraph `D.induce U`
is a Chvátal–Lovász subgraph of `D`, obtained from `Set.univ` by zero or more single-vertex CL
steps. -/
abbrev IsCLSubset (D : Digraph V) (U : Set V) : Prop :=
  D.IsCLSubset U

/-- Zero CL steps yield the full vertex set `Set.univ`. -/
theorem IsCLSubset.refl {D : Digraph V} : IsCLSubset D Set.univ :=
  Digraph.IsCLSubset.refl

/-- Performing a single-vertex CL step at `u ∈ U` removes `D.closedOutNeighborhood u` from `U`. -/
theorem IsCLSubset.step {D : Digraph V} {U : Set V} {u : V} (hu : u ∈ U)
    (hU : IsCLSubset D U) : IsCLSubset D (U \ D.closedOutNeighborhood u) :=
  Digraph.IsCLSubset.step hu hU

/-- Performing a simultaneous CL step at a stable subset `S ⊆ U` on a finite digraph preserves
`IsCLSubset`, decomposing into single-vertex CL steps over the elements of `S`. -/
theorem IsCLSubset.step_stableSet [Finite V] {D : Digraph V} {U S : Set V}
    (hU : IsCLSubset D U) (hSU : S ⊆ U) (hS : D.IsStableSet S) :
    IsCLSubset D (U \ D.closedOutImage S) :=
  Digraph.IsCLSubset.step_stableSet hU hSU hS

/-- For any stable set `S` in a finite digraph `D`, `clStepSet D S` is a CL subset of `D`. -/
theorem IsCLSubset.clStepSet [Finite V] {D : Digraph V} {S : Set V} (hS : D.IsStableSet S) :
    IsCLSubset D (Papers.arxiv_2610_29659.clStepSet D S) :=
  Digraph.IsCLSubset.clStepSet hS

/-- For any vertex `u` in `D`, `clStepSet D {u}` is a CL subset of `D`. -/
theorem IsCLSubset.clStepSet_singleton (D : Digraph V) (u : V) :
    IsCLSubset D (Papers.arxiv_2610_29659.clStepSet D {u}) :=
  Digraph.IsCLSubset.clStepSet_singleton D u

/-- Transitivity of CL subgraphs: if `U` is a CL subset of `D` and `W` is a CL subset of
`D.induce U`, then `(↑) '' W` is a CL subset of `D`. -/
theorem IsCLSubset.trans_induce {D : Digraph V} {U : Set V} (hU : IsCLSubset D U)
    {W : Set U} (hW : IsCLSubset (D.induce U) W) : IsCLSubset D ((↑) '' W) :=
  Digraph.IsCLSubset.trans_induce hU hW

/-- Every quasi-kernel `Q'` of a CL subgraph `D.induce U` of a loopless digraph `D` lifts via
iterated CL unsteps to a quasi-kernel `Q` of `D` containing `(↑) '' Q'` whose closed out-image in
`D` contains `(↑) '' ((D.induce U).closedOutImage Q')`. -/
theorem IsCLSubset.exists_isStepKernel_superset {D : Digraph V} (hD : D.IsLoopless)
    {U : Set V} (hU : IsCLSubset D U) {Q' : Set U}
    (hQ' : (D.induce U).IsStepKernel 2 Q') :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧ ((↑) '' Q') ⊆ Q ∧
      ((↑) '' ((D.induce U).closedOutImage Q')) ⊆ D.closedOutImage Q :=
  Digraph.IsCLSubset.exists_isStepKernel_superset hD hU hQ'

/-- Any extendable set `S` in a CL subgraph `D.induce U` of a loopless digraph `D` pushes forward
to an extendable set `(↑) '' S` in `D`. -/
theorem IsCLSubset.isExtendableSet_image {D : Digraph V} (hD : D.IsLoopless)
    {U : Set V} (hU : IsCLSubset D U) {S : Set U}
    (hS : IsExtendableSet (D.induce U) S) : IsExtendableSet D ((↑) '' S) :=
  Digraph.IsCLSubset.isExtendableSet_image hD hU hS

/-- Any extendable vertex `u` in a CL subgraph `D.induce U` of a loopless digraph `D` is an
extendable vertex in `D`. -/
theorem IsCLSubset.isExtendableVert_val {D : Digraph V} (hD : D.IsLoopless)
    {U : Set V} (hU : IsCLSubset D U) {u : U}
    (hu : IsExtendableVert (D.induce U) u) : IsExtendableVert D u.1 :=
  Digraph.IsCLSubset.isExtendableVert_val hD hU hu

/-- If every quasi-kernel `Q` of `D` satisfies `(D.closedOutImage Q).ncard ≤ A`, then every
quasi-kernel `Q'` of any CL subgraph `D.induce U` satisfies
`((D.induce U).closedOutImage Q').ncard ≤ A`. -/
theorem IsCLSubset.ncard_closedOutImage_induce_le [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {A : ℕ} (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A)
    {U : Set V} (hU : IsCLSubset D U) {Q' : Set U}
    (hQ' : (D.induce U).IsStepKernel 2 Q') :
    ((D.induce U).closedOutImage Q').ncard ≤ A :=
  Digraph.IsCLSubset.ncard_closedOutImage_induce_le hD hQA hU hQ'

/-- If every quasi-kernel `Q` of `D` satisfies `(D.closedOutImage Q).ncard ≤ A`, then for every
extendable set `S` in a CL subgraph `D.induce U` of `D`, its ambient closed out-image satisfies
`(D.closedOutImage ((↑) '' S)).ncard ≤ A`. -/
theorem IsCLSubset.ncard_closedOutImage_of_isExtendableSet [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {A : ℕ}
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A)
    {U : Set V} (hU : IsCLSubset D U) {S : Set U}
    (hS : IsExtendableSet (D.induce U) S) :
    (D.closedOutImage ((↑) '' S)).ncard ≤ A :=
  Digraph.IsCLSubset.ncard_closedOutImage_of_isExtendableSet hD hQA hU hS

end ExtendableAndCLSubgraphs

end Papers.arxiv_2610_29659
