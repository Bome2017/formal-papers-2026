module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, "Perturbation of
   the largest matching root of hypergraphs", arXiv:2605.14882,
   https://arxiv.org/abs/2605.14882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14882.BergeCycles

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card.Arithmetic

/-!
# `k`-Cacti, Forbidden Configurations, and Cycle Subhypergraph Degrees

This module formalizes `k`-cacti `IsKCactus k H`, linear `k`-cacti `IsLinearKCactus k H`,
forbidden configurations (Observation 2.6), cycle-count edge bounds, cycle linearity
(Lemma 2.7(a)), and vertex degrees in `C.toHypergraph`, in Lean with standard axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2605.14882»`:
- `IsKCactus`, `IsLinearKCactus`, `Iso.isKCactus_iff`, `Iso.isLinearKCactus_iff`,
  `IsHypertree.isLinearKCactus_and_cycleCount_eq_zero`, `IsHypertree.isLinearKCactus`.
- `IsKCactus.inter_ncard_le_two`, `IsKCactus.not_three_edges_inter_two`,
  `IsKCactus.disjoint_edgeSet_of_ne`, `BergeCycle.ext_edgeSet`, `IsKCactus.ext_edgeSet`,
  `IsKCactus.eq_of_edgeSet_subset`, `IsKCactus.two_mul_cycleCount_le_size`,
  `IsLinearKCactus.three_mul_cycleCount_le_size`.
- `IsKCactus.isLinear_toHypergraph_of_three_le_length`,
  `IsKCactus.isAcyclic_spanningSub_cycle_diff_singleton`,
  `IsKCactus.degree_toHypergraph_eq_two`, `IsKCactus.degree_toHypergraph_eq_one`.

## Source correspondence

- `MatchingII-pert20260514.tex`, Section 1.2 (lines 214–220),
  Observation 2.6 (`\label{observationcactus}`, lines 1047–1060), and Lemma 2.7(a)
  (`\label{lemmacactus}`, lines 1072, 1085–1090).
-/

public section

open Hypergraph
open scoped Finset

namespace Papers.arxiv_2605_14882

section KCacti

variable {V W : Type*}

/-- A hypergraph `H` is a *`k`-cactus* if `V(H)` is finite, `H` is `k`-uniform and connected, and
every pair of distinct unoriented Berge cycles shares at most one vertex in `V(C₁) ∩ V(C₂)`. -/
@[expose]
def IsKCactus (k : ℕ) (H : Hypergraph V) : Prop :=
  V(H).Finite ∧ H.IsUniform k ∧ H.IsConnected ∧
    ∀ C₁ C₂ : BergeCycle H, C₁ ≠ C₂ → (C₁.vertexSet ∩ C₂.vertexSet).ncard ≤ 1

lemma isKCactus_def (k : ℕ) (H : Hypergraph V) :
    IsKCactus k H ↔ V(H).Finite ∧ H.IsUniform k ∧ H.IsConnected ∧
      ∀ C₁ C₂ : BergeCycle H, C₁ ≠ C₂ → (C₁.vertexSet ∩ C₂.vertexSet).ncard ≤ 1 := Iff.rfl

@[grind =] theorem isKCactus_iff {k : ℕ} {H : Hypergraph V} :
    IsKCactus k H ↔ V(H).Finite ∧ H.IsUniform k ∧ H.IsConnected ∧
      ∀ C₁ C₂ : BergeCycle H, C₁ ≠ C₂ → (C₁.vertexSet ∩ C₂.vertexSet).ncard ≤ 1 := Iff.rfl

theorem IsKCactus.finite_vertexSet {k : ℕ} {H : Hypergraph V} (h : IsKCactus k H) :
    V(H).Finite := h.1
theorem IsKCactus.isUniform {k : ℕ} {H : Hypergraph V} (h : IsKCactus k H) :
    H.IsUniform k := h.2.1
theorem IsKCactus.isConnected {k : ℕ} {H : Hypergraph V} (h : IsKCactus k H) :
    H.IsConnected := h.2.2.1
theorem IsKCactus.ncard_inter_vertexSet_le_one {k : ℕ} {H : Hypergraph V} (h : IsKCactus k H)
    {C₁ C₂ : BergeCycle H} (hne : C₁ ≠ C₂) :
    (C₁.vertexSet ∩ C₂.vertexSet).ncard ≤ 1 := h.2.2.2 C₁ C₂ hne

/-- A *linear `k`-cactus* is a `k`-cactus that is linear. -/
@[expose] def IsLinearKCactus (k : ℕ) (H : Hypergraph V) : Prop := IsKCactus k H ∧ H.IsLinear
lemma isLinearKCactus_def (k : ℕ) (H : Hypergraph V) :
    IsLinearKCactus k H ↔ IsKCactus k H ∧ H.IsLinear := Iff.rfl
@[grind =] theorem isLinearKCactus_iff {k : ℕ} {H : Hypergraph V} :
    IsLinearKCactus k H ↔ IsKCactus k H ∧ H.IsLinear := Iff.rfl
theorem IsLinearKCactus.isKCactus {k : ℕ} {H : Hypergraph V} (h : IsLinearKCactus k H) :
    IsKCactus k H := h.1
theorem IsLinearKCactus.isLinear {k : ℕ} {H : Hypergraph V} (h : IsLinearKCactus k H) :
    H.IsLinear := h.2

private lemma mapSet_inter {G : Hypergraph V} {H : Hypergraph W} (e : V(G) ≃ V(H))
    {s₁ s₂ : Set V} : mapSet e (s₁ ∩ s₂) = mapSet e s₁ ∩ mapSet e s₂ := by
  ext y; simp only [mem_mapSet_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩; exact ⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩
  · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, h12⟩⟩
    cases e.injective (Subtype.ext h12.symm); exact ⟨x₁, ⟨hx₁, hx₂⟩, rfl⟩

private lemma Iso.isKCactus_mp {k : ℕ} {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂)
    (h₁ : IsKCactus k H₁) : IsKCactus k H₂ := by
  have hV₂ : V(H₂).Finite := by
    have hmap : mapSet φ.toEquiv V(H₁) = V(H₂) := by
      ext y; simp only [mem_mapSet_iff]
      exact ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ (φ.toEquiv x).2,
        fun hy ↦ ⟨φ.toEquiv.symm ⟨y, hy⟩, (φ.toEquiv.symm ⟨y, hy⟩).2,
          congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨y, hy⟩)⟩⟩
    rw [← hmap, finite_mapSet_iff φ.toEquiv Set.Subset.rfl]; exact h₁.finite_vertexSet
  refine ⟨hV₂, φ.isUniform h₁.isUniform, φ.isConnected h₁.isConnected, fun D₁ D₂ hne ↦ ?_⟩
  let C₁ := (Iso.bergeCycleEquiv φ).symm D₁; let C₂ := (Iso.bergeCycleEquiv φ).symm D₂
  have hD₁ : D₁ = Iso.bergeCycleEquiv φ C₁ := ((Iso.bergeCycleEquiv φ).apply_symm_apply D₁).symm
  have hD₂ : D₂ = Iso.bergeCycleEquiv φ C₂ := ((Iso.bergeCycleEquiv φ).apply_symm_apply D₂).symm
  rw [hD₁, hD₂, Iso.bergeCycleEquiv_vertexSet, Iso.bergeCycleEquiv_vertexSet, ← mapSet_inter,
    ncard_mapSet φ.toEquiv (Set.inter_subset_left.trans C₁.vertexSet_subset)]
  exact h₁.ncard_inter_vertexSet_le_one (fun h ↦ hne (by rw [hD₁, hD₂, h]))

theorem Iso.isKCactus_iff {k : ℕ} {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂) :
    IsKCactus k H₁ ↔ IsKCactus k H₂ := ⟨Iso.isKCactus_mp φ, Iso.isKCactus_mp φ.symm⟩

theorem Iso.isLinearKCactus_iff {k : ℕ} {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂) :
    IsLinearKCactus k H₁ ↔ IsLinearKCactus k H₂ := by
  have hlin : H₁.IsLinear ↔ H₂.IsLinear := by
    rw [← three_le_egirth_iff_isLinear, ← three_le_egirth_iff_isLinear, φ.egirth_eq]
  exact and_congr (Iso.isKCactus_iff φ) hlin

/-- Every finite `k`-uniform hypertree is a linear `k`-cactus with `cycleCount H = 0`. -/
theorem IsHypertree.isLinearKCactus_and_cycleCount_eq_zero {k : ℕ} {H : Hypergraph V}
    (hV : V(H).Finite) (hu : H.IsUniform k) (hT : H.IsHypertree) :
    IsLinearKCactus k H ∧ cycleCount H = 0 := by
  have hempty : IsEmpty (BergeCycle H) :=
    isEmpty_bergeCycle_iff_isAcyclic.mpr (Hypergraph.IsHypertree.isAcyclic hT)
  exact ⟨⟨⟨hV, hu, Hypergraph.IsHypertree.isConnected hT, fun C₁ ↦ hempty.elim C₁⟩,
      Hypergraph.IsHypertree.isLinear hT⟩,
    (cycleCount_eq_zero_iff_isAcyclic hV).mpr (Hypergraph.IsHypertree.isAcyclic hT)⟩

theorem IsHypertree.isLinearKCactus {k : ℕ} {H : Hypergraph V}
    (hV : V(H).Finite) (hu : H.IsUniform k) (hT : H.IsHypertree) : IsLinearKCactus k H :=
  (IsHypertree.isLinearKCactus_and_cycleCount_eq_zero hV hu hT).1

end KCacti

section ForbiddenConfigurations

variable {V : Type*} {k : ℕ} {H : Hypergraph V}

/-- In a `k`-cactus `H`, any two distinct hyperedges share at most `2` vertices. -/
theorem IsKCactus.inter_ncard_le_two (hH : IsKCactus k H) {e₁ e₂ : Set V}
    (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H)) (hne : e₁ ≠ e₂) :
    (e₁ ∩ e₂).ncard ≤ 2 := by
  by_contra hgt
  have hfin : (e₁ ∩ e₂).Finite :=
    (hH.isUniform.finite_of_mem he₁).subset Set.inter_subset_left
  obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff hfin).mp (by omega)
  have hdiff_pos : 0 < ((e₁ ∩ e₂) \ {x, y}).ncard := by
    have hsub_xy : ({x, y} : Set V) ⊆ e₁ ∩ e₂ :=
      Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
    have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub_xy hfin
    rw [Set.ncard_pair hxy] at hadd
    omega
  obtain ⟨z, hz, hz_not⟩ := (Set.ncard_pos hfin.sdiff).mp hdiff_pos
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz_not
  let C₁ := BergeCycle.twoCycle he₁ he₂ hx.1 hy.1 hx.2 hy.2 hxy hne
  let C₂ := BergeCycle.twoCycle he₁ he₂ hx.1 hz.1 hx.2 hz.2 (Ne.symm hz_not.1) hne
  have hCne : C₁ ≠ C₂ := BergeCycle.twoCycle_ne_of_ne he₁ he₂ hx.1 hy.1 hz.1 hx.2 hy.2 hz.2
    hxy (Ne.symm hz_not.1) (Ne.symm hz_not.2) hne
  have hle1 := hH.ncard_inter_vertexSet_le_one hCne
  have hsub : e₁ ∩ e₂ ⊆ C₁.vertexSet ∩ C₂.vertexSet := by
    simp only [C₁, C₂, BergeCycle.twoCycle_vertexSet, Set.inter_self]
    exact Set.inter_subset_left.trans Set.subset_union_left
  have hle2 := Set.ncard_le_ncard hsub
    (hH.finite_vertexSet.subset (Set.inter_subset_left.trans C₁.vertexSet_subset))
  omega

/-- In a `k`-cactus `H`, any three pairwise distinct hyperedges share at most `1` vertex. -/
theorem IsKCactus.not_three_edges_inter_two (hH : IsKCactus k H) {e₁ e₂ e₃ : Set V}
    (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H)) (he₃ : e₃ ∈ E(H))
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    (e₁ ∩ e₂ ∩ e₃).ncard ≤ 1 := by
  by_contra hgt
  have hfin : (e₁ ∩ e₂ ∩ e₃).Finite :=
    (hH.isUniform.finite_of_mem he₁).subset
      (Set.inter_subset_left.trans Set.inter_subset_left)
  obtain ⟨u, v, hu, hv, huv⟩ := (Set.one_lt_ncard_iff hfin).mp (by omega)
  let C₁ := BergeCycle.twoCycle he₁ he₂ hu.1.1 hv.1.1 hu.1.2 hv.1.2 huv h12
  let C₂ := BergeCycle.twoCycle he₂ he₃ hu.1.2 hv.1.2 hu.2 hv.2 huv h23
  have hCne : C₁ ≠ C₂ := by
    intro h
    have he₁_mem : e₁ ∈ C₂.edgeSet := by rw [← h]; simp [C₁]
    simp only [C₂, BergeCycle.twoCycle_edgeSet, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he₁_mem
    exact he₁_mem.elim h12 h13
  have hle1 := hH.ncard_inter_vertexSet_le_one hCne
  have hsub : ({u, v} : Set V) ⊆ C₁.vertexSet ∩ C₂.vertexSet := by
    rintro x (rfl | rfl)
    · simp [C₁, C₂, hu.1.2]
    · simp [C₁, C₂, hv.1.2]
  have hle2 := Set.ncard_le_ncard hsub
    (hH.finite_vertexSet.subset (Set.inter_subset_left.trans C₁.vertexSet_subset))
  rw [Set.ncard_pair huv] at hle2
  omega

/-- In a `k`-cactus `H`, any two distinct Berge cycles have disjoint hyperedge sets. -/
theorem IsKCactus.disjoint_edgeSet_of_ne (hH : IsKCactus k H) {C₁ C₂ : BergeCycle H}
    (hne : C₁ ≠ C₂) : Disjoint C₁.edgeSet C₂.edgeSet := by
  rw [Set.disjoint_left]; intro e he₁ he₂
  rcases C₁.exists_eq_ofWalk with ⟨_, w, hw, rfl⟩
  obtain ⟨x, -, y, -, hxy, hxe, hye⟩ := w.exists_mem_vertices_of_mem_edges
    (by rwa [BergeCycle.edgeSet_ofWalk] at he₁)
  have hsub : ({x, y} : Set V) ⊆ (BergeCycle.ofWalk w hw).vertexSet ∩ C₂.vertexSet := by
    rintro z (rfl | rfl)
    · exact ⟨Set.mem_sUnion_of_mem hxe he₁, Set.mem_sUnion_of_mem hxe he₂⟩
    · exact ⟨Set.mem_sUnion_of_mem hye he₁, Set.mem_sUnion_of_mem hye he₂⟩
  have hle1 := hH.ncard_inter_vertexSet_le_one hne
  have hle2 := Set.ncard_le_ncard hsub (hH.finite_vertexSet.subset
    (Set.inter_subset_left.trans (BergeCycle.ofWalk w hw).vertexSet_subset))
  rw [Set.ncard_pair hxy] at hle2; omega

/-- In a `k`-cactus `H`, two Berge cycles are equal iff they have the same `edgeSet`. -/
theorem BergeCycle.ext_edgeSet (hH : IsKCactus k H) {C₁ C₂ : BergeCycle H} :
    C₁ = C₂ ↔ C₁.edgeSet = C₂.edgeSet := by
  refine ⟨congrArg BergeCycle.edgeSet, fun heq ↦ by_contra fun hne ↦ ?_⟩
  have hdisj := hH.disjoint_edgeSet_of_ne hne
  rw [heq, disjoint_self, Set.bot_eq_empty] at hdisj
  have h2 := C₂.two_le_length; rw [BergeCycle.length_def, hdisj, Set.ncard_empty] at h2; omega

theorem IsKCactus.ext_edgeSet (hH : IsKCactus k H) {C₁ C₂ : BergeCycle H} :
    C₁ = C₂ ↔ C₁.edgeSet = C₂.edgeSet := BergeCycle.ext_edgeSet hH

/-- In a `k`-cactus `H`, if `D.edgeSet ⊆ C.edgeSet`, then `D = C`. -/
theorem IsKCactus.eq_of_edgeSet_subset (hH : IsKCactus k H) {C D : BergeCycle H}
    (hsub : D.edgeSet ⊆ C.edgeSet) : D = C := by
  by_contra hne
  have hemp : D.edgeSet = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦
    Set.disjoint_left.mp (hH.disjoint_edgeSet_of_ne hne) he (hsub he)
  have h2 := D.two_le_length; rw [BergeCycle.length_def, hemp, Set.ncard_empty] at h2; omega

private lemma sum_cycle_length_le_size (hH : IsKCactus k H)
    {b : ℕ} (hb : ∀ C : BergeCycle H, b ≤ C.length) : b * cycleCount H ≤ H.size := by
  classical
  have hCfin : (Set.univ : Set (BergeCycle H)).Finite :=
    @Set.finite_univ _ (BergeCycle.finite hH.finite_vertexSet)
  let S := hCfin.toFinset
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hH.finite_vertexSet
  let ef : BergeCycle H → Finset (Set V) := fun C ↦ C.finite_edgeSet.toFinset
  have hdisj : (S : Set (BergeCycle H)).PairwiseDisjoint ef := fun C₁ _ C₂ _ hne ↦
    Finset.disjoint_left.mpr fun _ he₁ he₂ ↦ Set.disjoint_left.mp (hH.disjoint_edgeSet_of_ne hne)
      (C₁.finite_edgeSet.mem_toFinset.mp he₁) (C₂.finite_edgeSet.mem_toFinset.mp he₂)
  have hsub : S.biUnion ef ⊆ hEfin.toFinset := by
    intro e he; obtain ⟨C, -, heC⟩ := Finset.mem_biUnion.mp he
    exact hEfin.mem_toFinset.mpr (C.edgeSet_subset (C.finite_edgeSet.mem_toFinset.mp heC))
  have hcard_C : ∀ C : BergeCycle H, b ≤ (ef C).card := fun C ↦ by
    have hc : (ef C).card = C.length := by
      rw [BergeCycle.length_def, Set.ncard_eq_toFinset_card _ C.finite_edgeSet]
    exact hc ▸ hb C
  have hScard : S.card = cycleCount H := by
    rw [← Set.ncard_eq_toFinset_card _ hCfin, Set.ncard_univ, cycleCount_def]
  calc b * cycleCount H = b * S.card := by rw [hScard]
    _ = ∑ _C ∈ S, b := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ C ∈ S, (ef C).card := Finset.sum_le_sum fun C _ ↦ hcard_C C
    _ = (S.biUnion ef).card := (Finset.card_biUnion hdisj).symm
    _ ≤ hEfin.toFinset.card := Finset.card_le_card hsub
    _ = H.size := by rw [Hypergraph.size_def, Set.ncard_eq_toFinset_card _ hEfin]

/-- Every `k`-cactus `H` satisfies `2 * cycleCount H ≤ H.size`. -/
theorem IsKCactus.two_mul_cycleCount_le_size (hH : IsKCactus k H) :
    2 * cycleCount H ≤ H.size := sum_cycle_length_le_size hH BergeCycle.two_le_length

/-- Every linear `k`-cactus `H` satisfies `3 * cycleCount H ≤ H.size`. -/
theorem IsLinearKCactus.three_mul_cycleCount_le_size (hH : IsLinearKCactus k H) :
    3 * cycleCount H ≤ H.size := by
  refine sum_cycle_length_le_size hH.isKCactus fun C ↦ ?_
  rcases C.exists_eq_ofWalk with ⟨u, w, hw, rfl⟩; rw [BergeCycle.length_ofWalk]
  exact le_egirth.mp (three_le_egirth_iff_isLinear.mpr hH.isLinear) u w hw

end ForbiddenConfigurations

section CycleLinearityAndDegrees

variable {V : Type*} {k : ℕ} {H : Hypergraph V}

/-- If a cycle `C` in a `k`-cactus `H` has length at least `3`, then `C.toHypergraph` is linear. -/
theorem IsKCactus.isLinear_toHypergraph_of_three_le_length (hH : IsKCactus k H)
    {C : BergeCycle H} (h3 : 3 ≤ C.length) : C.toHypergraph.IsLinear := by
  rw [isLinear_def]; intro e₁ he₁ e₂ he₂ hne u hu v hv; by_contra huv
  rw [BergeCycle.toHypergraph_edgeSet] at he₁ he₂
  let D := BergeCycle.twoCycle (C.edgeSet_subset he₁) (C.edgeSet_subset he₂)
    hu.1 hv.1 hu.2 hv.2 huv hne
  have hDC : D = C := hH.eq_of_edgeSet_subset (by
    simp only [D, BergeCycle.twoCycle_edgeSet]
    exact Set.insert_subset he₁ (Set.singleton_subset_iff.mpr he₂))
  have hlen : D.length = 2 := BergeCycle.twoCycle_length _ _ _ _ _ _ _ _
  rw [hDC] at hlen; omega

/-- Deleting any single hyperedge `e₀ ∈ C.edgeSet` from `C.edgeSet` yields a Berge-acyclic
spanning subhypergraph of `H`. -/
theorem IsKCactus.isAcyclic_spanningSub_cycle_diff_singleton (hH : IsKCactus k H)
    (C : BergeCycle H) {e₀ : Set V} (he₀ : e₀ ∈ C.edgeSet) :
    (H.spanningSub (C.edgeSet \ {e₀})).IsAcyclic := by
  intro u w hw
  let D₀ : BergeCycle (H.spanningSub (C.edgeSet \ {e₀})) := BergeCycle.ofWalk w hw
  let D : BergeCycle H := D₀.ofSubhypergraph (H.isSubhypergraph_spanningSub _)
  have hsub : D.edgeSet ⊆ C.edgeSet \ {e₀} := fun e he ↦
    (spanningSub_edgeSet H (C.edgeSet \ {e₀}) ▸ D₀.edgeSet_subset he).1
  exact (hsub (hH.eq_of_edgeSet_subset (hsub.trans Set.sdiff_subset) ▸ he₀)).2 rfl

private lemma mem_walkCycleInc_sub' {G : Hypergraph V} {u v : V} (w : G.Walk u v)
    {x : V} {e : Set V} (h : (x, e) ∈ walkCycleInc w) : x ∈ w.vertices ∧ e ∈ w.edges ∧ x ∈ e := by
  induction w with
  | nil _ => simp at h
  | @cons a b _ e' _ ha hb _ p ih =>
    simp only [walkCycleInc_cons, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hp
    · exact ⟨by simp, by simp, ha⟩
    · exact ⟨by simp [p.start_mem_vertices], by simp, hb⟩
    · obtain ⟨hxv, hee, hxe⟩ := ih hp; exact ⟨by simp [hxv], by simp [hee], hxe⟩

private lemma exists_mem_walkCycleInc_of_mem_vertices' {G : Hypergraph V} {u v : V}
    (w : G.Walk u v) (hlen : 1 ≤ w.length) {x : V} (hx : x ∈ w.vertices) :
    ∃ e, (x, e) ∈ walkCycleInc w := by
  induction w with
  | nil _ => simp at hlen
  | @cons a b _ e' _ _ _ _ p ih =>
    rcases List.mem_cons.mp hx with rfl | hxp
    · exact ⟨e', by simp⟩
    · cases p with
      | nil _ => simp only [Walk.vertices_nil, List.mem_singleton] at hxp; exact ⟨e', by simp [hxp]⟩
      | cons _ _ _ _ _ _ =>
        obtain ⟨e, he⟩ := ih (Nat.succ_pos _) hxp; exact ⟨e, Set.mem_union_right _ he⟩

private def liftWalkEdges {G₁ G₂ : Hypergraph V} (hV : V(G₁) ⊆ V(G₂)) :
    ∀ {a b : V} (w : G₁.Walk a b), (∀ e ∈ w.edges, e ∈ E(G₂)) → G₂.Walk a b
  | _, _, .nil ha, _ => .nil (hV ha)
  | _, _, .cons e _ ha hb hab p, hE =>
    .cons e (hE e List.mem_cons_self) ha hb hab
      (liftWalkEdges hV p fun f hf ↦ hE f (List.mem_cons_of_mem _ hf))

private lemma liftWalkEdges_vertices {G₁ G₂ : Hypergraph V} (hV : V(G₁) ⊆ V(G₂))
    {a b : V} (w : G₁.Walk a b) (hE : ∀ e ∈ w.edges, e ∈ E(G₂)) :
    (liftWalkEdges hV w hE).vertices = w.vertices := by induction w <;> simp [liftWalkEdges, *]

private lemma liftWalkEdges_edges {G₁ G₂ : Hypergraph V} (hV : V(G₁) ⊆ V(G₂))
    {a b : V} (w : G₁.Walk a b) (hE : ∀ e ∈ w.edges, e ∈ E(G₂)) :
    (liftWalkEdges hV w hE).edges = w.edges := by induction w <;> simp [liftWalkEdges, *]

private lemma reach_left_of_mem_edges {G : Hypergraph V} :
    ∀ {a b : V} (w : G.Walk a b) {f : Set V}, f ∈ w.edges → ∀ z ∈ f, G.VertReachable a z
  | _, _, .nil _, _, hf, _, _ => by simp at hf
  | _, _, .cons e he ha hb _ p, _, hf, z, hzf => (List.mem_cons.mp hf).elim
      (fun hfe ↦ VertReachable.of_mem_edgeSet he ha (hfe ▸ hzf))
      fun hfp ↦ (VertReachable.of_mem_edgeSet he ha hb).trans (reach_left_of_mem_edges p hfp z hzf)

private lemma reach_right_of_mem_edges {G : Hypergraph V} {a b : V} (w : G.Walk a b)
    {f : Set V} (hf : f ∈ w.edges) {z : V} (hzf : z ∈ f) : G.VertReachable z b :=
  (reach_left_of_mem_edges w.reverse (by simpa using hf) z hzf).symm

private lemma path_first_edge_inter {G : Hypergraph V} (hA : G.IsAcyclic)
    {v b : V} {e : Set V} (he : e ∈ E(G)) (hv : v ∈ e)
    (q : G.Walk v b) (hed : e ∉ q.edges) {x : V} (hxe : x ∈ e)
    {f : Set V} (hf : f ∈ q.edges) (hxf : x ∈ f) : x = v := by
  by_contra hxv
  let q' := liftWalkEdges (G₁ := G) (G₂ := G.deleteEdge e) (by simp) q
    fun g hg ↦ ⟨q.mem_edgeSet_of_mem_edges hg, fun hge ↦ hed (hge ▸ hg)⟩
  have hqe : q'.edges = q.edges := liftWalkEdges_edges _ _ _
  exact hA.not_vertReachable_deleteEdge_of_mem he hv hxe (Ne.symm hxv)
    (reach_left_of_mem_edges q' (hqe ▸ hf) x hxf)

private lemma singleton_edge_ncard {e : Set V} {x : V} (hxe : x ∈ e) :
    ({f | f ∈ ([e] : List (Set V)) ∧ x ∈ f} : Set (Set V)).ncard = 1 := by
  have h : ({f | f ∈ ([e] : List (Set V)) ∧ x ∈ f} : Set (Set V)) = {e} := by
    ext f
    simp only [List.mem_singleton, Set.mem_ofPred_eq, Set.mem_singleton_iff, and_iff_left_iff_imp]
    exact fun hfe ↦ hfe ▸ hxe
  rw [h, Set.ncard_singleton]

private lemma path_edges_ncard {G : Hypergraph V} (hA : G.IsAcyclic) {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) (hlen : 1 ≤ p.length) (x : V) :
    ((x = a ∨ x = b) → ({e | e ∈ p.edges ∧ x ∈ e} : Set (Set V)).ncard = 1) ∧
    (x ∈ p.vertices → x ≠ a → x ≠ b → ({e | e ∈ p.edges ∧ x ∈ e} : Set (Set V)).ncard = 2) ∧
    (x ∉ p.vertices → (∃ e ∈ p.edges, x ∈ e) →
      ({e | e ∈ p.edges ∧ x ∈ e} : Set (Set V)).ncard = 1) := by
  classical
  induction p with
  | nil _ => simp at hlen
  | @cons u v b e he hu hv huv q ih =>
    obtain ⟨hvt, hed⟩ := hp
    rw [Walk.vertices_cons, List.nodup_cons] at hvt; rw [Walk.edges_cons, List.nodup_cons] at hed
    have hq_path : q.IsPath := ⟨hvt.2, hed.2⟩
    cases q with
    | nil _ =>
      refine ⟨?_, fun hxv hxu hxb ↦ ?_, fun _ hex ↦ ?_⟩
      · rintro (rfl | rfl)
        · exact singleton_edge_ncard hu
        · exact singleton_edge_ncard hv
      · simp only [Walk.vertices_cons, Walk.vertices_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hxv
        exact (hxv.elim hxu hxb).elim
      · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton, exists_eq_left] at hex
        exact singleton_edge_ncard hex
    | @cons _ w _ e₂ he₂ hv₂ hw₂ hvw₂ r =>
      let q' : G.Walk v b := .cons e₂ he₂ hv₂ hw₂ hvw₂ r
      have hq_len : 1 ≤ q'.length := Nat.succ_pos _
      obtain ⟨ih_end, ih_int, ih_out⟩ := ih hq_path hq_len
      change ((x = v ∨ x = b) → ({f | f ∈ q'.edges ∧ x ∈ f} : Set (Set V)).ncard = 1) at ih_end
      change (x ∈ q'.vertices → x ≠ v → x ≠ b →
        ({f | f ∈ q'.edges ∧ x ∈ f} : Set (Set V)).ncard = 2) at ih_int
      change (x ∉ q'.vertices → (∃ f ∈ q'.edges, x ∈ f) →
        ({f | f ∈ q'.edges ∧ x ∈ f} : Set (Set V)).ncard = 1) at ih_out
      have hed₁ : e ∉ q'.edges := hed.1
      have hvb : v ≠ b := fun h ↦ by
        subst h; exact (List.nodup_cons.mp hq_path.1).1 r.end_mem_vertices
      have hfin_q : ({f | f ∈ q'.edges ∧ x ∈ f} : Set (Set V)).Finite :=
        q'.edges.finite_toSet.subset fun _ h ↦ h.1
      have hnotMem_e : e ∉ ({f | f ∈ q'.edges ∧ x ∈ f} : Set (Set V)) := fun hm ↦ hed₁ hm.1
      have hsplit_in : x ∈ e →
          ({f | f ∈ e :: q'.edges ∧ x ∈ f} : Set (Set V)) =
            insert e {f | f ∈ q'.edges ∧ x ∈ f} := fun hxe ↦ by
        ext f; simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_insert_iff]
        exact ⟨fun ⟨hf, hxf⟩ ↦ hf.elim Or.inl (fun hfq ↦ Or.inr ⟨hfq, hxf⟩),
          fun hf ↦ hf.elim (fun hfe ↦ ⟨Or.inl hfe, hfe ▸ hxe⟩) (fun ⟨hfq, hxf⟩ ↦ ⟨Or.inr hfq, hxf⟩)⟩
      have hsplit_out : x ∉ e →
          ({f | f ∈ e :: q'.edges ∧ x ∈ f} : Set (Set V)) =
            {f | f ∈ q'.edges ∧ x ∈ f} := fun hxe ↦ by
        ext f; simp only [List.mem_cons, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hf, hxf⟩ ↦ ⟨hf.resolve_left fun hfe ↦ hxe (hfe ▸ hxf), hxf⟩,
          fun ⟨hfq, hxf⟩ ↦ ⟨Or.inr hfq, hxf⟩⟩
      have hempty_q : x ∈ e → x ≠ v → ({f | f ∈ q'.edges ∧ x ∈ f} : Set (Set V)) = ∅ :=
        fun hxe hxv ↦ Set.eq_empty_iff_forall_notMem.mpr fun f ⟨hfq, hxf⟩ ↦
          hxv (path_first_edge_inter hA he hv q' hed₁ hxe hfq hxf)
      refine ⟨?_, ?_, ?_⟩
      · rintro (rfl | rfl)
        · change ({f | f ∈ e :: q'.edges ∧ x ∈ f} : Set (Set V)).ncard = 1
          rw [hsplit_in hu, hempty_q hu huv]; simp
        · have hbe : x ∉ e := fun hxe ↦ by
            obtain ⟨f, hf⟩ :=
              exists_mem_walkCycleInc_of_mem_vertices' q' hq_len q'.end_mem_vertices
            exact hvb (path_first_edge_inter hA he hv q' hed₁ hxe
              (mem_walkCycleInc_sub' q' hf).2.1 (mem_walkCycleInc_sub' q' hf).2.2).symm
          change ({f | f ∈ e :: q'.edges ∧ x ∈ f} : Set (Set V)).ncard = 1
          rw [hsplit_out hbe]; exact ih_end (Or.inr rfl)
      · intro hxv_mem hxu hxb
        have hxvq : x ∈ q'.vertices := (List.mem_cons.mp hxv_mem).resolve_left hxu
        change ({f | f ∈ e :: q'.edges ∧ x ∈ f} : Set (Set V)).ncard = 2
        by_cases hxv : x = v
        · subst hxv
          rw [hsplit_in hv, Set.ncard_insert_of_notMem hnotMem_e hfin_q, ih_end (Or.inl rfl)]
        · have hxe : x ∉ e := fun hxe_in ↦ by
            obtain ⟨f, hf⟩ := exists_mem_walkCycleInc_of_mem_vertices' q' hq_len hxvq
            exact hxv (path_first_edge_inter hA he hv q' hed₁ hxe_in
              (mem_walkCycleInc_sub' q' hf).2.1 (mem_walkCycleInc_sub' q' hf).2.2)
          rw [hsplit_out hxe]; exact ih_int hxvq hxv hxb
      · intro hx_not_v hex
        have hx_not_vq : x ∉ q'.vertices := fun h ↦ hx_not_v (List.mem_cons_of_mem _ h)
        have hxv : x ≠ v := fun h ↦ hx_not_vq (h ▸ q'.start_mem_vertices)
        change ({f | f ∈ e :: q'.edges ∧ x ∈ f} : Set (Set V)).ncard = 1
        by_cases hxe : x ∈ e
        · rw [hsplit_in hxe, hempty_q hxe hxv]; simp
        · rw [hsplit_out hxe]; rcases hex with ⟨f, hf, hxf⟩
          exact ih_out hx_not_vq
            ⟨f, (List.mem_cons.mp hf).resolve_left (fun hfe ↦ hxe (hfe ▸ hxf)), hxf⟩

private lemma cycle_first_edge_inter (hH : IsKCactus k H) {u v : V} {e₀ : Set V}
    (he₀ : e₀ ∈ E(H)) (hu₀ : u ∈ e₀) (hv₀ : v ∈ e₀) (huv₀ : u ≠ v) (p : H.Walk v u)
    (hw : (Walk.cons e₀ he₀ hu₀ hv₀ huv₀ p).IsCycle)
    {z : V} (hze₀ : z ∈ e₀) {f : Set V} (hf : f ∈ p.edges) (hzf : z ∈ f) : z = u ∨ z = v := by
  let C := BergeCycle.ofWalk (Walk.cons e₀ he₀ hu₀ hv₀ huv₀ p) hw
  have hnd_e := hw.2.2; rw [Walk.edges_cons, List.nodup_cons] at hnd_e
  cases p with
  | nil _ => have h2 := hw.1; simp at h2
  | @cons _ w₁ _ e₁ he₁ hv₁ hw₁ hvw₁ q₁ =>
    cases q₁ with
    | nil _ =>
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at hf; subst hf
      have he01 : e₀ ≠ f := fun h ↦ hnd_e.1 (by simp [h])
      have hle2 := hH.inter_ncard_le_two he₀ he₁ he01
      have hfin01 : (e₀ ∩ f).Finite := (hH.isUniform.finite_of_mem he₀).subset Set.inter_subset_left
      have huv_sub : ({u, v} : Set V) ⊆ e₀ ∩ f := by
        rintro y (rfl | rfl) <;> exact ⟨‹_›, ‹_›⟩
      have heq01 : ({u, v} : Set V) = e₀ ∩ f :=
        Set.eq_of_subset_of_ncard_le huv_sub (hle2.trans_eq (Set.ncard_pair huv₀).symm) hfin01
      simpa using (heq01.symm ▸ ⟨hze₀, hzf⟩ : z ∈ ({u, v} : Set V))
    | cons e₂ he₂ hw₂ hw₃ h23 r₁ =>
      let q₁ : H.Walk w₁ u := .cons e₂ he₂ hw₂ hw₃ h23 r₁
      have hlen3 : 3 ≤ C.length := by rw [BergeCycle.length_ofWalk]; simp
      have hlinC := hH.isLinear_toHypergraph_of_three_le_length hlen3
      rcases List.mem_cons.mp hf with rfl | hfq₁
      · right
        have he₀_C : f ≠ e₀ := fun h ↦ hnd_e.1 (by simp [h])
        have he₀_mem : e₀ ∈ E(C.toHypergraph) := by
          rw [BergeCycle.toHypergraph_edgeSet, BergeCycle.edgeSet_ofWalk]; simp
        have hf_mem : f ∈ E(C.toHypergraph) := by
          rw [BergeCycle.toHypergraph_edgeSet, BergeCycle.edgeSet_ofWalk]; simp
        exact hlinC.inter_subsingleton he₀_mem hf_mem he₀_C.symm ⟨hze₀, hzf⟩ ⟨hv₀, hv₁⟩
      · left; by_contra hzu
        have he₁_C : e₁ ∈ C.edgeSet := by rw [BergeCycle.edgeSet_ofWalk]; simp
        let G₁ := H.spanningSub (C.edgeSet \ {e₁})
        have hA₁ : G₁.IsAcyclic := hH.isAcyclic_spanningSub_cycle_diff_singleton C he₁_C
        have he₀_G₁ : e₀ ∈ E(G₁) := ⟨⟨by rw [BergeCycle.edgeSet_ofWalk]; simp,
          fun h ↦ hnd_e.1 (Set.mem_singleton_iff.mp h ▸ List.mem_cons_self)⟩, he₀⟩
        let q₁' := liftWalkEdges (G₁ := H) (G₂ := G₁.deleteEdge e₀) (by simp [G₁]) q₁ fun g hg ↦ by
          have hgC : g ∈ C.edgeSet := by
            rw [BergeCycle.edgeSet_ofWalk]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg)
          exact ⟨⟨⟨hgC, fun h ↦ (List.nodup_cons.mp hnd_e.2).1 (h ▸ hg)⟩,
            q₁.mem_edgeSet_of_mem_edges hg⟩, fun h ↦ hnd_e.1 (List.mem_cons_of_mem _ (h ▸ hg))⟩
        have hq₁'e : q₁'.edges = q₁.edges := liftWalkEdges_edges _ _ _
        exact hA₁.not_vertReachable_deleteEdge_of_mem he₀_G₁ hze₀ hu₀ hzu
          (reach_right_of_mem_edges q₁' (hq₁'e.symm ▸ hfq₁) hzf)

private lemma cycle_tail_edges_ncard (hH : IsKCactus k H) {u v : V} {e₀ : Set V}
    (he₀ : e₀ ∈ E(H)) (hu₀ : u ∈ e₀) (hv₀ : v ∈ e₀) (huv₀ : u ≠ v) (p : H.Walk v u)
    (hw : (Walk.cons e₀ he₀ hu₀ hv₀ huv₀ p).IsCycle) (x : V) :
    ((x = v ∨ x = u) → ({e | e ∈ p.edges ∧ x ∈ e} : Set (Set V)).ncard = 1) ∧
    (x ∈ p.vertices → x ≠ v → x ≠ u → ({e | e ∈ p.edges ∧ x ∈ e} : Set (Set V)).ncard = 2) ∧
    (x ∉ p.vertices → (∃ e ∈ p.edges, x ∈ e) →
      ({e | e ∈ p.edges ∧ x ∈ e} : Set (Set V)).ncard = 1) := by
  let C := BergeCycle.ofWalk (Walk.cons e₀ he₀ hu₀ hv₀ huv₀ p) hw
  have he₀_C : e₀ ∈ C.edgeSet := by rw [BergeCycle.edgeSet_ofWalk]; simp
  have hnd_e := hw.2.2; rw [Walk.edges_cons, List.nodup_cons] at hnd_e
  have hp_path : p.IsPath := ⟨by simpa using hw.2.1, hnd_e.2⟩
  have hp_len : 1 ≤ p.length := by have := hw.1; simp at this; omega
  let G₀ := H.spanningSub (C.edgeSet \ {e₀})
  have hA₀ : G₀.IsAcyclic := hH.isAcyclic_spanningSub_cycle_diff_singleton C he₀_C
  let p₀ := liftWalkEdges (G₁ := H) (G₂ := G₀) (by simp [G₀]) p fun f hf ↦
    ⟨⟨by rw [BergeCycle.edgeSet_ofWalk]; exact List.mem_cons_of_mem _ hf,
      fun hfe ↦ hnd_e.1 (hfe ▸ hf)⟩, p.mem_edgeSet_of_mem_edges hf⟩
  have hp₀_v : p₀.vertices = p.vertices := liftWalkEdges_vertices _ _ _
  have hp₀_e : p₀.edges = p.edges := liftWalkEdges_edges _ _ _
  have hp₀_path : p₀.IsPath := by rw [Walk.isPath_iff, hp₀_v, hp₀_e]; exact hp_path
  have hp₀_len : 1 ≤ p₀.length := by rw [← p₀.length_edges, hp₀_e, p.length_edges]; exact hp_len
  obtain ⟨hend, hint, hout⟩ := path_edges_ncard hA₀ p₀ hp₀_path hp₀_len x
  rw [hp₀_e] at hend; rw [hp₀_v, hp₀_e] at hint hout; exact ⟨hend, hint, hout⟩

private lemma cycle_incEdges_in {u v x : V} {e₀ : Set V} (he₀ : e₀ ∈ E(H))
    (hu₀ : u ∈ e₀) (hv₀ : v ∈ e₀) (huv₀ : u ≠ v) (p : H.Walk v u)
    (hw : (Walk.cons e₀ he₀ hu₀ hv₀ huv₀ p).IsCycle) (hxe₀ : x ∈ e₀) :
    (BergeCycle.ofWalk (Walk.cons e₀ he₀ hu₀ hv₀ huv₀ p) hw).toHypergraph.incEdges x =
      insert e₀ {f | f ∈ p.edges ∧ x ∈ f} := by
  ext f; simp only [mem_incEdges_iff, BergeCycle.toHypergraph_edgeSet, BergeCycle.edgeSet_ofWalk,
    Walk.edges_cons, List.mem_cons, Set.mem_ofPred_eq, Set.mem_insert_iff]
  exact ⟨fun ⟨hf, hxf⟩ ↦ hf.elim Or.inl (fun hfp ↦ Or.inr ⟨hfp, hxf⟩),
    fun hf ↦ hf.elim (fun hfe ↦ ⟨Or.inl hfe, hfe ▸ hxe₀⟩) (fun ⟨hfp, hxf⟩ ↦ ⟨Or.inr hfp, hxf⟩)⟩

private lemma cycle_incEdges_out {u v x : V} {e₀ : Set V} (he₀ : e₀ ∈ E(H))
    (hu₀ : u ∈ e₀) (hv₀ : v ∈ e₀) (huv₀ : u ≠ v) (p : H.Walk v u)
    (hw : (Walk.cons e₀ he₀ hu₀ hv₀ huv₀ p).IsCycle) (hxe₀ : x ∉ e₀) :
    (BergeCycle.ofWalk (Walk.cons e₀ he₀ hu₀ hv₀ huv₀ p) hw).toHypergraph.incEdges x =
      {f | f ∈ p.edges ∧ x ∈ f} := by
  ext f; simp only [mem_incEdges_iff, BergeCycle.toHypergraph_edgeSet,
    BergeCycle.edgeSet_ofWalk, Walk.edges_cons, List.mem_cons, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hf, hxf⟩ ↦ ⟨hf.resolve_left (fun hfe ↦ hxe₀ (hfe ▸ hxf)), hxf⟩,
    fun ⟨hf, hxf⟩ ↦ ⟨Or.inr hf, hxf⟩⟩

/-- Every basic trace vertex `v ∈ C.traceVerts` of a cycle `C` in a `k`-cactus `H` has degree `2`
in `C.toHypergraph`. -/
theorem IsKCactus.degree_toHypergraph_eq_two (hH : IsKCactus k H) {C : BergeCycle H} {x : V}
    (hx : x ∈ C.traceVerts) : C.toHypergraph.degree x = 2 := by
  rcases C.exists_eq_ofWalk with ⟨u, w, hw, rfl⟩
  cases w with
  | nil _ => simp at hw
  | @cons _ v _ e₀ he₀ hu₀ hv₀ huv₀ p =>
    obtain ⟨hend, hint, -⟩ := cycle_tail_edges_ncard hH he₀ hu₀ hv₀ huv₀ p hw x
    have hnd_e := (List.nodup_cons.mp hw.2.2).1
    have hp_len : 1 ≤ p.length := by have := hw.1; simp at this; omega
    have hfin_p : ({f | f ∈ p.edges ∧ x ∈ f} : Set (Set V)).Finite :=
      p.edges.finite_toSet.subset fun _ h ↦ h.1
    have hnotMem_e₀ : e₀ ∉ ({f | f ∈ p.edges ∧ x ∈ f} : Set (Set V)) := fun hm ↦ hnd_e hm.1
    rw [BergeCycle.traceVerts_ofWalk] at hx
    simp only [Walk.vertices_cons, List.mem_cons, Set.mem_ofPred_eq] at hx
    rw [Hypergraph.degree_def]
    by_cases hxu : x = u
    · subst hxu
      rw [cycle_incEdges_in he₀ hu₀ hv₀ huv₀ p hw hu₀,
        Set.ncard_insert_of_notMem hnotMem_e₀ hfin_p, hend (Or.inr rfl)]
    · have hxp : x ∈ p.vertices := hx.resolve_left hxu
      by_cases hxv : x = v
      · subst hxv
        rw [cycle_incEdges_in he₀ hu₀ hv₀ huv₀ p hw hv₀,
          Set.ncard_insert_of_notMem hnotMem_e₀ hfin_p, hend (Or.inl rfl)]
      · have hxe₀ : x ∉ e₀ := fun hxe₀_in ↦ by
          obtain ⟨f, hf⟩ := exists_mem_walkCycleInc_of_mem_vertices' p hp_len hxp
          exact (cycle_first_edge_inter hH he₀ hu₀ hv₀ huv₀ p hw hxe₀_in
            (mem_walkCycleInc_sub' p hf).2.1 (mem_walkCycleInc_sub' p hf).2.2).elim hxu hxv
        rw [cycle_incEdges_out he₀ hu₀ hv₀ huv₀ p hw hxe₀, hint hxp hxv hxu]

/-- Every non-trace vertex `v ∈ C.vertexSet \ C.traceVerts` of a cycle `C` in a `k`-cactus `H` has
degree `1` in `C.toHypergraph`. -/
theorem IsKCactus.degree_toHypergraph_eq_one (hH : IsKCactus k H) {C : BergeCycle H} {x : V}
    (hx : x ∈ C.vertexSet \ C.traceVerts) : C.toHypergraph.degree x = 1 := by
  rcases C.exists_eq_ofWalk with ⟨u, w, hw, rfl⟩
  cases w with
  | nil _ => simp at hw
  | @cons _ v _ e₀ he₀ hu₀ hv₀ huv₀ p =>
    obtain ⟨-, -, hout⟩ := cycle_tail_edges_ncard hH he₀ hu₀ hv₀ huv₀ p hw x
    obtain ⟨hxV, hx_not_tr⟩ := hx
    rw [BergeCycle.traceVerts_ofWalk] at hx_not_tr
    simp only [Walk.vertices_cons, List.mem_cons, Set.mem_ofPred_eq, not_or] at hx_not_tr
    have hxv : x ≠ v := fun h ↦ hx_not_tr.2 (h ▸ p.start_mem_vertices)
    rw [Hypergraph.degree_def]
    by_cases hxe₀ : x ∈ e₀
    · have hinc_eq :
          (BergeCycle.ofWalk (Walk.cons e₀ he₀ hu₀ hv₀ huv₀ p) hw).toHypergraph.incEdges x =
            {e₀} := by
        rw [cycle_incEdges_in he₀ hu₀ hv₀ huv₀ p hw hxe₀]; ext f; simp only [Set.mem_insert_iff,
          Set.mem_ofPred_eq, Set.mem_singleton_iff, or_iff_left_iff_imp]
        exact fun ⟨hfp, hxf⟩ ↦ ((cycle_first_edge_inter hH he₀ hu₀ hv₀ huv₀ p hw hxe₀
          hfp hxf).elim hx_not_tr.1 hxv).elim
      rw [hinc_eq, Set.ncard_singleton]
    · obtain ⟨f₀, hf₀C, hxf₀⟩ := BergeCycle.mem_vertexSet_iff.mp hxV
      rw [BergeCycle.edgeSet_ofWalk] at hf₀C
      rw [cycle_incEdges_out he₀ hu₀ hv₀ huv₀ p hw hxe₀,
        hout hx_not_tr.2 ⟨f₀, (List.mem_cons.mp hf₀C).resolve_left fun h ↦ hxe₀ (h ▸ hxf₀), hxf₀⟩]

end CycleLinearityAndDegrees

end Papers.arxiv_2605_14882
