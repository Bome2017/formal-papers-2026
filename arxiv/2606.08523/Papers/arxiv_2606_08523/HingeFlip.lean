module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riley Brown, Istvan Miklos,
   "Fixed-Parameter Tractability of $t$-Uniform Hypergraphicality", arXiv:2606.08523 (v1),
   https://arxiv.org/abs/2606.08523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08523.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Hinge-Flips and Degree Balancing on Vertex Subsets

This module formalizes hinge-flip operations, balancing hinge-flips, link-neighborhood
partitions, and subset degree balancing on `TauCeti.UniformHypergraph t V` under standard Lean
axioms:

1. **Hinge-flips and vertex-swap characterization**: defines `IsHingeFlip H e e' H'`, proves
   `one_le_of_isHingeFlip` and the `t - 1` intersection equivalence
   `isHingeFlip_iff_card_inter_eq_sub_one`, establishes the two-vertex swap characterization
   `isHingeFlip_iff_exists_swap`, constructs `hingeFlipOfSwap`, and derives exact degree-change
   and degree-sum formulas.
2. **Balancing hinge-flips and link-neighborhood partition**: defines
   `IsBalancingHingeFlipFromTo` and `IsBalancingHingeFlip`, defines `linkNeighborhood` and the
   three-way partition `hingePart1`, `hingePart2`, `hingePart3`, proves
   `card_hingePart1_add_card_hingePart2_le_degree` and `sub_degree_le_card_hingePart3`, and
   proves `exists_hingeFlip_of_degree_lt` and `exists_balancing_hingeFlip`.
3. **Subset degree balancing and regular specialization**: defines `IsAlmostRegularOn`,
   `avgDeg`, and `balancePotential`, proves the floor/ceiling characterization
   `isAlmostRegularOn_iff_mem_floor_ceil`, proves the strict potential-drop step
   `exists_balancing_hingeFlip_potential_lt`, and deduces `exists_balanced_subset`,
   `exists_balanced_subset_sdiff_univ`, `degree_eq_of_isAlmostRegularOn_of_sum_eq_card_mul`, and
   `exists_regular_on_subset_of_sum_eq_card_mul`.

## Main declarations

- `Papers.arxiv_2606_08523.IsHingeFlip`, `hingeFlipOfSwap`
- `Papers.arxiv_2606_08523.IsBalancingHingeFlipFromTo`, `IsBalancingHingeFlip`
- `Papers.arxiv_2606_08523.linkNeighborhood`, `hingePart1`, `hingePart2`, `hingePart3`
- `Papers.arxiv_2606_08523.exists_balancing_hingeFlip`
- `Papers.arxiv_2606_08523.IsAlmostRegularOn`, `avgDeg`, `balancePotential`
- `Papers.arxiv_2606_08523.exists_balanced_subset`,
  `exists_regular_on_subset_of_sum_eq_card_mul`

## Source correspondence

- `sn-article.tex` (`arXiv:2606.08523v1`, Section 2,
  lines 275–365):
  - Definition 5 & swap observation (`sn-article.tex:275–282`): `IsHingeFlip`,
    `isHingeFlip_iff_card_inter_eq_sub_one`, `isHingeFlip_iff_exists_swap`, `hingeFlipOfSwap`.
  - Definition 6 (`sn-article.tex:284–286`): `IsBalancingHingeFlipFromTo`,
    `IsBalancingHingeFlip`.
  - Lemma 1 (`sn-article.tex:290–322`): `linkNeighborhood`, `hingePart1`, `hingePart2`,
    `hingePart3`, `card_hingePart1_add_card_hingePart2_le_degree`,
    `sub_degree_le_card_hingePart3`, `exists_balancing_hingeFlip`.
  - Lemma 2 (`\label{lem:balance_subset}`, `sn-article.tex:327–365` & `484`):
    `IsAlmostRegularOn`, `avgDeg`, `isAlmostRegularOn_iff_mem_floor_ceil`, `balancePotential`,
    `exists_balancing_hingeFlip_potential_lt`, `exists_balanced_subset`,
    `exists_balanced_subset_sdiff_univ`, `degree_eq_of_isAlmostRegularOn_of_sum_eq_card_mul`,
    `exists_regular_on_subset_of_sum_eq_card_mul`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_08523

open Finset

/-! ### Hinge-flips and vertex-replacement characterization -/

/-- A hinge-flip on a `t`-uniform hypergraph `H` removes an existing hyperedge `e ∈ H.edges` and
inserts a non-edge `e' ∉ H.edges` of size `t` sharing `t - 1` vertices with `e` (expressed via
`#(e ∩ e') + 1 = t` so `t = 0` introduces no truncated-subtraction artifacts). -/
def IsHingeFlip {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (e e' : Finset V)
    (H' : TauCeti.UniformHypergraph t V) : Prop :=
  e ∈ H.edges ∧ e' ∉ H.edges ∧ #e' = t ∧ #(e ∩ e') + 1 = t ∧
    H'.edges = insert e' (H.edges.erase e)

/-- Definitional unfolding of `IsHingeFlip`. -/
theorem isHingeFlip_def {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (e e' : Finset V)
    (H' : TauCeti.UniformHypergraph t V) :
    IsHingeFlip H e e' H' =
      (e ∈ H.edges ∧ e' ∉ H.edges ∧ #e' = t ∧ #(e ∩ e') + 1 = t ∧
        H'.edges = insert e' (H.edges.erase e)) := by rfl

@[simp, grind =]
theorem isHingeFlip_iff {t : ℕ} {V : Type*} [DecidableEq V]
    {H H' : TauCeti.UniformHypergraph t V} {e e' : Finset V} :
    IsHingeFlip H e e' H' ↔
      e ∈ H.edges ∧ e' ∉ H.edges ∧ #e' = t ∧ #(e ∩ e') + 1 = t ∧
        H'.edges = insert e' (H.edges.erase e) := by rfl

private lemma one_le_of_mem_notMem_card {t : ℕ} {V : Type*}
    {H : TauCeti.UniformHypergraph t V} {e e' : Finset V}
    (he : e ∈ H.edges) (he' : e' ∉ H.edges) (hcard : #e' = t) : 1 ≤ t := by
  by_contra hlt
  have ht0 : t = 0 := by omega
  have he0 : e = ∅ := card_eq_zero.mp ((H.edge_card e he).trans ht0)
  have he'0 : e' = ∅ := card_eq_zero.mp (hcard.trans ht0)
  exact he' (he'0.trans he0.symm ▸ he)

/-- Any hinge-flip witnesses uniformity `1 ≤ t`. -/
theorem one_le_of_isHingeFlip {t : ℕ} {V : Type*} [DecidableEq V]
    {H H' : TauCeti.UniformHypergraph t V} {e e' : Finset V}
    (h : IsHingeFlip H e e' H') : 1 ≤ t := by
  rcases isHingeFlip_iff.mp h with ⟨_, _, _, hinter, _⟩
  omega

/-- Equivalence between `#(e ∩ e') + 1 = t` and `#(e ∩ e') = t - 1` inside `IsHingeFlip`, since
having both `e ∈ H.edges` and a `t`-element non-edge `e' ∉ H.edges` already forces `1 ≤ t`. -/
theorem isHingeFlip_iff_card_inter_eq_sub_one {t : ℕ} {V : Type*} [DecidableEq V]
    {H H' : TauCeti.UniformHypergraph t V} {e e' : Finset V} :
    IsHingeFlip H e e' H' ↔
      e ∈ H.edges ∧ e' ∉ H.edges ∧ #e' = t ∧ #(e ∩ e') = t - 1 ∧
        H'.edges = insert e' (H.edges.erase e) := by
  rw [isHingeFlip_iff]
  refine ⟨fun ⟨he, he', hc, hi, hH'⟩ ↦ ⟨he, he', hc, by omega, hH'⟩, ?_⟩
  rintro ⟨he, he', hc, hi, hH'⟩
  have ht : 1 ≤ t := one_le_of_mem_notMem_card he he' hc
  exact ⟨he, he', hc, by omega, hH'⟩

private lemma inter_insert_erase_eq {V : Type*} [DecidableEq V]
    {e : Finset V} {u v : V} (hv : v ∉ e) :
    e ∩ insert v (e.erase u) = e.erase u := by
  ext x
  simp only [mem_inter, mem_insert, mem_erase]
  refine ⟨fun ⟨hxe, hxv⟩ ↦ ?_, fun ⟨hne, hxe⟩ ↦ ⟨hxe, Or.inr ⟨hne, hxe⟩⟩⟩
  rcases hxv with rfl | ⟨hne, _⟩
  · exact absurd hxe hv
  · exact ⟨hne, hxe⟩

private lemma sdiff_insert_erase_left {V : Type*} [DecidableEq V]
    {e : Finset V} {u v : V} (hu : u ∈ e) (hv : v ∉ e) :
    e \ insert v (e.erase u) = {u} := by
  ext x
  simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
  refine ⟨fun ⟨hxe, hnot⟩ ↦ ?_, ?_⟩
  · by_contra hxu
    exact hnot (Or.inr ⟨hxu, hxe⟩)
  · rintro rfl
    refine ⟨hu, ?_⟩
    rintro (rfl | ⟨hne, _⟩)
    · exact hv hu
    · exact hne rfl

private lemma sdiff_insert_erase_right {V : Type*} [DecidableEq V]
    {e : Finset V} {u v : V} (hv : v ∉ e) :
    insert v (e.erase u) \ e = {v} := by
  ext x
  simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
  refine ⟨fun ⟨hx, hnot⟩ ↦ ?_, ?_⟩
  · rcases hx with rfl | ⟨_, hxe⟩
    · rfl
    · exact absurd hxe hnot
  · rintro rfl
    exact ⟨Or.inl rfl, hv⟩

/-- Two-vertex replacement characterization of `IsHingeFlip`: a hinge-flip removes one vertex
`u ∈ e` and inserts a distinct vertex `v ∉ e` such that `insert v (e.erase u) ∉ H.edges`. -/
theorem isHingeFlip_iff_exists_swap {t : ℕ} {V : Type*} [DecidableEq V]
    {H H' : TauCeti.UniformHypergraph t V} {e e' : Finset V} :
    IsHingeFlip H e e' H' ↔
      ∃ u v : V, u ≠ v ∧ u ∈ e ∧ v ∉ e ∧ e ∈ H.edges ∧
        insert v (e.erase u) ∉ H.edges ∧ e' = insert v (e.erase u) ∧
        H'.edges = insert e' (H.edges.erase e) := by
  rw [isHingeFlip_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨he, he', hce', hinter, hH'⟩
    have hce : #e = t := H.edge_card e he
    have hsdiff1 : #(e \ e') = 1 := by
      have h := card_sdiff_add_card_inter e e'
      omega
    have hsdiff2 : #(e' \ e) = 1 := by
      have h := card_sdiff_add_card_inter e' e
      rw [inter_comm] at h
      omega
    rcases card_eq_one.mp hsdiff1 with ⟨u, hu_eq⟩
    rcases card_eq_one.mp hsdiff2 with ⟨v, hv_eq⟩
    have hu_mem : u ∈ e \ e' := by simp [hu_eq]
    have hv_mem : v ∈ e' \ e := by simp [hv_eq]
    rcases mem_sdiff.mp hu_mem with ⟨hue, hune'⟩
    rcases mem_sdiff.mp hv_mem with ⟨hve', hvne⟩
    have huv : u ≠ v := fun h ↦ hvne (h ▸ hue)
    have herase : e.erase u = e ∩ e' := by
      ext x
      simp only [mem_erase, mem_inter]
      refine ⟨fun ⟨hne, hxe⟩ ↦ ⟨hxe, ?_⟩, fun ⟨hxe, hxe'⟩ ↦ ⟨fun h ↦ hune' (h ▸ hxe'), hxe⟩⟩
      by_contra hxe'
      have hx_sdiff : x ∈ e \ e' := mem_sdiff.mpr ⟨hxe, hxe'⟩
      rw [hu_eq, mem_singleton] at hx_sdiff
      exact hne hx_sdiff
    have he'_eq : e' = insert v (e.erase u) := by
      ext x
      rw [herase]
      simp only [mem_insert, mem_inter]
      refine ⟨fun hxe' ↦ ?_, ?_⟩
      · by_cases hxe : x ∈ e
        · exact Or.inr ⟨hxe, hxe'⟩
        · have hx_sdiff : x ∈ e' \ e := mem_sdiff.mpr ⟨hxe', hxe⟩
          rw [hv_eq, mem_singleton] at hx_sdiff
          exact Or.inl hx_sdiff
      · rintro (rfl | ⟨_, hxe'⟩)
        · exact hve'
        · exact hxe'
    exact ⟨u, v, huv, hue, hvne, he, he'_eq ▸ he', he'_eq, hH'⟩
  · rintro ⟨u, v, _, hue, hvne, he, hnot, rfl, hH'⟩
    have hce : #e = t := H.edge_card e he
    have hv_not_erase : v ∉ e.erase u := fun hv_er ↦ hvne (mem_of_mem_erase hv_er)
    have herase_card : #(e.erase u) + 1 = t := by
      rw [card_erase_add_one hue, hce]
    have hcard_new : #(insert v (e.erase u)) = t := by
      rw [card_insert_of_notMem hv_not_erase, herase_card]
    have hinter_new : #(e ∩ insert v (e.erase u)) + 1 = t := by
      rw [inter_insert_erase_eq hvne, herase_card]
    exact ⟨he, hnot, hcard_new, hinter_new, hH'⟩

/-- Constructs the `t`-uniform hypergraph obtained from `H` by replacing `e ∈ H.edges` with
`insert v (e.erase u)` for `u ∈ e` and `v ∉ e`. -/
def hingeFlipOfSwap {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (e : Finset V) (u v : V)
    (he : e ∈ H.edges) (hu : u ∈ e) (hv : v ∉ e) :
    TauCeti.UniformHypergraph t V where
  edges := insert (insert v (e.erase u)) (H.edges.erase e)
  edge_card f hf := by
    rcases mem_insert.mp hf with rfl | hf_er
    · have hv_er : v ∉ e.erase u := fun h ↦ hv (mem_of_mem_erase h)
      rw [card_insert_of_notMem hv_er, card_erase_add_one hu, H.edge_card e he]
    · exact H.edge_card f (mem_of_mem_erase hf_er)

/-- Definitional unfolding of `hingeFlipOfSwap`. -/
theorem hingeFlipOfSwap_def {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (e : Finset V) (u v : V)
    (he : e ∈ H.edges) (hu : u ∈ e) (hv : v ∉ e) :
    hingeFlipOfSwap H e u v he hu hv =
      ⟨insert (insert v (e.erase u)) (H.edges.erase e), fun f hf ↦ by
        rcases mem_insert.mp hf with rfl | hf_er
        · have hv_er : v ∉ e.erase u := fun h ↦ hv (mem_of_mem_erase h)
          rw [card_insert_of_notMem hv_er, card_erase_add_one hu, H.edge_card e he]
        · exact H.edge_card f (mem_of_mem_erase hf_er)⟩ := by rfl

@[simp, grind =]
theorem edges_hingeFlipOfSwap {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (e : Finset V) (u v : V)
    (he : e ∈ H.edges) (hu : u ∈ e) (hv : v ∉ e) :
    (hingeFlipOfSwap H e u v he hu hv).edges =
      insert (insert v (e.erase u)) (H.edges.erase e) := by rfl

/-- When `insert v (e.erase u) ∉ H.edges`, `hingeFlipOfSwap H e u v he hu hv` is a valid
hinge-flip from `H`. -/
theorem isHingeFlip_hingeFlipOfSwap {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) {e : Finset V} {u v : V}
    (he : e ∈ H.edges) (hu : u ∈ e) (hv : v ∉ e)
    (hnot : insert v (e.erase u) ∉ H.edges) :
    IsHingeFlip H e (insert v (e.erase u)) (hingeFlipOfSwap H e u v he hu hv) := by
  rw [isHingeFlip_iff_exists_swap]
  exact ⟨u, v, fun h ↦ hv (h ▸ hu), hu, hv, he, hnot, rfl, rfl⟩

private lemma sdiff_eq_singleton_of_isHingeFlip {t : ℕ} {V : Type*} [DecidableEq V]
    {H H' : TauCeti.UniformHypergraph t V} {e e' : Finset V} {u v : V}
    (h : IsHingeFlip H e e' H') (hu : u ∈ e \ e') (hv : v ∈ e' \ e) :
    e \ e' = {u} ∧ e' \ e = {v} := by
  rcases isHingeFlip_iff.mp h with ⟨he, _, hce', hinter, _⟩
  have hce : #e = t := H.edge_card e he
  have hc1 : #(e \ e') = 1 := by
    have hs := card_sdiff_add_card_inter e e'
    omega
  have hc2 : #(e' \ e) = 1 := by
    have hs := card_sdiff_add_card_inter e' e
    rw [inter_comm] at hs
    omega
  rcases card_eq_one.mp hc1 with ⟨u', hu'⟩
  rcases card_eq_one.mp hc2 with ⟨v', hv'⟩
  rw [hu', mem_singleton] at hu
  rw [hv', mem_singleton] at hv
  subst hu hv
  exact ⟨hu', hv'⟩

/-- In any hinge-flip `IsHingeFlip H e e' H'` with `u ∈ e \ e'`, `H` has degree `1 ≤ H.degree u`. -/
theorem one_le_degree_of_isHingeFlip {t : ℕ} {V : Type*} [DecidableEq V]
    {H H' : TauCeti.UniformHypergraph t V} {e e' : Finset V} {u : V}
    (h : IsHingeFlip H e e' H') (hu : u ∈ e \ e') :
    1 ≤ H.degree u := by
  rcases isHingeFlip_iff.mp h with ⟨he, _⟩
  rw [TauCeti.UniformHypergraph.degree_def]
  exact Nat.succ_le_of_lt (card_pos.mpr ⟨e,
    TauCeti.UniformHypergraph.mem_incEdges_iff.mpr ⟨he, (mem_sdiff.mp hu).1⟩⟩)

/-- A hinge-flip removing `u ∈ e \ e'` decreases the degree of `u` by `1`. -/
theorem degree_removed_of_isHingeFlip {t : ℕ} {V : Type*} [DecidableEq V]
    {H H' : TauCeti.UniformHypergraph t V} {e e' : Finset V} {u : V}
    (h : IsHingeFlip H e e' H') (hu : u ∈ e \ e') :
    H'.degree u = H.degree u - 1 := by
  rcases isHingeFlip_iff.mp h with ⟨he, _, _, _, hH'⟩
  rcases mem_sdiff.mp hu with ⟨hue, hune'⟩
  have hinc : H'.incEdges u = (H.incEdges u).erase e := by
    ext f
    simp only [TauCeti.UniformHypergraph.mem_incEdges_iff, hH', mem_insert, mem_erase]
    refine ⟨?_, fun ⟨hne, hfH, huf⟩ ↦ ⟨Or.inr ⟨hne, hfH⟩, huf⟩⟩
    rintro ⟨rfl | ⟨hne, hfH⟩, huf⟩
    · exact absurd huf hune'
    · exact ⟨hne, hfH, huf⟩
  have he_inc : e ∈ H.incEdges u :=
    TauCeti.UniformHypergraph.mem_incEdges_iff.mpr ⟨he, hue⟩
  rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.degree_def, hinc]
  have hcard := card_erase_add_one he_inc
  omega

/-- A hinge-flip inserting `v ∈ e' \ e` increases the degree of `v` by `1`. -/
theorem degree_added_of_isHingeFlip {t : ℕ} {V : Type*} [DecidableEq V]
    {H H' : TauCeti.UniformHypergraph t V} {e e' : Finset V} {v : V}
    (h : IsHingeFlip H e e' H') (hv : v ∈ e' \ e) :
    H'.degree v = H.degree v + 1 := by
  rcases isHingeFlip_iff.mp h with ⟨_, he', _, _, hH'⟩
  rcases mem_sdiff.mp hv with ⟨hve', hvne⟩
  have hinc : H'.incEdges v = insert e' (H.incEdges v) := by
    ext f
    simp only [TauCeti.UniformHypergraph.mem_incEdges_iff, hH', mem_insert, mem_erase]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | ⟨_, hfH⟩, hvf⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hfH, hvf⟩
    · rintro (rfl | ⟨hfH, hvf⟩)
      · exact ⟨Or.inl rfl, hve'⟩
      · exact ⟨Or.inr ⟨fun hfe ↦ hvne (hfe ▸ hvf), hfH⟩, hvf⟩
  have he'_not_inc : e' ∉ H.incEdges v := fun hmem ↦
    he' (TauCeti.UniformHypergraph.mem_incEdges_iff.mp hmem).1
  rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.degree_def, hinc,
    card_insert_of_notMem he'_not_inc]

/-- A hinge-flip swapping `u ∈ e \ e'` for `v ∈ e' \ e` leaves the degree of every other vertex
`w ≠ u`, `w ≠ v` unchanged. -/
theorem degree_other_of_isHingeFlip {t : ℕ} {V : Type*} [DecidableEq V]
    {H H' : TauCeti.UniformHypergraph t V} {e e' : Finset V} {u v w : V}
    (h : IsHingeFlip H e e' H') (hu : u ∈ e \ e') (hv : v ∈ e' \ e)
    (hwu : w ≠ u) (hwv : w ≠ v) :
    H'.degree w = H.degree w := by
  rcases sdiff_eq_singleton_of_isHingeFlip h hu hv with ⟨hu_eq, hv_eq⟩
  rcases isHingeFlip_iff.mp h with ⟨he, he', _, _, hH'⟩
  have hw_iff : w ∈ e ↔ w ∈ e' := by
    refine ⟨fun hwe ↦ ?_, fun hwe' ↦ ?_⟩
    · by_contra hwe'
      have hm : w ∈ e \ e' := mem_sdiff.mpr ⟨hwe, hwe'⟩
      rw [hu_eq, mem_singleton] at hm
      exact hwu hm
    · by_contra hwe
      have hm : w ∈ e' \ e := mem_sdiff.mpr ⟨hwe', hwe⟩
      rw [hv_eq, mem_singleton] at hm
      exact hwv hm
  by_cases hwe : w ∈ e
  · have hwe' : w ∈ e' := hw_iff.mp hwe
    have hinc : H'.incEdges w = insert e' ((H.incEdges w).erase e) := by
      ext f
      simp only [TauCeti.UniformHypergraph.mem_incEdges_iff, hH', mem_insert, mem_erase]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl | ⟨hne, hfH⟩, hwf⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, hfH, hwf⟩
      · rintro (rfl | ⟨hne, hfH, hwf⟩)
        · exact ⟨Or.inl rfl, hwe'⟩
        · exact ⟨Or.inr ⟨hne, hfH⟩, hwf⟩
    have he_inc : e ∈ H.incEdges w :=
      TauCeti.UniformHypergraph.mem_incEdges_iff.mpr ⟨he, hwe⟩
    have he'_not_er : e' ∉ (H.incEdges w).erase e := fun hm ↦
      he' (TauCeti.UniformHypergraph.mem_incEdges_iff.mp (mem_of_mem_erase hm)).1
    rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.degree_def, hinc,
      card_insert_of_notMem he'_not_er, card_erase_add_one he_inc]
  · have hwe' : w ∉ e' := fun hm ↦ hwe (hw_iff.mpr hm)
    have hinc : H'.incEdges w = H.incEdges w := by
      ext f
      simp only [TauCeti.UniformHypergraph.mem_incEdges_iff, hH', mem_insert, mem_erase]
      refine ⟨?_, fun ⟨hfH, hwf⟩ ↦ ⟨Or.inr ⟨fun hfe ↦ hwe (hfe ▸ hwf), hfH⟩, hwf⟩⟩
      rintro ⟨rfl | ⟨_, hfH⟩, hwf⟩
      · exact absurd hwf hwe'
      · exact ⟨hfH, hwf⟩
    rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.degree_def, hinc]

/-- A hinge-flip preserves the total number of hyperedges. -/
theorem card_edges_of_isHingeFlip {t : ℕ} {V : Type*} [DecidableEq V]
    {H H' : TauCeti.UniformHypergraph t V} {e e' : Finset V}
    (h : IsHingeFlip H e e' H') :
    #H'.edges = #H.edges := by
  rcases isHingeFlip_iff.mp h with ⟨he, he', _, _, hH'⟩
  have he'_not_er : e' ∉ H.edges.erase e := fun hm ↦ he' (mem_of_mem_erase hm)
  rw [hH', card_insert_of_notMem he'_not_er, card_erase_add_one he]

/-- A hinge-flip swapping `u ∈ W` for `v ∈ W` preserves the sum of vertex degrees on `W`. -/
theorem sum_degree_of_isHingeFlip {t : ℕ} {V : Type*} [DecidableEq V]
    {H H' : TauCeti.UniformHypergraph t V} {e e' W : Finset V} {u v : V}
    (h : IsHingeFlip H e e' H') (hu : u ∈ e \ e') (hv : v ∈ e' \ e)
    (huW : u ∈ W) (hvW : v ∈ W) :
    ∑ w ∈ W, H'.degree w = ∑ w ∈ W, H.degree w := by
  have huv : u ≠ v := fun heq ↦ (mem_sdiff.mp hv).2 (heq ▸ (mem_sdiff.mp hu).1)
  have hv_er : v ∈ W.erase u := mem_erase.mpr ⟨huv.symm, hvW⟩
  rw [← add_sum_erase W H'.degree huW, ← add_sum_erase (W.erase u) H'.degree hv_er,
    ← add_sum_erase W H.degree huW, ← add_sum_erase (W.erase u) H.degree hv_er]
  have hsum_rest :
      ∑ w ∈ (W.erase u).erase v, H'.degree w = ∑ w ∈ (W.erase u).erase v, H.degree w := by
    refine sum_congr rfl fun w hw ↦ ?_
    rcases mem_erase.mp hw with ⟨hwv, hwu_er⟩
    exact degree_other_of_isHingeFlip h hu hv (mem_erase.mp hwu_er).1 hwv
  have hdu := degree_removed_of_isHingeFlip h hu
  have hdv := degree_added_of_isHingeFlip h hv
  have hpos := one_le_degree_of_isHingeFlip h hu
  omega

/-- A hinge-flip swapping `u ∈ W` for `v ∈ W` leaves every vertex degree outside `W` unchanged. -/
theorem degree_of_notMem_of_isHingeFlip {t : ℕ} {V : Type*} [DecidableEq V]
    {H H' : TauCeti.UniformHypergraph t V} {e e' W : Finset V} {u v w : V}
    (h : IsHingeFlip H e e' H') (hu : u ∈ e \ e') (hv : v ∈ e' \ e)
    (huW : u ∈ W) (hvW : v ∈ W) (hw : w ∉ W) :
    H'.degree w = H.degree w :=
  degree_other_of_isHingeFlip h hu hv (fun h1 ↦ hw (h1 ▸ huW)) (fun h2 ↦ hw (h2 ▸ hvW))

/-- Degree of `u` in `hingeFlipOfSwap H e u v he hu hv` when `insert v (e.erase u) ∉ H.edges`. -/
theorem degree_hingeFlipOfSwap_removed {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) {e : Finset V} {u v : V}
    (he : e ∈ H.edges) (hu : u ∈ e) (hv : v ∉ e)
    (hnot : insert v (e.erase u) ∉ H.edges) :
    (hingeFlipOfSwap H e u v he hu hv).degree u = H.degree u - 1 := by
  refine degree_removed_of_isHingeFlip (isHingeFlip_hingeFlipOfSwap H he hu hv hnot) ?_
  rw [sdiff_insert_erase_left hu hv]
  exact mem_singleton_self u

/-- Degree of `v` in `hingeFlipOfSwap H e u v he hu hv` when `insert v (e.erase u) ∉ H.edges`. -/
theorem degree_hingeFlipOfSwap_added {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) {e : Finset V} {u v : V}
    (he : e ∈ H.edges) (hu : u ∈ e) (hv : v ∉ e)
    (hnot : insert v (e.erase u) ∉ H.edges) :
    (hingeFlipOfSwap H e u v he hu hv).degree v = H.degree v + 1 := by
  refine degree_added_of_isHingeFlip (isHingeFlip_hingeFlipOfSwap H he hu hv hnot) ?_
  rw [sdiff_insert_erase_right hv]
  exact mem_singleton_self v

/-- Degree of `w ≠ u, v` in `hingeFlipOfSwap H e u v he hu hv` when
`insert v (e.erase u) ∉ H.edges`. -/
theorem degree_hingeFlipOfSwap_other {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) {e : Finset V} {u v w : V}
    (he : e ∈ H.edges) (hu : u ∈ e) (hv : v ∉ e)
    (hnot : insert v (e.erase u) ∉ H.edges) (hwu : w ≠ u) (hwv : w ≠ v) :
    (hingeFlipOfSwap H e u v he hu hv).degree w = H.degree w := by
  refine degree_other_of_isHingeFlip (isHingeFlip_hingeFlipOfSwap H he hu hv hnot) ?_ ?_ hwu hwv
  · rw [sdiff_insert_erase_left hu hv]; exact mem_singleton_self u
  · rw [sdiff_insert_erase_right hv]; exact mem_singleton_self v

/-- Edge count of `hingeFlipOfSwap H e u v he hu hv` when `insert v (e.erase u) ∉ H.edges`. -/
theorem card_edges_hingeFlipOfSwap {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) {e : Finset V} {u v : V}
    (he : e ∈ H.edges) (hu : u ∈ e) (hv : v ∉ e)
    (hnot : insert v (e.erase u) ∉ H.edges) :
    #(hingeFlipOfSwap H e u v he hu hv).edges = #H.edges :=
  card_edges_of_isHingeFlip (isHingeFlip_hingeFlipOfSwap H he hu hv hnot)

/-! ### Balancing hinge-flips and link-neighborhood partition -/

/-- Directed balancing hinge-flip predicate recording that `IsHingeFlip H e e' H'` transfers
incidence from `u ∈ e \ e'` to `v ∈ e' \ e` with `H.degree v + 1 < H.degree u`. -/
def IsBalancingHingeFlipFromTo {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (u v : V) (e e' : Finset V)
    (H' : TauCeti.UniformHypergraph t V) : Prop :=
  IsHingeFlip H e e' H' ∧ u ∈ e \ e' ∧ v ∈ e' \ e ∧ H.degree v + 1 < H.degree u

/-- Definitional unfolding of `IsBalancingHingeFlipFromTo`. -/
theorem isBalancingHingeFlipFromTo_def {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (u v : V) (e e' : Finset V)
    (H' : TauCeti.UniformHypergraph t V) :
    IsBalancingHingeFlipFromTo H u v e e' H' =
      (IsHingeFlip H e e' H' ∧ u ∈ e \ e' ∧ v ∈ e' \ e ∧ H.degree v + 1 < H.degree u) := by rfl

@[simp, grind =]
theorem isBalancingHingeFlipFromTo_iff {t : ℕ} {V : Type*} [DecidableEq V]
    {H H' : TauCeti.UniformHypergraph t V} {u v : V} {e e' : Finset V} :
    IsBalancingHingeFlipFromTo H u v e e' H' ↔
      IsHingeFlip H e e' H' ∧ u ∈ e \ e' ∧ v ∈ e' \ e ∧ H.degree v + 1 < H.degree u := by rfl

/-- A hinge-flip is balancing if it transfers one hyperedge incidence from some vertex `u` to
some vertex `v` satisfying `H.degree v + 1 < H.degree u`. -/
def IsBalancingHingeFlip {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (e e' : Finset V)
    (H' : TauCeti.UniformHypergraph t V) : Prop :=
  ∃ u v : V, IsBalancingHingeFlipFromTo H u v e e' H'

/-- Definitional unfolding of `IsBalancingHingeFlip`. -/
theorem isBalancingHingeFlip_def {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (e e' : Finset V)
    (H' : TauCeti.UniformHypergraph t V) :
    IsBalancingHingeFlip H e e' H' =
      ∃ u v : V, IsBalancingHingeFlipFromTo H u v e e' H' := by rfl

@[simp, grind =]
theorem isBalancingHingeFlip_iff {t : ℕ} {V : Type*} [DecidableEq V]
    {H H' : TauCeti.UniformHypergraph t V} {e e' : Finset V} :
    IsBalancingHingeFlip H e e' H' ↔
      ∃ u v : V, IsBalancingHingeFlipFromTo H u v e e' H' := by rfl

/-- Link neighborhood `𝒩(w) = {e \ {w} | e ∈ H.incEdges w}` of a vertex `w` in `H`. -/
def linkNeighborhood {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (w : V) : Finset (Finset V) :=
  (H.incEdges w).image (·.erase w)

/-- Definitional unfolding of `linkNeighborhood`. -/
theorem linkNeighborhood_def {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (w : V) :
    linkNeighborhood H w = (H.incEdges w).image (·.erase w) := by rfl

@[simp, grind =]
theorem mem_linkNeighborhood_iff {t : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph t V} {w : V} {S : Finset V} :
    S ∈ linkNeighborhood H w ↔ w ∉ S ∧ insert w S ∈ H.edges := by
  rw [linkNeighborhood_def, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨e, he_inc, rfl⟩
    rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp he_inc with ⟨he, hwe⟩
    exact ⟨notMem_erase w e, (insert_erase hwe).symm ▸ he⟩
  · rintro ⟨hwS, hins⟩
    refine ⟨insert w S, ?_, erase_insert hwS⟩
    exact TauCeti.UniformHypergraph.mem_incEdges_iff.mpr ⟨hins, mem_insert_self w S⟩

/-- Every `(t - 1)`-subset `S ∈ linkNeighborhood H w` satisfies `#S + 1 = t`. -/
theorem card_add_one_of_mem_linkNeighborhood {t : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph t V} {w : V} {S : Finset V}
    (hS : S ∈ linkNeighborhood H w) : #S + 1 = t := by
  rcases mem_linkNeighborhood_iff.mp hS with ⟨hwS, hins⟩
  have hc := H.edge_card (insert w S) hins
  rwa [card_insert_of_notMem hwS] at hc

/-- The link neighborhood `linkNeighborhood H w` has cardinality `H.degree w`. -/
@[simp, grind =]
theorem card_linkNeighborhood {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (w : V) :
    #(linkNeighborhood H w) = H.degree w := by
  rw [linkNeighborhood_def, TauCeti.UniformHypergraph.degree_def]
  refine card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ ?_
  have hw₁ := (TauCeti.UniformHypergraph.mem_incEdges_iff.mp he₁).2
  have hw₂ := (TauCeti.UniformHypergraph.mem_incEdges_iff.mp he₂).2
  rw [← insert_erase hw₁, ← insert_erase hw₂, heq]

/-- First part `𝒜₁ = {S ∈ 𝒩(u) | v ∈ S}` of the link-neighborhood partition of `u` relative to
`v`. -/
def hingePart1 {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (u v : V) : Finset (Finset V) :=
  (linkNeighborhood H u).filter (v ∈ ·)

/-- Definitional unfolding of `hingePart1`. -/
theorem hingePart1_def {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (u v : V) :
    hingePart1 H u v = (linkNeighborhood H u).filter (v ∈ ·) := by rfl

@[simp, grind =]
theorem mem_hingePart1_iff {t : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph t V} {u v : V} {S : Finset V} :
    S ∈ hingePart1 H u v ↔ S ∈ linkNeighborhood H u ∧ v ∈ S := by
  rw [hingePart1_def, mem_filter]

/-- Second part `𝒜₂ = {S ∈ 𝒩(u) | v ∉ S ∧ S ∈ 𝒩(v)}` of the link-neighborhood partition of `u`
relative to `v`. -/
def hingePart2 {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (u v : V) : Finset (Finset V) :=
  (linkNeighborhood H u).filter (fun S ↦ v ∉ S ∧ S ∈ linkNeighborhood H v)

/-- Definitional unfolding of `hingePart2`. -/
theorem hingePart2_def {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (u v : V) :
    hingePart2 H u v =
      (linkNeighborhood H u).filter (fun S ↦ v ∉ S ∧ S ∈ linkNeighborhood H v) := by rfl

@[simp, grind =]
theorem mem_hingePart2_iff {t : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph t V} {u v : V} {S : Finset V} :
    S ∈ hingePart2 H u v ↔
      S ∈ linkNeighborhood H u ∧ v ∉ S ∧ S ∈ linkNeighborhood H v := by
  rw [hingePart2_def, mem_filter]

/-- Third part `𝒜₃ = {S ∈ 𝒩(u) | v ∉ S ∧ S ∉ 𝒩(v)}` of the link-neighborhood partition of `u`
relative to `v`, parametrizing valid hinge-flips from `u` to `v`. -/
def hingePart3 {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (u v : V) : Finset (Finset V) :=
  (linkNeighborhood H u).filter (fun S ↦ v ∉ S ∧ S ∉ linkNeighborhood H v)

/-- Definitional unfolding of `hingePart3`. -/
theorem hingePart3_def {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (u v : V) :
    hingePart3 H u v =
      (linkNeighborhood H u).filter (fun S ↦ v ∉ S ∧ S ∉ linkNeighborhood H v) := by rfl

@[simp, grind =]
theorem mem_hingePart3_iff {t : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph t V} {u v : V} {S : Finset V} :
    S ∈ hingePart3 H u v ↔
      S ∈ linkNeighborhood H u ∧ v ∉ S ∧ S ∉ linkNeighborhood H v := by
  rw [hingePart3_def, mem_filter]

/-- `hingePart1 H u v`, `hingePart2 H u v`, and `hingePart3 H u v` partition
`linkNeighborhood H u`. -/
theorem hingePart_union_eq_linkNeighborhood {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (u v : V) :
    hingePart1 H u v ∪ hingePart2 H u v ∪ hingePart3 H u v = linkNeighborhood H u := by
  ext S
  simp only [mem_union, mem_hingePart1_iff, mem_hingePart2_iff, mem_hingePart3_iff]
  refine ⟨?_, fun hS ↦ ?_⟩
  · rintro ((⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩) <;> exact hS
  · by_cases hvS : v ∈ S
    · exact Or.inl (Or.inl ⟨hS, hvS⟩)
    · by_cases hSv : S ∈ linkNeighborhood H v
      · exact Or.inl (Or.inr ⟨hS, hvS, hSv⟩)
      · exact Or.inr ⟨hS, hvS, hSv⟩

/-- Exact cardinality decomposition `#𝒜₁ + #𝒜₂ + #𝒜₃ = H.degree u`. -/
theorem card_hingePart1_add_card_hingePart2_add_card_hingePart3 {t : ℕ} {V : Type*}
    [DecidableEq V] (H : TauCeti.UniformHypergraph t V) (u v : V) :
    #(hingePart1 H u v) + #(hingePart2 H u v) + #(hingePart3 H u v) = H.degree u := by
  have hd12 : Disjoint (hingePart1 H u v) (hingePart2 H u v) := by
    rw [disjoint_left]
    intro S h1 h2
    exact (mem_hingePart2_iff.mp h2).2.1 (mem_hingePart1_iff.mp h1).2
  have hd123 : Disjoint (hingePart1 H u v ∪ hingePart2 H u v) (hingePart3 H u v) := by
    rw [disjoint_left]
    intro S h12 h3
    rcases mem_hingePart3_iff.mp h3 with ⟨_, hvS, hnotv⟩
    rcases mem_union.mp h12 with h1 | h2
    · exact hvS (mem_hingePart1_iff.mp h1).2
    · exact hnotv (mem_hingePart2_iff.mp h2).2.2
  rw [← card_union_of_disjoint hd12, ← card_union_of_disjoint hd123,
    hingePart_union_eq_linkNeighborhood, card_linkNeighborhood]

/-- Injection bound `#(hingePart1 H u v) + #(hingePart2 H u v) ≤ H.degree v`: elements of `𝒜₁`
correspond to hyperedges containing both `u` and `v`, while elements of `𝒜₂` correspond to
hyperedges containing `v` and avoiding `u`. -/
theorem card_hingePart1_add_card_hingePart2_le_degree {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (u v : V) :
    #(hingePart1 H u v) + #(hingePart2 H u v) ≤ H.degree v := by
  have hd12 : Disjoint (hingePart1 H u v) (hingePart2 H u v) := by
    rw [disjoint_left]
    intro S h1 h2
    exact (mem_hingePart2_iff.mp h2).2.1 (mem_hingePart1_iff.mp h1).2
  rw [← card_union_of_disjoint hd12, TauCeti.UniformHypergraph.degree_def]
  let φ : Finset V → Finset V := fun S ↦ if v ∈ S then insert u S else insert v S
  refine card_le_card_of_injOn φ (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ hφ ↦ ?_)
  · rw [mem_coe, TauCeti.UniformHypergraph.mem_incEdges_iff]
    rcases mem_union.mp hS with h1 | h2
    · rcases mem_hingePart1_iff.mp h1 with ⟨hSu, hvS⟩
      simp only [φ, hvS, ↓reduceIte]
      exact ⟨(mem_linkNeighborhood_iff.mp hSu).2, mem_insert_of_mem hvS⟩
    · rcases mem_hingePart2_iff.mp h2 with ⟨_, hvS, hSv⟩
      simp only [φ, hvS, ↓reduceIte]
      exact ⟨(mem_linkNeighborhood_iff.mp hSv).2, mem_insert_self v S⟩
  · have hmem1 : S₁ ∈ linkNeighborhood H u := by
      rcases mem_union.mp hS₁ with h1 | h2
      · exact (mem_hingePart1_iff.mp h1).1
      · exact (mem_hingePart2_iff.mp h2).1
    have hmem2 : S₂ ∈ linkNeighborhood H u := by
      rcases mem_union.mp hS₂ with h1 | h2
      · exact (mem_hingePart1_iff.mp h1).1
      · exact (mem_hingePart2_iff.mp h2).1
    have hu1 : u ∉ S₁ := (mem_linkNeighborhood_iff.mp hmem1).1
    have hu2 : u ∉ S₂ := (mem_linkNeighborhood_iff.mp hmem2).1
    by_cases hv1 : v ∈ S₁ <;> by_cases hv2 : v ∈ S₂
    · simp only [φ, hv1, hv2, ↓reduceIte] at hφ
      rw [← erase_insert hu1, hφ, erase_insert hu2]
    · simp only [φ, hv1, hv2, ↓reduceIte] at hφ
      have huv : u ≠ v := fun h ↦ hu1 (h ▸ hv1)
      have hu_in : u ∈ insert v S₂ := hφ ▸ mem_insert_self u S₁
      rcases mem_insert.mp hu_in with rfl | huS₂
      · exact absurd rfl huv
      · exact absurd huS₂ hu2
    · simp only [φ, hv1, hv2, ↓reduceIte] at hφ
      have huv : u ≠ v := fun h ↦ hu2 (h ▸ hv2)
      have hu_in : u ∈ insert v S₁ := hφ.symm ▸ mem_insert_self u S₂
      rcases mem_insert.mp hu_in with rfl | huS₁
      · exact absurd rfl huv
      · exact absurd huS₁ hu1
    · simp only [φ, hv1, hv2, ↓reduceIte] at hφ
      rw [← erase_insert hv1, hφ, erase_insert hv2]

/-- Lower bound `H.degree u - H.degree v ≤ #(hingePart3 H u v)` on the number of available
hinge-flips from `u` to `v`. -/
theorem sub_degree_le_card_hingePart3 {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (u v : V) :
    H.degree u - H.degree v ≤ #(hingePart3 H u v) := by
  have hsum := card_hingePart1_add_card_hingePart2_add_card_hingePart3 H u v
  have hle := card_hingePart1_add_card_hingePart2_le_degree H u v
  omega

/-- Whenever `H.degree v < H.degree u`, there exists a hinge-flip replacing `u` by `v` that
decreases `H.degree u` by `1`, increases `H.degree v` by `1`, and preserves all other vertex
degrees. -/
theorem exists_hingeFlip_of_degree_lt {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) {u v : V} (hlt : H.degree v < H.degree u) :
    ∃ (e e' : Finset V) (H' : TauCeti.UniformHypergraph t V),
      IsHingeFlip H e e' H' ∧ u ∈ e \ e' ∧ v ∈ e' \ e ∧
        H'.degree u = H.degree u - 1 ∧ H'.degree v = H.degree v + 1 ∧
        ∀ w, w ≠ u → w ≠ v → H'.degree w = H.degree w := by
  have hpos : 0 < #(hingePart3 H u v) := by
    have hsub := sub_degree_le_card_hingePart3 H u v
    omega
  rcases card_pos.mp hpos with ⟨S, hS⟩
  rcases mem_hingePart3_iff.mp hS with ⟨hSu, hvS, hnotSv⟩
  rcases mem_linkNeighborhood_iff.mp hSu with ⟨huS, hins_u⟩
  have hins_v : insert v S ∉ H.edges := fun hm ↦
    hnotSv (mem_linkNeighborhood_iff.mpr ⟨hvS, hm⟩)
  have huv : u ≠ v := fun h ↦ by subst h; omega
  let e : Finset V := insert u S
  have hue : u ∈ e := mem_insert_self u S
  have hvne : v ∉ e := by
    simp only [e, mem_insert, not_or]
    exact ⟨huv.symm, hvS⟩
  have herase : e.erase u = S := erase_insert huS
  have hnot_swap : insert v (e.erase u) ∉ H.edges := by rwa [herase]
  let H' := hingeFlipOfSwap H e u v hins_u hue hvne
  have hflip : IsHingeFlip H e (insert v (e.erase u)) H' :=
    isHingeFlip_hingeFlipOfSwap H hins_u hue hvne hnot_swap
  have hu_sd : u ∈ e \ insert v (e.erase u) := by
    rw [sdiff_insert_erase_left hue hvne]; exact mem_singleton_self u
  have hv_sd : v ∈ insert v (e.erase u) \ e := by
    rw [sdiff_insert_erase_right hvne]; exact mem_singleton_self v
  exact ⟨e, insert v (e.erase u), H', hflip, hu_sd, hv_sd,
    degree_removed_of_isHingeFlip hflip hu_sd,
    degree_added_of_isHingeFlip hflip hv_sd,
    fun w hwu hwv ↦ degree_other_of_isHingeFlip hflip hu_sd hv_sd hwu hwv⟩

/-- Existence of balancing hinge-flips: if `H.degree v + 1 < H.degree u`, there exists a
balancing hinge-flip from `u` to `v` that decreases `H.degree u` by `1`, increases `H.degree v`
by `1`, and leaves all other vertex degrees unchanged. -/
theorem exists_balancing_hingeFlip {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) {u v : V} (hdeg : H.degree v + 1 < H.degree u) :
    ∃ (e e' : Finset V) (H' : TauCeti.UniformHypergraph t V),
      IsBalancingHingeFlipFromTo H u v e e' H' ∧
        H'.degree u = H.degree u - 1 ∧ H'.degree v = H.degree v + 1 ∧
        ∀ w, w ≠ u → w ≠ v → H'.degree w = H.degree w := by
  rcases exists_hingeFlip_of_degree_lt H (by omega : H.degree v < H.degree u) with
    ⟨e, e', H', hflip, hu_sd, hv_sd, hdu, hdv, hdw⟩
  exact ⟨e, e', H', ⟨hflip, hu_sd, hv_sd, hdeg⟩, hdu, hdv, hdw⟩

/-! ### Subset degree balancing and integer-average specialization -/

/-- The degrees of `H` on a finite vertex subset `W` are almost regular if any two vertices in
`W` have degrees differing by at most `1`. -/
def IsAlmostRegularOn {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (W : Finset V) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, H.degree u ≤ H.degree v + 1

/-- Definitional unfolding of `IsAlmostRegularOn`. -/
theorem isAlmostRegularOn_def {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (W : Finset V) :
    IsAlmostRegularOn H W = (∀ u ∈ W, ∀ v ∈ W, H.degree u ≤ H.degree v + 1) := by rfl

@[simp, grind =]
theorem isAlmostRegularOn_iff {t : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph t V} {W : Finset V} :
    IsAlmostRegularOn H W ↔ ∀ u ∈ W, ∀ v ∈ W, H.degree u ≤ H.degree v + 1 := by rfl

/-- Every `t`-uniform hypergraph is vacuously almost regular on the empty vertex subset. -/
theorem isAlmostRegularOn_empty {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) :
    IsAlmostRegularOn H ∅ := by simp

/-- Average vertex degree `(∑ u ∈ W, H.degree u : ℚ) / (#W : ℚ)` of `H` on `W`. -/
def avgDeg {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (W : Finset V) : ℚ :=
  (∑ u ∈ W, H.degree u : ℚ) / (#W : ℚ)

/-- Definitional unfolding of `avgDeg`. -/
theorem avgDeg_def {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (W : Finset V) :
    avgDeg H W = (∑ u ∈ W, H.degree u : ℚ) / (#W : ℚ) := by rfl

@[simp, grind =]
theorem avgDeg_apply {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (W : Finset V) :
    avgDeg H W = (∑ u ∈ W, H.degree u : ℚ) / (#W : ℚ) := by rfl

private lemma avgDeg_eq_of_sum_degree_eq {t : ℕ} {V : Type*} [DecidableEq V]
    {H H' : TauCeti.UniformHypergraph t V} {W : Finset V}
    (hsum : ∑ u ∈ W, H'.degree u = ∑ u ∈ W, H.degree u) :
    avgDeg H' W = avgDeg H W := by
  simp only [avgDeg_apply, ← Nat.cast_sum, hsum]

private lemma ceil_le_floor_add_one (q : ℚ) : ⌈q⌉ ≤ ⌊q⌋ + 1 :=
  Int.ceil_le.mpr (by exact_mod_cast le_of_lt (Int.lt_floor_add_one q))

private lemma floor_mul_card_le_sum_degree {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) {W : Finset V} (hW : W.Nonempty) :
    ⌊avgDeg H W⌋ * (#W : ℤ) ≤ ∑ u ∈ W, (H.degree u : ℤ) := by
  have hpos : (0 : ℚ) < (#W : ℚ) := Nat.cast_pos.mpr (card_pos.mpr hW)
  have hfl : (⌊avgDeg H W⌋ : ℚ) ≤ (∑ u ∈ W, H.degree u : ℚ) / (#W : ℚ) :=
    Int.floor_le (avgDeg H W)
  have hmul : (⌊avgDeg H W⌋ : ℚ) * (#W : ℚ) ≤ ∑ u ∈ W, (H.degree u : ℚ) :=
    (le_div_iff₀ hpos).mp hfl
  exact_mod_cast hmul

private lemma sum_degree_le_ceil_mul_card {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) {W : Finset V} (hW : W.Nonempty) :
    ∑ u ∈ W, (H.degree u : ℤ) ≤ ⌈avgDeg H W⌉ * (#W : ℤ) := by
  have hpos : (0 : ℚ) < (#W : ℚ) := Nat.cast_pos.mpr (card_pos.mpr hW)
  have hcl : (∑ u ∈ W, H.degree u : ℚ) / (#W : ℚ) ≤ (⌈avgDeg H W⌉ : ℚ) :=
    Int.le_ceil (avgDeg H W)
  have hmul : (∑ u ∈ W, H.degree u : ℚ) ≤ (⌈avgDeg H W⌉ : ℚ) * (#W : ℚ) :=
    (div_le_iff₀ hpos).mp hcl
  exact_mod_cast hmul

/-- On a nonempty subset `W`, `IsAlmostRegularOn H W` holds if and only if every vertex in `W`
has degree equal to `⌊avgDeg H W⌋` or `⌈avgDeg H W⌉`. -/
theorem isAlmostRegularOn_iff_mem_floor_ceil {t : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph t V} {W : Finset V} (hW : W.Nonempty) :
    IsAlmostRegularOn H W ↔
      ∀ w ∈ W, (H.degree w : ℤ) = ⌊avgDeg H W⌋ ∨ (H.degree w : ℤ) = ⌈avgDeg H W⌉ := by
  have hgap := ceil_le_floor_add_one (avgDeg H W)
  have hfl_le_cl : ⌊avgDeg H W⌋ ≤ ⌈avgDeg H W⌉ := Int.floor_le_ceil (avgDeg H W)
  refine ⟨fun hreg w hw ↦ ?_, fun hmem ↦ ?_⟩
  · have hlow : ⌊avgDeg H W⌋ ≤ (H.degree w : ℤ) := by
      by_contra hlt
      have hle_sub : (H.degree w : ℤ) ≤ ⌊avgDeg H W⌋ - 1 := by omega
      have hall : ∀ u ∈ W.erase w, (H.degree u : ℤ) ≤ ⌊avgDeg H W⌋ := by
        intro u hu
        have hreg_u := hreg u (mem_of_mem_erase hu) w hw
        omega
      have hsum_er : ∑ u ∈ W.erase w, (H.degree u : ℤ) ≤ (#(W.erase w) : ℤ) * ⌊avgDeg H W⌋ := by
        calc ∑ u ∈ W.erase w, (H.degree u : ℤ)
            ≤ ∑ _u ∈ W.erase w, ⌊avgDeg H W⌋ := sum_le_sum hall
          _ = (#(W.erase w) : ℤ) * ⌊avgDeg H W⌋ := by simp
      have hcard_er : #(W.erase w) + 1 = #W := card_erase_add_one hw
      have hsum_tot := floor_mul_card_le_sum_degree H hW
      rw [← add_sum_erase W (fun u ↦ (H.degree u : ℤ)) hw] at hsum_tot
      have hmul_eq :
          ⌊avgDeg H W⌋ * (#W : ℤ) = (#(W.erase w) : ℤ) * ⌊avgDeg H W⌋ + ⌊avgDeg H W⌋ := by
        have hc : (#W : ℤ) = (#(W.erase w) : ℤ) + 1 := by exact_mod_cast hcard_er.symm
        rw [hc]; ring
      linarith
    have hhigh : (H.degree w : ℤ) ≤ ⌈avgDeg H W⌉ := by
      by_contra hgt
      have hge_add : ⌈avgDeg H W⌉ + 1 ≤ (H.degree w : ℤ) := by omega
      have hall : ∀ u ∈ W.erase w, ⌈avgDeg H W⌉ ≤ (H.degree u : ℤ) := by
        intro u hu
        have hreg_w := hreg w hw u (mem_of_mem_erase hu)
        omega
      have hsum_er : (#(W.erase w) : ℤ) * ⌈avgDeg H W⌉ ≤ ∑ u ∈ W.erase w, (H.degree u : ℤ) := by
        calc (#(W.erase w) : ℤ) * ⌈avgDeg H W⌉
            = ∑ _u ∈ W.erase w, ⌈avgDeg H W⌉ := by simp
          _ ≤ ∑ u ∈ W.erase w, (H.degree u : ℤ) := sum_le_sum hall
      have hcard_er : #(W.erase w) + 1 = #W := card_erase_add_one hw
      have hsum_tot := sum_degree_le_ceil_mul_card H hW
      rw [← add_sum_erase W (fun u ↦ (H.degree u : ℤ)) hw] at hsum_tot
      have hmul_eq :
          ⌈avgDeg H W⌉ * (#W : ℤ) = (#(W.erase w) : ℤ) * ⌈avgDeg H W⌉ + ⌈avgDeg H W⌉ := by
        have hc : (#W : ℤ) = (#(W.erase w) : ℤ) + 1 := by exact_mod_cast hcard_er.symm
        rw [hc]; ring
      linarith
    omega
  · rw [isAlmostRegularOn_iff]
    intro u hu v hv
    have hmu := hmem u hu
    have hmv := hmem v hv
    omega

/-- Subset degree-balancing potential function
`Φ(H, W) = ∑_{w ∈ W} min(|d_H(w) - ⌊d̄⌋|, |d_H(w) - ⌈d̄⌉|)`. -/
def balancePotential {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (W : Finset V) : ℕ :=
  ∑ w ∈ W,
    min ((H.degree w : ℤ) - ⌊(∑ u ∈ W, H.degree u : ℚ) / (#W : ℚ)⌋).natAbs
      ((H.degree w : ℤ) - ⌈(∑ u ∈ W, H.degree u : ℚ) / (#W : ℚ)⌉).natAbs

/-- Definitional unfolding of `balancePotential`. -/
theorem balancePotential_def {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (W : Finset V) :
    balancePotential H W =
      ∑ w ∈ W,
        min ((H.degree w : ℤ) - ⌊(∑ u ∈ W, H.degree u : ℚ) / (#W : ℚ)⌋).natAbs
          ((H.degree w : ℤ) - ⌈(∑ u ∈ W, H.degree u : ℚ) / (#W : ℚ)⌉).natAbs := by rfl

/-- Expression of `balancePotential H W` in terms of `avgDeg H W`. -/
theorem balancePotential_eq_sum_avgDeg {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (W : Finset V) :
    balancePotential H W =
      ∑ w ∈ W,
        min ((H.degree w : ℤ) - ⌊avgDeg H W⌋).natAbs
          ((H.degree w : ℤ) - ⌈avgDeg H W⌉).natAbs := by rfl

/-- `balancePotential H W = 0` if and only if `IsAlmostRegularOn H W`. -/
@[simp, grind =]
theorem balancePotential_eq_zero_iff {t : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph t V} {W : Finset V} :
    balancePotential H W = 0 ↔ IsAlmostRegularOn H W := by
  by_cases hW : W.Nonempty
  · rw [balancePotential_eq_sum_avgDeg, sum_eq_zero_iff, isAlmostRegularOn_iff_mem_floor_ceil hW]
    refine forall₂_congr fun w _ ↦ ?_
    omega
  · rw [not_nonempty_iff_eq_empty] at hW
    subst hW
    simp [balancePotential_def]

/-- Single-step potential decrease: if `H` is not almost regular on `W`, there exist `u ∈ W`,
`v ∈ W`, `e`, `e'`, and `H'` forming a balancing hinge-flip from `u` to `v` that strictly
decreases `balancePotential` on `W`. -/
theorem exists_balancing_hingeFlip_potential_lt {t : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph t V} {W : Finset V} (hnot : ¬ IsAlmostRegularOn H W) :
    ∃ u ∈ W, ∃ v ∈ W, ∃ (e e' : Finset V) (H' : TauCeti.UniformHypergraph t V),
      IsBalancingHingeFlipFromTo H u v e e' H' ∧
        balancePotential H' W < balancePotential H W := by
  have hW : W.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    exact hnot (hemp ▸ isAlmostRegularOn_empty H)
  let a : ℤ := ⌊avgDeg H W⌋
  let b : ℤ := ⌈avgDeg H W⌉
  have hab1 : a ≤ b := Int.floor_le_ceil (avgDeg H W)
  have hab2 : b ≤ a + 1 := ceil_le_floor_add_one (avgDeg H W)
  rw [isAlmostRegularOn_iff_mem_floor_ceil hW] at hnot
  push Not at hnot
  rcases hnot with ⟨w₀, hw₀W, hw₀a, hw₀b⟩
  have hsplit : (H.degree w₀ : ℤ) ≤ a - 1 ∨ b + 1 ≤ (H.degree w₀ : ℤ) := by omega
  have hstep : ∃ u ∈ W, ∃ v ∈ W, H.degree v + 1 < H.degree u ∧
      ((H.degree v : ℤ) ≤ a - 1 ∧ a + 1 ≤ (H.degree u : ℤ) ∨
        (H.degree v : ℤ) ≤ b - 1 ∧ b + 1 ≤ (H.degree u : ℤ)) := by
    rcases hsplit with hlow | hhigh
    · have hex_u : ∃ u ∈ W, a + 1 ≤ (H.degree u : ℤ) := by
        by_contra hall
        push Not at hall
        have hsum_er : ∑ u ∈ W.erase w₀, (H.degree u : ℤ) ≤ (#(W.erase w₀) : ℤ) * a := by
          calc ∑ u ∈ W.erase w₀, (H.degree u : ℤ)
              ≤ ∑ _u ∈ W.erase w₀, a :=
                sum_le_sum fun u hu ↦ by have := hall u (mem_of_mem_erase hu); omega
            _ = (#(W.erase w₀) : ℤ) * a := by simp
        have hcard_er : #(W.erase w₀) + 1 = #W := card_erase_add_one hw₀W
        have hsum_tot := floor_mul_card_le_sum_degree H hW
        rw [← add_sum_erase W (fun u ↦ (H.degree u : ℤ)) hw₀W] at hsum_tot
        have hmul_eq : a * (#W : ℤ) = (#(W.erase w₀) : ℤ) * a + a := by
          have hc : (#W : ℤ) = (#(W.erase w₀) : ℤ) + 1 := by exact_mod_cast hcard_er.symm
          rw [hc]; ring
        linarith
      rcases hex_u with ⟨u, huW, hua⟩
      exact ⟨u, huW, w₀, hw₀W, by omega, Or.inl ⟨hlow, hua⟩⟩
    · have hex_v : ∃ v ∈ W, (H.degree v : ℤ) ≤ b - 1 := by
        by_contra hall
        push Not at hall
        have hsum_er : (#(W.erase w₀) : ℤ) * b ≤ ∑ v ∈ W.erase w₀, (H.degree v : ℤ) := by
          calc (#(W.erase w₀) : ℤ) * b
              = ∑ _v ∈ W.erase w₀, b := by simp
            _ ≤ ∑ v ∈ W.erase w₀, (H.degree v : ℤ) :=
                sum_le_sum fun v hv ↦ by have := hall v (mem_of_mem_erase hv); omega
        have hcard_er : #(W.erase w₀) + 1 = #W := card_erase_add_one hw₀W
        have hsum_tot := sum_degree_le_ceil_mul_card H hW
        rw [← add_sum_erase W (fun v ↦ (H.degree v : ℤ)) hw₀W] at hsum_tot
        have hmul_eq : b * (#W : ℤ) = (#(W.erase w₀) : ℤ) * b + b := by
          have hc : (#W : ℤ) = (#(W.erase w₀) : ℤ) + 1 := by exact_mod_cast hcard_er.symm
          rw [hc]; ring
        linarith
      rcases hex_v with ⟨v, hvW, hvb⟩
      exact ⟨w₀, hw₀W, v, hvW, by omega, Or.inr ⟨hvb, hhigh⟩⟩
  rcases hstep with ⟨u, huW, v, hvW, hdeg, hcases⟩
  rcases exists_balancing_hingeFlip H hdeg with ⟨e, e', H', hbal, hdu, hdv, hdw⟩
  refine ⟨u, huW, v, hvW, e, e', H', hbal, ?_⟩
  rcases isBalancingHingeFlipFromTo_iff.mp hbal with ⟨hflip, hu_sd, hv_sd, _⟩
  have hsum_eq := sum_degree_of_isHingeFlip hflip hu_sd hv_sd huW hvW
  have havg_eq := avgDeg_eq_of_sum_degree_eq hsum_eq
  let term (d : ℕ) : ℕ := min ((d : ℤ) - a).natAbs ((d : ℤ) - b).natAbs
  have hpotH : balancePotential H W = ∑ w ∈ W, term (H.degree w) := by
    rw [balancePotential_eq_sum_avgDeg]
  have hpotH' : balancePotential H' W = ∑ w ∈ W, term (H'.degree w) := by
    rw [balancePotential_eq_sum_avgDeg, havg_eq]
  have huv : u ≠ v := fun h ↦ by subst h; omega
  have hv_er : v ∈ W.erase u := mem_erase.mpr ⟨huv.symm, hvW⟩
  rw [hpotH', hpotH,
    ← add_sum_erase W (fun w ↦ term (H'.degree w)) huW,
    ← add_sum_erase (W.erase u) (fun w ↦ term (H'.degree w)) hv_er,
    ← add_sum_erase W (fun w ↦ term (H.degree w)) huW,
    ← add_sum_erase (W.erase u) (fun w ↦ term (H.degree w)) hv_er]
  have hrest :
      ∑ w ∈ (W.erase u).erase v, term (H'.degree w) =
        ∑ w ∈ (W.erase u).erase v, term (H.degree w) := by
    refine sum_congr rfl fun w hw ↦ ?_
    rcases mem_erase.mp hw with ⟨hwv, hwu_er⟩
    rw [hdw w (mem_erase.mp hwu_er).1 hwv]
  have hlt_uv : term (H'.degree u) + term (H'.degree v) <
      term (H.degree u) + term (H.degree v) := by
    dsimp only [term]
    rw [hdu, hdv]
    rcases hcases with ⟨hva, hua⟩ | ⟨hvb, hub⟩ <;> omega
  omega

private lemma exists_balanced_subset_aux {t : ℕ} {V : Type*} [DecidableEq V]
    (W : Finset V) :
    ∀ (p : ℕ) (H : TauCeti.UniformHypergraph t V), balancePotential H W = p →
      ∃ H' : TauCeti.UniformHypergraph t V,
        (∀ v, v ∉ W → H'.degree v = H.degree v) ∧
          IsAlmostRegularOn H' W ∧
          ∑ v ∈ W, H'.degree v = ∑ v ∈ W, H.degree v := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro H hp
    by_cases hreg : IsAlmostRegularOn H W
    · exact ⟨H, fun _ _ ↦ rfl, hreg, rfl⟩
    · rcases exists_balancing_hingeFlip_potential_lt hreg with
        ⟨u, huW, v, hvW, e, e', H₁, hbal, hlt⟩
      rcases isBalancingHingeFlipFromTo_iff.mp hbal with ⟨hflip, hu_sd, hv_sd, _⟩
      rw [hp] at hlt
      rcases ih (balancePotential H₁ W) hlt H₁ rfl with ⟨H', hout', hreg', hsum'⟩
      refine ⟨H', fun w hw ↦ ?_, hreg', ?_⟩
      · rw [hout' w hw]
        exact degree_of_notMem_of_isHingeFlip hflip hu_sd hv_sd huW hvW hw
      · rw [hsum']
        exact sum_degree_of_isHingeFlip hflip hu_sd hv_sd huW hvW

/-- Balancing degrees on a prescribed vertex subset `W`: there exists a `t`-uniform hypergraph
`H'` agreeing with `H` on degrees outside `W`, having almost regular degrees inside `W`, and
preserving the total degree sum on `W`. -/
theorem exists_balanced_subset {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (W : Finset V) :
    ∃ H' : TauCeti.UniformHypergraph t V,
      (∀ v, v ∉ W → H'.degree v = H.degree v) ∧
        IsAlmostRegularOn H' W ∧
        ∑ v ∈ W, H'.degree v = ∑ v ∈ W, H.degree v :=
  exists_balanced_subset_aux W (balancePotential H W) H rfl

/-- Finite-vertex-type formulation of `exists_balanced_subset` quantifying over
`v ∈ Finset.univ \ W`. -/
theorem exists_balanced_subset_sdiff_univ {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (W : Finset V) :
    ∃ H' : TauCeti.UniformHypergraph t V,
      (∀ v ∈ Finset.univ \ W, H'.degree v = H.degree v) ∧
        IsAlmostRegularOn H' W ∧
        ∑ v ∈ W, H'.degree v = ∑ v ∈ W, H.degree v := by
  rcases exists_balanced_subset H W with ⟨H', hout, hreg, hsum⟩
  exact ⟨H', fun v hv ↦ hout v (mem_sdiff.mp hv).2, hreg, hsum⟩

/-- If `H` is almost regular on `W` and the sum of degrees on `W` is `#W * δ`, then every vertex
in `W` has degree `δ`. -/
theorem degree_eq_of_isAlmostRegularOn_of_sum_eq_card_mul {t : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph t V} {W : Finset V} {δ : ℕ}
    (hreg : IsAlmostRegularOn H W) (hsum : ∑ v ∈ W, H.degree v = #W * δ) :
    ∀ v ∈ W, H.degree v = δ := by
  intro v hv
  have hcard : #(W.erase v) + 1 = #W := card_erase_add_one hv
  have hsum_split : H.degree v + ∑ u ∈ W.erase v, H.degree u = #W * δ := by
    rwa [add_sum_erase W H.degree hv]
  have hle : H.degree v ≤ δ := by
    by_contra hgt
    have hge_er : ∀ u ∈ W.erase v, δ ≤ H.degree u := fun u hu ↦ by
      have hr := hreg v hv u (mem_of_mem_erase hu)
      omega
    have hsum_er : #(W.erase v) * δ ≤ ∑ u ∈ W.erase v, H.degree u := by
      calc #(W.erase v) * δ
          = ∑ _u ∈ W.erase v, δ := by simp
        _ ≤ ∑ u ∈ W.erase v, H.degree u := sum_le_sum hge_er
    have hmul : #W * δ = #(W.erase v) * δ + δ := by
      rw [← hcard, add_one_mul]
    omega
  have hge : δ ≤ H.degree v := by
    by_contra hlt
    have hle_er : ∀ u ∈ W.erase v, H.degree u ≤ δ := fun u hu ↦ by
      have hr := hreg u (mem_of_mem_erase hu) v hv
      omega
    have hsum_er : ∑ u ∈ W.erase v, H.degree u ≤ #(W.erase v) * δ := by
      calc ∑ u ∈ W.erase v, H.degree u
          ≤ ∑ _u ∈ W.erase v, δ := sum_le_sum hle_er
        _ = #(W.erase v) * δ := by simp
    have hmul : #W * δ = #(W.erase v) * δ + δ := by
      rw [← hcard, add_one_mul]
    omega
  omega

/-- Integer-average corollary of `exists_balanced_subset`: if `∑ v ∈ W, H.degree v = #W * δ`,
then `H` can be transformed into `H'` keeping all degrees outside `W` unchanged while making
every vertex in `W` have exact degree `δ`. -/
theorem exists_regular_on_subset_of_sum_eq_card_mul {t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph t V) (W : Finset V) (δ : ℕ)
    (hsum : ∑ v ∈ W, H.degree v = #W * δ) :
    ∃ H' : TauCeti.UniformHypergraph t V,
      (∀ v, v ∉ W → H'.degree v = H.degree v) ∧
        ∀ v ∈ W, H'.degree v = δ := by
  rcases exists_balanced_subset H W with ⟨H', hout, hreg, hsum'⟩
  exact ⟨H', hout, degree_eq_of_isAlmostRegularOn_of_sum_eq_card_mul hreg (hsum'.trans hsum)⟩

end Papers.arxiv_2606_08523
