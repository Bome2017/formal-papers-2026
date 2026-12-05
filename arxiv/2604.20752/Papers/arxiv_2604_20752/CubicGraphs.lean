module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtas, Magda Dettlaff, Hanna
   Furmanczyk, Aleksandra Laskowska, "Majority C-coloring of graphs", arXiv:2604.20752,
   https://arxiv.org/abs/2604.20752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2604_20752.Basic
public import Papers.arxiv_2604_20752.BasicGraphClasses

/-!
# Majority C-Coloring of Cubic Graphs

This module formalizes Section 3.2 (Petersen graph example, `prop:cubic`, the cubic diamond-ring
family $\mathcal{G}$ exemplified by `fig:three-diamonds`, and the existential realization corollary)
from Csilla Bujtás, Magda Dettlaff, Hanna Furmańczyk, and Aleksandra Laskowska,
*"Majority C-coloring of graphs"* (`arXiv:2604.20752`).

## Main declarations

- **Diamond counting and rigidity in cubic graphs**:
  `diamondSetFinset`, `diamondCount`, `triangle_monochromatic_of_cubic`,
  `diamond_monochromatic_of_cubic`, `pairwiseDisjoint_diamondSetFinset`.
- **Cubic graph bounds (`prop:cubic` (i)–(ii))**:
  `three_mul_majorityCChromaticNum_le_card_sub_diamondCount`,
  `majorityCChromaticNum_le_card_sub_diamondCount_div`,
  `majorityCChromaticNum_of_cubic_clawFree_cliqueFree`.
- **Diamond-ring family $\mathcal{G}$ (`fig:three-diamonds`) and realization corollary**:
  `diamondRingGraph`, `connected_diamondRingGraph`, `isRegularOfDegree_diamondRingGraph`,
  `isClawFree_diamondRingGraph`, `cliqueFree_four_diamondRingGraph`,
  `diamondCount_diamondRingGraph`, `majorityCChromaticNum_diamondRingGraph`,
  `majorityCChromaticNum_diamondRingGraph_three`, `exists_connected_cubic_majorityCChromaticNum_eq`.
- **Petersen graph**: `majorityCChromaticNum_petersenGraph` ($\overline{\chi}_{\geqslant}(P) = 2$).

## Source correspondence

Corresponds to Section 3.2 (lines 629–757) of `arXiv:2604.20752`:
- Petersen graph (line 629): `majorityCChromaticNum_petersenGraph`.
- Triangle and diamond rigidity in cubic graphs (lines 640–641):
  `triangle_monochromatic_of_cubic`, `diamond_monochromatic_of_cubic`,
  `pairwiseDisjoint_diamondSetFinset`.
- Upper bound and $(\mathrm{claw}, K_4)$-free exact formula (`prop:cubic`, lines 631–642):
  `three_mul_majorityCChromaticNum_le_card_sub_diamondCount`,
  `majorityCChromaticNum_le_card_sub_diamondCount_div`,
  `majorityCChromaticNum_of_cubic_clawFree_cliqueFree`.
- Family $\mathcal{G}$ and `fig:three-diamonds` (lines 644–698):
  `diamondRingGraph` and its structural and chromatic evaluations.
- Realization corollary (lines 755–757):
  `exists_connected_cubic_majorityCChromaticNum_eq`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_20752

open SimpleGraph

/-! ### Induced Diamonds and Rigidity in Cubic Graphs -/

section DiamondAndTriangleRigidity

/-- The finset of `4`-element vertex subsets of `G` whose induced subgraph is isomorphic to
`SimpleGraph.diamondGraph`. -/
noncomputable def diamondSetFinset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) :=
  let _ := Classical.decEq V
  let _ := Classical.decPred
    (fun S : Finset V ↦ S.card = 4 ∧ Nonempty (G.induce (S : Set V) ≃g diamondGraph))
  Finset.univ.filter fun S : Finset V ↦
    S.card = 4 ∧ Nonempty (G.induce (S : Set V) ≃g diamondGraph)

/-- Definitional expansion of `diamondSetFinset`. -/
theorem diamondSetFinset_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    diamondSetFinset G =
      (let _ := Classical.decEq V
      let _ := Classical.decPred
        (fun S : Finset V ↦ S.card = 4 ∧ Nonempty (G.induce (S : Set V) ≃g diamondGraph))
      Finset.univ.filter fun S : Finset V ↦
        S.card = 4 ∧ Nonempty (G.induce (S : Set V) ≃g diamondGraph)) :=
  rfl

/-- Membership characterization for `diamondSetFinset`. -/
@[simp, grind =]
theorem mem_diamondSetFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} :
    S ∈ diamondSetFinset G ↔ S.card = 4 ∧ Nonempty (G.induce (S : Set V) ≃g diamondGraph) := by
  unfold diamondSetFinset
  simp

/-- The number of induced diamond subgraphs in a finite simple graph `G`. -/
noncomputable def diamondCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (diamondSetFinset G).card

/-- Definitional expansion of `diamondCount`. -/
theorem diamondCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    diamondCount G = (diamondSetFinset G).card :=
  rfl

private lemma map_mem_diamondSetFinset {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {S : Finset V}
    (hS : S ∈ diamondSetFinset G) :
    S.map e.toEquiv.toEmbedding ∈ diamondSetFinset H := by
  classical
  obtain ⟨hcard, ⟨iso⟩⟩ := mem_diamondSetFinset_iff.mp hS
  rw [mem_diamondSetFinset_iff, Finset.card_map]
  let T : Finset W := S.map e.toEquiv.toEmbedding
  let eS : (S : Set V) ≃ (T : Set W) :=
    { toFun := fun x ↦ ⟨e x.1, by simp [T]⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
        exact (e.eq_symm_apply.mpr hxy) ▸ hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  exact ⟨hcard, ⟨RelIso.symm { toEquiv := eS, map_rel_iff' := e.map_adj_iff } |>.trans iso⟩⟩

/-- Graph isomorphisms preserve `diamondCount`. -/
theorem Iso.diamondCount_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : diamondCount G = diamondCount H := by
  classical
  rw [diamondCount_def, diamondCount_def]
  refine Finset.card_bij (fun S _ ↦ S.map e.toEquiv.toEmbedding)
    (fun S hS ↦ map_mem_diamondSetFinset e hS) (fun _ _ _ _ h ↦ Finset.map_inj.mp h)
    (fun T hT ↦ ?_)
  refine ⟨T.map e.symm.toEquiv.toEmbedding, map_mem_diamondSetFinset e.symm hT, ?_⟩
  ext w
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  constructor
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
  · intro hw; exact ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩

private lemma card_neighborFinset_eq_of_isRegularOfDegree {V : Type*}
    {G : SimpleGraph V} (inst₁ : G.LocallyFinite) {d : ℕ}
    (hreg : @SimpleGraph.IsRegularOfDegree V G inst₁ d)
    (v : V) (inst₂ : Fintype (G.neighborSet v)) :
    @Finset.card V (@SimpleGraph.neighborFinset V G v inst₂) = d := by
  rw [@SimpleGraph.card_neighborFinset_eq_degree V G v inst₂,
    ← @SimpleGraph.ncard_neighborSet V G v inst₂,
    @SimpleGraph.ncard_neighborSet V G v (inst₁ v)]
  exact hreg v

private lemma eq_of_ne_adj_in_cubic_majority {V α : Type*} {G : SimpleGraph V}
    (inst : G.LocallyFinite) (hreg : @SimpleGraph.IsRegularOfDegree V G inst 3)
    {φ : V → α} (hφ : IsMajorityCColoring G φ)
    {x y z : V} (hyz : y ≠ z) (hxy : G.Adj x y) (hxz : G.Adj x z) (hcol : φ y ≠ φ x) :
    φ z = φ x := by
  classical
  let _ := inst
  by_contra hz
  have hsub : {u ∈ G.neighborFinset x | φ u = φ x} ⊆ G.neighborFinset x \ {y, z} := by
    intro u hu
    obtain ⟨hu_adj, hu_col⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_sdiff.mpr ⟨hu_adj, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact hcol hu_col
    · exact hz hu_col
  have hy_mem : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
  have hz_mem : z ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxz
  have hpair_sub : {y, z} ⊆ G.neighborFinset x := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hy_mem
    · rw [Finset.mem_singleton.mp hu']
      exact hz_mem
  have hcard_sdiff : #(G.neighborFinset x \ {y, z}) = 1 := by
    have hsum := Finset.card_sdiff_add_card_inter (G.neighborFinset x) {y, z}
    rw [Finset.inter_eq_right.mpr hpair_sub, Finset.card_pair hyz,
      card_neighborFinset_eq_of_isRegularOfDegree inst hreg x _] at hsum
    omega
  have hmaj := isMajorityCColoring_iff.mp hφ x
  have hnc_deg : (G.neighborSet x).ncard = 3 := by
    rw [@SimpleGraph.ncard_neighborSet V G x (inst x)]
    exact hreg x
  have hnc_filt : (G.neighborSet x ∩ {u : V | φ u = φ x}).ncard =
      #{u ∈ G.neighborFinset x | φ u = φ x} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  have hle : #{u ∈ G.neighborFinset x | φ u = φ x} ≤ 1 :=
    (Finset.card_le_card hsub).trans_eq hcard_sdiff
  omega

/-- In a `3`-regular graph, every triangle is monochromatic under any majority $C$-coloring. -/
theorem triangle_monochromatic_of_cubic {V : Type*} {G : SimpleGraph V}
    [inst : G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) {α : Type*} {φ : V → α}
    (hφ : IsMajorityCColoring G φ) {u v w : V}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hadj_uv : G.Adj u v) (hadj_vw : G.Adj v w) (hadj_uw : G.Adj u w) :
    φ u = φ v ∧ φ v = φ w ∧ φ u = φ w := by
  have huv_eq : φ u = φ v := by
    by_contra hne
    have hwu : φ w = φ u :=
      eq_of_ne_adj_in_cubic_majority inst hreg hφ hvw hadj_uv hadj_uw (Ne.symm hne)
    have hwv : φ w = φ v :=
      eq_of_ne_adj_in_cubic_majority inst hreg hφ huw hadj_uv.symm hadj_vw hne
    exact hne (hwu.symm.trans hwv)
  have hvw_eq : φ v = φ w := by
    by_contra hne
    have huv' : φ u = φ v :=
      eq_of_ne_adj_in_cubic_majority inst hreg hφ huw.symm hadj_vw hadj_uv.symm (Ne.symm hne)
    have huw' : φ u = φ w :=
      eq_of_ne_adj_in_cubic_majority inst hreg hφ huv.symm hadj_vw.symm hadj_uw.symm hne
    exact hne (huv'.symm.trans huw')
  exact ⟨huv_eq, hvw_eq, huv_eq.trans hvw_eq⟩

/-- In a finite `3`-regular graph, every induced diamond `S ∈ diamondSetFinset G` is
monochromatic under any majority $C$-coloring. -/
theorem diamond_monochromatic_of_cubic {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) {α : Type*} {φ : V → α}
    (hφ : IsMajorityCColoring G φ) {S : Finset V} (hS : S ∈ diamondSetFinset G) :
    ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → φ u = φ v := by
  obtain ⟨_, ⟨e⟩⟩ := mem_diamondSetFinset_iff.mp hS
  let v₁ : V := (e.symm 1).1
  have hne : ∀ {a b : Fin 4}, a ≠ b → (e.symm a).1 ≠ (e.symm b).1 := fun hab h ↦
    hab (e.symm.injective (Subtype.ext h))
  have hadj : ∀ {a b : Fin 4}, diamondGraph.Adj a b → G.Adj (e.symm a).1 (e.symm b).1 :=
    fun hab ↦ e.symm.map_adj_iff.mpr hab
  have htri1 := triangle_monochromatic_of_cubic hreg hφ
    (hne (by decide : (0 : Fin 4) ≠ 1)) (hne (by decide : (1 : Fin 4) ≠ 2))
    (hne (by decide : (0 : Fin 4) ≠ 2))
    (hadj (by decide)) (hadj (by decide)) (hadj (by decide))
  have htri2 := triangle_monochromatic_of_cubic hreg hφ
    (hne (by decide : (1 : Fin 4) ≠ 2)) (hne (by decide : (2 : Fin 4) ≠ 3))
    (hne (by decide : (1 : Fin 4) ≠ 3))
    (hadj (by decide)) (hadj (by decide)) (hadj (by decide))
  have hcol_all : ∀ u ∈ S, φ u = φ v₁ := fun u hu ↦ by
    have hval : u = (e.symm (e ⟨u, hu⟩)).1 :=
      (congrArg Subtype.val (e.symm_apply_apply ⟨u, hu⟩)).symm
    rw [hval]
    generalize e ⟨u, hu⟩ = i
    fin_cases i
    · exact htri1.1
    · rfl
    · exact htri1.2.1.symm
    · exact htri2.2.2.symm
  intro u v hu hv
  exact (hcol_all u hu).trans (hcol_all v hv).symm

private lemma eq_insert_neighborFinset_of_diamond_spine {V : Type*}
    {G : SimpleGraph V} (inst : G.LocallyFinite) (hreg : @SimpleGraph.IsRegularOfDegree V G inst 3)
    [DecidableEq V] {S : Finset V} (hcard : S.card = 4)
    (e : G.induce (S : Set V) ≃g diamondGraph) {i : Fin 4} (hi : i = 1 ∨ i = 2) :
    S = insert (e.symm i).1 (G.neighborFinset (e.symm i).1) := by
  let v : V := (e.symm i).1
  have hv_mem : v ∈ S := (e.symm i).2
  have hcard_er : (S.erase v).card = 3 := by
    rw [Finset.card_erase_of_mem hv_mem, hcard]
  have hsub_nb : S.erase v ⊆ G.neighborFinset v := by
    intro x hx
    obtain ⟨hx_ne, hx_mem⟩ := Finset.mem_erase.mp hx
    rw [SimpleGraph.mem_neighborFinset]
    have hsne : (⟨x, hx_mem⟩ : (S : Set V)) ≠ e.symm i := fun h ↦
      hx_ne (congrArg Subtype.val h)
    have hene : e ⟨x, hx_mem⟩ ≠ i := fun h ↦
      hsne (e.eq_symm_apply.mpr h)
    have hadj_dia : diamondGraph.Adj i (e ⟨x, hx_mem⟩) := by
      generalize e ⟨x, hx_mem⟩ = j at hene ⊢
      rcases hi with rfl | rfl <;> fin_cases j <;> simp_all
    have hadj_ind : (G.induce (S : Set V)).Adj (e.symm i) ⟨x, hx_mem⟩ := by
      rw [← e.map_adj_iff, e.apply_symm_apply]
      exact hadj_dia
    exact hadj_ind
  have heq_nb : S.erase v = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub_nb
      (by rw [card_neighborFinset_eq_of_isRegularOfDegree inst hreg v _, hcard_er])
  rw [← heq_nb, Finset.insert_erase hv_mem]

private lemma spine_subset_neighborFinset_of_end {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {S : Finset V}
    (e : G.induce (S : Set V) ≃g diamondGraph) {x : V} (hx : x ∈ S)
    (hxP : x ∉ ({(e.symm 1).1, (e.symm 2).1} : Finset V)) :
    ({(e.symm 1).1, (e.symm 2).1} : Finset V) ⊆ G.neighborFinset x := by
  have hloc : e ⟨x, hx⟩ = 0 ∨ e ⟨x, hx⟩ = 3 := by
    generalize hi : e ⟨x, hx⟩ = i
    have hx_eq : x = (e.symm i).1 :=
      (congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)).symm.trans
        (congrArg (fun k ↦ (e.symm k).1) hi)
    fin_cases i
    · exact Or.inl rfl
    · exact absurd (hx_eq ▸ Finset.mem_insert_self _ _) hxP
    · exact absurd (hx_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hxP
    · exact Or.inr rfl
  have hx_eq : (⟨x, hx⟩ : (S : Set V)) = e.symm (e ⟨x, hx⟩) := (e.symm_apply_apply _).symm
  intro u hu
  rw [SimpleGraph.mem_neighborFinset]
  rcases Finset.mem_insert.mp hu with rfl | hu'
  · have h_ind : (G.induce (S : Set V)).Adj (e.symm (e ⟨x, hx⟩)) (e.symm 1) := by
      rw [← e.map_adj_iff, e.apply_symm_apply, e.apply_symm_apply]
      rcases hloc with h0 | h3
      · simp [h0]
      · simp [h3]
    simpa [← hx_eq] using h_ind
  · rw [Finset.mem_singleton.mp hu']
    have h_ind : (G.induce (S : Set V)).Adj (e.symm (e ⟨x, hx⟩)) (e.symm 2) := by
      rw [← e.map_adj_iff, e.apply_symm_apply, e.apply_symm_apply]
      rcases hloc with h0 | h3
      · simp [h0]
      · simp [h3]
    simpa [← hx_eq] using h_ind

private lemma spine_inter_of_spine_and_end {V : Type*}
    {G : SimpleGraph V} (inst : G.LocallyFinite) (hreg : @SimpleGraph.IsRegularOfDegree V G inst 3)
    [DecidableEq V] {S₁ S₂ : Finset V} (hcard₁ : S₁.card = 4)
    (e₁ : G.induce (S₁ : Set V) ≃g diamondGraph) (e₂ : G.induce (S₂ : Set V) ≃g diamondGraph)
    {x : V} (hx₂ : x ∈ S₂)
    (hxP₁ : x ∈ ({(e₁.symm 1).1, (e₁.symm 2).1} : Finset V))
    (hxP₂ : x ∉ ({(e₂.symm 1).1, (e₂.symm 2).1} : Finset V)) :
    (({(e₁.symm 1).1, (e₁.symm 2).1} : Finset V) ∩
      {(e₂.symm 1).1, (e₂.symm 2).1}).Nonempty := by
  let p₁₁ : V := (e₁.symm 1).1
  let p₁₂ : V := (e₁.symm 2).1
  let p₂₁ : V := (e₂.symm 1).1
  let p₂₂ : V := (e₂.symm 2).1
  have hP₂_ne : p₂₁ ≠ p₂₂ := fun h ↦ absurd (e₂.symm.injective (Subtype.ext h)) (by decide)
  have hP₂_adj : G.Adj p₂₁ p₂₂ := e₂.symm.map_adj_iff.mpr (by decide)
  have hnb₂ : ({p₂₁, p₂₂} : Finset V) ⊆ G.neighborFinset x :=
    spine_subset_neighborFinset_of_end e₂ hx₂ hxP₂
  have hnot_adj₀₃ : ¬ G.Adj (e₁.symm 0).1 (e₁.symm 3).1 := by
    change ¬ (G.induce (S₁ : Set V)).Adj (e₁.symm 0) (e₁.symm 3)
    rw [← e₁.map_adj_iff, e₁.apply_symm_apply, e₁.apply_symm_apply]
    decide
  have hS₁_eq : ∀ {i : Fin 4}, (i = 1 ∨ i = 2) → x = (e₁.symm i).1 →
      S₁ = insert x (G.neighborFinset x) := fun hi hxi ↦ by
    rw [hxi]
    exact eq_insert_neighborFinset_of_diamond_spine inst hreg hcard₁ e₁ hi
  have mem_end_pair_of_not_spine : ∀ {i j : Fin 4}, (i = 1 ∨ i = 2) → (j = 1 ∨ j = 2) →
      i ≠ j → x = (e₁.symm i).1 → (e₁.symm j).1 ∉ ({p₂₁, p₂₂} : Finset V) →
      ∀ u ∈ ({p₂₁, p₂₂} : Finset V), u ∈ ({(e₁.symm 0).1, (e₁.symm 3).1} : Finset V) := by
    intro i j hi hj hij hxi hj_not u hu
    have hu_S₁ : u ∈ S₁ := hS₁_eq hi hxi ▸ Finset.mem_insert_of_mem (hnb₂ hu)
    have hval : u = (e₁.symm (e₁ ⟨u, hu_S₁⟩)).1 :=
      (congrArg Subtype.val (e₁.symm_apply_apply ⟨u, hu_S₁⟩)).symm
    generalize hk : e₁ ⟨u, hu_S₁⟩ = k
    fin_cases k
    · rw [hval, hk]; exact Finset.mem_insert_self _ _
    · exfalso
      have hpeq : u = (e₁.symm 1).1 := hval.trans (congrArg (fun m ↦ (e₁.symm m).1) hk)
      rcases hi with rfl | rfl
      · exact hxP₂ (by rw [hxi, ← hpeq]; exact hu)
      · have hj1 : j = 1 := hj.resolve_right (fun h ↦ hij h.symm)
        exact hj_not (by rw [hj1, ← hpeq]; exact hu)
    · exfalso
      have hpeq : u = (e₁.symm 2).1 := hval.trans (congrArg (fun m ↦ (e₁.symm m).1) hk)
      rcases hi with rfl | rfl
      · have hj2 : j = 2 := hj.resolve_left (fun h ↦ hij h.symm)
        exact hj_not (by rw [hj2, ← hpeq]; exact hu)
      · exact hxP₂ (by rw [hxi, ← hpeq]; exact hu)
    · rw [hval, hk]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have contra_end_pair : ∀ {i j : Fin 4}, (i = 1 ∨ i = 2) → (j = 1 ∨ j = 2) →
      i ≠ j → x = (e₁.symm i).1 → (e₁.symm j).1 ∈ ({p₂₁, p₂₂} : Finset V) := by
    intro i j hi hj hij hxi
    by_contra hj_not
    have hp₁ := mem_end_pair_of_not_spine hi hj hij hxi hj_not p₂₁ (Finset.mem_insert_self _ _)
    have hp₂ := mem_end_pair_of_not_spine hi hj hij hxi hj_not p₂₂
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases Finset.mem_insert.mp hp₁ with h1 | h1 <;>
      rcases Finset.mem_insert.mp hp₂ with h2 | h2
    · exact hP₂_ne (h1.trans h2.symm)
    · rw [Finset.mem_singleton] at h2
      exact hnot_adj₀₃ (h1 ▸ h2 ▸ hP₂_adj)
    · rw [Finset.mem_singleton] at h1
      exact hnot_adj₀₃ (h1 ▸ h2 ▸ hP₂_adj.symm)
    · rw [Finset.mem_singleton] at h1 h2
      exact hP₂_ne (h1.trans h2.symm)
  rcases Finset.mem_insert.mp hxP₁ with hx1 | hx2
  · exact ⟨p₁₂, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      contra_end_pair (Or.inl rfl) (Or.inr rfl) (by decide) hx1⟩⟩
  · exact ⟨p₁₁, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,
      contra_end_pair (Or.inr rfl) (Or.inl rfl) (by decide) (Finset.mem_singleton.mp hx2)⟩⟩

/-- In a finite `3`-regular graph, distinct induced diamonds are pairwise vertex-disjoint. -/
theorem pairwiseDisjoint_diamondSetFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [inst : G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) :
    (diamondSetFinset G : Set (Finset V)).Pairwise Disjoint := by
  classical
  intro S₁ hS₁ S₂ hS₂ hne
  by_contra hnot
  rw [Finset.not_disjoint_iff] at hnot
  obtain ⟨x, hx₁, hx₂⟩ := hnot
  obtain ⟨hcard₁, ⟨e₁⟩⟩ := mem_diamondSetFinset_iff.mp hS₁
  obtain ⟨hcard₂, ⟨e₂⟩⟩ := mem_diamondSetFinset_iff.mp hS₂
  let P₁ : Finset V := {(e₁.symm 1).1, (e₁.symm 2).1}
  let P₂ : Finset V := {(e₂.symm 1).1, (e₂.symm 2).1}
  have hS₁_of_P₁ : ∀ u ∈ P₁, S₁ = insert u (G.neighborFinset u) := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact eq_insert_neighborFinset_of_diamond_spine inst hreg hcard₁ e₁ (Or.inl rfl)
    · rw [Finset.mem_singleton.mp hu']
      exact eq_insert_neighborFinset_of_diamond_spine inst hreg hcard₁ e₁ (Or.inr rfl)
  have hS₂_of_P₂ : ∀ u ∈ P₂, S₂ = insert u (G.neighborFinset u) := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact eq_insert_neighborFinset_of_diamond_spine inst hreg hcard₂ e₂ (Or.inl rfl)
    · rw [Finset.mem_singleton.mp hu']
      exact eq_insert_neighborFinset_of_diamond_spine inst hreg hcard₂ e₂ (Or.inr rfl)
  have hspine_inter : (P₁ ∩ P₂).Nonempty := by
    by_cases hxP₁ : x ∈ P₁
    · by_cases hxP₂ : x ∈ P₂
      · exact ⟨x, Finset.mem_inter.mpr ⟨hxP₁, hxP₂⟩⟩
      · exact spine_inter_of_spine_and_end inst hreg hcard₁ e₁ e₂ hx₂ hxP₁ hxP₂
    · by_cases hxP₂ : x ∈ P₂
      · obtain ⟨u, hu⟩ := spine_inter_of_spine_and_end inst hreg hcard₂ e₂ e₁ hx₁ hxP₂ hxP₁
        exact ⟨u, Finset.mem_inter.mpr (Finset.mem_inter.mp hu).symm⟩
      · have hnb₁ : P₁ ⊆ G.neighborFinset x := spine_subset_neighborFinset_of_end e₁ hx₁ hxP₁
        have hnb₂ : P₂ ⊆ G.neighborFinset x := spine_subset_neighborFinset_of_end e₂ hx₂ hxP₂
        have hP₁_ne : (e₁.symm 1).1 ≠ (e₁.symm 2).1 := fun h ↦
          absurd (e₁.symm.injective (Subtype.ext h)) (by decide)
        have hP₂_ne : (e₂.symm 1).1 ≠ (e₂.symm 2).1 := fun h ↦
          absurd (e₂.symm.injective (Subtype.ext h)) (by decide)
        by_contra hnone
        rw [Finset.not_nonempty_iff_eq_empty] at hnone
        have hdisj : Disjoint P₁ P₂ := Finset.disjoint_iff_inter_eq_empty.mpr hnone
        have hunion_sub : P₁ ∪ P₂ ⊆ G.neighborFinset x := Finset.union_subset hnb₁ hnb₂
        have hle := Finset.card_le_card hunion_sub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hP₁_ne, Finset.card_pair hP₂_ne,
          card_neighborFinset_eq_of_isRegularOfDegree inst hreg x _] at hle
        omega
  obtain ⟨u, hu⟩ := hspine_inter
  obtain ⟨hu₁, hu₂⟩ := Finset.mem_inter.mp hu
  exact hne ((hS₁_of_P₁ u hu₁).trans (hS₂_of_P₂ u hu₂).symm)

end DiamondAndTriangleRigidity

/-! ### Cubic Graph Bounds (`prop:cubic` (i)–(ii)) -/

section CubicBounds

private lemma card_biUnion_diamondSetFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) :
    #((diamondSetFinset G).biUnion id) = 4 * diamondCount G := by
  rw [Finset.card_biUnion (t := id) (fun S₁ hS₁ S₂ hS₂ hne ↦
    pairwiseDisjoint_diamondSetFinset hreg hS₁ hS₂ hne)]
  simp only [id_eq]
  have hsum : ∑ S ∈ diamondSetFinset G, #S = ∑ _S ∈ diamondSetFinset G, 4 :=
    Finset.sum_congr rfl fun S hS ↦ (mem_diamondSetFinset_iff.mp hS).1
  rw [hsum, Finset.sum_const, smul_eq_mul, diamondCount_def, mul_comm]

/-- Multiplicative upper bound for finite `3`-regular graphs:
`3 * majorityCChromaticNum G ≤ Fintype.card V - diamondCount G`. -/
theorem three_mul_majorityCChromaticNum_le_card_sub_diamondCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) [inst : G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) :
    3 * majorityCChromaticNum G ≤ Fintype.card V - diamondCount G := by
  classical
  obtain ⟨φ, hφ⟩ := exists_isMaxMajorityCColoring G
  let k := majorityCChromaticNum G
  let D : Finset V := (diamondSetFinset G).biUnion id
  have hD_card : #D = 4 * diamondCount G := card_biUnion_diamondSetFinset hreg
  have hD_le : 4 * diamondCount G ≤ Fintype.card V := by
    rw [← hD_card]
    exact Finset.card_le_univ D
  let C_D : Finset (Fin k) := D.image φ
  have hp_le_d : #C_D ≤ diamondCount G := by
    have himg : C_D = (diamondSetFinset G).biUnion (fun S ↦ S.image φ) := by
      ext c
      simp only [C_D, D, Finset.mem_image, Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨v, ⟨S, hS, hvS⟩, rfl⟩
        exact ⟨S, hS, v, hvS, rfl⟩
      · rintro ⟨S, hS, v, hvS, rfl⟩
        exact ⟨v, ⟨S, hS, hvS⟩, rfl⟩
    rw [himg]
    calc #((diamondSetFinset G).biUnion (fun S ↦ S.image φ))
        ≤ ∑ S ∈ diamondSetFinset G, #(S.image φ) := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ diamondSetFinset G, 1 := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          rw [Finset.card_le_one]
          intro c₁ hc₁ c₂ hc₂
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc₁
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc₂
          exact diamond_monochromatic_of_cubic hreg hφ.2 hS hu hv
      _ = diamondCount G := by simp [diamondCount_def]
  let remColors : Finset (Fin k) := Finset.univ \ C_D
  have hk_split : majorityCChromaticNum G = #C_D + #remColors := by
    have hsum := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) C_D
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hsum
    change #remColors + #C_D = k at hsum
    change k = #C_D + #remColors
    omega
  have hclass_sub : ∀ c ∈ remColors, (Finset.univ.filter fun v : V ↦ φ v = c) ⊆
      Finset.univ \ D := by
    intro c hc v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hvD
    exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_image.mpr ⟨v, hvD, hv⟩)
  have hclass_ge : ∀ c ∈ remColors, 3 ≤ #(Finset.univ.filter fun v : V ↦ φ v = c) := by
    intro c _
    obtain ⟨v, _, hv⟩ := hφ.card_colorClass_ge c
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      card_neighborFinset_eq_of_isRegularOfDegree inst hreg v _] at hv
    change (3 + 1) / 2 + 1 ≤ #(Finset.univ.filter fun u : V ↦ φ u = c) at hv
    omega
  have hdisj_classes : (remColors : Set (Fin k)).Pairwise
      (fun c₁ c₂ ↦ Disjoint (Finset.univ.filter fun v : V ↦ φ v = c₁)
        (Finset.univ.filter fun v : V ↦ φ v = c₂)) := by
    intro c₁ _ c₂ _ hc
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 := (Finset.mem_filter.mp hv₁).2
    have h2 := (Finset.mem_filter.mp hv₂).2
    exact hc (h1.symm.trans h2)
  have hunion_sub : remColors.biUnion (fun c ↦ Finset.univ.filter fun v : V ↦ φ v = c) ⊆
      Finset.univ \ D := by
    rw [Finset.biUnion_subset]
    exact hclass_sub
  have hrem_bound : 3 * #remColors ≤ Fintype.card V - 4 * diamondCount G := by
    have hcard_sdiff : #(Finset.univ \ D) = Fintype.card V - 4 * diamondCount G := by
      have hsum := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) D
      rw [Finset.univ_inter, Finset.card_univ, hD_card] at hsum
      omega
    calc 3 * #remColors
        = ∑ _c ∈ remColors, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ remColors, #(Finset.univ.filter fun v : V ↦ φ v = c) :=
          Finset.sum_le_sum hclass_ge
      _ = #(remColors.biUnion (fun c ↦ Finset.univ.filter fun v : V ↦ φ v = c)) :=
          (Finset.card_biUnion hdisj_classes).symm
      _ ≤ #(Finset.univ \ D) := Finset.card_le_card hunion_sub
      _ = Fintype.card V - 4 * diamondCount G := hcard_sdiff
  omega

/-- Floor-division upper bound for finite `3`-regular graphs:
`majorityCChromaticNum G ≤ (Fintype.card V - diamondCount G) / 3`. -/
theorem majorityCChromaticNum_le_card_sub_diamondCount_div {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) :
    majorityCChromaticNum G ≤ (Fintype.card V - diamondCount G) / 3 := by
  have h := three_mul_majorityCChromaticNum_le_card_sub_diamondCount G hreg
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 3)]
  omega

private lemma exists_adj_in_neighborFinset_of_clawFree {V : Type*}
    {G : SimpleGraph V} (inst : G.LocallyFinite) (hreg : @SimpleGraph.IsRegularOfDegree V G inst 3)
    (hclaw : G.IsClawFree) (v : V) :
    ∃ x ∈ G.neighborFinset v, ∃ y ∈ G.neighborFinset v, G.Adj x y := by
  by_contra hnone
  push Not at hnone
  have hind : G.IsNIndepSet 3 (G.neighborFinset v) :=
    ⟨fun x hx y hy _ ↦ hnone x hx y hy, card_neighborFinset_eq_of_isRegularOfDegree inst hreg v _⟩
  exact hclaw v (by simp) hind

private lemma not_path_two_in_neighborFinset_of_not_mem_diamonds {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hk4 : G.CliqueFree 4) {v : V}
    (hv : v ∉ (let _ := Classical.decEq V; (diamondSetFinset G).biUnion id))
    {x y z : V} (hvx : G.Adj v x) (hvy : G.Adj v y) (hvz : G.Adj v z)
    (hxy_ne : x ≠ y) (hyz_ne : y ≠ z) (hxz_ne : x ≠ z)
    (hxy : G.Adj x y) (hyz : G.Adj y z) : False := by
  classical
  have hvx_ne : v ≠ x := hvx.ne
  have hvy_ne : v ≠ y := hvy.ne
  have hvz_ne : v ≠ z := hvz.ne
  by_cases hxz : G.Adj x z
  · have hcl : G.IsNClique 4 ({v, x, y, z} : Finset V) := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hab
          | exact hvx | exact hvy | exact hvz
          | exact hvx.symm | exact hxy | exact hxz
          | exact hvy.symm | exact hxy.symm | exact hyz
          | exact hvz.symm | exact hxz.symm | exact hyz.symm
      · rw [Finset.card_insert_of_notMem (by simp [hvx_ne, hvy_ne, hvz_ne]),
          Finset.card_insert_of_notMem (by simp [hxy_ne, hxz_ne]), Finset.card_pair hyz_ne]
    exact hk4 _ hcl
  · have hzx : ¬ G.Adj z x := fun h ↦ hxz h.symm
    let S : Finset V := {v, x, y, z}
    have hcard : S.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hvx_ne, hvy_ne, hvz_ne]),
        Finset.card_insert_of_notMem (by simp [hxy_ne, hxz_ne]), Finset.card_pair hyz_ne]
    let f : Fin 4 → (S : Set V)
      | 0 => ⟨x, by simp [S]⟩
      | 1 => ⟨v, by simp [S]⟩
      | 2 => ⟨y, by simp [S]⟩
      | 3 => ⟨z, by simp [S]⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hval : (f a).1 = (f b).1 := congrArg Subtype.val hab
      fin_cases a <;> fin_cases b <;> dsimp [f] at hval
      all_goals first
        | rfl
        | exact absurd hval hvx_ne.symm | exact absurd hval hvx_ne
        | exact absurd hval hvy_ne.symm | exact absurd hval hvy_ne
        | exact absurd hval hvz_ne.symm | exact absurd hval hvz_ne
        | exact absurd hval hxy_ne | exact absurd hval hxy_ne.symm
        | exact absurd hval hxz_ne | exact absurd hval hxz_ne.symm
        | exact absurd hval hyz_ne | exact absurd hval hyz_ne.symm
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard]⟩
    let eqv : Fin 4 ≃ (S : Set V) := Equiv.ofBijective f hf_bij
    let iso : diamondGraph ≃g G.induce (S : Set V) :=
      { toEquiv := eqv
        map_rel_iff' := by
          intro a b
          change (G.induce (S : Set V)).Adj (f a) (f b) ↔ diamondGraph.Adj a b
          fin_cases a <;> fin_cases b <;>
            simp [f, hvx, hvx.symm, hvy, hvy.symm, hvz, hvz.symm, hxy, hxy.symm,
              hyz, hyz.symm, hxz, hzx] }
    have hS_mem : S ∈ diamondSetFinset G := mem_diamondSetFinset_iff.mpr ⟨hcard, ⟨iso.symm⟩⟩
    exact hv (Finset.mem_biUnion.mpr ⟨S, hS_mem, by simp [S]⟩)

private lemma neighbors_not_mem_diamonds_of_triangle_vertex {V : Type*} [Fintype V]
    {G : SimpleGraph V} (inst : G.LocallyFinite) (hreg : @SimpleGraph.IsRegularOfDegree V G inst 3)
    {v x y : V} (hv : v ∉ (let _ := Classical.decEq V; (diamondSetFinset G).biUnion id))
    (hx : G.Adj v x) (hy : G.Adj v y) (hxy : G.Adj x y) :
    x ∉ (let _ := Classical.decEq V; (diamondSetFinset G).biUnion id) := by
  classical
  intro hxD
  obtain ⟨S, hS, hxS⟩ := Finset.mem_biUnion.mp hxD
  obtain ⟨hcard, ⟨e⟩⟩ := mem_diamondSetFinset_iff.mp hS
  have hnb_sub : ∀ {i : Fin 4}, (i = 1 ∨ i = 2) → G.neighborFinset (e.symm i).1 ⊆ S := by
    intro i hi w hw
    have hS_eq := eq_insert_neighborFinset_of_diamond_spine inst hreg hcard e hi
    exact hS_eq ▸ Finset.mem_insert_of_mem hw
  have contra_end : ∀ {i : Fin 4}, (i = 0 ∨ i = 3) → e ⟨x, hxS⟩ = i → False := by
    intro i hi hloc
    have hx_eq : x = (e.symm i).1 :=
      (congrArg Subtype.val (e.symm_apply_apply ⟨x, hxS⟩)).symm.trans
        (congrArg (fun k ↦ (e.symm k).1) hloc)
    have hp1 : (e.symm 1).1 ∈ G.neighborFinset x := by
      rw [SimpleGraph.mem_neighborFinset, hx_eq]
      refine e.symm.map_adj_iff.mpr ?_
      rcases hi with rfl | rfl <;> decide
    have hp2 : (e.symm 2).1 ∈ G.neighborFinset x := by
      rw [SimpleGraph.mem_neighborFinset, hx_eq]
      refine e.symm.map_adj_iff.mpr ?_
      rcases hi with rfl | rfl <;> decide
    have hp_ne : (e.symm 1).1 ≠ (e.symm 2).1 := fun h ↦
      absurd (e.symm.injective (Subtype.ext h)) (by decide)
    have hv_mem : v ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hx.symm
    have hy_mem : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy
    have hv_notS : v ∉ S := fun hvS ↦ hv (Finset.mem_biUnion.mpr ⟨S, hS, hvS⟩)
    have hv_ne1 : v ≠ (e.symm 1).1 := fun h ↦ hv_notS (h ▸ (e.symm 1).2)
    have hv_ne2 : v ≠ (e.symm 2).1 := fun h ↦ hv_notS (h ▸ (e.symm 2).2)
    have hsub3 : {v, (e.symm 1).1, (e.symm 2).1} ⊆ G.neighborFinset x := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hv_mem
      · rcases Finset.mem_insert.mp hw' with rfl | hw''
        · exact hp1
        · rw [Finset.mem_singleton.mp hw'']; exact hp2
    have hcard3 : ({v, (e.symm 1).1, (e.symm 2).1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hv_ne1, hv_ne2]), Finset.card_pair hp_ne]
    have heq_nb : G.neighborFinset x = {v, (e.symm 1).1, (e.symm 2).1} :=
      (Finset.eq_of_subset_of_card_le hsub3
        (by rw [hcard3, card_neighborFinset_eq_of_isRegularOfDegree inst hreg x _])).symm
    have hy_in : y ∈ ({v, (e.symm 1).1, (e.symm 2).1} : Finset V) := heq_nb ▸ hy_mem
    rcases Finset.mem_insert.mp hy_in with rfl | hy'
    · exact hy.ne rfl
    · rcases Finset.mem_insert.mp hy' with hy1 | hy2
      · exact hv_notS (hnb_sub (Or.inl rfl)
          ((SimpleGraph.mem_neighborFinset _ _ _).mpr (hy1 ▸ hy.symm)))
      · rw [Finset.mem_singleton] at hy2
        exact hv_notS (hnb_sub (Or.inr rfl)
          ((SimpleGraph.mem_neighborFinset _ _ _).mpr (hy2 ▸ hy.symm)))
  generalize hi : e ⟨x, hxS⟩ = i
  fin_cases i
  · exact contra_end (Or.inl rfl) hi
  · have hx_eq : x = (e.symm 1).1 :=
      (congrArg Subtype.val (e.symm_apply_apply ⟨x, hxS⟩)).symm.trans
        (congrArg (fun k ↦ (e.symm k).1) hi)
    exact hv (Finset.mem_biUnion.mpr ⟨S, hS, hnb_sub (Or.inl rfl)
      ((SimpleGraph.mem_neighborFinset _ _ _).mpr (hx_eq ▸ hx.symm))⟩)
  · have hx_eq : x = (e.symm 2).1 :=
      (congrArg Subtype.val (e.symm_apply_apply ⟨x, hxS⟩)).symm.trans
        (congrArg (fun k ↦ (e.symm k).1) hi)
    exact hv (Finset.mem_biUnion.mpr ⟨S, hS, hnb_sub (Or.inr rfl)
      ((SimpleGraph.mem_neighborFinset _ _ _).mpr (hx_eq ▸ hx.symm))⟩)
  · exact contra_end (Or.inr rfl) hi

private lemma unique_threeClique_of_not_mem_diamonds {V : Type*} [Fintype V]
    {G : SimpleGraph V} (inst : G.LocallyFinite) (hreg : @SimpleGraph.IsRegularOfDegree V G inst 3)
    (hk4 : G.CliqueFree 4) {v : V}
    (hv : v ∉ (let _ := Classical.decEq V; (diamondSetFinset G).biUnion id))
    {T₁ T₂ : Finset V} (hT₁ : G.IsNClique 3 T₁) (hT₂ : G.IsNClique 3 T₂)
    (hv₁ : v ∈ T₁) (hv₂ : v ∈ T₂) : T₁ = T₂ := by
  classical
  have two_of_three_clique : ∀ {T : Finset V}, G.IsNClique 3 T → v ∈ T →
      ∃ a b : V, a ∈ G.neighborFinset v ∧ b ∈ G.neighborFinset v ∧ a ≠ b ∧ G.Adj a b ∧
        T = {v, a, b} := by
    intro T hT hvT
    obtain ⟨a, b, hab_ne, hT_er⟩ := Finset.card_eq_two.mp
      (by rw [Finset.card_erase_of_mem hvT, hT.2])
    have ha_er : a ∈ T.erase v := by rw [hT_er]; simp
    have hb_er : b ∈ T.erase v := by rw [hT_er]; simp
    have haT : a ∈ T := Finset.erase_subset v T ha_er
    have hbT : b ∈ T := Finset.erase_subset v T hb_er
    have hva_ne : v ≠ a := (Finset.mem_erase.mp ha_er).1.symm
    have hvb_ne : v ≠ b := (Finset.mem_erase.mp hb_er).1.symm
    refine ⟨a, b, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hT.1 hvT haT hva_ne),
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (hT.1 hvT hbT hvb_ne), hab_ne,
      hT.1 haT hbT hab_ne, ?_⟩
    rw [← Finset.insert_erase hvT, hT_er]
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁_ne, hab₁, rfl⟩ := two_of_three_clique hT₁ hv₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂_ne, hab₂, rfl⟩ := two_of_three_clique hT₂ hv₂
  have contra_not_mem : ∀ {p q r s : V},
      p ∈ G.neighborFinset v → q ∈ G.neighborFinset v →
      r ∈ G.neighborFinset v → s ∈ G.neighborFinset v →
      p ≠ q → r ≠ s → G.Adj p q → G.Adj r s → p ∉ ({r, s} : Finset V) → False := by
    intro p q r s hp hq hr hs hpq_ne hrs_ne hpq hrs hp_not
    have hp_eq : p ≠ r ∧ p ≠ s := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hp_not
    have hq_in : q ∈ ({r, s} : Finset V) := by
      by_contra hq_not
      have hq_eq : q ≠ r ∧ q ≠ s := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hq_not
      have hsub4 : {p, q, r, s} ⊆ G.neighborFinset v := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hp
        · rcases Finset.mem_insert.mp hw' with rfl | hw''
          · exact hq
          · rcases Finset.mem_insert.mp hw'' with rfl | hw'''
            · exact hr
            · rw [Finset.mem_singleton.mp hw''']; exact hs
      have hcard4 : ({p, q, r, s} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hpq_ne, hp_eq.1, hp_eq.2]),
          Finset.card_insert_of_notMem (by simp [hq_eq.1, hq_eq.2]),
          Finset.card_pair hrs_ne]
      have hle := Finset.card_le_card hsub4
      rw [hcard4, card_neighborFinset_eq_of_isRegularOfDegree inst hreg v _] at hle
      omega
    have hvp : G.Adj v p := (SimpleGraph.mem_neighborFinset _ _ _).mp hp
    have hvq : G.Adj v q := (SimpleGraph.mem_neighborFinset _ _ _).mp hq
    have hvr : G.Adj v r := (SimpleGraph.mem_neighborFinset _ _ _).mp hr
    have hvs : G.Adj v s := (SimpleGraph.mem_neighborFinset _ _ _).mp hs
    rcases Finset.mem_insert.mp hq_in with rfl | hq_eq
    · exact not_path_two_in_neighborFinset_of_not_mem_diamonds hk4 hv hvp hvq hvs
        hpq_ne hrs_ne hp_eq.2 hpq hrs
    · rw [Finset.mem_singleton.mp hq_eq] at hpq hpq_ne hq hvq
      exact not_path_two_in_neighborFinset_of_not_mem_diamonds hk4 hv hvp hvq hvr
        hpq_ne hrs_ne.symm hp_eq.1 hpq hrs.symm
  have heq_pairs : ({a₁, b₁} : Finset V) = {a₂, b₂} := by
    by_contra hne_p
    have hex_three : a₁ ∉ ({a₂, b₂} : Finset V) ∨ b₁ ∉ ({a₂, b₂} : Finset V) := by
      by_contra hboth
      push Not at hboth
      have hsub : {a₁, b₁} ⊆ ({a₂, b₂} : Finset V) := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hboth.1
        · rw [Finset.mem_singleton.mp hu']; exact hboth.2
      exact hne_p (Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair hab₁_ne, Finset.card_pair hab₂_ne]))
    rcases hex_three with ha₁_not | hb₁_not
    · exact contra_not_mem ha₁ hb₁ ha₂ hb₂ hab₁_ne hab₂_ne hab₁ hab₂ ha₁_not
    · exact contra_not_mem hb₁ ha₁ ha₂ hb₂ hab₁_ne.symm hab₂_ne hab₁.symm hab₂ hb₁_not
  ext u
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | hu)
    · exact Or.inl rfl
    · have hum : u ∈ ({a₁, b₁} : Finset V) := by simpa using hu
      rw [heq_pairs] at hum
      exact Or.inr (by simpa using hum)
  · rintro (rfl | hu)
    · exact Or.inl rfl
    · have hum : u ∈ ({a₂, b₂} : Finset V) := by simpa using hu
      rw [← heq_pairs] at hum
      exact Or.inr (by simpa using hum)

private lemma exists_two_adj_diamondGraph (x : Fin 4) :
    ∃ j₁ j₂ : Fin 4, j₁ ≠ j₂ ∧ diamondGraph.Adj x j₁ ∧ diamondGraph.Adj x j₂ := by
  fin_cases x
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩
  · exact ⟨1, 2, by decide, by decide, by decide⟩

/-- Exact formula for `(claw, K₄)`-free cubic graphs: for every finite `(claw, K₄)`-free
`3`-regular graph `G`, `3 * majorityCChromaticNum G = Fintype.card V - diamondCount G` and
`majorityCChromaticNum G = (Fintype.card V - diamondCount G) / 3`. -/
theorem majorityCChromaticNum_of_cubic_clawFree_cliqueFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [inst : G.LocallyFinite] (hreg : G.IsRegularOfDegree 3)
    (hclaw : G.IsClawFree) (hk4 : G.CliqueFree 4) :
    3 * majorityCChromaticNum G = Fintype.card V - diamondCount G ∧
      majorityCChromaticNum G = (Fintype.card V - diamondCount G) / 3 := by
  classical
  let D : Finset V := (diamondSetFinset G).biUnion id
  let triFinset : Finset (Finset V) :=
    Finset.univ.filter fun T : Finset V ↦ G.IsNClique 3 T ∧ Disjoint T D
  have htri_disj : (triFinset : Set (Finset V)).Pairwise Disjoint := by
    intro T₁ hT₁ T₂ hT₂ hne
    by_contra hnot
    rw [Finset.not_disjoint_iff] at hnot
    obtain ⟨v, hv₁, hv₂⟩ := hnot
    obtain ⟨hc₁, hdisj₁⟩ := (Finset.mem_filter.mp hT₁).2
    obtain ⟨hc₂, _⟩ := (Finset.mem_filter.mp hT₂).2
    have hvD : v ∉ D := Finset.disjoint_left.mp hdisj₁ hv₁
    exact hne (unique_threeClique_of_not_mem_diamonds inst hreg hk4 hvD hc₁ hc₂ hv₁ hv₂)
  have hcol_disj : Disjoint (diamondSetFinset G) triFinset := by
    rw [Finset.disjoint_left]
    intro S hS hT
    have h4 := (mem_diamondSetFinset_iff.mp hS).1
    have h3 := (Finset.mem_filter.mp hT).2.1.2
    omega
  let P : Finset (Finset V) := diamondSetFinset G ∪ triFinset
  have hP_disj : (P : Set (Finset V)).Pairwise Disjoint := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    rcases Finset.mem_union.mp hQ₁ with hQ₁d | hQ₁t <;>
      rcases Finset.mem_union.mp hQ₂ with hQ₂d | hQ₂t
    · exact pairwiseDisjoint_diamondSetFinset hreg hQ₁d hQ₂d hne
    · have hsub : Q₁ ⊆ D := Finset.subset_biUnion_of_mem id hQ₁d
      exact Disjoint.mono_left hsub (Finset.mem_filter.mp hQ₂t).2.2.symm
    · have hsub : Q₂ ⊆ D := Finset.subset_biUnion_of_mem id hQ₂d
      exact (Disjoint.mono_left hsub (Finset.mem_filter.mp hQ₁t).2.2.symm).symm
    · exact htri_disj hQ₁t hQ₂t hne
  have hcov : ∀ v : V, ∃ Q ∈ P, v ∈ Q := fun v ↦ by
    by_cases hvD : v ∈ D
    · obtain ⟨S, hS, hvS⟩ := Finset.mem_biUnion.mp hvD
      exact ⟨S, Finset.mem_union_left _ hS, hvS⟩
    · obtain ⟨x, hx_nb, y, hy_nb, hxy⟩ :=
        exists_adj_in_neighborFinset_of_clawFree inst hreg hclaw v
      have hvx : G.Adj v x := (SimpleGraph.mem_neighborFinset _ _ _).mp hx_nb
      have hvy : G.Adj v y := (SimpleGraph.mem_neighborFinset _ _ _).mp hy_nb
      have hvx_ne : v ≠ x := hvx.ne
      have hvy_ne : v ≠ y := hvy.ne
      have hxy_ne : x ≠ y := hxy.ne
      let T : Finset V := {v, x, y}
      have hT_cl : G.IsNClique 3 T := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          all_goals first
            | exact absurd rfl hab | exact hvx | exact hvy
            | exact hvx.symm | exact hxy | exact hvy.symm | exact hxy.symm
        · rw [Finset.card_insert_of_notMem (by simp [hvx_ne, hvy_ne]), Finset.card_pair hxy_ne]
      have hx_not : x ∉ D :=
        neighbors_not_mem_diamonds_of_triangle_vertex inst hreg hvD hvx hvy hxy
      have hy_not : y ∉ D :=
        neighbors_not_mem_diamonds_of_triangle_vertex inst hreg hvD hvy hvx hxy.symm
      have hT_disj : Disjoint T D := by
        rw [Finset.disjoint_left]
        intro u hu
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      have hT_mem : T ∈ triFinset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_cl, hT_disj⟩
      exact ⟨T, Finset.mem_union_right _ hT_mem, by simp [T]⟩
  have hP_union : P.biUnion id = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact hcov v
  have hcard_V : Fintype.card V = 4 * diamondCount G + 3 * #triFinset := by
    calc Fintype.card V
        = #(Finset.univ : Finset V) := (Finset.card_univ).symm
      _ = #(P.biUnion id) := by rw [hP_union]
      _ = ∑ Q ∈ P, #Q := Finset.card_biUnion hP_disj
      _ = ∑ S ∈ diamondSetFinset G, #S + ∑ T ∈ triFinset, #T := Finset.sum_union hcol_disj
      _ = ∑ _S ∈ diamondSetFinset G, 4 + ∑ _T ∈ triFinset, 3 := by
          congr 1
          · exact Finset.sum_congr rfl fun S hS ↦ (mem_diamondSetFinset_iff.mp hS).1
          · exact Finset.sum_congr rfl fun T hT ↦ (Finset.mem_filter.mp hT).2.1.2
      _ = 4 * diamondCount G + 3 * #triFinset := by
          simp [Finset.sum_const, smul_eq_mul, diamondCount_def, mul_comm]
  have hP_card : #P = diamondCount G + #triFinset := by
    rw [Finset.card_union_of_disjoint hcol_disj, diamondCount_def]
  let partOf : V → Finset V := fun v ↦ (hcov v).choose
  have hpart_mem : ∀ v : V, partOf v ∈ P := fun v ↦ (hcov v).choose_spec.1
  have hmem_part : ∀ v : V, v ∈ partOf v := fun v ↦ (hcov v).choose_spec.2
  have hpart_eq : ∀ {v : V} {Q : Finset V}, Q ∈ P → v ∈ Q → partOf v = Q := by
    intro v Q hQP hvQ
    by_contra hne
    exact (Finset.disjoint_left.mp (hP_disj (hpart_mem v) hQP hne) (hmem_part v)) hvQ
  let e := P.equivFin
  let φ : V → Fin #P := fun v ↦ e ⟨partOf v, hpart_mem v⟩
  have hsurj : Function.Surjective φ := fun c ↦ by
    let Q := (e.symm c).1
    have hQP : Q ∈ P := (e.symm c).2
    have hQ_ne : Q.Nonempty := by
      rw [← Finset.card_pos]
      rcases Finset.mem_union.mp hQP with hS | hT
      · rw [(mem_diamondSetFinset_iff.mp hS).1]; decide
      · rw [(Finset.mem_filter.mp hT).2.1.2]; decide
    obtain ⟨v, hvQ⟩ := hQ_ne
    refine ⟨v, ?_⟩
    dsimp [φ]
    have hsub : (⟨partOf v, hpart_mem v⟩ : P) = e.symm c := Subtype.ext (hpart_eq hQP hvQ)
    rw [hsub, e.apply_symm_apply]
  have hmaj : IsMajorityCColoring G φ := by
    rw [isMajorityCColoring_iff]
    intro v
    have hnc_deg : (G.neighborSet v).ncard = 3 := by
      rw [@SimpleGraph.ncard_neighborSet V G v (inst v)]
      exact hreg v
    have h2 : 2 ≤ (G.neighborSet v ∩ {u : V | φ u = φ v}).ncard := by
      let Q := partOf v
      have hQP : Q ∈ P := hpart_mem v
      have hvQ : v ∈ Q := hmem_part v
      have hex2 : ∃ u₁ u₂ : V, u₁ ∈ Q ∧ u₂ ∈ Q ∧ u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ := by
        rcases Finset.mem_union.mp hQP with hS | hT
        · obtain ⟨_, ⟨iso⟩⟩ := mem_diamondSetFinset_iff.mp hS
          obtain ⟨j₁, j₂, hj_ne, hadj₁, hadj₂⟩ := exists_two_adj_diamondGraph (iso ⟨v, hvQ⟩)
          let u₁ := (iso.symm j₁).1
          let u₂ := (iso.symm j₂).1
          have hv_eq : (⟨v, hvQ⟩ : (Q : Set V)) = iso.symm (iso ⟨v, hvQ⟩) :=
            (iso.symm_apply_apply _).symm
          have h1 : (G.induce (Q : Set V)).Adj (iso.symm (iso ⟨v, hvQ⟩)) (iso.symm j₁) := by
            rw [← iso.map_adj_iff, iso.apply_symm_apply, iso.apply_symm_apply]
            exact hadj₁
          have h2 : (G.induce (Q : Set V)).Adj (iso.symm (iso ⟨v, hvQ⟩)) (iso.symm j₂) := by
            rw [← iso.map_adj_iff, iso.apply_symm_apply, iso.apply_symm_apply]
            exact hadj₂
          rw [← hv_eq] at h1 h2
          exact ⟨u₁, u₂, (iso.symm j₁).2, (iso.symm j₂).2, fun h ↦
            hj_ne (iso.symm.injective (Subtype.ext h)), h1, h2⟩
        · obtain ⟨hcl, hcard3⟩ := (Finset.mem_filter.mp hT).2.1
          obtain ⟨u₁, u₂, hu_ne, her⟩ := Finset.card_eq_two.mp
            (by rw [Finset.card_erase_of_mem hvQ, hcard3])
          have hu₁_er : u₁ ∈ Q.erase v := by rw [her]; simp
          have hu₂_er : u₂ ∈ Q.erase v := by rw [her]; simp
          have hu₁Q : u₁ ∈ Q := Finset.erase_subset v Q hu₁_er
          have hu₂Q : u₂ ∈ Q := Finset.erase_subset v Q hu₂_er
          exact ⟨u₁, u₂, hu₁Q, hu₂Q, hu_ne,
            hcl hvQ hu₁Q (Finset.mem_erase.mp hu₁_er).1.symm,
            hcl hvQ hu₂Q (Finset.mem_erase.mp hu₂_er).1.symm⟩
      obtain ⟨u₁, u₂, hu₁Q, hu₂Q, hu_ne, hadj₁, hadj₂⟩ := hex2
      have hsub2 : ({u₁, u₂} : Set V) ⊆ G.neighborSet v ∩ {u : V | φ u = φ v} := by
        intro u hu
        rcases hu with rfl | rfl
        · refine ⟨hadj₁, ?_⟩
          dsimp [φ]
          congr 1
          exact Subtype.ext (hpart_eq hQP hu₁Q)
        · refine ⟨hadj₂, ?_⟩
          dsimp [φ]
          congr 1
          exact Subtype.ext (hpart_eq hQP hu₂Q)
      calc 2
          = ({u₁, u₂} : Set V).ncard := (Set.ncard_pair hu_ne).symm
        _ ≤ (G.neighborSet v ∩ {u : V | φ u = φ v}).ncard := Set.ncard_le_ncard hsub2
    omega
  have hle_mc : #P ≤ majorityCChromaticNum G :=
    IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj, hmaj⟩
  have hmc_le := three_mul_majorityCChromaticNum_le_card_sub_diamondCount G hreg
  have hmul : 3 * majorityCChromaticNum G = Fintype.card V - diamondCount G := by omega
  refine ⟨hmul, ?_⟩
  rw [← hmul, Nat.mul_div_right _ (by decide : 0 < 3)]

end CubicBounds

/-! ### Family $\mathcal{G}$ (`fig:three-diamonds`) and Realization Corollary -/

section DiamondRingFamily

/-- The cubic diamond-ring graph `diamondRingGraph d` on `Fin d × Fin 4`: `d` disjoint copies of
`SimpleGraph.diamondGraph` linked cyclically by adding edges between `(i, 3)` and `(i + 1, 0)`
for every `i : Fin d`. -/
def diamondRingGraph (d : ℕ) : SimpleGraph (Fin d × Fin 4) where
  Adj u v :=
    (u.1 = v.1 ∧ diamondGraph.Adj u.2 v.2) ∨
      ((u.1.val + 1) % d = v.1.val ∧ u.2 = 3 ∧ v.2 = 0) ∨
      ((v.1.val + 1) % d = u.1.val ∧ v.2 = 3 ∧ u.2 = 0)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, hadj⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, hadj.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, hadj⟩ | ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩
    · exact diamondGraph.loopless.irrefl u.2 hadj
    · exact absurd (h2.symm.trans h3) (by decide)
    · exact absurd (h2.symm.trans h3) (by decide)⟩

/-- Definitional expansion of `diamondRingGraph`. -/
theorem diamondRingGraph_def (d : ℕ) :
    diamondRingGraph d =
      { Adj := fun (u v : Fin d × Fin 4) ↦
          (u.1 = v.1 ∧ diamondGraph.Adj u.2 v.2) ∨
            ((u.1.val + 1) % d = v.1.val ∧ u.2 = 3 ∧ v.2 = 0) ∨
            ((v.1.val + 1) % d = u.1.val ∧ v.2 = 3 ∧ u.2 = 0)
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨h1, hadj⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact Or.inl ⟨h1.symm, hadj.symm⟩
          · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
          · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
        loopless := ⟨fun u h ↦ by
          rcases h with ⟨_, hadj⟩ | ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩
          · exact diamondGraph.loopless.irrefl u.2 hadj
          · exact absurd (h2.symm.trans h3) (by decide)
          · exact absurd (h2.symm.trans h3) (by decide)⟩ } :=
  rfl

/-- Adjacency characterization of `diamondRingGraph`. -/
@[simp, grind =]
theorem diamondRingGraph_adj {d : ℕ} {u v : Fin d × Fin 4} :
    (diamondRingGraph d).Adj u v ↔
      (u.1 = v.1 ∧ diamondGraph.Adj u.2 v.2) ∨
        ((u.1.val + 1) % d = v.1.val ∧ u.2 = 3 ∧ v.2 = 0) ∨
        ((v.1.val + 1) % d = u.1.val ∧ v.2 = 3 ∧ u.2 = 0) :=
  Iff.rfl

/-- Decidable adjacency instance for `diamondRingGraph`. -/
instance instDecidableRelDiamondRingGraphAdj (d : ℕ) : DecidableRel (diamondRingGraph d).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private lemma val_add_one_mod_eq_iff {d : ℕ} [NeZero d] (i j : Fin d) :
    (i.val + 1) % d = j.val ↔ i + 1 = j := by
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one' d, Nat.add_mod_mod]

private lemma fin_succ_ne {d : ℕ} [NeZero d] (hd : 2 ≤ d) (i : Fin d) : i ≠ i + 1 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one' d, Nat.add_mod_mod] at hv
  have hlt : i.val < d := i.isLt
  rcases Nat.lt_or_ge (i.val + 1) d with hlt1 | hge1
  · rw [Nat.mod_eq_of_lt hlt1] at hv; omega
  · have heq : i.val + 1 = d := by omega
    rw [heq, Nat.mod_self] at hv
    omega

private lemma neighborFinset_diamondRingGraph {d : ℕ} (i : Fin d) (a : Fin 4) :
    let _ : NeZero d := i.neZero
    (diamondRingGraph d).neighborFinset (i, a) =
      match a with
      | 0 => {(i, 1), (i, 2), (i - 1, 3)}
      | 1 => {(i, 0), (i, 2), (i, 3)}
      | 2 => {(i, 0), (i, 1), (i, 3)}
      | 3 => {(i, 1), (i, 2), (i + 1, 0)} := by
  have _ : NeZero d := i.neZero
  fin_cases a <;> ext ⟨j, b⟩ <;>
    simp only [SimpleGraph.mem_neighborFinset, diamondRingGraph_adj, Finset.mem_insert,
      Finset.mem_singleton, Prod.ext_iff]
  · constructor
    · rintro (⟨rfl, hadj⟩ | ⟨_, h2, _⟩ | ⟨h1, h2, _⟩)
      · fin_cases b <;> simp_all
      · exact absurd h2 (by decide)
      · right; right
        rw [val_add_one_mod_eq_iff] at h1
        exact ⟨eq_sub_of_add_eq h1, h2⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, by decide⟩
      · exact Or.inl ⟨rfl, by decide⟩
      · refine Or.inr (Or.inr ⟨?_, rfl, rfl⟩)
        rw [val_add_one_mod_eq_iff, sub_add_cancel]
  · constructor
    · rintro (⟨rfl, hadj⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩)
      · fin_cases b <;> simp_all
      · exact absurd h2 (by decide)
      · exact absurd h3 (by decide)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact Or.inl ⟨rfl, by decide⟩
  · constructor
    · rintro (⟨rfl, hadj⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩)
      · fin_cases b <;> simp_all
      · exact absurd h2 (by decide)
      · exact absurd h3 (by decide)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact Or.inl ⟨rfl, by decide⟩
  · constructor
    · rintro (⟨rfl, hadj⟩ | ⟨h1, _, h3⟩ | ⟨_, _, h3⟩)
      · fin_cases b <;> simp_all
      · right; right
        rw [val_add_one_mod_eq_iff] at h1
        exact ⟨h1.symm, h3⟩
      · exact absurd h3 (by decide)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, by decide⟩
      · exact Or.inl ⟨rfl, by decide⟩
      · refine Or.inr (Or.inl ⟨?_, rfl, rfl⟩)
        rw [val_add_one_mod_eq_iff]

/-- For every `d : ℕ`, `diamondRingGraph d` is `3`-regular. -/
theorem isRegularOfDegree_diamondRingGraph {d : ℕ} :
    (diamondRingGraph d).IsRegularOfDegree 3 := by
  rintro ⟨i, a⟩
  have _ : NeZero d := i.neZero
  have card_triple : ∀ {i₁ i₂ i₃ : Fin d} {a₁ a₂ a₃ : Fin 4},
      a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ →
      ({(i₁, a₁), (i₂, a₂), (i₃, a₃)} : Finset (Fin d × Fin 4)).card = 3 := by
    intro i₁ i₂ i₃ a₁ a₂ a₃ h12 h13 h23
    have h₁₂ : (i₁, a₁) ≠ (i₂, a₂) := fun h ↦ h12 (congrArg Prod.snd h)
    have h₁₃ : (i₁, a₁) ≠ (i₃, a₃) := fun h ↦ h13 (congrArg Prod.snd h)
    have h₂₃ : (i₂, a₂) ≠ (i₃, a₃) := fun h ↦ h23 (congrArg Prod.snd h)
    rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₁₃]), Finset.card_pair h₂₃]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_diamondRingGraph]
  fin_cases a <;> exact card_triple (by decide) (by decide) (by decide)

/-- For every `d ≥ 1`, `diamondRingGraph d` is connected. -/
theorem connected_diamondRingGraph {d : ℕ} (hd : 1 ≤ d) :
    (diamondRingGraph d).Connected := by
  have _ : NeZero d := ⟨by omega⟩
  have hcopy : ∀ (i : Fin d) (a : Fin 4),
      (diamondRingGraph d).Reachable (i, 0) (i, a) := fun i a ↦ by
    fin_cases a
    · exact Reachable.rfl
    · exact (by simp : (diamondRingGraph d).Adj (i, 0) (i, 1)).reachable
    · exact (by simp : (diamondRingGraph d).Adj (i, 0) (i, 2)).reachable
    · exact (by simp : (diamondRingGraph d).Adj (i, 0) (i, 1)).reachable.trans
        (by simp : (diamondRingGraph d).Adj (i, 1) (i, 3)).reachable
  have hstep : ∀ i : Fin d, (diamondRingGraph d).Reachable (i, 0) (i + 1, 0) := fun i ↦ by
    refine (hcopy i 3).trans ?_
    have hadj : (diamondRingGraph d).Adj (i, 3) (i + 1, 0) := by
      rw [diamondRingGraph_adj]
      exact Or.inr (Or.inl ⟨(val_add_one_mod_eq_iff i (i + 1)).mpr rfl, rfl, rfl⟩)
    exact hadj.reachable
  have hfrom0 : ∀ n : ℕ, (diamondRingGraph d).Reachable ((0 : Fin d), 0) (Fin.ofNat d n, 0) :=
    fun n ↦ by
      induction n with
      | zero => simp [Reachable.rfl]
      | succ n ih =>
        have hsucc : Fin.ofNat d (n + 1) = Fin.ofNat d n + 1 := by
          ext
          simp [Fin.val_add, Nat.add_mod]
        rw [hsucc]
        exact ih.trans (hstep (Fin.ofNat d n))
  have _ : Nonempty (Fin d × Fin 4) := ⟨(⟨0, hd⟩, 0)⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach : ∀ w : Fin d × Fin 4, (diamondRingGraph d).Reachable ((0 : Fin d), 0) w := fun w ↦ by
    have h1 := hfrom0 w.1.val
    have hof : Fin.ofNat d w.1.val = w.1 := by ext; simp
    rw [hof] at h1
    exact h1.trans (hcopy w.1 w.2)
  exact (hreach u).symm.trans (hreach v)

/-- For every `d : ℕ`, `diamondRingGraph d` is claw-free. -/
theorem isClawFree_diamondRingGraph (d : ℕ) : (diamondRingGraph d).IsClawFree := by
  rintro ⟨i, a⟩ t ht hnt
  have _ : NeZero d := i.neZero
  have hsub : t ⊆ (diamondRingGraph d).neighborFinset (i, a) := fun w hw ↦
    (SimpleGraph.mem_neighborFinset _ _ _).mpr (ht hw)
  have hcard3 : ((diamondRingGraph d).neighborFinset (i, a)).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact isRegularOfDegree_diamondRingGraph (i, a)
  have heq : t = (diamondRingGraph d).neighborFinset (i, a) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hnt.2, hcard3])
  rw [heq, neighborFinset_diamondRingGraph] at hnt
  fin_cases a
  · exact hnt.1 (x := (i, 1)) (y := (i, 2)) (by simp) (by simp) (fun h ↦ by simp at h) (by simp)
  · exact hnt.1 (x := (i, 0)) (y := (i, 2)) (by simp) (by simp) (fun h ↦ by simp at h) (by simp)
  · exact hnt.1 (x := (i, 0)) (y := (i, 1)) (by simp) (by simp) (fun h ↦ by simp at h) (by simp)
  · exact hnt.1 (x := (i, 1)) (y := (i, 2)) (by simp) (by simp) (fun h ↦ by simp at h) (by simp)

/-- For every `d ≥ 2`, `diamondRingGraph d` is `K₄`-free. -/
theorem cliqueFree_four_diamondRingGraph {d : ℕ} (hd : 2 ≤ d) :
    (diamondRingGraph d).CliqueFree 4 := by
  have _ : NeZero d := ⟨by omega⟩
  have hi_ne_succ : ∀ i : Fin d, i ≠ i + 1 := fin_succ_ne hd
  have hi_ne_pred : ∀ i : Fin d, i ≠ i - 1 := fun i h ↦
    hi_ne_succ (i - 1) (by rw [sub_add_cancel]; exact h.symm)
  intro t ht
  have hne : t.Nonempty := Finset.card_pos.mp (by rw [ht.2]; decide)
  obtain ⟨⟨i, a⟩, hu⟩ := hne
  have hsub : t.erase (i, a) ⊆ (diamondRingGraph d).neighborFinset (i, a) := fun w hw ↦ by
    obtain ⟨hw_ne, hw_mem⟩ := Finset.mem_erase.mp hw
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (ht.1 hu hw_mem hw_ne.symm)
  have hcard_er : (t.erase (i, a)).card = 3 := by
    rw [Finset.card_erase_of_mem hu, ht.2]
  have hcard3 : ((diamondRingGraph d).neighborFinset (i, a)).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact isRegularOfDegree_diamondRingGraph (i, a)
  have heq : t.erase (i, a) = (diamondRingGraph d).neighborFinset (i, a) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_er, hcard3])
  have hcl : (diamondRingGraph d).IsClique ((diamondRingGraph d).neighborFinset (i, a) : Set _) :=
    heq ▸ (ht.1.subset (Finset.erase_subset _ _))
  have hno03 : ¬ (diamondRingGraph d).Adj (i, 0) (i, 3) := by
    simp only [diamondRingGraph_adj]
    rintro (⟨_, hadj'⟩ | ⟨_, h2, _⟩ | ⟨h1, _⟩)
    · exact absurd hadj' (by decide)
    · exact absurd h2 (by decide)
    · rw [val_add_one_mod_eq_iff] at h1
      exact (hi_ne_succ i).symm h1
  rw [neighborFinset_diamondRingGraph] at hcl
  fin_cases a
  · have hadj := hcl (x := (i, 1)) (y := (i - 1, 3)) (by simp) (by simp) (fun h ↦ by simp at h)
    simp only [diamondRingGraph_adj] at hadj
    rcases hadj with ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
    · exact hi_ne_pred i h1
    · exact absurd h2 (by decide)
    · exact absurd h3 (by decide)
  · exact hno03 (hcl (x := (i, 0)) (y := (i, 3)) (by simp) (by simp) (fun h ↦ by simp at h))
  · exact hno03 (hcl (x := (i, 0)) (y := (i, 3)) (by simp) (by simp) (fun h ↦ by simp at h))
  · have hadj := hcl (x := (i, 1)) (y := (i + 1, 0)) (by simp) (by simp) (fun h ↦ by simp at h)
    simp only [diamondRingGraph_adj] at hadj
    rcases hadj with ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
    · exact hi_ne_succ i h1
    · exact absurd h2 (by decide)
    · exact absurd h2 (by decide)

private def diamondBlock (d : ℕ) (i : Fin d) : Finset (Fin d × Fin 4) :=
  Finset.univ.image (fun a : Fin 4 ↦ (i, a))

private lemma diamondBlock_injective (d : ℕ) : Function.Injective (diamondBlock d) := by
  intro i j h
  have hmem : (i, (0 : Fin 4)) ∈ diamondBlock d j := by
    rw [← h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
  exact (Prod.ext_iff.mp ha).1.symm

private lemma diamondBlock_mem_diamondSetFinset {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    diamondBlock d i ∈ diamondSetFinset (diamondRingGraph d) := by
  have _ : NeZero d := ⟨by omega⟩
  have hi_ne_succ : i ≠ i + 1 := fin_succ_ne hd i
  rw [mem_diamondSetFinset_iff]
  refine ⟨?_, ⟨?_⟩⟩
  · rw [diamondBlock, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
      Finset.card_univ, Fintype.card_fin]
  · let toFin4 : ↑(diamondBlock d i) → Fin 4 := fun x ↦ x.1.2
    let ofFin4 : Fin 4 → ↑(diamondBlock d i) := fun a ↦
      ⟨(i, a), Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
    have hfst : ∀ x : ↑(diamondBlock d i), x.1.1 = i := fun x ↦ by
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp x.2
      exact (Prod.ext_iff.mp ha).1.symm
    let eqv : ↑(diamondBlock d i) ≃ Fin 4 :=
      { toFun := toFin4
        invFun := ofFin4
        left_inv := fun x ↦ Subtype.ext (Prod.ext (hfst x).symm rfl)
        right_inv := fun _ ↦ rfl }
    refine
      { toEquiv := eqv
        map_rel_iff' := by
          intro x y
          change diamondGraph.Adj x.1.2 y.1.2 ↔ (diamondRingGraph d).Adj x.1 y.1
          have hx := hfst x
          have hy := hfst y
          simp only [diamondRingGraph_adj, hx, hy, true_and]
          constructor
          · exact Or.inl
          · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
            · exact h
            · rw [val_add_one_mod_eq_iff] at h1
              exact absurd h1.symm hi_ne_succ
            · rw [val_add_one_mod_eq_iff] at h1
              exact absurd h1.symm hi_ne_succ }

private lemma not_diamond_mid_of_end_diamondRingGraph {d : ℕ} (hd : 2 ≤ d)
    {S : Finset (Fin d × Fin 4)} (e : (diamondRingGraph d).induce (S : Set _) ≃g diamondGraph)
    {i : Fin d} {a : Fin 4} (ha : a = 0 ∨ a = 3) (hv : (e.symm 1).1 = (i, a)) : False := by
  have _ : NeZero d := ⟨by omega⟩
  have hi_ne_succ : i ≠ i + 1 := fin_succ_ne hd i
  have hi_ne_pred : i ≠ i - 1 := fun h ↦
    fin_succ_ne hd (i - 1) (by rw [sub_add_cancel]; exact h.symm)
  let x₀ := (e.symm 0).1
  let x₂ := (e.symm 2).1
  let x₃ := (e.symm 3).1
  have hadj02 : (diamondRingGraph d).Adj x₀ x₂ := e.symm.map_adj_iff.mpr (by decide)
  have hadj23 : (diamondRingGraph d).Adj x₂ x₃ := e.symm.map_adj_iff.mpr (by decide)
  have hne02 : x₀ ≠ x₂ := fun h ↦ absurd (e.symm.injective (Subtype.ext h)) (by decide)
  have hne03 : x₀ ≠ x₃ := fun h ↦ absurd (e.symm.injective (Subtype.ext h)) (by decide)
  have hne23 : x₂ ≠ x₃ := fun h ↦ absurd (e.symm.injective (Subtype.ext h)) (by decide)
  have hmem_nb : ∀ j : Fin 4, j ≠ 1 →
      (e.symm j).1 ∈ (diamondRingGraph d).neighborFinset (i, a) := fun j hj ↦ by
    rw [SimpleGraph.mem_neighborFinset, ← hv]
    have hadj_dia : diamondGraph.Adj 1 j := by fin_cases j <;> simp_all
    exact e.symm.map_adj_iff.mpr hadj_dia
  let w : Fin d × Fin 4 := if a = 0 then (i - 1, 3) else (i + 1, 0)
  have hnb_eq : (diamondRingGraph d).neighborFinset (i, a) = {(i, 1), (i, 2), w} := by
    rcases ha with rfl | rfl <;> simp [w, neighborFinset_diamondRingGraph]
  have hno_w_mid : ∀ b : Fin 4, b = 1 ∨ b = 2 → ¬ (diamondRingGraph d).Adj w (i, b) := by
    intro b hb
    rcases ha with rfl | rfl
    · simp only [w, diamondRingGraph_adj, ↓reduceIte]
      rintro (⟨h1, _⟩ | ⟨_, _, h3⟩ | ⟨_, h2, _⟩)
      · exact hi_ne_pred h1.symm
      · rcases hb with rfl | rfl <;> exact absurd h3 (by decide)
      · rcases hb with rfl | rfl <;> exact absurd h2 (by decide)
    · have hne30 : ((3 : Fin 4) = 0) ↔ False := by decide
      simp only [w, diamondRingGraph_adj, hne30, ↓reduceIte]
      rintro (⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩)
      · exact hi_ne_succ h1.symm
      · exact absurd h2 (by decide)
      · rcases hb with rfl | rfl <;> exact absurd h2 (by decide)
  have hsub2 : ∀ x ∈ ({x₀, x₂, x₃} : Finset (Fin d × Fin 4)),
      (∃ y ∈ ({x₀, x₂, x₃} : Finset (Fin d × Fin 4)), (diamondRingGraph d).Adj x y) →
      x ∈ ({(i, 1), (i, 2)} : Finset (Fin d × Fin 4)) := by
    intro x hx ⟨y, hy, hxy⟩
    have hx_nb : x ∈ ({(i, 1), (i, 2), w} : Finset _) := by
      rw [← hnb_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hmem_nb 0 (by decide)
      · exact hmem_nb 2 (by decide)
      · exact hmem_nb 3 (by decide)
    have hy_nb : y ∈ ({(i, 1), (i, 2), w} : Finset _) := by
      rw [← hnb_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hmem_nb 0 (by decide)
      · exact hmem_nb 2 (by decide)
      · exact hmem_nb 3 (by decide)
    rcases Finset.mem_insert.mp hx_nb with h1 | h2
    · rw [h1]; exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.mp h2 with h2' | h3
      · rw [h2']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · rw [Finset.mem_singleton.mp h3] at hxy
        rcases Finset.mem_insert.mp hy_nb with hy1 | hy2
        · exact absurd (hy1 ▸ hxy) (hno_w_mid 1 (Or.inl rfl))
        · rcases Finset.mem_insert.mp hy2 with hy2' | hy3
          · exact absurd (hy2' ▸ hxy) (hno_w_mid 2 (Or.inr rfl))
          · rw [Finset.mem_singleton.mp hy3] at hxy
            exact absurd hxy ((diamondRingGraph d).loopless.irrefl w)
  have hsub_pair : {x₀, x₂, x₃} ⊆ ({(i, 1), (i, 2)} : Finset (Fin d × Fin 4)) := by
    intro x hx
    refine hsub2 x hx ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨x₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hadj02⟩
    · exact ⟨x₀, Finset.mem_insert_self _ _, hadj02.symm⟩
    · exact ⟨x₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hadj23.symm⟩
  have hcard3 : ({x₀, x₂, x₃} : Finset (Fin d × Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne02, hne03]), Finset.card_pair hne23]
  have hle := Finset.card_le_card hsub_pair
  have hle2 : ({(i, 1), (i, 2)} : Finset (Fin d × Fin 4)).card ≤ 2 := Finset.card_le_two
  omega

/-- For every `d ≥ 2`, `diamondRingGraph d` has exactly `d` induced diamonds. -/
theorem diamondCount_diamondRingGraph {d : ℕ} (hd : 2 ≤ d) :
    diamondCount (diamondRingGraph d) = d := by
  have _ : NeZero d := ⟨by omega⟩
  have hset : diamondSetFinset (diamondRingGraph d) = Finset.univ.image (diamondBlock d) := by
    ext S
    constructor
    · intro hS
      obtain ⟨hcard, ⟨e⟩⟩ := mem_diamondSetFinset_iff.mp hS
      generalize hi_eq : (e.symm 1).1.1 = i
      generalize ha_eq : (e.symm 1).1.2 = a
      have hv_eq : (e.symm 1).1 = (i, a) := Prod.ext hi_eq ha_eq
      have hS_eq := eq_insert_neighborFinset_of_diamond_spine inferInstance
        isRegularOfDegree_diamondRingGraph hcard e (Or.inl rfl)
      have ha_mid : a = 1 ∨ a = 2 := by
        fin_cases a
        · exact absurd hv_eq (not_diamond_mid_of_end_diamondRingGraph hd e (Or.inl rfl))
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hv_eq (not_diamond_mid_of_end_diamondRingGraph hd e (Or.inr rfl))
      have hS_block : S = diamondBlock d i := by
        rw [hS_eq, hv_eq]
        rcases ha_mid with rfl | rfl <;>
        · rw [neighborFinset_diamondRingGraph]; ext ⟨j, b⟩
          simp only [diamondBlock, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_univ, true_and, Prod.ext_iff]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨_, rfl, rfl⟩
          · rintro ⟨b', rfl, rfl⟩; fin_cases b' <;> simp
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hS_block.symm⟩
    · intro hS
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
      exact diamondBlock_mem_diamondSetFinset hd i
  rw [diamondCount_def, hset, Finset.card_image_of_injective _ (diamondBlock_injective d),
    Finset.card_univ, Fintype.card_fin]

/-- For every `d ≥ 2`, the cubic diamond-ring graph `diamondRingGraph d` has majority
$C$-chromatic number `d`. -/
theorem majorityCChromaticNum_diamondRingGraph {d : ℕ} (hd : 2 ≤ d) :
    majorityCChromaticNum (diamondRingGraph d) = d := by
  have h := (majorityCChromaticNum_of_cubic_clawFree_cliqueFree (diamondRingGraph d)
    isRegularOfDegree_diamondRingGraph (isClawFree_diamondRingGraph d)
    (cliqueFree_four_diamondRingGraph hd)).1
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, diamondCount_diamondRingGraph hd] at h
  omega

/-- Concrete `d = 3` realization of the three-diamond cubic ring graph:
`majorityCChromaticNum (diamondRingGraph 3) = 3`. -/
theorem majorityCChromaticNum_diamondRingGraph_three :
    majorityCChromaticNum (diamondRingGraph 3) = 3 :=
  majorityCChromaticNum_diamondRingGraph (by decide)

/-- For every positive integer `k` (`1 ≤ k`), there exists a finite connected `3`-regular
simple graph `G` with `majorityCChromaticNum G = k`. -/
theorem exists_connected_cubic_majorityCChromaticNum_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 3 ∧ majorityCChromaticNum G = k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨Fin 4, inferInstance, ⊤, inferInstance, SimpleGraph.connected_top, ?_,
      majorityCChromaticNum_completeGraph_fin (by decide)⟩
    simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 4))
  · refine ⟨Fin k × Fin 4, inferInstance, diamondRingGraph k, inferInstance,
      connected_diamondRingGraph (by omega), isRegularOfDegree_diamondRingGraph,
      majorityCChromaticNum_diamondRingGraph (by omega)⟩

end DiamondRingFamily

/-! ### Petersen Graph (Section 3.2, Line 629) -/

section PetersenGraph

private lemma petersenGraph_triangleFree {x y z : Fin 5 × Bool}
    (hxy : petersenGraph.Adj x y) (hyz : petersenGraph.Adj y z) :
    ¬ petersenGraph.Adj x z := by
  rcases x with ⟨i, bx⟩; rcases y with ⟨j, by_⟩; rcases z with ⟨k, bz⟩; intro hxz
  have hcyc : ∀ a b c : Fin 5, (b = a + 1 ∨ a = b + 1) → (c = b + 1 ∨ b = c + 1) →
      ¬ (c = a + 1 ∨ a = c + 1) := by decide
  have hpent : ∀ a b c : Fin 5, (b = a + 2 ∨ a = b + 2) → (c = b + 2 ∨ b = c + 2) →
      ¬ (c = a + 2 ∨ a = c + 2) := by decide
  have hne1 : ∀ a b : Fin 5, a = b → ¬ (b = a + 1 ∨ a = b + 1) := by decide
  have hne2 : ∀ a b : Fin 5, a = b → ¬ (b = a + 2 ∨ a = b + 2) := by decide
  cases bx <;> cases by_ <;> cases bz <;> simp only [petersenGraph_adj] at hxy hyz hxz
  · exact hcyc i j k hxy hyz hxz
  · exact hne1 i j (hxz.trans hyz.symm) hxy
  · exact hne1 i k (hxy.trans hyz) hxz
  · exact hne2 j k (hxy.symm.trans hxz) hyz
  · exact hne1 j k (hxy.symm.trans hxz) hyz
  · exact hne2 i k (hxy.trans hyz) hxz
  · exact hne2 i j (hxz.trans hyz.symm) hxy
  · exact hpent i j k hxy hyz hxz

/-- The Petersen graph `SimpleGraph.petersenGraph` has majority $C$-chromatic number `2`. -/
theorem majorityCChromaticNum_petersenGraph : majorityCChromaticNum petersenGraph = 2 := by
  apply le_antisymm
  · rw [majorityCChromaticNum_le_iff]
    intro k φ hφ
    by_contra hk
    have hk3 : 3 ≤ k := by omega
    let S : Fin k → Finset (Fin 5 × Bool) := fun c ↦ Finset.univ.filter fun u ↦ φ u = c
    have hge3 : ∀ c : Fin k, 3 ≤ (S c).card := fun c ↦ by
      obtain ⟨v, _, hv⟩ := hφ.card_colorClass_ge c
      rw [isRegularOfDegree_petersenGraph v] at hv
      exact (by omega : 3 ≤ (3 + 1) / 2 + 1).trans hv
    have hsum : ∑ c : Fin k, (S c).card = 10 := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool]
    have hex3 : ∃ c : Fin k, (S c).card = 3 := by
      by_contra hno
      push Not at hno
      have hge4 : ∀ c : Fin k, 4 ≤ (S c).card := fun c ↦
        Nat.lt_of_le_of_ne (hge3 c) (Ne.symm (hno c))
      have hle : 4 * k ≤ ∑ c : Fin k, (S c).card := by
        calc 4 * k = ∑ _c : Fin k, 4 := by simp [Finset.sum_const, mul_comm]
          _ ≤ ∑ c : Fin k, (S c).card := Finset.sum_le_sum fun c _ ↦ hge4 c
      omega
    obtain ⟨c, hc⟩ := hex3
    have hadj_of_mem : ∀ {x y : Fin 5 × Bool},
        x ∈ S c → y ∈ S c → x ≠ y → petersenGraph.Adj x y := fun {x y} hx hy hxy ↦ by
      let F : Finset (Fin 5 × Bool) := {z ∈ petersenGraph.neighborFinset x | φ z = φ x}
      have hsub : F ⊆ (S c).erase x := fun z hz ↦ by
        obtain ⟨hz_nb, hz_col⟩ := Finset.mem_filter.mp hz
        have hzx : z ≠ x := fun h ↦ petersenGraph.notMem_neighborFinset_self x (h ▸ hz_nb)
        exact Finset.mem_erase.mpr ⟨hzx, Finset.mem_filter.mpr
          ⟨Finset.mem_univ z, hz_col.trans (Finset.mem_filter.mp hx).2⟩⟩
      have hmaj : petersenGraph.degree x ≤ 2 * F.card := isMajorityCColoring_iff_card.mp hφ.2 x
      rw [isRegularOfDegree_petersenGraph x] at hmaj
      have h2_le : 2 ≤ F.card := by omega
      have heq_set : F = (S c).erase x := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_erase_of_mem hx, hc]; exact h2_le)
      have hy_mem : y ∈ F := heq_set ▸ Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp hy_mem).1
    obtain ⟨u, v, w, huv, huw, hvw, hS⟩ := Finset.card_eq_three.mp hc
    have huS : u ∈ S c := by rw [hS]; simp
    have hvS : v ∈ S c := by rw [hS]; simp
    have hwS : w ∈ S c := by rw [hS]; simp
    exact petersenGraph_triangleFree (hadj_of_mem huS hvS huv)
      (hadj_of_mem hvS hwS hvw) (hadj_of_mem huS hwS huw)
  · let φ : Fin 5 × Bool → Fin 2 := fun x ↦ if x.2 then 1 else 0
    have hsurj : Function.Surjective φ := fun c ↦ by
      fin_cases c
      · exact ⟨(0, false), rfl⟩
      · exact ⟨(0, true), rfl⟩
    have hmaj : IsMajorityCColoring petersenGraph φ := by
      rw [isMajorityCColoring_iff_card]
      rintro ⟨i, b⟩
      have hdeg := isRegularOfDegree_petersenGraph (i, b)
      have hne : ∀ (b : Bool) (j : Fin 5),
          j + (if b then 2 else 1) ≠ j - (if b then 2 else 1) := by decide
      let step : Fin 5 := if b then 2 else 1
      let T : Finset (Fin 5 × Bool) := {(i + step, b), (i - step, b)}
      have hadj1 : petersenGraph.Adj (i, b) (i + step, b) := by cases b <;> exact Or.inl rfl
      have hadj2 : petersenGraph.Adj (i, b) (i - step, b) := by
        cases b <;> exact Or.inr (sub_add_cancel i _).symm
      have hT_sub : T ⊆ {u ∈ petersenGraph.neighborFinset (i, b) | φ u = φ (i, b)} := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj1, rfl⟩
        · rw [Finset.mem_singleton.mp hu']
          exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj2, rfl⟩
      have hT_card : T.card = 2 := Finset.card_pair fun h ↦ hne b i (congrArg Prod.fst h)
      have h2 := hT_card ▸ Finset.card_le_card hT_sub
      omega
    exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj, hmaj⟩

end PetersenGraph

end Papers.arxiv_2604_20752
