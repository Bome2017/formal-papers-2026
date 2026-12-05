module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichan Liu, Bjarne Schülke, Xin Zhang,
   "Bootstrap percolation of extension hypergraphs", arXiv:2604.04607 (v1),
   https://arxiv.org/abs/2604.04607v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04607.AlmostFullDegree

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bootstrap Percolation of Extension Hypergraphs: Center Replacement

Center-replacement observation (`obs_manyAlternatives_good`, Observation 3.8) and non-replacement
alternative lemma (`lem_cannotreplace`, Lemma 3.9), showing that either a vertex admits many
center-replacement copies making its neighbor good, or two marked copies admit a non-neighbor in
one center that lies in the neighborhood of the replaced vertex in the other center.

## Main declarations

* `Papers.arxiv_2604_04607.obs_manyAlternatives_good`: if `x` has at least `c` valid
  replacements `C[x → a j] ∈ 𝒞(H_m)`, then any neighbor `y` of `x` in `C` is `(c, H_m)`-good.
* `Papers.arxiv_2604_04607.lem_cannotreplace`: if `C(F_i)[a_i → a_j] ∉ 𝒞(H_{m + 2})` with
  `a_j ∉ V(F_i)`, then one of the asymmetric neighborhood intersections
  `N_{C(F_i)}(a_i) ∩ (V(C(F_j)) \ N_{C(F_j)}(a_j))` or
  `N_{C(F_j)}(a_j) ∩ (V(C(F_i)) \ N_{C(F_i)}(a_i))` is nonempty.

## Source correspondence

- `main.tex` (`arXiv:2604.04607v1`):
  - Section 3, Observation 3.8 (`obs:manyalternatives+good`): `obs_manyAlternatives_good`.
  - Section 3, Lemma 3.9 (`lem:cannotreplace`): `lem_cannotreplace`.

## Formalization Notes

None.
-/

public section

open TauCeti Finset

namespace Papers.arxiv_2604_04607

section ReplaceHelpers

private noncomputable def otherEndpoint {U : Type*} [DecidableEq U] {G : SimpleGraph U}
    [Fintype G.edgeSet] (e : ↥G.edgeFinset) {p : U} (hp : p ∈ e.1) : U :=
  (exists_other_endpoint e hp).choose

private lemma otherEndpoint_ne {U : Type*} [DecidableEq U] {G : SimpleGraph U}
    [Fintype G.edgeSet] (e : ↥G.edgeFinset) {p : U} (hp : p ∈ e.1) :
    otherEndpoint e hp ≠ p :=
  (exists_other_endpoint e hp).choose_spec.1

private lemma edge_toFinset_eq_otherEndpoint {U : Type*} [DecidableEq U] {G : SimpleGraph U}
    [Fintype G.edgeSet] (e : ↥G.edgeFinset) {p : U} (hp : p ∈ e.1) :
    e.1.toFinset = {p, otherEndpoint e hp} :=
  (exists_other_endpoint e hp).choose_spec.2

private lemma adj_otherEndpoint {U : Type*} [DecidableEq U] {G : SimpleGraph U}
    [Fintype G.edgeSet] (e : ↥G.edgeFinset) {p : U} (hp : p ∈ e.1) :
    G.Adj p (otherEndpoint e hp) := by
  have hto := edge_toFinset_eq_otherEndpoint e hp
  have hne := otherEndpoint_ne e hp
  have hq_mem : otherEndpoint e hp ∈ e.1 := by
    rw [← Sym2.mem_toFinset, hto]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨e', he'⟩ := e
  induction e' using Sym2.ind with | _ a b
  have hadj : G.Adj a b := G.mem_edgeFinset.mp he'
  rcases Sym2.mem_iff.mp hp with hpa | hpb <;>
    rcases Sym2.mem_iff.mp hq_mem with hqa | hqb
  · exact (hne (hqa.trans hpa.symm)).elim
  · rw [hqb, hpa]; exact hadj
  · rw [hqa, hpb]; exact hadj.symm
  · exact (hne (hqb.trans hpb.symm)).elim

end ReplaceHelpers

section ReplaceAndDigraph

/-- If `x` and `y` are adjacent in `C` and there are at least `c` distinct vertices
`a j ∉ V(C)` (`j ∈ I`) such that `C[x → a j] ∈ 𝒞(H_m)`, then `y` is `(c, H_m)`-good. -/
theorem obs_manyAlternatives_good {U V α : Type*} [DecidableEq U] [Fintype U]
    [DecidableEq V] [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k c m : ℕ} (hk : 2 ≤ k) (H : UniformHypergraph k V)
    {C : CenterGraph V} {x y : V} (hxy : C.adj x y)
    {I : Finset α} (a : α → V) (ha_inj : Set.InjOn a I)
    (ha_not : ∀ j ∈ I, a j ∉ C.verts) (hc : c ≤ #I)
    (hrep : ∀ (j : α) (hj : j ∈ I),
      replaceCenter C x (a j) (ha_not j hj) ∈
        centerFamily G k hk (bootstrapProcess (kExtension G k hk) H m)) :
    IsGoodVertex G k hk c (bootstrapProcess (kExtension G k hk) H m) y := by
  let H_m := bootstrapProcess (kExtension G k hk) H m
  refine isGoodVertex_iff.mpr (hc.trans ?_)
  rw [← Finset.card_image_of_injOn ha_inj]
  refine Finset.card_le_card fun w hw ↦ ?_
  rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
  let C' := replaceCenter C x (a j) (ha_not j hj)
  have hC'_mem : C' ∈ centerFamily G k hk H_m := hrep j hj
  have hC'_adj : C'.adj y (a j) :=
    C'.symm.symm _ _ ((replaceCenter_self C x (a j) y (ha_not j hj)).mpr hxy)
  have hedge : ({y, a j} : Finset V) ∈ centerEdges G k hk H_m :=
    pair_mem_centerEdges_iff.mpr ⟨C', hC'_mem, hC'_adj⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedge⟩

private lemma card_neighbors_centerVertex_eq {U V : Type*} [DecidableEq U] [Fintype U]
    [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    {hk : 2 ≤ k} {H : UniformHypergraph k V} (F₁ F₂ : MarkedCopy G k hk H) (u₀ : U) :
    #(F₁.centerGraph.neighbors (F₁.centerVertex u₀)) =
      #(F₂.centerGraph.neighbors (F₂.centerVertex u₀)) := by
  classical
  let D : Finset U := Finset.univ.filter fun v : U ↦ G.Adj u₀ v
  have himg : ∀ F : MarkedCopy G k hk H,
      F.centerGraph.neighbors (F.centerVertex u₀) = D.image F.centerVertex := fun F ↦ by
    ext w
    rw [F.mem_centerGraph_neighbors_iff, Finset.mem_image]
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [himg F₁, himg F₂, Finset.card_image_of_injective _ F₁.centerVertex_injective,
    Finset.card_image_of_injective _ F₂.centerVertex_injective]

/-- If `C(F_i)[a_i → a_j] ∉ 𝒞(H_{m + 2})` where `a_i = F_i(u₀)` and `a_j = F_j(u₀) ∉ V(F_i)`,
then either `N_{C(F_i)}(a_i) ∩ (V(C(F_j)) \ N_{C(F_j)}(a_j))` or
`N_{C(F_j)}(a_j) ∩ (V(C(F_i)) \ N_{C(F_i)}(a_i))` is nonempty. -/
theorem lem_cannotreplace {U V : Type*} [DecidableEq U] [Fintype U]
    [DecidableEq V] [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet]
    {k m : ℕ} (hk : 3 ≤ k) (H : UniformHypergraph k V)
    (hn : 2 * Fintype.card U + 3 * (Fintype.card U).choose 2 * (k - 2) ≤ Fintype.card V)
    (F_i F_j : MarkedCopy G k (Nat.le_of_succ_le hk)
      (bootstrapProcess (kExtension G k (Nat.le_of_succ_le hk)) H m))
    {u₀ : U}
    (haj_disj : F_j.centerVertex u₀ ∉ F_i.sub.verts)
    (hnot : replaceCenter F_i.centerGraph (F_i.centerVertex u₀) (F_j.centerVertex u₀)
        (fun h ↦ haj_disj (F_i.centerGraph_verts_subset_sub_verts h)) ∉
      centerFamily G k (Nat.le_of_succ_le hk)
        (bootstrapProcess (kExtension G k (Nat.le_of_succ_le hk)) H (m + 2))) :
    (F_i.centerGraph.neighbors (F_i.centerVertex u₀) ∩
      (F_j.centerGraph.verts \ F_j.centerGraph.neighbors (F_j.centerVertex u₀))).Nonempty ∨
    (F_j.centerGraph.neighbors (F_j.centerVertex u₀) ∩
      (F_i.centerGraph.verts \ F_i.centerGraph.neighbors (F_i.centerVertex u₀))).Nonempty := by
  classical
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨h_ij_empty, h_ji_empty⟩
  let hk2 : 2 ≤ k := Nat.le_of_succ_le hk
  let H_m1 := bootstrapProcess (kExtension G k hk2) H (m + 1)
  let H_m2 := bootstrapProcess (kExtension G k hk2) H (m + 2)
  let a_i := F_i.centerVertex u₀
  let a_j := F_j.centerVertex u₀
  let N_i := F_i.centerGraph.neighbors a_i
  let N_j := F_j.centerGraph.neighbors a_j
  have haj_center : a_j ∉ F_i.centerGraph.verts :=
    fun h ↦ haj_disj (F_i.centerGraph_verts_subset_sub_verts h)
  have hdisj_i : ∀ v ∈ N_i \ N_j, v ∉ F_j.centerGraph.verts := fun v hv hvj ↦ by
    rcases Finset.mem_sdiff.mp hv with ⟨hvi, hvnj⟩
    have hmem : v ∈ N_i ∩ (F_j.centerGraph.verts \ N_j) :=
      Finset.mem_inter.mpr ⟨hvi, Finset.mem_sdiff.mpr ⟨hvj, hvnj⟩⟩
    rw [h_ij_empty] at hmem
    exact Finset.notMem_empty v hmem
  have hdisj_j : ∀ v ∈ N_j \ N_i, v ∉ F_i.centerGraph.verts := fun v hv hvi ↦ by
    rcases Finset.mem_sdiff.mp hv with ⟨hvj, hvni⟩
    have hmem : v ∈ N_j ∩ (F_i.centerGraph.verts \ N_i) :=
      Finset.mem_inter.mpr ⟨hvj, Finset.mem_sdiff.mpr ⟨hvi, hvni⟩⟩
    rw [h_ji_empty] at hmem
    exact Finset.notMem_empty v hmem
  have hcard_N : #N_i = #N_j := card_neighbors_centerVertex_eq F_i F_j u₀
  have hcard_sdiff : #(N_i \ N_j) = #(N_j \ N_i) := by
    have hi := Finset.card_sdiff_add_card_inter N_i N_j
    have hj := Finset.card_sdiff_add_card_inter N_j N_i
    rw [Finset.inter_comm] at hj
    omega
  have hcard_coe : Fintype.card ↥(N_i \ N_j) = Fintype.card ↥(N_j \ N_i) := by
    rw [Fintype.card_coe, Fintype.card_coe, hcard_sdiff]
  let σ : ↥(N_i \ N_j) ≃ ↥(N_j \ N_i) := Fintype.equivOfCardEq hcard_coe
  let u_of : ∀ v : V, v ∈ N_i \ N_j → V := fun v hv ↦ (σ ⟨v, hv⟩).1
  have hu_of_mem : ∀ (v : V) (hv : v ∈ N_i \ N_j), u_of v hv ∈ N_j \ N_i :=
    fun v hv ↦ (σ ⟨v, hv⟩).2
  have hu_of_inj : ∀ {v₁ v₂ : V} (hv₁ : v₁ ∈ N_i \ N_j) (hv₂ : v₂ ∈ N_i \ N_j),
      u_of v₁ hv₁ = u_of v₂ hv₂ → v₁ = v₂ := fun hv₁ hv₂ heq ↦
    congrArg Subtype.val (σ.injective (Subtype.ext heq))
  let π : U → V := Equiv.swap a_i a_j ∘ F_i.centerVertex
  have hπ_inj : Function.Injective π :=
    (Equiv.swap a_i a_j).injective.comp F_i.centerVertex_injective
  have hπ_u0 : π u₀ = a_j := by
    change Equiv.swap a_i a_j a_i = a_j
    exact Equiv.swap_apply_left a_i a_j
  have hπ_ne : ∀ u : U, u ≠ u₀ → π u = F_i.centerVertex u := fun u hu ↦ by
    change Equiv.swap a_i a_j (F_i.centerVertex u) = F_i.centerVertex u
    have h1 : F_i.centerVertex u ≠ a_i := fun h ↦ hu (F_i.centerVertex_injective h)
    have h2 : F_i.centerVertex u ≠ a_j := fun h ↦
      haj_disj (show a_j ∈ F_i.sub.verts from h ▸ F_i.centerVertex_mem_verts u)
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  let B : Finset V := F_i.sub.verts ∪ F_j.sub.verts
  let sz : ↥G.edgeFinset → ℕ := fun e ↦
    if hu : u₀ ∈ e.1 then
      if F_i.centerVertex (otherEndpoint e hu) ∈ N_i \ N_j then k - 3 else k - 2
    else k - 2
  have hsz_le : ∀ e : ↥G.edgeFinset, sz e ≤ k - 2 := fun e ↦ by
    dsimp only [sz]
    split_ifs <;> omega
  have hmul2 : 2 * (Fintype.card U).choose 2 * (k - 2) =
      (Fintype.card U).choose 2 * (k - 2) + (Fintype.card U).choose 2 * (k - 2) := by
    rw [Nat.two_mul, Nat.add_mul]
  have hmul3 : 3 * (Fintype.card U).choose 2 * (k - 2) =
      (Fintype.card U).choose 2 * (k - 2) + (Fintype.card U).choose 2 * (k - 2) +
        (Fintype.card U).choose 2 * (k - 2) := by
    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl]
    simp only [Nat.add_mul, Nat.one_mul]
  have hsum_sz : ∑ e : ↥G.edgeFinset, sz e ≤ #(Finset.univ \ B) := by
    have hsum1 : ∑ e : ↥G.edgeFinset, sz e ≤ ∑ _e : ↥G.edgeFinset, (k - 2) :=
      Finset.sum_le_sum fun e _ ↦ hsz_le e
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hsum1
    have hG_le : #G.edgeFinset * (k - 2) ≤ (Fintype.card U).choose 2 * (k - 2) :=
      Nat.mul_le_mul_right _ (card_edgeFinset_le_choose_two G)
    have hB_le : #B ≤ 2 * Fintype.card U +
        ((Fintype.card U).choose 2 * (k - 2) + (Fintype.card U).choose 2 * (k - 2)) := by
      have h1 := F_i.card_sub_verts_le
      have h2 := F_j.card_sub_verts_le
      have hcu : #B ≤ #F_i.sub.verts + #F_j.sub.verts := Finset.card_union_le _ _
      omega
    have hn' := hn
    rw [hmul3] at hn'
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]
    omega
  obtain ⟨z, hz_mem, hz_disj⟩ :=
    exists_pairwiseDisjoint_finsets (Finset.univ \ B) Finset.univ sz hsum_sz
  have hz_disj_B : ∀ e : ↥G.edgeFinset, Disjoint (z e) B := fun e ↦ by
    rw [Finset.disjoint_left]
    intro v hvz hvB
    exact (Finset.mem_sdiff.mp ((hz_mem e (Finset.mem_univ e)).1 hvz)).2 hvB
  have hz_card : ∀ e : ↥G.edgeFinset, #(z e) = sz e :=
    fun e ↦ (hz_mem e (Finset.mem_univ e)).2
  let extra : ↥G.edgeFinset → Finset V := fun e ↦
    if hu : u₀ ∈ e.1 then
      if hv : F_i.centerVertex (otherEndpoint e hu) ∈ N_i \ N_j then
        {u_of (F_i.centerVertex (otherEndpoint e hu)) hv}
      else ∅
    else ∅
  let y : ↥G.edgeFinset → Finset V := fun e ↦ extra e ∪ z e
  have hextra_sub_Nj : ∀ e : ↥G.edgeFinset, ∀ w ∈ extra e, w ∈ N_j \ N_i := fun e w hw ↦ by
    dsimp only [extra] at hw
    split_ifs at hw with hu hv
    · rw [Finset.mem_singleton.mp hw]
      exact hu_of_mem _ hv
    · exact (Finset.notMem_empty w hw).elim
    · exact (Finset.notMem_empty w hw).elim
  have hextra_sub_B : ∀ e : ↥G.edgeFinset, extra e ⊆ B := fun e w hw ↦
    Finset.mem_union_right _ (F_j.centerGraph_verts_subset_sub_verts
      (F_j.centerGraph.neighbors_subset_verts a_j (Finset.mem_sdiff.mp (hextra_sub_Nj e w hw)).1))
  have hy_card : ∀ e : ↥G.edgeFinset, #(y e) = k - 2 := fun e ↦ by
    have hdisj : Disjoint (extra e) (z e) :=
      (hz_disj_B e).symm.mono_left (hextra_sub_B e)
    rw [show y e = extra e ∪ z e from rfl, Finset.card_union_of_disjoint hdisj, hz_card e]
    dsimp only [extra, sz]
    split_ifs <;> simp; omega
  have hy_disj_center : ∀ e : ↥G.edgeFinset, Disjoint (y e) (Finset.univ.image π) := fun e ↦ by
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro w hw_ex hw_img
      rcases Finset.mem_image.mp hw_img with ⟨u, _, rfl⟩
      have hw_diff := hextra_sub_Nj e _ hw_ex
      by_cases hu : u = u₀
      · rw [hu, hπ_u0] at hw_diff
        exact F_j.centerGraph.notMem_neighbors_self a_j (Finset.mem_sdiff.mp hw_diff).1
      · rw [hπ_ne u hu] at hw_diff
        exact hdisj_j _ hw_diff (F_i.mem_centerGraph_verts_iff.mpr ⟨u, rfl⟩)
    · refine (hz_disj_B e).mono_right ?_
      intro w hw_img
      rcases Finset.mem_image.mp hw_img with ⟨u, _, rfl⟩
      by_cases hu : u = u₀
      · rw [hu, hπ_u0]
        exact Finset.mem_union_right _ (F_j.centerVertex_mem_verts u₀)
      · rw [hπ_ne u hu]
        exact Finset.mem_union_left _ (F_i.centerVertex_mem_verts u)
  have hy_disj : (Set.univ : Set ↥G.edgeFinset).PairwiseDisjoint y := fun e₁ _ e₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases Finset.mem_union.mp hw₁ with h1 | h1 <;>
      rcases Finset.mem_union.mp hw₂ with h2 | h2
    · dsimp only [extra] at h1 h2
      split_ifs at h1 with hu₁ hv₁ <;> split_ifs at h2 with hu₂ hv₂
      · have hweq : u_of (F_i.centerVertex (otherEndpoint e₁ hu₁)) hv₁ =
            u_of (F_i.centerVertex (otherEndpoint e₂ hu₂)) hv₂ :=
          (Finset.mem_singleton.mp h1).symm.trans (Finset.mem_singleton.mp h2)
        have hv_eq := hu_of_inj hv₁ hv₂ hweq
        have hq_eq : otherEndpoint e₁ hu₁ = otherEndpoint e₂ hu₂ :=
          F_i.centerVertex_injective hv_eq
        have he_eq : e₁ = e₂ := edge_inj_of_toFinset_eq (by
          rw [edge_toFinset_eq_otherEndpoint e₁ hu₁, edge_toFinset_eq_otherEndpoint e₂ hu₂, hq_eq])
        exact hne he_eq
      · exact Finset.notMem_empty w h2
      · exact Finset.notMem_empty w h2
      · exact Finset.notMem_empty w h1
      · exact Finset.notMem_empty w h1
      · exact Finset.notMem_empty w h1
      · exact Finset.notMem_empty w h1
      · exact Finset.notMem_empty w h1
      · exact Finset.notMem_empty w h1
    · exact Finset.disjoint_left.mp (hz_disj_B e₂) h2 (hextra_sub_B e₁ h1)
    · exact Finset.disjoint_left.mp (hz_disj_B e₁) h1 (hextra_sub_B e₂ h2)
    · exact Finset.disjoint_left.mp (hz_disj (Finset.mem_univ e₁) (Finset.mem_univ e₂) hne) h1 h2
  have hmono12 : H_m1.edges ⊆ H_m2.edges :=
    bootstrapProcess_edges_mono (kExtension G k hk2) H (by omega : m + 1 ≤ m + 2)
  have hy_edges : ∀ e : ↥G.edgeFinset, e.1.toFinset.image π ∪ y e ∈ H_m2.edges := fun e ↦ by
    by_cases hu : u₀ ∈ e.1
    · let q := otherEndpoint e hu
      have hq_ne : q ≠ u₀ := otherEndpoint_ne e hu
      have he_to : e.1.toFinset = {u₀, q} := edge_toFinset_eq_otherEndpoint e hu
      have hadj_uq : G.Adj u₀ q := adj_otherEndpoint e hu
      let v := F_i.centerVertex q
      have hv_Ni : v ∈ N_i := F_i.mem_centerGraph_neighbors_iff.mpr ⟨q, hadj_uq, rfl⟩
      have he_img_eq : e.1.toFinset.image π = {a_j, v} := by
        rw [he_to, Finset.image_insert, Finset.image_singleton, hπ_u0, hπ_ne q hq_ne]
      by_cases hv_Nj : v ∈ N_j
      · have hv_not_diff : F_i.centerVertex (otherEndpoint e hu) ∉ N_i \ N_j := fun h ↦
          (Finset.mem_sdiff.mp h).2 hv_Nj
        have hextra_empty : extra e = ∅ := by
          dsimp only [extra]
          rw [dite_eq_left_of_eq_true (eq_true hu),
            dite_eq_right_of_eq_false (eq_false hv_not_diff)]
        have hy_eq : y e = z e := by simp only [y, hextra_empty, Finset.empty_union]
        have hy_disj_Fj : Disjoint (y e) F_j.sub.verts := by
          rw [hy_eq]
          exact (hz_disj_B e).mono_right (Finset.subset_union_right)
        obtain ⟨q', hadj_q', hq'_eq⟩ := F_j.mem_centerGraph_neighbors_iff.mp hv_Nj
        let e' : ↥G.edgeFinset := ⟨s(u₀, q'), G.mem_edgeFinset.mpr hadj_q'⟩
        have he'_img : e'.1.toFinset.image F_j.centerVertex = {a_j, v} := by
          have he'_to : e'.1.toFinset = {u₀, q'} := by
            ext x
            simp [e', Sym2.mem_toFinset]
          rw [he'_to, Finset.image_insert, Finset.image_singleton, hq'_eq]
        have hstep := obs_almostFullDegree_one hk2 H F_j (e := e') (hy_card e) hy_disj_Fj
        rw [he'_img, ← he_img_eq] at hstep
        exact hmono12 hstep
      · have hv_diff : v ∈ N_i \ N_j := Finset.mem_sdiff.mpr ⟨hv_Ni, hv_Nj⟩
        have hextra_sing : extra e = {u_of v hv_diff} := by
          dsimp only [extra]
          rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hv_diff)]
        have hsz_eq : sz e = k - 3 := by
          dsimp only [sz]
          rw [dite_eq_left_of_eq_true (eq_true hu)]
          exact ite_eq_left_iff.mpr fun h ↦ (h hv_diff).elim
        have hy_eq : y e = insert (u_of v hv_diff) (z e) := by
          simp only [y, hextra_sing, Finset.singleton_union]
        let u := u_of v hv_diff
        have hu_diff : u ∈ N_j \ N_i := hu_of_mem v hv_diff
        have hu_Nj : u ∈ N_j := (Finset.mem_sdiff.mp hu_diff).1
        obtain ⟨q', hadj_q', hq'_eq⟩ := F_j.mem_centerGraph_neighbors_iff.mp hu_Nj
        let e' : ↥G.edgeFinset := ⟨s(u₀, q'), G.mem_edgeFinset.mpr hadj_q'⟩
        have he'_img : e'.1.toFinset.image F_j.centerVertex = {a_j, u} := by
          have he'_to : e'.1.toFinset = {u₀, q'} := by
            ext x
            simp [e', Sym2.mem_toFinset]
          rw [he'_to, Finset.image_insert, Finset.image_singleton, hq'_eq]
        let w' : Finset V := insert v (z e)
        have hv_not_ze : v ∉ z e := fun hvz ↦
          Finset.disjoint_left.mp (hz_disj_B e) hvz
            (Finset.mem_union_left _ (F_i.centerVertex_mem_verts q))
        have hw'_card : #w' = k - 2 := by
          rw [show w' = insert v (z e) from rfl, Finset.card_insert_of_notMem hv_not_ze,
            hz_card e, hsz_eq]
          omega
        have hw'_disj : Disjoint w' F_j.centerGraph.verts := by
          rw [Finset.disjoint_left]
          intro w hww hw_Fj
          rcases Finset.mem_insert.mp hww with rfl | hw_ze
          · exact hdisj_i v hv_diff hw_Fj
          · exact Finset.disjoint_left.mp (hz_disj_B e) hw_ze
              (Finset.mem_union_right _ (F_j.centerGraph_verts_subset_sub_verts hw_Fj))
        have hcardU2 : 2 ≤ Fintype.card U := by
          have hpair : #({u₀, q} : Finset U) = 2 := Finset.card_pair hq_ne.symm
          exact hpair ▸ Finset.card_le_univ ({u₀, q} : Finset U)
        have hchoose_pos : 1 ≤ (Fintype.card U).choose 2 := by
          simpa using Nat.choose_le_choose 2 hcardU2
        have hk_le_choose : k - 2 ≤ (Fintype.card U).choose 2 * (k - 2) := by
          simpa using Nat.mul_le_mul_right (k - 2) hchoose_pos
        have hn_two : Fintype.card U + 2 * (Fintype.card U).choose 2 * (k - 2) + (k - 2) ≤
            Fintype.card V := by
          have hn' := hn
          rw [hmul3] at hn'
          rw [hmul2]
          omega
        have hstep := obs_almostFullDegree_two hk2 H hn_two F_j (e := e') hw'_card hw'_disj
        have hset_eq : e'.1.toFinset.image F_j.centerVertex ∪ w' =
            e.1.toFinset.image π ∪ y e := by
          rw [he'_img, he_img_eq, hy_eq]
          ext x
          simp only [w', u, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          tauto
        exact hset_eq ▸ hstep
    · have hextra_empty : extra e = ∅ := by
        dsimp only [extra]
        rw [dite_eq_right_of_eq_false (eq_false hu)]
      have hy_eq : y e = z e := by simp only [y, hextra_empty, Finset.empty_union]
      have hy_disj_Fi : Disjoint (y e) F_i.sub.verts := by
        rw [hy_eq]
        exact (hz_disj_B e).mono_right Finset.subset_union_left
      have he_img : e.1.toFinset.image π = e.1.toFinset.image F_i.centerVertex := by
        refine Finset.image_congr fun x hx ↦ ?_
        have hne : x ≠ u₀ := fun h ↦ hu (h ▸ Sym2.mem_toFinset.mp hx)
        exact hπ_ne x hne
      have hstep := obs_almostFullDegree_one hk2 H F_i (e := e) (hy_card e) hy_disj_Fi
      rw [← he_img] at hstep
      exact hmono12 hstep
  let F' : MarkedCopy G k hk2 H_m2 :=
    markedCopyOfCenter hk2 π hπ_inj y hy_card hy_disj_center hy_disj hy_edges
  have hcg : F'.centerGraph = replaceCenter F_i.centerGraph a_i a_j haj_center := by
    refine replaceCenter_centerGraph_of_swap F_i F' ?_ haj_center ?_
    · exact F_i.mem_centerGraph_verts_iff.mpr ⟨u₀, rfl⟩
    · intro u
      exact markedCopyOfCenter_centerVertex hk2 π hπ_inj y hy_card hy_disj_center
        hy_disj hy_edges u
  exact hnot (mem_centerFamily_iff.mpr ⟨F', hcg⟩)

end ReplaceAndDigraph

end Papers.arxiv_2604_04607
