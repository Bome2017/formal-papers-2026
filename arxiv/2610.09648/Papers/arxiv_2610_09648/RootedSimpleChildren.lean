module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui
   Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, Ruilin Zheng, "An asymptotically tight bound on
   oriented diameter", arXiv:2610.09648, https://arxiv.org/abs/2610.09648v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09648.RootedTreeColor
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Rooted Children: Disconnected, Single-Neighbour, and Component Colouring (`arXiv:2610.09648`)

Formalizes Case 1 (`J - root` disconnected: `case1Child`), Case 2 (`J - root` connected with one
root neighbour: `case2Child`), and the Case 3 vertex/edge/colour trichotomy on components of
`J - V(subA J)` (`subU_color_trichotomy`) from Section 3 of
Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented diameter"*
(`arXiv:2610.09648`), under standard Lean axioms.

## Source correspondence

* `new.tex`, Section 3 (`\label{lem:rooted-orientations}`,
  lines 207–210 and line 228).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648
open Set
open scoped Graph Sym2 ArmedRootedGraph

section Helpers
variable {γ δ : Type*}

private lemma isClosedSubgraph_mem_iff_of_walk {G H : Graph γ δ} (hH : H ≤c G)
    {a b : γ} (w : G.Walk a b) (ha : a ∈ V(H)) : b ∈ V(H) := by
  induction w with
  | nil => exact ha
  | @cons _ _ _ _ hl _ ih => exact ih ((hH.mem_iff_of_isLink hl).mp ha)

private lemma edges_subset_induce_of_support {G : Graph γ δ} {S : Set γ} {a b : γ}
    {w : G.Walk a b} (hw : ∀ u ∈ w.support, u ∈ S) : ∀ e ∈ w.edges, e ∈ E(G.induce S) := by
  induction w with
  | nil => simp
  | @cons x y _ e hl q ih =>
    intro f hf; rw [Graph.Walk.edges_cons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact ⟨x, y, hl, hw x (by simp), hw y (by simp)⟩
    · exact ih (fun u hu ↦ hw u (by simp [hu])) f hf

private lemma edges_subset_deleteVerts_of_support {G : Graph γ δ} {S : Set γ} {a b : γ}
    {w : G.Walk a b} (hw : ∀ u ∈ w.support, u ∉ S) :
    ∀ e ∈ w.edges, e ∈ E(G.deleteVerts S) := by
  induction w with
  | nil => simp
  | @cons x y _ e hl q ih =>
    intro f hf; rw [Graph.Walk.edges_cons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact ((G.deleteVerts_isLink S).mpr ⟨hl, hw x (by simp), hw y (by simp)⟩).edge_mem
    · exact ih (fun u hu ↦ hw u (by simp [hu])) f hf

private lemma walk_mapLe_transfer {G H : Graph γ δ} (hle : G ≤ H) {a b : γ}
    (w : H.Walk a b) (he : ∀ e ∈ w.edges, e ∈ E(G)) : (w.transfer hle he).mapLe hle = w := by
  induction w with
  | nil =>
    cases hw : (Graph.Walk.nil.transfer hle he).mapLe hle with
    | nil => rfl
    | cons _ _ _ => have hl := congrArg Graph.Walk.length hw; simp at hl
  | @cons _ _ _ _ _ q ih =>
    simp only [Graph.Walk.transfer_cons, Graph.Walk.mapLe_cons]
    exact congrArg (Graph.Walk.cons _ _) (ih _)

/-- An edge cut `{e}` containing a link of `e` certifies that `e` is a bridge. -/
lemma isBridge_of_edgeCut_eq_singleton {G : Graph γ δ} {e : δ} {S : Set γ} {x y : γ}
    (hl : G.IsLink e x y) (hx : x ∈ S) (hy : y ∉ S) (hcut : G.edgeCut S = {e}) :
    G.IsBridge e := by
  rw [hl.isBridge_iff_forall_walk_mem_edges]
  intro p
  obtain ⟨e', he'_p, he'_cut⟩ := p.exists_mem_edges_mem_edgeCut hx hy
  rw [hcut, mem_singleton_iff] at he'_cut
  exact he'_cut ▸ he'_p

/-- Every non-start vertex of a path in `G` from `r` lies in the same connected component of
`G - {r}`. -/
lemma walk_tail_mem_deleteVerts_comp {G : Graph γ δ} {r s : γ}
    {K : Graph γ δ} (hK : K.IsConnectedComponentOf (G.deleteVerts {r}))
    {p : G.Walk r s} (hp : p.IsPath) (hs : s ∈ V(K)) {u : γ} (hu : u ∈ p.support)
    (hne : u ≠ r) : u ∈ V(K) := by
  classical
  have hr_not : r ∉ (p.dropUntil u hu).support := by
    cases p with
    | nil => exact (hne (by simpa using hu)).elim
    | @cons _ v _ e hl q =>
      have hpc := (Graph.Walk.isPath_cons e hl q).mp hp
      have huq : u ∈ q.support := by
        rw [Graph.Walk.support_cons, List.mem_cons] at hu; exact hu.resolve_left hne
      rw [Graph.Walk.dropUntil_cons_of_ne _ _ _ (Ne.symm hne) hu]
      exact fun hm ↦ hpc.2 (q.support_dropUntil_subset_support huq hm)
  have hsub : ∀ z ∈ (p.dropUntil u hu).support, z ∉ ({r} : Set γ) :=
    fun z hz hzr ↦ hr_not ((mem_singleton_iff.mp hzr) ▸ hz)
  have hq : (G.deleteVerts {r}).Walk s u :=
    ((p.dropUntil u hu).transfer Graph.deleteVerts_le
      (edges_subset_deleteVerts_of_support hsub)).reverse
  exact isClosedSubgraph_mem_iff_of_walk hK.isClosedSubgraph hq hs

end Helpers

section Case1ComponentChild
variable {α β : Type*}

/-- Subgraph of `J.graph` induced on `{J.root} ∪ V(K)` for a component `K` of `J - {J.root}`. -/
@[expose] def case1Graph (J : ArmedRootedGraph α β) (K : Graph (α ⊕ ℕ) (β ⊕ ℕ)) :
    Graph (α ⊕ ℕ) (β ⊕ ℕ) :=
  J.graph.induce (insert J.root V(K))

lemma case1Graph_le (J : ArmedRootedGraph α β) {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) :
    case1Graph J K ≤ J.graph :=
  J.graph.induce_le (insert_subset J.root_mem (hK.le.vertexSet_mono.trans (by
    rw [Graph.vertexSet_deleteVerts]; exact sdiff_subset)))

lemma case1Graph_vertexSet (J : ArmedRootedGraph α β) (K : Graph (α ⊕ ℕ) (β ⊕ ℕ)) :
    V(case1Graph J K) = insert J.root V(K) := rfl

lemma case1Graph_isLink (J : ArmedRootedGraph α β) (K : Graph (α ⊕ ℕ) (β ⊕ ℕ))
    {e : β ⊕ ℕ} {x y : α ⊕ ℕ} :
    (case1Graph J K).IsLink e x y ↔
      J.graph.IsLink e x y ∧ x ∈ insert J.root V(K) ∧ y ∈ insert J.root V(K) := Iff.rfl

private lemma edges_subset_case1_of_support (J : ArmedRootedGraph α β) {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    {a b : α ⊕ ℕ} {w : J.graph.Walk a b} (hw : ∀ u ∈ w.support, u ∈ insert J.root V(K)) :
    ∀ e ∈ w.edges, e ∈ E(case1Graph J K) :=
  edges_subset_induce_of_support hw

private lemma reachable_case1_of_K (J : ArmedRootedGraph α β) {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) {a b : α ⊕ ℕ}
    (q : K.Walk a b) (ha : a ∈ V(K)) : (case1Graph J K).Reachable a b := by
  induction q with
  | nil => exact Graph.Reachable.refl (mem_insert_of_mem _ ha)
  | @cons _ w _ _ hl _ ih =>
    have hlk : (case1Graph J K).IsLink _ _ w :=
      ⟨hl.mono (hK.le.trans Graph.deleteVerts_le),
        mem_insert_of_mem _ hl.left_mem, mem_insert_of_mem _ hl.right_mem⟩
    exact hlk.reachable.trans (ih hl.right_mem)

private lemma case1Graph_connected (J : ArmedRootedGraph α β) {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) :
    (case1Graph J K).Connected := by
  obtain ⟨v₀, hv₀⟩ := hK.nonempty
  have hv₀V : v₀ ∈ V(J.graph) :=
    ((Graph.vertexSet_deleteVerts _ _) ▸ hK.le.vertexSet_mono hv₀).1
  obtain ⟨p, hp, _⟩ := (J.connected.reachable J.root_mem hv₀V).exists_path_of_dist
  have hsub : ∀ u ∈ p.support, u ∈ insert J.root V(K) := fun u hu ↦ by
    by_cases hur : u = J.root
    · exact hur ▸ mem_insert _ _
    · exact mem_insert_of_mem _ (walk_tail_mem_deleteVerts_comp hK hp hv₀ hu hur)
  have hp1 : (case1Graph J K).Walk J.root v₀ :=
    p.transfer (case1Graph_le J hK) (edges_subset_case1_of_support J hsub)
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨J.root, mem_insert _ _⟩, fun a b ha hb ↦ ?_⟩
  have hreach : ∀ z ∈ insert J.root V(K), (case1Graph J K).Reachable J.root z := by
    intro z hz; rcases hz with rfl | hzK
    · exact Graph.Reachable.refl (mem_insert _ _)
    · obtain ⟨_, ⟨q⟩⟩ := Graph.reachable_def.mp (hK.connected.reachable hv₀ hzK)
      exact (hp1.reachable (mem_insert _ _)).trans (reachable_case1_of_K J hK q hv₀)
  exact (hreach a ha).symm.trans (hreach b hb)

private lemma case1Graph_bridgeless (J : ArmedRootedGraph α β) {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) :
    ∀ e, ¬ (case1Graph J K).IsBridge e := by
  classical
  intro e hbr
  obtain ⟨S₀, hS₀V, hcut₀⟩ := hbr.isEdgeCut_singleton.exists_edgeCut
  obtain ⟨S, hSV, hcut, hr_not⟩ :
      ∃ S ⊆ V(case1Graph J K), (case1Graph J K).edgeCut S = {e} ∧ J.root ∉ S :=
    if hr : J.root ∈ S₀ then
      ⟨V(case1Graph J K) \ S₀, sdiff_subset, by rw [Graph.edgeCut_vertexSet_diff, hcut₀],
        fun h ↦ h.2 hr⟩
    else ⟨S₀, hS₀V, hcut₀, hr⟩
  have hSK : S ⊆ V(K) := fun u hu ↦
    ((mem_insert_iff).mp (hSV hu)).resolve_left fun h ↦ hr_not (h ▸ hu)
  have hJcut : J.graph.edgeCut S = {e} := by
    rw [← hcut]; ext f; simp only [Graph.mem_edgeCut_iff]
    constructor
    · rintro ⟨x, y, hl, hxS, hyS⟩
      have hy_in : y ∈ insert J.root V(K) := by
        by_cases hyr : y = J.root
        · exact hyr ▸ mem_insert _ _
        · have hlD : (J.graph.deleteVerts {J.root}).IsLink f x y := by
            rw [Graph.deleteVerts_isLink]
            exact ⟨hl, fun h ↦ hr_not (h ▸ hxS), hyr⟩
          exact mem_insert_of_mem _ ((hK.isClosedSubgraph.mem_iff_of_isLink hlD).mp (hSK hxS))
      exact ⟨x, y, (case1Graph_isLink J K).mpr ⟨hl, hSV hxS, hy_in⟩, hxS, hyS⟩
    · rintro ⟨x, y, hl, hxS, hyS⟩
      exact ⟨x, y, hl.1, hxS, hyS⟩
  obtain ⟨x, y, hl, hxS, hyS⟩ := Graph.mem_edgeCut_iff.mp (hJcut ▸ mem_singleton e)
  exact J.bridgeless e (isBridge_of_edgeCut_eq_singleton hl hxS hyS hJcut)

private lemma case1_walk_mem_K_of_end {J : ArmedRootedGraph α β}
    {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root}))
    {s : α ⊕ ℕ} (hs : s ∈ J.armTargets) {arm : J.graph.Walk J.root s}
    (harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs) {u : α ⊕ ℕ}
    (hu : u ∈ arm.support) (hunr : u ≠ J.root) (huK : u ∈ V(K)) : s ∈ V(K) := by
  have hp := harm.elim (· ▸ J.mainArm_isPath s hs) (· ▸ J.secArm_isPath s hs)
  classical
  have hr_not : J.root ∉ (arm.dropUntil u hu).support := by
    cases arm with
    | nil => exact (hunr (by simpa using hu)).elim
    | @cons _ v _ e hl q =>
      have hpc := (Graph.Walk.isPath_cons e hl q).mp hp
      have huq : u ∈ q.support := by
        rw [Graph.Walk.support_cons, List.mem_cons] at hu; exact hu.resolve_left hunr
      rw [Graph.Walk.dropUntil_cons_of_ne _ _ _ (Ne.symm hunr) hu]
      exact fun hm ↦ hpc.2 (q.support_dropUntil_subset_support huq hm)
  have hsub : ∀ z ∈ (arm.dropUntil u hu).support, z ∉ ({J.root} : Set (α ⊕ ℕ)) :=
    fun z hz hzr ↦ hr_not ((mem_singleton_iff.mp hzr) ▸ hz)
  have hdrop : (J.graph.deleteVerts {J.root}).Walk u s :=
    (arm.dropUntil u hu).transfer Graph.deleteVerts_le
      (edges_subset_deleteVerts_of_support hsub)
  exact isClosedSubgraph_mem_iff_of_walk hK.isClosedSubgraph hdrop huK

private lemma case1_arm_support_subset (J : ArmedRootedGraph α β) {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) {s : α ⊕ ℕ}
    (hs : s ∈ J.armTargets) (hsK : s ∈ V(K)) {arm : J.graph.Walk J.root s}
    (harm : arm = J.mainArm s hs ∨ arm = J.secArm s hs) :
    ∀ u ∈ arm.support, u ∈ insert J.root V(K) := fun u hu ↦ by
  by_cases hur : u = J.root
  · exact hur ▸ mem_insert _ _
  · exact mem_insert_of_mem _ (walk_tail_mem_deleteVerts_comp hK
      (harm.elim (· ▸ J.mainArm_isPath s hs) (· ▸ J.secArm_isPath s hs)) hsK hu hur)

/-- Case 1 child `ArmedRootedGraph` for a component `K` of `J.graph - {J.root}` together with
`J.root` (`new.tex` line 207). -/
noncomputable def case1Child (J : ArmedRootedGraph α β) {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) : ArmedRootedGraph α β where
  graph := case1Graph J K
  loopless := ⟨fun e x h ↦ J.loopless.not_isLoopAt e x (h.mono (case1Graph_le J hK))⟩
  finite_verts := Set.Finite.subset J.finite_verts (case1Graph_le J hK).vertexSet_mono
  finite_edges := Set.Finite.subset J.finite_edges (case1Graph_le J hK).edgeSet_mono
  connected := case1Graph_connected J hK
  bridgeless := case1Graph_bridgeless J hK
  root := J.root
  root_mem := mem_insert _ _
  armTargets := J.armTargets ∩ V(K)
  armTargets_subset := fun _ h ↦ ⟨mem_insert_of_mem _ h.2, (J.armTargets_subset h.1).2⟩
  armTargets_inl := fun s h ↦ J.armTargets_inl s h.1
  mainArm := fun s h ↦
    (J.mainArm s h.1).transfer (case1Graph_le J hK)
      (edges_subset_case1_of_support J (case1_arm_support_subset J hK h.1 h.2 (Or.inl rfl)))
  secArm := fun s h ↦
    (J.secArm s h.1).transfer (case1Graph_le J hK)
      (edges_subset_case1_of_support J (case1_arm_support_subset J hK h.1 h.2 (Or.inr rfl)))
  mainArm_isPath := fun s h ↦
    (Graph.Walk.isPath_transfer ..).mpr (J.mainArm_isPath s h.1)
  secArm_isPath := fun s h ↦
    (Graph.Walk.isPath_transfer ..).mpr (J.secArm_isPath s h.1)
  mainArm_length := fun s h ↦ by
    have h1 := J.mainArm_length s h.1
    have hd_ge : J.graph.dist J.root s ≤ (case1Graph J K).dist J.root s := by
      rw [← Nat.cast_le (α := ℕ∞),
        ((case1Graph_connected J hK).reachable (mem_insert _ _)
          (mem_insert_of_mem _ h.2)).coe_dist_eq_edist,
        (J.connected.reachable J.root_mem (J.armTargets_subset h.1).1).coe_dist_eq_edist]
      exact Graph.edist_anti (case1Graph_le J hK) (x := J.root) (y := s)
    have hd_le := Graph.Walk.dist_le
      ((J.mainArm s h.1).transfer (case1Graph_le J hK)
        (edges_subset_case1_of_support J (case1_arm_support_subset J hK h.1 h.2 (Or.inl rfl))))
      (mem_insert _ _)
    rw [Graph.Walk.length_transfer] at hd_le ⊢; omega
  secArm_length := fun s h ↦ by
    have h1 := J.secArm_length s h.1
    have hd_ge : J.graph.dist J.root s ≤ (case1Graph J K).dist J.root s := by
      rw [← Nat.cast_le (α := ℕ∞),
        ((case1Graph_connected J hK).reachable (mem_insert _ _)
          (mem_insert_of_mem _ h.2)).coe_dist_eq_edist,
        (J.connected.reachable J.root_mem (J.armTargets_subset h.1).1).coe_dist_eq_edist]
      exact Graph.edist_anti (case1Graph_le J hK) (x := J.root) (y := s)
    have hd_le := Graph.Walk.dist_le
      ((J.secArm s h.1).transfer (case1Graph_le J hK)
        (edges_subset_case1_of_support J (case1_arm_support_subset J hK h.1 h.2 (Or.inr rfl))))
      (mem_insert _ _)
    rw [Graph.Walk.length_transfer] at hd_le ⊢; omega
  mainArm_edges_inr := fun s h e he ↦ by
    rw [Graph.Walk.edges_transfer] at he; exact J.mainArm_edges_inr s h.1 e he
  secArm_edges_inr := fun s h e he ↦ by
    rw [Graph.Walk.edges_transfer] at he; exact J.secArm_edges_inr s h.1 e he
  arms_disjoint_edges := fun s h e he1 he2 ↦ by
    rw [Graph.Walk.edges_transfer] at he1 he2
    exact J.arms_disjoint_edges s h.1 he1 he2
  arms_internallyDisjoint := fun s h ↦ by
    rw [Graph.Walk.internallyDisjoint_def]; intro u hu1 hu2
    rw [Graph.Walk.support_transfer] at hu1 hu2
    exact Graph.Walk.internallyDisjoint_def.mp (J.arms_internallyDisjoint s h.1) u hu1 hu2
  arms_ne_disjoint_edges := fun s₁ h₁ s₂ h₂ hne e he1 he2 ↦ by
    simp only [List.mem_append, Graph.Walk.edges_transfer] at he1 he2
    exact J.arms_ne_disjoint_edges s₁ h₁.1 s₂ h₂.1 hne e (List.mem_append.mpr he1)
      (List.mem_append.mpr he2)
  arms_ne_disjoint_support := fun s₁ h₁ s₂ h₂ hne u hu1 hu2 ↦ by
    simp only [List.mem_append, Graph.Walk.support_transfer] at hu1 hu2
    exact J.arms_ne_disjoint_support s₁ h₁.1 s₂ h₂.1 hne u (List.mem_append.mpr hu1)
      (List.mem_append.mpr hu2)
  mainArm_interior := fun s h u hu hnr hns ↦ by
    rw [Graph.Walk.support_transfer] at hu
    have hmi := J.mainArm_interior s h.1 u hu hnr hns
    exact ⟨hmi.1, fun e w hl ↦ by rw [Graph.Walk.edges_transfer]; exact hmi.2 e w hl.1⟩
  secArm_interior := fun s h u hu hnr hns ↦ by
    rw [Graph.Walk.support_transfer] at hu
    have hsi := J.secArm_interior s h.1 u hu hnr hns
    exact ⟨hsi.1, fun e w hl ↦ by rw [Graph.Walk.edges_transfer]; exact hsi.2 e w hl.1⟩
  ordVerts_inl := fun v hv hnr harm ↦ J.ordVerts_inl v ((case1Graph_le J hK).vertexSet_mono hv)
    hnr fun s hs ↦ by
      by_cases hsK : s ∈ V(K)
      · have h := harm s ⟨hs, hsK⟩
        simpa [Graph.Walk.support_transfer] using h
      · have hvK : v ∈ V(K) := (mem_insert_iff.mp hv).resolve_left hnr
        exact ⟨fun hm ↦ (hsK (case1_walk_mem_K_of_end hK hs (Or.inl rfl) hm hnr hvK)).elim,
          fun hm ↦ (hsK (case1_walk_mem_K_of_end hK hs (Or.inr rfl) hm hnr hvK)).elim⟩
  ordEdges_inl := fun e he harm ↦ J.ordEdges_inl e ((case1Graph_le J hK).edgeSet_mono he)
    fun s hs ↦ by
      by_cases hsK : s ∈ V(K)
      · have h := harm s ⟨hs, hsK⟩; simpa [Graph.Walk.edges_transfer] using h
      · obtain ⟨u, v, hlu⟩ := he
        have hl := hlu.1; have hu := hlu.2.1; have hv := hlu.2.2
        have hv_ne : u ∈ V(K) ∨ v ∈ V(K) := by
          rcases mem_insert_iff.mp hu with rfl | huK
          · exact Or.inr ((mem_insert_iff.mp hv).resolve_left hl.ne.symm)
          · exact Or.inl huK
        have hnot : ∀ {arm : J.graph.Walk J.root s},
            (arm = J.mainArm s hs ∨ arm = J.secArm s hs) → e ∉ arm.edges :=
          fun {arm} harm_eq he_m ↦ by
            rcases hv_ne with huK | hvK
            · exact hsK (case1_walk_mem_K_of_end hK hs harm_eq
                (arm.mem_support_of_isLink_of_mem_edges hl he_m)
                (fun hur ↦ by
                  have := (Graph.vertexSet_deleteVerts _ _) ▸ hK.le.vertexSet_mono huK
                  exact this.2 (mem_singleton_iff.mpr hur)) huK)
            · exact hsK (case1_walk_mem_K_of_end hK hs harm_eq
                (arm.mem_support_of_isLink_of_mem_edges hl.symm he_m)
                (fun hvr ↦ by
                  have := (Graph.vertexSet_deleteVerts _ _) ▸ hK.le.vertexSet_mono hvK
                  exact this.2 (mem_singleton_iff.mpr hvr)) hvK)
        exact ⟨hnot (Or.inl rfl), hnot (Or.inr rfl)⟩

lemma case1Child_graph (J : ArmedRootedGraph α β) {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) :
    (case1Child J hK).graph = case1Graph J K := by unfold case1Child; rfl
lemma case1Child_root (J : ArmedRootedGraph α β) {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) :
    (case1Child J hK).root = J.root := by unfold case1Child; rfl
lemma case1Child_armTargets (J : ArmedRootedGraph α β) {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) :
    (case1Child J hK).armTargets = J.armTargets ∩ V(K) := by unfold case1Child; rfl
lemma case1Child_le (J : ArmedRootedGraph α β) {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) :
    (case1Child J hK).graph ≤ J.graph := by
  rw [case1Child_graph]; exact case1Graph_le J hK

lemma case1Child_mainArm_mapLe (J : ArmedRootedGraph α β) {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) {s : α ⊕ ℕ}
    (hs : s ∈ (case1Child J hK).armTargets) :
    ((case1Child J hK).mainArm s hs).mapLe (case1Child_le J hK) =
      (J.mainArm s (by rw [case1Child_armTargets] at hs; exact hs.1)).copy
        (case1Child_root J hK).symm rfl := by
  unfold case1Child; simpa using walk_mapLe_transfer ..

lemma case1Child_secArm_mapLe (J : ArmedRootedGraph α β) {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) {s : α ⊕ ℕ}
    (hs : s ∈ (case1Child J hK).armTargets) :
    ((case1Child J hK).secArm s hs).mapLe (case1Child_le J hK) =
      (J.secArm s (by rw [case1Child_armTargets] at hs; exact hs.1)).copy
        (case1Child_root J hK).symm rfl := by
  unfold case1Child; simpa using walk_mapLe_transfer ..

lemma case1Child_dist (J : ArmedRootedGraph α β) {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) {u : α ⊕ ℕ}
    (hu : u ∈ V((case1Child J hK).graph)) :
    (case1Child J hK).graph.dist J.root u = J.graph.dist J.root u := by
  rw [case1Child_graph] at hu ⊢
  rcases mem_insert_iff.mp hu with rfl | huK
  · simp
  · have huV := ((Graph.vertexSet_deleteVerts _ _) ▸ hK.le.vertexSet_mono huK).1
    obtain ⟨p, hp, hlen⟩ := (J.connected.reachable J.root_mem huV).exists_path_of_dist
    have hsub : ∀ w ∈ p.support, w ∈ insert J.root V(K) := fun w hw ↦
      (em (w = J.root)).elim (fun h ↦ h ▸ mem_insert _ _) fun hnr ↦
        mem_insert_of_mem _ (walk_tail_mem_deleteVerts_comp hK hp huK hw hnr)
    have hge : J.graph.dist J.root u ≤ (case1Graph J K).dist J.root u := by
      rw [← Nat.cast_le (α := ℕ∞),
        ((case1Graph_connected J hK).reachable (mem_insert _ _) hu).coe_dist_eq_edist,
        (J.connected.reachable J.root_mem huV).coe_dist_eq_edist]
      exact Graph.edist_anti (case1Graph_le J hK) (x := J.root) (y := u)
    have hle := (Graph.Walk.dist_le
      (p.transfer (case1Graph_le J hK) (edges_subset_case1_of_support J hsub))
      (mem_insert _ _)).trans_eq (by rw [Graph.Walk.length_transfer, hlen])
    exact le_antisymm hle hge

lemma case1Child_ecc_le (J : ArmedRootedGraph α β) {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) :
    (case1Child J hK).graph.ecc J.root ≤ J.graph.ecc J.root := by
  have : Finite V((case1Child J hK).graph) := (case1Child J hK).finite_verts
  have : Finite V(J.graph) := J.finite_verts
  rw [← case1Child_root J hK, (case1Child J hK).connected.ecc_le_iff (case1Child J hK).root_mem]
  intro v hv; rw [case1Child_root, case1Child_dist J hK hv]
  exact J.connected.dist_le_ecc J.root_mem ((case1Child_le J hK).vertexSet_mono hv)

lemma case1Child_card_lt (J : ArmedRootedGraph α β)
    (hdisc : ¬ (J.graph.deleteVerts {J.root}).Connected)
    {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) :
    Nat.card V((case1Child J hK).graph) < Nat.card V(J.graph) := by
  classical
  have hsub : V((case1Child J hK).graph) ⊆ V(J.graph) := (case1Child_le J hK).vertexSet_mono
  have hne : V(K) ≠ V(J.graph.deleteVerts {J.root}) := fun hVK ↦ by
    apply hdisc; rw [Graph.connected_iff_forall_reachable]
    obtain ⟨w₀, hw₀⟩ := hK.nonempty
    refine ⟨⟨w₀, hK.le.vertexSet_mono hw₀⟩, fun a b ha hb ↦ ?_⟩
    rw [← hVK] at ha hb
    obtain ⟨_, ⟨q⟩⟩ := Graph.reachable_def.mp (hK.connected.reachable ha hb)
    exact (q.mapLe hK.le).reachable (hK.le.vertexSet_mono ha)
  have hex : ∃ x ∈ V(J.graph), x ∉ V((case1Child J hK).graph) := by
    by_contra hall; push Not at hall
    apply hne; ext x; constructor
    · intro hx; exact hK.le.vertexSet_mono hx
    · intro hx; rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff] at hx
      have hx' := hall x hx.1; rw [case1Child_graph, case1Graph_vertexSet, mem_insert_iff] at hx'
      exact hx'.resolve_left hx.2
  obtain ⟨x, hxV, hx_not⟩ := hex
  let f1 : Fintype V((case1Child J hK).graph) :=
    Set.Finite.fintype (Set.Finite.subset J.finite_verts hsub)
  let f2 : Fintype V(J.graph) := Set.Finite.fintype J.finite_verts
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem (Set.inclusion hsub) (Set.inclusion_injective hsub)
    (b := ⟨x, hxV⟩) fun ⟨y, hy⟩ ↦ by
      have h1 : y.1 = x := congrArg Subtype.val hy
      exact hx_not (h1 ▸ y.2)

lemma case1Child_ordVerts (J : ArmedRootedGraph α β) {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) :
    (case1Child J hK).ordVerts = J.ordVerts ∩ V(K) := by
  ext u; simp only [mem_ordVerts_iff, mem_inter_iff, case1Child_graph, case1Child_root,
    case1Graph_vertexSet, mem_insert_iff, mem_armInteriors_iff, case1Child_armTargets]
  constructor
  · rintro ⟨huV, hnr, hni⟩
    have huK : u ∈ V(K) := huV.resolve_left hnr
    refine ⟨⟨((Graph.vertexSet_deleteVerts _ _) ▸ hK.le.vertexSet_mono huK).1, hnr,
      fun ⟨s, hs, hum, hur, hus⟩ ↦ ?_⟩, huK⟩
    have hsK : s ∈ V(K) := by
      rcases hum with hm | hs'
      · exact case1_walk_mem_K_of_end hK hs (Or.inl rfl) hm hur huK
      · exact case1_walk_mem_K_of_end hK hs (Or.inr rfl) hs' hur huK
    have hm' : u ∈ ((case1Child J hK).mainArm s ⟨hs, hsK⟩).support ∨
        u ∈ ((case1Child J hK).secArm s ⟨hs, hsK⟩).support := by
      unfold case1Child; simpa [Graph.Walk.support_transfer] using hum
    exact hni ⟨s, ⟨hs, hsK⟩, hm', hur, hus⟩
  · rintro ⟨⟨_, hnr, hni⟩, huK⟩
    refine ⟨Or.inr huK, hnr, fun ⟨s, ⟨hs, hsK⟩, hum, hur, hus⟩ ↦ hni ⟨s, hs, ?_, hur, hus⟩⟩
    unfold case1Child at hum; simpa [Graph.Walk.support_transfer] using hum

lemma case1Child_isAmbientAux {V : Type*} {G : SimpleGraph V} {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C) {K : Graph (V ⊕ ℕ) (Sym2 V ⊕ ℕ)}
    (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) :
    IsAmbientAux G (case1Child J hK) {x ∈ C | Sum.inl x ∈ V(K)} where
  root_notMem_inl := by
    rw [case1Child_root]; rintro ⟨x, hx, heq⟩; exact hA.root_notMem_inl ⟨x, hx.1, heq⟩
  ordVerts_eq := by
    rw [case1Child_ordVerts, case1Child_armTargets, hA.ordVerts_eq]
    ext u; constructor
    · rintro ⟨(⟨x, hxC, rfl⟩ | huT), huK⟩
      · exact Or.inl ⟨x, ⟨hxC, huK⟩, rfl⟩
      · exact Or.inr ⟨huT, huK⟩
    · rintro (⟨x, ⟨hxC, hxK⟩, rfl⟩ | ⟨huT, huK⟩)
      · exact ⟨Or.inl ⟨x, hxC, rfl⟩, hxK⟩
      · exact ⟨Or.inr huT, huK⟩
  armTargets_notMem := fun s ⟨hs, _⟩ hc ↦ hA.armTargets_notMem s hs hc.1
  inl_edge_spec := fun e he ↦ by
    rw [case1Child_root]; rw [case1Child_graph] at he ⊢
    rcases hA.inl_edge_spec e ((case1Graph_le J hK).edgeSet_mono he) with
      ⟨x, y, hxr, hyr, hl, hadj, rfl⟩ | ⟨x, hxC, hl, y, hyC, hadj, rfl⟩
    · obtain ⟨u, v, hlu⟩ := he
      have hu := hlu.2.1; have hv := hlu.2.2
      have hlink : (case1Graph J K).IsLink (Sum.inl s(x, y)) (Sum.inl x) (Sum.inl y) :=
        ⟨hl, by rcases hl.eq_and_eq_or_eq_and_eq hlu.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            [exact hu; exact hv],
          by rcases hl.eq_and_eq_or_eq_and_eq hlu.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            [exact hv; exact hu]⟩
      exact Or.inl ⟨x, y, hxr, hyr, hlink, hadj, rfl⟩
    · obtain ⟨u, v, hlu⟩ := he
      have hu := hlu.2.1; have hv := hlu.2.2
      have hx_in : Sum.inl x ∈ V(case1Graph J K) := by
        rcases hl.eq_and_eq_or_eq_and_eq hlu.1 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1 ▸ hu
        · exact h1 ▸ hv
      have hxK : Sum.inl x ∈ V(K) :=
        (mem_insert_iff.mp hx_in).resolve_left fun h ↦ hA.root_notMem_inl ⟨x, hxC, h⟩
      exact Or.inr ⟨x, ⟨hxC, hxK⟩, ⟨hl, hx_in, mem_insert _ _⟩, y, fun h ↦ hyC h.1, hadj, rfl⟩
  exit_complete := fun x ⟨hxC, hxK⟩ y hadj ↦ by
    rw [case1Child_graph, case1Child_root, case1Child_armTargets]
    have hex := hA.exit_complete x hxC y hadj
    have hK_adj : ∀ z : V, J.graph.IsLink (Sum.inl s(x, y)) (Sum.inl x) (Sum.inl z) →
        Sum.inl z ≠ J.root → Sum.inl z ∈ V(K) := fun z hl hzr ↦ by
      have hlD : (J.graph.deleteVerts {J.root}).IsLink (Sum.inl s(x, y)) (Sum.inl x) (Sum.inl z) :=
        (J.graph.deleteVerts_isLink {J.root}).mpr
          ⟨hl, fun h ↦ hA.root_notMem_inl ⟨x, hxC, h⟩, hzr⟩
      exact (hK.isClosedSubgraph.mem_iff_of_isLink hlD).mp hxK
    constructor
    · rintro (⟨hyC, hyK⟩ | ⟨hyT, hyK⟩)
      · exact ⟨hex.1 (Or.inl hyC), mem_insert_of_mem _ hxK, mem_insert_of_mem _ hyK⟩
      · exact ⟨hex.1 (Or.inr hyT), mem_insert_of_mem _ hxK, mem_insert_of_mem _ hyK⟩
    · intro hnot
      by_cases hy0 : y ∈ C ∨ Sum.inl y ∈ J.armTargets
      · have hl := hex.1 hy0
        have hyr : Sum.inl y ≠ J.root := by
          rcases hy0 with hyC | hyT
          · exact fun h ↦ hA.root_notMem_inl ⟨y, hyC, h⟩
          · exact (J.armTargets_subset hyT).2
        have hyK := hK_adj y hl hyr
        exact (hnot (hy0.imp (fun h ↦ ⟨h, hyK⟩) (fun h ↦ ⟨h, hyK⟩))).elim
      · exact ⟨hex.2 hy0, mem_insert_of_mem _ hxK, mem_insert _ _⟩

end Case1ComponentChild

section Case2SingleNeighborChild
variable {α β : Type*}

private lemma case2_armTargets_props (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v) :
    J.armInteriors = ∅ ∧ J.armTargets ⊆ {v} ∧
      ∀ s (hs : s ∈ J.armTargets), (J.mainArm s hs).length = 1 ∧ (J.secArm s hs).length = 1 := by
  have hat : J.armTargets ⊆ {v} ∧
      ∀ s (hs : s ∈ J.armTargets), (J.mainArm s hs).length = 1 ∧ (J.secArm s hs).length = 1 := by
    have hwalk : ∀ s (hs : s ∈ J.armTargets), s = v ∧ (J.mainArm s hs).length = 1 ∧
        (J.secArm s hs).length = 1 := fun s hs ↦ by
      have hm1 : walkGetVert (J.mainArm s hs) 1 ∈ rootNeighbors J := by
        cases hw : J.mainArm s hs with
        | nil => have := J.mainArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
        | cons e hl _ => exact (mem_rootNeighbors_iff J _).mpr ⟨e, by simpa using hl⟩
      have hs1 : walkGetVert (J.secArm s hs) 1 ∈ rootNeighbors J := by
        cases hw : J.secArm s hs with
        | nil => have := J.secArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
        | cons e hl _ => exact (mem_rootNeighbors_iff J _).mpr ⟨e, by simpa using hl⟩
      have hvm : walkGetVert (J.mainArm s hs) 1 = v := huniq _ hm1
      have hvs : walkGetVert (J.secArm s hs) 1 = v := huniq _ hs1
      have hm_sup : v ∈ (J.mainArm s hs).support := by
        rw [← hvm]; cases hw : J.mainArm s hs with
        | nil => have := J.mainArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
        | cons _ _ q => simp [q.start_mem_support]
      have hs_sup : v ∈ (J.secArm s hs).support := by
        rw [← hvs]; cases hw : J.secArm s hs with
        | nil => have := J.secArm_length_pos hs; simp [hw, Graph.Walk.length_nil] at this
        | cons _ _ q => simp [q.start_mem_support]
      have hvnr : v ≠ J.root := (rootNeighbors_subset J hv).2
      have hvs_eq : v = s := by
        rcases Graph.Walk.internallyDisjoint_def.mp (J.arms_internallyDisjoint s hs) v
          hm_sup hs_sup with h | h
        · exact (hvnr h).elim
        · exact h
      subst hvs_eq
      have hd := dist_eq_one_of_mem_rootNeighbors J hv
      exact ⟨rfl, (J.mainArm_length v hs).trans hd, (J.secArm_length v hs).trans hd⟩
    exact ⟨fun s hs ↦ mem_singleton_iff.mpr (hwalk s hs).1,
      fun s hs ↦ (hwalk s hs).2⟩
  refine ⟨eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_, hat.1, hat.2⟩
  obtain ⟨s, hs, hm | hs', hur, hus⟩ := (mem_armInteriors_iff J).mp hu
  · have hlen := arm_len_ge_two_of_interior hm hur hus
    have := (hat.2 s hs).1; omega
  · have hlen := arm_len_ge_two_of_interior hs' hur hus
    have := (hat.2 s hs).2; omega

lemma case2_rootNeighbor_inl (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v) :
    ∃ v₀ : α, v = Sum.inl v₀ := by
  have hint : v ∉ J.armInteriors := (case2_armTargets_props J hv huniq).1 ▸ notMem_empty v
  exact J.ordVerts_eq_inl ((mem_ordVerts_iff J).mpr
    ⟨(rootNeighbors_subset J hv).1, (rootNeighbors_subset J hv).2, hint⟩)

theorem case2_exists_two_root_links (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v) :
    ∃ (e₁ e₂ : β ⊕ ℕ) (h₁ : J.graph.IsLink e₁ J.root v) (h₂ : J.graph.IsLink e₂ J.root v),
      e₁ ≠ e₂ ∧ ∀ hs : v ∈ J.armTargets,
        J.mainArm v hs = h₁.toWalk ∧ J.secArm v hs = h₂.toWalk := by
  by_cases htar : v ∈ J.armTargets
  · have hlen := (case2_armTargets_props J hv huniq).2.2 v htar
    cases hm : J.mainArm v htar with
    | nil => simp [hm, Graph.Walk.length_nil] at hlen
    | @cons _ v₁ _ e₁ hl₁ q₁ => cases q₁ with
      | cons _ _ _ => simp [hm, Graph.Walk.length_cons] at hlen
      | nil => cases hs : J.secArm v htar with
        | nil => simp [hs, Graph.Walk.length_nil] at hlen
        | @cons _ v₂ _ e₂ hl₂ q₂ => cases q₂ with
          | cons _ _ _ => simp [hs, Graph.Walk.length_cons] at hlen
          | nil =>
            have hne : e₁ ≠ e₂ := fun heq ↦
              J.arms_disjoint_edges v htar
                (by rw [hm, Graph.Walk.edges_cons]; exact List.mem_cons_self)
                (by rw [hs, heq, Graph.Walk.edges_cons]; exact List.mem_cons_self)
            exact ⟨e₁, e₂, hl₁, hl₂, hne, fun _ ↦
              ⟨by rw [hm, Graph.IsLink.toWalk_eq_cons], by rw [hs, Graph.IsLink.toWalk_eq_cons]⟩⟩
  · obtain ⟨e₁, hl₁⟩ := (mem_rootNeighbors_iff J v).mp hv
    have hnot : ¬ J.graph.IsBridge e₁ := J.bridgeless e₁
    rw [hl₁.isBridge_iff_forall_walk_mem_edges, not_forall] at hnot
    obtain ⟨p, hp⟩ := hnot
    cases p with
    | nil => exact (hl₁.ne rfl).elim
    | @cons _ w _ e₂ hl₂ q =>
      have hw : w = v := huniq w ((mem_rootNeighbors_iff J w).mpr ⟨e₂, hl₂⟩)
      subst hw
      have hne : e₁ ≠ e₂ := fun heq ↦
        hp (by rw [heq, Graph.Walk.edges_cons]; exact List.mem_cons_self)
      exact ⟨e₁, e₂, hl₁, hl₂, hne, fun hs ↦ (htar hs).elim⟩

private lemma case2Graph_bridgeless (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (huniq : ∀ w ∈ rootNeighbors J, w = v) :
    ∀ e, ¬ (J.graph.deleteVerts {J.root}).IsBridge e := by
  classical
  intro e hbr
  obtain ⟨S₀, hS₀V, hcut₀⟩ := hbr.isEdgeCut_singleton.exists_edgeCut
  obtain ⟨S, hSV, hcut, hv_not⟩ :
      ∃ S ⊆ V(J.graph.deleteVerts {J.root}),
        (J.graph.deleteVerts {J.root}).edgeCut S = {e} ∧ v ∉ S :=
    if hvS : v ∈ S₀ then
      ⟨V(J.graph.deleteVerts {J.root}) \ S₀, sdiff_subset,
        by rw [Graph.edgeCut_vertexSet_diff, hcut₀], fun h ↦ h.2 hvS⟩
    else ⟨S₀, hS₀V, hcut₀, hvS⟩
  have hJcut : J.graph.edgeCut S = {e} := by
    rw [← hcut]; ext f; simp only [Graph.mem_edgeCut_iff]
    constructor
    · rintro ⟨x, y, hl, hxS, hyS⟩
      have hx_ne : x ≠ J.root := fun h ↦ ((Graph.vertexSet_deleteVerts _ _) ▸ hSV hxS).2 (h ▸ rfl)
      have hy_ne : y ≠ J.root := fun h ↦ by
        subst h; exact hv_not ((huniq x ((mem_rootNeighbors_iff J x).mpr ⟨f, hl.symm⟩)) ▸ hxS)
      exact ⟨x, y, (J.graph.deleteVerts_isLink {J.root}).mpr ⟨hl, hx_ne, hy_ne⟩, hxS, hyS⟩
    · rintro ⟨x, y, hl, hxS, hyS⟩
      exact ⟨x, y, ((J.graph.deleteVerts_isLink {J.root}).mp hl).1, hxS, hyS⟩
  obtain ⟨x, y, hl, hxS, hyS⟩ := Graph.mem_edgeCut_iff.mp (hJcut ▸ mem_singleton e)
  exact J.bridgeless e (isBridge_of_edgeCut_eq_singleton hl hxS hyS hJcut)

/-- Case 2 child `ArmedRootedGraph`: `J.graph - {J.root}` rooted at its unique root neighbour
`v` with no prescribed arms (`new.tex` line 209). -/
noncomputable def case2Child (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v) :
    ArmedRootedGraph α β where
  graph := J.graph.deleteVerts {J.root}
  loopless := ⟨fun e x h ↦ J.loopless.not_isLoopAt e x (h.mono Graph.deleteVerts_le)⟩
  finite_verts := Set.Finite.subset J.finite_verts Graph.deleteVerts_le.vertexSet_mono
  finite_edges := Set.Finite.subset J.finite_edges Graph.deleteVerts_le.edgeSet_mono
  connected := hconn
  bridgeless := case2Graph_bridgeless J huniq
  root := v
  root_mem := by simp [Graph.vertexSet_deleteVerts, rootNeighbors_subset J hv]
  armTargets := ∅
  armTargets_subset := empty_subset _
  armTargets_inl := fun _ h ↦ h.elim
  mainArm := fun _ h ↦ h.elim
  secArm := fun _ h ↦ h.elim
  mainArm_isPath := fun _ h ↦ h.elim
  secArm_isPath := fun _ h ↦ h.elim
  mainArm_length := fun _ h ↦ h.elim
  secArm_length := fun _ h ↦ h.elim
  mainArm_edges_inr := fun _ h ↦ h.elim
  secArm_edges_inr := fun _ h ↦ h.elim
  arms_disjoint_edges := fun _ h ↦ h.elim
  arms_internallyDisjoint := fun _ h ↦ h.elim
  arms_ne_disjoint_edges := fun _ h ↦ h.elim
  arms_ne_disjoint_support := fun _ h ↦ h.elim
  mainArm_interior := fun _ h ↦ h.elim
  secArm_interior := fun _ h ↦ h.elim
  ordVerts_inl := fun u hu hne _ ↦ by
    rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff] at hu
    have hni : u ∉ J.armInteriors := (case2_armTargets_props J hv huniq).1 ▸ notMem_empty u
    exact J.ordVerts_eq_inl ((mem_ordVerts_iff J).mpr ⟨hu.1, hu.2, hni⟩)
  ordEdges_inl := fun e he _ ↦ by
    obtain ⟨a, b, hab⟩ := (J.graph.deleteVerts {J.root}).exists_isLink_of_mem_edgeSet he
    rw [Graph.deleteVerts_isLink, mem_singleton_iff] at hab
    have he_arm : e ∉ J.armEdges := fun he_a ↦ by
      obtain ⟨s, hs, harm⟩ := (mem_armEdges_iff J).mp he_a
      have h1 := (case2_armTargets_props J hv huniq).2.2 s hs
      have hroot : ∀ {arm : J.graph.Walk J.root s}, arm.length = 1 → e ∈ arm.edges → False := by
        intro arm ha he_m; cases arm with
        | nil => simp [Graph.Walk.length_nil] at ha
        | @cons _ w _ f hl q => cases q with
          | nil =>
            simp only [Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.mem_singleton] at he_m
            subst he_m
            rcases hab.1.eq_and_eq_or_eq_and_eq hl with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;>
              [exact hab.2.1 rfl; exact hab.2.2 rfl]
          | cons _ _ _ => simp [Graph.Walk.length_cons] at ha
      exact harm.elim (hroot h1.1) (hroot h1.2)
    exact J.ordEdges_eq_inl ((mem_ordEdges_iff J).mpr ⟨hab.1.edge_mem, he_arm⟩)

lemma case2Child_graph (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v) :
    (case2Child J hconn hv huniq).graph = J.graph.deleteVerts {J.root} := by
  unfold case2Child; rfl
lemma case2Child_root (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v) :
    (case2Child J hconn hv huniq).root = v := by
  unfold case2Child; rfl
lemma case2Child_armTargets (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v) :
    (case2Child J hconn hv huniq).armTargets = ∅ := by
  unfold case2Child; rfl

lemma case2Child_dist (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v) {u : α ⊕ ℕ}
    (hu : u ∈ V((case2Child J hconn hv huniq).graph)) :
    (case2Child J hconn hv huniq).graph.dist v u + 1 = J.graph.dist J.root u := by
  rw [case2Child_graph] at hu ⊢
  have hu' : u ∈ V(J.graph) ∧ u ≠ J.root := by simpa [Graph.vertexSet_deleteVerts] using hu
  obtain ⟨e₀, hl₀⟩ := (mem_rootNeighbors_iff J v).mp hv
  have hvD : v ∈ V(J.graph.deleteVerts {J.root}) := by
    simp [Graph.vertexSet_deleteVerts, rootNeighbors_subset J hv]
  have hle : J.graph.dist J.root u ≤ (J.graph.deleteVerts {J.root}).dist v u + 1 := by
    obtain ⟨q, _, hql⟩ := (hconn.reachable hvD hu).exists_path_of_dist
    let hq_J : J.graph.Walk J.root u := .cons e₀ hl₀ (q.mapLe Graph.deleteVerts_le)
    exact (Graph.Walk.dist_le hq_J J.root_mem).trans_eq
      (by dsimp only [hq_J]; rw [Graph.Walk.length_cons, Graph.Walk.length_mapLe, hql])
  have hge : (J.graph.deleteVerts {J.root}).dist v u + 1 ≤ J.graph.dist J.root u := by
    obtain ⟨p, hp, hpl⟩ := (J.connected.reachable J.root_mem hu'.1).exists_path_of_dist
    cases p with
    | nil => exact (hu'.2 rfl).elim
    | @cons _ w _ e hl q =>
      obtain rfl : w = v := huniq w ((mem_rootNeighbors_iff J w).mpr ⟨e, hl⟩)
      have hpc := (Graph.Walk.isPath_cons e hl q).mp hp
      have hq_sub : ∀ z ∈ q.support, z ∉ ({J.root} : Set (α ⊕ ℕ)) :=
        fun z hz hzr ↦ hpc.2 ((mem_singleton_iff.mp hzr) ▸ hz)
      let hq_D : (J.graph.deleteVerts {J.root}).Walk w u :=
        q.transfer Graph.deleteVerts_le (edges_subset_deleteVerts_of_support hq_sub)
      have hq_len := Graph.Walk.dist_le hq_D hvD
      dsimp only [hq_D] at hq_len; rw [Graph.Walk.length_transfer] at hq_len
      simp only [Graph.Walk.length_cons] at hpl; omega
  omega

lemma case2Child_ecc_add_one (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : α ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v) :
    (case2Child J hconn hv huniq).graph.ecc v + 1 = J.graph.ecc J.root := by
  have : Finite V((case2Child J hconn hv huniq).graph) := (case2Child J hconn hv huniq).finite_verts
  have : Finite V(J.graph) := J.finite_verts
  obtain ⟨u, huV, hu_eq⟩ := J.connected.exists_dist_eq_ecc J.root_mem
  have hvV := (rootNeighbors_subset J hv).1
  have hpos : 1 ≤ J.graph.ecc J.root := by
    rw [← dist_eq_one_of_mem_rootNeighbors J hv]
    exact J.connected.dist_le_ecc J.root_mem hvV
  have hunr : u ≠ J.root := fun h0 ↦ by
    rw [h0, J.graph.dist_self] at hu_eq; omega
  have huD : u ∈ V((case2Child J hconn hv huniq).graph) := by
    simpa [case2Child_graph, Graph.vertexSet_deleteVerts] using ⟨huV, hunr⟩
  have hge := (case2Child J hconn hv huniq).connected.dist_le_ecc
    (case2Child J hconn hv huniq).root_mem huD
  rw [case2Child_root] at hge
  have h1 : J.graph.ecc J.root ≤ (case2Child J hconn hv huniq).graph.ecc v + 1 := by
    rw [← hu_eq, ← case2Child_dist J hconn hv huniq huD]; omega
  have h2 : (case2Child J hconn hv huniq).graph.ecc v + 1 ≤ J.graph.ecc J.root := by
    obtain ⟨w, hwD, hw_eq⟩ := (case2Child J hconn hv huniq).connected.exists_dist_eq_ecc
      (case2Child J hconn hv huniq).root_mem
    rw [case2Child_root] at hw_eq
    have hwd := J.connected.dist_le_ecc J.root_mem
      ((by rw [case2Child_graph] at hwD; exact Graph.deleteVerts_le.vertexSet_mono hwD))
    rw [← hw_eq, case2Child_dist J hconn hv huniq hwD]; exact hwd
  omega

lemma case2Child_isAmbientAux {V : Type*} {G : SimpleGraph V} {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C)
    (hconn : (J.graph.deleteVerts {J.root}).Connected) {v : V ⊕ ℕ}
    (hv : v ∈ rootNeighbors J) (huniq : ∀ w ∈ rootNeighbors J, w = v)
    {v₀ : V} (hv₀ : v = Sum.inl v₀) :
    IsAmbientAux G (case2Child J hconn hv huniq) (C \ {v₀}) where
  root_notMem_inl := by
    rw [case2Child_root]; rintro ⟨x, hx, heq⟩; exact hx.2 (Sum.inl.inj (heq.trans hv₀))
  ordVerts_eq := by
    have hint := (case2_armTargets_props J hv huniq).1
    have htar := (case2_armTargets_props J hv huniq).2.1
    rw [case2Child_armTargets, union_empty]
    ext u; simp only [mem_ordVerts_iff, case2Child_graph, case2Child_root,
      Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff, mem_armInteriors_iff, not_exists]
    have hord_eq := hA.ordVerts_eq
    constructor
    · rintro ⟨⟨huV, hur⟩, huv, -⟩
      have hu_ord : u ∈ J.ordVerts := (mem_ordVerts_iff J).mpr
        ⟨huV, hur, fun h ↦ by rw [hint] at h; exact h⟩
      rw [hord_eq] at hu_ord
      rcases hu_ord with ⟨x, hxC, rfl⟩ | huT
      · exact ⟨x, ⟨hxC, fun h ↦ huv (hv₀ ▸ congrArg Sum.inl h)⟩, rfl⟩
      · exact (huv (mem_singleton_iff.mp (htar huT))).elim
    · rintro ⟨x, ⟨hxC, hxv⟩, rfl⟩
      have hx_ord : Sum.inl x ∈ J.ordVerts := hord_eq ▸ Or.inl ⟨x, hxC, rfl⟩
      have hx' := (mem_ordVerts_iff J).mp hx_ord
      exact ⟨⟨hx'.1, hx'.2.1⟩, fun h ↦ hxv (Sum.inl.inj (h.trans hv₀)), fun s hs ↦ hs.elim⟩
  armTargets_notMem := fun _ h ↦ h.elim
  inl_edge_spec := fun e he ↦ by
    rw [case2Child_root]; rw [case2Child_graph] at he ⊢
    obtain ⟨a, b, hab⟩ := (J.graph.deleteVerts {J.root}).exists_isLink_of_mem_edgeSet he
    rw [Graph.deleteVerts_isLink, mem_singleton_iff] at hab
    rcases hA.inl_edge_spec e hab.1.edge_mem with
      ⟨x, y, hxr, hyr, hl, hadj, rfl⟩ | ⟨x, hxC, hl, -⟩
    · have hlD : (J.graph.deleteVerts {J.root}).IsLink (Sum.inl s(x, y)) (Sum.inl x)
          (Sum.inl y) := (J.graph.deleteVerts_isLink {J.root}).mpr ⟨hl, hxr, hyr⟩
      by_cases hx0 : x = v₀
      · subst hx0
        exact Or.inr ⟨y, ⟨by
          have hy_ord : Sum.inl y ∈ J.ordVerts := (J.mem_ordVerts_inl_iff y).mpr ⟨hl.right_mem, hyr⟩
          rw [hA.ordVerts_eq] at hy_ord
          rcases hy_ord with ⟨z, hzC, hzy⟩ | hyT
          · cases Sum.inl.inj hzy; exact hzC
          · exact (hadj.ne (Sum.inl.inj ((mem_singleton_iff.mp
              ((case2_armTargets_props J hv huniq).2.1 hyT)).trans hv₀)).symm).elim,
          hadj.ne.symm⟩, hv₀ ▸ hlD.symm, x, fun hx ↦ hx.2 rfl, hadj.symm, Sym2.eq_swap⟩
      · by_cases hy0 : y = v₀
        · subst hy0
          exact Or.inr ⟨x, ⟨by
            have hx_ord : Sum.inl x ∈ J.ordVerts :=
              (J.mem_ordVerts_inl_iff x).mpr ⟨hl.left_mem, hxr⟩
            rw [hA.ordVerts_eq] at hx_ord
            rcases hx_ord with ⟨z, hzC, hzx⟩ | hxT
            · cases Sum.inl.inj hzx; exact hzC
            · exact (hadj.ne (Sum.inl.inj ((mem_singleton_iff.mp
                ((case2_armTargets_props J hv huniq).2.1 hxT)).trans hv₀))).elim,
            hx0⟩, hv₀ ▸ hlD, y, fun hy ↦ hy.2 rfl, hadj, rfl⟩
        · exact Or.inl ⟨x, y, fun h ↦ hx0 (Sum.inl.inj (h.trans hv₀)),
            fun h ↦ hy0 (Sum.inl.inj (h.trans hv₀)), hlD, hadj, rfl⟩
    · rcases hab.1.eq_and_eq_or_eq_and_eq hl with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;>
        [exact (hab.2.2 rfl).elim; exact (hab.2.1 rfl).elim]
  exit_complete := fun x ⟨hxC, hxv⟩ y hadj ↦ by
    have hex := hA.exit_complete x hxC y hadj
    have hx_ne : Sum.inl x ≠ J.root := fun h ↦ hA.root_notMem_inl ⟨x, hxC, h⟩
    have hx_not_rn : Sum.inl x ∉ rootNeighbors J := fun hxrn ↦
      hxv (Sum.inl.inj ((huniq _ hxrn).trans hv₀))
    simp only [case2Child_graph, case2Child_root, case2Child_armTargets, mem_empty_iff_false,
      or_false, Graph.deleteVerts_isLink, mem_singleton_iff]
    constructor
    · rintro ⟨hyC, hyv⟩
      have hy_ne : Sum.inl y ≠ J.root := fun h ↦ hA.root_notMem_inl ⟨y, hyC, h⟩
      exact ⟨hex.1 (Or.inl hyC), hx_ne, hy_ne⟩
    · intro hy_not
      by_cases hy0 : y = v₀
      · subst hy0; rw [hv₀]
        have hy_mem : y ∈ C ∨ Sum.inl y ∈ J.armTargets := by
          by_cases hC : y ∈ C
          · exact Or.inl hC
          · by_cases hT : Sum.inl y ∈ J.armTargets
            · exact Or.inr hT
            · exact (hx_not_rn ((mem_rootNeighbors_iff J _).mpr ⟨_, (hex.2 (by tauto)).symm⟩)).elim
        exact ⟨hex.1 hy_mem, hx_ne, hv₀ ▸ (rootNeighbors_subset J hv).2⟩
      · have hyC : y ∉ C := fun h ↦ hy_not ⟨h, hy0⟩
        have hyT : Sum.inl y ∉ J.armTargets := fun hT ↦ by
          have := (case2_armTargets_props J hv huniq).2.1 hT
          exact hy0 (Sum.inl.inj (this.trans hv₀))
        exact (hx_not_rn ((mem_rootNeighbors_iff J _).mpr
          ⟨_, (hex.2 (by tauto)).symm⟩)).elim

end Case2SingleNeighborChild

section Case3ComponentClassification
variable {α β : Type*}

/-- Attachments of an outside component `U` of `J - V(subA J)` inside `V(subA J)`. -/
def subUAtts (J : ArmedRootedGraph α β) (U : Graph (α ⊕ ℕ) (β ⊕ ℕ)) : Set (α ⊕ ℕ) :=
  {s ∈ V(subA J) | ∃ u ∈ V(U), J.graph.Adj u s}

/-- Zero (depth-1) attachments of `U` in `subA J`. -/
def subUZeroAtts (J : ArmedRootedGraph α β) (U : Graph (α ⊕ ℕ) (β ⊕ ℕ)) : Set (α ⊕ ℕ) :=
  {s ∈ subUAtts J U | J.graph.dist J.root s = 1}

/-- Positive (depth `≥ 2`) attachments of `U` in `subA J`. -/
def subUPosAtts (J : ArmedRootedGraph α β) (U : Graph (α ⊕ ℕ) (β ⊕ ℕ)) : Set (α ⊕ ℕ) :=
  {s ∈ subUAtts J U | 2 ≤ J.graph.dist J.root s}

lemma mem_subUAtts_iff {J : ArmedRootedGraph α β} {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} {s : α ⊕ ℕ} :
    s ∈ subUAtts J U ↔ s ∈ V(subA J) ∧ ∃ u ∈ V(U), J.graph.Adj u s := Iff.rfl
lemma mem_subUZeroAtts_iff {J : ArmedRootedGraph α β} {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} {s : α ⊕ ℕ} :
    s ∈ subUZeroAtts J U ↔ s ∈ subUAtts J U ∧ J.graph.dist J.root s = 1 := Iff.rfl
lemma mem_subUPosAtts_iff {J : ArmedRootedGraph α β} {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} {s : α ⊕ ℕ} :
    s ∈ subUPosAtts J U ↔ s ∈ subUAtts J U ∧ 2 ≤ J.graph.dist J.root s := Iff.rfl

lemma notMem_subA_of_mem_subU {J : ArmedRootedGraph α β} {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))) {u : α ⊕ ℕ}
    (hu : u ∈ V(U)) : u ∉ V(subA J) :=
  ((Graph.vertexSet_deleteVerts _ _) ▸ hU.le.vertexSet_mono hu).2

lemma mem_subU_subset_ordVerts (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))) :
    V(U) ∪ subUAtts J U ⊆ J.ordVerts := by
  rintro x (hxU | ⟨hxA, u, huU, e, hl⟩)
  · have hxV := ((Graph.vertexSet_deleteVerts _ _) ▸ hU.le.vertexSet_mono hxU).1
    have hx_not := notMem_subA_of_mem_subU hU hxU
    exact (mem_ordVerts_iff J).mpr ⟨hxV, fun h ↦ hx_not (h ▸ subA_root_mem J),
      fun hi ↦ hx_not (armInteriors_subset_subA J hi)⟩
  · exact (subA_not_mem_ordEdges_arm_crossing J hconn htwo).2.2 e x u hl.symm hxA
      (notMem_subA_of_mem_subU hU huU) |>.2.1

lemma subU_edges_ordEdges (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {e : β ⊕ ℕ} {x y : α ⊕ ℕ} (hl : J.graph.IsLink e x y) (hx : x ∈ V(U)) :
    e ∈ J.ordEdges ∧ (y ∈ V(U) ∨ y ∈ subUAtts J U) := by
  have hx_not := notMem_subA_of_mem_subU hU hx
  by_cases hyA : y ∈ V(subA J)
  · have hcr := (subA_not_mem_ordEdges_arm_crossing J hconn htwo).2.2 e y x hl.symm hyA hx_not
    exact ⟨hcr.1, Or.inr ⟨hyA, x, hx, hl.adj⟩⟩
  · have hlD : (J.graph.deleteVerts V(subA J)).IsLink e x y :=
      (J.graph.deleteVerts_isLink V(subA J)).mpr ⟨hl, hx_not, hyA⟩
    have hyU : y ∈ V(U) := (hU.isClosedSubgraph.mem_iff_of_isLink hlD).mp hx
    have he_not : e ∉ E(subA J) := fun heA ↦
      hx_not (subA_mem_of_isLink_subA J (((subA_le J).isLink_iff heA).mpr hl)).1
    exact ⟨(subA_not_mem_ordEdges_arm_crossing J hconn htwo).1 e ⟨hl.edge_mem, he_not⟩, Or.inl hyU⟩

lemma not_isSecArmLabel_of_ordVert (J : ArmedRootedGraph α β) {u : α ⊕ ℕ}
    (hu : u ∈ J.ordVerts) : ¬ isSecArmLabel J (branchRoot J u) := by
  intro hsec; obtain ⟨s, hs, h2, hbr⟩ := (isSecArmLabel_def J _).mp hsec
  have hu' := (mem_ordVerts_iff J).mp hu
  have hp := (isSecArmLabel_branch_props J hs h2).1 u ⟨hu'.1, hu'.2.1⟩ hbr.symm
  exact hu'.2.2 ((mem_armInteriors_iff J).mpr ⟨s, hs, Or.inr hp.1, hp.2.1, hp.2.2⟩)

private lemma isMainArmLabel_not_otherRed (J : ArmedRootedGraph α β) {v : α ⊕ ℕ}
    (hm : isMainArmLabel J v) (ho : isOtherRedLabel J v) : False := by
  obtain ⟨s, hs, hms⟩ := (isMainArmLabel_def J v).mp hm
  have hbr : branchRoot J s = v := (branchRoot_armTarget J hs).trans hms
  exact (isOtherRedLabel_ordVerts J (J.armTargets_subset hs).1
    (J.armTargets_subset hs).2 (hbr ▸ ho)).1.2 hs

private lemma subU_step_color (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {e : β ⊕ ℕ} {x y : α ⊕ ℕ} (hl : J.graph.IsLink e x y) (hx : x ∈ V(U)) :
    (isRedLabel J (branchRoot J x) ↔ isRedLabel J (branchRoot J y)) ∧
    (isOtherRedLabel J (branchRoot J x) → branchRoot J y = branchRoot J x) ∧
    (isOtherRedLabel J (branchRoot J y) → branchRoot J x = branchRoot J y) := by
  have hx_not := notMem_subA_of_mem_subU hU hx
  have hx_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inl hx)
  have hy_mem := (subU_edges_ordEdges J hconn htwo hU hl hx).2
  have hy_ord := mem_subU_subset_ordVerts J hconn htwo hU hy_mem
  have hx' := (mem_ordVerts_iff J).mp hx_ord
  have hy' := (mem_ordVerts_iff J).mp hy_ord
  have hnr1 : ¬ IsRedBlueEdge J e x y := fun hrb ↦
    hx_not ((subA_not_mem_ordEdges_arm_crossing J hconn htwo).2.1 e x y hrb).1
  have hnr2 : ¬ IsRedBlueEdge J e y x := fun hrb ↦
    hx_not ((subA_not_mem_ordEdges_arm_crossing J hconn htwo).2.1 e y x hrb).2.1
  have hx_rn := branchRoot_mem_rootNeighbors J hx'.1 hx'.2.1
  have hy_rn := branchRoot_mem_rootNeighbors J hy'.1 hy'.2.1
  have hred : isRedLabel J (branchRoot J x) ↔ isRedLabel J (branchRoot J y) := by
    constructor <;> intro h
    · rcases isRedLabel_or_isBlueLabel_of_mem_rootNeighbors J hy_rn with h' | h'
      · exact h'
      · exact (hnr1 ((isRedBlueEdge_def J e x y).mpr
          ⟨hl, ⟨hx'.1, hx'.2.1⟩, ⟨hy'.1, hy'.2.1⟩, h, h'⟩)).elim
    · rcases isRedLabel_or_isBlueLabel_of_mem_rootNeighbors J hx_rn with h' | h'
      · exact h'
      · exact (hnr2 ((isRedBlueEdge_def J e y x).mpr
          ⟨hl.symm, ⟨hy'.1, hy'.2.1⟩, ⟨hx'.1, hx'.2.1⟩, h, h'⟩)).elim
  have hother : ∀ {a b : α ⊕ ℕ}, a ∈ V(J.graph) → a ≠ J.root → b ∈ V(J.graph) → b ≠ J.root →
      J.graph.Adj a b → (isRedLabel J (branchRoot J a) → isRedLabel J (branchRoot J b)) →
      isOtherRedLabel J (branchRoot J a) → branchRoot J b = branchRoot J a := by
    intro a b ha ha0 hb hb0 hadj hrb hoa
    by_contra hne
    have hadj_l : labelAdj J (branchRoot J a) (branchRoot J b) := (labelAdj_def J _ _).mpr
      ⟨branchRoot_mem_rootNeighbors J ha ha0, branchRoot_mem_rootNeighbors J hb hb0, Ne.symm hne,
        a, ⟨ha, ha0⟩, b, ⟨hb, hb0⟩, rfl, rfl, hadj⟩
    rcases (isRedLabel_def J _).mp (hrb ((isRedLabel_def J _).mpr (Or.inr hoa))) with hm | ho
    · exact isOtherRedLabel_not_adj_mainArm J hoa hm hadj_l
    · exact isOtherRedLabel_indep J hoa ho hadj_l
  exact ⟨hred, hother hx'.1 hx'.2.1 hy'.1 hy'.2.1 hl.adj hred.mp,
    hother hy'.1 hy'.2.1 hx'.1 hx'.2.1 hl.adj.symm hred.mpr⟩

/-- Colour trichotomy for a component `U` of `J - V(subA J)` (`new.tex` line 228):
all vertices in `V(U) ∪ subUAtts J U` lie in main-arm red branches, OR in a single other red
branch `v₀`, OR in non-secondary-arm blue branches. -/
theorem subU_color_trichotomy (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))) :
    (∀ x ∈ V(U) ∪ subUAtts J U, isMainArmLabel J (branchRoot J x)) ∨
    (∃ v₀, isOtherRedLabel J v₀ ∧ ∀ x ∈ V(U) ∪ subUAtts J U, branchRoot J x = v₀) ∨
    (∀ x ∈ V(U) ∪ subUAtts J U,
      isBlueLabel J (branchRoot J x) ∧ ¬ isSecArmLabel J (branchRoot J x)) := by
  obtain ⟨x₀, hx₀⟩ := hU.nonempty
  have hwalk : ∀ {a b : α ⊕ ℕ} (w : U.Walk a b), a ∈ V(U) →
      (isRedLabel J (branchRoot J a) ↔ isRedLabel J (branchRoot J b)) ∧
      (isOtherRedLabel J (branchRoot J a) → branchRoot J b = branchRoot J a) ∧
      (isOtherRedLabel J (branchRoot J b) → branchRoot J a = branchRoot J b) := by
    intro a b w ha; induction w with
    | nil => exact ⟨Iff.rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
    | @cons a c b e hl q ih =>
      have hlJ : J.graph.IsLink e a c := hl.mono (hU.le.trans Graph.deleteVerts_le)
      have hs := subU_step_color J hconn htwo hU hlJ ha
      have ih' := ih hl.right_mem
      exact ⟨hs.1.trans ih'.1, fun hoa ↦ by
          have hc := hs.2.1 hoa; rw [← hc] at hoa ⊢; exact ih'.2.1 hoa,
        fun hob ↦ by
          have hc := ih'.2.2 hob; exact (hs.2.2 (hc ▸ hob)).trans hc⟩
  have hsame : ∀ x ∈ V(U) ∪ subUAtts J U,
      (isRedLabel J (branchRoot J x₀) ↔ isRedLabel J (branchRoot J x)) ∧
      (isOtherRedLabel J (branchRoot J x₀) → branchRoot J x = branchRoot J x₀) := by
    rintro x (hxU | ⟨_, u, huU, e, hl⟩)
    · obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp (hU.connected.reachable hx₀ hxU)
      exact ⟨(hwalk w hx₀).1, (hwalk w hx₀).2.1⟩
    · obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp (hU.connected.reachable hx₀ huU)
      have hw := hwalk w hx₀
      have hs := subU_step_color J hconn htwo hU hl huU
      exact ⟨hw.1.trans hs.1, fun ho ↦ (hs.2.1 (hw.2.1 ho ▸ ho)).trans (hw.2.1 ho)⟩
  have hx₀_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inl hx₀)
  have hx₀' := (mem_ordVerts_iff J).mp hx₀_ord
  rcases isRedLabel_or_isBlueLabel_of_mem_rootNeighbors J
      (branchRoot_mem_rootNeighbors J hx₀'.1 hx₀'.2.1) with hr | hb
  · rcases (isRedLabel_def J _).mp hr with hm | ho
    · left; intro x hx
      have hrx := (hsame x hx).1.mp hr
      rcases (isRedLabel_def J _).mp hrx with hmx | hox
      · exact hmx
      · rcases hx with hxU | ⟨_, u, huU, e, hl⟩
        · obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp (hU.connected.reachable hx₀ hxU)
          exact (isMainArmLabel_not_otherRed J hm ((hwalk w hx₀).2.2 hox ▸ hox)).elim
        · obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp (hU.connected.reachable hx₀ huU)
          have h1 := (subU_step_color J hconn htwo hU hl huU).2.2 hox
          have h2 := (hwalk w hx₀).2.2 (h1 ▸ hox)
          exact (isMainArmLabel_not_otherRed J hm (h2 ▸ h1 ▸ hox)).elim
    · right; left; exact ⟨branchRoot J x₀, ho, fun x hx ↦ (hsame x hx).2 ho⟩
  · right; right; intro x hx
    have hx_ord := mem_subU_subset_ordVerts J hconn htwo hU hx
    have hx' := (mem_ordVerts_iff J).mp hx_ord
    have hnb : ¬ isRedLabel J (branchRoot J x) := fun hr ↦
      isRedLabel_disjoint_isBlueLabel J ⟨(hsame x hx).1.mpr hr, hb⟩
    exact ⟨(isBlueLabel_def J _).mpr ⟨branchRoot_mem_rootNeighbors J hx'.1 hx'.2.1, hnb⟩,
      not_isSecArmLabel_of_ordVert J hx_ord⟩

lemma subUZeroAtts_redOther_subset (J : ArmedRootedGraph α β) {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    {v₀ : α ⊕ ℕ} (hall : ∀ x ∈ V(U) ∪ subUAtts J U, branchRoot J x = v₀) :
    subUZeroAtts J U ⊆ {v₀} := fun s hs ↦ by
  have hs_att := hs.1
  have hrn : s ∈ rootNeighbors J := mem_rootNeighbors_of_dist_eq_one J hs.2
  rw [mem_singleton_iff, ← branchRoot_of_rootNeighbors J hrn]
  exact hall s (Or.inr hs_att)

lemma subUZeroAtts_redMain_armTargets (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (hmain : ∀ x ∈ V(U) ∪ subUAtts J U, isMainArmLabel J (branchRoot J x))
    {s : α ⊕ ℕ} (hs : s ∈ subUZeroAtts J U) :
    ∃ hsT : s ∈ J.armTargets, (J.mainArm s hsT).length = 1 := by
  have hs_rn : s ∈ rootNeighbors J := mem_rootNeighbors_of_dist_eq_one J hs.2
  have hm : isMainArmLabel J s := by
    rw [← branchRoot_of_rootNeighbors J hs_rn]; exact hmain s (Or.inr hs.1)
  obtain ⟨t, ht, hmt⟩ := (isMainArmLabel_def J s).mp hm
  have h1 : (J.mainArm t ht).length = 1 := by
    by_contra hne
    have h2 : 2 ≤ (J.mainArm t ht).length := by have := J.mainArm_length_pos ht; omega
    have hi := arm_firstVert_mem_armInteriors J ht (Or.inl rfl) h2
    rw [hmt] at hi
    exact ((mem_ordVerts_iff J).mp
      (mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hs.1))).2.2 hi.2.2.2
  have hts : t = s := by
    rw [← hmt, walkGetVert_of_length_le _ h1.le]
  subst hts; exact ⟨ht, h1⟩

end Case3ComponentClassification

end Papers.arxiv_2610_09648
