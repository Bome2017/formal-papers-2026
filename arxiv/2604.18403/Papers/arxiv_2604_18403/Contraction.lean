module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Eugenio Orlandelli, "Nested
   Sequents for Horn-Characterizable Quantified Modal Logics with Equality via Reachability
   Rules", arXiv:2604.18403 (v1), https://arxiv.org/abs/2604.18403v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18403.Invertibility

/-!
# Height-Preserving Contraction Admissibility in `NQ°.K(C)`

Height-preserving admissibility of term contraction (`tc`), formula contraction (`ctr`), and
external sibling contraction (`ec`) in `NQ°.K(C)` (`arXiv:2604.18403v1`, Section 4.1).

## Main declarations

- `Papers.arxiv_2604_18403.lem_tc_admiss`, `lem_tc_admiss_of_mem`: height-preserving
  admissibility of term contraction `tc`.
- `Papers.arxiv_2604_18403.lem_ctr_admiss`, `lem_ctr_admiss_of_mem`: height-preserving
  admissibility of formula contraction `ctr`.
- `Papers.arxiv_2604_18403.lem_ec_admiss`, `lem_ec_admiss_child`: height-preserving
  admissibility of external sibling contraction `ec`.

## Source correspondence

- `body-proof-prop2.tex:233-295` (`lem:ec-admiss`): `lem_tc_admiss`, `lem_tc_admiss_of_mem`,
  `lem_ctr_admiss`, `lem_ctr_admiss_of_mem`, `lem_ec_admiss`, `lem_ec_admiss_child`.

## Formalization Notes

None in `lem:ec-admiss`.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄

section Helpers

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem exists_fresh_var [Infinite Var] {s : Set Var} (hs : s.Finite) : ∃ y, y ∉ s := by
  classical
  let ⟨y, hy⟩ := Infinite.exists_notMem_finset hs.toFinset
  exact ⟨y, fun h ↦ hy (hs.mem_toFinset.mpr h)⟩

private theorem exists_fresh_name [Infinite Name] (l : List Name) : ∃ u : Name, u ∉ l := by
  classical
  let ⟨u, hu⟩ := Infinite.exists_notMem_finset l.toFinset
  exact ⟨u, fun h ↦ hu (List.mem_toFinset.mpr h)⟩

private theorem findNode?_addTerm_self [DecidableEq Name] (w : Name) (t : Term Var Con)
    {G : NestedSequent Name Var Con Rel} {sg fs cs} (hfind : G.findNode? w = some (sg, fs, cs)) :
    (G.addTerm w t).findNode? w = some (t :: sg, fs, cs) := by
  have h := G.findNode?_mapLocal_self w (fun sg fs ↦ (t :: sg, fs))
  rw [← NestedSequent.addTerm_def, hfind, Option.map_some] at h
  exact h

private theorem addChild_addForm_singleton [DecidableEq Name] {w u : Name}
    (φ : Formula Var Con Rel 0) :
    ∀ {G : NestedSequent Name Var Con Rel}, w ∈ G.names → u ∉ G.names →
      G.addChild w (.node u [] [φ] []) = (G.addChild w (.node u [] [] [])).addForm u φ
  | .node a sg fs cs, hw, hu => by
    have ih : ∀ K ∈ cs, w ∈ K.names → u ∉ K.names →
        K.addChild w (.node u [] [φ] []) = (K.addChild w (.node u [] [] [])).addForm u φ :=
      fun K _ ↦ addChild_addForm_singleton φ
    have hua : a ≠ u := fun heq ↦ hu (heq ▸ by simp)
    have hucs : ∀ K ∈ cs, u ∉ K.names := fun K hK hm ↦ hu <| by
      rw [NestedSequent.names_node]
      exact List.mem_cons_of_mem a (List.mem_flatMap.mpr ⟨K, hK, hm⟩)
    by_cases haw : a = w
    · subst haw
      rw [NestedSequent.addChild_node_self, NestedSequent.addChild_node_self,
        NestedSequent.addForm_def, NestedSequent.mapLocal_node_ne hua, List.map_cons,
        NestedSequent.mapLocal_node_self]
      congr 1; congr 1
      refine ((List.map_congr_left fun K hK ↦
        NestedSequent.mapLocal_eq_self_of_notMem _ (hucs K hK)).trans (List.map_id' cs)).symm
    · rw [NestedSequent.addChild_node_ne haw, NestedSequent.addChild_node_ne haw,
        NestedSequent.addForm_def, NestedSequent.mapLocal_node_ne hua, List.map_map]
      congr 1
      refine List.map_congr_left fun K hK ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← NestedSequent.addForm_def]
      by_cases hwK : w ∈ K.names
      · exact ih K hK hwK (hucs K hK)
      · simp only [NestedSequent.addChild_def, NestedSequent.mapNode_eq_self_of_notMem _ hwK,
          NestedSequent.addForm_def, NestedSequent.mapLocal_eq_self_of_notMem _ (hucs K hK)]

private theorem freeVars_subset_addForm [DecidableEq Name] (w : Name)
    (φ : Formula Var Con Rel 0) (G : NestedSequent Name Var Con Rel) :
    G.freeVars ⊆ (G.addForm w φ).freeVars := by
  intro x hx
  by_cases hw : w ∈ G.names
  · rw [NestedSequent.freeVars_addForm_eq φ hw]
    exact Or.inl hx
  · rw [NestedSequent.addForm_def, NestedSequent.mapLocal_eq_self_of_notMem _ hw]
    exact hx

private theorem freeVars_subset_addTerm [DecidableEq Name] (w : Name) (t : Term Var Con)
    (G : NestedSequent Name Var Con Rel) :
    G.freeVars ⊆ (G.addTerm w t).freeVars := by
  intro x hx
  by_cases hw : w ∈ G.names
  · rw [NestedSequent.freeVars_addTerm_eq t hw]
    exact Or.inl hx
  · rw [NestedSequent.addTerm_def, NestedSequent.mapLocal_eq_self_of_notMem _ hw]
    exact hx

private theorem mem_vertices_of_mem_vertices_addTerm2 [DecidableEq Name]
    {G : NestedSequent Name Var Con Rel} {w w' : Name} {t : Term Var Con}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    (hwn : G.WellNamed) (hv : (w', sg, fs) ∈ ((G.addTerm w t).addTerm w t).vertices) :
    ∃ sg', (w', sg', fs) ∈ (G.addTerm w t).vertices ∧ ∀ r ∈ sg, r ∈ sg' := by
  have hwn1 : (G.addTerm w t).WellNamed := (G.wellNamed_addTerm_iff w t).mpr hwn
  rw [NestedSequent.addTerm_def] at hv
  rcases ((G.addTerm w t).mem_vertices_mapLocal_iff _ hwn1).mp hv with
    ⟨_, hv1⟩ | ⟨rfl, sg₁, fs₁, hv1, rfl, rfl⟩
  · exact ⟨sg, hv1, fun _ h ↦ h⟩
  · have hv1' := hv1
    rw [NestedSequent.addTerm_def] at hv1'
    rcases (G.mem_vertices_mapLocal_iff _ hwn).mp hv1' with
      ⟨hne, _⟩ | ⟨_, sg₀, fs₀, _, rfl, rfl⟩
    · exact absurd rfl hne
    · refine ⟨t :: sg₀, hv1, fun r hr ↦ ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact List.mem_cons_self
      · exact hr'

private theorem mem_vertices_of_mem_vertices_addForm2 [DecidableEq Name]
    {G : NestedSequent Name Var Con Rel} {w w' : Name} {φ : Formula Var Con Rel 0}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    (hwn : G.WellNamed) (hv : (w', sg, fs) ∈ ((G.addForm w φ).addForm w φ).vertices) :
    ∃ fs', (w', sg, fs') ∈ (G.addForm w φ).vertices ∧ ∀ ξ ∈ fs, ξ ∈ fs' := by
  have hwn1 : (G.addForm w φ).WellNamed := (G.wellNamed_addForm_iff w φ).mpr hwn
  rw [NestedSequent.addForm_def] at hv
  rcases ((G.addForm w φ).mem_vertices_mapLocal_iff _ hwn1).mp hv with
    ⟨_, hv1⟩ | ⟨rfl, sg₁, fs₁, hv1, rfl, rfl⟩
  · exact ⟨fs, hv1, fun _ h ↦ h⟩
  · have hv1' := hv1
    rw [NestedSequent.addForm_def] at hv1'
    rcases (G.mem_vertices_mapLocal_iff _ hwn).mp hv1' with
      ⟨hne, _⟩ | ⟨_, sg₀, fs₀, _, rfl, rfl⟩
    · exact absurd rfl hne
    · refine ⟨φ :: fs₀, hv1, fun ξ hξ ↦ ?_⟩
      rcases List.mem_cons.mp hξ with rfl | hξ'
      · exact List.mem_cons_self
      · exact hξ'

private theorem eraseTerm2_of_nodeEqv_addTerm2_addForm [DecidableEq Name]
    {G base : NestedSequent Name Var Con Rel} {w w' : Name}
    {t : Term Var Con} {ψ : Formula Var Con Rel 0}
    (hwnG : G.WellNamed) (hw : w ∈ G.names)
    (heqv : NodeEqv ((G.addTerm w t).addTerm w t) (base.addForm w' ψ)) :
    ∃ base₂ : NestedSequent Name Var Con Rel,
      base₂.WellNamed ∧ base₂.names = base.names ∧
      NodeEqv base ((base₂.addTerm w t).addTerm w t) ∧
      NodeEqv (G.addTerm w t) ((base₂.addTerm w t).addForm w' ψ) := by
  have hwn2 : ((G.addTerm w t).addTerm w t).WellNamed := by simp [hwnG]
  have hwn_b : base.WellNamed :=
    (base.wellNamed_addForm_iff w' ψ).mp (heqv.wellNamed_iff.mp hwn2)
  obtain ⟨⟨sgG, fsG, _⟩, hfindG⟩ :=
    Option.isSome_iff_exists.mp ((G.findNode?_isSome_iff_mem_names w).mpr hw)
  have hv2 : (w, t :: t :: sgG, fsG) ∈ ((G.addTerm w t).addTerm w t).vertices :=
    NestedSequent.findNode?_mem_vertices
      (findNode?_addTerm_self w t (findNode?_addTerm_self w t hfindG))
  obtain ⟨sg1, fs1, hsg1, _, hv1⟩ := heqv.mem_vertices hv2
  rw [NestedSequent.addForm_def] at hv1
  have hmem_b : ∃ fs_b, (w, sg1, fs_b) ∈ base.vertices := by
    rcases (base.mem_vertices_mapLocal_iff _ hwn_b).mp hv1 with
      ⟨_, hv_b⟩ | ⟨rfl, sg₀, fs₀, hv_b, rfl, _⟩
    · exact ⟨fs1, hv_b⟩
    · exact ⟨fs₀, hv_b⟩
  obtain ⟨fs_b, hv_b⟩ := hmem_b
  have ht1 : t ∈ sg1 := hsg1.mem_iff.mp List.mem_cons_self
  let base₁ := base.eraseTerm w t
  have hwn1 : base₁.WellNamed := (base.wellNamed_eraseTerm_iff w t).mpr hwn_b
  have heqv1 : NodeEqv base (base₁.addTerm w t) := base.nodeEqv_addTerm_eraseTerm hwn_b hv_b ht1
  have hw1 : w ∈ base₁.names := by
    rw [NestedSequent.names_eraseTerm]
    exact base.fst_mem_names_of_mem_vertices hv_b
  obtain ⟨⟨sg2, fs2, _⟩, hfind2⟩ :=
    Option.isSome_iff_exists.mp ((base₁.findNode?_isSome_iff_mem_names w).mpr hw1)
  have hv2_b1 : (w, sg2, fs2) ∈ base₁.vertices := base₁.findNode?_mem_vertices hfind2
  have hv2_add : (w, t :: sg2, fs2) ∈ (base₁.addTerm w t).vertices :=
    NestedSequent.findNode?_mem_vertices (findNode?_addTerm_self w t hfind2)
  obtain ⟨sg_b', fs_b', hsg2, _, hv_b'⟩ := heqv1.symm.mem_vertices hv2_add
  obtain ⟨rfl, _⟩ := hwn_b.vertices_inj hv_b' hv_b
  have hperm2 : sg2.Perm (t :: sgG) := (List.perm_cons t).mp (hsg2.trans hsg1.symm)
  have ht2 : t ∈ sg2 := hperm2.mem_iff.mpr List.mem_cons_self
  let base₂ := base₁.eraseTerm w t
  have hwn2_b : base₂.WellNamed := (base₁.wellNamed_eraseTerm_iff w t).mpr hwn1
  have heqv2 : NodeEqv base₁ (base₂.addTerm w t) :=
    base₁.nodeEqv_addTerm_eraseTerm hwn1 hv2_b1 ht2
  have hbase_eqv : NodeEqv base ((base₂.addTerm w t).addTerm w t) :=
    heqv1.trans (NodeEqv.addTerm w t heqv2)
  have h1 : NodeEqv ((G.addTerm w t).addTerm w t)
      (((base₂.addForm w' ψ).addTerm w t).addTerm w t) := by
    refine heqv.trans ?_
    rw [NestedSequent.addForm_addTerm_comm, NestedSequent.addForm_addTerm_comm]
    exact NodeEqv.addForm w' ψ hbase_eqv
  have h2 : NodeEqv (G.addTerm w t) ((base₂.addForm w' ψ).addTerm w t) :=
    NodeEqv.addTerm_cancel w t (by simp [hwnG]) h1
  rw [NestedSequent.addForm_addTerm_comm] at h2
  exact ⟨base₂, hwn2_b, by simp [base₂, base₁], hbase_eqv, h2⟩

private theorem split_addForm2_offPrincipal [DecidableEq Name]
    {G base : NestedSequent Name Var Con Rel} {w w' : Name} {φ ψ : Formula Var Con Rel 0}
    (hwnG : G.WellNamed) (hw : w ∈ G.names) (hw' : w' ∈ base.names)
    (hneq : ¬ (w' = w ∧ φ = ψ))
    (heqv : NodeEqv ((G.addForm w φ).addForm w φ) (base.addForm w' ψ)) :
    ∃ base₂ : NestedSequent Name Var Con Rel,
      base₂.WellNamed ∧ base₂.names = base.names ∧
      NodeEqv base ((base₂.addForm w φ).addForm w φ) ∧
      NodeEqv (G.addForm w φ) ((base₂.addForm w φ).addForm w' ψ) := by
  have hwn2 : ((G.addForm w φ).addForm w φ).WellNamed := by simp [hwnG]
  have hwn_b : base.WellNamed :=
    (base.wellNamed_addForm_iff w' ψ).mp (heqv.wellNamed_iff.mp hwn2)
  rcases NodeEqv.split_addForm hwn_b hw' (by simp [hw]) heqv.symm with
    ⟨rfl, rfl, _⟩ | ⟨base₁, hwn1, hnames1, _, _, hbase1, hG1⟩
  · exact absurd ⟨rfl, rfl⟩ hneq
  · rcases NodeEqv.split_addForm hwn1 (hnames1 ▸ hw') hw hG1.symm with
      ⟨rfl, rfl, _⟩ | ⟨base₂, hwn2', hnames2, _, _, hbase2, hG2⟩
    · exact absurd ⟨rfl, rfl⟩ hneq
    · refine ⟨base₂, hwn2', hnames2.trans hnames1,
        hbase1.trans (NodeEqv.addForm w φ hbase2), ?_⟩
      exact (NodeEqv.addForm w φ hG2).trans (NestedSequent.addForm_comm w' w ψ φ base₂)

private theorem unpack_ec_edges [DecidableEq Name] {w u₁ u₂ : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    (he₁ : (w, u₁) ∈ G.edges) (he₂ : (w, u₂) ∈ G.edges) (hne : u₁ ≠ u₂) :
    ∃ sg₀ fs₀ cs₀ H₁ H₂,
      G.findNode? w = some (sg₀, fs₀, cs₀) ∧ H₁ ∈ cs₀ ∧ H₂ ∈ cs₀ ∧
      H₁.name = u₁ ∧ H₂.name = u₂ ∧ u₁ ∈ G.names ∧ u₁ ∉ H₂.names := by
  obtain ⟨sg₀, fs₀, cs₀, H₁, hfind, hH₁, hHu₁⟩ :=
    (G.mem_edges_iff_findNode? hwn).mp he₁
  obtain ⟨_, _, _, H₂, hfind', hH₂, hHu₂⟩ :=
    (G.mem_edges_iff_findNode? hwn).mp he₂
  rw [hfind, Option.some.injEq, Prod.mk.injEq] at hfind'
  rcases hfind' with ⟨_, _, rfl⟩
  have hHne : H₁ ≠ H₂ :=
    fun heq ↦ hne (hHu₁.symm.trans ((congrArg NestedSequent.name heq).trans hHu₂))
  have hwn_w := G.wellNamed_of_findNode? hwn hfind
  rw [NestedSequent.wellNamed_iff, NestedSequent.names_node, List.nodup_cons] at hwn_w
  exact ⟨sg₀, fs₀, cs₀, H₁, H₂, hfind, hH₁, hH₂, hHu₁, hHu₂,
    (G.mem_names_of_mem_edges he₁).2,
    NestedSequent.WellNamed.child_notMem_names_of_ne hwn_w.2 hH₁ hH₂ hHne
      (hHu₁ ▸ H₁.name_mem_names)⟩

private theorem wellNamed_mergeChild [DecidableEq Name] {w u₁ u₂ : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    (he₁ : (w, u₁) ∈ G.edges) (he₂ : (w, u₂) ∈ G.edges) (hne : u₁ ≠ u₂) :
    (G.mergeChild w u₁ u₂).WellNamed := by
  obtain ⟨_, _, _, _, H₂, hfind, _, hH₂, _, hHu₂, _, _⟩ := unpack_ec_edges hwn he₁ he₂ hne
  rw [NestedSequent.mergeChild_def]
  exact NestedSequent.WellNamed.shiftChild hwn hfind hH₂ hHu₂

private theorem notMem_names_mergeChild_of_notMem [DecidableEq Name] {w u₁ u₂ z : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    (he₁ : (w, u₁) ∈ G.edges) (he₂ : (w, u₂) ∈ G.edges) (hne : u₁ ≠ u₂)
    (hz : z ∉ G.names) : z ∉ (G.mergeChild w u₁ u₂).names := by
  obtain ⟨_, _, _, _, H₂, hfind, _, hH₂, _, hHu₂, hu₁G, hu₁H₂⟩ := unpack_ec_edges hwn he₁ he₂ hne
  rw [NestedSequent.mergeChild_def,
    NestedSequent.mem_names_shiftChild_iff hwn hfind hH₂ hHu₂ hu₁G hu₁H₂]
  exact fun h ↦ hz h.1

private theorem mem_names_mergeChild_map [DecidableEq Name] {w u₁ u₂ z : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    (he₁ : (w, u₁) ∈ G.edges) (he₂ : (w, u₂) ∈ G.edges) (hne : u₁ ≠ u₂)
    (hz : z ∈ G.names) :
    (if z = u₂ then u₁ else z) ∈ (G.mergeChild w u₁ u₂).names := by
  obtain ⟨_, _, _, _, H₂, hfind, _, hH₂, _, hHu₂, hu₁G, hu₁H₂⟩ := unpack_ec_edges hwn he₁ he₂ hne
  rw [NestedSequent.mergeChild_def]
  exact NestedSequent.mem_names_shiftChild_map hwn hfind hH₂ hHu₂ hu₁G hu₁H₂ hz

private theorem mem_vertices_mergeChild_map [DecidableEq Name] {w u₁ u₂ k : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    (he₁ : (w, u₁) ∈ G.edges) (he₂ : (w, u₂) ∈ G.edges) (hne : u₁ ≠ u₂)
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    (hv : (k, sg, fs) ∈ G.vertices) :
    ∃ sg' fs', ((if k = u₂ then u₁ else k), sg', fs') ∈ (G.mergeChild w u₁ u₂).vertices ∧
      (∀ t ∈ sg, t ∈ sg') ∧ (∀ φ ∈ fs, φ ∈ fs') := by
  obtain ⟨_, _, _, _, H₂, hfind, _, hH₂, _, hHu₂, hu₁G, hu₁H₂⟩ := unpack_ec_edges hwn he₁ he₂ hne
  rw [NestedSequent.mergeChild_def]
  exact NestedSequent.mem_vertices_shiftChild_map hwn hfind hH₂ hHu₂ hu₁G hu₁H₂ hv

private theorem nodeEqv_addForm_mergeChild [DecidableEq Name] {w u₁ u₂ k : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    (he₁ : (w, u₁) ∈ G.edges) (he₂ : (w, u₂) ∈ G.edges) (hne : u₁ ≠ u₂)
    (φ : Formula Var Con Rel 0) :
    NodeEqv ((G.addForm k φ).mergeChild w u₁ u₂)
      ((G.mergeChild w u₁ u₂).addForm (if k = u₂ then u₁ else k) φ) := by
  obtain ⟨_, _, _, _, H₂, hfind, _, hH₂, _, hHu₂, _, hu₁H₂⟩ := unpack_ec_edges hwn he₁ he₂ hne
  rw [NestedSequent.mergeChild_def, NestedSequent.mergeChild_def]
  exact NestedSequent.nodeEqv_addForm_shiftChild hwn hfind hH₂ hHu₂ hu₁H₂ k φ

private theorem nodeEqv_addTerm_mergeChild [DecidableEq Name] {w u₁ u₂ k : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    (he₁ : (w, u₁) ∈ G.edges) (he₂ : (w, u₂) ∈ G.edges) (hne : u₁ ≠ u₂)
    (t : Term Var Con) :
    NodeEqv ((G.addTerm k t).mergeChild w u₁ u₂)
      ((G.mergeChild w u₁ u₂).addTerm (if k = u₂ then u₁ else k) t) := by
  obtain ⟨_, _, _, _, H₂, hfind, _, hH₂, _, hHu₂, _, hu₁H₂⟩ := unpack_ec_edges hwn he₁ he₂ hne
  rw [NestedSequent.mergeChild_def, NestedSequent.mergeChild_def]
  exact NestedSequent.nodeEqv_addTerm_shiftChild hwn hfind hH₂ hHu₂ hu₁H₂ k t

private theorem nodeEqv_addChild_mergeChild [DecidableEq Name] {w u₁ u₂ k : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    (he₁ : (w, u₁) ∈ G.edges) (he₂ : (w, u₂) ∈ G.edges) (hne : u₁ ≠ u₂)
    (K : NestedSequent Name Var Con Rel) (hdisj : ∀ z ∈ K.names, z ∉ G.names) :
    NodeEqv ((G.addChild k K).mergeChild w u₁ u₂)
      ((G.mergeChild w u₁ u₂).addChild (if k = u₂ then u₁ else k) K) := by
  obtain ⟨_, _, _, _, H₂, hfind, _, hH₂, _, hHu₂, hu₁G, hu₁H₂⟩ := unpack_ec_edges hwn he₁ he₂ hne
  rw [NestedSequent.mergeChild_def, NestedSequent.mergeChild_def]
  exact NestedSequent.nodeEqv_addChild_shiftChild hwn hfind hH₂ hHu₂ hu₁H₂ k K hdisj
    (fun hm ↦ hdisj u₁ hm hu₁G)

private theorem propPathLang_mergeChild_of_edges [DecidableEq Name] {w u₁ u₂ a b : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    (he₁ : (w, u₁) ∈ G.edges) (he₂ : (w, u₂) ∈ G.edges) (hne : u₁ ≠ u₂)
    {L : Set SetRel.PathWord} (hp : G.PropPathLang a L b) :
    (G.mergeChild w u₁ u₂).PropPathLang (if a = u₂ then u₁ else a) L
      (if b = u₂ then u₁ else b) := by
  obtain ⟨_, _, _, H₁, H₂, hfind, hH₁, hH₂, hHu₁, hHu₂, _, _⟩ := unpack_ec_edges hwn he₁ he₂ hne
  exact NestedSequent.propPathLang_mergeChild hwn hfind hH₁ hH₂ hHu₁ hHu₂ hne hp

private theorem dpSideCond_mergeChild_of_edges [DecidableEq Name] {C : Set FrameCond}
    {mode : DpMode} {w u₁ u₂ a b : Name} {G : NestedSequent Name Var Con Rel}
    (hwn : G.WellNamed) (he₁ : (w, u₁) ∈ G.edges) (he₂ : (w, u₂) ∈ G.edges) (hne : u₁ ≠ u₂)
    (hsc : dpSideCond C mode G a b) :
    dpSideCond C mode (G.mergeChild w u₁ u₂)
      (if a = u₂ then u₁ else a) (if b = u₂ then u₁ else b) := by
  obtain ⟨_, _, _, H₁, H₂, hfind, hH₁, hH₂, hHu₁, hHu₂, _, _⟩ := unpack_ec_edges hwn he₁ he₂ hne
  exact dpSideCond_mergeChild hwn hfind hH₁ hH₂ hHu₁ hHu₂ hne hsc

private theorem ctr_of_mem_at_height [DecidableEq Name] {C : Set FrameCond} {mode : DpMode}
    {h : ℕ} {G : NestedSequent Name Var Con Rel} {w : Name}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)} {φ : Formula Var Con Rel 0}
    (hctr : ∀ {G' : NestedSequent Name Var Con Rel} (w' : Name) (φ' : Formula Var Con Rel 0),
      Derivable C mode h ((G'.addForm w' φ').addForm w' φ') →
      Derivable C mode h (G'.addForm w' φ'))
    (hwn : G.WellNamed) (hv : (w, sg, fs) ∈ G.vertices) (hφ : φ ∈ fs)
    (d : Derivable C mode h (G.addForm w φ)) : Derivable C mode h G := by
  have heqv := NestedSequent.nodeEqv_addForm_eraseForm hwn hv hφ
  exact Derivable.nodeEqv heqv.symm (hctr w φ (Derivable.nodeEqv (NodeEqv.addForm w φ heqv) d))

end Helpers

section TermContraction

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem tc_ax_case [DecidableEq Name] {C : Set FrameCond} {mode : DpMode}
    {h : ℕ} {G : NestedSequent Name Var Con Rel} {w w' : Name} {t : Term Var Con}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)} {φ : Formula Var Con Rel 0}
    (hwn : ((G.addTerm w t).addTerm w t).WellNamed)
    (hv : (w', sg, fs) ∈ ((G.addTerm w t).addTerm w t).vertices)
    (hφ : φ ∈ fs) (hlit : φ.IsLiteral) (hneg : φ.neg ∈ fs) :
    Derivable C mode h (G.addTerm w t) := by
  have hwnG : G.WellNamed := by simpa using hwn
  have hwn1 : (G.addTerm w t).WellNamed := by simp [hwnG]
  obtain ⟨sg', hv', _⟩ := mem_vertices_of_mem_vertices_addTerm2 hwnG hv
  exact Derivable.ax w' sg' fs φ hwn1 hv' hφ hlit hneg

public section

/-- **Lemma (`lem:ec-admiss`, `tc`)**: height-preserving admissibility of term contraction `tc`
in `NQ°.K(C)`. -/
theorem lem_tc_admiss [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} :
    ∀ {h : ℕ} {G : NestedSequent Name Var Con Rel} (w : Name) (t : Term Var Con),
      Derivable C mode h ((G.addTerm w t).addTerm w t) → Derivable C mode h (G.addTerm w t)
  | 0, G, w, t, d => by
    cases d with
    | ax w' sg fs φ hwn hv hφ hlit hneg => exact tc_ax_case hwn hv hφ hlit hneg
  | h + 1, G, w, t, d => by
    have hwn2 := d.wellNamed
    have hwnG : G.WellNamed := by simpa using hwn2
    by_cases hw : w ∈ G.names
    · cases d with
      | ax w' sg fs φ hwn hv hφ hlit hneg => exact tc_ax_case hwn hv hφ hlit hneg
      | or w' φ ψ base _ hw' heqv dprem =>
        obtain ⟨base₂, _, hnames2, hbase_eqv, heqv'⟩ :=
          eraseTerm2_of_nodeEqv_addTerm2_addForm hwnG hw heqv
        have dprem' : Derivable C mode h
            ((((base₂.addForm w' φ).addForm w' ψ).addTerm w t).addTerm w t) := by
          refine dprem.nodeEqv ?_
          have h1 := (NodeEqv.addForm w' φ hbase_eqv).addForm w' ψ
          rwa [← NestedSequent.addForm_addTerm_comm, ← NestedSequent.addForm_addTerm_comm,
            ← NestedSequent.addForm_addTerm_comm, ← NestedSequent.addForm_addTerm_comm] at h1
        have ih := lem_tc_admiss w t dprem'
        rw [NestedSequent.addForm_addTerm_comm, NestedSequent.addForm_addTerm_comm] at ih
        exact Derivable.or w' φ ψ (base₂.addTerm w t) (G.addTerm w t)
          (by simp [hnames2, hw']) heqv' ih
      | and w' φ ψ base _ hw' heqv d₁ d₂ =>
        obtain ⟨base₂, _, hnames2, hbase_eqv, heqv'⟩ :=
          eraseTerm2_of_nodeEqv_addTerm2_addForm hwnG hw heqv
        have d₁' : Derivable C mode h (((base₂.addForm w' φ).addTerm w t).addTerm w t) := by
          refine d₁.nodeEqv ?_
          have h1 := NodeEqv.addForm w' φ hbase_eqv
          rwa [← NestedSequent.addForm_addTerm_comm, ← NestedSequent.addForm_addTerm_comm] at h1
        have d₂' : Derivable C mode h (((base₂.addForm w' ψ).addTerm w t).addTerm w t) := by
          refine d₂.nodeEqv ?_
          have h1 := NodeEqv.addForm w' ψ hbase_eqv
          rwa [← NestedSequent.addForm_addTerm_comm, ← NestedSequent.addForm_addTerm_comm] at h1
        have ih₁ := lem_tc_admiss w t d₁'
        have ih₂ := lem_tc_admiss w t d₂'
        rw [NestedSequent.addForm_addTerm_comm] at ih₁ ih₂
        exact Derivable.and w' φ ψ (base₂.addTerm w t) (G.addTerm w t)
          (by simp [hnames2, hw']) heqv' ih₁ ih₂
      | ex w' sg fs r ψ _ hv ht hex dprem =>
        obtain ⟨sg', hv', hsub⟩ := mem_vertices_of_mem_vertices_addTerm2 hwnG hv
        rw [← NestedSequent.addForm_addTerm_comm,
          ← NestedSequent.addForm_addTerm_comm] at dprem
        have ih := lem_tc_admiss w t dprem
        rw [NestedSequent.addForm_addTerm_comm] at ih
        exact Derivable.ex w' sg' fs r ψ (G.addTerm w t) hv' (hsub r ht) hex ih
      | all w' y ψ base _ hw' heqv hy dprem =>
        obtain ⟨base₂, _, hnames2, hbase_eqv, heqv'⟩ :=
          eraseTerm2_of_nodeEqv_addTerm2_addForm hwnG hw heqv
        have dprem' : Derivable C mode h
            ((((base₂.addTerm w' (.fvar y)).addForm w' (ψ.open0 (.fvar y))).addTerm w t).addTerm
              w t) := by
          refine dprem.nodeEqv ?_
          have h1 := NodeEqv.addTerm w' (.fvar y) hbase_eqv
          have h2 := (h1.trans (NestedSequent.addTerm_comm w w' t (.fvar y)
            (base₂.addTerm w t))).trans
            (NodeEqv.addTerm w t (NestedSequent.addTerm_comm w w' t (.fvar y) base₂))
          have h3 := NodeEqv.addForm w' (ψ.open0 (.fvar y)) h2
          rw [NestedSequent.addForm_addTerm_comm, NestedSequent.addForm_addTerm_comm]
          exact h3
        have ih := lem_tc_admiss w t dprem'
        rw [NestedSequent.addForm_addTerm_comm] at ih
        have ih' := ih.nodeEqv
          ((NestedSequent.addTerm_comm w' w (.fvar y) t base₂).addForm w' (ψ.open0 (.fvar y)))
        have hy' : y ∉ (G.addTerm w t).freeVars :=
          fun hm ↦ hy (freeVars_subset_addTerm w t (G.addTerm w t) hm)
        exact Derivable.all w' y ψ (base₂.addTerm w t) (G.addTerm w t)
          (by simp [hnames2, hw']) heqv' hy' ih'
      | dia w' u sg fs φ _ hv hdia hu hpath dprem =>
        obtain ⟨sg', hv', _⟩ := mem_vertices_of_mem_vertices_addTerm2 hwnG hv
        rw [← NestedSequent.addForm_addTerm_comm,
          ← NestedSequent.addForm_addTerm_comm] at dprem
        have ih := lem_tc_admiss w t dprem
        rw [NestedSequent.addForm_addTerm_comm] at ih
        rw [NestedSequent.addTerm_def, NestedSequent.propPathLang_mapLocal] at hpath
        exact Derivable.dia w' u sg' fs φ (G.addTerm w t) hv' hdia (by simpa using hu) hpath ih
      | box w' u φ base _ hw' heqv hu dprem =>
        obtain ⟨base₂, _, hnames2, hbase_eqv, heqv'⟩ :=
          eraseTerm2_of_nodeEqv_addTerm2_addForm hwnG hw heqv
        have hw_b : w ∈ base.names := by
          simpa using heqv.names_perm.mem_iff.mp (by simp [hw])
        have hwu : w ≠ u := fun hEq ↦ hu (hEq ▸ hw_b)
        have hw_not_u :
            w ∉ (NestedSequent.node u [] [φ] [] : NestedSequent Name Var Con Rel).names := by
          simp [hwu]
        have dprem' : Derivable C mode h
            (((base₂.addChild w' (.node u [] [φ] [])).addTerm w t).addTerm w t) := by
          refine dprem.nodeEqv ?_
          have h1 := NodeEqv.addChild w' hbase_eqv (.refl (.node u [] [φ] []))
          rwa [← NestedSequent.addChild_addTerm_comm hw_not_u,
            ← NestedSequent.addChild_addTerm_comm hw_not_u] at h1
        have ih := lem_tc_admiss w t dprem'
        rw [NestedSequent.addChild_addTerm_comm hw_not_u] at ih
        exact Derivable.box w' u φ (base₂.addTerm w t) (G.addTerm w t)
          (by simp [hnames2, hw']) heqv' (by simp [hnames2, hu]) ih
      | nidref w' r _ hw' dprem =>
        rw [← NestedSequent.addForm_addTerm_comm,
          ← NestedSequent.addForm_addTerm_comm] at dprem
        have ih := lem_tc_admiss w t dprem
        rw [NestedSequent.addForm_addTerm_comm] at ih
        exact Derivable.nidref w' r (G.addTerm w t) (by simpa using hw') ih
      | idrep w' sg fs r s N _ hv hneq hneg hN dprem =>
        obtain ⟨sg', hv', _⟩ := mem_vertices_of_mem_vertices_addTerm2 hwnG hv
        rw [← NestedSequent.addForm_addTerm_comm,
          ← NestedSequent.addForm_addTerm_comm] at dprem
        have ih := lem_tc_admiss w t dprem
        rw [NestedSequent.addForm_addTerm_comm] at ih
        exact Derivable.idrep w' sg' fs r s N (G.addTerm w t) hv' hneq hneg hN ih
      | drep w' sg fs r s _ hv hr hneq dprem =>
        obtain ⟨sg', hv', hsub⟩ := mem_vertices_of_mem_vertices_addTerm2 hwnG hv
        have dprem' := dprem.nodeEqv
          ((NestedSequent.addTerm_comm w w' t s (G.addTerm w t)).trans
            (NodeEqv.addTerm w t (NestedSequent.addTerm_comm w w' t s G)))
        have ih := (lem_tc_admiss w t dprem').nodeEqv
          (NestedSequent.addTerm_comm w' w s t G)
        exact Derivable.drep w' sg' fs r s (G.addTerm w t) hv' (hsub r hr) hneq ih
      | idrig w' u sg fs r s _ hv hneq hu hne dprem =>
        obtain ⟨sg', hv', _⟩ := mem_vertices_of_mem_vertices_addTerm2 hwnG hv
        rw [← NestedSequent.addForm_addTerm_comm,
          ← NestedSequent.addForm_addTerm_comm] at dprem
        have ih := lem_tc_admiss w t dprem
        rw [NestedSequent.addForm_addTerm_comm] at ih
        exact Derivable.idrig w' u sg' fs r s (G.addTerm w t) hv' hneq (by simpa using hu) hne ih
      | dp w' u sg fs r _ hdom hv hr hu hne hsc dprem =>
        obtain ⟨sg', hv', hsub⟩ := mem_vertices_of_mem_vertices_addTerm2 hwnG hv
        rw [NestedSequent.addTerm_def, dpSideCond_mapLocal] at hsc
        have dprem' := dprem.nodeEqv
          ((NestedSequent.addTerm_comm w u t r (G.addTerm w t)).trans
            (NodeEqv.addTerm w t (NestedSequent.addTerm_comm w u t r G)))
        have ih := (lem_tc_admiss w t dprem').nodeEqv
          (NestedSequent.addTerm_comm u w r t G)
        exact Derivable.dp w' u sg' fs r (G.addTerm w t) hdom hv' (hsub r hr)
          (by simpa using hu) hne hsc ih
      | d w' u _ hser hw' hu dprem =>
        have huG : u ∉ G.names := by simpa using hu
        have hwu : w ≠ u := fun hEq ↦ huG (hEq ▸ hw)
        have hw_not_u :
            w ∉ (NestedSequent.node u [] [] [] : NestedSequent Name Var Con Rel).names := by
          simp [hwu]
        rw [← NestedSequent.addChild_addTerm_comm hw_not_u,
          ← NestedSequent.addChild_addTerm_comm hw_not_u] at dprem
        have ih := lem_tc_admiss w t dprem
        rw [NestedSequent.addChild_addTerm_comm hw_not_u] at ih
        exact Derivable.d w' u (G.addTerm w t) hser (by simpa using hw') (by simpa using hu) ih
      | ne w' y _ hne hw' hy dprem =>
        have dprem' := dprem.nodeEqv
          ((NestedSequent.addTerm_comm w w' t (.fvar y) (G.addTerm w t)).trans
            (NodeEqv.addTerm w t (NestedSequent.addTerm_comm w w' t (.fvar y) G)))
        have ih := (lem_tc_admiss w t dprem').nodeEqv
          (NestedSequent.addTerm_comm w' w (.fvar y) t G)
        have hy' : y ∉ (G.addTerm w t).freeVars :=
          fun hm ↦ hy (freeVars_subset_addTerm w t (G.addTerm w t) hm)
        exact Derivable.ne w' y (G.addTerm w t) hne (by simpa using hw') hy' ih
      | cd w' r _ hcd hw' dprem =>
        have dprem' := dprem.nodeEqv
          ((NestedSequent.addTerm_comm w w' t r (G.addTerm w t)).trans
            (NodeEqv.addTerm w t (NestedSequent.addTerm_comm w w' t r G)))
        have ih := (lem_tc_admiss w t dprem').nodeEqv
          (NestedSequent.addTerm_comm w' w r t G)
        exact Derivable.cd w' r (G.addTerm w t) hcd (by simpa using hw') ih
    · rw [NestedSequent.addTerm_def, NestedSequent.mapLocal_eq_self_of_notMem _ (by simp [hw])] at d
      exact d

/-- Membership corollary for `lem_tc_admiss`: if `t` already belongs to component `w`, then
`G.addTerm w t` contracts to `G` at the same height. -/
theorem lem_tc_admiss_of_mem [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    {w : Name} {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)} {t : Term Var Con}
    (hwn : G.WellNamed) (hv : (w, sg, fs) ∈ G.vertices) (ht : t ∈ sg)
    (d : Derivable C mode h (G.addTerm w t)) : Derivable C mode h G := by
  have heqv := NestedSequent.nodeEqv_addTerm_eraseTerm hwn hv ht
  exact Derivable.nodeEqv heqv.symm
    (lem_tc_admiss w t (Derivable.nodeEqv (NodeEqv.addTerm w t heqv) d))

end

end TermContraction

section FormulaAndExternalContraction

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem ctr_ax_case [DecidableEq Name] {C : Set FrameCond} {mode : DpMode}
    {h : ℕ} {G : NestedSequent Name Var Con Rel} {w w' : Name} {φ : Formula Var Con Rel 0}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)} {ψ : Formula Var Con Rel 0}
    (hwn : ((G.addForm w φ).addForm w φ).WellNamed)
    (hv : (w', sg, fs) ∈ ((G.addForm w φ).addForm w φ).vertices)
    (hψ : ψ ∈ fs) (hlit : ψ.IsLiteral) (hneg : ψ.neg ∈ fs) :
    Derivable C mode h (G.addForm w φ) := by
  have hwnG : G.WellNamed := by simpa using hwn
  have hwn1 : (G.addForm w φ).WellNamed := by simp [hwnG]
  obtain ⟨fs', hv', hsub⟩ := mem_vertices_of_mem_vertices_addForm2 hwnG hv
  exact Derivable.ax w' sg fs' ψ hwn1 hv' (hsub ψ hψ) hlit (hsub ψ.neg hneg)

private theorem ec_ax_case [DecidableEq Name] {C : Set FrameCond} {mode : DpMode}
    {h : ℕ} {G : NestedSequent Name Var Con Rel} {w u₁ u₂ w' : Name}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)} {φ : Formula Var Con Rel 0}
    (hwn : G.WellNamed) (he₁ : (w, u₁) ∈ G.edges) (he₂ : (w, u₂) ∈ G.edges) (hne : u₁ ≠ u₂)
    (hv : (w', sg, fs) ∈ G.vertices) (hφ : φ ∈ fs) (hlit : φ.IsLiteral) (hneg : φ.neg ∈ fs) :
    Derivable C mode h (G.mergeChild w u₁ u₂) := by
  obtain ⟨sg', fs', hv', _, hsub⟩ := mem_vertices_mergeChild_map hwn he₁ he₂ hne hv
  exact Derivable.ax (if w' = u₂ then u₁ else w') sg' fs' φ
    (wellNamed_mergeChild hwn he₁ he₂ hne) hv' (hsub φ hφ) hlit (hsub φ.neg hneg)

private theorem ctr_or_case [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ}
    (ih_ctr : ∀ {G' : NestedSequent Name Var Con Rel} (w' : Name) (φ' : Formula Var Con Rel 0),
      Derivable C mode h ((G'.addForm w' φ').addForm w' φ') →
      Derivable C mode h (G'.addForm w' φ'))
    {G base : NestedSequent Name Var Con Rel} {w w' : Name}
    {φ a b : Formula Var Con Rel 0}
    (hwnG : G.WellNamed) (hw : w ∈ G.names) (hw' : w' ∈ base.names)
    (heqv : NodeEqv ((G.addForm w φ).addForm w φ) (base.addForm w' (a.or b)))
    (dprem : Derivable C mode h ((base.addForm w' a).addForm w' b)) :
    Derivable C mode (h + 1) (G.addForm w φ) := by
  classical
  by_cases hprinc : w' = w ∧ φ = a.or b
  · rcases hprinc with ⟨hw_eq, rfl⟩
    rw [hw_eq] at heqv dprem
    have hwn1 : (G.addForm w (a.or b)).WellNamed := by simp [hwnG]
    have hG_base : NodeEqv (G.addForm w (a.or b)) base :=
      NodeEqv.addForm_cancel w (a.or b) hwn1 heqv
    have heqv_inv : NodeEqv ((base.addForm w a).addForm w b)
        (((G.addForm w a).addForm w b).addForm w (a.or b)) :=
      ((NodeEqv.addForm w b (NodeEqv.addForm w a hG_base.symm)).trans
        (NodeEqv.addForm w b (NestedSequent.addForm_comm w w (a.or b) a G))).trans
        (NestedSequent.addForm_comm w w (a.or b) b (G.addForm w a))
    have hw_ab : w ∈ ((G.addForm w a).addForm w b).names := by
      simp only [NestedSequent.names_addForm]; exact hw
    have dinv := lem_or_inver (base := (G.addForm w a).addForm w b) (w := w) (φ := a) (ψ := b)
      hw_ab heqv_inv dprem
    have d_c1 := ih_ctr w b (dinv.nodeEqv
      (NodeEqv.addForm w b (NestedSequent.addForm_comm w w b a (G.addForm w a))))
    have d_c1' := d_c1.nodeEqv
      ((NestedSequent.addForm_comm w w a b (G.addForm w a)).trans
        (NodeEqv.addForm w a (NestedSequent.addForm_comm w w a b G)))
    have d_c2 := (ih_ctr w a d_c1').nodeEqv (NestedSequent.addForm_comm w w b a G)
    exact Derivable.or w a b G (G.addForm w (a.or b)) hw (NodeEqv.refl _) d_c2
  · obtain ⟨base₂, _, hnames2, hbase_eqv, heqv'⟩ :=
      split_addForm2_offPrincipal hwnG hw hw' hprinc heqv
    have dprem' : Derivable C mode h
        ((((base₂.addForm w' a).addForm w' b).addForm w φ).addForm w φ) := by
      refine dprem.nodeEqv ?_
      have h1 := (NodeEqv.addForm w' a hbase_eqv).trans
        ((NestedSequent.addForm_comm w w' φ a (base₂.addForm w φ)).trans
          (NodeEqv.addForm w φ (NestedSequent.addForm_comm w w' φ a base₂)))
      exact (NodeEqv.addForm w' b h1).trans
        ((NestedSequent.addForm_comm w w' φ b ((base₂.addForm w' a).addForm w φ)).trans
          (NodeEqv.addForm w φ (NestedSequent.addForm_comm w w' φ b (base₂.addForm w' a))))
    have ih := ih_ctr w φ dprem'
    have ih' := ih.nodeEqv
      ((NestedSequent.addForm_comm w' w b φ (base₂.addForm w' a)).trans
        (NodeEqv.addForm w' b (NestedSequent.addForm_comm w' w a φ base₂)))
    exact Derivable.or w' a b (base₂.addForm w φ) (G.addForm w φ)
      (by simp [hnames2, hw']) heqv' ih'

private theorem ctr_and_case [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ}
    (ih_ctr : ∀ {G' : NestedSequent Name Var Con Rel} (w' : Name) (φ' : Formula Var Con Rel 0),
      Derivable C mode h ((G'.addForm w' φ').addForm w' φ') →
      Derivable C mode h (G'.addForm w' φ'))
    {G base : NestedSequent Name Var Con Rel} {w w' : Name}
    {φ a b : Formula Var Con Rel 0}
    (hwnG : G.WellNamed) (hw : w ∈ G.names) (hw' : w' ∈ base.names)
    (heqv : NodeEqv ((G.addForm w φ).addForm w φ) (base.addForm w' (a.and b)))
    (d₁ : Derivable C mode h (base.addForm w' a))
    (d₂ : Derivable C mode h (base.addForm w' b)) :
    Derivable C mode (h + 1) (G.addForm w φ) := by
  classical
  by_cases hprinc : w' = w ∧ φ = a.and b
  · rcases hprinc with ⟨hw_eq, rfl⟩
    rw [hw_eq] at heqv d₁ d₂
    have hwn1 : (G.addForm w (a.and b)).WellNamed := by simp [hwnG]
    have hG_base : NodeEqv (G.addForm w (a.and b)) base :=
      NodeEqv.addForm_cancel w (a.and b) hwn1 heqv
    have heqv₁ : NodeEqv (base.addForm w a) ((G.addForm w a).addForm w (a.and b)) :=
      (NodeEqv.addForm w a hG_base.symm).trans (NestedSequent.addForm_comm w w (a.and b) a G)
    have heqv₂ : NodeEqv (base.addForm w b) ((G.addForm w b).addForm w (a.and b)) :=
      (NodeEqv.addForm w b hG_base.symm).trans (NestedSequent.addForm_comm w w (a.and b) b G)
    have hw_a : w ∈ (G.addForm w a).names := by
      simp only [NestedSequent.names_addForm]; exact hw
    have hw_b : w ∈ (G.addForm w b).names := by
      simp only [NestedSequent.names_addForm]; exact hw
    have d₁' := ih_ctr w a (lem_and_inver_left (base := G.addForm w a) hw_a heqv₁ d₁)
    have d₂' := ih_ctr w b (lem_and_inver_right (base := G.addForm w b) hw_b heqv₂ d₂)
    exact Derivable.and w a b G (G.addForm w (a.and b)) hw (NodeEqv.refl _) d₁' d₂'
  · obtain ⟨base₂, _, hnames2, hbase_eqv, heqv'⟩ :=
      split_addForm2_offPrincipal hwnG hw hw' hprinc heqv
    have d₁' : Derivable C mode h (((base₂.addForm w' a).addForm w φ).addForm w φ) := by
      refine d₁.nodeEqv ((NodeEqv.addForm w' a hbase_eqv).trans ?_)
      exact (NestedSequent.addForm_comm w w' φ a (base₂.addForm w φ)).trans
        (NodeEqv.addForm w φ (NestedSequent.addForm_comm w w' φ a base₂))
    have d₂' : Derivable C mode h (((base₂.addForm w' b).addForm w φ).addForm w φ) := by
      refine d₂.nodeEqv ((NodeEqv.addForm w' b hbase_eqv).trans ?_)
      exact (NestedSequent.addForm_comm w w' φ b (base₂.addForm w φ)).trans
        (NodeEqv.addForm w φ (NestedSequent.addForm_comm w w' φ b base₂))
    have ih₁ := (ih_ctr w φ d₁').nodeEqv (NestedSequent.addForm_comm w' w a φ base₂)
    have ih₂ := (ih_ctr w φ d₂').nodeEqv (NestedSequent.addForm_comm w' w b φ base₂)
    exact Derivable.and w' a b (base₂.addForm w φ) (G.addForm w φ)
      (by simp [hnames2, hw']) heqv' ih₁ ih₂

private theorem ctr_all_case [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ}
    (ih_ctr : ∀ {G' : NestedSequent Name Var Con Rel} (w' : Name) (φ' : Formula Var Con Rel 0),
      Derivable C mode h ((G'.addForm w' φ').addForm w' φ') →
      Derivable C mode h (G'.addForm w' φ'))
    {G base : NestedSequent Name Var Con Rel} {w w' : Name} {y : Var}
    {φ : Formula Var Con Rel 0} {ψ : Formula Var Con Rel 1}
    (hwnG : G.WellNamed) (hw : w ∈ G.names) (hw' : w' ∈ base.names)
    (heqv : NodeEqv ((G.addForm w φ).addForm w φ) (base.addForm w' ψ.all))
    (hy : y ∉ ((G.addForm w φ).addForm w φ).freeVars)
    (dprem : Derivable C mode h ((base.addTerm w' (.fvar y)).addForm w' (ψ.open0 (.fvar y)))) :
    Derivable C mode (h + 1) (G.addForm w φ) := by
  classical
  by_cases hprinc : w' = w ∧ φ = ψ.all
  · rcases hprinc with ⟨hw_eq, rfl⟩
    rw [hw_eq] at heqv dprem
    have hwn1 : (G.addForm w ψ.all).WellNamed := by simp [hwnG]
    have hG_base : NodeEqv (G.addForm w ψ.all) base :=
      NodeEqv.addForm_cancel w ψ.all hwn1 heqv
    let base' := (G.addTerm w (.fvar y)).addForm w (ψ.open0 (.fvar y))
    have heqv_inv : NodeEqv ((base.addTerm w (.fvar y)).addForm w (ψ.open0 (.fvar y)))
        (base'.addForm w ψ.all) := by
      have h1 := NodeEqv.addForm w (ψ.open0 (.fvar y)) (NodeEqv.addTerm w (.fvar y) hG_base.symm)
      rw [NestedSequent.addForm_addTerm_comm] at h1
      exact h1.trans (NestedSequent.addForm_comm w w ψ.all (ψ.open0 (.fvar y))
        (G.addTerm w (.fvar y)))
    let S := ((base.addTerm w (.fvar y)).addForm w (ψ.open0 (.fvar y))).freeVars ∪
      (G.freeVars ∪ ψ.freeVars ∪ {y})
    have hS : S.Finite :=
      ((base.addTerm w (.fvar y)).addForm w (ψ.open0 (.fvar y))).finite_freeVars.union
        ((G.finite_freeVars.union ψ.finite_freeVars).union (Set.finite_singleton y))
    obtain ⟨z, hz⟩ := exists_fresh_var hS
    simp only [S, Set.mem_union, Set.mem_singleton_iff, not_or] at hz
    have hz_open : z ∉ (ψ.open0 (.fvar y)).freeVars := fun hm ↦
      (Formula.freeVars_openAt_subset 0 (.fvar y) ψ hm).elim
        (fun h1 ↦ hz.2.1.2 (by simpa using h1)) (fun h2 ↦ hz.2.2 (by simpa using h2))
    have hw_b' : w ∈ base'.names := by
      simp only [base', NestedSequent.names_addForm, NestedSequent.names_addTerm]; exact hw
    have dinv := lem_all_inver (base := base') (w := w) (ψ := ψ) (y := z) hw_b' heqv_inv hz.1 dprem
    have dren := lem_ps_admiss z (.fvar y) dinv
    rw [NestedSequent.subst_addForm, NestedSequent.subst_addTerm,
      NestedSequent.subst_addForm, NestedSequent.subst_addTerm,
      G.subst_eq_self_of_notMem (.fvar y) hz.2.1.1,
      Term.subst_fvar_of_ne (Ne.symm hz.2.2),
      Formula.subst_eq_self_of_notMem (.fvar y) _ hz_open,
      Term.subst_fvar_self, Formula.subst_openAt,
      Formula.subst_eq_self_of_notMem (.fvar y) ψ hz.2.1.2,
      Term.subst_fvar_self] at dren
    rw [← NestedSequent.addForm_addTerm_comm, ← NestedSequent.addForm_addTerm_comm,
      ← NestedSequent.addForm_addTerm_comm] at dren
    have dtc := lem_tc_admiss w (.fvar y) dren
    rw [NestedSequent.addForm_addTerm_comm, NestedSequent.addForm_addTerm_comm] at dtc
    have dctr := ih_ctr w (ψ.open0 (.fvar y)) dtc
    have hy' : y ∉ (G.addForm w ψ.all).freeVars :=
      fun hm ↦ hy (freeVars_subset_addForm w ψ.all (G.addForm w ψ.all) hm)
    exact Derivable.all w y ψ G (G.addForm w ψ.all) hw (NodeEqv.refl _) hy' dctr
  · obtain ⟨base₂, _, hnames2, hbase_eqv, heqv'⟩ :=
      split_addForm2_offPrincipal hwnG hw hw' hprinc heqv
    have dprem' : Derivable C mode h
        ((((base₂.addTerm w' (.fvar y)).addForm w' (ψ.open0 (.fvar y))).addForm w φ).addForm
          w φ) := by
      refine dprem.nodeEqv ?_
      have h1 := NodeEqv.addTerm w' (.fvar y) hbase_eqv
      rw [NestedSequent.addForm_addTerm_comm, NestedSequent.addForm_addTerm_comm] at h1
      have h2 := NodeEqv.addForm w' (ψ.open0 (.fvar y)) h1
      exact h2.trans
        ((NestedSequent.addForm_comm w w' φ (ψ.open0 (.fvar y))
          ((base₂.addTerm w' (.fvar y)).addForm w φ)).trans
          (NodeEqv.addForm w φ (NestedSequent.addForm_comm w w' φ (ψ.open0 (.fvar y))
            (base₂.addTerm w' (.fvar y)))))
    have ih := ih_ctr w φ dprem'
    have ih' := ih.nodeEqv
      (NestedSequent.addForm_comm w' w (ψ.open0 (.fvar y)) φ (base₂.addTerm w' (.fvar y)))
    rw [← NestedSequent.addForm_addTerm_comm] at ih'
    have hy' : y ∉ (G.addForm w φ).freeVars :=
      fun hm ↦ hy (freeVars_subset_addForm w φ (G.addForm w φ) hm)
    exact Derivable.all w' y ψ (base₂.addForm w φ) (G.addForm w φ)
      (by simp [hnames2, hw']) heqv' hy' ih'

private theorem ctr_box_case [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ}
    (ih_ctr : ∀ {G' : NestedSequent Name Var Con Rel} (w' : Name) (φ' : Formula Var Con Rel 0),
      Derivable C mode h ((G'.addForm w' φ').addForm w' φ') →
      Derivable C mode h (G'.addForm w' φ'))
    (ih_ec : ∀ {G' : NestedSequent Name Var Con Rel} {w₀ u₁ u₂ : Name},
      (w₀, u₁) ∈ G'.edges → (w₀, u₂) ∈ G'.edges → u₁ ≠ u₂ →
      Derivable C mode h G' → Derivable C mode h (G'.mergeChild w₀ u₁ u₂))
    {G base : NestedSequent Name Var Con Rel} {w w' u₁ : Name}
    {φ χ : Formula Var Con Rel 0}
    (hwnG : G.WellNamed) (hw : w ∈ G.names) (hw' : w' ∈ base.names)
    (heqv : NodeEqv ((G.addForm w φ).addForm w φ) (base.addForm w' χ.box))
    (hu₁ : u₁ ∉ base.names)
    (dprem : Derivable C mode h (base.addChild w' (.node u₁ [] [χ] []))) :
    Derivable C mode (h + 1) (G.addForm w φ) := by
  classical
  by_cases hprinc : w' = w ∧ φ = χ.box
  · rcases hprinc with ⟨hw_eq, rfl⟩
    rw [hw_eq] at heqv dprem
    have hwn1 : (G.addForm w χ.box).WellNamed := by simp [hwnG]
    have hG_base : NodeEqv (G.addForm w χ.box) base :=
      NodeEqv.addForm_cancel w χ.box hwn1 heqv
    have hu₁G : u₁ ∉ G.names := fun hm ↦
      hu₁ (hG_base.names_perm.mem_iff.mp (by simpa using hm))
    have hw_not_u₁ :
        w ∉ (NestedSequent.node u₁ [] [χ] [] : NestedSequent Name Var Con Rel).names := by
      intro hm
      simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hm
      exact hu₁G (hm ▸ hw)
    let base_box := G.addChild w (.node u₁ [] [χ] [])
    have heqv_inv : NodeEqv (base.addChild w (.node u₁ [] [χ] []))
        (base_box.addForm w χ.box) := by
      have h1 := NodeEqv.addChild w hG_base.symm (.refl (.node u₁ [] [χ] []))
      rwa [← NestedSequent.addChild_addForm_comm hw_not_u₁] at h1
    obtain ⟨u₂, hu₂⟩ := exists_fresh_name (u₁ :: G.names)
    rw [List.mem_cons, not_or] at hu₂
    have hu₂_bb : u₂ ∉ base_box.names := by
      rw [NestedSequent.mem_names_addChild]
      rintro (hm | ⟨_, hm⟩)
      · exact hu₂.2 hm
      · simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hm
        exact hu₂.1 hm
    have hw_bb : w ∈ base_box.names :=
      (NestedSequent.mem_names_addChild w _ G).mpr (Or.inl hw)
    have dinv := lem_box_inver hw_bb heqv_inv hu₂_bb dprem
    have he₁ : (w, u₁) ∈ (base_box.addChild w (.node u₂ [] [χ] [])).edges := by
      rw [NestedSequent.edges_addChild hw_bb, NestedSequent.edges_addChild hw,
        NestedSequent.name_node, NestedSequent.name_node]
      exact Set.mem_insert_of_mem _ (Or.inl (Set.mem_insert _ _))
    have he₂ : (w, u₂) ∈ (base_box.addChild w (.node u₂ [] [χ] [])).edges := by
      rw [NestedSequent.edges_addChild hw_bb, NestedSequent.name_node]
      exact Set.mem_insert _ _
    have dec := ih_ec he₁ he₂ (Ne.symm hu₂.1) dinv
    have heqv_merge :=
      NestedSequent.nodeEqv_shiftChild_addChild_node (v := u₁) hu₂_bb hw_bb χ
    rw [← NestedSequent.mergeChild_def] at heqv_merge
    have dec' : Derivable C mode h ((G.addChild w (.node u₁ [] [χ] [])).addForm u₁ χ) :=
      dec.nodeEqv heqv_merge
    rw [addChild_addForm_singleton χ hw hu₁G] at dec'
    have dctr := ih_ctr u₁ χ dec'
    rw [← addChild_addForm_singleton χ hw hu₁G] at dctr
    exact Derivable.box w u₁ χ G (G.addForm w χ.box) hw (NodeEqv.refl _) hu₁G dctr
  · obtain ⟨base₂, _, hnames2, hbase_eqv, heqv'⟩ :=
      split_addForm2_offPrincipal hwnG hw hw' hprinc heqv
    have hw_b : w ∈ base.names := by
      simpa using heqv.names_perm.mem_iff.mp (by simp [hw])
    have hw_not_u₁ :
        w ∉ (NestedSequent.node u₁ [] [χ] [] : NestedSequent Name Var Con Rel).names := by
      intro hm
      simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hm
      exact hu₁ (hm ▸ hw_b)
    have dprem' : Derivable C mode h
        (((base₂.addChild w' (.node u₁ [] [χ] [])).addForm w φ).addForm w φ) := by
      refine dprem.nodeEqv ?_
      have h1 := NodeEqv.addChild w' hbase_eqv (.refl (.node u₁ [] [χ] []))
      rwa [← NestedSequent.addChild_addForm_comm hw_not_u₁,
        ← NestedSequent.addChild_addForm_comm hw_not_u₁] at h1
    have ih := ih_ctr w φ dprem'
    rw [NestedSequent.addChild_addForm_comm hw_not_u₁] at ih
    exact Derivable.box w' u₁ χ (base₂.addForm w φ) (G.addForm w φ)
      (by simp [hnames2, hw']) heqv' (by simp [hnames2, hu₁]) ih

private theorem ctr_step [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ}
    (ih_ctr : ∀ {G' : NestedSequent Name Var Con Rel} (w' : Name) (φ' : Formula Var Con Rel 0),
      Derivable C mode h ((G'.addForm w' φ').addForm w' φ') →
      Derivable C mode h (G'.addForm w' φ'))
    (ih_ec : ∀ {G' : NestedSequent Name Var Con Rel} {w₀ u₁ u₂ : Name},
      (w₀, u₁) ∈ G'.edges → (w₀, u₂) ∈ G'.edges → u₁ ≠ u₂ →
      Derivable C mode h G' → Derivable C mode h (G'.mergeChild w₀ u₁ u₂))
    {G : NestedSequent Name Var Con Rel} (w : Name) (φ : Formula Var Con Rel 0)
    (d : Derivable C mode (h + 1) ((G.addForm w φ).addForm w φ)) :
    Derivable C mode (h + 1) (G.addForm w φ) := by
  have hwn2 := d.wellNamed
  have hwnG : G.WellNamed := by simpa using hwn2
  by_cases hw : w ∈ G.names
  · cases d with
    | ax w' sg fs ψ hwn hv hψ hlit hneg => exact ctr_ax_case hwn hv hψ hlit hneg
    | or w' a b base _ hw' heqv dprem =>
      exact ctr_or_case ih_ctr hwnG hw hw' heqv dprem
    | and w' a b base _ hw' heqv d₁ d₂ =>
      exact ctr_and_case ih_ctr hwnG hw hw' heqv d₁ d₂
    | ex w' sg fs t ψ _ hv ht hex dprem =>
      obtain ⟨fs', hv', hsub⟩ := mem_vertices_of_mem_vertices_addForm2 hwnG hv
      have dprem' := dprem.nodeEqv
        ((NestedSequent.addForm_comm w w' φ (ψ.open0 t) (G.addForm w φ)).trans
          (NodeEqv.addForm w φ (NestedSequent.addForm_comm w w' φ (ψ.open0 t) G)))
      have ih := (ih_ctr w φ dprem').nodeEqv
        (NestedSequent.addForm_comm w' w (ψ.open0 t) φ G)
      exact Derivable.ex w' sg fs' t ψ (G.addForm w φ) hv' ht (hsub _ hex) ih
    | all w' y ψ base _ hw' heqv hy dprem =>
      exact ctr_all_case ih_ctr hwnG hw hw' heqv hy dprem
    | dia w' u sg fs ψ _ hv hdia hu hpath dprem =>
      obtain ⟨fs', hv', hsub⟩ := mem_vertices_of_mem_vertices_addForm2 hwnG hv
      rw [NestedSequent.addForm_def, NestedSequent.propPathLang_mapLocal] at hpath
      have dprem' := dprem.nodeEqv
        ((NestedSequent.addForm_comm w u φ ψ (G.addForm w φ)).trans
          (NodeEqv.addForm w φ (NestedSequent.addForm_comm w u φ ψ G)))
      have ih := (ih_ctr w φ dprem').nodeEqv (NestedSequent.addForm_comm u w ψ φ G)
      exact Derivable.dia w' u sg fs' ψ (G.addForm w φ) hv' (hsub _ hdia) (by simpa using hu)
        hpath ih
    | box w' u₁ χ base _ hw' heqv hu₁ dprem =>
      exact ctr_box_case ih_ctr ih_ec hwnG hw hw' heqv hu₁ dprem
    | nidref w' t _ hw' dprem =>
      have dprem' := dprem.nodeEqv
        ((NestedSequent.addForm_comm w w' φ _ (G.addForm w φ)).trans
          (NodeEqv.addForm w φ (NestedSequent.addForm_comm w w' φ _ G)))
      have ih := (ih_ctr w φ dprem').nodeEqv (NestedSequent.addForm_comm w' w _ φ G)
      exact Derivable.nidref w' t (G.addForm w φ) (by simpa using hw') ih
    | idrep w' sg fs t s N _ hv hneq hneg hN dprem =>
      obtain ⟨fs', hv', hsub⟩ := mem_vertices_of_mem_vertices_addForm2 hwnG hv
      have dprem' := dprem.nodeEqv
        ((NestedSequent.addForm_comm w w' φ (N.open0 s) (G.addForm w φ)).trans
          (NodeEqv.addForm w φ (NestedSequent.addForm_comm w w' φ (N.open0 s) G)))
      have ih := (ih_ctr w φ dprem').nodeEqv (NestedSequent.addForm_comm w' w (N.open0 s) φ G)
      exact Derivable.idrep w' sg fs' t s N (G.addForm w φ) hv' (hsub _ hneq) hneg
        (hsub _ hN) ih
    | drep w' sg fs t s _ hv ht hneq dprem =>
      obtain ⟨fs', hv', hsub⟩ := mem_vertices_of_mem_vertices_addForm2 hwnG hv
      rw [NestedSequent.addForm_addTerm_comm, NestedSequent.addForm_addTerm_comm] at dprem
      have ih := ih_ctr w φ dprem
      rw [← NestedSequent.addForm_addTerm_comm] at ih
      exact Derivable.drep w' sg fs' t s (G.addForm w φ) hv' ht (hsub _ hneq) ih
    | idrig w' u sg fs s t _ hv hneq hu hne dprem =>
      obtain ⟨fs', hv', hsub⟩ := mem_vertices_of_mem_vertices_addForm2 hwnG hv
      have dprem' := dprem.nodeEqv
        ((NestedSequent.addForm_comm w u φ _ (G.addForm w φ)).trans
          (NodeEqv.addForm w φ (NestedSequent.addForm_comm w u φ _ G)))
      have ih := (ih_ctr w φ dprem').nodeEqv (NestedSequent.addForm_comm u w _ φ G)
      exact Derivable.idrig w' u sg fs' s t (G.addForm w φ) hv' (hsub _ hneq)
        (by simpa using hu) hne ih
    | dp w' u sg fs t _ hdom hv ht hu hne hsc dprem =>
      obtain ⟨fs', hv', hsub⟩ := mem_vertices_of_mem_vertices_addForm2 hwnG hv
      rw [NestedSequent.addForm_def, dpSideCond_mapLocal] at hsc
      rw [NestedSequent.addForm_addTerm_comm, NestedSequent.addForm_addTerm_comm] at dprem
      have ih := ih_ctr w φ dprem
      rw [← NestedSequent.addForm_addTerm_comm] at ih
      exact Derivable.dp w' u sg fs' t (G.addForm w φ) hdom hv' ht (by simpa using hu)
        hne hsc ih
    | d w' u _ hser hw' hu dprem =>
      have huG : u ∉ G.names := by simpa using hu
      have hwu : w ≠ u := fun hEq ↦ huG (hEq ▸ hw)
      have hw_not_u :
          w ∉ (NestedSequent.node u [] [] [] : NestedSequent Name Var Con Rel).names := by
        simp [hwu]
      rw [← NestedSequent.addChild_addForm_comm hw_not_u,
        ← NestedSequent.addChild_addForm_comm hw_not_u] at dprem
      have ih := ih_ctr w φ dprem
      rw [NestedSequent.addChild_addForm_comm hw_not_u] at ih
      exact Derivable.d w' u (G.addForm w φ) hser (by simpa using hw') (by simpa using hu) ih
    | ne w' y _ hne hw' hy dprem =>
      rw [NestedSequent.addForm_addTerm_comm, NestedSequent.addForm_addTerm_comm] at dprem
      have ih := ih_ctr w φ dprem
      rw [← NestedSequent.addForm_addTerm_comm] at ih
      have hy' : y ∉ (G.addForm w φ).freeVars :=
        fun hm ↦ hy (freeVars_subset_addForm w φ (G.addForm w φ) hm)
      exact Derivable.ne w' y (G.addForm w φ) hne (by simpa using hw') hy' ih
    | cd w' t _ hcd hw' dprem =>
      rw [NestedSequent.addForm_addTerm_comm, NestedSequent.addForm_addTerm_comm] at dprem
      have ih := ih_ctr w φ dprem
      rw [← NestedSequent.addForm_addTerm_comm] at ih
      exact Derivable.cd w' t (G.addForm w φ) hcd (by simpa using hw') ih
  · rw [NestedSequent.addForm_def, NestedSequent.mapLocal_eq_self_of_notMem _ (by simp [hw])] at d
    exact d

private theorem ec_step [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ}
    (ih_ctr : ∀ {G' : NestedSequent Name Var Con Rel} (w' : Name) (φ' : Formula Var Con Rel 0),
      Derivable C mode h ((G'.addForm w' φ').addForm w' φ') →
      Derivable C mode h (G'.addForm w' φ'))
    (ih_ec : ∀ {G' : NestedSequent Name Var Con Rel} {w₀ u₁ u₂ : Name},
      (w₀, u₁) ∈ G'.edges → (w₀, u₂) ∈ G'.edges → u₁ ≠ u₂ →
      Derivable C mode h G' → Derivable C mode h (G'.mergeChild w₀ u₁ u₂))
    {G : NestedSequent Name Var Con Rel} {w u₁ u₂ : Name}
    (he₁ : (w, u₁) ∈ G.edges) (he₂ : (w, u₂) ∈ G.edges) (hne : u₁ ≠ u₂)
    (d : Derivable C mode (h + 1) G) :
    Derivable C mode (h + 1) (G.mergeChild w u₁ u₂) := by
  have hwnG := d.wellNamed
  cases d with
  | ax w' sg fs φ hwn hv hφ hlit hneg =>
    exact ec_ax_case hwn he₁ he₂ hne hv hφ hlit hneg
  | or w' φ ψ base _ hw' heqv dprem =>
    have hwn_b : base.WellNamed :=
      (base.wellNamed_addForm_iff w' _).mp (heqv.wellNamed_iff.mp hwnG)
    have he_b₁ : (w, u₁) ∈ base.edges := by simpa [heqv.edges_eq] using he₁
    have he_b₂ : (w, u₂) ∈ base.edges := by simpa [heqv.edges_eq] using he₂
    have heqv_m : NodeEqv (G.mergeChild w u₁ u₂)
        ((base.mergeChild w u₁ u₂).addForm (if w' = u₂ then u₁ else w') (φ.or ψ)) := by
      rw [NestedSequent.mergeChild_def]
      refine (NodeEqv.shiftChild w u₂ u₁ hwnG heqv).trans ?_
      rw [← NestedSequent.mergeChild_def]
      exact nodeEqv_addForm_mergeChild hwn_b he_b₁ he_b₂ hne (φ.or ψ)
    have ih := ih_ec (by simpa using he_b₁) (by simpa using he_b₂) hne dprem
    have ih' := ih.nodeEqv
      ((nodeEqv_addForm_mergeChild (by simp [hwn_b])
        (by simpa using he_b₁) (by simpa using he_b₂) hne ψ).trans
        (NodeEqv.addForm _ ψ (nodeEqv_addForm_mergeChild hwn_b he_b₁ he_b₂ hne φ)))
    exact Derivable.or (if w' = u₂ then u₁ else w') φ ψ (base.mergeChild w u₁ u₂)
      (G.mergeChild w u₁ u₂) (mem_names_mergeChild_map hwn_b he_b₁ he_b₂ hne hw') heqv_m ih'
  | and w' φ ψ base _ hw' heqv d₁ d₂ =>
    have hwn_b : base.WellNamed :=
      (base.wellNamed_addForm_iff w' _).mp (heqv.wellNamed_iff.mp hwnG)
    have he_b₁ : (w, u₁) ∈ base.edges := by simpa [heqv.edges_eq] using he₁
    have he_b₂ : (w, u₂) ∈ base.edges := by simpa [heqv.edges_eq] using he₂
    have heqv_m : NodeEqv (G.mergeChild w u₁ u₂)
        ((base.mergeChild w u₁ u₂).addForm (if w' = u₂ then u₁ else w') (φ.and ψ)) := by
      rw [NestedSequent.mergeChild_def]
      refine (NodeEqv.shiftChild w u₂ u₁ hwnG heqv).trans ?_
      rw [← NestedSequent.mergeChild_def]
      exact nodeEqv_addForm_mergeChild hwn_b he_b₁ he_b₂ hne (φ.and ψ)
    have ih₁ := (ih_ec (by simpa using he_b₁) (by simpa using he_b₂) hne d₁).nodeEqv
      (nodeEqv_addForm_mergeChild hwn_b he_b₁ he_b₂ hne φ)
    have ih₂ := (ih_ec (by simpa using he_b₁) (by simpa using he_b₂) hne d₂).nodeEqv
      (nodeEqv_addForm_mergeChild hwn_b he_b₁ he_b₂ hne ψ)
    exact Derivable.and (if w' = u₂ then u₁ else w') φ ψ (base.mergeChild w u₁ u₂)
      (G.mergeChild w u₁ u₂) (mem_names_mergeChild_map hwn_b he_b₁ he_b₂ hne hw') heqv_m
      ih₁ ih₂
  | ex w' sg fs t ψ _ hv ht hex dprem =>
    obtain ⟨sg', fs', hv', hsub_t, hsub_f⟩ := mem_vertices_mergeChild_map hwnG he₁ he₂ hne hv
    have ih := (ih_ec (by simpa using he₁) (by simpa using he₂) hne dprem).nodeEqv
      (nodeEqv_addForm_mergeChild hwnG he₁ he₂ hne (ψ.open0 t))
    exact Derivable.ex (if w' = u₂ then u₁ else w') sg' fs' t ψ (G.mergeChild w u₁ u₂)
      hv' (hsub_t t ht) (hsub_f _ hex) ih
  | all w' y ψ base _ hw' heqv hy dprem =>
    have hwn_b : base.WellNamed :=
      (base.wellNamed_addForm_iff w' _).mp (heqv.wellNamed_iff.mp hwnG)
    have he_b₁ : (w, u₁) ∈ base.edges := by simpa [heqv.edges_eq] using he₁
    have he_b₂ : (w, u₂) ∈ base.edges := by simpa [heqv.edges_eq] using he₂
    have heqv_m : NodeEqv (G.mergeChild w u₁ u₂)
        ((base.mergeChild w u₁ u₂).addForm (if w' = u₂ then u₁ else w') ψ.all) := by
      rw [NestedSequent.mergeChild_def]
      refine (NodeEqv.shiftChild w u₂ u₁ hwnG heqv).trans ?_
      rw [← NestedSequent.mergeChild_def]
      exact nodeEqv_addForm_mergeChild hwn_b he_b₁ he_b₂ hne ψ.all
    have ih := ih_ec (by simpa using he_b₁) (by simpa using he_b₂) hne dprem
    have ih' := ih.nodeEqv
      ((nodeEqv_addForm_mergeChild (by simp [hwn_b])
        (by simpa using he_b₁) (by simpa using he_b₂) hne (ψ.open0 (.fvar y))).trans
        (NodeEqv.addForm _ (ψ.open0 (.fvar y))
          (nodeEqv_addTerm_mergeChild hwn_b he_b₁ he_b₂ hne (.fvar y))))
    have hy' : y ∉ (G.mergeChild w u₁ u₂).freeVars := fun hm ↦ by
      rw [NestedSequent.mergeChild_def] at hm
      exact hy (G.freeVars_shiftChild_subset w u₂ u₁ hm)
    exact Derivable.all (if w' = u₂ then u₁ else w') y ψ (base.mergeChild w u₁ u₂)
      (G.mergeChild w u₁ u₂) (mem_names_mergeChild_map hwn_b he_b₁ he_b₂ hne hw') heqv_m hy' ih'
  | dia w' u sg fs φ _ hv hdia hu hpath dprem =>
    obtain ⟨sg', fs', hv', _, hsub_f⟩ := mem_vertices_mergeChild_map hwnG he₁ he₂ hne hv
    have ih := (ih_ec (by simpa using he₁) (by simpa using he₂) hne dprem).nodeEqv
      (nodeEqv_addForm_mergeChild hwnG he₁ he₂ hne φ)
    exact Derivable.dia (if w' = u₂ then u₁ else w') (if u = u₂ then u₁ else u) sg' fs' φ
      (G.mergeChild w u₁ u₂) hv' (hsub_f _ hdia) (mem_names_mergeChild_map hwnG he₁ he₂ hne hu)
      (propPathLang_mergeChild_of_edges hwnG he₁ he₂ hne hpath) ih
  | box w' u φ base _ hw' heqv hu dprem =>
    have hwn_b : base.WellNamed :=
      (base.wellNamed_addForm_iff w' _).mp (heqv.wellNamed_iff.mp hwnG)
    have he_b₁ : (w, u₁) ∈ base.edges := by simpa [heqv.edges_eq] using he₁
    have he_b₂ : (w, u₂) ∈ base.edges := by simpa [heqv.edges_eq] using he₂
    have heqv_m : NodeEqv (G.mergeChild w u₁ u₂)
        ((base.mergeChild w u₁ u₂).addForm (if w' = u₂ then u₁ else w') φ.box) := by
      rw [NestedSequent.mergeChild_def]
      refine (NodeEqv.shiftChild w u₂ u₁ hwnG heqv).trans ?_
      rw [← NestedSequent.mergeChild_def]
      exact nodeEqv_addForm_mergeChild hwn_b he_b₁ he_b₂ hne φ.box
    have he_c₁ : (w, u₁) ∈ (base.addChild w' (.node u [] [φ] [])).edges := by
      rw [NestedSequent.edges_addChild hw']
      exact Set.mem_insert_of_mem _ (Or.inl he_b₁)
    have he_c₂ : (w, u₂) ∈ (base.addChild w' (.node u [] [φ] [])).edges := by
      rw [NestedSequent.edges_addChild hw']
      exact Set.mem_insert_of_mem _ (Or.inl he_b₂)
    have hdisj : ∀ z ∈ (NestedSequent.node u [] [φ] [] : NestedSequent Name Var Con Rel).names,
        z ∉ base.names := fun z hz ↦ by
      simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hz
      exact hz ▸ hu
    have ih := (ih_ec he_c₁ he_c₂ hne dprem).nodeEqv
      (nodeEqv_addChild_mergeChild hwn_b he_b₁ he_b₂ hne (.node u [] [φ] []) hdisj)
    exact Derivable.box (if w' = u₂ then u₁ else w') u φ (base.mergeChild w u₁ u₂)
      (G.mergeChild w u₁ u₂) (mem_names_mergeChild_map hwn_b he_b₁ he_b₂ hne hw') heqv_m
      (notMem_names_mergeChild_of_notMem hwn_b he_b₁ he_b₂ hne hu) ih
  | nidref w' t _ hw' dprem =>
    have ih := (ih_ec (by simpa using he₁) (by simpa using he₂) hne dprem).nodeEqv
      (nodeEqv_addForm_mergeChild hwnG he₁ he₂ hne (.neq (.free t) (.free t)))
    exact Derivable.nidref (if w' = u₂ then u₁ else w') t (G.mergeChild w u₁ u₂)
      (mem_names_mergeChild_map hwnG he₁ he₂ hne hw') ih
  | idrep w' sg fs t s N _ hv hneq hneg hN dprem =>
    obtain ⟨sg', fs', hv', _, hsub_f⟩ := mem_vertices_mergeChild_map hwnG he₁ he₂ hne hv
    have ih := (ih_ec (by simpa using he₁) (by simpa using he₂) hne dprem).nodeEqv
      (nodeEqv_addForm_mergeChild hwnG he₁ he₂ hne (N.open0 s))
    exact Derivable.idrep (if w' = u₂ then u₁ else w') sg' fs' t s N (G.mergeChild w u₁ u₂)
      hv' (hsub_f _ hneq) hneg (hsub_f _ hN) ih
  | drep w' sg fs t s _ hv ht hneq dprem =>
    obtain ⟨sg', fs', hv', hsub_t, hsub_f⟩ := mem_vertices_mergeChild_map hwnG he₁ he₂ hne hv
    have ih := (ih_ec (by simpa using he₁) (by simpa using he₂) hne dprem).nodeEqv
      (nodeEqv_addTerm_mergeChild hwnG he₁ he₂ hne s)
    exact Derivable.drep (if w' = u₂ then u₁ else w') sg' fs' t s (G.mergeChild w u₁ u₂)
      hv' (hsub_t t ht) (hsub_f _ hneq) ih
  | idrig w' u sg fs s t _ hv hneq hu _ dprem =>
    obtain ⟨sg', fs', hv', _, hsub_f⟩ := mem_vertices_mergeChild_map hwnG he₁ he₂ hne hv
    have ih := (ih_ec (by simpa using he₁) (by simpa using he₂) hne dprem).nodeEqv
      (nodeEqv_addForm_mergeChild hwnG he₁ he₂ hne (.neq (.free s) (.free t)))
    by_cases hfeq : (if w' = u₂ then u₁ else w') = (if u = u₂ then u₁ else u)
    · rw [hfeq] at hv'
      exact Derivable.weaken_height (Nat.le_succ h)
        (ctr_of_mem_at_height ih_ctr (wellNamed_mergeChild hwnG he₁ he₂ hne) hv'
          (hsub_f _ hneq) ih)
    · exact Derivable.idrig (if w' = u₂ then u₁ else w') (if u = u₂ then u₁ else u) sg' fs'
        s t (G.mergeChild w u₁ u₂) hv' (hsub_f _ hneq)
        (mem_names_mergeChild_map hwnG he₁ he₂ hne hu) hfeq ih
  | dp w' u sg fs t _ hdom hv ht hu _ hsc dprem =>
    obtain ⟨sg', fs', hv', hsub_t, _⟩ := mem_vertices_mergeChild_map hwnG he₁ he₂ hne hv
    have ih := (ih_ec (by simpa using he₁) (by simpa using he₂) hne dprem).nodeEqv
      (nodeEqv_addTerm_mergeChild hwnG he₁ he₂ hne t)
    by_cases hfeq : (if w' = u₂ then u₁ else w') = (if u = u₂ then u₁ else u)
    · rw [hfeq] at hv'
      exact Derivable.weaken_height (Nat.le_succ h)
        (lem_tc_admiss_of_mem (wellNamed_mergeChild hwnG he₁ he₂ hne) hv' (hsub_t t ht) ih)
    · exact Derivable.dp (if w' = u₂ then u₁ else w') (if u = u₂ then u₁ else u) sg' fs' t
        (G.mergeChild w u₁ u₂) hdom hv' (hsub_t t ht)
        (mem_names_mergeChild_map hwnG he₁ he₂ hne hu) hfeq
        (dpSideCond_mergeChild_of_edges hwnG he₁ he₂ hne hsc) ih
  | d w' u _ hser hw' hu dprem =>
    have he_c₁ : (w, u₁) ∈ (G.addChild w' (.node u [] [] [])).edges := by
      rw [NestedSequent.edges_addChild hw']
      exact Set.mem_insert_of_mem _ (Or.inl he₁)
    have he_c₂ : (w, u₂) ∈ (G.addChild w' (.node u [] [] [])).edges := by
      rw [NestedSequent.edges_addChild hw']
      exact Set.mem_insert_of_mem _ (Or.inl he₂)
    have hdisj : ∀ z ∈ (NestedSequent.node u [] [] [] : NestedSequent Name Var Con Rel).names,
        z ∉ G.names := fun z hz ↦ by
      simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hz
      exact hz ▸ hu
    have ih := (ih_ec he_c₁ he_c₂ hne dprem).nodeEqv
      (nodeEqv_addChild_mergeChild hwnG he₁ he₂ hne (.node u [] [] []) hdisj)
    exact Derivable.d (if w' = u₂ then u₁ else w') u (G.mergeChild w u₁ u₂) hser
      (mem_names_mergeChild_map hwnG he₁ he₂ hne hw')
      (notMem_names_mergeChild_of_notMem hwnG he₁ he₂ hne hu) ih
  | ne w' y _ hne_C hw' hy dprem =>
    have ih := (ih_ec (by simpa using he₁) (by simpa using he₂) hne dprem).nodeEqv
      (nodeEqv_addTerm_mergeChild hwnG he₁ he₂ hne (.fvar y))
    have hy' : y ∉ (G.mergeChild w u₁ u₂).freeVars := fun hm ↦ by
      rw [NestedSequent.mergeChild_def] at hm
      exact hy (G.freeVars_shiftChild_subset w u₂ u₁ hm)
    exact Derivable.ne (if w' = u₂ then u₁ else w') y (G.mergeChild w u₁ u₂) hne_C
      (mem_names_mergeChild_map hwnG he₁ he₂ hne hw') hy' ih
  | cd w' t _ hcd hw' dprem =>
    have ih := (ih_ec (by simpa using he₁) (by simpa using he₂) hne dprem).nodeEqv
      (nodeEqv_addTerm_mergeChild hwnG he₁ he₂ hne t)
    exact Derivable.cd (if w' = u₂ then u₁ else w') t (G.mergeChild w u₁ u₂) hcd
      (mem_names_mergeChild_map hwnG he₁ he₂ hne hw') ih

private theorem ctr_and_ec_aux [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} :
    ∀ h : ℕ,
      (∀ {G : NestedSequent Name Var Con Rel} (w : Name) (φ : Formula Var Con Rel 0),
        Derivable C mode h ((G.addForm w φ).addForm w φ) →
        Derivable C mode h (G.addForm w φ)) ∧
      (∀ {G : NestedSequent Name Var Con Rel} {w u₁ u₂ : Name},
        (w, u₁) ∈ G.edges → (w, u₂) ∈ G.edges → u₁ ≠ u₂ →
        Derivable C mode h G → Derivable C mode h (G.mergeChild w u₁ u₂))
  | 0 => ⟨
      fun w φ d ↦ by
        cases d with
        | ax w' sg fs ψ hwn hv hψ hlit hneg => exact ctr_ax_case hwn hv hψ hlit hneg,
      fun he₁ he₂ hne d ↦ by
        cases d with
        | ax w' sg fs φ hwn hv hφ hlit hneg =>
          exact ec_ax_case hwn he₁ he₂ hne hv hφ hlit hneg⟩
  | h + 1 =>
    let ih := ctr_and_ec_aux h
    ⟨fun w φ d ↦ ctr_step ih.1 ih.2 w φ d, fun he₁ he₂ hne d ↦ ec_step ih.1 ih.2 he₁ he₂ hne d⟩

public section

/-- **Lemma (`lem:ec-admiss`, `ctr`)**: height-preserving admissibility of formula contraction
`ctr` in `NQ°.K(C)`. -/
theorem lem_ctr_admiss [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    (w : Name) (φ : Formula Var Con Rel 0)
    (d : Derivable C mode h ((G.addForm w φ).addForm w φ)) :
    Derivable C mode h (G.addForm w φ) :=
  (ctr_and_ec_aux h).1 w φ d

/-- Membership corollary for `lem_ctr_admiss`: if `φ` already belongs to component `w`, then
`G.addForm w φ` contracts to `G` at the same height. -/
theorem lem_ctr_admiss_of_mem [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    {w : Name} {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    {φ : Formula Var Con Rel 0}
    (hwn : G.WellNamed) (hv : (w, sg, fs) ∈ G.vertices) (hφ : φ ∈ fs)
    (d : Derivable C mode h (G.addForm w φ)) : Derivable C mode h G :=
  ctr_of_mem_at_height (fun w' φ' ↦ lem_ctr_admiss w' φ') hwn hv hφ d

/-- **Lemma (`lem:ec-admiss`, `ec`)**: height-preserving admissibility of external sibling
contraction `ec` in `NQ°.K(C)`. -/
theorem lem_ec_admiss [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    {w u₁ u₂ : Name} (he₁ : (w, u₁) ∈ G.edges) (he₂ : (w, u₂) ∈ G.edges) (hne : u₁ ≠ u₂)
    (d : Derivable C mode h G) : Derivable C mode h (G.mergeChild w u₁ u₂) :=
  (ctr_and_ec_aux h).2 he₁ he₂ hne d

/-- Explicit-child variant of `lem_ec_admiss` for two distinct direct children `H₁, H₂ ∈ cs₀`
of `w` found via `G.findNode? w`. -/
theorem lem_ec_admiss_child [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    {w u₁ u₂ : Name} {sg₀ : List (Term Var Con)} {fs₀ : List (Formula Var Con Rel 0)}
    {cs₀ : List (NestedSequent Name Var Con Rel)} {H₁ H₂ : NestedSequent Name Var Con Rel}
    (hfind : G.findNode? w = some (sg₀, fs₀, cs₀))
    (hH₁ : H₁ ∈ cs₀) (hH₂ : H₂ ∈ cs₀) (hHu₁ : H₁.name = u₁) (hHu₂ : H₂.name = u₂)
    (hne : u₁ ≠ u₂) (d : Derivable C mode h G) :
    Derivable C mode h (G.mergeChild w u₁ u₂) := by
  have hwn := d.wellNamed
  exact lem_ec_admiss
    ((G.mem_edges_iff_findNode? hwn).mpr ⟨sg₀, fs₀, cs₀, H₁, hfind, hH₁, hHu₁⟩)
    ((G.mem_edges_iff_findNode? hwn).mpr ⟨sg₀, fs₀, cs₀, H₂, hfind, hH₂, hHu₂⟩) hne d

end

end FormulaAndExternalContraction

end Papers.arxiv_2604_18403
