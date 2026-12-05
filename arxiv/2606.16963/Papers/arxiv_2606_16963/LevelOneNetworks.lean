module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Hellmuth, Anna Lindeberg, Vincent
   Moulton, "Encoding Phylogenetic Networks with Least Common Ancestor Constraints",
   arXiv:2606.16963 (v1), https://arxiv.org/abs/2606.16963v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16963.CanonicalDAG

/-!
# Level-1 Networks: Cluster Characterization, Normality, and the 2-LCA Property

This module formalizes the level-1 phylogenetic network results needed in
Marc Hellmuth, Anna Lindeberg, and Vincent Moulton, *Encoding Phylogenetic Networks with Least
Common Ancestor Constraints* (`arXiv:2606.16963v1`):

1. **Undirected connectivity and biconnected components**:
   `DAG.TreeEdge`, `DAG.UndirStep`, `DAG.UndirConn`, `DAG.Iso.isLevelOne_iff`,
   `DAG.exists_isMaximalIn`, `DAG.exists_root_anc`, `DAG.IsNetwork.exists_isLCA`,
   `DAG.exists_isBiconnectedComponent_superset`,
   `DAG.IsNetwork.unique_isMaximalIn_of_isBiconnectedComponent`, and
   `DAG.IsLevelOne.hasTwoLCAProperty`.
2. **Tree-child and normality for level-1 networks**:
   `DAG.IsLevelOne.isTreeChild_of_isPhylogenetic` and
   `DAG.isNormal_of_isPhylogenetic_isShortcutFree_isLevelOne`.
3. **Cluster-system properties of level-1 networks**:
   `DAG.IsNetwork.isClusterFamily_clusters`,
   `DAG.IsRegular.isNetwork_iff_leaves_mem_clusters`,
   `DAG.IsLevelOne.isClosedClusterFamily`, and
   `DAG.IsLevelOne.hasPropertyL`.

## Source correspondence

- `main_Encoding.tex` (`arXiv:2606.16963v1`):
  `\label{sec:prelim}`, `\label{prop:lvl1=>2-lca-prop}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16963
open Finset Relation

section LevelOneNetworks
variable {V : Type*}

namespace DAG

/-! ### 1. Tree Edges, Root Reachability, and Biconnected Components -/

/-- A tree-edge `(u, v)` in $G$ is a directed arc `(u, v) ∈ G.E` into a vertex $v$ of
in-degree $1$. -/
def TreeEdge (G : DAG V) (u v : V) : Prop :=
  (u, v) ∈ G.E ∧ G.indeg v = 1

/-- Definitional unfolding of `DAG.TreeEdge`. -/
lemma treeEdge_def (G : DAG V) (u v : V) :
    G.TreeEdge u v = ((u, v) ∈ G.E ∧ G.indeg v = 1) := rfl

theorem TreeEdge.mem_E {G : DAG V} {u v : V} (h : G.TreeEdge u v) : (u, v) ∈ G.E := h.1

theorem TreeEdge.indeg_eq_one {G : DAG V} {u v : V} (h : G.TreeEdge u v) : G.indeg v = 1 := h.2

/-- If `(u, v)` is a tree-edge of $G$, then $u$ is the unique parent of $v$ in $G$. -/
theorem TreeEdge.parent_eq {G : DAG V} {u v p : V} (h : G.TreeEdge u v) (hp : (p, v) ∈ G.E) :
    p = u := by
  rcases card_eq_one.mp h.2 with ⟨a, ha⟩
  have hu : u ∈ ({a} : Finset V) := ha ▸ mem_inNeighbors.mpr h.1
  have hp' : p ∈ ({a} : Finset V) := ha ▸ mem_inNeighbors.mpr hp
  rw [mem_singleton.mp hp', mem_singleton.mp hu]

/-- Single undirected step inside an induced subgraph $G[B]$. -/
def UndirStep (G : DAG V) (B : Finset V) (a b : V) : Prop :=
  a ∈ B ∧ b ∈ B ∧ ((a, b) ∈ G.E ∨ (b, a) ∈ G.E)

/-- Definitional unfolding of `DAG.UndirStep`. -/
lemma undirStep_def (G : DAG V) (B : Finset V) (a b : V) :
    G.UndirStep B a b = (a ∈ B ∧ b ∈ B ∧ ((a, b) ∈ G.E ∨ (b, a) ∈ G.E)) := rfl

/-- Undirected reachability inside an induced subgraph $G[B]$. -/
def UndirConn (G : DAG V) (B : Finset V) (u v : V) : Prop :=
  ReflTransGen (G.UndirStep B) u v

/-- Definitional unfolding of `DAG.UndirConn`. -/
lemma undirConn_def (G : DAG V) (B : Finset V) (u v : V) :
    G.UndirConn B u v = ReflTransGen (G.UndirStep B) u v := rfl

theorem UndirConn.refl {G : DAG V} {B : Finset V} (u : V) : G.UndirConn B u u :=
  ReflTransGen.refl

theorem UndirConn.trans {G : DAG V} {B : Finset V} {u v w : V}
    (h1 : G.UndirConn B u v) (h2 : G.UndirConn B v w) : G.UndirConn B u w :=
  ReflTransGen.trans h1 h2

theorem UndirConn.symm {G : DAG V} {B : Finset V} {u v : V}
    (h : G.UndirConn B u v) : G.UndirConn B v u := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih =>
    rcases hbc with ⟨hb, hc, he | he⟩
    · exact ReflTransGen.head ⟨hc, hb, Or.inr he⟩ ih
    · exact ReflTransGen.head ⟨hc, hb, Or.inl he⟩ ih

theorem UndirConn.mono {G : DAG V} {B₁ B₂ : Finset V} (hB : B₁ ⊆ B₂) {u v : V}
    (h : G.UndirConn B₁ u v) : G.UndirConn B₂ u v := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨hB hbc.1, hB hbc.2.1, hbc.2.2⟩

theorem UndirConn.of_edge_left {G : DAG V} {B : Finset V} {a b : V}
    (ha : a ∈ B) (hb : b ∈ B) (he : (a, b) ∈ G.E) : G.UndirConn B a b :=
  ReflTransGen.single ⟨ha, hb, Or.inl he⟩

theorem UndirConn.fst_mem {G : DAG V} {B : Finset V} {u v : V}
    (h : G.UndirConn B u v) (hv : v ∈ B) : u ∈ B := by
  rcases ReflTransGen.cases_head h with rfl | ⟨_, hstep, _⟩
  · exact hv
  · exact hstep.1

private lemma isHybrid_iff_of_equiv {W : Type*} {G : DAG V} {H : DAG W} (φ : G.V ≃ H.V)
    (hadj : ∀ u v : G.V, (u.1, v.1) ∈ G.E ↔ ((φ u).1, (φ v).1) ∈ H.E) (v : G.V) :
    G.IsHybrid v.1 ↔ H.IsHybrid (φ v).1 := by
  rw [isHybrid_iff, isHybrid_iff, and_iff_right v.2, and_iff_right (φ v).2,
    indeg_eq_of_equiv φ hadj v]

private def mapSetOfEquiv {W : Type*} [DecidableEq V] [DecidableEq W]
    {A : DAG V} {B : DAG W} (φ : A.V ≃ B.V) (S : Finset V) : Finset W :=
  (A.V.attach.filter (fun z ↦ z.1 ∈ S)).image (fun z ↦ (φ z).1)

private lemma mem_mapSetOfEquiv {W : Type*} [DecidableEq V] [DecidableEq W]
    {A : DAG V} {B : DAG W} {φ : A.V ≃ B.V} {S : Finset V} {w : W} :
    w ∈ mapSetOfEquiv φ S ↔ ∃ z : A.V, z.1 ∈ S ∧ (φ z).1 = w := by
  simp [mapSetOfEquiv]

private lemma undirConn_of_equiv {W : Type*} [DecidableEq V] [DecidableEq W]
    {G : DAG V} {H : DAG W} (φ : G.V ≃ H.V)
    (hadj : ∀ u v : G.V, (u.1, v.1) ∈ G.E ↔ ((φ u).1, (φ v).1) ∈ H.E)
    {B : Finset V} (hBV : B ⊆ G.V) {u v : G.V}
    (h : G.UndirConn B u.1 v.1) :
    H.UndirConn (mapSetOfEquiv φ B) (φ u).1 (φ v).1 := by
  have hlift : ∀ a b : V, ReflTransGen (G.UndirStep B) a b →
      ∀ (ha : a ∈ G.V) (hb : b ∈ G.V),
        H.UndirConn (mapSetOfEquiv φ B) (φ ⟨a, ha⟩).1 (φ ⟨b, hb⟩).1 := by
    intro a b hab
    induction hab with
    | refl => intro _ _; exact UndirConn.refl _
    | @tail c d _ hcd ih =>
      intro ha hd
      rcases hcd with ⟨hcB, hdB, hcde⟩
      have hcV : c ∈ G.V := hBV hcB
      have step : H.UndirStep (mapSetOfEquiv φ B) (φ ⟨c, hcV⟩).1 (φ ⟨d, hd⟩).1 := by
        refine ⟨mem_mapSetOfEquiv.mpr ⟨⟨c, hcV⟩, hcB, rfl⟩,
          mem_mapSetOfEquiv.mpr ⟨⟨d, hd⟩, hdB, rfl⟩, ?_⟩
        rcases hcde with hce | hde
        · exact Or.inl ((hadj ⟨c, hcV⟩ ⟨d, hd⟩).mp hce)
        · exact Or.inr ((hadj ⟨d, hd⟩ ⟨c, hcV⟩).mp hde)
      exact (ih ha hcV).tail step
  exact hlift u.1 v.1 h u.2 v.2

private lemma isUndirectedConnected_mapSetOfEquiv {W : Type*} [DecidableEq V] [DecidableEq W]
    {A : DAG V} {B : DAG W} (φ : A.V ≃ B.V)
    (hadj : ∀ u v : A.V, (u.1, v.1) ∈ A.E ↔ ((φ u).1, (φ v).1) ∈ B.E)
    {S : Finset V} (hS : A.IsUndirectedConnected S) :
    B.IsUndirectedConnected (mapSetOfEquiv φ S) := by
  rcases hS with ⟨hSV, ⟨s₀, hs₀⟩, hconn⟩
  refine ⟨fun w hw ↦ ?_,
    ⟨(φ ⟨s₀, hSV hs₀⟩).1, mem_mapSetOfEquiv.mpr ⟨⟨s₀, hSV hs₀⟩, hs₀, rfl⟩⟩,
    fun u hu v hv ↦ ?_⟩
  · rcases mem_mapSetOfEquiv.mp hw with ⟨z, _, rfl⟩
    exact (φ z).2
  · rcases mem_mapSetOfEquiv.mp hu with ⟨zu, hzu, rfl⟩
    rcases mem_mapSetOfEquiv.mp hv with ⟨zv, hzv, rfl⟩
    exact undirConn_of_equiv φ hadj hSV (hconn zu.1 hzu zv.1 hzv)

private lemma isBiconnectedSet_mapSetOfEquiv {W : Type*} [DecidableEq V] [DecidableEq W]
    {A : DAG V} {B : DAG W} (φ : A.V ≃ B.V)
    (hadj : ∀ u v : A.V, (u.1, v.1) ∈ A.E ↔ ((φ u).1, (φ v).1) ∈ B.E)
    {S : Finset V} (hS : A.IsBiconnectedSet S) :
    B.IsBiconnectedSet (mapSetOfEquiv φ S) := by
  rcases hS with ⟨hconn, herase⟩
  refine ⟨isUndirectedConnected_mapSetOfEquiv φ hadj hconn, fun z hz hne ↦ ?_⟩
  rcases mem_mapSetOfEquiv.mp hz with ⟨u, huS, huz⟩
  have hfwd_er : mapSetOfEquiv φ (S.erase u.1) = (mapSetOfEquiv φ S).erase z := by
    ext a
    simp only [mem_erase, mem_mapSetOfEquiv]
    constructor
    · rintro ⟨w, ⟨hwu, hwS⟩, rfl⟩
      refine ⟨fun hEq ↦ hwu ?_, w, hwS, rfl⟩
      exact congrArg Subtype.val (φ.injective (Subtype.ext (hEq.trans huz.symm)))
    · rintro ⟨haz, w, hwS, rfl⟩
      refine ⟨w, ⟨fun hwu ↦ haz ?_, hwS⟩, rfl⟩
      exact (congrArg (fun x : A.V ↦ (φ x).1) (Subtype.ext hwu)).trans huz
  have hne_u : (S.erase u.1).Nonempty := by
    rcases hne with ⟨a, ha⟩
    rw [← hfwd_er] at ha
    rcases mem_mapSetOfEquiv.mp ha with ⟨w, hw, _⟩
    exact ⟨w.1, hw⟩
  rw [← hfwd_er]
  exact isUndirectedConnected_mapSetOfEquiv φ hadj (herase u.1 huS hne_u)

/-- Symmetry of `DAG.GraphIso`. -/
theorem GraphIso.symm {W : Type*} {G : DAG V} {H : DAG W} (h : G.GraphIso H) : H.GraphIso G := by
  rcases h with ⟨φ, hadj⟩
  refine ⟨φ.symm, fun x y ↦ ?_⟩
  have h1 := hadj (φ.symm x) (φ.symm y)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
  exact h1.symm

/-- Graph isomorphism preserves `IsNetwork`. -/
theorem GraphIso.isNetwork_iff {W : Type*} {G : DAG V} {H : DAG W} (h : G.GraphIso H) :
    G.IsNetwork ↔ H.IsNetwork := by
  rcases h with ⟨φ, hadj⟩
  have hcard : G.roots.card = H.roots.card := by
    refine Finset.card_bij
      (fun u hu ↦ (φ ⟨u, G.roots_subset_V hu⟩).1)
      (fun u hu ↦ ?_)
      (fun u₁ hu₁ u₂ hu₂ hEq ↦ congrArg Subtype.val (φ.injective (Subtype.ext hEq)))
      (fun w hw ↦ ?_)
    · rw [mem_roots, isRoot_def] at hu ⊢
      refine ⟨(φ ⟨u, hu.1⟩).2, ?_⟩
      rw [← indeg_eq_of_equiv φ hadj ⟨u, hu.1⟩]
      exact hu.2
    · rw [mem_roots, isRoot_def] at hw
      let u₀ := φ.symm ⟨w, hw.1⟩
      have hu₀ : u₀.1 ∈ G.roots := by
        rw [mem_roots, isRoot_def]
        refine ⟨u₀.2, ?_⟩
        rw [indeg_eq_of_equiv φ hadj u₀, Equiv.apply_symm_apply]
        exact hw.2
      exact ⟨u₀.1, hu₀, congrArg Subtype.val (Equiv.apply_symm_apply φ ⟨w, hw.1⟩)⟩
  rw [isNetwork_def, isNetwork_def, hcard]

private lemma GraphIso.isTree_imp {W : Type*} {A : DAG V} {B : DAG W}
    (hAB : A.GraphIso B) (hT : A.IsTree) : B.IsTree := by
  rcases hT with ⟨hnet, hnh⟩
  refine ⟨hAB.isNetwork_iff.mp hnet, ?_⟩
  rcases hAB with ⟨φ, hadj⟩
  intro w hwV ⟨_, hin⟩
  let u := φ.symm ⟨w, hwV⟩
  have huin : 2 ≤ A.indeg u.1 := by
    rw [indeg_eq_of_equiv φ hadj u, Equiv.apply_symm_apply]
    exact hin
  exact hnh u.1 u.2 ⟨u.2, huin⟩

/-- Graph isomorphism preserves `IsTree`. -/
theorem GraphIso.isTree_iff {W : Type*} {G : DAG V} {H : DAG W} (h : G.GraphIso H) :
    G.IsTree ↔ H.IsTree :=
  ⟨h.isTree_imp, h.symm.isTree_imp⟩

/-- `LeafMapIso` preserves `IsTree`. -/
theorem LeafMapIso.isTree_iff {W : Type*} {G : DAG V} {H : DAG W} {ι : V → W}
    (h : G.LeafMapIso H ι) : G.IsTree ↔ H.IsTree :=
  h.graphIso.isTree_iff

private lemma GraphIso.isLevelOne_imp {W : Type*} [DecidableEq V] [DecidableEq W]
    {A : DAG V} {B : DAG W} (hAB : A.GraphIso B) (hA : A.IsLevelOne) : B.IsLevelOne := by
  rcases hA with ⟨hnet, hL1⟩
  refine ⟨hAB.isNetwork_iff.mp hnet, ?_⟩
  rcases hAB with ⟨φ, hadj⟩
  have hadj' : ∀ x y : B.V, (x.1, y.1) ∈ B.E ↔ ((φ.symm x).1, (φ.symm y).1) ∈ A.E :=
    fun x y ↦ by
      have := hadj (φ.symm x) (φ.symm y)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      exact this.symm
  have hfwd_bwd : ∀ {S : Finset V}, S ⊆ A.V →
      mapSetOfEquiv φ.symm (mapSetOfEquiv φ S) = S := fun {S} hSV ↦ by
    ext z
    simp only [mem_mapSetOfEquiv]
    constructor
    · rintro ⟨w, ⟨y, hyS, hyw⟩, rfl⟩
      have hyw' : φ y = w := Subtype.ext hyw
      simpa [← hyw'] using hyS
    · intro hzS
      exact ⟨φ ⟨z, hSV hzS⟩, ⟨⟨z, hSV hzS⟩, hzS, rfl⟩, by simp⟩
  intro S hS r hr h₁ hh₁ h₂ hh₂ hHyb₁ hHyb₂
  have hSV : S ⊆ B.V := hS.1.1.1
  have hComp : A.IsBiconnectedComponent (mapSetOfEquiv φ.symm S) := by
    refine ⟨isBiconnectedSet_mapSetOfEquiv φ.symm hadj' hS.1, fun C' hC' hsub ↦ ?_⟩
    have hS_sub : S ⊆ mapSetOfEquiv φ C' := fun z hz ↦ by
      have hz_bwd : (φ.symm ⟨z, hSV hz⟩).1 ∈ mapSetOfEquiv φ.symm S :=
        mem_mapSetOfEquiv.mpr ⟨⟨z, hSV hz⟩, hz, rfl⟩
      exact mem_mapSetOfEquiv.mpr ⟨φ.symm ⟨z, hSV hz⟩, hsub hz_bwd, by simp⟩
    have hEq := congrArg (mapSetOfEquiv φ.symm)
      (hS.2 (mapSetOfEquiv φ C') (isBiconnectedSet_mapSetOfEquiv φ hadj hC') hS_sub)
    rwa [hfwd_bwd hC'.1.1] at hEq
  have hrV : r ∈ B.V := hSV hr.1
  let r₀ := φ.symm ⟨r, hrV⟩
  have hr_max : A.IsMaximalIn (mapSetOfEquiv φ.symm S) r₀.1 := by
    refine ⟨mem_mapSetOfEquiv.mpr ⟨⟨r, hrV⟩, hr.1, rfl⟩, fun u hu hur ↦ ?_⟩
    rcases mem_mapSetOfEquiv.mp hu with ⟨z, hzS, rfl⟩
    have hanc : B.Anc r z.1 := by
      have := (anc_iff_of_equiv φ hadj r₀ (φ.symm z)).mp hur
      simpa [r₀] using this
    have hzr : z = ⟨r, hrV⟩ := Subtype.ext (hr.2 z.1 hzS hanc)
    rw [hzr]
  have h1_mem : h₁ ∈ S := (mem_erase.mp hh₁).2
  have h2_mem : h₂ ∈ S := (mem_erase.mp hh₂).2
  let x₁ : B.V := ⟨h₁, hSV h1_mem⟩
  let x₂ : B.V := ⟨h₂, hSV h2_mem⟩
  have h1_er : (φ.symm x₁).1 ∈ (mapSetOfEquiv φ.symm S).erase r₀.1 := by
    rw [mem_erase]
    refine ⟨fun hEq ↦ (mem_erase.mp hh₁).1 ?_, mem_mapSetOfEquiv.mpr ⟨x₁, h1_mem, rfl⟩⟩
    exact congrArg Subtype.val (φ.symm.injective (Subtype.ext hEq))
  have h2_er : (φ.symm x₂).1 ∈ (mapSetOfEquiv φ.symm S).erase r₀.1 := by
    rw [mem_erase]
    refine ⟨fun hEq ↦ (mem_erase.mp hh₂).1 ?_, mem_mapSetOfEquiv.mpr ⟨x₂, h2_mem, rfl⟩⟩
    exact congrArg Subtype.val (φ.symm.injective (Subtype.ext hEq))
  have hHyb₁' : A.IsHybrid (φ.symm x₁).1 := (isHybrid_iff_of_equiv φ.symm hadj' x₁).mp hHyb₁
  have hHyb₂' : A.IsHybrid (φ.symm x₂).1 := (isHybrid_iff_of_equiv φ.symm hadj' x₂).mp hHyb₂
  have heq := hL1 (mapSetOfEquiv φ.symm S) hComp r₀.1 hr_max _ h1_er _ h2_er hHyb₁' hHyb₂'
  exact congrArg Subtype.val (φ.symm.injective (Subtype.ext heq))

/-- Graph isomorphism preserves `IsLevelOne`. -/
theorem GraphIso.isLevelOne_iff {W : Type*} [DecidableEq V] [DecidableEq W]
    {G : DAG V} {H : DAG W} (h : G.GraphIso H) :
    G.IsLevelOne ↔ H.IsLevelOne :=
  ⟨h.isLevelOne_imp, h.symm.isLevelOne_imp⟩

/-- `LeafMapIso` preserves `IsLevelOne`. -/
theorem LeafMapIso.isLevelOne_iff {W : Type*} [DecidableEq V] [DecidableEq W]
    {G : DAG V} {H : DAG W} {ι : V → W} (h : G.LeafMapIso H ι) :
    G.IsLevelOne ↔ H.IsLevelOne :=
  h.graphIso.isLevelOne_iff

/-- Leaf-fixing isomorphism preserves `IsLevelOne`. -/
theorem Iso.isLevelOne_iff [DecidableEq V] {G H : DAG V} (h : G.Iso H) :
    G.IsLevelOne ↔ H.IsLevelOne :=
  h.graphIso.isLevelOne_iff

/-- Every non-empty vertex subset $S \subseteq V(G)$ in a finite DAG has a $\preceq_G$-maximal
element. -/
theorem exists_isMaximalIn (G : DAG V) {S : Finset V} (hS : S ⊆ G.V) (hne : S.Nonempty) :
    ∃ r, G.IsMaximalIn S r := by
  classical
  obtain ⟨r, hrS, hmin⟩ :=
    S.exists_minimalFor (fun u ↦ (G.V.filter (fun w ↦ G.Anc u w)).card) hne
  refine ⟨r, hrS, fun u huS hru ↦ ?_⟩
  by_contra hne'
  have hssub : G.V.filter (fun w ↦ G.Anc u w) ⊂ G.V.filter (fun w ↦ G.Anc r w) := by
    rw [ssubset_iff_subset_ne]
    refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
    · rcases mem_filter.mp hw with ⟨hwV, huw⟩
      exact mem_filter.mpr ⟨hwV, G.anc_trans hru huw⟩
    · have hr_in : r ∈ G.V.filter (fun w ↦ G.Anc u w) :=
        heq ▸ mem_filter.mpr ⟨hS hrS, G.anc_refl (hS hrS)⟩
      exact hne' (G.anc_antisymm (mem_filter.mp hr_in).2 hru)
  exact Nat.not_lt.mpr (hmin huS (card_lt_card hssub).le) (card_lt_card hssub)

/-- Every vertex $v \in V(G)$ in a finite DAG is a descendant of some root
$r \in \mathrm{roots}(G)$. -/
theorem exists_root_anc (G : DAG V) {v : V} (hv : v ∈ G.V) :
    ∃ r ∈ G.roots, G.Anc v r := by
  classical
  obtain ⟨r, hr, hmax⟩ := G.exists_isMaximalIn (filter_subset (fun u ↦ G.Anc v u) G.V)
    ⟨v, mem_filter.mpr ⟨hv, G.anc_refl hv⟩⟩
  rcases mem_filter.mp hr with ⟨hrV, hvr⟩
  refine ⟨r, mem_roots.mpr (isRoot_iff.mpr ⟨hrV, fun u hur ↦ ?_⟩), hvr⟩
  have huF : u ∈ G.V.filter (fun w ↦ G.Anc v w) :=
    mem_filter.mpr ⟨G.fst_mem_V hur, G.anc_trans hvr (G.anc_of_mem_E hur)⟩
  exact (G.strictAnc_of_mem_E hur).2 (hmax u huF (G.anc_of_mem_E hur)).symm

/-- In a network $G$, there is a unique root `ρ` that is an ancestor of every vertex in $G$. -/
theorem IsNetwork.exists_root_forall_anc {G : DAG V} (hN : G.IsNetwork) :
    ∃ ρ, G.roots = {ρ} ∧ ∀ v ∈ G.V, G.Anc v ρ := by
  rcases card_eq_one.mp hN with ⟨ρ, hρ⟩
  refine ⟨ρ, hρ, fun v hv ↦ ?_⟩
  rcases G.exists_root_anc hv with ⟨r, hr, hvr⟩
  rw [hρ, mem_singleton] at hr
  exact hr ▸ hvr

/-- In a network $G$, every pair of vertices $x, y \in V(G)$ has a least common ancestor. -/
theorem IsNetwork.exists_isLCA {G : DAG V} (hN : G.IsNetwork)
    {x y : V} (hx : x ∈ G.V) (hy : y ∈ G.V) :
    ∃ u, G.IsLCA x y u := by
  rcases hN.exists_root_forall_anc with ⟨ρ, _, hanc⟩
  rcases G.exists_isSetLCA_anc (isSetCommonAnc_pairSet_iff.mpr ⟨hanc x hx, hanc y hy⟩) with
    ⟨u, hu, _⟩
  exact ⟨u, isSetLCA_pairSet_iff.mp hu⟩

/-- Every biconnected set $C$ in a finite DAG $G$ is contained in an inclusion-maximal biconnected
component $B$ of $G$. -/
theorem exists_isBiconnectedComponent_superset [DecidableEq V] {G : DAG V} {C : Finset V}
    (hC : G.IsBiconnectedSet C) :
    ∃ B, G.IsBiconnectedComponent B ∧ C ⊆ B := by
  classical
  have hCF : C ∈ G.V.powerset.filter (fun B ↦ G.IsBiconnectedSet B ∧ C ⊆ B) :=
    mem_filter.mpr ⟨mem_powerset.mpr hC.1.1, hC, Subset.rfl⟩
  obtain ⟨B, hBF, hmax⟩ :=
    (G.V.powerset.filter (fun B ↦ G.IsBiconnectedSet B ∧ C ⊆ B)).exists_maximal ⟨C, hCF⟩
  rcases mem_filter.mp hBF with ⟨_, hB, hCB⟩
  refine ⟨B, ⟨hB, fun B' hB' hBB' ↦ ?_⟩, hCB⟩
  have hB'F : B' ∈ G.V.powerset.filter (fun D ↦ G.IsBiconnectedSet D ∧ C ⊆ D) :=
    mem_filter.mpr ⟨mem_powerset.mpr hB'.1.1, hB', hCB.trans hBB'⟩
  exact Subset.antisymm (hmax hB'F hBB') hBB'

/-! ### 2. 2-LCA Property of Level-1 Networks -/

private structure DirectedPathFinset [DecidableEq V] (G : DAG V) (a b : V) where
  P : Finset V
  sub : P ⊆ G.V
  mem_left : a ∈ P
  mem_right : b ∈ P
  anc_bounds : ∀ w ∈ P, G.Anc b w ∧ G.Anc w a
  conn_all : ∀ w ∈ P, G.UndirConn P w a ∧ G.UndirConn P w b
  conn_erase : ∀ z, ∀ w ∈ P.erase z,
    (a ∈ P.erase z ∧ G.UndirConn (P.erase z) w a) ∨
    (b ∈ P.erase z ∧ G.UndirConn (P.erase z) w b)

private lemma DirectedPathFinset.conn_of_notMem [DecidableEq V] {G : DAG V} {a b : V}
    (path : DirectedPathFinset G a b) {z : V} (hz : z ∉ path.P) {w : V} (hw : w ∈ path.P) :
    G.UndirConn (path.P.erase z) w a ∧ G.UndirConn (path.P.erase z) w b := by
  rw [erase_eq_of_notMem hz]
  exact path.conn_all w hw

private lemma DirectedPathFinset.endpoints_conn_erase [DecidableEq V] {G : DAG V} {a b : V}
    (path : DirectedPathFinset G a b) {S : Finset V} {z : V}
    (hS : path.P.erase z ⊆ S) (hz : z ∉ path.P) :
    a ∈ S ∧ b ∈ S ∧ G.UndirConn S a b :=
  ⟨hS (mem_erase.mpr ⟨fun h ↦ hz (h ▸ path.mem_left), path.mem_left⟩),
   hS (mem_erase.mpr ⟨fun h ↦ hz (h ▸ path.mem_right), path.mem_right⟩),
   ((path.conn_of_notMem hz path.mem_left).2).mono hS⟩

private lemma nonempty_directedPathFinset_of_anc [DecidableEq V] (G : DAG V) {a b : V}
    (h : G.Anc b a) :
    Nonempty (DirectedPathFinset G a b) := by
  rcases h with ⟨hbV, haV, hpath⟩
  clear hbV
  induction hpath with
  | refl =>
    refine ⟨{
      P := {a}
      sub := singleton_subset_iff.mpr haV
      mem_left := mem_singleton_self a
      mem_right := mem_singleton_self a
      anc_bounds := fun w hw ↦ by
        rw [mem_singleton.mp hw]; exact ⟨G.anc_refl haV, G.anc_refl haV⟩
      conn_all := fun w hw ↦ by
        rw [mem_singleton.mp hw]; exact ⟨UndirConn.refl a, UndirConn.refl a⟩
      conn_erase := fun z w hw ↦ by
        have hwa : w = a := mem_singleton.mp (mem_of_mem_erase hw)
        subst hwa; exact Or.inl ⟨hw, UndirConn.refl w⟩ }⟩
  | @tail c d _ hcd ih =>
    rcases ih with ⟨path⟩
    have hdV : d ∈ G.V := G.snd_mem_V hcd
    have hdc : G.Anc d c := G.anc_of_mem_E hcd
    have hd_not_P : d ∉ path.P := fun hdP ↦
      (G.strictAnc_of_mem_E hcd).2 (G.anc_antisymm hdc (path.anc_bounds d hdP).1)
    have hsubP : path.P ⊆ insert d path.P := subset_insert d path.P
    have hcd_all : G.UndirConn (insert d path.P) c d :=
      UndirConn.of_edge_left (hsubP path.mem_right) (mem_insert_self d path.P) hcd
    have hca_all : G.UndirConn (insert d path.P) c a :=
      ((path.conn_all c path.mem_right).1).mono hsubP
    refine ⟨{
      P := insert d path.P
      sub := insert_subset_iff.mpr ⟨hdV, path.sub⟩
      mem_left := mem_insert_of_mem path.mem_left
      mem_right := mem_insert_self d path.P
      anc_bounds := fun w hw ↦ by
        rcases mem_insert.mp hw with rfl | hwP
        · exact ⟨G.anc_refl hdV, G.anc_trans hdc (path.anc_bounds c path.mem_right).2⟩
        · exact ⟨G.anc_trans hdc (path.anc_bounds w hwP).1, (path.anc_bounds w hwP).2⟩
      conn_all := fun w hw ↦ by
        rcases mem_insert.mp hw with rfl | hwP
        · exact ⟨hcd_all.symm.trans hca_all, UndirConn.refl w⟩
        · rcases path.conn_all w hwP with ⟨hwa, hwc⟩
          exact ⟨hwa.mono hsubP, (hwc.mono hsubP).trans hcd_all⟩
      conn_erase := fun z w hw ↦ by
        have hsub_er : path.P.erase z ⊆ (insert d path.P).erase z := erase_subset_erase z hsubP
        rcases mem_erase.mp hw with ⟨hwz, hw_ins⟩
        rcases mem_insert.mp hw_ins with rfl | hwP
        · exact Or.inr ⟨hw, UndirConn.refl w⟩
        · by_cases hzd : z = d
          · have hzP : z ∉ path.P := hzd ▸ hd_not_P
            have ha_er : a ∈ (insert d path.P).erase z :=
              hsub_er (mem_erase.mpr ⟨fun haz ↦ hzP (haz ▸ path.mem_left), path.mem_left⟩)
            exact Or.inl ⟨ha_er, ((path.conn_of_notMem hzP hwP).1).mono hsub_er⟩
          · have hd_er : d ∈ (insert d path.P).erase z :=
              mem_erase.mpr ⟨Ne.symm hzd, mem_insert_self d path.P⟩
            rcases path.conn_erase z w (mem_erase.mpr ⟨hwz, hwP⟩) with
              ⟨ha_er, hwa⟩ | ⟨hc_er, hwc⟩
            · exact Or.inl ⟨hsub_er ha_er, hwa.mono hsub_er⟩
            · exact Or.inr ⟨hd_er, (hwc.mono hsub_er).trans
                (UndirConn.of_edge_left (hsub_er hc_er) hd_er hcd)⟩ }⟩

private lemma isBiconnectedSet_fourCycle [DecidableEq V] {G : DAG V}
    {u₁ u₂ h₁ h₂ : V}
    (P₁ : DirectedPathFinset G u₁ h₁) (P₂ : DirectedPathFinset G u₂ h₁)
    (Q₁ : DirectedPathFinset G u₁ h₂) (Q₂ : DirectedPathFinset G u₂ h₂)
    (hP₁P₂ : P₁.P ∩ P₂.P ⊆ {h₁}) (hQ₁Q₂ : Q₁.P ∩ Q₂.P ⊆ {h₂})
    (hP₁Q₁ : P₁.P ∩ Q₁.P ⊆ {u₁}) (hP₂Q₂ : P₂.P ∩ Q₂.P ⊆ {u₂})
    (hP₁Q₂ : Disjoint P₁.P Q₂.P) (hP₂Q₁ : Disjoint P₂.P Q₁.P) :
    G.IsBiconnectedSet ((P₁.P ∪ P₂.P) ∪ (Q₁.P ∪ Q₂.P)) := by
  let C := (P₁.P ∪ P₂.P) ∪ (Q₁.P ∪ Q₂.P)
  have hP₁C : P₁.P ⊆ C := subset_union_left.trans subset_union_left
  have hP₂C : P₂.P ⊆ C := subset_union_right.trans subset_union_left
  have hQ₁C : Q₁.P ⊆ C := subset_union_left.trans subset_union_right
  have hQ₂C : Q₂.P ⊆ C := subset_union_right.trans subset_union_right
  have hC_sub : C ⊆ G.V :=
    union_subset (union_subset P₁.sub P₂.sub) (union_subset Q₁.sub Q₂.sub)
  have hC_ne : C.Nonempty := ⟨u₁, hP₁C P₁.mem_left⟩
  have hEraseConn : ∀ z : V, ∀ w ∈ C.erase z, ∀ w' ∈ C.erase z,
      G.UndirConn (C.erase z) w w' := by
    intro z
    let S := C.erase z
    have hP₁S : P₁.P.erase z ⊆ S := erase_subset_erase z hP₁C
    have hP₂S : P₂.P.erase z ⊆ S := erase_subset_erase z hP₂C
    have hQ₁S : Q₁.P.erase z ⊆ S := erase_subset_erase z hQ₁C
    have hQ₂S : Q₂.P.erase z ⊆ S := erase_subset_erase z hQ₂C
    have hCornerOf : ∀ w ∈ S,
        (u₁ ∈ S ∧ G.UndirConn S w u₁) ∨ (h₁ ∈ S ∧ G.UndirConn S w h₁) ∨
        (u₂ ∈ S ∧ G.UndirConn S w u₂) ∨ (h₂ ∈ S ∧ G.UndirConn S w h₂) := by
      intro w hw
      rcases mem_erase.mp hw with ⟨hwz, hwC⟩
      rcases mem_union.mp hwC with hwP | hwQ
      · rcases mem_union.mp hwP with hwP₁ | hwP₂
        · rcases P₁.conn_erase z w (mem_erase.mpr ⟨hwz, hwP₁⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hP₁S h1, h2.mono hP₁S⟩
          · exact Or.inr (Or.inl ⟨hP₁S h1, h2.mono hP₁S⟩)
        · rcases P₂.conn_erase z w (mem_erase.mpr ⟨hwz, hwP₂⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr (Or.inl ⟨hP₂S h1, h2.mono hP₂S⟩))
          · exact Or.inr (Or.inl ⟨hP₂S h1, h2.mono hP₂S⟩)
      · rcases mem_union.mp hwQ with hwQ₁ | hwQ₂
        · rcases Q₁.conn_erase z w (mem_erase.mpr ⟨hwz, hwQ₁⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hQ₁S h1, h2.mono hQ₁S⟩
          · exact Or.inr (Or.inr (Or.inr ⟨hQ₁S h1, h2.mono hQ₁S⟩))
        · rcases Q₂.conn_erase z w (mem_erase.mpr ⟨hwz, hwQ₂⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr (Or.inl ⟨hQ₂S h1, h2.mono hQ₂S⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hQ₂S h1, h2.mono hQ₂S⟩))
    have hNotP₁ := P₁.endpoints_conn_erase hP₁S
    have hNotP₂ := P₂.endpoints_conn_erase hP₂S
    have hNotQ₁ := Q₁.endpoints_conn_erase hQ₁S
    have hNotQ₂ := Q₂.endpoints_conn_erase hQ₂S
    have hDisj1 : z ∉ P₁.P ∨ z ∉ Q₂.P :=
      if hz : z ∈ P₁.P then Or.inr (disjoint_left.mp hP₁Q₂ hz) else Or.inl hz
    have hDisj2 : z ∉ P₂.P ∨ z ∉ Q₁.P :=
      if hz : z ∈ P₂.P then Or.inr (disjoint_left.mp hP₂Q₁ hz) else Or.inl hz
    have hHub : ∃ r₀ ∈ S,
        (u₁ ∈ S → G.UndirConn S u₁ r₀) ∧ (h₁ ∈ S → G.UndirConn S h₁ r₀) ∧
        (u₂ ∈ S → G.UndirConn S u₂ r₀) ∧ (h₂ ∈ S → G.UndirConn S h₂ r₀) := by
      rcases hDisj1 with hzP₁ | hzQ₂ <;> rcases hDisj2 with hzP₂ | hzQ₁
      · rcases hNotP₁ hzP₁ with ⟨_, hh₁S, hu₁h₁⟩
        rcases hNotP₂ hzP₂ with ⟨_, _, hu₂h₁⟩
        refine ⟨h₁, hh₁S, fun _ ↦ hu₁h₁, fun _ ↦ UndirConn.refl h₁, fun _ ↦ hu₂h₁,
          fun hh₂S ↦ ?_⟩
        by_cases hzQ₁ : z ∈ Q₁.P
        · have hzQ₂ : z ∉ Q₂.P := fun hz2 ↦
            (mem_erase.mp hh₂S).1.symm (mem_singleton.mp (hQ₁Q₂ (mem_inter.mpr ⟨hzQ₁, hz2⟩)))
          exact (hNotQ₂ hzQ₂).2.2.symm.trans hu₂h₁
        · exact (hNotQ₁ hzQ₁).2.2.symm.trans hu₁h₁
      · rcases hNotP₁ hzP₁ with ⟨hu₁S, _, hu₁h₁⟩
        rcases hNotQ₁ hzQ₁ with ⟨_, _, hu₁h₂⟩
        refine ⟨u₁, hu₁S, fun _ ↦ UndirConn.refl u₁, fun _ ↦ hu₁h₁.symm, fun hu₂S ↦ ?_,
          fun _ ↦ hu₁h₂.symm⟩
        by_cases hzP₂ : z ∈ P₂.P
        · have hzQ₂ : z ∉ Q₂.P := fun hz2 ↦
            (mem_erase.mp hu₂S).1.symm (mem_singleton.mp (hP₂Q₂ (mem_inter.mpr ⟨hzP₂, hz2⟩)))
          exact (hNotQ₂ hzQ₂).2.2.trans hu₁h₂.symm
        · exact (hNotP₂ hzP₂).2.2.trans hu₁h₁.symm
      · rcases hNotQ₂ hzQ₂ with ⟨hu₂S, _, hu₂h₂⟩
        rcases hNotP₂ hzP₂ with ⟨_, _, hu₂h₁⟩
        refine ⟨u₂, hu₂S, fun hu₁S ↦ ?_, fun _ ↦ hu₂h₁.symm, fun _ ↦ UndirConn.refl u₂,
          fun _ ↦ hu₂h₂.symm⟩
        by_cases hzP₁ : z ∈ P₁.P
        · have hzQ₁ : z ∉ Q₁.P := fun hz1 ↦
            (mem_erase.mp hu₁S).1.symm (mem_singleton.mp (hP₁Q₁ (mem_inter.mpr ⟨hzP₁, hz1⟩)))
          exact (hNotQ₁ hzQ₁).2.2.trans hu₂h₂.symm
        · exact (hNotP₁ hzP₁).2.2.trans hu₂h₁.symm
      · rcases hNotQ₂ hzQ₂ with ⟨_, hh₂S, hu₂h₂⟩
        rcases hNotQ₁ hzQ₁ with ⟨_, _, hu₁h₂⟩
        refine ⟨h₂, hh₂S, fun _ ↦ hu₁h₂, fun hh₁S ↦ ?_, fun _ ↦ hu₂h₂,
          fun _ ↦ UndirConn.refl h₂⟩
        by_cases hzP₁ : z ∈ P₁.P
        · have hzP₂ : z ∉ P₂.P := fun hz2 ↦
            (mem_erase.mp hh₁S).1.symm (mem_singleton.mp (hP₁P₂ (mem_inter.mpr ⟨hzP₁, hz2⟩)))
          exact (hNotP₂ hzP₂).2.2.symm.trans hu₂h₂
        · exact (hNotP₁ hzP₁).2.2.symm.trans hu₁h₂
    rcases hHub with ⟨r₀, _, h1, h2, h3, h4⟩
    have hToHub : ∀ w ∈ S, G.UndirConn S w r₀ := fun w hw ↦ by
      rcases hCornerOf w hw with ⟨hc, hwc⟩ | ⟨hc, hwc⟩ | ⟨hc, hwc⟩ | ⟨hc, hwc⟩
      · exact hwc.trans (h1 hc)
      · exact hwc.trans (h2 hc)
      · exact hwc.trans (h3 hc)
      · exact hwc.trans (h4 hc)
    exact fun w hw w' hw' ↦ (hToHub w hw).trans (hToHub w' hw').symm
  have hToU₁ : ∀ w ∈ C, G.UndirConn C w u₁ := by
    have hh₁u₁ : G.UndirConn C h₁ u₁ := ((P₁.conn_all h₁ P₁.mem_right).1).mono hP₁C
    have hu₂h₁ : G.UndirConn C u₂ h₁ := ((P₂.conn_all u₂ P₂.mem_left).2).mono hP₂C
    intro w hw
    rcases mem_union.mp hw with hwP | hwQ
    · rcases mem_union.mp hwP with hwP₁ | hwP₂
      · exact ((P₁.conn_all w hwP₁).1).mono hP₁C
      · exact (((P₂.conn_all w hwP₂).2).mono hP₂C).trans hh₁u₁
    · rcases mem_union.mp hwQ with hwQ₁ | hwQ₂
      · exact ((Q₁.conn_all w hwQ₁).1).mono hQ₁C
      · exact (((Q₂.conn_all w hwQ₂).1).mono hQ₂C).trans (hu₂h₁.trans hh₁u₁)
  refine ⟨⟨hC_sub, hC_ne, fun u hu v hv ↦ (hToU₁ u hu).trans (hToU₁ v hv).symm⟩,
    fun z _ hne ↦ ⟨(erase_subset z C).trans hC_sub, hne, hEraseConn z⟩⟩

private lemma exists_inNeighbor_anc_of_strictAnc {G : DAG V} {h u : V}
    (hhu : G.StrictAnc h u) :
    ∃ p ∈ G.inNeighbors h, G.Anc p u := by
  rcases strictAnc_iff_transGen.mp hhu with ⟨_, huV, htr⟩
  clear hhu
  induction htr with
  | @single b h_ub => exact ⟨u, mem_inNeighbors.mpr h_ub, G.anc_refl huV⟩
  | @tail b c h_ub h_bc _ =>
    exact ⟨b, mem_inNeighbors.mpr h_bc, G.fst_mem_V h_bc, huV, h_ub.to_reflTransGen⟩

private lemma isHybrid_of_maximal_common_desc {G : DAG V} {u₁ u₂ h : V}
    (hV : h ∈ G.V) (hu₁ : G.StrictAnc h u₁) (hu₂ : G.StrictAnc h u₂)
    (hmax : ∀ w, G.Anc w u₁ → G.Anc w u₂ → G.Anc h w → w = h) :
    G.IsHybrid h := by
  classical
  rcases exists_inNeighbor_anc_of_strictAnc hu₁ with ⟨p₁, hp₁_in, hp₁u₁⟩
  rcases exists_inNeighbor_anc_of_strictAnc hu₂ with ⟨p₂, hp₂_in, hp₂u₂⟩
  have hp₁h : (p₁, h) ∈ G.E := mem_inNeighbors.mp hp₁_in
  have hp₁p₂ : p₁ ≠ p₂ := by
    rintro rfl
    exact G.not_mem_E_self h (hmax p₁ hp₁u₁ hp₂u₂ (G.anc_of_mem_E hp₁h) ▸ hp₁h)
  have hsub : ({p₁, p₂} : Finset V) ⊆ G.inNeighbors h := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz'
    · exact hp₁_in
    · exact mem_singleton.mp hz' ▸ hp₂_in
  exact ⟨hV, (card_pair hp₁p₂).symm.le.trans (card_le_card hsub)⟩

/-- Every level-1 network has the 2-lca-property. -/
theorem IsLevelOne.hasTwoLCAProperty [DecidableEq V] {N : DAG V} (hL1 : N.IsLevelOne) :
    N.HasTwoLCAProperty := by
  classical
  intro x hx y hy
  have hxV : x ∈ N.V := N.leaves_subset_V hx
  have hyV : y ∈ N.V := N.leaves_subset_V hy
  rcases hL1.1.exists_isLCA hxV hyV with ⟨u₁, hu₁⟩
  refine ⟨u₁, hu₁, fun u₂ hu₂ ↦ ?_⟩
  by_contra hne_u
  have hu₁_not_anc_u₂ : ¬ N.Anc u₁ u₂ := fun h ↦ Ne.symm hne_u (hu₂.2 u₁ hu₁.1 h)
  have hu₂_not_anc_u₁ : ¬ N.Anc u₂ u₁ := fun h ↦ hne_u (hu₁.2 u₂ hu₂.1 h)
  let Sx := N.V.filter (fun w ↦ N.Anc x w ∧ N.Anc w u₁ ∧ N.Anc w u₂)
  have hSx_ne : Sx.Nonempty := ⟨x, mem_filter.mpr ⟨hxV, N.anc_refl hxV, hu₁.1.1, hu₂.1.1⟩⟩
  obtain ⟨h₁, hh₁_max⟩ := N.exists_isMaximalIn (filter_subset _ _) hSx_ne
  rcases mem_filter.mp hh₁_max.1 with ⟨hh₁V, hxh₁, hh₁u₁, hh₁u₂⟩
  have hmax₁ : ∀ w, N.Anc w u₁ → N.Anc w u₂ → N.Anc h₁ w → w = h₁ := fun w hwu₁ hwu₂ hh₁w ↦
    hh₁_max.2 w (mem_filter.mpr ⟨hwu₁.1, N.anc_trans hxh₁ hh₁w, hwu₁, hwu₂⟩) hh₁w
  have hstr₁₁ : N.StrictAnc h₁ u₁ := ⟨hh₁u₁, fun h ↦ hu₁_not_anc_u₂ (h ▸ hh₁u₂)⟩
  have hstr₁₂ : N.StrictAnc h₁ u₂ := ⟨hh₁u₂, fun h ↦ hu₂_not_anc_u₁ (h ▸ hh₁u₁)⟩
  have hhyb₁ : N.IsHybrid h₁ := isHybrid_of_maximal_common_desc hh₁V hstr₁₁ hstr₁₂ hmax₁
  let Sy := N.V.filter (fun w ↦ N.Anc y w ∧ N.Anc w u₁ ∧ N.Anc w u₂)
  have hSy_ne : Sy.Nonempty := ⟨y, mem_filter.mpr ⟨hyV, N.anc_refl hyV, hu₁.1.2, hu₂.1.2⟩⟩
  obtain ⟨h₂, hh₂_max⟩ := N.exists_isMaximalIn (filter_subset _ _) hSy_ne
  rcases mem_filter.mp hh₂_max.1 with ⟨hh₂V, hyh₂, hh₂u₁, hh₂u₂⟩
  have hmax₂ : ∀ w, N.Anc w u₁ → N.Anc w u₂ → N.Anc h₂ w → w = h₂ := fun w hwu₁ hwu₂ hh₂w ↦
    hh₂_max.2 w (mem_filter.mpr ⟨hwu₁.1, N.anc_trans hyh₂ hh₂w, hwu₁, hwu₂⟩) hh₂w
  have hstr₂₁ : N.StrictAnc h₂ u₁ := ⟨hh₂u₁, fun h ↦ hu₁_not_anc_u₂ (h ▸ hh₂u₂)⟩
  have hstr₂₂ : N.StrictAnc h₂ u₂ := ⟨hh₂u₂, fun h ↦ hu₂_not_anc_u₁ (h ▸ hh₂u₁)⟩
  have hhyb₂ : N.IsHybrid h₂ := isHybrid_of_maximal_common_desc hh₂V hstr₂₁ hstr₂₂ hmax₂
  rcases nonempty_directedPathFinset_of_anc N hh₁u₁ with ⟨P₁⟩
  rcases nonempty_directedPathFinset_of_anc N hh₁u₂ with ⟨P₂⟩
  rcases nonempty_directedPathFinset_of_anc N hh₂u₁ with ⟨Q₁⟩
  rcases nonempty_directedPathFinset_of_anc N hh₂u₂ with ⟨Q₂⟩
  have hCA_of : ∀ w, N.Anc h₁ w → N.Anc h₂ w → N.IsCommonAnc x y w :=
    fun w hw1 hw2 ↦ ⟨N.anc_trans hxh₁ hw1, N.anc_trans hyh₂ hw2⟩
  have hP₁P₂ : P₁.P ∩ P₂.P ⊆ {h₁} := fun w hw ↦
    let ⟨hw1, hw2⟩ := mem_inter.mp hw
    mem_singleton.mpr
      (hmax₁ w (P₁.anc_bounds w hw1).2 (P₂.anc_bounds w hw2).2 (P₁.anc_bounds w hw1).1)
  have hQ₁Q₂ : Q₁.P ∩ Q₂.P ⊆ {h₂} := fun w hw ↦
    let ⟨hw1, hw2⟩ := mem_inter.mp hw
    mem_singleton.mpr
      (hmax₂ w (Q₁.anc_bounds w hw1).2 (Q₂.anc_bounds w hw2).2 (Q₁.anc_bounds w hw1).1)
  have hP₁Q₁ : P₁.P ∩ Q₁.P ⊆ {u₁} := fun w hw ↦
    let ⟨hw1, hw2⟩ := mem_inter.mp hw
    mem_singleton.mpr
      (hu₁.2 w (hCA_of w (P₁.anc_bounds w hw1).1 (Q₁.anc_bounds w hw2).1) (P₁.anc_bounds w hw1).2)
  have hP₂Q₂ : P₂.P ∩ Q₂.P ⊆ {u₂} := fun w hw ↦
    let ⟨hw1, hw2⟩ := mem_inter.mp hw
    mem_singleton.mpr
      (hu₂.2 w (hCA_of w (P₂.anc_bounds w hw1).1 (Q₂.anc_bounds w hw2).1) (P₂.anc_bounds w hw1).2)
  have hP₁Q₂ : Disjoint P₁.P Q₂.P := disjoint_left.mpr fun w hw1 hw2 ↦
    let hCA := hCA_of w (P₁.anc_bounds w hw1).1 (Q₂.anc_bounds w hw2).1
    hne_u ((hu₂.2 w hCA (Q₂.anc_bounds w hw2).2).symm.trans (hu₁.2 w hCA (P₁.anc_bounds w hw1).2))
  have hP₂Q₁ : Disjoint P₂.P Q₁.P := disjoint_left.mpr fun w hw1 hw2 ↦
    let hCA := hCA_of w (P₂.anc_bounds w hw1).1 (Q₁.anc_bounds w hw2).1
    hne_u ((hu₂.2 w hCA (P₂.anc_bounds w hw1).2).symm.trans (hu₁.2 w hCA (Q₁.anc_bounds w hw2).2))
  have hh₁h₂ : h₁ ≠ h₂ := fun heq ↦
    hstr₁₁.2 (mem_singleton.mp (hP₁Q₁ (mem_inter.mpr ⟨P₁.mem_right, heq.symm ▸ Q₁.mem_right⟩)))
  obtain ⟨B, hB, hCB⟩ := exists_isBiconnectedComponent_superset
    (isBiconnectedSet_fourCycle P₁ P₂ Q₁ Q₂ hP₁P₂ hQ₁Q₂ hP₁Q₁ hP₂Q₂ hP₁Q₂ hP₂Q₁)
  obtain ⟨r, hr⟩ := N.exists_isMaximalIn hB.1.1.1 hB.1.1.2.1
  have hu₁B : u₁ ∈ B := hCB (subset_union_left (subset_union_left P₁.mem_left))
  have hh₁B : h₁ ∈ B := hCB (subset_union_left (subset_union_left P₁.mem_right))
  have hh₂B : h₂ ∈ B := hCB (subset_union_right (subset_union_left Q₁.mem_right))
  have hh₁r : h₁ ≠ r := by rintro rfl; exact hstr₁₁.2 (hr.2 u₁ hu₁B hstr₁₁.1).symm
  have hh₂r : h₂ ≠ r := by rintro rfl; exact hstr₂₁.2 (hr.2 u₁ hu₁B hstr₂₁.1).symm
  exact hh₁h₂ (hL1.2 B hB r hr h₁ (mem_erase.mpr ⟨hh₁r, hh₁B⟩)
    h₂ (mem_erase.mpr ⟨hh₂r, hh₂B⟩) hhyb₁ hhyb₂)

/-! ### 3. Tree-Child and Normality of Level-1 Networks -/

private inductive IsPathSet [DecidableEq V] (G : DAG V) : V → V → Finset V → Prop
  | refl {a : V} (ha : a ∈ G.V) : G.IsPathSet a a {a}
  | cons {a b c : V} {P : Finset V} (hab : (a, b) ∈ G.E) (hP : G.IsPathSet b c P) :
      G.IsPathSet a c (insert a P)

private lemma IsPathSet.props [DecidableEq V] {G : DAG V} {a c : V} {P : Finset V}
    (hP : G.IsPathSet a c P) :
    P ⊆ G.V ∧ a ∈ P ∧ c ∈ P ∧
      (∀ x ∈ P, G.Anc c x ∧ G.Anc x a ∧ G.UndirConn P a x ∧ G.UndirConn P c x) := by
  induction hP with
  | @refl a ha =>
    refine ⟨singleton_subset_iff.mpr ha, mem_singleton_self a, mem_singleton_self a, fun x hx ↦ ?_⟩
    rw [mem_singleton.mp hx]
    exact ⟨G.anc_refl ha, G.anc_refl ha, UndirConn.refl a, UndirConn.refl a⟩
  | @cons a b c P hab _ ih =>
    rcases ih with ⟨hPV, hbP, hcP, hall⟩
    have haV : a ∈ G.V := G.fst_mem_V hab
    have hab_anc : G.Anc b a := G.anc_of_mem_E hab
    have hab_step : G.UndirConn (insert a P) a b :=
      UndirConn.of_edge_left (mem_insert_self a P) (mem_insert_of_mem hbP) hab
    have hcb_step : G.UndirConn (insert a P) c b :=
      (hall b hbP).2.2.2.mono (subset_insert a P)
    refine ⟨insert_subset_iff.mpr ⟨haV, hPV⟩, mem_insert_self a P, mem_insert_of_mem hcP,
      fun x hx ↦ ?_⟩
    rcases mem_insert.mp hx with rfl | hxP
    · exact ⟨G.anc_trans (hall b hbP).1 hab_anc, G.anc_refl haV, ReflTransGen.refl,
        hcb_step.trans hab_step.symm⟩
    · rcases hall x hxP with ⟨hcx, hxb, hbx_u, hcx_u⟩
      exact ⟨hcx, G.anc_trans hxb hab_anc,
        hab_step.trans (hbx_u.mono (subset_insert a P)), hcx_u.mono (subset_insert a P)⟩

private lemma IsPathSet.snoc [DecidableEq V] {G : DAG V} {a b c : V} {P : Finset V}
    (hP : G.IsPathSet a b P) (hbc : (b, c) ∈ G.E) :
    G.IsPathSet a c (insert c P) := by
  induction hP with
  | refl _ =>
    rw [pair_comm]
    exact IsPathSet.cons hbc (IsPathSet.refl (G.snd_mem_V hbc))
  | @cons x _ _ P' hab _ ih =>
    rw [insert_comm c x]
    exact IsPathSet.cons hab (ih hbc)

private lemma IsPathSet.trans [DecidableEq V] {G : DAG V} {a b c : V} {P Q : Finset V}
    (hP : G.IsPathSet a b P) (hQ : G.IsPathSet b c Q) :
    G.IsPathSet a c (P ∪ Q) := by
  induction hP with
  | @refl a _ =>
    have hbQ : a ∈ Q := hQ.props.2.1
    rw [singleton_union, insert_eq_of_mem hbQ]
    exact hQ
  | @cons x y b P' hxy hP' ih =>
    rw [insert_union]
    exact IsPathSet.cons hxy (ih hQ)

private lemma exists_isPathSet_of_anc [DecidableEq V] {G : DAG V} {a c : V} (h : G.Anc c a) :
    ∃ P, G.IsPathSet a c P := by
  have hcV : c ∈ G.V := h.1
  have hpath := h.2.2
  clear h
  induction hpath using ReflTransGen.head_induction_on with
  | refl => exact ⟨{c}, IsPathSet.refl hcV⟩
  | head hab _ ih =>
    rcases ih with ⟨P, hP⟩
    exact ⟨insert _ P, IsPathSet.cons hab hP⟩

private lemma IsPathSet.upath_erase [DecidableEq V] {G : DAG V} {a c : V} {P : Finset V}
    (hP : G.IsPathSet a c P) (w : V) :
    ∀ x ∈ P.erase w, G.UndirConn (P.erase w) a x ∨ G.UndirConn (P.erase w) c x := by
  induction hP with
  | @refl a _ =>
    intro x hx
    rw [mem_singleton.mp (mem_erase.mp hx).2]
    exact Or.inl ReflTransGen.refl
  | @cons a b c P hab hP' ih =>
    have ha_notMem : a ∉ P := fun haP ↦
      (G.strictAnc_of_mem_E hab).2 (G.anc_antisymm (G.anc_of_mem_E hab) (hP'.props.2.2.2 a haP).2.1)
    intro x hx
    rcases mem_erase.mp hx with ⟨hxw, hx_ins⟩
    by_cases hwa : w = a
    · subst hwa
      have hEq : (insert w P).erase w = P := erase_insert ha_notMem
      have hxP : x ∈ P := hEq ▸ hx
      rw [hEq]
      exact Or.inr (hP'.props.2.2.2 x hxP).2.2.2
    · have ha_er : a ∈ (insert a P).erase w :=
        mem_erase.mpr ⟨Ne.symm hwa, mem_insert_self a P⟩
      have hsub : P.erase w ⊆ (insert a P).erase w :=
        erase_subset_erase w (subset_insert a P)
      rcases mem_insert.mp hx_ins with rfl | hxP
      · exact Or.inl ReflTransGen.refl
      · have hx_er : x ∈ P.erase w := mem_erase.mpr ⟨hxw, hxP⟩
        rcases ih x hx_er with hbx | hcx
        · have hb_er : b ∈ P.erase w := hbx.fst_mem hx_er
          exact Or.inl ((UndirConn.of_edge_left ha_er (hsub hb_er) hab).trans (hbx.mono hsub))
        · exact Or.inr (hcx.mono hsub)

private lemma isUndirectedConnected_of_anchor {G : DAG V} {B : Finset V} {r : V}
    (hBV : B ⊆ G.V) (hr : r ∈ B) (hconn : ∀ x ∈ B, G.UndirConn B r x) :
    G.IsUndirectedConnected B :=
  ⟨hBV, ⟨r, hr⟩, fun u hu v hv ↦ (hconn u hu).symm.trans (hconn v hv)⟩

private lemma IsUndirectedConnected.union_of_mem [DecidableEq V] {G : DAG V} {A₁ A₂ : Finset V}
    (h₁ : G.IsUndirectedConnected A₁) (h₂ : G.IsUndirectedConnected A₂)
    {z : V} (hz₁ : z ∈ A₁) (hz₂ : z ∈ A₂) :
    G.IsUndirectedConnected (A₁ ∪ A₂) := by
  refine isUndirectedConnected_of_anchor (union_subset h₁.1 h₂.1) (mem_union_left A₂ hz₁)
    (fun x hx ↦ ?_)
  rcases mem_union.mp hx with hx₁ | hx₂
  · exact UndirConn.mono subset_union_left (h₁.2.2 z hz₁ x hx₁)
  · exact UndirConn.mono subset_union_right (h₂.2.2 z hz₂ x hx₂)

private lemma IsBiconnectedSet.erase_isUndirectedConnected [DecidableEq V] {G : DAG V}
    {B : Finset V} (hB : G.IsBiconnectedSet B) (w : V) (hne : (B.erase w).Nonempty) :
    G.IsUndirectedConnected (B.erase w) := by
  by_cases hw : w ∈ B
  · exact hB.2 w hw hne
  · rw [erase_eq_of_notMem hw]
    exact hB.1

private lemma IsBiconnectedSet.union_of_two_mem [DecidableEq V] {G : DAG V} {B₁ B₂ : Finset V}
    (hB₁ : G.IsBiconnectedSet B₁) (hB₂ : G.IsBiconnectedSet B₂)
    {u v : V} (huv : u ≠ v) (hu₁ : u ∈ B₁) (hv₁ : v ∈ B₁) (hu₂ : u ∈ B₂) (hv₂ : v ∈ B₂) :
    G.IsBiconnectedSet (B₁ ∪ B₂) := by
  refine ⟨hB₁.1.union_of_mem hB₂.1 hu₁ hu₂, fun w _ _ ↦ ?_⟩
  rw [erase_union_distrib]
  by_cases hwu : w = u
  · have hv_ne : v ≠ w := fun hvw ↦ huv (hwu.symm.trans hvw.symm)
    have hv₁' : v ∈ B₁.erase w := mem_erase.mpr ⟨hv_ne, hv₁⟩
    have hv₂' : v ∈ B₂.erase w := mem_erase.mpr ⟨hv_ne, hv₂⟩
    exact (hB₁.erase_isUndirectedConnected w ⟨v, hv₁'⟩).union_of_mem
      (hB₂.erase_isUndirectedConnected w ⟨v, hv₂'⟩) hv₁' hv₂'
  · have hu_ne : u ≠ w := Ne.symm hwu
    have hu₁' : u ∈ B₁.erase w := mem_erase.mpr ⟨hu_ne, hu₁⟩
    have hu₂' : u ∈ B₂.erase w := mem_erase.mpr ⟨hu_ne, hu₂⟩
    exact (hB₁.erase_isUndirectedConnected w ⟨u, hu₁'⟩).union_of_mem
      (hB₂.erase_isUndirectedConnected w ⟨u, hu₂'⟩) hu₁' hu₂'

private lemma isBiconnectedSet_union_of_isPathSet [DecidableEq V] {G : DAG V} {r h : V}
    {P₁ P₂ : Finset V} (hP₁ : G.IsPathSet r h P₁) (hP₂ : G.IsPathSet r h P₂)
    (hrh : r ≠ h) (hdisj : ∀ z, z ∈ P₁ → z ∈ P₂ → z = r ∨ z = h) :
    G.IsBiconnectedSet (P₁ ∪ P₂) := by
  rcases hP₁.props with ⟨hP₁V, hr₁, hh₁, hall₁⟩
  rcases hP₂.props with ⟨hP₂V, hr₂, hh₂, hall₂⟩
  have hconn₁ : G.IsUndirectedConnected P₁ :=
    isUndirectedConnected_of_anchor hP₁V hr₁ (fun x hx ↦ (hall₁ x hx).2.2.1)
  have hconn₂ : G.IsUndirectedConnected P₂ :=
    isUndirectedConnected_of_anchor hP₂V hr₂ (fun x hx ↦ (hall₂ x hx).2.2.1)
  refine ⟨hconn₁.union_of_mem hconn₂ hr₁ hr₂, fun w _ _ ↦ ?_⟩
  have hBV : (P₁ ∪ P₂).erase w ⊆ G.V :=
    (erase_subset w (P₁ ∪ P₂)).trans (union_subset hP₁V hP₂V)
  have hsub₁ : P₁.erase w ⊆ (P₁ ∪ P₂).erase w := erase_subset_erase w subset_union_left
  have hsub₂ : P₂.erase w ⊆ (P₁ ∪ P₂).erase w := erase_subset_erase w subset_union_right
  have hDich : ∀ x ∈ (P₁ ∪ P₂).erase w,
      G.UndirConn ((P₁ ∪ P₂).erase w) r x ∨ G.UndirConn ((P₁ ∪ P₂).erase w) h x := fun x hx ↦ by
    rw [erase_union_distrib, mem_union] at hx
    rcases hx with hx₁ | hx₂
    · exact (hP₁.upath_erase w x hx₁).imp (UndirConn.mono hsub₁) (UndirConn.mono hsub₁)
    · exact (hP₂.upath_erase w x hx₂).imp (UndirConn.mono hsub₂) (UndirConn.mono hsub₂)
  by_cases hwr : w = r
  · subst hwr
    refine isUndirectedConnected_of_anchor hBV
      (mem_erase.mpr ⟨hrh.symm, mem_union_left P₂ hh₁⟩) (fun x hx ↦ ?_)
    rcases hDich x hx with hrx | hhx
    · exact (notMem_erase w (P₁ ∪ P₂) (hrx.fst_mem hx)).elim
    · exact hhx
  · refine isUndirectedConnected_of_anchor hBV
      (mem_erase.mpr ⟨Ne.symm hwr, mem_union_left P₂ hr₁⟩) (fun x hx ↦ ?_)
    by_cases hwh : w = h
    · subst hwh
      rcases hDich x hx with hrx | hhx
      · exact hrx
      · exact (notMem_erase w (P₁ ∪ P₂) (hhx.fst_mem hx)).elim
    · have hrh_path : G.UndirConn ((P₁ ∪ P₂).erase w) r h := by
        by_cases hw₁ : w ∈ P₁
        · have hw₂ : w ∉ P₂ := fun hw₂ ↦ (hdisj w hw₁ hw₂).elim hwr hwh
          have hP₂_sub : P₂ ⊆ (P₁ ∪ P₂).erase w := by simpa [erase_eq_of_notMem hw₂] using hsub₂
          exact (hall₂ h hh₂).2.2.1.mono hP₂_sub
        · have hP₁_sub : P₁ ⊆ (P₁ ∪ P₂).erase w := by simpa [erase_eq_of_notMem hw₁] using hsub₁
          exact (hall₁ h hh₁).2.2.1.mono hP₁_sub
      rcases hDich x hx with hrx | hhx
      · exact hrx
      · exact hrh_path.trans hhx

/-- In a network $N$, every biconnected component $B$ has a unique $\preceq_N$-maximal vertex
(`\cite[Lem.~8]{Hellmuth2023}`). -/
theorem IsNetwork.unique_isMaximalIn_of_isBiconnectedComponent [DecidableEq V] {N : DAG V}
    (hN : N.IsNetwork) {B : Finset V} (hB : N.IsBiconnectedComponent B) {r₁ r₂ : V}
    (hr₁ : N.IsMaximalIn B r₁) (hr₂ : N.IsMaximalIn B r₂) :
    r₁ = r₂ := by
  by_contra hne
  obtain ⟨r, hrLCA⟩ := hN.exists_isLCA (hB.1.1.1 hr₁.1) (hB.1.1.1 hr₂.1)
  obtain ⟨P₁, hP₁⟩ := exists_isPathSet_of_anc hrLCA.1.1
  obtain ⟨P₂, hP₂⟩ := exists_isPathSet_of_anc hrLCA.1.2
  have hr_not_B : r ∉ B := fun hrB ↦
    hne (hr₂.2 r₁ hr₁.1 ((hr₁.2 r hrB (hP₁.props.2.2.2 r hP₁.props.2.1).1) ▸ hrLCA.1.2))
  have hP₁₂ : ∀ z, z ∈ P₁ → z ∈ P₂ → z = r := fun z hz₁ hz₂ ↦
    hrLCA.2 z ⟨(hP₁.props.2.2.2 z hz₁).1, (hP₂.props.2.2.2 z hz₂).1⟩ (hP₁.props.2.2.2 z hz₁).2.1
  have hc₁ := isUndirectedConnected_of_anchor hP₁.props.1 hP₁.props.2.1
    (fun x hx ↦ (hP₁.props.2.2.2 x hx).2.2.1)
  have hc₂ := isUndirectedConnected_of_anchor hP₂.props.1 hP₂.props.2.1
    (fun x hx ↦ (hP₂.props.2.2.2 x hx).2.2.1)
  have hBic : N.IsBiconnectedSet ((B ∪ P₁) ∪ P₂) := by
    refine ⟨(hB.1.1.union_of_mem hc₁ hr₁.1 hP₁.props.2.2.1).union_of_mem hc₂
      (mem_union_right B hP₁.props.2.1) hP₂.props.2.1, fun w _ _ ↦ ?_⟩
    let S := ((B ∪ P₁) ∪ P₂).erase w
    have hSV : S ⊆ N.V :=
      (erase_subset w _).trans (union_subset (union_subset hB.1.1.1 hP₁.props.1) hP₂.props.1)
    have hsubB : B.erase w ⊆ S := erase_subset_erase w (subset_union_left.trans subset_union_left)
    have hsub₁ : P₁.erase w ⊆ S := erase_subset_erase w (subset_union_right.trans subset_union_left)
    have hsub₂ : P₂.erase w ⊆ S := erase_subset_erase w subset_union_right
    let a := if w = r₁ then r₂ else r₁
    have ha : a ∈ B.erase w := by
      dsimp [a]; split_ifs with h
      · exact mem_erase.mpr ⟨h ▸ Ne.symm hne, hr₂.1⟩
      · exact mem_erase.mpr ⟨Ne.symm h, hr₁.1⟩
    have hBw := hB.1.erase_isUndirectedConnected w ⟨a, ha⟩
    have hBconn : ∀ z ∈ B.erase w, N.UndirConn S a z :=
      fun z hz ↦ UndirConn.mono hsubB (hBw.2.2 a ha z hz)
    have hr_conn : w ≠ r → N.UndirConn S a r := fun hwr ↦ by
      by_cases hw₁ : w ∈ P₁
      · have hw₂ : w ∉ P₂ := fun hw₂ ↦ hwr (hP₁₂ w hw₁ hw₂)
        have hP₂S : P₂ ⊆ S := by simpa [erase_eq_of_notMem hw₂] using hsub₂
        have hr₂_er : r₂ ∈ B.erase w := mem_erase.mpr ⟨fun h ↦ hw₂ (h ▸ hP₂.props.2.2.1), hr₂.1⟩
        exact (hBconn r₂ hr₂_er).trans
          (UndirConn.mono hP₂S (hP₂.props.2.2.2 r₂ hP₂.props.2.2.1).2.2.1.symm)
      · have hP₁S : P₁ ⊆ S := by simpa [erase_eq_of_notMem hw₁] using hsub₁
        have hr₁_er : r₁ ∈ B.erase w := mem_erase.mpr ⟨fun h ↦ hw₁ (h ▸ hP₁.props.2.2.1), hr₁.1⟩
        exact (hBconn r₁ hr₁_er).trans
          (UndirConn.mono hP₁S (hP₁.props.2.2.2 r₁ hP₁.props.2.2.1).2.2.1.symm)
    refine isUndirectedConnected_of_anchor hSV (hsubB ha) (fun x hx ↦ ?_)
    rcases mem_erase.mp hx with ⟨hxw, hxU⟩
    rcases mem_union.mp hxU with hxBP₁ | hx₂
    · rcases mem_union.mp hxBP₁ with hxB | hx₁
      · exact hBconn x (mem_erase.mpr ⟨hxw, hxB⟩)
      · rcases hP₁.upath_erase w x (mem_erase.mpr ⟨hxw, hx₁⟩) with hrx | hr₁x
        · exact (hr_conn (mem_erase.mp (hrx.fst_mem (mem_erase.mpr ⟨hxw, hx₁⟩))).1.symm).trans
            (UndirConn.mono hsub₁ hrx)
        · exact (hBconn r₁ (mem_erase.mpr
            ⟨(mem_erase.mp (hr₁x.fst_mem (mem_erase.mpr ⟨hxw, hx₁⟩))).1, hr₁.1⟩)).trans
            (UndirConn.mono hsub₁ hr₁x)
    · rcases hP₂.upath_erase w x (mem_erase.mpr ⟨hxw, hx₂⟩) with hrx | hr₂x
      · exact (hr_conn (mem_erase.mp (hrx.fst_mem (mem_erase.mpr ⟨hxw, hx₂⟩))).1.symm).trans
          (UndirConn.mono hsub₂ hrx)
      · exact (hBconn r₂ (mem_erase.mpr
          ⟨(mem_erase.mp (hr₂x.fst_mem (mem_erase.mpr ⟨hxw, hx₂⟩))).1, hr₂.1⟩)).trans
          (UndirConn.mono hsub₂ hr₂x)
  exact hr_not_B (hB.2 ((B ∪ P₁) ∪ P₂) hBic (subset_union_left.trans subset_union_left) ▸
    mem_union_left P₂ (mem_union_right B hP₁.props.2.1))

/-- In a level-1 network $G$, any biconnected vertex set $C$ with $t \in C$ contains at most one
hybrid vertex strictly below $t$. -/
theorem IsLevelOne.eq_of_isBiconnectedSet_of_strictAnc [DecidableEq V] {G : DAG V}
    (hL1 : G.IsLevelOne) {C : Finset V} (hC : G.IsBiconnectedSet C)
    {t h₁ h₂ : V} (ht : t ∈ C) (hh₁ : h₁ ∈ C) (hh₂ : h₂ ∈ C)
    (hstr₁ : G.StrictAnc h₁ t) (hstr₂ : G.StrictAnc h₂ t)
    (hHyb₁ : G.IsHybrid h₁) (hHyb₂ : G.IsHybrid h₂) :
    h₁ = h₂ := by
  obtain ⟨B, hB_comp, hCB⟩ := exists_isBiconnectedComponent_superset hC
  obtain ⟨r_B, hr_B_max⟩ := G.exists_isMaximalIn hB_comp.1.1.1 hB_comp.1.1.2.1
  have hnot_max : ∀ {h : V}, G.StrictAnc h t → h ≠ r_B := fun hht hEq ↦
    hht.2 (hEq ▸ (hr_B_max.2 t (hCB ht) (hEq ▸ hht.1)).symm)
  exact hL1.2 B hB_comp r_B hr_B_max
    h₁ (mem_erase.mpr ⟨hnot_max hstr₁, hCB hh₁⟩)
    h₂ (mem_erase.mpr ⟨hnot_max hstr₂, hCB hh₂⟩) hHyb₁ hHyb₂

/-- Every phylogenetic level-1 network is tree-child. -/
theorem IsLevelOne.isTreeChild_of_isPhylogenetic [DecidableEq V] {N : DAG V}
    (hL1 : N.IsLevelOne) (hP : N.IsPhylogenetic) :
    N.IsTreeChild := by
  have hNet : N.IsNetwork := hL1.1
  intro v hvV hvNL
  by_contra hno
  push Not at hno
  have hChildHyb : ∀ h, (v, h) ∈ N.E → N.IsHybrid h := fun h hvh ↦ by
    have hpos : 0 < N.indeg h := card_pos.mpr ⟨v, mem_inNeighbors.mpr hvh⟩
    have hne1 : N.indeg h ≠ 1 := hno h hvh
    exact ⟨N.snd_mem_V hvh, by omega⟩
  have hCycle : ∀ h, (v, h) ∈ N.E →
      ∃ C r u, N.IsBiconnectedSet C ∧ (u, v) ∈ N.E ∧
        r ∈ C ∧ u ∈ C ∧ v ∈ C ∧ h ∈ C ∧ N.StrictAnc v r ∧ N.StrictAnc h r := fun h hvh ↦ by
    have hHybh : N.IsHybrid h := hChildHyb h hvh
    have hpos_p : 0 < ((N.inNeighbors h).erase v).card := by
      rw [card_erase_of_mem (mem_inNeighbors.mpr hvh)]
      change 0 < N.indeg h - 1
      have := hHybh.2
      omega
    obtain ⟨p, hp_er⟩ := card_pos.mp hpos_p
    rcases mem_erase.mp hp_er with ⟨hpv, hp_in⟩
    have hph : (p, h) ∈ N.E := mem_inNeighbors.mp hp_in
    have hpV : p ∈ N.V := N.fst_mem_V hph
    obtain ⟨r, hrLCA⟩ := hNet.exists_isLCA hvV hpV
    by_cases hrv : r = v
    · subst hrv
      rcases strictAnc_iff_transGen.mp ⟨hrLCA.1.2, hpv⟩ with ⟨_, _, htr⟩
      rcases TransGen.head'_iff.mp htr with ⟨c, hrc, hcp⟩
      have hpc_anc : N.Anc p c := ⟨hpV, N.snd_mem_V hrc, hcp⟩
      obtain ⟨P₀, hP₀⟩ := exists_isPathSet_of_anc hpc_anc
      have hP₂ : N.IsPathSet r h (insert r (insert h P₀)) :=
        IsPathSet.cons hrc (hP₀.snoc hph)
      have hP₁ : N.IsPathSet r h (insert r {h}) :=
        IsPathSet.cons hvh (IsPathSet.refl hHybh.1)
      have hBic : N.IsBiconnectedSet (insert r {h} ∪ insert r (insert h P₀)) := by
        refine isBiconnectedSet_union_of_isPathSet hP₁ hP₂
          (N.strictAnc_of_mem_E hvh).2.symm (fun z hz₁ _ ↦ ?_)
        rcases mem_insert.mp hz₁ with rfl | hz'
        · exact Or.inl rfl
        · exact Or.inr (mem_singleton.mp hz')
      have hch_eq : c = h :=
        hL1.eq_of_isBiconnectedSet_of_strictAnc hBic
          (mem_union_left _ (mem_insert_self r {h}))
          (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem hP₀.props.2.1)))
          (mem_union_left _ (mem_insert_of_mem (mem_singleton_self h)))
          (N.strictAnc_of_mem_E hrc) (N.strictAnc_of_mem_E hvh)
          (hChildHyb c hrc) hHybh
      subst hch_eq
      exact ((N.strictAnc_of_mem_E hph).2 (N.anc_antisymm (N.anc_of_mem_E hph) hpc_anc)).elim
    · have hvr_str : N.StrictAnc v r := ⟨hrLCA.1.1, Ne.symm hrv⟩
      rcases hrLCA.1.1 with ⟨_, hrV, hrv_path⟩
      rcases ReflTransGen.cases_tail hrv_path with rfl | ⟨u, hru, huv⟩
      · exact (hrv rfl).elim
      · obtain ⟨P₁₀, hP₁₀⟩ := exists_isPathSet_of_anc ⟨N.fst_mem_V huv, hrV, hru⟩
        obtain ⟨P₂₀, hP₂₀⟩ := exists_isPathSet_of_anc hrLCA.1.2
        have hP₁v : N.IsPathSet r v (insert v P₁₀) := hP₁₀.snoc huv
        have hP₁ : N.IsPathSet r h (insert h (insert v P₁₀)) := hP₁v.snoc hvh
        have hP₂ : N.IsPathSet r h (insert h P₂₀) := hP₂₀.snoc hph
        have hBic : N.IsBiconnectedSet (insert h (insert v P₁₀) ∪ insert h P₂₀) := by
          refine isBiconnectedSet_union_of_isPathSet hP₁ hP₂
            (N.strictAnc_trans (N.strictAnc_of_mem_E hvh) hvr_str).2.symm (fun z hz₁ hz₂ ↦ ?_)
          rcases mem_insert.mp hz₁ with rfl | hzv
          · exact Or.inr rfl
          · rcases mem_insert.mp hz₂ with rfl | hzp
            · exact Or.inr rfl
            · exact Or.inl (hrLCA.2 z
                ⟨(hP₁v.props.2.2.2 z hzv).1, (hP₂₀.props.2.2.2 z hzp).1⟩
                (hP₁v.props.2.2.2 z hzv).2.1)
        refine ⟨insert h (insert v P₁₀) ∪ insert h P₂₀, r, u, hBic, huv,
          mem_union_left _ hP₁.props.2.1,
          mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hP₁₀.props.2.2.1)),
          mem_union_left _ (mem_insert_of_mem (mem_insert_self v P₁₀)),
          mem_union_left _ (mem_insert_self h _),
          hvr_str, N.strictAnc_trans (N.strictAnc_of_mem_E hvh) hvr_str⟩
  have hout_pos : 0 < (N.outNeighbors v).card := by
    by_contra h0
    exact hvNL (mem_leaves.mpr ⟨hvV, Nat.eq_zero_of_not_pos h0⟩)
  obtain ⟨h₁, hh₁_out⟩ := card_pos.mp hout_pos
  have hvh₁ : (v, h₁) ∈ N.E := mem_outNeighbors.mp hh₁_out
  obtain ⟨C₁, r₁, u₁, hBic₁, hu₁v, hr₁C₁, hu₁C₁, hvC₁, hh₁C₁, hvr₁, hh₁r₁⟩ := hCycle h₁ hvh₁
  by_cases hHyb_v : 2 ≤ N.indeg v
  · have hv_eq_h₁ : v = h₁ :=
      hL1.eq_of_isBiconnectedSet_of_strictAnc hBic₁ hr₁C₁ hvC₁ hh₁C₁ hvr₁ hh₁r₁
        ⟨hvV, hHyb_v⟩ (hChildHyb h₁ hvh₁)
    exact N.not_mem_E_self v (hv_eq_h₁ ▸ hvh₁)
  · have hin1 : N.indeg v ≤ 1 := by omega
    have hout_ne1 : N.outdeg v ≠ 1 := fun h1 ↦ hP v hvV ⟨h1, hin1⟩
    have hpos₂ : 0 < ((N.outNeighbors v).erase h₁).card := by
      rw [card_erase_of_mem hh₁_out]
      change 0 < N.outdeg v - 1
      have : 0 < N.outdeg v := hout_pos
      omega
    obtain ⟨h₂, hh₂_er⟩ := card_pos.mp hpos₂
    rcases mem_erase.mp hh₂_er with ⟨hh₂_ne, hh₂_out⟩
    have hvh₂ : (v, h₂) ∈ N.E := mem_outNeighbors.mp hh₂_out
    obtain ⟨C₂, _, u₂, hBic₂, hu₂v, _, hu₂C₂, hvC₂, hh₂C₂, _, _⟩ := hCycle h₂ hvh₂
    have hu₁v_tree : N.TreeEdge u₁ v := by
      have hpos_in : 0 < N.indeg v := card_pos.mpr ⟨u₁, mem_inNeighbors.mpr hu₁v⟩
      exact ⟨hu₁v, by omega⟩
    have hu₂_eq : u₂ = u₁ := hu₁v_tree.parent_eq hu₂v
    rw [hu₂_eq] at hu₂C₂
    have hBicU : N.IsBiconnectedSet (C₁ ∪ C₂) :=
      hBic₁.union_of_two_mem hBic₂ (N.strictAnc_of_mem_E hu₁v).2.symm hu₁C₁ hvC₁ hu₂C₂ hvC₂
    have hh₁_str : N.StrictAnc h₁ u₁ :=
      N.strictAnc_trans (N.strictAnc_of_mem_E hvh₁) (N.strictAnc_of_mem_E hu₁v)
    have hh₂_str : N.StrictAnc h₂ u₁ :=
      N.strictAnc_trans (N.strictAnc_of_mem_E hvh₂) (N.strictAnc_of_mem_E hu₁v)
    exact hh₂_ne (hL1.eq_of_isBiconnectedSet_of_strictAnc hBicU
      (mem_union_left C₂ hu₁C₁) (mem_union_right C₁ hh₂C₂) (mem_union_left C₂ hh₁C₁)
      hh₂_str hh₁_str (hChildHyb h₂ hvh₂) (hChildHyb h₁ hvh₁))

/-- Every phylogenetic shortcut-free level-1 network is normal. -/
theorem isNormal_of_isPhylogenetic_isShortcutFree_isLevelOne [DecidableEq V] {N : DAG V}
    (hP : N.IsPhylogenetic) (hSF : N.IsShortcutFree) (hL1 : N.IsLevelOne) :
    N.IsNormal :=
  ⟨hL1.isTreeChild_of_isPhylogenetic hP, hSF⟩

/-! ### 4. Cluster-System Characterization of Regular Level-1 Networks -/

/-- The cluster system $\mathfrak{C}(N)$ of any network $N$ is a clustering system on
$\mathrm{leaves}(N)$. -/
theorem IsNetwork.isClusterFamily_clusters {N : DAG V} (hN : N.IsNetwork) :
    IsClusterFamily N.leaves N.clusters := by
  refine ⟨fun C hC ↦ ?_, fun x hx ↦ ?_, fun h0 ↦ ?_, ?_⟩
  · rcases mem_clusters.mp hC with ⟨v, _, rfl⟩
    exact N.cluster_subset_leaves v
  · exact mem_clusters.mpr ⟨x, N.leaves_subset_V hx, N.cluster_leaf hx⟩
  · rcases mem_clusters.mp h0 with ⟨v, hv, hv0⟩
    rcases N.cluster_nonempty hv with ⟨x, hx⟩
    rw [hv0] at hx
    exact notMem_empty x hx
  · rcases hN.exists_root_forall_anc with ⟨ρ, hρ, hanc⟩
    have hρV : ρ ∈ N.V := N.roots_subset_V (hρ ▸ mem_singleton_self ρ)
    refine mem_clusters.mpr ⟨ρ, hρV, ?_⟩
    ext x
    rw [mem_cluster]
    exact ⟨fun ⟨hxL, _⟩ ↦ hxL, fun hxL ↦ ⟨hxL, hanc x (N.leaves_subset_V hxL)⟩⟩

private structure CommonDescBiconnected [DecidableEq V] (N : DAG V) (u v : V) where
  h : V
  r : V
  bic : Finset V
  h_mem : h ∈ N.V
  hu : N.Anc h u
  hv : N.Anc h v
  h_max : ∀ w, N.Anc w u → N.Anc w v → N.Anc h w → w = h
  hyb : N.IsHybrid h
  r_lca : N.IsLCA u v r
  bic_set : N.IsBiconnectedSet bic
  r_bic : r ∈ bic
  u_bic : u ∈ bic
  v_bic : v ∈ bic
  h_bic : h ∈ bic
  desc_le : ∀ y ∈ N.cluster u ∩ N.cluster v, N.Anc y h

private lemma exists_commonDescBiconnected_of_isLevelOne_incomp [DecidableEq V]
    {N : DAG V} (hL1 : N.IsLevelOne) {u v : V} (huV : u ∈ N.V) (hvV : v ∈ N.V)
    (huv : ¬ N.Anc u v) (hvu : ¬ N.Anc v u)
    {x : V} (hx : x ∈ N.cluster u ∩ N.cluster v) :
    Nonempty (CommonDescBiconnected N u v) := by
  classical
  have hx' := mem_inter.mp hx
  have hxL : x ∈ N.leaves := (mem_cluster.mp hx'.1).1
  have hxV : x ∈ N.V := N.leaves_subset_V hxL
  let S := N.V.filter (fun w ↦ N.Anc w u ∧ N.Anc w v)
  have hxS : x ∈ S := mem_filter.mpr ⟨hxV, (mem_cluster.mp hx'.1).2, (mem_cluster.mp hx'.2).2⟩
  obtain ⟨h₀, hh₀⟩ := N.exists_isMaximalIn (filter_subset _ _) ⟨x, hxS⟩
  rcases mem_filter.mp hh₀.1 with ⟨hh₀V, hh₀u, hh₀v⟩
  have hh₀_max : ∀ w, N.Anc w u → N.Anc w v → N.Anc h₀ w → w = h₀ := fun w hwu hwv hhw ↦
    hh₀.2 w (mem_filter.mpr ⟨hwu.1, hwu, hwv⟩) hhw
  have hstr₀u : N.StrictAnc h₀ u := ⟨hh₀u, fun heq ↦ huv (heq ▸ hh₀v)⟩
  have hstr₀v : N.StrictAnc h₀ v := ⟨hh₀v, fun heq ↦ hvu (heq ▸ hh₀u)⟩
  have hhyb₀ : N.IsHybrid h₀ := isHybrid_of_maximal_common_desc hh₀V hstr₀u hstr₀v hh₀_max
  obtain ⟨r, hrLCA⟩ := hL1.1.exists_isLCA huV hvV
  have hru_ne : u ≠ r := fun heq ↦ hvu (heq ▸ hrLCA.1.2)
  have hrh₀_ne : r ≠ h₀ := (N.strictAnc_of_strictAnc_of_anc hstr₀u hrLCA.1.1).2.symm
  obtain ⟨R₁, hR₁⟩ := exists_isPathSet_of_anc hrLCA.1.1
  obtain ⟨R₂, hR₂⟩ := exists_isPathSet_of_anc hrLCA.1.2
  obtain ⟨P₁, hP₁⟩ := exists_isPathSet_of_anc hh₀u
  obtain ⟨P₂, hP₂⟩ := exists_isPathSet_of_anc hh₀v
  have hQ₁ : N.IsPathSet r h₀ (R₁ ∪ P₁) := hR₁.trans hP₁
  have hQ₂ : N.IsPathSet r h₀ (R₂ ∪ P₂) := hR₂.trans hP₂
  have hQ_disj : ∀ z, z ∈ R₁ ∪ P₁ → z ∈ R₂ ∪ P₂ → z = r ∨ z = h₀ := by
    intro z hz1 hz2
    rcases mem_union.mp hz1 with hzR₁ | hzP₁
    · rcases mem_union.mp hz2 with hzR₂ | hzP₂
      · exact Or.inl (hrLCA.2 z ⟨(hR₁.props.2.2.2 z hzR₁).1, (hR₂.props.2.2.2 z hzR₂).1⟩
          (hR₁.props.2.2.2 z hzR₁).2.1)
      · exact (huv (N.anc_trans (hR₁.props.2.2.2 z hzR₁).1 (hP₂.props.2.2.2 z hzP₂).2.1)).elim
    · rcases mem_union.mp hz2 with hzR₂ | hzP₂
      · exact (hvu (N.anc_trans (hR₂.props.2.2.2 z hzR₂).1 (hP₁.props.2.2.2 z hzP₁).2.1)).elim
      · exact Or.inr (hh₀_max z (hP₁.props.2.2.2 z hzP₁).2.1 (hP₂.props.2.2.2 z hzP₂).2.1
          (hP₁.props.2.2.2 z hzP₁).1)
  have hBic : N.IsBiconnectedSet ((R₁ ∪ P₁) ∪ (R₂ ∪ P₂)) :=
    isBiconnectedSet_union_of_isPathSet hQ₁ hQ₂ hrh₀_ne hQ_disj
  refine ⟨{
    h := h₀
    r := r
    bic := (R₁ ∪ P₁) ∪ (R₂ ∪ P₂)
    h_mem := hh₀V
    hu := hh₀u
    hv := hh₀v
    h_max := hh₀_max
    hyb := hhyb₀
    r_lca := hrLCA
    bic_set := hBic
    r_bic := mem_union_left _ hQ₁.props.2.1
    u_bic := mem_union_left _ (mem_union_left _ hR₁.props.2.2.1)
    v_bic := mem_union_right _ (mem_union_left _ hR₂.props.2.2.1)
    h_bic := mem_union_left _ hQ₁.props.2.2.1
    desc_le := fun y hy ↦ ?_ }⟩
  rcases mem_inter.mp hy with ⟨hyu, hyv⟩
  have hyL : y ∈ N.leaves := (mem_cluster.mp hyu).1
  have hyV : y ∈ N.V := N.leaves_subset_V hyL
  let Sy := N.V.filter (fun w ↦ N.Anc y w ∧ N.Anc w u ∧ N.Anc w v)
  have hyS : y ∈ Sy :=
    mem_filter.mpr ⟨hyV, N.anc_refl hyV, (mem_cluster.mp hyu).2, (mem_cluster.mp hyv).2⟩
  obtain ⟨h₁, hh₁⟩ := N.exists_isMaximalIn (filter_subset _ _) ⟨y, hyS⟩
  rcases mem_filter.mp hh₁.1 with ⟨hh₁V, ⟨hyh₁, hh₁u, hh₁v⟩⟩
  have hh₁_max : ∀ w, N.Anc w u → N.Anc w v → N.Anc h₁ w → w = h₁ := fun w hwu hwv hhw ↦
    hh₁.2 w (mem_filter.mpr ⟨hwu.1, N.anc_trans hyh₁ hhw, hwu, hwv⟩) hhw
  have hstr₁u : N.StrictAnc h₁ u := ⟨hh₁u, fun heq ↦ huv (heq ▸ hh₁v)⟩
  have hstr₁v : N.StrictAnc h₁ v := ⟨hh₁v, fun heq ↦ hvu (heq ▸ hh₁u)⟩
  have hhyb₁ : N.IsHybrid h₁ := isHybrid_of_maximal_common_desc hh₁V hstr₁u hstr₁v hh₁_max
  by_cases hh₁₀ : h₁ = h₀
  · exact hh₁₀ ▸ hyh₁
  · exfalso
    obtain ⟨U₁, hU₁⟩ := exists_isPathSet_of_anc hh₁u
    obtain ⟨U₂, hU₂⟩ := exists_isPathSet_of_anc hh₁v
    have hV₁ : N.IsPathSet r h₁ (R₁ ∪ U₁) := hR₁.trans hU₁
    have hV₂ : N.IsPathSet r h₁ (R₂ ∪ U₂) := hR₂.trans hU₂
    have hrh₁_ne : r ≠ h₁ := (N.strictAnc_of_strictAnc_of_anc hstr₁u hrLCA.1.1).2.symm
    have hV_disj : ∀ z, z ∈ R₁ ∪ U₁ → z ∈ R₂ ∪ U₂ → z = r ∨ z = h₁ := by
      intro z hz1 hz2
      rcases mem_union.mp hz1 with hzR₁ | hzU₁
      · rcases mem_union.mp hz2 with hzR₂ | hzU₂
        · exact Or.inl (hrLCA.2 z ⟨(hR₁.props.2.2.2 z hzR₁).1, (hR₂.props.2.2.2 z hzR₂).1⟩
            (hR₁.props.2.2.2 z hzR₁).2.1)
        · exact (huv (N.anc_trans (hR₁.props.2.2.2 z hzR₁).1 (hU₂.props.2.2.2 z hzU₂).2.1)).elim
      · rcases mem_union.mp hz2 with hzR₂ | hzU₂
        · exact (hvu (N.anc_trans (hR₂.props.2.2.2 z hzR₂).1 (hU₁.props.2.2.2 z hzU₁).2.1)).elim
        · exact Or.inr (hh₁_max z (hU₁.props.2.2.2 z hzU₁).2.1 (hU₂.props.2.2.2 z hzU₂).2.1
            (hU₁.props.2.2.2 z hzU₁).1)
    have hBic₁ : N.IsBiconnectedSet ((R₁ ∪ U₁) ∪ (R₂ ∪ U₂)) :=
      isBiconnectedSet_union_of_isPathSet hV₁ hV₂ hrh₁_ne hV_disj
    have hr_mem1 : r ∈ (R₁ ∪ P₁) ∪ (R₂ ∪ P₂) := mem_union_left _ hQ₁.props.2.1
    have hr_mem2 : r ∈ (R₁ ∪ U₁) ∪ (R₂ ∪ U₂) := mem_union_left _ hV₁.props.2.1
    have hu_mem1 : u ∈ (R₁ ∪ P₁) ∪ (R₂ ∪ P₂) :=
      mem_union_left _ (mem_union_left _ hR₁.props.2.2.1)
    have hu_mem2 : u ∈ (R₁ ∪ U₁) ∪ (R₂ ∪ U₂) :=
      mem_union_left _ (mem_union_left _ hR₁.props.2.2.1)
    have hBicUnion :
        N.IsBiconnectedSet (((R₁ ∪ P₁) ∪ (R₂ ∪ P₂)) ∪ ((R₁ ∪ U₁) ∪ (R₂ ∪ U₂))) :=
      hBic.union_of_two_mem hBic₁ hru_ne.symm hr_mem1 hu_mem1 hr_mem2 hu_mem2
    exact hh₁₀ (hL1.eq_of_isBiconnectedSet_of_strictAnc hBicUnion
      (mem_union_left _ hr_mem1)
      (mem_union_right _ (mem_union_left _ hV₁.props.2.2.1))
      (mem_union_left _ (mem_union_left _ hQ₁.props.2.2.1))
      ⟨N.anc_trans hh₁u hrLCA.1.1, hrh₁_ne.symm⟩ ⟨N.anc_trans hh₀u hrLCA.1.1, hrh₀_ne.symm⟩
      hhyb₁ hhyb₀)

private lemma IsBiconnectedSet.union_of_anc_path [DecidableEq V] {G : DAG V}
    {B₁ B₂ P : Finset V} {r₁ r₂ u : V}
    (hB₁ : G.IsBiconnectedSet B₁) (hB₂ : G.IsBiconnectedSet B₂)
    (hr₁B₁ : r₁ ∈ B₁) (huB₁ : u ∈ B₁) (hr₂B₂ : r₂ ∈ B₂) (huB₂ : u ∈ B₂)
    (hur₁ : u ≠ r₁) (hur₂ : u ≠ r₂) (hu_anc_r₁ : G.Anc u r₁) (hP : G.IsPathSet r₂ r₁ P) :
    G.IsBiconnectedSet ((B₁ ∪ B₂) ∪ P) := by
  by_cases hr₁₂ : r₁ = r₂
  · subst hr₁₂
    have hEq : (B₁ ∪ B₂) ∪ P = (B₁ ∪ P) ∪ B₂ := by
      ext z; simp only [mem_union]; tauto
    rw [hEq]
    have hP_conn : G.IsUndirectedConnected P :=
      isUndirectedConnected_of_anchor hP.props.1 hP.props.2.1
        (fun x hx ↦ (hP.props.2.2.2 x hx).2.2.1)
    have hB₁P : G.IsBiconnectedSet (B₁ ∪ P) := by
      refine ⟨hB₁.1.union_of_mem hP_conn hr₁B₁ hP.props.2.1, fun w _ _ ↦ ?_⟩
      rw [erase_union_distrib]
      by_cases hwr₁ : w = r₁
      · subst hwr₁
        have hP_er : P.erase w = ∅ := by
          ext z
          simp only [mem_erase, notMem_empty, iff_false, not_and]
          intro hzw hzP
          exact hzw (G.anc_antisymm (hP.props.2.2.2 z hzP).2.1 (hP.props.2.2.2 z hzP).1)
        rw [hP_er, union_empty]
        exact hB₁.erase_isUndirectedConnected w ⟨u, mem_erase.mpr ⟨hur₁, huB₁⟩⟩
      · have hr₁_er : r₁ ∈ B₁.erase w := mem_erase.mpr ⟨Ne.symm hwr₁, hr₁B₁⟩
        have hr₁_erP : r₁ ∈ P.erase w := mem_erase.mpr ⟨Ne.symm hwr₁, hP.props.2.1⟩
        refine (hB₁.erase_isUndirectedConnected w ⟨r₁, hr₁_er⟩).union_of_mem
          (isUndirectedConnected_of_anchor ((erase_subset w P).trans hP.props.1) hr₁_erP
            (fun x hx ↦ ?_)) hr₁_er hr₁_erP
        rcases hP.upath_erase w x hx with h1 | h1
        · exact h1
        · exact h1
    exact hB₁P.union_of_two_mem hB₂ hur₁.symm (mem_union_left P hr₁B₁) (mem_union_left P huB₁)
      hr₂B₂ huB₂
  · let U := (B₁ ∪ B₂) ∪ P
    have hB₁U : B₁ ⊆ U := subset_union_left.trans subset_union_left
    have hB₂U : B₂ ⊆ U := subset_union_right.trans subset_union_left
    have hPU : P ⊆ U := subset_union_right
    have hP_conn : G.IsUndirectedConnected P :=
      isUndirectedConnected_of_anchor hP.props.1 hP.props.2.1
        (fun x hx ↦ (hP.props.2.2.2 x hx).2.2.1)
    refine ⟨(hB₁.1.union_of_mem hB₂.1 huB₁ huB₂).union_of_mem
      hP_conn (mem_union_right B₁ hr₂B₂) hP.props.2.1, fun w _ _ ↦ ?_⟩
    let S := U.erase w
    have hsub₁ : B₁.erase w ⊆ S := erase_subset_erase w hB₁U
    have hsub₂ : B₂.erase w ⊆ S := erase_subset_erase w hB₂U
    have hsubP : P.erase w ⊆ S := erase_subset_erase w hPU
    by_cases hwu : w = u
    · subst hwu
      have hr₁_er : r₁ ∈ B₁.erase w := mem_erase.mpr ⟨Ne.symm hur₁, hr₁B₁⟩
      have hr₂_er : r₂ ∈ B₂.erase w := mem_erase.mpr ⟨Ne.symm hur₂, hr₂B₂⟩
      have hw_not_P : w ∉ P := fun hwP ↦
        hur₁ (G.anc_antisymm hu_anc_r₁ (hP.props.2.2.2 w hwP).1)
      have hP_sub : P ⊆ S := by simpa [erase_eq_of_notMem hw_not_P] using hsubP
      have hB₁w := hB₁.erase_isUndirectedConnected w ⟨r₁, hr₁_er⟩
      have hB₂w := hB₂.erase_isUndirectedConnected w ⟨r₂, hr₂_er⟩
      have hr₂₁_S : G.UndirConn S r₂ r₁ :=
        UndirConn.mono hP_sub (hP.props.2.2.2 r₁ hP.props.2.2.1).2.2.1
      refine isUndirectedConnected_of_anchor
        ((erase_subset w U).trans (union_subset (union_subset hB₁.1.1 hB₂.1.1) hP.props.1))
        (hsub₁ hr₁_er) (fun x hx ↦ ?_)
      rcases mem_erase.mp hx with ⟨hxw, hxU⟩
      rcases mem_union.mp hxU with hxB | hxP
      · rcases mem_union.mp hxB with hx1 | hx2
        · exact UndirConn.mono hsub₁ (hB₁w.2.2 r₁ hr₁_er x (mem_erase.mpr ⟨hxw, hx1⟩))
        · exact hr₂₁_S.symm.trans
            (UndirConn.mono hsub₂ (hB₂w.2.2 r₂ hr₂_er x (mem_erase.mpr ⟨hxw, hx2⟩)))
      · rcases hP.upath_erase w x (mem_erase.mpr ⟨hxw, hxP⟩) with h2 | h1
        · exact hr₂₁_S.symm.trans (UndirConn.mono hsubP h2)
        · exact UndirConn.mono hsubP h1
    · have hu_er₁ : u ∈ B₁.erase w := mem_erase.mpr ⟨Ne.symm hwu, huB₁⟩
      have hu_er₂ : u ∈ B₂.erase w := mem_erase.mpr ⟨Ne.symm hwu, huB₂⟩
      have hB₁w := hB₁.erase_isUndirectedConnected w ⟨u, hu_er₁⟩
      have hB₂w := hB₂.erase_isUndirectedConnected w ⟨u, hu_er₂⟩
      refine isUndirectedConnected_of_anchor
        ((erase_subset w U).trans (union_subset (union_subset hB₁.1.1 hB₂.1.1) hP.props.1))
        (hsub₁ hu_er₁) (fun x hx ↦ ?_)
      rcases mem_erase.mp hx with ⟨hxw, hxU⟩
      rcases mem_union.mp hxU with hxB | hxP
      · rcases mem_union.mp hxB with hx1 | hx2
        · exact UndirConn.mono hsub₁ (hB₁w.2.2 u hu_er₁ x (mem_erase.mpr ⟨hxw, hx1⟩))
        · exact UndirConn.mono hsub₂ (hB₂w.2.2 u hu_er₂ x (mem_erase.mpr ⟨hxw, hx2⟩))
      · rcases hP.upath_erase w x (mem_erase.mpr ⟨hxw, hxP⟩) with h2 | h1
        · have hr₂_er : r₂ ∈ B₂.erase w :=
            mem_erase.mpr ⟨(mem_erase.mp (h2.fst_mem (mem_erase.mpr ⟨hxw, hxP⟩))).1, hr₂B₂⟩
          exact (UndirConn.mono hsub₂ (hB₂w.2.2 u hu_er₂ r₂ hr₂_er)).trans
            (UndirConn.mono hsubP h2)
        · have hr₁_er : r₁ ∈ B₁.erase w :=
            mem_erase.mpr ⟨(mem_erase.mp (h1.fst_mem (mem_erase.mpr ⟨hxw, hxP⟩))).1, hr₁B₁⟩
          exact (UndirConn.mono hsub₁ (hB₁w.2.2 u hu_er₁ r₁ hr₁_er)).trans
            (UndirConn.mono hsubP h1)

/-- Every level-1 network has a closed clustering system (`\cite[Thm~8]{Hellmuth2023}`). -/
theorem IsLevelOne.isClosedClusterFamily [DecidableEq V] {N : DAG V} (hL1 : N.IsLevelOne) :
    IsClosedClusterFamily N.leaves N.clusters := by
  refine ⟨hL1.1.isClusterFamily_clusters, fun A hA B hB ⟨x, hxAB⟩ ↦ ?_⟩
  rcases mem_clusters.mp hA with ⟨u, huV, rfl⟩
  rcases mem_clusters.mp hB with ⟨v, hvV, rfl⟩
  by_cases huv : N.Anc u v
  · exact (inter_eq_left.mpr (N.cluster_mono huv)).symm ▸ mem_clusters.mpr ⟨u, huV, rfl⟩
  · by_cases hvu : N.Anc v u
    · exact (inter_eq_right.mpr (N.cluster_mono hvu)).symm ▸ mem_clusters.mpr ⟨v, hvV, rfl⟩
    · obtain ⟨W⟩ :=
        exists_commonDescBiconnected_of_isLevelOne_incomp hL1 huV hvV huv hvu hxAB
      have hEq : N.cluster u ∩ N.cluster v = N.cluster W.h := by
        refine Subset.antisymm (fun y hy ↦ mem_cluster.mpr
          ⟨(mem_cluster.mp (mem_inter.mp hy).1).1, W.desc_le y hy⟩)
          (subset_inter (N.cluster_mono W.hu) (N.cluster_mono W.hv))
      exact hEq ▸ mem_clusters.mpr ⟨W.h, W.h_mem, rfl⟩

/-- Every level-1 network satisfies property `(L)` (`\cite[Thm~8]{Hellmuth2023}`). -/
theorem IsLevelOne.hasPropertyL [DecidableEq V] {N : DAG V} (hL1 : N.IsLevelOne) :
    HasPropertyL N.clusters := by
  classical
  intro C₁ hC₁ C₂ hC₂ C₃ hC₃ hOv₁₂ hOv₁₃
  rcases mem_clusters.mp hC₁ with ⟨u, huV, rfl⟩
  rcases mem_clusters.mp hC₂ with ⟨v₂, hv₂V, rfl⟩
  rcases mem_clusters.mp hC₃ with ⟨v₃, hv₃V, rfl⟩
  have hincomp : ∀ {a b : V}, SetsOverlap (N.cluster a) (N.cluster b) →
      ¬ N.Anc a b ∧ ¬ N.Anc b a := fun {a b} hov ↦ by
    rw [setsOverlap_iff] at hov
    exact ⟨fun hab ↦ hov.2.1 (N.cluster_mono hab), fun hba ↦ hov.2.2 (N.cluster_mono hba)⟩
  rcases hincomp hOv₁₂ with ⟨huv₂, hv₂u⟩
  rcases hincomp hOv₁₃ with ⟨huv₃, hv₃u⟩
  rcases hOv₁₂.1 with ⟨x₂, hx₂⟩
  rcases hOv₁₃.1 with ⟨x₃, hx₃⟩
  obtain ⟨W₂⟩ := exists_commonDescBiconnected_of_isLevelOne_incomp hL1 huV hv₂V huv₂ hv₂u hx₂
  obtain ⟨W₃⟩ := exists_commonDescBiconnected_of_isLevelOne_incomp hL1 huV hv₃V huv₃ hv₃u hx₃
  have hC₁₂ : N.cluster u ∩ N.cluster v₂ = N.cluster W₂.h :=
    Subset.antisymm (fun y hy ↦ mem_cluster.mpr
      ⟨(mem_cluster.mp (mem_inter.mp hy).1).1, W₂.desc_le y hy⟩)
      (subset_inter (N.cluster_mono W₂.hu) (N.cluster_mono W₂.hv))
  have hC₁₃ : N.cluster u ∩ N.cluster v₃ = N.cluster W₃.h :=
    Subset.antisymm (fun y hy ↦ mem_cluster.mpr
      ⟨(mem_cluster.mp (mem_inter.mp hy).1).1, W₃.desc_le y hy⟩)
      (subset_inter (N.cluster_mono W₃.hu) (N.cluster_mono W₃.hv))
  suffices hh_eq : W₂.h = W₃.h by rw [hC₁₂, hC₁₃, hh_eq]
  have hru₂ : u ≠ W₂.r := fun heq ↦ hv₂u (heq ▸ W₂.r_lca.1.2)
  have hru₃ : u ≠ W₃.r := fun heq ↦ hv₃u (heq ▸ W₃.r_lca.1.2)
  have hstr₂ : N.StrictAnc W₂.h W₂.r :=
    ⟨N.anc_trans W₂.hu W₂.r_lca.1.1, fun heq ↦ hru₂ (N.anc_antisymm W₂.r_lca.1.1 (heq ▸ W₂.hu))⟩
  have hstr₃ : N.StrictAnc W₃.h W₃.r :=
    ⟨N.anc_trans W₃.hu W₃.r_lca.1.1, fun heq ↦ hru₃ (N.anc_antisymm W₃.r_lca.1.1 (heq ▸ W₃.hu))⟩
  by_cases hr₂₃ : N.Anc W₂.r W₃.r
  · obtain ⟨P₃₂, hP₃₂⟩ := exists_isPathSet_of_anc hr₂₃
    have hBicU : N.IsBiconnectedSet ((W₂.bic ∪ W₃.bic) ∪ P₃₂) :=
      W₂.bic_set.union_of_anc_path W₃.bic_set W₂.r_bic W₂.u_bic W₃.r_bic W₃.u_bic
        hru₂ hru₃ W₂.r_lca.1.1 hP₃₂
    exact hL1.eq_of_isBiconnectedSet_of_strictAnc hBicU
      (mem_union_left _ (mem_union_right _ W₃.r_bic))
      (mem_union_left _ (mem_union_left _ W₂.h_bic))
      (mem_union_left _ (mem_union_right _ W₃.h_bic))
      (N.strictAnc_of_strictAnc_of_anc hstr₂ hr₂₃) hstr₃ W₂.hyb W₃.hyb
  · by_cases hr₃₂ : N.Anc W₃.r W₂.r
    · obtain ⟨P₂₃, hP₂₃⟩ := exists_isPathSet_of_anc hr₃₂
      have hBicU : N.IsBiconnectedSet ((W₃.bic ∪ W₂.bic) ∪ P₂₃) :=
        W₃.bic_set.union_of_anc_path W₂.bic_set W₃.r_bic W₃.u_bic W₂.r_bic W₂.u_bic
          hru₃ hru₂ W₃.r_lca.1.1 hP₂₃
      exact hL1.eq_of_isBiconnectedSet_of_strictAnc hBicU
        (mem_union_left _ (mem_union_right _ W₂.r_bic))
        (mem_union_left _ (mem_union_right _ W₂.h_bic))
        (mem_union_left _ (mem_union_left _ W₃.h_bic))
        hstr₂ (N.strictAnc_of_strictAnc_of_anc hstr₃ hr₃₂) W₂.hyb W₃.hyb
    · exfalso
      let S_u := N.V.filter (fun w ↦ N.Anc u w ∧ N.Anc w W₂.r ∧ N.Anc w W₃.r)
      have hu_mem : u ∈ S_u :=
        mem_filter.mpr ⟨huV, N.anc_refl huV, W₂.r_lca.1.1, W₃.r_lca.1.1⟩
      obtain ⟨m, hm⟩ := N.exists_isMaximalIn (filter_subset _ _) ⟨u, hu_mem⟩
      rcases mem_filter.mp hm.1 with ⟨hmV, ⟨hum, hmr₂, hmr₃⟩⟩
      have hm_max : ∀ w, N.Anc w W₂.r → N.Anc w W₃.r → N.Anc m w → w = m := fun w hw2 hw3 hmw ↦
        hm.2 w (mem_filter.mpr ⟨hw2.1, N.anc_trans hum hmw, hw2, hw3⟩) hmw
      have hstr_mr₂ : N.StrictAnc m W₂.r := ⟨hmr₂, fun heq ↦ hr₂₃ (heq ▸ hmr₃)⟩
      have hstr_mr₃ : N.StrictAnc m W₃.r := ⟨hmr₃, fun heq ↦ hr₃₂ (heq ▸ hmr₂)⟩
      have hhyb_m : N.IsHybrid m := isHybrid_of_maximal_common_desc hmV hstr_mr₂ hstr_mr₃ hm_max
      obtain ⟨R₂_m, hR₂_m⟩ := exists_isPathSet_of_anc hmr₂
      obtain ⟨M_u, hM_u⟩ := exists_isPathSet_of_anc hum
      obtain ⟨P_uh, hP_uh⟩ := exists_isPathSet_of_anc W₂.hu
      obtain ⟨R₂_v, hR₂_v⟩ := exists_isPathSet_of_anc W₂.r_lca.1.2
      obtain ⟨P_vh, hP_vh⟩ := exists_isPathSet_of_anc W₂.hv
      have hP_left : N.IsPathSet W₂.r W₂.h ((R₂_m ∪ M_u) ∪ P_uh) :=
        (hR₂_m.trans hM_u).trans hP_uh
      have hP_right : N.IsPathSet W₂.r W₂.h (R₂_v ∪ P_vh) :=
        hR₂_v.trans hP_vh
      have hLR_disj : ∀ z, z ∈ (R₂_m ∪ M_u) ∪ P_uh → z ∈ R₂_v ∪ P_vh →
          z = W₂.r ∨ z = W₂.h := by
        intro z hzL hzR
        rcases mem_union.mp hzL with hzRM | hzP_uh
        · rcases mem_union.mp hzRM with hzR₂_m | hzM_u
          · have hzm : N.Anc m z := (hR₂_m.props.2.2.2 z hzR₂_m).1
            have hzr₂ : N.Anc z W₂.r := (hR₂_m.props.2.2.2 z hzR₂_m).2.1
            have hzu : N.Anc u z := N.anc_trans hum hzm
            rcases mem_union.mp hzR with hzR₂_v | hzP_vh
            · exact Or.inl (W₂.r_lca.2 z ⟨hzu, (hR₂_v.props.2.2.2 z hzR₂_v).1⟩ hzr₂)
            · exact (huv₂ (N.anc_trans hzu (hP_vh.props.2.2.2 z hzP_vh).2.1)).elim
          · have hzu : N.Anc u z := (hM_u.props.2.2.2 z hzM_u).1
            have hzm : N.Anc z m := (hM_u.props.2.2.2 z hzM_u).2.1
            rcases mem_union.mp hzR with hzR₂_v | hzP_vh
            · exact Or.inl (W₂.r_lca.2 z ⟨hzu, (hR₂_v.props.2.2.2 z hzR₂_v).1⟩
                (N.anc_trans hzm hmr₂))
            · exact (huv₂ (N.anc_trans hzu (hP_vh.props.2.2.2 z hzP_vh).2.1)).elim
        · rcases mem_union.mp hzR with hzR₂_v | hzP_vh
          · exact (hv₂u (N.anc_trans (hR₂_v.props.2.2.2 z hzR₂_v).1
              (hP_uh.props.2.2.2 z hzP_uh).2.1)).elim
          · exact Or.inr (W₂.h_max z (hP_uh.props.2.2.2 z hzP_uh).2.1
              (hP_vh.props.2.2.2 z hzP_vh).2.1 (hP_uh.props.2.2.2 z hzP_uh).1)
      have hBic_left : N.IsBiconnectedSet (((R₂_m ∪ M_u) ∪ P_uh) ∪ (R₂_v ∪ P_vh)) :=
        isBiconnectedSet_union_of_isPathSet hP_left hP_right hstr₂.2.symm hLR_disj
      have hm_eq_h : m = W₂.h :=
        hL1.eq_of_isBiconnectedSet_of_strictAnc hBic_left
          (mem_union_left _ hP_left.props.2.1)
          (mem_union_left _ (mem_union_left _ (mem_union_left _ hR₂_m.props.2.2.1)))
          (mem_union_left _ hP_left.props.2.2.1)
          hstr_mr₂ hstr₂ hhyb_m W₂.hyb
      have hhu_str : N.StrictAnc W₂.h u :=
        ⟨W₂.hu, fun heq ↦ huv₂ (heq ▸ W₂.hv)⟩
      exact hhu_str.2 (N.anc_antisymm W₂.hu (hm_eq_h ▸ hum))

/-- A regular DAG $N$ is a network if and only if $\mathrm{leaves}(N) \in \mathfrak{C}(N)$. -/
theorem IsRegular.isNetwork_iff_leaves_mem_clusters {N : DAG V} (hreg : N.IsRegular) :
    N.IsNetwork ↔ N.leaves ∈ N.clusters := by
  refine ⟨fun hN ↦ hN.isClusterFamily_clusters.2.2.2, fun hL ↦ ?_⟩
  rcases mem_clusters.mp hL with ⟨ρ, hρV, hρC⟩
  have hanc_all : ∀ v ∈ N.V, N.Anc v ρ := fun v hvV ↦
    (hreg.anc_iff_cluster_subset hvV hρV).mpr (hρC ▸ N.cluster_subset_leaves v)
  have hρ_root : ρ ∈ N.roots := by
    rw [mem_roots, isRoot_iff]
    refine ⟨hρV, fun p hpρ ↦ ?_⟩
    exact (N.strictAnc_of_mem_E hpρ).2
      (N.anc_antisymm (N.anc_of_mem_E hpρ) (hanc_all p (N.fst_mem_V hpρ)))
  have hroots_eq : N.roots = {ρ} := by
    ext r
    rw [mem_singleton]
    refine ⟨fun hr ↦ ?_, fun hr ↦ hr ▸ hρ_root⟩
    rcases isRoot_iff.mp (mem_roots.mp hr) with ⟨hrV, hno_in⟩
    rcases ReflTransGen.cases_tail (hanc_all r hrV).2.2 with rfl | ⟨p, hpρ, hpr⟩
    · rfl
    · exact (hno_in p hpr).elim
  rw [isNetwork_def, hroots_eq, card_singleton]

end DAG
end LevelOneNetworks
end Papers.arxiv_2606_16963
