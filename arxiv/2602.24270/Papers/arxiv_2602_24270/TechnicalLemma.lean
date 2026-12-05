module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Bourneuf, Gwenaël Joret, Piotr
   Micek, Martin Milanič, Michał Pilipczuk, "Tree decompositions whose trees are subgraphs: An
   application of Simon's factorization", arXiv:2602.24270 (v1),
   https://arxiv.org/abs/2602.24270. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.SimonFactorization
public import Papers.arxiv_2602_24270.Abstraction
public import Papers.arxiv_2602_24270.ForestDecomposition

/-!
# Main Technical Lemma via Simon's Factorization

Formalizes the word-abstraction identity, binary step, the five claims of the unranked step, and
`cmp(G - X) ≤ 3k · h - 1` on representatives of `I_w` from `arXiv:2602.24270v1` under standard
Lean axioms.

## Main declarations
* `abstractionHom_evalInterfaceWord_eq_eval`, `externalNeighborSet_glue_induce_diff_subset`,
  `binary_glue_complexity_le`, `unranked_abstraction_eq`, `unranked_prefix_abstraction_eq`,
  `unranked_mem_leftSet_inter_rightSet`, `unrankedCut`, `unrankedPart`,
  `unrankedCut_diff_leftSet_subset`, `unrankedPart_pairwise_disjoint`,
  `iUnion_unrankedPart_eq_verts_diff`, `unranked_isNearPartition`, `unranked_adj_mem_consecutive`.
* `unrankedPairForest`, `unrankedForest`, `unrankedBag`, `unrankedForest_isAcyclic`,
  `unranked_isSuitableForestDecomposition`, `unranked_isSuitableForestDecompositionOfWidthLe`,
  `unranked_complexity_induce_diff_leftSet_le`, `unranked_complexity_induce_diff_le`,
  `complexity_induce_compl_le_of_represents`.

## Source correspondence
`main.tex` (`arXiv:2602.24270v1`): `\label{lem:abst-Iw-is-w}`, and
`\label{claim:suitable-forest-decompostition}`.

## Formalization Notes
* In the binary step of `\label{lem:technical}` (lines 661–676 of `arXiv:2602.24270v1`), `G - X`
  induced on `V(G_1) \ X_1` can contain edges from `G_2` inside `X_2 \ X = (R_1 ∩ L_2) \ X`;
  `binary_glue_complexity_le` lifts suitable forest decompositions from `G_1[V(G_1) \ X]` and
  `G_2[V(G_2) \ X_2]` and covers `X_2 \ X` edges via maximal acyclic reachability in `G - X`.
* In `\label{claim:F-is-a-forest}` and `\label{claim:suitable-forest-decompostition}` (lines
  821–958 of `arXiv:2602.24270v1`), `G_{j+1}` can contain edges inside `X_{j+1} \ L_1 ⊆ V_j`
  absent from `G_j`; `unrankedPairForest` takes a maximal acyclic extension of `F_j ⊔ F_{j+1}`
  inside all of `G_{j+1}[V_j ∪ V_{j+1}]`, covering both cross-edges and `X_{j+1} \ L_1` edges.
-/

public section
namespace Papers.arxiv_2602_24270
open SimpleGraph
/-! ### Word Abstraction Identity and Ambient Lift Helpers -/
/-- For every nonempty word `w` over `Abstraction k`, `abstractionHom (evalInterfaceWord w)`
equals the semigroup evaluation `FreeSemigroup.eval w` in `Abstraction k`. -/
theorem abstractionHom_evalInterfaceWord_eq_eval {k : ℕ} (w : FreeSemigroup (Abstraction k)) :
    abstractionHom (evalInterfaceWord w) = FreeSemigroup.eval w := by
  rw [abstractionHom_evalInterfaceWord, FreeSemigroup.eval_apply]
/-- Lift a simple graph `F` on vertex subtype `S : Set U` to the ambient vertex type `U`. -/
def liftSetGraph {U : Type*} {S : Set U} (F : SimpleGraph S) : SimpleGraph U where
  Adj u v := ∃ (hu : u ∈ S) (hv : v ∈ S), F.Adj ⟨u, hu⟩ ⟨v, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ F.loopless.irrefl _ hadj⟩
/-- Definitional expansion of `liftSetGraph`. -/
theorem liftSetGraph_def {U : Type*} {S : Set U} (F : SimpleGraph S) :
    (liftSetGraph F).Adj = fun u v ↦ ∃ (hu : u ∈ S) (hv : v ∈ S), F.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by rfl
/-- Adjacency characterization for `liftSetGraph`. -/
@[simp, grind =] theorem liftSetGraph_adj {U : Type*} {S : Set U} {F : SimpleGraph S} {u v : U} :
    (liftSetGraph F).Adj u v ↔ ∃ (hu : u ∈ S), ∃ (hv : v ∈ S), F.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by rfl
/-- Restrict a simple graph `G` on `U` to edges whose endpoints both belong to `S : Set U`. -/
def restrictGraph {U : Type*} (G : SimpleGraph U) (S : Set U) : SimpleGraph U where
  Adj u v := u ∈ S ∧ v ∈ S ∧ G.Adj u v; symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ G.loopless.irrefl _ h⟩
/-- Definitional expansion of `restrictGraph`. -/
theorem restrictGraph_def {U : Type*} (G : SimpleGraph U) (S : Set U) :
    (restrictGraph G S).Adj = fun u v ↦ u ∈ S ∧ v ∈ S ∧ G.Adj u v := by rfl
/-- Adjacency characterization for `restrictGraph`. -/
@[simp, grind =] theorem restrictGraph_adj {U : Type*} {G : SimpleGraph U} {S : Set U} {u v : U} :
    (restrictGraph G S).Adj u v ↔ u ∈ S ∧ v ∈ S ∧ G.Adj u v := by rfl
private lemma walk_support_mem {V : Type*} (G : SimpleGraph V) (P : V → Prop)
    (hstep : ∀ ⦃a b : V⦄, G.Adj a b → P b) :
    ∀ {x y : V} (p : G.Walk x y), P x → ∀ z ∈ p.support, P z
  | _, _, .nil, hx, _, hz => (List.mem_singleton.mp hz) ▸ hx
  | _, _, .cons hadj q, hx, z, hz =>
    (List.mem_cons.mp hz).elim (· ▸ hx) (walk_support_mem G P hstep q (hstep hadj) z)
private lemma ncard_subtype_le_of_image_subset {U : Type*} [Finite U] {S T : Set U}
    {A : Set S} {B : Set T} (hsub : Subtype.val '' A ⊆ Subtype.val '' B) : A.ncard ≤ B.ncard :=
  ((Set.ncard_image_of_injective A Subtype.coe_injective).symm.trans_le
    (Set.ncard_le_ncard hsub)).trans_eq (Set.ncard_image_of_injective B Subtype.coe_injective)
private lemma ncard_lift_bag_eq {U : Type*} {S T : Set U} (hTS : T ⊆ S) (W : Set T) :
    ({y : S | ∃ hy : (y : U) ∈ T, ⟨y.1, hy⟩ ∈ W}).ncard = W.ncard := by
  have himg : {y : S | ∃ hy : (y : U) ∈ T, ⟨y.1, hy⟩ ∈ W} =
      (fun y : T ↦ (⟨y.1, hTS y.2⟩ : S)) '' W := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨hy, hm⟩ ↦ ⟨⟨y.1, hy⟩, hm, Subtype.ext rfl⟩, fun ⟨z, hz, heq⟩ ↦
      let hyz : y.1 = z.1 := (Subtype.mk.inj heq).symm
      ⟨hyz ▸ z.2, by convert hz using 1; exact Subtype.ext hyz⟩⟩
  rw [himg, Set.ncard_image_of_injective _ fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)]
private lemma liftSetGraph_adj_mem {U : Type*} {S : Set U} {F : SimpleGraph S} {u v : U}
    (h : (liftSetGraph F).Adj u v) : u ∈ S ∧ v ∈ S := let ⟨hu, hv, _⟩ := h; ⟨hu, hv⟩
private lemma liftSetGraph_le_of_le_induce {U : Type*} {S : Set U} {G : SimpleGraph U}
    {F : SimpleGraph S} (hle : F ≤ G.induce S) : liftSetGraph F ≤ G := fun _ _ ⟨_, _, h⟩ ↦ hle h
private lemma liftSetGraph_isAcyclic {U : Type*} {S : Set U} {F : SimpleGraph S}
    (hF : F.IsAcyclic) : (liftSetGraph F).IsAcyclic := fun _ c hc ↦
  let hm := walk_support_mem (liftSetGraph F) (· ∈ S) (fun _ _ h ↦ (liftSetGraph_adj_mem h).2)
    c (liftSetGraph_adj_mem (c.adj_snd hc.not_nil)).1
  let φ : (liftSetGraph F).induce S →g F := ⟨id, fun ⟨_, _, h⟩ ↦ h⟩; hF ((c.induce S hm).map φ)
    ((Walk.IsCycle.of_map ((Walk.map_induce c hm).symm ▸ hc)).map Function.injective_id)
private lemma walk_edges_mem_left_of_disjoint {U : Type*} {A B : Set U} (hd : Disjoint A B)
    {H₁ H₂ : SimpleGraph U} (hA : ∀ ⦃u v : U⦄, H₁.Adj u v → u ∈ A ∧ v ∈ A)
    (hB : ∀ ⦃u v : U⦄, H₂.Adj u v → u ∈ B ∧ v ∈ B) :
    ∀ {x y : U} (p : (H₁ ⊔ H₂).Walk x y), x ∈ A → ∀ e ∈ p.edges, e ∈ H₁.edgeSet
  | _, _, .nil, _, _, he => by simp at he
  | _, _, .cons hadj q, hx, e, he => hadj.elim (fun h₁ ↦ (List.mem_cons.mp he).elim (· ▸ h₁)
      (walk_edges_mem_left_of_disjoint hd hA hB q (hA h₁).2 e))
    fun h₂ ↦ (hd.le_bot ⟨hx, (hB h₂).1⟩).elim
private lemma isAcyclic_sup_of_disjoint_support {U : Type*} {S T : Set U} (hd : Disjoint S T)
    {G₁ G₂ : SimpleGraph U} (h₁ : ∀ ⦃u v : U⦄, G₁.Adj u v → u ∈ S ∧ v ∈ S)
    (h₂ : ∀ ⦃u v : U⦄, G₂.Adj u v → u ∈ T ∧ v ∈ T)
    (ha₁ : G₁.IsAcyclic) (ha₂ : G₂.IsAcyclic) : (G₁ ⊔ G₂).IsAcyclic := by
  intro v c hc; rcases c.adj_snd hc.not_nil with hadj₁ | hadj₂
  · have h := walk_edges_mem_left_of_disjoint hd h₁ h₂ c (h₁ hadj₁).1
    exact ha₁ (c.transfer G₁ h) (hc.transfer h)
  · let e : G₁ ⊔ G₂ ≃g G₂ ⊔ G₁ := { toEquiv := Equiv.refl U, map_rel_iff' := or_comm }
    have h := walk_edges_mem_left_of_disjoint hd.symm h₂ h₁ (c.map e.toHom) (h₂ hadj₂).1
    exact ha₂ ((c.map e.toHom).transfer G₂ h) ((hc.map e.injective).transfer h)
private lemma reachable_of_mem_walk_support {V : Type*} {F : SimpleGraph V} :
    ∀ {u v w : V} (p : F.Walk u v), w ∈ p.support → F.Reachable u w
  | _, _, _, .nil, hw => (List.mem_singleton.mp hw) ▸ .refl _
  | _, _, _, .cons hadj q, hw => (List.mem_cons.mp hw).elim (· ▸ .refl _) fun h ↦
      hadj.reachable.trans (reachable_of_mem_walk_support q h)
private lemma preconnected_induce_reachable_set {V : Type*} (F : SimpleGraph V) (u : V) :
    (F.induce {x : V | F.Reachable x u}).Preconnected := fun ⟨_, hx⟩ ⟨_, hy⟩ ↦
  let ⟨p⟩ := hx.trans hy.symm
  ⟨p.induce _ fun _ hz ↦ (reachable_of_mem_walk_support p hz).symm.trans hx⟩
private lemma preconnected_induce_union_of_inter {V : Type*} {F : SimpleGraph V} {S T : Set V}
    (hS : (F.induce S).Preconnected) (hT : (F.induce T).Preconnected) {u : V}
    (huS : u ∈ S) (huT : u ∈ T) : (F.induce (S ∪ T)).Preconnected := by
  have mapL {a b} (ha : a ∈ S) (hb : b ∈ S) :=
    (hS ⟨_, ha⟩ ⟨_, hb⟩).map (F.induceHomOfLE (s' := S ∪ T) Set.subset_union_left).toHom
  have mapR {a b} (ha : a ∈ T) (hb : b ∈ T) :=
    (hT ⟨_, ha⟩ ⟨_, hb⟩).map (F.induceHomOfLE (s' := S ∪ T) Set.subset_union_right).toHom
  rintro ⟨x, hx | hx⟩ ⟨y, hy | hy⟩; exacts [mapL hx hy, (mapL hx huS).trans (mapR huT hy),
    (mapR hx huT).trans (mapL huS hy), mapR hx hy]
/-! ### Binary Gluing Step -/

/-- In the glued graph `𝔾₁ ⊕ 𝔾₂` with `X ⊆ L₁`, every vertex of `G - X` outside
`V(G₂) \ (R₁ ∩ L₂)` adjacent to `V(G₂) \ (R₁ ∩ L₂)` belongs to `R₁ ∩ L₂`. -/
theorem externalNeighborSet_glue_induce_diff_subset {k : ℕ} {U : Type*}
    {𝔾₁ 𝔾₂ : SubInterfaceGraph k U} (hcomp : AreCompatible 𝔾₁ 𝔾₂) {X : Set U} :
    let H := (𝔾₁.glue 𝔾₂ hcomp).graph.induce ((𝔾₁.glue 𝔾₂ hcomp).verts \ X)
    let B : Set ((𝔾₁.glue 𝔾₂ hcomp).verts \ X : Set U) :=
      {x | (x : U) ∈ 𝔾₂.verts \ (𝔾₁.rightSet ∩ 𝔾₂.leftSet)}
    externalNeighborSet H B ⊆ {x | (x : U) ∈ 𝔾₁.rightSet ∩ 𝔾₂.leftSet} := by
  intro H B x hx; obtain ⟨hxB, y, hyB, hadj⟩ := mem_externalNeighborSet_iff.mp hx
  have hy₁ : (y : U) ∉ 𝔾₁.verts := fun h ↦
    hyB.2 (hcomp.verts_inter_eq_right_inter_left ▸ ⟨h, hyB.1⟩)
  have hsup : (𝔾₁.graph ⊔ 𝔾₂.graph).Adj (x : U) (y : U) := by
    simpa [H, SubInterfaceGraph.glue_graph] using hadj
  have hx₂ := (𝔾₂.adj_mem_verts (hsup.resolve_left fun h₁ ↦ hy₁ (𝔾₁.adj_mem_verts h₁).2)).1
  by_contra hx_not_X₂; exact hxB ⟨hx₂, hx_not_X₂⟩
/-- Binary gluing complexity bound: if `𝔾₁` and `𝔾₂` are compatible finite ambient `k`-interface
graphs and `X ⊆ L₁`, then `cmp((G₁ ⊕ G₂) - X)` is at most
`max (cmp(G₁ - X)) (cmp(G₂ - (R₁ ∩ L₂))) + k`. -/
theorem binary_glue_complexity_le {k : ℕ} {U : Type*} [Finite U]
    {𝔾₁ 𝔾₂ : SubInterfaceGraph k U} (hcomp : AreCompatible 𝔾₁ 𝔾₂) {X : Set U}
    (hX : X ⊆ 𝔾₁.leftSet) : let X₂ := 𝔾₁.rightSet ∩ 𝔾₂.leftSet; let 𝔾 := 𝔾₁.glue 𝔾₂ hcomp
    complexity (𝔾.graph.induce (𝔾.verts \ X)) ≤ max (complexity (𝔾₁.graph.induce (𝔾₁.verts \ X)))
      (complexity (𝔾₂.graph.induce (𝔾₂.verts \ X₂))) + k := by
  classical
  intro X₂ 𝔾; dsimp only [X₂, 𝔾]
  let A : Set U := 𝔾₁.verts \ X; let B : Set U := 𝔾₂.verts \ (𝔾₁.rightSet ∩ 𝔾₂.leftSet)
  let S : Set U := (𝔾₁.glue 𝔾₂ hcomp).verts \ X
  change complexity ((𝔾₁.glue 𝔾₂ hcomp).graph.induce S) ≤
    max (complexity (𝔾₁.graph.induce A)) (complexity (𝔾₂.graph.induce B)) + k
  have hinter := hcomp.verts_inter_eq_right_inter_left
  have hdAB : Disjoint A B := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 (hinter ▸ ⟨h₁.1, h₂.1⟩)
  have hAB_eq : A ∪ B = S := by
    ext u; simp only [A, B, S, SubInterfaceGraph.glue_verts, Set.mem_union, Set.mem_sdiff]
    refine ⟨fun h ↦ h.elim (fun ⟨h₁, hX'⟩ ↦ ⟨Or.inl h₁, hX'⟩)
      (fun ⟨h₂, hX₂⟩ ↦ ⟨Or.inr h₂, fun huX ↦ hX₂ (hinter ▸ ⟨𝔾₁.leftSet_subset (hX huX), h₂⟩)⟩),
      fun ⟨hu, huX⟩ ↦ hu.elim (fun h₁ ↦ Or.inl ⟨h₁, huX⟩) fun h₂ ↦ ?_⟩
    by_cases huX₂ : u ∈ 𝔾₁.rightSet ∩ 𝔾₂.leftSet
    exacts [Or.inl ⟨𝔾₁.rightSet_subset huX₂.1, huX⟩, Or.inr ⟨h₂, huX₂⟩]
  have hAS : A ⊆ S := hAB_eq ▸ Set.subset_union_left
  have hBS : B ⊆ S := hAB_eq ▸ Set.subset_union_right
  have hmemB {x : U} (hxS : x ∈ S) (hxA : x ∉ A) : x ∈ B :=
    (hAB_eq.symm ▸ hxS : _ ∈ A ∪ B).resolve_left hxA
  obtain ⟨FA, WA, hFA_raw⟩ :=
    exists_isSuitableForestDecompositionOfWidthLe_complexity (𝔾₁.graph.induce A)
  obtain ⟨FB, WB, hFB_raw⟩ :=
    exists_isSuitableForestDecompositionOfWidthLe_complexity (𝔾₂.graph.induce B)
  obtain ⟨hFA, hFA_card⟩ := isSuitableForestDecompositionOfWidthLe_iff.mp hFA_raw
  obtain ⟨hFB, hFB_card⟩ := isSuitableForestDecompositionOfWidthLe_iff.mp hFB_raw
  let H : SimpleGraph S := (𝔾₁.glue 𝔾₂ hcomp).graph.induce S
  have hH₀_le : (liftSetGraph FA ⊔ liftSetGraph FB).induce S ≤ H := fun x y hadj ↦ by
    simpa [H, SubInterfaceGraph.glue_graph] using hadj.imp
      (fun h ↦ liftSetGraph_le_of_le_induce hFA.le h)
      (fun h ↦ liftSetGraph_le_of_le_induce hFB.le h)
  obtain ⟨F, hH₀F, hFH, hFacyc, hreach⟩ := exists_isAcyclic_le_and_reachable hH₀_le
    ((isAcyclic_sup_of_disjoint_support hdAB (fun _ _ ↦ liftSetGraph_adj_mem)
      (fun _ _ ↦ liftSetGraph_adj_mem)
      (liftSetGraph_isAcyclic hFA.isForestDecomposition.isAcyclic)
      (liftSetGraph_isAcyclic hFB.isForestDecomposition.isAcyclic)).induce S)
  let K : Set S := {z : S | (z : U) ∈ (𝔾₁.rightSet ∩ 𝔾₂.leftSet) \ X}
  let baseBag (x : S) : Set S :=
    if hxA : (x : U) ∈ A then {y : S | ∃ hyA : (y : U) ∈ A, ⟨y.1, hyA⟩ ∈ WA ⟨x.1, hxA⟩}
    else {y : S | ∃ hyB : (y : U) ∈ B, ⟨y.1, hyB⟩ ∈ WB ⟨x.1, hmemB x.2 hxA⟩}
  let W (x : S) : Set S := baseBag x ∪ {z ∈ K | F.Reachable x z}
  have hself (u : S) : u ∈ baseBag u := by
    by_cases huA : (u : U) ∈ A <;> simp only [baseBag, huA, ↓reduceDIte]
    exacts [⟨huA, hFA.mem_self ⟨u.1, huA⟩⟩, ⟨hmemB u.2 huA, hFB.mem_self _⟩]
  have hFA_F {a b : A} (h : FA.Adj a b) : F.Adj ⟨a.1, hAS a.2⟩ ⟨b.1, hAS b.2⟩ :=
    hH₀F (Or.inl ⟨a.2, b.2, h⟩)
  have hFB_F {a b : B} (h : FB.Adj a b) : F.Adj ⟨a.1, hBS a.2⟩ ⟨b.1, hBS b.2⟩ :=
    hH₀F (Or.inr ⟨a.2, b.2, h⟩)
  have pre_sub {T : Set U} (hTS : T ⊆ S) {GT FT : SimpleGraph T} {WT : T → Set T}
      (hFT : ∀ {a b : T}, FT.Adj a b → F.Adj ⟨a.1, hTS a.2⟩ ⟨b.1, hTS b.2⟩)
      (hT : IsForestDecomposition GT FT WT) (y : T) :
      (F.induce {x : S | ∃ hx : x.1 ∈ T, y ∈ WT ⟨x.1, hx⟩}).Preconnected := by
    rintro ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩
    let φ : FT.induce {w : T | y ∈ WT w} →g F.induce {x : S | ∃ hx : x.1 ∈ T, y ∈ WT ⟨x.1, hx⟩} :=
      ⟨fun z ↦ ⟨⟨z.1.1, hTS z.1.2⟩, z.1.2, z.2⟩, fun h ↦ hFT h⟩
    exact (hT.preconnected_fiber y ⟨⟨x₁.1, hx₁⟩, h₁⟩ ⟨⟨x₂.1, hx₂⟩, h₂⟩).map φ
  have hsuit : IsSuitableForestDecomposition H F W := by
    rw [isSuitableForestDecomposition_iff, isForestDecomposition_iff]
    refine ⟨⟨hFacyc, Set.eq_univ_of_forall fun u ↦ Set.mem_iUnion.mpr ⟨u, Or.inl (hself u)⟩,
      fun u v hadj ↦ ?_, fun u ↦ ?_⟩, hFH, fun u ↦ Or.inl (hself u)⟩
    · rcases (by simpa [H, SubInterfaceGraph.glue_graph] using hadj :
          (𝔾₁.graph ⊔ 𝔾₂.graph).Adj u.1 v.1) with h₁ | h₂
      · have huA : u.1 ∈ A := ⟨(𝔾₁.adj_mem_verts h₁).1, u.2.2⟩
        have hvA : v.1 ∈ A := ⟨(𝔾₁.adj_mem_verts h₁).2, v.2.2⟩; obtain ⟨z, hzu, hzv⟩ :=
          hFA.isForestDecomposition.exists_bag_of_adj (u := ⟨u.1, huA⟩) (v := ⟨v.1, hvA⟩) h₁
        refine ⟨⟨z.1, hAS z.2⟩, Or.inl ?_, Or.inl ?_⟩ <;> simp only [baseBag, z.2, ↓reduceDIte]
        exacts [⟨huA, hzu⟩, ⟨hvA, hzv⟩]
      · by_cases huX₂ : u.1 ∈ 𝔾₁.rightSet ∩ 𝔾₂.leftSet <;>
          by_cases hvX₂ : v.1 ∈ 𝔾₁.rightSet ∩ 𝔾₂.leftSet
        · exact ⟨u, Or.inl (hself u), Or.inr ⟨⟨hvX₂, v.2.2⟩, hreach u v hadj.reachable⟩⟩
        · exact ⟨v, Or.inr ⟨⟨huX₂, u.2.2⟩, hreach v u hadj.symm.reachable⟩, Or.inl (hself v)⟩
        · exact ⟨u, Or.inl (hself u), Or.inr ⟨⟨hvX₂, v.2.2⟩, hreach u v hadj.reachable⟩⟩
        · have huB : u.1 ∈ B := ⟨(𝔾₂.adj_mem_verts h₂).1, huX₂⟩
          have hvB : v.1 ∈ B := ⟨(𝔾₂.adj_mem_verts h₂).2, hvX₂⟩; obtain ⟨z, hzu, hzv⟩ :=
            hFB.isForestDecomposition.exists_bag_of_adj (u := ⟨u.1, huB⟩) (v := ⟨v.1, hvB⟩) h₂
          have hznA : z.1 ∉ A := Set.disjoint_right.mp hdAB z.2
          refine ⟨⟨z.1, hBS z.2⟩, Or.inl ?_, Or.inl ?_⟩ <;> simp only [baseBag, hznA, ↓reduceDIte]
          exacts [⟨huB, hzu⟩, ⟨hvB, hzv⟩]
    · by_cases huK : u ∈ K
      · have hfib : {x : S | u ∈ W x} = {x : S | F.Reachable x u} := by
          ext x; simp only [Set.mem_ofPred_eq, W, Set.mem_union]
          refine ⟨fun hux ↦ hux.elim (fun hbase ↦ ?_) And.right, fun hrx ↦ Or.inr ⟨huK, hrx⟩⟩
          have huA : u.1 ∈ A := ⟨𝔾₁.rightSet_subset huK.1.1, huK.2⟩
          by_cases hxA : x.1 ∈ A <;> simp only [baseBag, hxA, ↓reduceDIte] at hbase
          · let φ : FA.induce {w : A | ⟨u.1, huA⟩ ∈ WA w} →g F :=
              ⟨fun z ↦ ⟨z.1.1, hAS z.1.2⟩, fun h ↦ hFA_F h⟩
            exact (hFA.isForestDecomposition.preconnected_fiber ⟨u.1, huA⟩
              ⟨⟨x.1, hxA⟩, hbase.2⟩ ⟨⟨u.1, huA⟩, hFA.mem_self _⟩).map φ
          · exact (Set.disjoint_left.mp hdAB huA hbase.1).elim
        exact hfib ▸ preconnected_induce_reachable_set F u
      · by_cases huA : u.1 ∈ A
        · have hfib :
              {x : S | u ∈ W x} = {x : S | ∃ hx : x.1 ∈ A, ⟨u.1, huA⟩ ∈ WA ⟨x.1, hx⟩} := by
            ext x; refine ⟨fun h ↦ h.elim (fun hb ↦ ?_) fun ⟨hK, _⟩ ↦ (huK hK).elim,
              fun ⟨hx, hm⟩ ↦ Or.inl (by simp only [baseBag, hx, ↓reduceDIte]; exact ⟨huA, hm⟩)⟩
            by_cases hx : x.1 ∈ A <;> simp only [baseBag, hx, ↓reduceDIte] at hb
            exacts [⟨hx, hb.2⟩, (Set.disjoint_left.mp hdAB huA hb.1).elim]
          exact hfib ▸ pre_sub hAS hFA_F hFA.isForestDecomposition ⟨u.1, huA⟩
        · have huB : u.1 ∈ B := hmemB u.2 huA
          have hfib :
              {x : S | u ∈ W x} = {x : S | ∃ hx : x.1 ∈ B, ⟨u.1, huB⟩ ∈ WB ⟨x.1, hx⟩} := by
            ext x; refine ⟨fun h ↦ h.elim (fun hb ↦ ?_) fun ⟨hK, _⟩ ↦ (huK hK).elim,
              fun ⟨hx, hm⟩ ↦ Or.inl (by
                simp only [baseBag, Set.disjoint_right.mp hdAB hx, ↓reduceDIte]
                exact ⟨huB, hm⟩)⟩
            by_cases hx : x.1 ∈ A <;> simp only [baseBag, hx, ↓reduceDIte] at hb
            exacts [(huA hb.1).elim, ⟨hmemB x.2 hx, hb.2⟩]
          exact hfib ▸ pre_sub hBS hFB_F hFB.isForestDecomposition ⟨u.1, huB⟩
  have hK_le : K.ncard ≤ k := (ncard_subtype_le_of_image_subset fun _ ⟨z, hzK, hz⟩ ↦
    ⟨⟨z.1, 𝔾₂.leftSet_subset hzK.1.2⟩, (𝔾₂.mem_toInterfaceGraph_leftSet _).mpr hzK.1.2, hz⟩).trans
    𝔾₂.toInterfaceGraph.ncard_leftSet_le
  have card_lift {T : Set U} (hTS : T ⊆ S) (U_bag : Set T) :
      ({y : S | ∃ hy : (y : U) ∈ T, ⟨y.1, hy⟩ ∈ U_bag} ∪ K).ncard ≤ U_bag.ncard + K.ncard :=
    (Set.ncard_union_le _ _).trans_eq (by rw [ncard_lift_bag_eq hTS U_bag])
  rw [complexity_le_iff]; refine ⟨F, W, isSuitableForestDecompositionOfWidthLe_iff.mpr
    ⟨hsuit, fun x ↦ ⟨Set.toFinite _, ?_⟩⟩⟩
  have hW_sub : W x ⊆ baseBag x ∪ K := Set.union_subset_union_right _ fun _ hz ↦ hz.1
  by_cases hxA : x.1 ∈ A <;> simp only [baseBag, hxA, ↓reduceDIte] at hW_sub
  · have h₁ := (Set.ncard_le_ncard hW_sub).trans (card_lift hAS (WA ⟨x.1, hxA⟩))
    have h₂ := (hFA_card ⟨x.1, hxA⟩).2
    have := le_max_left (complexity (𝔾₁.graph.induce A)) (complexity (𝔾₂.graph.induce B)); omega
  · have h₁ := (Set.ncard_le_ncard hW_sub).trans (card_lift hBS (WB ⟨x.1, hmemB x.2 hxA⟩))
    have h₂ := (hFB_card ⟨x.1, hmemB x.2 hxA⟩).2
    have := le_max_right (complexity (𝔾₁.graph.induce A)) (complexity (𝔾₂.graph.induce B)); omega
/-! ### Unranked Factorization: Abstractions, Persistence, and Near-Partition Structure -/
private lemma semigroupFinProd_const_idempotent {S : Type*} [Semigroup S] {A : S}
    (hA : IsIdempotentElem A) :
    ∀ {m : ℕ} (hm : 1 ≤ m), semigroupFinProd (fun _ : Fin m ↦ A) hm = A
  | 0, hm => absurd hm (Nat.not_succ_le_zero 0) | 1, _ => semigroupFinProd_one _
  | d + 2, _ => by
    rw [semigroupFinProd_succ, semigroupFinProd_const_idempotent hA (Nat.succ_pos d), hA.eq]
/-- In an unranked factorization where each factor word `w i` evaluates to `A` and `𝔾 i`
represents `evalInterfaceWord (w i)`, every `𝔾 i` has abstraction `A`. -/
theorem unranked_abstraction_eq {k n : ℕ} {U : Type*} [Finite U]
    {𝔾 : Fin n → SubInterfaceGraph k U} {A : Abstraction k}
    {w : Fin n → FreeSemigroup (Abstraction k)}
    (heval : ∀ i : Fin n, FreeSemigroup.eval (w i) = A)
    (hrep : ∀ i : Fin n, (𝔾 i).toInterfaceGraph.Represents (evalInterfaceWord (w i)))
    (i : Fin n) : (𝔾 i).toInterfaceGraph.abstraction = A := by
  have h₁ := (hrep i).toAbstraction_eq
  rw [← abstractionHom_eq_toAbstraction, abstractionHom_evalInterfaceWord_eq_eval, heval i] at h₁
  exact h₁.symm
/-- In an unranked factorization with idempotent evaluation `A`, every prefix gluing
`𝔾_0 ⊕ ⋯ ⊕ 𝔾_i` has abstraction `A`. -/
theorem unranked_prefix_abstraction_eq {k n : ℕ} {U : Type*} [Finite U]
    {𝔾 : Fin n → SubInterfaceGraph k U} (hcomp : IsCompatibleSeq 𝔾)
    {A : Abstraction k} (hA : IsIdempotentElem A) {w : Fin n → FreeSemigroup (Abstraction k)}
    (heval : ∀ i : Fin n, FreeSemigroup.eval (w i) = A)
    (hrep : ∀ i : Fin n, (𝔾 i).toInterfaceGraph.Represents (evalInterfaceWord (w i)))
    (i : Fin n) : (foldGlue (SubInterfaceGraph.slice 𝔾 0 (i.1 + 1) (by omega)) (Nat.succ_pos i.1)
      (hcomp.slice 0 (i.1 + 1) (by omega))).toInterfaceGraph.abstraction = A := by
  have hrepP := foldGlue_represents (SubInterfaceGraph.slice 𝔾 0 (i.1 + 1) (by omega))
    (Nat.succ_pos i.1) (hcomp.slice 0 (i.1 + 1) (by omega))
    (I := fun j : Fin (i.1 + 1) ↦ evalInterfaceWord (w ⟨0 + j.1, by omega⟩))
    (fun j ↦ by rw [SubInterfaceGraph.slice_apply]; exact hrep ⟨0 + j.1, by omega⟩)
  have h₁ := hrepP.toAbstraction_eq; rw [← abstractionHom_eq_toAbstraction,
    abstractionHom_semigroupFinProd] at h₁; have hconst : (fun j : Fin (i.1 + 1) ↦
      abstractionHom (evalInterfaceWord (w ⟨0 + j.1, by omega⟩))) = fun _ ↦ A := by
    funext j; rw [abstractionHom_evalInterfaceWord_eq_eval, heval]
  rw [hconst, semigroupFinProd_const_idempotent hA (Nat.succ_pos i.1)] at h₁; exact h₁.symm
/-- Persistence of boundary elements: if all terms of a compatible sequence `𝔾` share the same
abstraction and `v ∈ L_i ∩ R_i` for some `i`, then `v ∈ L_j ∩ R_j` for every `j`. -/
theorem unranked_mem_leftSet_inter_rightSet {k n : ℕ} {U : Type*}
    {𝔾 : Fin n → SubInterfaceGraph k U} (hcomp : IsCompatibleSeq 𝔾)
    {A : Abstraction k} (habst : ∀ j : Fin n, (𝔾 j).toInterfaceGraph.abstraction = A)
    {i : Fin n} {v : U} (hv : v ∈ (𝔾 i).leftSet ∩ (𝔾 i).rightSet) (j : Fin n) :
    v ∈ (𝔾 j).leftSet ∩ (𝔾 j).rightSet := by
  choose u hu hlbl using fun t : Fin n ↦
    SubInterfaceGraph.exists_mem_left_inter_right_of_abstraction_eq
      ((habst i).trans (habst t).symm) hv
  have hstep (t : ℕ) (ht : t + 1 < n) : u ⟨t, Nat.lt_of_succ_lt ht⟩ = u ⟨t + 1, ht⟩ :=
    ((isCompatibleSeq_iff.mp hcomp).1 t ht).eq_of_label_eq (hu _).2 (hu _).1
      ((hlbl _).trans (hlbl _).symm)
  have hd (d : ℕ) : ∀ (a b : Fin n), a.1 + d = b.1 → u a = u b := by
    induction d with
    | zero => exact fun a b _ ↦ (Fin.ext (by omega) : a = b) ▸ rfl
    | succ d ih => exact fun a b _ ↦
        (hstep a.1 (by omega)).trans (ih ⟨a.1 + 1, by omega⟩ b (by dsimp; omega))
  have heq : u j = u i := (le_total j i).elim (fun _ ↦ hd (i.1 - j.1) j i (by omega))
    fun _ ↦ (hd (j.1 - i.1) i j (by omega)).symm
  exact (heq.trans ((𝔾 i).injOn_leftSet (hu i).1 hv.1 (hlbl i))) ▸ hu j
/-- Cut set `X_i` in the unranked step: `X_0 := L_0`, and `X_i := R_{i-1} ∩ L_i` for `i ≥ 1`. -/
def unrankedCut {k n : ℕ} {U : Type*} (𝔾 : Fin n → SubInterfaceGraph k U) (i : Fin n) : Set U :=
  if i.1 = 0 then (𝔾 i).leftSet else (𝔾 ⟨i.1 - 1, by omega⟩).rightSet ∩ (𝔾 i).leftSet
/-- Definitional expansion of `unrankedCut`. -/
theorem unrankedCut_def {k n : ℕ} {U : Type*} (𝔾 : Fin n → SubInterfaceGraph k U) (i : Fin n) :
    unrankedCut 𝔾 i = if i.1 = 0 then (𝔾 i).leftSet
      else (𝔾 ⟨i.1 - 1, by omega⟩).rightSet ∩ (𝔾 i).leftSet := by rfl
/-- At index `0`, `unrankedCut 𝔾 0` equals `(𝔾 0).leftSet`. -/
@[simp, grind =] theorem unrankedCut_zero {k n : ℕ} {U : Type*}
    (𝔾 : Fin n → SubInterfaceGraph k U) (hn : 1 ≤ n) :
    unrankedCut 𝔾 ⟨0, hn⟩ = (𝔾 ⟨0, hn⟩).leftSet := by simp [unrankedCut_def]
/-- At positive index `j + 1`, `unrankedCut 𝔾 (j + 1)` equals `R_j ∩ L_{j + 1}`. -/
@[simp, grind =] theorem unrankedCut_succ {k n : ℕ} {U : Type*}
    (𝔾 : Fin n → SubInterfaceGraph k U) (j : ℕ) (hj : j + 1 < n) : unrankedCut 𝔾 ⟨j + 1, hj⟩ =
      (𝔾 ⟨j, Nat.lt_of_succ_lt hj⟩).rightSet ∩ (𝔾 ⟨j + 1, hj⟩).leftSet := by
  simp [unrankedCut_def]
/-- Vertex part `V_i := V(G_i) \ X_i` in the unranked factorization step. -/
def unrankedPart {k n : ℕ} {U : Type*} (𝔾 : Fin n → SubInterfaceGraph k U) (i : Fin n) : Set U :=
  (𝔾 i).verts \ unrankedCut 𝔾 i
/-- Definitional expansion of `unrankedPart`. -/
theorem unrankedPart_def {k n : ℕ} {U : Type*} (𝔾 : Fin n → SubInterfaceGraph k U) (i : Fin n) :
    unrankedPart 𝔾 i = (𝔾 i).verts \ unrankedCut 𝔾 i := by rfl
/-- Membership characterization for `unrankedPart`. -/
@[simp, grind =] theorem mem_unrankedPart_iff {k n : ℕ} {U : Type*}
    {𝔾 : Fin n → SubInterfaceGraph k U} {i : Fin n} {u : U} :
    u ∈ unrankedPart 𝔾 i ↔ u ∈ (𝔾 i).verts ∧ u ∉ unrankedCut 𝔾 i := by rfl
/-- Every vertex of `R_m \ L_0` belongs to `V_m := V(G_m) \ X_m`. -/
theorem rightSet_diff_leftSet_subset_unrankedPart {k n : ℕ} {U : Type*}
    {𝔾 : Fin n → SubInterfaceGraph k U} (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾)
    {A : Abstraction k} (habst : ∀ j : Fin n, (𝔾 j).toInterfaceGraph.abstraction = A)
    (m : Fin n) : (𝔾 m).rightSet \ (𝔾 ⟨0, hn⟩).leftSet ⊆ unrankedPart 𝔾 m := fun _ ⟨hvR, hvL₀⟩ ↦
  ⟨(𝔾 m).rightSet_subset hvR, fun hvX ↦ hvL₀ (unranked_mem_leftSet_inter_rightSet hcomp habst
    ⟨by rw [unrankedCut_def] at hvX; split_ifs at hvX; exacts [hvX, hvX.2], hvR⟩ ⟨0, hn⟩).1⟩
/-- For every `i` with `1 ≤ i < n`, we have `X_i \ L_0 ⊆ V_{i-1}`. -/
theorem unrankedCut_diff_leftSet_subset {k n : ℕ} {U : Type*} {𝔾 : Fin n → SubInterfaceGraph k U}
    (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾)
    {A : Abstraction k} (habst : ∀ j : Fin n, (𝔾 j).toInterfaceGraph.abstraction = A)
    (j : ℕ) (hj : j + 1 < n) : unrankedCut 𝔾 ⟨j + 1, hj⟩ \ (𝔾 ⟨0, hn⟩).leftSet ⊆
      unrankedPart 𝔾 ⟨j, Nat.lt_of_succ_lt hj⟩ := fun _ hv ↦
  rightSet_diff_leftSet_subset_unrankedPart hn hcomp habst _
    ⟨((unrankedCut_succ 𝔾 j hj) ▸ hv.1).1, hv.2⟩
/-- Pairwise disjointness of the parts `V_i = unrankedPart 𝔾 i`. -/
theorem unrankedPart_pairwise_disjoint {k n : ℕ} {U : Type*} {𝔾 : Fin n → SubInterfaceGraph k U}
    (hcomp : IsCompatibleSeq 𝔾) : Pairwise (Function.onFun Disjoint (unrankedPart 𝔾)) := by
  have lt_disj {i j : Fin n} (hij : i < j) : Disjoint (unrankedPart 𝔾 i) (unrankedPart 𝔾 j) := by
    rw [Set.disjoint_left]; intro v hvi hvj
    have hsep := separates_iff.mp (foldGlue_separates 𝔾 (by omega) hcomp (j.1 - 1) (by omega))
    obtain ⟨z, hz, hzS⟩ := hsep (Set.mem_iUnion₂.mpr ⟨i, by omega, hvi.1⟩)
      (Set.mem_iUnion₂.mpr ⟨j, by omega, hvj.1⟩) Walk.nil Walk.IsPath.nil
    rw [Walk.support_nil, List.mem_singleton] at hz; subst hz
    rw [show (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j from Fin.ext (by dsimp; omega)] at hzS
    exact hvj.2 (by rw [unrankedCut_def, ite_eq_right_iff.mpr fun _ ↦ by omega]; exact hzS)
  exact fun _ _ hij ↦ (lt_or_gt_of_ne hij).elim lt_disj fun h ↦ (lt_disj h).symm
/-- The union `⋃ i, V_i` equals `V(G) \ L_0` where `G = foldGlue 𝔾`. -/
theorem iUnion_unrankedPart_eq_verts_diff {k n : ℕ} {U : Type*}
    {𝔾 : Fin n → SubInterfaceGraph k U} (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾)
    {A : Abstraction k} (habst : ∀ j : Fin n, (𝔾 j).toInterfaceGraph.abstraction = A) :
    (⋃ i : Fin n, unrankedPart 𝔾 i) = (foldGlue 𝔾 hn hcomp).verts \ (𝔾 ⟨0, hn⟩).leftSet := by
  ext v; simp only [Set.mem_iUnion, foldGlue_verts, Set.mem_sdiff]
  refine ⟨fun ⟨j, hvj⟩ ↦ ⟨⟨j, hvj.1⟩, fun hvL₀ ↦ ?_⟩, fun ⟨⟨i, hvi⟩, hvL₀⟩ ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · rw [show j = ⟨0, hn⟩ from Fin.ext hj0] at hvj; exact hvj.2 (by rwa [unrankedCut_zero])
    · let j' : Fin n := ⟨j.1 - 1, by omega⟩
      have hvj' := hcomp.verts_inter_subset (j := j') (Fin.le_def.mpr (Nat.zero_le _))
        (Fin.le_def.mpr (by dsimp only [j']; omega)) ⟨(𝔾 ⟨0, hn⟩).leftSet_subset hvL₀, hvj.1⟩
      have hlt : j'.1 + 1 < n := by dsimp only [j']; omega
      have hc : AreCompatible (𝔾 j') (𝔾 j) :=
        (Fin.ext (by dsimp only [j']; omega) : (⟨j'.1 + 1, hlt⟩ : Fin n) = j) ▸
          (isCompatibleSeq_iff.mp hcomp).1 j'.1 hlt
      exact hvj.2 (by rw [unrankedCut_def, ite_eq_right_iff.mpr (Nat.ne_of_gt hj_pos).elim]
                      exact hc.verts_inter_eq_right_inter_left ▸ ⟨hvj', hvj.1⟩)
  · by_cases hvi_p : v ∈ unrankedPart 𝔾 i; · exact ⟨i, hvi_p⟩
    have hvX : v ∈ unrankedCut 𝔾 i := Classical.not_not.mp ((not_and.mp hvi_p) hvi)
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
    · rw [show i = ⟨0, hn⟩ from Fin.ext hi0, unrankedCut_zero] at hvX; exact (hvL₀ hvX).elim
    · have hlt : (i.1 - 1) + 1 < n := by omega
      rw [show i = ⟨(i.1 - 1) + 1, hlt⟩ from Fin.ext (by dsimp; omega)] at hvX
      exact ⟨⟨i.1 - 1, Nat.lt_of_succ_lt hlt⟩,
        unrankedCut_diff_leftSet_subset hn hcomp habst (i.1 - 1) hlt ⟨hvX, hvL₀⟩⟩
/-- The induced trace of `unrankedPart 𝔾` on `V(G) \ L_0` forms a near partition. -/
theorem unranked_isNearPartition {k n : ℕ} {U : Type*} {𝔾 : Fin n → SubInterfaceGraph k U}
    (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾)
    {A : Abstraction k} (habst : ∀ j : Fin n, (𝔾 j).toInterfaceGraph.abstraction = A) :
    let S := (foldGlue 𝔾 hn hcomp).verts \ (𝔾 ⟨0, hn⟩).leftSet
    IsNearPartition (fun i : Fin n ↦ {x : S | (x : U) ∈ unrankedPart 𝔾 i}) := by
  intro S; rw [isNearPartition_iff]; have hp := unrankedPart_pairwise_disjoint hcomp
  have hu := iUnion_unrankedPart_eq_verts_diff hn hcomp habst
  refine ⟨fun _ _ hij ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ Set.disjoint_left.mp (hp hij) h₁ h₂,
    Set.eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ((Set.ext_iff.mp hu x.1).mpr x.2)
  exact Set.mem_iUnion.mpr ⟨i, hi⟩
/-- For every `j` with `j + 1 < n`, `V(G_{j+1}) \ L_0 ⊆ V_j ∪ V_{j+1}`. -/
theorem verts_succ_diff_leftSet_subset {k n : ℕ} {U : Type*} {𝔾 : Fin n → SubInterfaceGraph k U}
    (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾)
    {A : Abstraction k} (habst : ∀ j : Fin n, (𝔾 j).toInterfaceGraph.abstraction = A)
    (j : ℕ) (hj : j + 1 < n) : (𝔾 ⟨j + 1, hj⟩).verts \ (𝔾 ⟨0, hn⟩).leftSet ⊆
      unrankedPart 𝔾 ⟨j, Nat.lt_of_succ_lt hj⟩ ∪ unrankedPart 𝔾 ⟨j + 1, hj⟩ :=
  fun u ⟨huV, huL₀⟩ ↦ (em (u ∈ unrankedCut 𝔾 ⟨j + 1, hj⟩)).elim
    (fun h ↦ Or.inl (unrankedCut_diff_leftSet_subset hn hcomp habst j hj ⟨h, huL₀⟩))
    fun h ↦ Or.inr ⟨huV, h⟩
/-- Every edge `u v` of `G - L_0` (`2 ≤ n`) has both endpoints in `V_j ∪ V_{j+1}` for some
`j` with `j + 1 < n`. -/
theorem unranked_adj_mem_consecutive {k n : ℕ} {U : Type*} {𝔾 : Fin n → SubInterfaceGraph k U}
    (hn₂ : 2 ≤ n) (hcomp : IsCompatibleSeq 𝔾)
    {A : Abstraction k} (habst : ∀ j : Fin n, (𝔾 j).toInterfaceGraph.abstraction = A) {u v : U}
    (hadj : (foldGlue 𝔾 (by omega) hcomp).graph.Adj u v)
    (hu : u ∉ (𝔾 ⟨0, by omega⟩).leftSet) (hv : v ∉ (𝔾 ⟨0, by omega⟩).leftSet) :
    ∃ (j : ℕ) (hj : j + 1 < n),
      u ∈ unrankedPart 𝔾 ⟨j, Nat.lt_of_succ_lt hj⟩ ∪ unrankedPart 𝔾 ⟨j + 1, hj⟩ ∧
      v ∈ unrankedPart 𝔾 ⟨j, Nat.lt_of_succ_lt hj⟩ ∪ unrankedPart 𝔾 ⟨j + 1, hj⟩ := by
  obtain ⟨i, hi_adj⟩ := (foldGlue_graph_adj 𝔾 (by omega) hcomp).mp hadj
  obtain ⟨hu_i, hv_i⟩ := (𝔾 i).adj_mem_verts hi_adj
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0] at hu_i hv_i
    refine ⟨0, hn₂, Or.inl ⟨hu_i, ?_⟩, Or.inl ⟨hv_i, ?_⟩⟩ <;> rwa [unrankedCut_zero]
  · have hj : (i.1 - 1) + 1 < n := by omega
    rw [show i = ⟨(i.1 - 1) + 1, hj⟩ from Fin.ext (by dsimp; omega)] at hu_i hv_i
    exact ⟨i.1 - 1, hj,
      verts_succ_diff_leftSet_subset (by omega) hcomp habst (i.1 - 1) hj ⟨hu_i, hu⟩,
      verts_succ_diff_leftSet_subset (by omega) hcomp habst (i.1 - 1) hj ⟨hv_i, hv⟩⟩
/-! ### Unranked Forest Construction and Acyclicity -/
private lemma walk_exists_chord {V : Type*} {A B : SimpleGraph V} {x y : V}
    (p : (A ⊔ B).Walk x y) (hp : p.IsPath) (hx : ∃ w₁ : V, B.Adj x w₁ ∧ ¬A.Adj x w₁)
    (hy : ∃ w₂ : V, B.Adj y w₂ ∧ ¬A.Adj y w₂) (hex : ∃ e ∈ p.edges, e ∉ B.edgeSet) :
    ∃ (u v : V) (q : A.Walk u v), u ≠ v ∧ q.IsPath ∧ (∃ e ∈ q.edges, e ∉ B.edgeSet) ∧
      (∃ w₁ : V, B.Adj u w₁ ∧ ¬A.Adj u w₁) ∧ (∃ w₂ : V, B.Adj v w₂ ∧ ¬A.Adj v w₂) := by
  classical
  let cut (z : V) : Prop := ∃ w : V, B.Adj z w ∧ ¬A.Adj z w
  suffices ∀ {x y : V} (p : (A ⊔ B).Walk x y), p.IsPath → cut y →
      (∃ v : V, ∃ q : A.Walk x v, q.IsPath ∧ (∀ z ∈ q.support, z ∈ p.support) ∧ cut v ∧
        ((∀ e ∈ p.edges, e ∈ B.edgeSet) ∨ ∃ e ∈ q.edges, e ∉ B.edgeSet)) ∨
      ∃ (u v : V) (q : A.Walk u v), u ≠ v ∧ q.IsPath ∧ (∃ e ∈ q.edges, e ∉ B.edgeSet) ∧
        cut u ∧ cut v by
    rcases this p hp hy with ⟨v, q, hq_p, _, hv_c, h_or⟩ | hdone
    · obtain ⟨e₁, hm, hnB⟩ := hex
      obtain ⟨e₂, hm₂, hnB₂⟩ := h_or.resolve_left fun h ↦ hnB (h e₁ hm)
      refine ⟨x, v, q, fun h ↦ ?_, hq_p, ⟨e₂, hm₂, hnB₂⟩, hx, hv_c⟩
      subst h; simp [(Walk.isPath_iff_nil.mp hq_p).eq_nil] at hm₂
    · exact hdone
  intro x' y' q₀ hq₀ hy'; induction q₀ with
  | nil => exact Or.inl ⟨_, .nil, .nil, fun _ h ↦ h, hy', Or.inl (by simp)⟩
  | @cons x z y hxz r ih =>
    obtain ⟨hr_p, hx_not⟩ := (Walk.cons_isPath_iff hxz r).mp hq₀
    rcases ih hr_p hy' with ⟨v, q, hq_p, hq_s, hv_c, h_or⟩ | hdone
    · by_cases hxzA : A.Adj x z
      · have hx_q : x ∉ q.support := fun hx' ↦ hx_not (hq_s x hx')
        refine Or.inl ⟨v, Walk.cons hxzA q, (Walk.cons_isPath_iff hxzA q).mpr ⟨hq_p, hx_q⟩,
          fun a ha ↦ (List.mem_cons.mp ha).elim (· ▸ List.mem_cons_self)
            fun h ↦ List.mem_cons_of_mem _ (hq_s a h), hv_c, ?_⟩
        rcases h_or with hallB | ⟨e₁, hm₁, hnB₁⟩
        · exact (em (B.Adj x z)).elim
            (fun hB ↦ Or.inl fun e he ↦ (List.mem_cons.mp he).elim (· ▸ hB) (hallB e))
            fun hnB ↦ Or.inr ⟨s(x, z), List.mem_cons_self, hnB⟩
        · exact Or.inr ⟨e₁, List.mem_cons_of_mem _ hm₁, hnB₁⟩
      · have hxzB : B.Adj x z := hxz.resolve_left hxzA
        rcases h_or with hallB | ⟨e₁, hm₁, hnB₁⟩
        · exact Or.inl ⟨x, .nil, .nil, fun _ h ↦ (List.mem_singleton.mp h) ▸ List.mem_cons_self,
            ⟨z, hxzB, hxzA⟩, Or.inl fun e he ↦ (List.mem_cons.mp he).elim (· ▸ hxzB) (hallB e)⟩
        · refine Or.inr ⟨z, v, q, fun h ↦ ?_, hq_p, ⟨e₁, hm₁, hnB₁⟩,
            ⟨x, hxzB.symm, fun h ↦ hxzA h.symm⟩, hv_c⟩
          subst h; simp [(Walk.isPath_iff_nil.mp hq_p).eq_nil] at hm₁
    · exact Or.inr hdone
private lemma exists_cycle_chord_outside {V : Type*} {A B : SimpleGraph V}
    (hA : A.IsAcyclic) (hB : B.IsAcyclic) {x₀ : V} (c : (A ⊔ B).Walk x₀ x₀) (hc : c.IsCycle) :
    ∃ (u v : V) (q : A.Walk u v), u ≠ v ∧ q.IsPath ∧ (∃ e ∈ q.edges, e ∉ B.edgeSet) ∧
      (∃ w₁ : V, B.Adj u w₁ ∧ ¬A.Adj u w₁) ∧ (∃ w₂ : V, B.Adj v w₂ ∧ ¬A.Adj v w₂) := by
  classical
  have hexB : ∃ e ∈ c.edges, e ∉ A.edgeSet := by
    by_contra! hsub; exact hA (c.transfer A hsub) (hc.transfer hsub)
  obtain ⟨e₀, he₀_mem, he₀_notA⟩ := hexB; have he₀_sub := c.edges_subset_edgeSet he₀_mem
  induction e₀ using Sym2.ind with | _ a b =>
  have hab_B : B.Adj a b := (he₀_sub : (A ⊔ B).Adj a b).resolve_left he₀_notA
  have ha_supp : a ∈ c.support := c.fst_mem_support_of_mem_edges he₀_mem
  let c₁ := c.rotate a ha_supp; have hc₁ : c₁.IsCycle := hc.rotate ha_supp
  have he₀_c₁ : s(a, b) ∈ c₁.edges := (c.rotate_edges a ha_supp).mem_iff.mpr he₀_mem
  let c₂ := if c₁.snd = b then c₁ else c₁.reverse
  have hc₂ : c₂.IsCycle := by dsimp only [c₂]; split_ifs; exacts [hc₁, hc₁.reverse]
  have hsnd : c₂.snd = b := by
    dsimp only [c₂]; split_ifs with h; · exact h
    rw [Walk.snd_reverse]
    exact (hc₁.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges he₀_c₁).elim
      (fun h₁ ↦ absurd h₁.symm h) Eq.symm
  let P₀ : (A ⊔ B).Walk b a := c₂.tail.copy hsnd rfl
  have hc₂_edges : c₂.edges = s(a, b) :: P₀.edges :=
    (congrArg Walk.edges (c₂.cons_tail_eq hc₂.not_nil)).symm.trans
      (congr_arg₂ List.cons (congrArg (s(a, ·)) hsnd) (Walk.edges_copy _ _ _).symm)
  have hexA_P₀ : ∃ e ∈ P₀.edges, e ∉ B.edgeSet := by
    by_contra! hallB; have hall_c₂ : ∀ e ∈ c₂.edges, e ∈ B.edgeSet := fun e he ↦ by
      rcases List.mem_cons.mp (hc₂_edges ▸ he) with rfl | he'; exacts [hab_B, hallB e he']
    exact hB (c₂.transfer B hall_c₂) (hc₂.transfer hall_c₂)
  exact walk_exists_chord P₀ ((Walk.isPath_copy _ _ _).mpr hc₂.isPath_tail)
    ⟨a, hab_B.symm, fun h ↦ he₀_notA h.symm⟩ ⟨b, hab_B, he₀_notA⟩ hexA_P₀
private abbrev unrankedPairAmbient {k n : ℕ} {U : Type*} (𝔾 : Fin n → SubInterfaceGraph k U)
    (F : ∀ i : Fin n, SimpleGraph (unrankedPart 𝔾 i)) (j : ℕ) (hj : j + 1 < n) : SimpleGraph U :=
  liftSetGraph (F ⟨j, Nat.lt_of_succ_lt hj⟩) ⊔ liftSetGraph (F ⟨j + 1, hj⟩) ⊔
    restrictGraph (𝔾 ⟨j + 1, hj⟩).graph
      (unrankedPart 𝔾 ⟨j, Nat.lt_of_succ_lt hj⟩ ∪ unrankedPart 𝔾 ⟨j + 1, hj⟩)
private lemma unrankedPair_base_isAcyclic {k n : ℕ} {U : Type*}
    {𝔾 : Fin n → SubInterfaceGraph k U} (hcomp : IsCompatibleSeq 𝔾)
    {F : ∀ i : Fin n, SimpleGraph (unrankedPart 𝔾 i)}
    (hF_acyc : ∀ i : Fin n, (F i).IsAcyclic) (j : ℕ) (hj : j + 1 < n) :
    (liftSetGraph (F ⟨j, Nat.lt_of_succ_lt hj⟩) ⊔ liftSetGraph (F ⟨j + 1, hj⟩)).IsAcyclic :=
  isAcyclic_sup_of_disjoint_support
    (unrankedPart_pairwise_disjoint hcomp (Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self j))))
    (fun _ _ ↦ liftSetGraph_adj_mem) (fun _ _ ↦ liftSetGraph_adj_mem)
    (liftSetGraph_isAcyclic (hF_acyc ⟨j, Nat.lt_of_succ_lt hj⟩))
    (liftSetGraph_isAcyclic (hF_acyc ⟨j + 1, hj⟩))
/-- Maximal acyclic extension `F_{j, j+1}` of `lift(F_j) ⊔ lift(F_{j+1})` inside
`lift(F_j) ⊔ lift(F_{j+1}) ⊔ G_{j+1}[V_j ∪ V_{j+1}]` on ambient vertex type `U`. -/
noncomputable def unrankedPairForest {k n : ℕ} {U : Type*} (𝔾 : Fin n → SubInterfaceGraph k U)
    (hcomp : IsCompatibleSeq 𝔾) (F : ∀ i : Fin n, SimpleGraph (unrankedPart 𝔾 i))
    (hF_acyc : ∀ i : Fin n, (F i).IsAcyclic) (j : ℕ) (hj : j + 1 < n) : SimpleGraph U :=
  (exists_isAcyclic_le_and_reachable (le_sup_left : _ ≤ unrankedPairAmbient 𝔾 F j hj)
    (unrankedPair_base_isAcyclic hcomp hF_acyc j hj)).choose
private lemma unrankedPairForest_spec {k n : ℕ} {U : Type*} {𝔾 : Fin n → SubInterfaceGraph k U}
    (hcomp : IsCompatibleSeq 𝔾) {F : ∀ i : Fin n, SimpleGraph (unrankedPart 𝔾 i)}
    (hF_acyc : ∀ i : Fin n, (F i).IsAcyclic) (j : ℕ) (hj : j + 1 < n) :
    let FP := unrankedPairForest 𝔾 hcomp F hF_acyc j hj
    liftSetGraph (F ⟨j, Nat.lt_of_succ_lt hj⟩) ⊔ liftSetGraph (F ⟨j + 1, hj⟩) ≤ FP ∧
      FP ≤ unrankedPairAmbient 𝔾 F j hj ∧ FP.IsAcyclic ∧
      ∀ u v : U, (unrankedPairAmbient 𝔾 F j hj).Reachable u v → FP.Reachable u v :=
  (exists_isAcyclic_le_and_reachable (le_sup_left : _ ≤ unrankedPairAmbient 𝔾 F j hj)
    (unrankedPair_base_isAcyclic hcomp hF_acyc j hj)).choose_spec
private lemma unrankedPairForest_adj_mem {k n : ℕ} {U : Type*} {𝔾 : Fin n → SubInterfaceGraph k U}
    (hcomp : IsCompatibleSeq 𝔾) {F : ∀ i : Fin n, SimpleGraph (unrankedPart 𝔾 i)}
    (hF_acyc : ∀ i : Fin n, (F i).IsAcyclic) (j : ℕ) (hj : j + 1 < n) {u v : U}
    (hadj : (unrankedPairForest 𝔾 hcomp F hF_acyc j hj).Adj u v) :
    u ∈ unrankedPart 𝔾 ⟨j, Nat.lt_of_succ_lt hj⟩ ∪ unrankedPart 𝔾 ⟨j + 1, hj⟩ ∧
      v ∈ unrankedPart 𝔾 ⟨j, Nat.lt_of_succ_lt hj⟩ ∪ unrankedPart 𝔾 ⟨j + 1, hj⟩ := by
  rcases (unrankedPairForest_spec hcomp hF_acyc j hj).2.1 hadj with (h₀ | h₁) | hr
  exacts [⟨Or.inl (liftSetGraph_adj_mem h₀).1, Or.inl (liftSetGraph_adj_mem h₀).2⟩,
    ⟨Or.inr (liftSetGraph_adj_mem h₁).1, Or.inr (liftSetGraph_adj_mem h₁).2⟩, ⟨hr.1, hr.2.1⟩]
private lemma walk_split_at_set {V : Type*} {G : SimpleGraph V} {R : Set V} {H_rel : V → V → Prop}
    (step : ∀ ⦃a b : V⦄, a ≠ b → a ∈ R → b ∈ R →
      (∃ p : G.Walk a b, p.IsPath ∧ ∀ z ∈ p.support, z ∈ R → z = a ∨ z = b) → H_rel a b)
    (hrefl : ∀ x ∈ R, H_rel x x) (htrans : ∀ {x y z}, H_rel x y → H_rel y z → H_rel x z) :
    ∀ (m : ℕ) {u v : V} (p : G.Walk u v),
      p.length = m → p.IsPath → u ∈ R → v ∈ R → H_rel u v := by
  classical
  intro m; induction m using Nat.strongRecOn with | ind m ih =>
  intro u v p hlen hp hu hv; by_cases huv : u = v; · exact huv ▸ hrefl u hu
  by_cases hint : ∀ z ∈ p.support, z ∈ R → z = u ∨ z = v; · exact step huv hu hv ⟨p, hp, hint⟩
  push Not at hint; obtain ⟨z, hz_s, hzR, hzu, hzv⟩ := hint
  exact htrans
    (ih _ (hlen ▸ p.length_takeUntil_lt_length hz_s hzv) _ rfl (hp.takeUntil hz_s) hu hzR)
    (ih _ (hlen ▸ p.length_dropUntil_lt_length hz_s hzu) _ rfl (hp.dropUntil hz_s) hzR hv)
/-- Prefix gluing `𝔾_0 ⊕ ⋯ ⊕ 𝔾_m` of the first `m + 1` terms of a compatible sequence `𝔾`. -/
noncomputable abbrev unrankedPrefixGlue {k n : ℕ} {U : Type*} (𝔾 : Fin n → SubInterfaceGraph k U)
    (hcomp : IsCompatibleSeq 𝔾) (m : ℕ) (hm : m < n) : SubInterfaceGraph k U :=
  foldGlue (SubInterfaceGraph.slice 𝔾 0 (m + 1) (by omega)) (Nat.succ_pos m)
    (hcomp.slice 0 (m + 1) (by omega))
private lemma prefix_reachable_imp_factor_reachable {k n : ℕ} {U : Type*}
    {𝔾 : Fin n → SubInterfaceGraph k U} (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾)
    {A : Abstraction k} (habst : ∀ j : Fin n, (𝔾 j).toInterfaceGraph.abstraction = A)
    (habst_pref : ∀ i : Fin n,
      (unrankedPrefixGlue 𝔾 hcomp i.1 i.2).toInterfaceGraph.abstraction = A)
    (j : Fin n) {u v : U} (hu : u ∈ (𝔾 j).rightSet \ (𝔾 ⟨0, hn⟩).leftSet)
    (hv : v ∈ (𝔾 j).rightSet \ (𝔾 ⟨0, hn⟩).leftSet)
    (hreach : (restrictGraph (unrankedPrefixGlue 𝔾 hcomp j.1 j.2).graph
      ((unrankedPrefixGlue 𝔾 hcomp j.1 j.2).verts \ (𝔾 ⟨0, hn⟩).leftSet)).Reachable u v) :
    let huV := rightSet_diff_leftSet_subset_unrankedPart hn hcomp habst j hu
    let hvV := rightSet_diff_leftSet_subset_unrankedPart hn hcomp habst j hv
    ((𝔾 j).graph.induce (unrankedPart 𝔾 j)).Reachable ⟨u, huV⟩ ⟨v, hvV⟩ := by
  classical
  let GP := unrankedPrefixGlue 𝔾 hcomp j.1 j.2
  have hGP_L : GP.leftSet = (𝔾 ⟨0, hn⟩).leftSet := by
    simp only [GP, unrankedPrefixGlue, foldGlue_leftSet, SubInterfaceGraph.slice_apply]
  have hGP_R : GP.rightSet = (𝔾 j).rightSet := by
    simp only [GP, unrankedPrefixGlue, foldGlue_rightSet, SubInterfaceGraph.slice_apply]
    congr 2; exact Fin.ext (by dsimp; omega)
  have hGP_lbl {w : U} (h₁ : w ∈ GP.verts) (h₂ : w ∈ (𝔾 j).verts) :
      GP.label ⟨w, h₁⟩ = (𝔾 j).label ⟨w, h₂⟩ := by
    have hG_eq : SubInterfaceGraph.slice 𝔾 0 (j.1 + 1) (by omega) ⟨j.1, Nat.lt_succ_self j.1⟩ =
        𝔾 j := by rw [SubInterfaceGraph.slice_apply]; congr 1; exact Fin.ext (by dsimp; omega)
    have hj_sl : w ∈ (SubInterfaceGraph.slice 𝔾 0 (j.1 + 1) (by omega)
        ⟨j.1, Nat.lt_succ_self j.1⟩).verts := hG_eq ▸ h₂
    rw [foldGlue_label_eq _ _ _ ⟨j.1, Nat.lt_succ_self j.1⟩ hj_sl h₁]
    revert hj_sl; rw [hG_eq]; intro _; rfl
  let R' : Set U := (𝔾 j).rightSet \ (𝔾 ⟨0, hn⟩).leftSet
  let H_rel (a b : U) : Prop := ∀ (ha : a ∈ R') (hb : b ∈ R'),
    ((𝔾 j).graph.induce (unrankedPart 𝔾 j)).Reachable
      ⟨a, rightSet_diff_leftSet_subset_unrankedPart hn hcomp habst j ha⟩
      ⟨b, rightSet_diff_leftSet_subset_unrankedPart hn hcomp habst j hb⟩
  have hstep ⦃a b : U⦄ (hab : a ≠ b) (haR' : a ∈ R') (hbR' : b ∈ R')
      (hp_ex : ∃ p : (restrictGraph GP.graph (GP.verts \ (𝔾 ⟨0, hn⟩).leftSet)).Walk a b,
        p.IsPath ∧ ∀ z ∈ p.support, z ∈ R' → z = a ∨ z = b) : H_rel a b := by
    obtain ⟨p, hp, havoid⟩ := hp_ex; intro _ _
    let φp : restrictGraph GP.graph (GP.verts \ (𝔾 ⟨0, hn⟩).leftSet) →g GP.graph := ⟨id, (·.2.2)⟩
    let pG : GP.graph.Walk a b := p.map φp
    have havoid_B : ∀ z ∈ pG.support, z ∈ GP.leftSet ∪ GP.rightSet → z = a ∨ z = b := by
      intro z hz hzB; rw [Walk.support_map, List.mem_map] at hz; obtain ⟨z', hz', rfl⟩ := hz
      have hz_notL : z' ∉ (𝔾 ⟨0, hn⟩).leftSet := walk_support_mem
        (restrictGraph GP.graph (GP.verts \ (𝔾 ⟨0, hn⟩).leftSet)) (· ∉ (𝔾 ⟨0, hn⟩).leftSet)
        (fun _ _ h ↦ h.2.1.2) p haR'.2 z' hz'
      exact hzB.elim (fun hzL ↦ (hz_notL (hGP_L ▸ hzL)).elim)
        fun hzR ↦ havoid z' hz' ⟨hGP_R ▸ hzR, hz_notL⟩
    have hadj_t₂ := (SubInterfaceGraph.torsoBasic_adj_rightSet_iff_of_abstraction_eq
      ((habst_pref j).trans (habst j).symm) hGP_R hGP_lbl
      (hGP_R.symm ▸ haR'.1) (hGP_R.symm ▸ hbR'.1)).mp
      (by rw [SubInterfaceGraph.torsoBasic_graph, ambientTorsoGraph_adj]
          exact ⟨hab, Or.inr (hGP_R.symm ▸ haR'.1), Or.inr (hGP_R.symm ▸ hbR'.1),
            pG, hp.map Function.injective_id, havoid_B⟩)
    rw [SubInterfaceGraph.torsoBasic_graph, ambientTorsoGraph_adj] at hadj_t₂
    obtain ⟨_, _, _, q, _, hq_avoid⟩ := hadj_t₂
    refine ⟨q.induce (unrankedPart 𝔾 j) fun z hz ↦ ?_⟩
    have hz_v : z ∈ (𝔾 j).verts := walk_support_mem (𝔾 j).graph (· ∈ (𝔾 j).verts)
      (fun _ _ h ↦ ((𝔾 j).adj_mem_verts h).2) q ((𝔾 j).rightSet_subset haR'.1) z hz
    by_cases hze : z = a ∨ z = b
    · exact hze.elim (fun h ↦ h ▸ rightSet_diff_leftSet_subset_unrankedPart hn hcomp habst j haR')
        fun h ↦ h ▸ rightSet_diff_leftSet_subset_unrankedPart hn hcomp habst j hbR'
    · exact ⟨hz_v, fun hzX ↦ hze (hq_avoid z hz (Or.inl (by
        rw [unrankedCut_def] at hzX; split_ifs at hzX; exacts [hzX, hzX.2])))⟩
  obtain ⟨w₀⟩ := hreach; let p₀ := w₀.toPath
  exact (walk_split_at_set (R := R') (H_rel := fun a b ↦ a ∈ R' ∧ b ∈ R' ∧ H_rel a b)
    (fun _ _ hab ha hb hp ↦ ⟨ha, hb, hstep hab ha hb hp⟩)
    (fun x hx ↦ ⟨hx, hx, fun _ _ ↦ Reachable.refl _⟩)
    (fun h₁ h₂ ↦ ⟨h₁.1, h₂.2.1, fun hx hz ↦ (h₁.2.2 hx h₁.2.1).trans (h₂.2.2 h₁.2.1 hz)⟩)
    p₀.1.length p₀.1 rfl p₀.2 hu hv).2.2 hu hv
/-- Global unranked forest `F` on `V(G) \ L_0`, defined as the induced subgraph on `V(G) \ L_0`
of the supremum of all factor forests `lift(F_i)` and consecutive pair extensions `F_{j, j+1}`. -/
noncomputable def unrankedForest {k n : ℕ} {U : Type*} (𝔾 : Fin n → SubInterfaceGraph k U)
    (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾) (F : ∀ i : Fin n, SimpleGraph (unrankedPart 𝔾 i))
    (hF_acyc : ∀ i : Fin n, (F i).IsAcyclic) :
    SimpleGraph ((foldGlue 𝔾 hn hcomp).verts \ (𝔾 ⟨0, hn⟩).leftSet : Set U) :=
  ((⨆ i : Fin n, liftSetGraph (F i)) ⊔
    (⨆ (j : ℕ) (hj : j + 1 < n), unrankedPairForest 𝔾 hcomp F hF_acyc j hj)).induce
    ((foldGlue 𝔾 hn hcomp).verts \ (𝔾 ⟨0, hn⟩).leftSet)
/-- Definitional expansion of `unrankedForest`. -/
theorem unrankedForest_def {k n : ℕ} {U : Type*} (𝔾 : Fin n → SubInterfaceGraph k U)
    (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾) (F : ∀ i : Fin n, SimpleGraph (unrankedPart 𝔾 i))
    (hF_acyc : ∀ i : Fin n, (F i).IsAcyclic) : unrankedForest 𝔾 hn hcomp F hF_acyc =
      ((⨆ i : Fin n, liftSetGraph (F i)) ⊔
        (⨆ (j : ℕ) (hj : j + 1 < n), unrankedPairForest 𝔾 hcomp F hF_acyc j hj)).induce
        ((foldGlue 𝔾 hn hcomp).verts \ (𝔾 ⟨0, hn⟩).leftSet) := by rfl
/-- `unrankedForest` is a spanning subgraph of `(foldGlue 𝔾).graph` induced on `V(G) \ L_0`. -/
theorem unrankedForest_le {k n : ℕ} {U : Type*} {𝔾 : Fin n → SubInterfaceGraph k U} (hn : 1 ≤ n)
    (hcomp : IsCompatibleSeq 𝔾) {F : ∀ i : Fin n, SimpleGraph (unrankedPart 𝔾 i)}
    (hF_le : ∀ i : Fin n, F i ≤ (𝔾 i).graph.induce (unrankedPart 𝔾 i))
    (hF_acyc : ∀ i : Fin n, (F i).IsAcyclic) : unrankedForest 𝔾 hn hcomp F hF_acyc ≤
      (foldGlue 𝔾 hn hcomp).graph.induce ((foldGlue 𝔾 hn hcomp).verts \ (𝔾 ⟨0, hn⟩).leftSet) := by
  intro x y hadj; simp only [induce_adj, foldGlue_graph_adj]; rcases hadj with hsup₁ | hsup₂
  · obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp hsup₁
    exact ⟨i, liftSetGraph_le_of_le_induce (hF_le i) hi⟩
  · simp only [SimpleGraph.iSup_adj] at hsup₂; obtain ⟨j, hj, hpair⟩ := hsup₂
    rcases (unrankedPairForest_spec hcomp hF_acyc j hj).2.1 hpair with (h₀ | h₁) | hr
    exacts [⟨⟨j, Nat.lt_of_succ_lt hj⟩, liftSetGraph_le_of_le_induce (hF_le _) h₀⟩,
      ⟨⟨j + 1, hj⟩, liftSetGraph_le_of_le_induce (hF_le _) h₁⟩, ⟨⟨j + 1, hj⟩, hr.2.2⟩]
/-- Given suitable forest decompositions `(F_i, W_i)` of each `G_i[V_i]` in an unranked
factorization, `unrankedForest` is acyclic on `V(G) \ L_0`. -/
theorem unrankedForest_isAcyclic {k n : ℕ} {U : Type*} {𝔾 : Fin n → SubInterfaceGraph k U}
    (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾)
    {A : Abstraction k} (habst : ∀ j : Fin n, (𝔾 j).toInterfaceGraph.abstraction = A)
    (habst_pref : ∀ i : Fin n,
      (unrankedPrefixGlue 𝔾 hcomp i.1 i.2).toInterfaceGraph.abstraction = A)
    {F : ∀ i : Fin n, SimpleGraph (unrankedPart 𝔾 i)}
    {W : ∀ i : Fin n, unrankedPart 𝔾 i → Set (unrankedPart 𝔾 i)}
    (hsuit : ∀ i : Fin n, IsSuitableForestDecomposition ((𝔾 i).graph.induce (unrankedPart 𝔾 i))
      (F i) (W i)) : (unrankedForest 𝔾 hn hcomp F
      (fun i ↦ (hsuit i).isForestDecomposition.isAcyclic)).IsAcyclic := by
  classical
  let hF_acyc : ∀ i : Fin n, (F i).IsAcyclic := fun i ↦ (hsuit i).isForestDecomposition.isAcyclic
  let prefGraph (m : ℕ) (hm : m < n) : SimpleGraph U :=
    (⨆ (i : Fin n) (_ : i.1 ≤ m), liftSetGraph (F i)) ⊔
      (⨆ (j : ℕ) (_ : j + 1 ≤ m), unrankedPairForest 𝔾 hcomp F hF_acyc j (by omega))
  have hpref_adj_sub (m : ℕ) (hm : m < n) {u v : U} (hadj : (prefGraph m hm).Adj u v) :
      (∃ i : Fin n, i.1 ≤ m ∧ u ∈ unrankedPart 𝔾 i) ∧
        (∃ i : Fin n, i.1 ≤ m ∧ v ∈ unrankedPart 𝔾 i) ∧
        (restrictGraph (unrankedPrefixGlue 𝔾 hcomp m hm).graph
          ((unrankedPrefixGlue 𝔾 hcomp m hm).verts \ (𝔾 ⟨0, hn⟩).leftSet)).Adj u v := by
    have hpart (i : Fin n) (him : i.1 ≤ m) :
        unrankedPart 𝔾 i ⊆ (unrankedPrefixGlue 𝔾 hcomp m hm).verts \ (𝔾 ⟨0, hn⟩).leftSet :=
      fun x hx ↦ ⟨by
        rw [unrankedPrefixGlue, foldGlue_verts, Set.mem_iUnion]; refine ⟨⟨i.1, by omega⟩, ?_⟩
        rw [SubInterfaceGraph.slice_apply]; dsimp
        rw [show (⟨0 + i.1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)]; exact hx.1,
        (iUnion_unrankedPart_eq_verts_diff hn hcomp habst ▸ Set.mem_iUnion.mpr ⟨i, hx⟩).2⟩
    have hgr (i : Fin n) (him : i.1 ≤ m) {a b : U} (hab : (𝔾 i).graph.Adj a b) :
        (unrankedPrefixGlue 𝔾 hcomp m hm).graph.Adj a b := by
      rw [unrankedPrefixGlue, foldGlue_graph_adj]; refine ⟨⟨i.1, by omega⟩, ?_⟩
      rw [SubInterfaceGraph.slice_apply]; dsimp
      rwa [show (⟨0 + i.1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)]
    rcases hadj with h₁ | h₂ <;> simp only [SimpleGraph.iSup_adj] at *
    · obtain ⟨i, him, hFi⟩ := h₁; obtain ⟨hu_i, hv_i⟩ := liftSetGraph_adj_mem hFi
      exact ⟨⟨i, him, hu_i⟩, ⟨i, him, hv_i⟩, hpart i him hu_i, hpart i him hv_i,
        hgr i him (liftSetGraph_le_of_le_induce (hsuit i).le hFi)⟩
    · obtain ⟨j, hjm, hpair⟩ := h₂; have hj_lt : j + 1 < n := by omega
      let j₀ : Fin n := ⟨j, Nat.lt_of_succ_lt hj_lt⟩; let j₁ : Fin n := ⟨j + 1, hj_lt⟩
      have hj₀m : j₀.1 ≤ m := by dsimp [j₀]; omega
      rcases (unrankedPairForest_spec hcomp hF_acyc j hj_lt).2.1 hpair with (h₀ | h₁) | hr
      · obtain ⟨hu₀, hv₀⟩ := liftSetGraph_adj_mem h₀
        exact ⟨⟨j₀, hj₀m, hu₀⟩, ⟨j₀, hj₀m, hv₀⟩, hpart j₀ hj₀m hu₀, hpart j₀ hj₀m hv₀,
          hgr j₀ hj₀m (liftSetGraph_le_of_le_induce (hsuit j₀).le h₀)⟩
      · obtain ⟨hu₁, hv₁⟩ := liftSetGraph_adj_mem h₁
        exact ⟨⟨j₁, hjm, hu₁⟩, ⟨j₁, hjm, hv₁⟩, hpart j₁ hjm hu₁, hpart j₁ hjm hv₁,
          hgr j₁ hjm (liftSetGraph_le_of_le_induce (hsuit j₁).le h₁)⟩
      · obtain ⟨iu, hiu_m, hu_iu⟩ : ∃ i : Fin n, i.1 ≤ m ∧ u ∈ unrankedPart 𝔾 i :=
          hr.1.elim (⟨j₀, hj₀m, ·⟩) (⟨j₁, hjm, ·⟩)
        obtain ⟨iv, hiv_m, hv_iv⟩ : ∃ i : Fin n, i.1 ≤ m ∧ v ∈ unrankedPart 𝔾 i :=
          hr.2.1.elim (⟨j₀, hj₀m, ·⟩) (⟨j₁, hjm, ·⟩)
        exact ⟨⟨iu, hiu_m, hu_iu⟩, ⟨iv, hiv_m, hv_iv⟩, hpart iu hiu_m hu_iu,
          hpart iv hiv_m hv_iv, hgr j₁ hjm hr.2.2⟩
  have hpref_acyc : ∀ (m : ℕ) (hm : m < n), (prefGraph m hm).IsAcyclic := by
    intro m; induction m with
    | zero =>
      intro hm; have heq : prefGraph 0 hm = liftSetGraph (F ⟨0, hn⟩) := by
        ext u v; simp only [prefGraph, sup_adj, SimpleGraph.iSup_adj]
        exact ⟨fun h ↦ h.elim (fun ⟨i, hi0, hFi⟩ ↦
          (Fin.ext (Nat.le_zero.mp hi0) : i = ⟨0, hn⟩) ▸ hFi) fun ⟨_, hj0, _⟩ ↦ by omega,
          fun h ↦ Or.inl ⟨⟨0, hn⟩, le_rfl, h⟩⟩
      exact heq ▸ liftSetGraph_isAcyclic (hF_acyc ⟨0, hn⟩)
    | succ m ih =>
      intro hm; have hm_lt : m < n := Nat.lt_of_succ_lt hm
      let A_G := prefGraph m hm_lt; let B_G := unrankedPairForest 𝔾 hcomp F hF_acyc m hm
      have hsup_eq : prefGraph (m + 1) hm = A_G ⊔ B_G := by
        ext u v; simp only [prefGraph, A_G, B_G, sup_adj, SimpleGraph.iSup_adj]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with ⟨i, him, hFi⟩ | ⟨j, hjm, hpair⟩
          · exact (Nat.of_le_succ him).elim (fun hi ↦ Or.inl (Or.inl ⟨i, hi, hFi⟩)) fun hi ↦
              Or.inr ((unrankedPairForest_spec hcomp hF_acyc m hm).1
                (Or.inr ((Fin.ext hi : i = ⟨m + 1, hm⟩) ▸ hFi)))
          · rcases Nat.of_le_succ hjm with hj | hj
            exacts [Or.inl (Or.inr ⟨j, hj, hpair⟩), Or.inr ((by omega : j = m) ▸ hpair)]
        · rcases h with (⟨i, hi, hFi⟩ | ⟨j, hj, hpair⟩) | hB
          exacts [Or.inl ⟨i, Nat.le_succ_of_le hi, hFi⟩, Or.inr ⟨j, Nat.le_succ_of_le hj, hpair⟩,
            Or.inr ⟨m, le_rfl, hB⟩]
      rw [hsup_eq]; intro x₀ c hc; have hA_acyc : A_G.IsAcyclic := ih hm_lt
      obtain ⟨u, v, q, huv, hq_path, ⟨e₁, he₁_q, he₁_notB⟩, ⟨w₁, hw₁B, hw₁_notA⟩,
        ⟨w₂, hw₂B, hw₂_notA⟩⟩ := exists_cycle_chord_outside hA_acyc
        (unrankedPairForest_spec hcomp hF_acyc m hm).2.2.1 c hc
      have hFm_le_A : liftSetGraph (F ⟨m, hm_lt⟩) ≤ A_G := fun _ _ h ↦
        Or.inl (SimpleGraph.iSup_adj.mpr ⟨⟨m, hm_lt⟩, SimpleGraph.iSup_adj.mpr ⟨le_rfl, h⟩⟩)
      have hFm_le_B : liftSetGraph (F ⟨m, hm_lt⟩) ≤ B_G := fun _ _ h ↦
        (unrankedPairForest_spec hcomp hF_acyc m hm).1 (Or.inl h)
      have hinc_R {z w : U} (hz : ∃ t : Fin n, t.1 ≤ m ∧ z ∈ unrankedPart 𝔾 t)
          (hzwB : B_G.Adj z w) (hzw_notA : ¬A_G.Adj z w) :
          z ∈ (𝔾 ⟨m, hm_lt⟩).rightSet \ (𝔾 ⟨0, hn⟩).leftSet := by
        obtain ⟨t, htm, hzt⟩ := hz; have hzt_notL₀ :=
          (iUnion_unrankedPart_eq_verts_diff hn hcomp habst ▸ Set.mem_iUnion.mpr ⟨t, hzt⟩).2
        rcases (unrankedPairForest_spec hcomp hF_acyc m hm).2.1 hzwB with (h₀ | h₁) | hr
        · exact (hzw_notA (hFm_le_A h₀)).elim
        · have hne_t : t ≠ ⟨m + 1, hm⟩ := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; omega))
          exact (Set.disjoint_left.mp (unrankedPart_pairwise_disjoint hcomp hne_t)
            hzt (liftSetGraph_adj_mem h₁).1).elim
        · have hz_Gm1 := ((𝔾 ⟨m + 1, hm⟩).adj_mem_verts hr.2.2).1
          have hz_Gm := hcomp.verts_inter_subset (j := ⟨m, hm_lt⟩) (Fin.le_def.mpr htm)
            (Fin.le_def.mpr (Nat.le_succ m)) ⟨hzt.1, hz_Gm1⟩
          have hc_m := (isCompatibleSeq_iff.mp hcomp).1 m hm
          exact ⟨((Set.ext_iff.mp hc_m.verts_inter_eq_right_inter_left z).mp
            ⟨hz_Gm, hz_Gm1⟩).1, hzt_notL₀⟩
      have hq_ne : ¬q.Nil := by rintro hnil; cases hnil; exact huv rfl
      have huR := hinc_R (hpref_adj_sub m hm_lt (q.adj_snd hq_ne)).1 hw₁B hw₁_notA
      have hvR := hinc_R (hpref_adj_sub m hm_lt
        (q.reverse.adj_snd (by simpa using hq_ne))).1 hw₂B hw₂_notA
      obtain ⟨r₀⟩ := (hsuit ⟨m, hm_lt⟩).reachable_iff.mpr
        (prefix_reachable_imp_factor_reachable hn hcomp habst habst_pref ⟨m, hm_lt⟩ huR hvR
          (q.map ⟨id, fun h ↦ (hpref_adj_sub m hm_lt h).2.2⟩).reachable)
      let r_Fm := r₀.toPath; let q' : A_G.Walk u v := r_Fm.1.map ⟨Subtype.val, fun h ↦
        hFm_le_A ⟨_, _, h⟩⟩; have hqq' : q = q' := Subtype.mk.inj
        ((hA_acyc.subsingleton_path u v).elim ⟨q, hq_path⟩ ⟨q', r_Fm.2.map Subtype.coe_injective⟩)
      rw [hqq', Walk.edges_map, List.mem_map] at he₁_q; obtain ⟨e₀, he₀_mem, rfl⟩ := he₁_q
      have he₀_sub := r_Fm.1.edges_subset_edgeSet he₀_mem
      induction e₀ using Sym2.ind with | _ a b => exact he₁_notB (hFm_le_B ⟨a.2, b.2, he₀_sub⟩)
  have hfull_eq : (⨆ i : Fin n, liftSetGraph (F i)) ⊔
      (⨆ (j : ℕ) (hj : j + 1 < n), unrankedPairForest 𝔾 hcomp F hF_acyc j hj) =
      prefGraph (n - 1) (Nat.sub_lt hn Nat.one_pos) := by
    ext u v; simp only [prefGraph, sup_adj, SimpleGraph.iSup_adj]
    exact or_congr ⟨fun ⟨i, h⟩ ↦ ⟨i, by omega, h⟩, fun ⟨i, _, h⟩ ↦ ⟨i, h⟩⟩
      ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, by omega, h⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, by omega, h⟩⟩
  rw [unrankedForest_def, hfull_eq]
  exact (hpref_acyc (n - 1) (Nat.sub_lt hn Nat.one_pos)).induce _
/-! ### Unranked Bag Family, Suitable Forest Decomposition, and Complexity Bounds -/
/-- Bag assignment `W_x` on `V(G) \ L_0` in the unranked factorization step: for `x ∈ V_i`, `W_x`
unions `W_{i, x}` with the `R_{i-1}`-vertices in the `F_{i-1, i}`-component of `x` (when `1 ≤ i`)
and the `R_i`-vertices in the `F_{i, i+1}`-component of `x` (when `i + 1 < n`). -/
def unrankedBag {k n : ℕ} {U : Type*} (𝔾 : Fin n → SubInterfaceGraph k U) (hn : 1 ≤ n)
    (hcomp : IsCompatibleSeq 𝔾) (F : ∀ i : Fin n, SimpleGraph (unrankedPart 𝔾 i))
    (hF_acyc : ∀ i : Fin n, (F i).IsAcyclic)
    (W : ∀ i : Fin n, unrankedPart 𝔾 i → Set (unrankedPart 𝔾 i))
    (x : ((foldGlue 𝔾 hn hcomp).verts \ (𝔾 ⟨0, hn⟩).leftSet : Set U)) :
    Set ((foldGlue 𝔾 hn hcomp).verts \ (𝔾 ⟨0, hn⟩).leftSet : Set U) :=
  {u | ∃ (i : Fin n) (hx : x.1 ∈ unrankedPart 𝔾 i) (hu : u.1 ∈ unrankedPart 𝔾 i),
    ⟨u.1, hu⟩ ∈ W i ⟨x.1, hx⟩} ∪ {u | ∃ (j : ℕ) (hj : j + 1 < n),
    x.1 ∈ unrankedPart 𝔾 ⟨j, Nat.lt_of_succ_lt hj⟩ ∪ unrankedPart 𝔾 ⟨j + 1, hj⟩ ∧
    u.1 ∈ (𝔾 ⟨j, Nat.lt_of_succ_lt hj⟩).rightSet ∧
    (unrankedPairForest 𝔾 hcomp F hF_acyc j hj).Reachable x.1 u.1}
/-- Definitional expansion of `unrankedBag`. -/
theorem unrankedBag_def {k n : ℕ} {U : Type*} (𝔾 : Fin n → SubInterfaceGraph k U) (hn : 1 ≤ n)
    (hcomp : IsCompatibleSeq 𝔾) (F : ∀ i : Fin n, SimpleGraph (unrankedPart 𝔾 i))
    (hF_acyc : ∀ i : Fin n, (F i).IsAcyclic)
    (W : ∀ i : Fin n, unrankedPart 𝔾 i → Set (unrankedPart 𝔾 i))
    (x : ((foldGlue 𝔾 hn hcomp).verts \ (𝔾 ⟨0, hn⟩).leftSet : Set U)) :
    unrankedBag 𝔾 hn hcomp F hF_acyc W x =
      {u | ∃ (i : Fin n) (hx : x.1 ∈ unrankedPart 𝔾 i) (hu : u.1 ∈ unrankedPart 𝔾 i),
        ⟨u.1, hu⟩ ∈ W i ⟨x.1, hx⟩} ∪ {u | ∃ (j : ℕ) (hj : j + 1 < n),
        x.1 ∈ unrankedPart 𝔾 ⟨j, Nat.lt_of_succ_lt hj⟩ ∪ unrankedPart 𝔾 ⟨j + 1, hj⟩ ∧
        u.1 ∈ (𝔾 ⟨j, Nat.lt_of_succ_lt hj⟩).rightSet ∧
        (unrankedPairForest 𝔾 hcomp F hF_acyc j hj).Reachable x.1 u.1} := by rfl
private lemma unrankedPart_subset_verts_diff {k n : ℕ} {U : Type*}
    {𝔾 : Fin n → SubInterfaceGraph k U} (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾)
    {A : Abstraction k} (habst : ∀ j : Fin n, (𝔾 j).toInterfaceGraph.abstraction = A)
    (i : Fin n) : unrankedPart 𝔾 i ⊆ (foldGlue 𝔾 hn hcomp).verts \ (𝔾 ⟨0, hn⟩).leftSet :=
  fun _ hx ↦ iUnion_unrankedPart_eq_verts_diff hn hcomp habst ▸ Set.mem_iUnion.mpr ⟨i, hx⟩
private lemma exists_mem_unrankedPart {k n : ℕ} {U : Type*} {𝔾 : Fin n → SubInterfaceGraph k U}
    (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾)
    {A : Abstraction k} (habst : ∀ j : Fin n, (𝔾 j).toInterfaceGraph.abstraction = A)
    (x : ((foldGlue 𝔾 hn hcomp).verts \ (𝔾 ⟨0, hn⟩).leftSet : Set U)) :
    ∃ i : Fin n, x.1 ∈ unrankedPart 𝔾 i :=
  Set.mem_iUnion.mp ((Set.ext_iff.mp (iUnion_unrankedPart_eq_verts_diff hn hcomp habst).symm
    x.1).mp x.2)
/-- Given suitable forest decompositions `(F_i, W_i)` of each `G_i[V_i]` in an unranked
factorization, `(unrankedForest, unrankedBag)` is a suitable forest decomposition of `G - L_0`. -/
theorem unranked_isSuitableForestDecomposition {k n : ℕ} {U : Type*}
    {𝔾 : Fin n → SubInterfaceGraph k U} (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾)
    {A : Abstraction k} (habst : ∀ j : Fin n, (𝔾 j).toInterfaceGraph.abstraction = A)
    (habst_pref : ∀ i : Fin n,
      (unrankedPrefixGlue 𝔾 hcomp i.1 i.2).toInterfaceGraph.abstraction = A)
    {F : ∀ i : Fin n, SimpleGraph (unrankedPart 𝔾 i)}
    {W : ∀ i : Fin n, unrankedPart 𝔾 i → Set (unrankedPart 𝔾 i)}
    (hsuit : ∀ i : Fin n, IsSuitableForestDecomposition ((𝔾 i).graph.induce (unrankedPart 𝔾 i))
      (F i) (W i)) :
    let hF_acyc := fun i ↦ (hsuit i).isForestDecomposition.isAcyclic
    IsSuitableForestDecomposition
      ((foldGlue 𝔾 hn hcomp).graph.induce ((foldGlue 𝔾 hn hcomp).verts \ (𝔾 ⟨0, hn⟩).leftSet))
      (unrankedForest 𝔾 hn hcomp F hF_acyc) (unrankedBag 𝔾 hn hcomp F hF_acyc W) := by
  classical
  intro hF_acyc; let S : Set U := (foldGlue 𝔾 hn hcomp).verts \ (𝔾 ⟨0, hn⟩).leftSet
  let FG := unrankedForest 𝔾 hn hcomp F hF_acyc; let WG := unrankedBag 𝔾 hn hcomp F hF_acyc W
  have hdisj := unrankedPart_pairwise_disjoint hcomp
  have hpart_sub := unrankedPart_subset_verts_diff hn hcomp habst
  have hself (u : S) : u ∈ WG u :=
    let ⟨i, hu⟩ := exists_mem_unrankedPart hn hcomp habst u
    Or.inl ⟨i, hu, hu, (hsuit i).mem_self ⟨u.1, hu⟩⟩
  rw [isSuitableForestDecomposition_iff, isForestDecomposition_iff]
  refine ⟨⟨unrankedForest_isAcyclic hn hcomp habst habst_pref hsuit,
    Set.eq_univ_of_forall fun u ↦ Set.mem_iUnion.mpr ⟨u, hself u⟩, fun u v hadj ↦ ?_, fun u ↦ ?_⟩,
    unrankedForest_le hn hcomp (fun i ↦ (hsuit i).le) hF_acyc, hself⟩
  · obtain ⟨m, hm_adj⟩ := (foldGlue_graph_adj 𝔾 hn hcomp).mp hadj
    obtain ⟨hu_m, hv_m⟩ := (𝔾 m).adj_mem_verts hm_adj
    rcases Nat.eq_zero_or_pos m.1 with hm0 | hm_pos
    · rw [show m = ⟨0, hn⟩ from Fin.ext hm0] at hm_adj hu_m hv_m
      have huV : u.1 ∈ unrankedPart 𝔾 ⟨0, hn⟩ := ⟨hu_m, by rw [unrankedCut_zero]; exact u.2.2⟩
      have hvV : v.1 ∈ unrankedPart 𝔾 ⟨0, hn⟩ := ⟨hv_m, by rw [unrankedCut_zero]; exact v.2.2⟩
      obtain ⟨z, hzu, hzv⟩ := (hsuit ⟨0, hn⟩).isForestDecomposition.exists_bag_of_adj
        (u := ⟨u.1, huV⟩) (v := ⟨v.1, hvV⟩) hm_adj
      exact ⟨⟨z.1, hpart_sub ⟨0, hn⟩ z.2⟩, Or.inl ⟨⟨0, hn⟩, z.2, huV, hzu⟩,
        Or.inl ⟨⟨0, hn⟩, z.2, hvV, hzv⟩⟩
    · have hj : (m.1 - 1) + 1 < n := by omega
      let j := m.1 - 1; let j₁ : Fin n := ⟨j + 1, hj⟩
      rw [show m = j₁ from Fin.ext (by dsimp [j₁, j]; omega)] at hm_adj hu_m hv_m
      have hreach_pair := (unrankedPairForest_spec hcomp hF_acyc j hj).2.2.2
      by_cases huX : u.1 ∈ unrankedCut 𝔾 j₁ <;> by_cases hvX : v.1 ∈ unrankedCut 𝔾 j₁
      · have huV₀ := unrankedCut_diff_leftSet_subset hn hcomp habst j hj ⟨huX, u.2.2⟩
        have hvV₀ := unrankedCut_diff_leftSet_subset hn hcomp habst j hj ⟨hvX, v.2.2⟩
        exact ⟨u, hself u, Or.inr ⟨j, hj, Or.inl huV₀, ((unrankedCut_succ 𝔾 j hj) ▸ hvX).1,
          hreach_pair u.1 v.1 (Adj.reachable (Or.inr ⟨Or.inl huV₀, Or.inl hvV₀, hm_adj⟩))⟩⟩
      · have huV₀ := unrankedCut_diff_leftSet_subset hn hcomp habst j hj ⟨huX, u.2.2⟩
        have hvV₁ : v.1 ∈ unrankedPart 𝔾 j₁ := ⟨hv_m, hvX⟩
        exact ⟨v, Or.inr ⟨j, hj, Or.inr hvV₁, ((unrankedCut_succ 𝔾 j hj) ▸ huX).1,
          hreach_pair v.1 u.1 (Adj.reachable (Or.inr ⟨Or.inr hvV₁, Or.inl huV₀, hm_adj.symm⟩))⟩,
          hself v⟩
      · have huV₁ : u.1 ∈ unrankedPart 𝔾 j₁ := ⟨hu_m, huX⟩
        have hvV₀ := unrankedCut_diff_leftSet_subset hn hcomp habst j hj ⟨hvX, v.2.2⟩
        exact ⟨u, hself u, Or.inr ⟨j, hj, Or.inr huV₁, ((unrankedCut_succ 𝔾 j hj) ▸ hvX).1,
          hreach_pair u.1 v.1 (Adj.reachable (Or.inr ⟨Or.inr huV₁, Or.inl hvV₀, hm_adj⟩))⟩⟩
      · have huV₁ : u.1 ∈ unrankedPart 𝔾 j₁ := ⟨hu_m, huX⟩
        have hvV₁ : v.1 ∈ unrankedPart 𝔾 j₁ := ⟨hv_m, hvX⟩
        obtain ⟨z, hzu, hzv⟩ := (hsuit j₁).isForestDecomposition.exists_bag_of_adj
          (u := ⟨u.1, huV₁⟩) (v := ⟨v.1, hvV₁⟩) hm_adj
        exact ⟨⟨z.1, hpart_sub j₁ z.2⟩, Or.inl ⟨j₁, z.2, huV₁, hzu⟩, Or.inl ⟨j₁, z.2, hvV₁, hzv⟩⟩
  · obtain ⟨i, hui⟩ := exists_mem_unrankedPart hn hcomp habst u
    let T₁ : Set S := {x : S | ∃ hx : x.1 ∈ unrankedPart 𝔾 i, ⟨u.1, hui⟩ ∈ W i ⟨x.1, hx⟩}
    have hT₁_pre : (FG.induce T₁).Preconnected := fun ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩ ↦ by
      let φ : (F i).induce {w : unrankedPart 𝔾 i | ⟨u.1, hui⟩ ∈ W i w} →g FG.induce T₁ :=
        ⟨fun z ↦ ⟨⟨z.1.1, hpart_sub i z.1.2⟩, z.1.2, z.2⟩, fun {a b} h ↦
          Or.inl (SimpleGraph.iSup_adj.mpr ⟨i, a.1.2, b.1.2, h⟩)⟩
      exact ((hsuit i).isForestDecomposition.preconnected_fiber ⟨u.1, hui⟩ ⟨⟨x₁.1, hx₁⟩, h₁⟩
        ⟨⟨x₂.1, hx₂⟩, h₂⟩).map φ
    have hbase_eq (x : S) : (∃ (t : Fin n) (hx : x.1 ∈ unrankedPart 𝔾 t)
        (hu : u.1 ∈ unrankedPart 𝔾 t), ⟨u.1, hu⟩ ∈ W t ⟨x.1, hx⟩) ↔ x ∈ T₁ :=
      ⟨fun ⟨t, hxt, hut, hm⟩ ↦ by
        obtain rfl : t = i :=
          Classical.byContradiction fun h ↦ Set.disjoint_left.mp (hdisj h) hut hui
        exact ⟨hxt, hm⟩, fun ⟨hx, hm⟩ ↦ ⟨i, hx, hui, hm⟩⟩
    have hj_eq {j : ℕ} (hj : j + 1 < n) (huR : u.1 ∈ (𝔾 ⟨j, Nat.lt_of_succ_lt hj⟩).rightSet) :
        ⟨j, Nat.lt_of_succ_lt hj⟩ = i :=
      Classical.byContradiction fun h ↦ Set.disjoint_left.mp (hdisj h)
        (rightSet_diff_leftSet_subset_unrankedPart hn hcomp habst _ ⟨huR, u.2.2⟩) hui
    by_cases hi_succ : i.1 + 1 < n ∧ u.1 ∈ (𝔾 i).rightSet
    · obtain ⟨hi_lt, huR⟩ := hi_succ; let FP := unrankedPairForest 𝔾 hcomp F hF_acyc i.1 hi_lt
      have hFP_mem {a b : U} (p : FP.Walk a b) (hbi : b ∈ unrankedPart 𝔾 i) (z : U)
          (hz : z ∈ p.support) : z ∈ unrankedPart 𝔾 ⟨i.1, Nat.lt_of_succ_lt hi_lt⟩ ∪
            unrankedPart 𝔾 ⟨i.1 + 1, hi_lt⟩ :=
        walk_support_mem FP
          (· ∈ unrankedPart 𝔾 ⟨i.1, Nat.lt_of_succ_lt hi_lt⟩ ∪ unrankedPart 𝔾 ⟨i.1 + 1, hi_lt⟩)
          (fun _ _ h ↦ (unrankedPairForest_adj_mem hcomp hF_acyc i.1 hi_lt h).2)
          p.reverse (Or.inl (by convert hbi)) z (by rwa [Walk.support_reverse, List.mem_reverse])
      let T₂ : Set S := {x : S | FP.Reachable x.1 u.1}
      have hT₂_pre : (FG.induce T₂).Preconnected := fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ by
        obtain ⟨p⟩ := hx₁.trans hx₂.symm; let T₂U : Set U := {z : U | z ∈ S ∧ FP.Reachable z u.1}
        have hp_T₂U : ∀ z ∈ p.support, z ∈ T₂U := fun z hz ↦ by
          rcases (reachable_of_mem_walk_support p hz).symm.trans hx₁ with ⟨r⟩
          exact ⟨(hFP_mem r hui z r.start_mem_support).elim
            (fun h ↦ hpart_sub ⟨i.1, Nat.lt_of_succ_lt hi_lt⟩ h)
            (fun h ↦ hpart_sub ⟨i.1 + 1, hi_lt⟩ h), ⟨r⟩⟩
        let φ : FP.induce T₂U →g FG.induce T₂ := ⟨fun z ↦ ⟨⟨z.1, z.2.1⟩, z.2.2⟩, fun h ↦
          Or.inr (SimpleGraph.iSup_adj.mpr ⟨i.1, SimpleGraph.iSup_adj.mpr ⟨hi_lt, h⟩⟩)⟩
        exact ⟨(p.induce T₂U hp_T₂U).map φ⟩
      have hfib : {x : S | u ∈ WG x} = T₁ ∪ T₂ := Set.ext fun x ↦
        ⟨fun h ↦ h.elim (fun hb ↦ Or.inl ((hbase_eq x).mp hb))
          fun ⟨j, hj, _, huRj, hr⟩ ↦ Or.inr (by
            have hji := congrArg Fin.val (hj_eq hj huRj); dsimp at hji; subst hji; exact hr),
          fun h ↦ h.elim (fun h₁ ↦ Or.inl ((hbase_eq x).mpr h₁)) fun ⟨q⟩ ↦
            Or.inr ⟨i.1, hi_lt, hFP_mem q hui x.1 q.start_mem_support, by convert huR, ⟨q⟩⟩⟩
      exact hfib ▸ preconnected_induce_union_of_inter hT₁_pre hT₂_pre
        ⟨hui, (hsuit i).mem_self ⟨u.1, hui⟩⟩ (Reachable.refl _)
    · have hfib : {x : S | u ∈ WG x} = T₁ := Set.ext fun x ↦
        ⟨fun h ↦ h.elim (hbase_eq x).mp fun ⟨j, hj, _, huRj, _⟩ ↦
          let hji := hj_eq hj huRj; (hi_succ ⟨hji ▸ hj, hji ▸ huRj⟩).elim,
          fun h₁ ↦ Or.inl ((hbase_eq x).mpr h₁)⟩; exact hfib ▸ hT₁_pre
/-- Width bound for `(unrankedForest, unrankedBag)`: if each `(F_i, W_i)` has width at most `B`,
then `(unrankedForest, unrankedBag)` has width at most `B + 2 * k`. -/
theorem unranked_isSuitableForestDecompositionOfWidthLe {k n : ℕ} {U : Type*} [Finite U]
    {𝔾 : Fin n → SubInterfaceGraph k U} (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾)
    {A : Abstraction k} (habst : ∀ j : Fin n, (𝔾 j).toInterfaceGraph.abstraction = A)
    (habst_pref : ∀ i : Fin n,
      (unrankedPrefixGlue 𝔾 hcomp i.1 i.2).toInterfaceGraph.abstraction = A)
    {F : ∀ i : Fin n, SimpleGraph (unrankedPart 𝔾 i)}
    {W : ∀ i : Fin n, unrankedPart 𝔾 i → Set (unrankedPart 𝔾 i)} {B : ℕ}
    (hFW : ∀ i : Fin n, IsSuitableForestDecompositionOfWidthLe
      ((𝔾 i).graph.induce (unrankedPart 𝔾 i)) (F i) (W i) B) :
    let hF_acyc := fun i ↦
      (isSuitableForestDecompositionOfWidthLe_iff.mp (hFW i)).1.isForestDecomposition.isAcyclic
    IsSuitableForestDecompositionOfWidthLe
      ((foldGlue 𝔾 hn hcomp).graph.induce ((foldGlue 𝔾 hn hcomp).verts \ (𝔾 ⟨0, hn⟩).leftSet))
      (unrankedForest 𝔾 hn hcomp F hF_acyc) (unrankedBag 𝔾 hn hcomp F hF_acyc W) (B + 2 * k) := by
  classical
  intro hF_acyc; rw [isSuitableForestDecompositionOfWidthLe_iff]
  refine ⟨unranked_isSuitableForestDecomposition hn hcomp habst habst_pref
    (fun i ↦ (isSuitableForestDecompositionOfWidthLe_iff.mp (hFW i)).1),
    fun x ↦ ⟨Set.toFinite _, ?_⟩⟩
  let S : Set U := (foldGlue 𝔾 hn hcomp).verts \ (𝔾 ⟨0, hn⟩).leftSet
  have hdisj := unrankedPart_pairwise_disjoint hcomp
  obtain ⟨i, hxi⟩ := exists_mem_unrankedPart hn hcomp habst x
  have hR_card (t : Fin n) : ({u : S | u.1 ∈ (𝔾 t).rightSet}).ncard ≤ k :=
    (ncard_subtype_le_of_image_subset fun _ ⟨u, huR, hv⟩ ↦ ⟨⟨u.1, (𝔾 t).rightSet_subset huR⟩,
      ((𝔾 t).mem_toInterfaceGraph_rightSet _).mpr huR, hv⟩).trans
      (𝔾 t).toInterfaceGraph.ncard_rightSet_le
  let base_i : Set S := {u : S | ∃ hu : u.1 ∈ unrankedPart 𝔾 i, ⟨u.1, hu⟩ ∈ W i ⟨x.1, hxi⟩}
  have hbase_card : base_i.ncard ≤ B + 1 :=
    (ncard_lift_bag_eq (unrankedPart_subset_verts_diff hn hcomp habst i) _).trans_le
      ((isSuitableForestDecompositionOfWidthLe_iff.mp (hFW i)).2 ⟨x.1, hxi⟩).2
  let prevR : Set S :=
    if hi0 : 0 < i.1 then {u : S | u.1 ∈ (𝔾 ⟨i.1 - 1, by omega⟩).rightSet} else ∅
  have hprev_card : prevR.ncard ≤ k := by
    dsimp only [prevR]; split_ifs with hi0; exacts [hR_card ⟨i.1 - 1, by omega⟩, by simp]
  have hbag_sub : unrankedBag 𝔾 hn hcomp F hF_acyc W x ⊆
      base_i ∪ prevR ∪ {u : S | u.1 ∈ (𝔾 i).rightSet} := by
    intro u hu; rcases hu with ⟨t, hxt, hut, hm⟩ | ⟨j, hj, hxj, huRj, _⟩
    · obtain rfl : t = i :=
        Classical.byContradiction fun h ↦ Set.disjoint_left.mp (hdisj h) hxt hxi
      exact Or.inl (Or.inl ⟨hut, hm⟩)
    · rcases hxj with hxj₀ | hxj₁
      · obtain rfl : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin n) = i :=
          Classical.byContradiction fun h ↦ Set.disjoint_left.mp (hdisj h) hxj₀ hxi
        exact Or.inr huRj
      · have hj1 : (⟨j + 1, hj⟩ : Fin n) = i :=
          Classical.byContradiction fun h ↦ Set.disjoint_left.mp (hdisj h) hxj₁ hxi
        have hi_pos : 0 < i.1 := by have := congrArg Fin.val hj1; dsimp at this; omega
        have hj_prev : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin n) = ⟨i.1 - 1, by omega⟩ :=
          Fin.ext (by have := congrArg Fin.val hj1; dsimp at this ⊢; omega)
        refine Or.inl (Or.inr ?_); simp only [prevR, hi_pos, ↓reduceDIte]; rwa [← hj_prev]
  have h₁ := Set.ncard_le_ncard hbag_sub
  have h₂ := (Set.ncard_union_le (base_i ∪ prevR) {u : S | u.1 ∈ (𝔾 i).rightSet}).trans
    (Nat.add_le_add (Set.ncard_union_le base_i prevR) (hR_card i)); omega
/-- Complexity bound on `G - L_0`: if each factor part `G_i[V_i]` has complexity at most `B`, then
`G - L_0` has complexity at most `B + 2 * k`. -/
theorem unranked_complexity_induce_diff_leftSet_le {k n : ℕ} {U : Type*} [Finite U]
    {𝔾 : Fin n → SubInterfaceGraph k U} (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾)
    {A : Abstraction k} (habst : ∀ j : Fin n, (𝔾 j).toInterfaceGraph.abstraction = A)
    (habst_pref : ∀ i : Fin n,
      (unrankedPrefixGlue 𝔾 hcomp i.1 i.2).toInterfaceGraph.abstraction = A)
    {B : ℕ} (hcmp : ∀ i : Fin n, complexity ((𝔾 i).graph.induce (unrankedPart 𝔾 i)) ≤ B) :
    complexity ((foldGlue 𝔾 hn hcomp).graph.induce
      ((foldGlue 𝔾 hn hcomp).verts \ (𝔾 ⟨0, hn⟩).leftSet)) ≤ B + 2 * k := by
  choose F W hFW using fun i : Fin n ↦ complexity_le_iff.mp (hcmp i)
  exact complexity_le_iff.mpr ⟨_, _,
    unranked_isSuitableForestDecompositionOfWidthLe hn hcomp habst habst_pref hFW⟩
/-- Complexity bound on `G - X` for `X ⊆ L_0` in the unranked step: if each factor part
`G_i[V_i]` has complexity at most `B`, then `G - X` has complexity at most `B + 3 * k`. -/
theorem unranked_complexity_induce_diff_le {k n : ℕ} {U : Type*} [Finite U]
    {𝔾 : Fin n → SubInterfaceGraph k U} (hn : 1 ≤ n) (hcomp : IsCompatibleSeq 𝔾)
    {A : Abstraction k} (habst : ∀ j : Fin n, (𝔾 j).toInterfaceGraph.abstraction = A)
    (habst_pref : ∀ i : Fin n,
      (unrankedPrefixGlue 𝔾 hcomp i.1 i.2).toInterfaceGraph.abstraction = A)
    {B : ℕ} (hcmp : ∀ i : Fin n, complexity ((𝔾 i).graph.induce (unrankedPart 𝔾 i)) ≤ B)
    {X : Set U} (hX : X ⊆ (𝔾 ⟨0, hn⟩).leftSet) :
    complexity ((foldGlue 𝔾 hn hcomp).graph.induce ((foldGlue 𝔾 hn hcomp).verts \ X)) ≤
      B + 3 * k := by
  let G := foldGlue 𝔾 hn hcomp; let SX : Set U := G.verts \ X
  let Y : Set SX := {z : SX | z.1 ∈ (𝔾 ⟨0, hn⟩).leftSet \ X}
  have heq_c (z : SX) : z ∈ Yᶜ ↔ z.1 ∈ G.verts \ (𝔾 ⟨0, hn⟩).leftSet := by
    simp only [Y, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_sdiff]
    exact ⟨fun h ↦ ⟨z.2.1, fun hL ↦ h ⟨hL, z.2.2⟩⟩, fun ⟨_, hnL⟩ ⟨hL, _⟩ ↦ hnL hL⟩
  let e : (G.graph.induce SX).induce Yᶜ ≃g G.graph.induce (G.verts \ (𝔾 ⟨0, hn⟩).leftSet) :=
    { toEquiv := { toFun := fun z ↦ ⟨z.1.1, (heq_c z.1).mp z.2⟩
                   invFun := fun w ↦ ⟨⟨w.1, w.2.1, fun hwX ↦ w.2.2 (hX hwX)⟩,
                     (heq_c ⟨w.1, w.2.1, fun hwX ↦ w.2.2 (hX hwX)⟩).mpr w.2⟩
                   left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
                   right_inv := fun _ ↦ Subtype.ext rfl }, map_rel_iff' := Iff.rfl }
  have hY_card : Y.ncard ≤ k := (ncard_subtype_le_of_image_subset fun _ ⟨z, hzY, hz⟩ ↦
    ⟨⟨z.1, (𝔾 ⟨0, hn⟩).leftSet_subset hzY.1⟩,
      ((𝔾 ⟨0, hn⟩).mem_toInterfaceGraph_leftSet _).mpr hzY.1, hz⟩).trans
    (𝔾 ⟨0, hn⟩).toInterfaceGraph.ncard_leftSet_le
  have hdel := complexity_le_complexity_induce_compl_add (G.graph.induce SX) Y
  rw [Iso.complexity_eq e] at hdel
  have hL₀ := unranked_complexity_induce_diff_leftSet_le hn hcomp habst habst_pref hcmp
  dsimp only [G, SX] at hdel; omega
/-! ### Main Technical Lemma -/
private def toInterfaceGraphInduceComplIso {k : ℕ} {U : Type*} (𝔾 : SubInterfaceGraph k U)
    (Y : Set U) : 𝔾.toInterfaceGraph.graph.induce {x : 𝔾.verts | (x : U) ∈ Y}ᶜ ≃g
      𝔾.graph.induce (𝔾.verts \ Y) where
  toEquiv := { toFun := fun z ↦ ⟨z.1.1, z.1.2, z.2⟩, invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2.2⟩
               left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
               right_inv := fun _ ↦ Subtype.ext rfl }
  map_rel_iff' := by intro _ _; rw [SubInterfaceGraph.toInterfaceGraph_graph]; rfl
private lemma subInterfaceGraph_induce_compl_le {k B : ℕ} {U : Type*} [Finite U]
    (𝔾 : SubInterfaceGraph k U)
    (hB : ∀ {X_U : Set U}, X_U ⊆ 𝔾.leftSet → complexity (𝔾.graph.induce (𝔾.verts \ X_U)) ≤ B)
    {X₀ : Set 𝔾.verts} (hX₀ : X₀ ⊆ 𝔾.toInterfaceGraph.leftSet) :
    complexity (𝔾.toInterfaceGraph.graph.induce X₀ᶜ) ≤ B := by
  have hX₀_eq : X₀ = {x : 𝔾.verts | (x : U) ∈ Subtype.val '' X₀} := Set.ext fun x ↦
    ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨_, hy, hxy⟩ ↦ Subtype.ext hxy ▸ hy⟩
  rw [hX₀_eq, Iso.complexity_eq (toInterfaceGraphInduceComplIso 𝔾 (Subtype.val '' X₀))]
  exact hB fun _ ⟨x, hx, hz⟩ ↦ hz ▸ (𝔾.mem_toInterfaceGraph_leftSet x).mp (hX₀ hx)
private lemma lift_id_eq_semigroupFinProd {S : Type*} [Semigroup S] :
    ∀ (F : FreeSemigroup S), FreeSemigroup.lift id F = semigroupFinProd (F.head :: F.tail).get
      (by simp)
  | ⟨a, []⟩ => by rw [semigroupFinProd_one]; change FreeSemigroup.lift id (.of a) = a; simp
  | ⟨a, b :: bs⟩ => by
    have hcons : FreeSemigroup.lift id ⟨a, b :: bs⟩ = a * FreeSemigroup.lift id ⟨b, bs⟩ := by
      change FreeSemigroup.lift id (FreeSemigroup.of a * ⟨b, bs⟩) = _
      simp only [map_mul, FreeSemigroup.lift_of, id_eq]
    rw [hcons, lift_id_eq_semigroupFinProd ⟨b, bs⟩, semigroupFinProd_succ]; rfl
private lemma transfer_represents_bound {k B : ℕ} {I : InterfaceClass k}
    {V₀ : Type*} [Finite V₀] (𝔾₀ : InterfaceGraph k V₀) (hrep₀ : 𝔾₀.Represents I)
    (hbound₀ : ∀ {X₀ : Set V₀}, X₀ ⊆ 𝔾₀.leftSet → complexity (𝔾₀.graph.induce X₀ᶜ) ≤ B)
    {V₁ : Type*} [Finite V₁] (𝔾₁ : InterfaceGraph k V₁) (hrep₁ : 𝔾₁.Represents I)
    {X₁ : Set V₁} (hX₁ : X₁ ⊆ 𝔾₁.leftSet) : complexity (𝔾₁.graph.induce X₁ᶜ) ≤ B := by
  obtain ⟨e⟩ := InterfaceGraph.isoClass_eq_iff.mp
    ((InterfaceGraph.represents_iff.mp hrep₀).trans (InterfaceGraph.represents_iff.mp hrep₁).symm)
  rw [← Iso.complexity_eq (e.induceComplGraphIso (X₁ := {u | e.toEquiv u ∈ X₁}) (X₂ := X₁)
    fun _ ↦ Iff.rfl)]; exact hbound₀ fun u hu ↦ (e.mem_leftSet_iff u).mp (hX₁ hu)
private lemma complexity_induce_compl_le_type0 {k : ℕ} (hk : 0 < k) :
    ∀ (m : ℕ) (w : FreeSemigroup (Abstraction k)), w.factorizationHeight = m →
      ∀ {V : Type} [Finite V] (𝔾 : InterfaceGraph k V), 𝔾.Represents (evalInterfaceWord w) →
        ∀ {X : Set V}, X ⊆ 𝔾.leftSet → complexity (𝔾.graph.induce Xᶜ) ≤ 3 * k * m - 1 := by
  classical
  intro m; induction m using Nat.strongRecOn with | ind m ih =>
  intro w hm V _ 𝔾 hrep X hX
  have hm_pos : 1 ≤ m := hm ▸ FreeSemigroup.one_le_factorizationHeight w
  have ih_sub {N : ℕ} (u : FreeSemigroup (Abstraction k)) (hu : u.factorizationHeight ≤ m - 1)
      (𝔾_u : SubInterfaceGraph k (Fin N)) (hrep_u : 𝔾_u.toInterfaceGraph.Represents
        (evalInterfaceWord u)) {Y : Set (Fin N)} (hY : Y ⊆ 𝔾_u.leftSet) :
      complexity (𝔾_u.graph.induce (𝔾_u.verts \ Y)) ≤ 3 * k * (m - 1) - 1 := by
    rw [← Iso.complexity_eq (toInterfaceGraphInduceComplIso 𝔾_u Y)]
    exact (ih u.factorizationHeight (by omega) u rfl 𝔾_u.toInterfaceGraph hrep_u fun x hx ↦
      (𝔾_u.mem_toInterfaceGraph_leftSet x).mpr (hY hx)).trans
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left (3 * k) hu) 1)
  rcases eq_or_lt_of_le hm_pos with rfl | hm2
  · have hw1 : w.length = 1 := FreeSemigroup.factorizationHeight_eq_one_iff.mp hm
    rcases w with ⟨A, _ | ⟨_, _⟩⟩
    · obtain ⟨N, 𝔾₀, hB₀, hrepA⟩ := A.exists_basic_rep
      refine transfer_represents_bound 𝔾₀ (evalInterfaceWord_of A ▸ hrepA)
        (fun {X₀} _ ↦ ?_) 𝔾 hrep hX
      have hcard₀ : Nat.card ↥X₀ᶜ ≤ 2 * k := (Set.ncard_univ ↥X₀ᶜ).symm.trans_le
        (((Set.ncard_coe X₀ᶜ).trans_le (Set.ncard_le_ncard (Set.subset_univ _))).trans
          ((Set.ncard_univ (Fin N)).trans_le (𝔾₀.card_le_two_mul_of_isBasic hB₀)))
      have hcmp₀ := complexity_le_natCard_sub_one (𝔾₀.graph.induce X₀ᶜ); omega
    · simp [FreeSemigroup.length] at hw1
  · have hw2 : 2 ≤ w.length := by
      have hlen1 : 1 ≤ w.length := Nat.succ_le_succ (Nat.zero_le _); by_contra hlt
      have := FreeSemigroup.factorizationHeight_eq_one_iff.mpr (show w.length = 1 by omega); omega
    have h3km : 3 * k * (m - 1) + 3 * k = 3 * k * m :=
      (Nat.mul_succ (3 * k) (m - 1)).symm.trans (congrArg (3 * k * ·) (Nat.sub_add_cancel hm_pos))
    have hpos_m1 : 1 ≤ 3 * k * (m - 1) := Nat.mul_pos (Nat.mul_pos (by omega) hk) (by omega)
    rcases FreeSemigroup.exists_factorization_witness hw2 with ⟨u, v, huv, hmax⟩ | ⟨F, hF, hmax⟩
    · rw [FreeSemigroup.isBinaryFactorization_iff] at huv
      obtain ⟨N, 𝔾_seq, hcomp_seq, hrep_seq⟩ := exists_compatibleSeq_representing
        (![evalInterfaceWord u, evalInterfaceWord v] : Fin 2 → InterfaceClass k)
      have hcomp₀₁ := isCompatibleSeq_two_iff.mp hcomp_seq
      let 𝔾_gl := (𝔾_seq 0).glue (𝔾_seq 1) hcomp₀₁
      have hrep_gl : 𝔾_gl.toInterfaceGraph.Represents (evalInterfaceWord w) := huv ▸
        evalInterfaceWord_mul u v ▸
          SubInterfaceGraph.glue_represents hcomp₀₁ (hrep_seq 0) (hrep_seq 1)
      refine transfer_represents_bound 𝔾_gl.toInterfaceGraph hrep_gl
        (subInterfaceGraph_induce_compl_le 𝔾_gl fun {X_U} hX_U ↦ ?_) 𝔾 hrep hX
      rw [SubInterfaceGraph.glue_leftSet] at hX_U
      have hcmp₀ := ih_sub u (by omega) (𝔾_seq 0) (hrep_seq 0) hX_U
      have hcmp₁ := ih_sub v (by omega) (𝔾_seq 1) (hrep_seq 1)
        (Y := (𝔾_seq 0).rightSet ∩ (𝔾_seq 1).leftSet) Set.inter_subset_right
      have hbin := binary_glue_complexity_le hcomp₀₁ hX_U; dsimp only [𝔾_gl] at *; omega
    · obtain ⟨hF_len, hF_lift, A, hA_idem, hF_eval⟩ :=
        FreeSemigroup.isUnrankedFactorization_iff.mp hF
      have hn1 : 1 ≤ (F.head :: F.tail).length := by
        have : 2 ≤ (F.head :: F.tail).length := by simpa [FreeSemigroup.length] using hF_len
        omega
      obtain ⟨N, 𝔾_seq, hcomp_seq, hrep_seq⟩ := exists_compatibleSeq_representing
        (fun i : Fin (F.head :: F.tail).length ↦ evalInterfaceWord ((F.head :: F.tail).get i))
      let 𝔾_gl := foldGlue 𝔾_seq hn1 hcomp_seq
      have hrep_gl : 𝔾_gl.toInterfaceGraph.Represents (evalInterfaceWord w) := by
        have hw_eq : evalInterfaceWord w = semigroupFinProd
            (fun i ↦ evalInterfaceWord ((F.head :: F.tail).get i)) hn1 := by
          rw [← hF_lift, ← map_semigroupFinProd evalInterfaceWord (F.head :: F.tail).get hn1]
          exact congrArg _ (lift_id_eq_semigroupFinProd F)
        exact hw_eq ▸ foldGlue_represents 𝔾_seq hn1 hcomp_seq hrep_seq
      have heval_u (i : Fin (F.head :: F.tail).length) :
          FreeSemigroup.eval ((F.head :: F.tail).get i) = A := hF_eval _ (List.get_mem _ i)
      refine transfer_represents_bound 𝔾_gl.toInterfaceGraph hrep_gl
        (subInterfaceGraph_induce_compl_le 𝔾_gl fun {X_U} hX_U ↦ ?_) 𝔾 hrep hX
      rw [foldGlue_leftSet] at hX_U
      have hcmp_parts (i : Fin (F.head :: F.tail).length) :
          complexity ((𝔾_seq i).graph.induce (unrankedPart 𝔾_seq i)) ≤ 3 * k * (m - 1) - 1 := by
        have hui_le := FreeSemigroup.le_maxFactorHeight_of_mem (List.get_mem (F.head :: F.tail) i)
        exact ih_sub ((F.head :: F.tail).get i) (by omega) (𝔾_seq i) (hrep_seq i) fun x hx ↦ by
          rw [unrankedCut_def] at hx; split_ifs at hx; exacts [hx, hx.2]
      have hunr := unranked_complexity_induce_diff_le hn1 hcomp_seq
        (unranked_abstraction_eq heval_u hrep_seq)
        (unranked_prefix_abstraction_eq hcomp_seq hA_idem heval_u hrep_seq) hcmp_parts hX_U
      dsimp only [𝔾_gl] at *; omega
/-- Main technical lemma: for every positive integer `k`, nonempty word `w` over `Abstraction k`,
finite representative `𝔾` of `evalInterfaceWord w`, and subset `X ⊆ 𝔾.leftSet`, the complexity of
`𝔾.graph - X` is at most `3 * k * w.factorizationHeight - 1`. -/
theorem complexity_induce_compl_le_of_represents {k : ℕ} (hk : 0 < k)
    (w : FreeSemigroup (Abstraction k)) {V : Type*} [Finite V] (𝔾 : InterfaceGraph k V)
    (hrep : 𝔾.Represents (evalInterfaceWord w)) {X : Set V} (hX : X ⊆ 𝔾.leftSet) :
    complexity (𝔾.graph.induce Xᶜ) ≤ 3 * k * w.factorizationHeight - 1 := by
  obtain ⟨N, 𝔾₀, hrep₀⟩ := (evalInterfaceWord w).exists_rep
  exact transfer_represents_bound 𝔾₀ hrep₀
    (fun hX₀ ↦ complexity_induce_compl_le_type0 hk _ w rfl 𝔾₀ hrep₀ hX₀) 𝔾 hrep hX
end Papers.arxiv_2602_24270
