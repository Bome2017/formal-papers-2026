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

public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2602_24270.InterfaceGraph
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-!
# Graph Torsos, Interface Abstractions, and the Abstraction Semigroup

Formalization of graph torsos `torso(G, X)`, basic interface torsos, abstractions `⟦𝔾⟧` and `⟦I⟧`,
the finite set `𝒜_k` (`Abstraction k`) with its `2^k 2^k 2^k 2^{(2k)^2}` cardinality bound,
associativity of `⊞` giving `Semigroup (Abstraction k)`, the semigroup homomorphism
`abstractionHom : InterfaceClass k →ₙ* Abstraction k`, and word evaluation `evalInterfaceWord`
under standard Lean axioms, following Bourneuf, Joret, Micek, Milanič, and Pilipczuk
(`arXiv:2602.24270v1`).

## Main declarations

* `Papers.arxiv_2602_24270.torsoGraph`, `ambientTorsoGraph`: graph torsos `torso(G, X)` on `X`
  and `U`, with `induce_ambientTorsoGraph` and idempotence `ambientTorsoGraph_idem`.
* `Papers.arxiv_2602_24270.InterfaceGraph.torsoBasic`, `SubInterfaceGraph.torsoBasic`: basic
  interface graphs formed by taking the torso on `leftSet ∪ rightSet`.
* `Papers.arxiv_2602_24270.InterfaceGraph.abstractionClass`, `InterfaceClass.abstraction`:
  abstractions `⟦𝔾⟧` and `⟦I⟧`, with `abstractionClass_eq_isoClass_of_isBasic` and
  `InterfaceClass.abstraction_idem`.
* `Papers.arxiv_2602_24270.Abstraction`: the finite set `𝒜_k` with `Fintype`, `Nonempty`, and
  explicit bound `card_abstraction_le`.
* `Papers.arxiv_2602_24270.Abstraction.boxplus`, `Abstraction.boxplus_assoc`,
  `instSemigroupAbstraction`, `abstractionHom`: binary operation `⊞`, `Semigroup (Abstraction k)`,
  and semigroup homomorphism `(ℐ_k, ⊕) → (𝒜_k, ⊞)`.
* `Papers.arxiv_2602_24270.evalInterfaceWord`, `abstractionHom_evalInterfaceWord`: evaluation
  `I_w = A₁ ⊕ ⋯ ⊕ A_n` for `w ∈ 𝒜_k⁺` and the identity `⟦I_w⟧ = [w]_{𝒜_k}`.

## Source correspondence

* Section 2: basic `k`-interface graphs, `torso(G, X)`, abstractions
  `⟦𝔾⟧` and `⟦I⟧`, finiteness and `2^k 2^k 2^k 2^{(2k)^2}` bound for `𝒜_k`, operation `⊞`, and
  homomorphism statement.
* Section 3.3: word interface class `I_w` and `\label{lem:abst-Iw-is-w}`.
* Appendix A: associativity of `⊞` on `𝒜_k`.
* Appendix B: `⟦·⟧ : (ℐ_k, ⊕) → (𝒜_k, ⊞)` is a semigroup
  homomorphism.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_24270

open SimpleGraph

/-! ### Graph Torsos -/

/-- The torso of a simple graph `G` with respect to `X`, defined on vertex subtype `X` where two
distinct vertices are adjacent iff they are connected in `G` by a path internally avoiding `X`. -/
def torsoGraph {U : Type*} (G : SimpleGraph U) (X : Set U) : SimpleGraph X where
  Adj x₁ x₂ := (x₁ : U) ≠ (x₂ : U) ∧ ∃ p : G.Walk (x₁ : U) (x₂ : U), p.IsPath ∧
    ∀ z ∈ p.support, z ∈ X → z = (x₁ : U) ∨ z = (x₂ : U)
  symm := ⟨fun _ _ ⟨hne, p, hp, havoid⟩ ↦ ⟨hne.symm, p.reverse, hp.reverse, fun z hz hzX ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hz; exact (havoid z hz hzX).symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem torsoGraph_def {U : Type*} (G : SimpleGraph U) (X : Set U) :
    (torsoGraph G X).Adj = fun x₁ x₂ : X ↦ (x₁ : U) ≠ (x₂ : U) ∧
      ∃ p : G.Walk (x₁ : U) (x₂ : U), p.IsPath ∧
        ∀ z ∈ p.support, z ∈ X → z = (x₁ : U) ∨ z = (x₂ : U) := by rw [torsoGraph]
@[simp, grind =] theorem torsoGraph_adj {U : Type*} {G : SimpleGraph U} {X : Set U} {x₁ x₂ : X} :
    (torsoGraph G X).Adj x₁ x₂ ↔ (x₁ : U) ≠ (x₂ : U) ∧ ∃ p : G.Walk (x₁ : U) (x₂ : U), p.IsPath ∧
      ∀ z ∈ p.support, z ∈ X → z = (x₁ : U) ∨ z = (x₂ : U) := by rw [torsoGraph]

/-- Ambient version of `torso(G, X)` on the full vertex type `U`, supported on `X`. -/
def ambientTorsoGraph {U : Type*} (G : SimpleGraph U) (X : Set U) : SimpleGraph U where
  Adj u v := u ≠ v ∧ u ∈ X ∧ v ∈ X ∧
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ z ∈ p.support, z ∈ X → z = u ∨ z = v
  symm := ⟨fun _ _ ⟨hne, hu, hv, p, hp, havoid⟩ ↦ ⟨hne.symm, hv, hu, p.reverse, hp.reverse,
    fun z hz hzX ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz; exact (havoid z hz hzX).symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem ambientTorsoGraph_def {U : Type*} (G : SimpleGraph U) (X : Set U) :
    (ambientTorsoGraph G X).Adj = fun u v : U ↦ u ≠ v ∧ u ∈ X ∧ v ∈ X ∧
      ∃ p : G.Walk u v, p.IsPath ∧ ∀ z ∈ p.support, z ∈ X → z = u ∨ z = v := by
  rw [ambientTorsoGraph]
@[simp, grind =] theorem ambientTorsoGraph_adj {U : Type*} {G : SimpleGraph U} {X : Set U}
    {u v : U} : (ambientTorsoGraph G X).Adj u v ↔ u ≠ v ∧ u ∈ X ∧ v ∈ X ∧
      ∃ p : G.Walk u v, p.IsPath ∧ ∀ z ∈ p.support, z ∈ X → z = u ∨ z = v := by
  rw [ambientTorsoGraph]

/-- Inducing `ambientTorsoGraph G X` on `X` recovers `torsoGraph G X`. -/
@[simp, grind =] theorem induce_ambientTorsoGraph {U : Type*} (G : SimpleGraph U) (X : Set U) :
    (ambientTorsoGraph G X).induce X = torsoGraph G X := by ext x₁ x₂; simp [x₁.2, x₂.2]

/-- Walk characterization of adjacency in `ambientTorsoGraph G X`. -/
theorem ambientTorsoGraph_adj_iff_exists_walk {U : Type*} {G : SimpleGraph U} {X : Set U}
    {u v : U} : (ambientTorsoGraph G X).Adj u v ↔ u ≠ v ∧ u ∈ X ∧ v ∈ X ∧
      ∃ p : G.Walk u v, ∀ z ∈ p.support, z ∈ X → z = u ∨ z = v := by
  classical
  rw [ambientTorsoGraph_adj]; exact ⟨fun ⟨hne, hu, hv, p, _, havoid⟩ ↦ ⟨hne, hu, hv, p, havoid⟩,
    fun ⟨hne, hu, hv, p, havoid⟩ ↦ ⟨hne, hu, hv, (p.toPath : G.Walk u v), p.bypass_isPath,
      fun z hz hzX ↦ havoid z (p.support_toPath_subset_support hz) hzX⟩⟩

/-- Adjacency in `torsoGraph G X` is equivalently witnessed by a walk internally avoiding `X`. -/
theorem torsoGraph_adj_iff_exists_walk {U : Type*} {G : SimpleGraph U} {X : Set U} {x₁ x₂ : X} :
    (torsoGraph G X).Adj x₁ x₂ ↔ (x₁ : U) ≠ (x₂ : U) ∧
      ∃ p : G.Walk (x₁ : U) (x₂ : U), ∀ z ∈ p.support, z ∈ X → z = (x₁ : U) ∨ z = (x₂ : U) := by
  simpa [← induce_ambientTorsoGraph, x₁.2, x₂.2] using
    ambientTorsoGraph_adj_iff_exists_walk (G := G) (X := X) (u := x₁.1) (v := x₂.1)

/-- Adjacent vertices of `G` that both lie in `X` are adjacent in `ambientTorsoGraph G X`. -/
theorem adj_ambientTorsoGraph_of_adj {U : Type*} {G : SimpleGraph U} {X : Set U} {u v : U}
    (hadj : G.Adj u v) (hu : u ∈ X) (hv : v ∈ X) : (ambientTorsoGraph G X).Adj u v := by
  rw [ambientTorsoGraph_adj_iff_exists_walk]
  refine ⟨G.ne_of_adj hadj, hu, hv, Walk.cons hadj Walk.nil, fun z hz _ ↦ ?_⟩
  simpa only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
    using hz

/-- Vertices in `X` that are adjacent in `G` are adjacent in `torsoGraph G X`. -/
theorem adj_torsoGraph_of_adj {U : Type*} {G : SimpleGraph U} {X : Set U} {x₁ x₂ : X}
    (hadj : G.Adj (x₁ : U) (x₂ : U)) : (torsoGraph G X).Adj x₁ x₂ := by
  simpa [← induce_ambientTorsoGraph] using adj_ambientTorsoGraph_of_adj hadj x₁.2 x₂.2

private theorem adj_of_walk_avoid_all {U : Type*} {G : SimpleGraph U} {u v : U}
    (hne : u ≠ v) (p : G.Walk u v) (havoid : ∀ z ∈ p.support, z = u ∨ z = v) : G.Adj u v := by
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj q =>
    exact (havoid _ (List.mem_cons_of_mem _ q.start_mem_support)).elim
      (fun hw ↦ absurd hw.symm (G.ne_of_adj hadj)) (fun hw ↦ hw ▸ hadj)

/-- When `X = Set.univ`, adjacency in `torsoGraph G Set.univ` agrees with adjacency in `G`. -/
theorem torsoGraph_univ_adj {U : Type*} {G : SimpleGraph U}
    {x₁ x₂ : (Set.univ : Set U)} : (torsoGraph G Set.univ).Adj x₁ x₂ ↔ G.Adj x₁.1 x₂.1 :=
  ⟨fun h ↦ let ⟨hne, p, _, havoid⟩ := torsoGraph_adj.mp h
    adj_of_walk_avoid_all hne p fun z hz ↦ havoid z hz trivial, adj_torsoGraph_of_adj⟩

/-- Taking the ambient torso with respect to `X` is idempotent. -/
@[simp, grind =] theorem ambientTorsoGraph_idem {U : Type*} (G : SimpleGraph U) (X : Set U) :
    ambientTorsoGraph (ambientTorsoGraph G X) X = ambientTorsoGraph G X := by
  ext u v; refine ⟨fun h ↦ ?_, fun h ↦ adj_ambientTorsoGraph_of_adj h h.2.1 h.2.2.1⟩
  obtain ⟨hne, _, _, p, _, havoid⟩ := ambientTorsoGraph_adj.mp h; cases p with
  | nil => exact absurd rfl hne
  | cons hadj q =>
    exact (havoid _ (List.mem_cons_of_mem _ q.start_mem_support)
      (ambientTorsoGraph_adj.mp hadj).2.2.1).elim
      (fun hw ↦ absurd hw.symm (ambientTorsoGraph_adj.mp hadj).1) (fun hw ↦ hw ▸ hadj)

private theorem torsoGraph_adj_map {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    (e : G₁ ≃g G₂) {X₁ : Set U₁} {X₂ : Set U₂} (hX : ∀ u : U₁, e u ∈ X₂ ↔ u ∈ X₁)
    {x₁ x₂ : X₁} (hadj : (torsoGraph G₁ X₁).Adj x₁ x₂) :
    (torsoGraph G₂ X₂).Adj ⟨e x₁.1, (hX x₁.1).mpr x₁.2⟩ ⟨e x₂.1, (hX x₂.1).mpr x₂.2⟩ := by
  obtain ⟨hne, p, havoid⟩ := torsoGraph_adj_iff_exists_walk.mp hadj
  rw [torsoGraph_adj_iff_exists_walk]
  refine ⟨fun h_eq ↦ hne (e.injective h_eq), p.map e.toHom, fun z' hz' hz'X₂ ↦ ?_⟩
  rw [Walk.support_map, List.mem_map] at hz'; obtain ⟨z, hz, rfl⟩ := hz'
  exact (havoid z hz ((hX z).mp hz'X₂)).imp (congrArg e) (congrArg e)

/-- Graph isomorphism `torsoGraph G₁ X₁ ≃g torsoGraph G₂ X₂` induced by `e : G₁ ≃g G₂`
preserving the distinguished vertex subset (`e u ∈ X₂ ↔ u ∈ X₁`). -/
def torsoGraphIso {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    (e : G₁ ≃g G₂) {X₁ : Set U₁} {X₂ : Set U₂} (hX : ∀ u : U₁, e u ∈ X₂ ↔ u ∈ X₁) :
    torsoGraph G₁ X₁ ≃g torsoGraph G₂ X₂ where
  toEquiv := ⟨fun x ↦ ⟨e x.1, (hX x.1).mpr x.2⟩,
    fun y ↦ ⟨e.symm y.1, (hX (e.symm y.1)).mp (by simp)⟩,
    fun x ↦ Subtype.ext (e.symm_apply_apply x.1), fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩
  map_rel_iff' := ⟨fun hadj ↦ by
      have hX' : ∀ v : U₂, e.symm v ∈ X₁ ↔ v ∈ X₂ := fun v ↦ by
        simpa [e.apply_symm_apply] using (hX (e.symm v)).symm
      convert torsoGraph_adj_map e.symm hX' hadj using 1 <;>
        exact Subtype.ext (e.symm_apply_apply _).symm,
    torsoGraph_adj_map e hX⟩

/-! ### Basic Interface Torsos and Abstractions -/

/-- The union `leftSet ∪ rightSet` of a `k`-interface graph is always finite. -/
instance InterfaceGraph.instFiniteBoundary {k : ℕ} {V : Type*} (𝔾 : InterfaceGraph k V) :
    Finite ↑(𝔾.leftSet ∪ 𝔾.rightSet) := (𝔾.finite_leftSet.union 𝔾.finite_rightSet).to_subtype

/-- The basic `k`-interface graph `(torso(G, L ∪ R), φ|_{L ∪ R}, L, R)` associated with `𝔾`. -/
def InterfaceGraph.torsoBasic {k : ℕ} {V : Type*}
    (𝔾 : InterfaceGraph k V) : InterfaceGraph k ↑(𝔾.leftSet ∪ 𝔾.rightSet) where
  graph := torsoGraph 𝔾.graph (𝔾.leftSet ∪ 𝔾.rightSet); label v := 𝔾.label v.1
  leftSet := {v | v.1 ∈ 𝔾.leftSet}; rightSet := {v | v.1 ∈ 𝔾.rightSet}
  injOn_leftSet _ hu _ hv h := Subtype.ext (𝔾.injOn_leftSet hu hv h)
  injOn_rightSet _ hu _ hv h := Subtype.ext (𝔾.injOn_rightSet hu hv h)

@[simp, grind =] theorem InterfaceGraph.torsoBasic_graph {k : ℕ} {V : Type*}
    (𝔾 : InterfaceGraph k V) :
    𝔾.torsoBasic.graph = torsoGraph 𝔾.graph (𝔾.leftSet ∪ 𝔾.rightSet) := by rw [torsoBasic]
@[simp, grind =] theorem InterfaceGraph.torsoBasic_label {k : ℕ} {V : Type*}
    (𝔾 : InterfaceGraph k V) (v : ↑(𝔾.leftSet ∪ 𝔾.rightSet)) :
    𝔾.torsoBasic.label v = 𝔾.label v.1 := by rw [torsoBasic]
@[simp, grind =] theorem InterfaceGraph.mem_torsoBasic_leftSet {k : ℕ} {V : Type*}
    (𝔾 : InterfaceGraph k V) (v : ↑(𝔾.leftSet ∪ 𝔾.rightSet)) :
    v ∈ 𝔾.torsoBasic.leftSet ↔ v.1 ∈ 𝔾.leftSet := by rw [torsoBasic]; rfl
@[simp, grind =] theorem InterfaceGraph.mem_torsoBasic_rightSet {k : ℕ} {V : Type*}
    (𝔾 : InterfaceGraph k V) (v : ↑(𝔾.leftSet ∪ 𝔾.rightSet)) :
    v ∈ 𝔾.torsoBasic.rightSet ↔ v.1 ∈ 𝔾.rightSet := by rw [torsoBasic]; rfl

/-- For every `k`-interface graph `𝔾`, its boundary torso `𝔾.torsoBasic` is basic. -/
theorem InterfaceGraph.isBasic_torsoBasic {k : ℕ} {V : Type*} (𝔾 : InterfaceGraph k V) :
    𝔾.torsoBasic.IsBasic := by rw [isBasic_iff, Set.eq_univ_iff_forall]; exact fun v ↦ v.2

/-- If `𝔾` is already basic, `𝔾.torsoBasic` is canonically isomorphic to `𝔾`. -/
def InterfaceGraph.torsoBasicIsoOfIsBasic {k : ℕ} {V : Type*} {𝔾 : InterfaceGraph k V}
    (hB : 𝔾.IsBasic) : InterfaceIso 𝔾.torsoBasic 𝔾 where
  toEquiv := ⟨Subtype.val, fun v ↦ ⟨v, (isBasic_iff.mp hB).symm ▸ Set.mem_univ v⟩,
    fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  map_adj_iff := by
    rw [torsoBasic_graph]; refine ⟨adj_torsoGraph_of_adj, fun h ↦ ?_⟩
    obtain ⟨hne, p, _, havoid⟩ := torsoGraph_adj.mp h
    exact adj_of_walk_avoid_all hne p fun z hz ↦
      havoid z hz ((isBasic_iff.mp hB).symm ▸ Set.mem_univ z)
  map_label _ := by simp
  mem_leftSet_iff _ := by simp
  mem_rightSet_iff _ := by simp

/-- An `InterfaceIso` between `𝔾₁` and `𝔾₂` induces an `InterfaceIso` on their basic torsos. -/
def InterfaceIso.torsoBasicIso {k : ℕ} {V₁ V₂ : Type*} {𝔾₁ : InterfaceGraph k V₁}
    {𝔾₂ : InterfaceGraph k V₂} (e : InterfaceIso 𝔾₁ 𝔾₂) :
    InterfaceIso 𝔾₁.torsoBasic 𝔾₂.torsoBasic :=
  let tIso := torsoGraphIso ⟨e.toEquiv, e.map_adj_iff⟩
    (X₁ := 𝔾₁.leftSet ∪ 𝔾₁.rightSet) (X₂ := 𝔾₂.leftSet ∪ 𝔾₂.rightSet)
    (fun u ↦ or_congr (e.mem_leftSet_iff u) (e.mem_rightSet_iff u))
  ⟨tIso.toEquiv, by simp only [InterfaceGraph.torsoBasic_graph]; exact tIso.map_rel_iff',
    fun x ↦ by simp only [InterfaceGraph.torsoBasic_label]; exact e.map_label x.1,
    fun x ↦ by simp only [InterfaceGraph.mem_torsoBasic_leftSet]; exact e.mem_leftSet_iff x.1,
    fun x ↦ by simp only [InterfaceGraph.mem_torsoBasic_rightSet]; exact e.mem_rightSet_iff x.1⟩

/-- Ambient basic torso `(torso(G, L ∪ R), φ|_{L ∪ R}, L, R)` of an ambient interface graph. -/
def SubInterfaceGraph.torsoBasic {k : ℕ} {U : Type*}
    (𝔾 : SubInterfaceGraph k U) : SubInterfaceGraph k U where
  verts := 𝔾.leftSet ∪ 𝔾.rightSet
  graph := ambientTorsoGraph 𝔾.graph (𝔾.leftSet ∪ 𝔾.rightSet)
  adj_mem_verts _ _ h := ⟨(ambientTorsoGraph_adj.mp h).2.1, (ambientTorsoGraph_adj.mp h).2.2.1⟩
  label x := 𝔾.label ⟨x.1, (Set.union_subset 𝔾.leftSet_subset 𝔾.rightSet_subset) x.2⟩
  leftSet := 𝔾.leftSet; rightSet := 𝔾.rightSet
  leftSet_subset := Set.subset_union_left; rightSet_subset := Set.subset_union_right
  injOn_leftSet _ hu _ hv hlbl := 𝔾.injOn_leftSet hu hv hlbl
  injOn_rightSet _ hu _ hv hlbl := 𝔾.injOn_rightSet hu hv hlbl

@[simp, grind =] theorem SubInterfaceGraph.torsoBasic_verts {k : ℕ} {U : Type*}
    (𝔾 : SubInterfaceGraph k U) : 𝔾.torsoBasic.verts = 𝔾.leftSet ∪ 𝔾.rightSet := by
  rw [torsoBasic]
@[simp, grind =] theorem SubInterfaceGraph.torsoBasic_graph {k : ℕ} {U : Type*}
    (𝔾 : SubInterfaceGraph k U) :
    𝔾.torsoBasic.graph = ambientTorsoGraph 𝔾.graph (𝔾.leftSet ∪ 𝔾.rightSet) := by rw [torsoBasic]
@[simp, grind =] theorem SubInterfaceGraph.torsoBasic_leftSet {k : ℕ} {U : Type*}
    (𝔾 : SubInterfaceGraph k U) : 𝔾.torsoBasic.leftSet = 𝔾.leftSet := by rw [torsoBasic]
@[simp, grind =] theorem SubInterfaceGraph.torsoBasic_rightSet {k : ℕ} {U : Type*}
    (𝔾 : SubInterfaceGraph k U) : 𝔾.torsoBasic.rightSet = 𝔾.rightSet := by rw [torsoBasic]
@[simp, grind =] theorem SubInterfaceGraph.torsoBasic_label {k : ℕ} {U : Type*}
    (𝔾 : SubInterfaceGraph k U) (u : U) (hT : u ∈ 𝔾.torsoBasic.verts) (hG : u ∈ 𝔾.verts) :
    𝔾.torsoBasic.label ⟨u, hT⟩ = 𝔾.label ⟨u, hG⟩ := by dsimp only [torsoBasic]

/-- Idempotence of `SubInterfaceGraph.torsoBasic`. -/
@[simp, grind =] theorem SubInterfaceGraph.torsoBasic_idem {k : ℕ} {U : Type*}
    (𝔾 : SubInterfaceGraph k U) : 𝔾.torsoBasic.torsoBasic = 𝔾.torsoBasic :=
  ext_of_eq rfl (ambientTorsoGraph_idem _ _) (fun _ _ _ ↦ rfl) rfl rfl

/-- The standalone interface graph associated with `𝔾.torsoBasic` is basic. -/
theorem SubInterfaceGraph.isBasic_torsoBasic_toInterfaceGraph {k : ℕ} {U : Type*}
    (𝔾 : SubInterfaceGraph k U) : 𝔾.torsoBasic.toInterfaceGraph.IsBasic := by
  rw [InterfaceGraph.isBasic_iff, Set.eq_univ_iff_forall]; intro x
  exact (𝔾.torsoBasic_verts ▸ x.2 : x.1 ∈ 𝔾.leftSet ∪ 𝔾.rightSet).imp
    (fun hL ↦ (𝔾.torsoBasic.mem_toInterfaceGraph_leftSet x).mpr (𝔾.torsoBasic_leftSet ▸ hL))
    (fun hR ↦ (𝔾.torsoBasic.mem_toInterfaceGraph_rightSet x).mpr (𝔾.torsoBasic_rightSet ▸ hR))

/-- The vertex set of `𝔾.torsoBasic` is always finite, regardless of whether `U` is finite. -/
instance SubInterfaceGraph.instFiniteTorsoBasicVerts {k : ℕ} {U : Type*}
    (𝔾 : SubInterfaceGraph k U) : Finite 𝔾.torsoBasic.verts := by
  have hL : 𝔾.leftSet.Finite := (𝔾.toInterfaceGraph.finite_leftSet.image Subtype.val).subset
    fun u hu ↦ ⟨⟨u, 𝔾.leftSet_subset hu⟩, (𝔾.mem_toInterfaceGraph_leftSet _).mpr hu, rfl⟩
  have hR : 𝔾.rightSet.Finite := (𝔾.toInterfaceGraph.finite_rightSet.image Subtype.val).subset
    fun u hu ↦ ⟨⟨u, 𝔾.rightSet_subset hu⟩, (𝔾.mem_toInterfaceGraph_rightSet _).mpr hu, rfl⟩
  rw [torsoBasic_verts]; exact (hL.union hR).to_subtype

private theorem walk_induce_of_adj_mem {U : Type*} {G : SimpleGraph U} {V : Set U}
    (hadjV : ∀ ⦃u v : U⦄, G.Adj u v → u ∈ V ∧ v ∈ V) {u v : U} (hu : u ∈ V) (hv : v ∈ V)
    (p : G.Walk u v) :
    ∃ q : (G.induce V).Walk ⟨u, hu⟩ ⟨v, hv⟩, q.support.map Subtype.val = p.support := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | cons hadj _ ih =>
    obtain ⟨q, hq⟩ := ih (hadjV hadj).2 hv
    exact ⟨.cons (SimpleGraph.induce_adj.mpr hadj) q, by simp [hq]⟩

private theorem walk_of_induce {U : Type*} {G : SimpleGraph U} {V : Set U} {x y : V}
    (q : (G.induce V).Walk x y) :
    ∃ p : G.Walk x.1 y.1, p.support = q.support.map Subtype.val := by
  induction q with
  | nil => exact ⟨.nil, rfl⟩
  | cons hadj _ ih =>
    obtain ⟨p, hp⟩ := ih; exact ⟨.cons (SimpleGraph.induce_adj.mp hadj) p, by simp [hp]⟩

/-- Canonical `InterfaceIso` between `(𝔾.torsoBasic).toInterfaceGraph` and
`(𝔾.toInterfaceGraph).torsoBasic`. -/
def SubInterfaceGraph.torsoBasicIso {k : ℕ} {U : Type*} (𝔾 : SubInterfaceGraph k U) :
    InterfaceIso 𝔾.torsoBasic.toInterfaceGraph 𝔾.toInterfaceGraph.torsoBasic where
  toEquiv := ⟨fun x ↦
      ⟨⟨x.1, (Set.union_subset 𝔾.leftSet_subset 𝔾.rightSet_subset) (torsoBasic_verts 𝔾 ▸ x.2)⟩,
        (torsoBasic_verts 𝔾 ▸ x.2 : x.1 ∈ 𝔾.leftSet ∪ 𝔾.rightSet).imp
          (𝔾.mem_toInterfaceGraph_leftSet _).mpr (𝔾.mem_toInterfaceGraph_rightSet _).mpr⟩,
    fun y ↦ ⟨y.1.1, (torsoBasic_verts 𝔾).symm ▸
      y.2.imp (𝔾.mem_toInterfaceGraph_leftSet _).mp (𝔾.mem_toInterfaceGraph_rightSet _).mp⟩,
    fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  map_adj_iff {x₁ x₂} := by
    simp only [InterfaceGraph.torsoBasic_graph, toInterfaceGraph_graph, induce_adj,
      torsoBasic_graph, Equiv.coe_fn_mk, torsoGraph_adj_iff_exists_walk,
      ambientTorsoGraph_adj_iff_exists_walk]
    refine ⟨fun ⟨hne, q, havoid⟩ ↦ ⟨fun h ↦ hne (Subtype.ext h), ?_⟩,
      fun ⟨hne, _, _, p, havoid⟩ ↦ ⟨fun h ↦ hne (Subtype.mk.inj h), ?_⟩⟩
    · obtain ⟨p, hp⟩ := walk_of_induce q
      refine ⟨torsoBasic_verts 𝔾 ▸ x₁.2, torsoBasic_verts 𝔾 ▸ x₂.2, p, fun z hz hzB ↦ ?_⟩
      rw [hp, List.mem_map] at hz; obtain ⟨w, hw, rfl⟩ := hz
      have hwB := hzB.imp (𝔾.mem_toInterfaceGraph_leftSet w).mpr
        (𝔾.mem_toInterfaceGraph_rightSet w).mpr
      exact (havoid w hw hwB).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · obtain ⟨q, hq⟩ := walk_induce_of_adj_mem 𝔾.adj_mem_verts _ _ p
      exact ⟨q, fun w hw hwB ↦ (havoid w.1 (hq ▸ List.mem_map_of_mem hw)
        (hwB.imp (𝔾.mem_toInterfaceGraph_leftSet w).mp
          (𝔾.mem_toInterfaceGraph_rightSet w).mp)).imp Subtype.ext Subtype.ext⟩
  map_label x := by
    simp only [InterfaceGraph.torsoBasic_label, toInterfaceGraph_label, Equiv.coe_fn_mk]
    exact (torsoBasic_label 𝔾 x.1 x.2 _).symm
  mem_leftSet_iff _ := by simp
  mem_rightSet_iff _ := by simp

/-- The abstraction `⟦𝔾⟧` in `InterfaceClass k` of a `k`-interface graph `𝔾`. -/
noncomputable def InterfaceGraph.abstractionClass {k : ℕ} {V : Type*}
    (𝔾 : InterfaceGraph k V) : InterfaceClass k := 𝔾.torsoBasic.isoClass

theorem InterfaceGraph.abstractionClass_def {k : ℕ} {V : Type*} (𝔾 : InterfaceGraph k V) :
    𝔾.abstractionClass = 𝔾.torsoBasic.isoClass := by rw [abstractionClass]
theorem InterfaceGraph.abstractionClass_eq_iff {k : ℕ} {V₁ V₂ : Type*}
    {𝔾₁ : InterfaceGraph k V₁} {𝔾₂ : InterfaceGraph k V₂} :
    𝔾₁.abstractionClass = 𝔾₂.abstractionClass ↔
      Nonempty (InterfaceIso 𝔾₁.torsoBasic 𝔾₂.torsoBasic) := isoClass_eq_iff

/-- Isomorphic `k`-interface graphs have equal `abstractionClass`. -/
theorem InterfaceIso.abstractionClass_eq {k : ℕ} {V₁ V₂ : Type*}
    {𝔾₁ : InterfaceGraph k V₁} {𝔾₂ : InterfaceGraph k V₂} (e : InterfaceIso 𝔾₁ 𝔾₂) :
    𝔾₁.abstractionClass = 𝔾₂.abstractionClass :=
  InterfaceGraph.isoClass_eq_iff.mpr ⟨e.torsoBasicIso⟩

/-- The isomorphism class of `(𝔾.torsoBasic).toInterfaceGraph` equals `𝔾.toInterfaceGraph`'s
abstraction class. -/
@[simp, grind =] theorem SubInterfaceGraph.torsoBasic_toInterfaceGraph_isoClass {k : ℕ}
    {U : Type*} (𝔾 : SubInterfaceGraph k U) :
    𝔾.torsoBasic.toInterfaceGraph.isoClass = 𝔾.toInterfaceGraph.abstractionClass :=
  InterfaceGraph.isoClass_eq_iff.mpr ⟨𝔾.torsoBasicIso⟩

/-- For any finite basic `k`-interface graph `𝔾`, its abstraction class equals its `isoClass`. -/
theorem InterfaceGraph.abstractionClass_eq_isoClass_of_isBasic {k : ℕ}
    {V : Type*} [Finite V] {𝔾 : InterfaceGraph k V} (hB : 𝔾.IsBasic) :
    𝔾.abstractionClass = 𝔾.isoClass := isoClass_eq_iff.mpr ⟨𝔾.torsoBasicIsoOfIsBasic hB⟩

@[simp, grind =] theorem InterfaceGraph.torsoBasic_abstractionClass {k : ℕ} {V : Type*}
    (𝔾 : InterfaceGraph k V) : 𝔾.torsoBasic.abstractionClass = 𝔾.abstractionClass :=
  𝔾.torsoBasic.abstractionClass_eq_isoClass_of_isBasic 𝔾.isBasic_torsoBasic

/-- The abstraction `⟦I⟧` in `InterfaceClass k` of an isomorphism class `I : InterfaceClass k`. -/
noncomputable def InterfaceClass.abstraction {k : ℕ} (I : InterfaceClass k) : InterfaceClass k :=
  I.exists_rep.choose_spec.choose.abstractionClass

/-- The abstraction of `𝔾.isoClass` is `𝔾.abstractionClass`. -/
@[simp, grind =] theorem InterfaceClass.abstraction_isoClass {k : ℕ} {V : Type*} [Finite V]
    (𝔾 : InterfaceGraph k V) : InterfaceClass.abstraction 𝔾.isoClass = 𝔾.abstractionClass := by
  dsimp only [abstraction]; set hex := 𝔾.isoClass.exists_rep
  obtain ⟨e⟩ := InterfaceGraph.isoClass_eq_iff.mp
    (InterfaceGraph.represents_iff.mp hex.choose_spec.choose_spec)
  exact e.abstractionClass_eq

/-- If `𝔾` represents `I`, then `InterfaceClass.abstraction I = 𝔾.abstractionClass`. -/
theorem InterfaceGraph.Represents.abstraction_eq {k : ℕ} {V : Type*} [Finite V]
    {𝔾 : InterfaceGraph k V} {I : InterfaceClass k} (h : 𝔾.Represents I) :
    InterfaceClass.abstraction I = 𝔾.abstractionClass := by
  rw [← InterfaceGraph.represents_iff.mp h, InterfaceClass.abstraction_isoClass]

/-- Idempotence `⟦⟦I⟧⟧ = ⟦I⟧` of `InterfaceClass.abstraction`. -/
@[simp, grind =] theorem InterfaceClass.abstraction_idem {k : ℕ} (I : InterfaceClass k) :
    InterfaceClass.abstraction (InterfaceClass.abstraction I) = InterfaceClass.abstraction I := by
  obtain ⟨_, 𝔾, h𝔾⟩ := I.exists_rep
  rw [h𝔾.abstraction_eq, InterfaceGraph.abstractionClass_def, abstraction_isoClass,
    InterfaceGraph.torsoBasic_abstractionClass, ← InterfaceGraph.abstractionClass_def]

/-! ### The Finite Set `𝒜_k` (`Abstraction k`) and Explicit Cardinality Bound -/

/-- The type `𝒜_k` of all abstractions of `k`-interface graphs, realized as the subtype of fixed
points of `InterfaceClass.abstraction` inside `InterfaceClass k`. -/
@[expose] def Abstraction (k : ℕ) : Type :=
  {I : InterfaceClass k // InterfaceClass.abstraction I = I}

@[ext] theorem Abstraction.ext {k : ℕ} {A₁ A₂ : Abstraction k} (h : A₁.val = A₂.val) :
    A₁ = A₂ := Subtype.ext h
@[simp, grind =] theorem Abstraction.abstraction_val {k : ℕ} (A : Abstraction k) :
    InterfaceClass.abstraction A.val = A.val := A.property

/-- A class `I : InterfaceClass k` satisfies `InterfaceClass.abstraction I = I` iff it is the
abstraction class of some finite `k`-interface graph on `Fin m`. -/
theorem mem_abstraction_iff_exists_abstractionClass {k : ℕ} {I : InterfaceClass k} :
    InterfaceClass.abstraction I = I ↔
      ∃ (m : ℕ) (𝔾 : InterfaceGraph k (Fin m)), I = 𝔾.abstractionClass := by
  refine ⟨fun hI ↦ ?_, fun ⟨_, 𝔾, hI⟩ ↦ ?_⟩
  · obtain ⟨m, 𝔾, h𝔾⟩ := I.exists_rep; exact ⟨m, 𝔾, hI.symm.trans h𝔾.abstraction_eq⟩
  · rw [hI, InterfaceGraph.abstractionClass_def, InterfaceClass.abstraction_isoClass,
      InterfaceGraph.torsoBasic_abstractionClass, ← InterfaceGraph.abstractionClass_def]

/-- A class `I : InterfaceClass k` satisfies `InterfaceClass.abstraction I = I` iff it is the
isomorphism class of some basic `k`-interface graph on `Fin m`. -/
theorem mem_abstraction_iff_exists_isBasic {k : ℕ} {I : InterfaceClass k} :
    InterfaceClass.abstraction I = I ↔
      ∃ (m : ℕ) (𝔾 : InterfaceGraph k (Fin m)), 𝔾.IsBasic ∧ I = 𝔾.isoClass := by
  rw [mem_abstraction_iff_exists_abstractionClass]
  refine ⟨fun ⟨_, 𝔾, hI⟩ ↦ ?_, fun ⟨m, 𝔾, hB, hI⟩ ↦
    ⟨m, 𝔾, hI.trans (𝔾.abstractionClass_eq_isoClass_of_isBasic hB).symm⟩⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↑(𝔾.leftSet ∪ 𝔾.rightSet)
  exact ⟨n, 𝔾.torsoBasic.mapEquiv e,
    (𝔾.torsoBasic.mapEquivIso e).isBasic_iff.mp 𝔾.isBasic_torsoBasic,
    (hI.trans (InterfaceGraph.abstractionClass_def 𝔾)).trans
      (InterfaceGraph.isoClass_eq_iff.mpr ⟨𝔾.torsoBasic.mapEquivIso e⟩)⟩

/-- Every `A : Abstraction k` admits a basic representative on `Fin m`. -/
theorem Abstraction.exists_basic_rep {k : ℕ} (A : Abstraction k) :
    ∃ (m : ℕ) (𝔾 : InterfaceGraph k (Fin m)), 𝔾.IsBasic ∧ 𝔾.Represents A.val :=
  let ⟨m, 𝔾, hB, hA⟩ := mem_abstraction_iff_exists_isBasic.mp A.property
  ⟨m, 𝔾, hB, InterfaceGraph.represents_iff.mpr hA.symm⟩

/-- View `InterfaceClass.abstraction I` directly as an element of `Abstraction k`. -/
noncomputable def InterfaceClass.toAbstraction {k : ℕ} (I : InterfaceClass k) : Abstraction k :=
  ⟨InterfaceClass.abstraction I, InterfaceClass.abstraction_idem I⟩

theorem InterfaceClass.toAbstraction_def {k : ℕ} (I : InterfaceClass k) :
    I.toAbstraction = ⟨InterfaceClass.abstraction I, InterfaceClass.abstraction_idem I⟩ := by
  rw [toAbstraction]
@[simp, grind =] theorem InterfaceClass.toAbstraction_val {k : ℕ} (I : InterfaceClass k) :
    I.toAbstraction.val = InterfaceClass.abstraction I := by rw [toAbstraction]
@[simp, grind =] theorem InterfaceClass.toAbstraction_coe {k : ℕ} (A : Abstraction k) :
    InterfaceClass.toAbstraction A.val = A := Subtype.ext (by simp)

/-- View the abstraction of a `k`-interface graph `𝔾` as an element of `Abstraction k`. -/
noncomputable def InterfaceGraph.abstraction {k : ℕ} {V : Type*}
    (𝔾 : InterfaceGraph k V) : Abstraction k :=
  ⟨𝔾.abstractionClass, mem_abstraction_iff_exists_isBasic.mpr <|
    let ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↑(𝔾.leftSet ∪ 𝔾.rightSet)
    ⟨n, 𝔾.torsoBasic.mapEquiv e,
      (𝔾.torsoBasic.mapEquivIso e).isBasic_iff.mp 𝔾.isBasic_torsoBasic,
      isoClass_eq_iff.mpr ⟨𝔾.torsoBasic.mapEquivIso e⟩⟩⟩

theorem InterfaceGraph.abstraction_def {k : ℕ} {V : Type*} (𝔾 : InterfaceGraph k V) :
    𝔾.abstraction.val = 𝔾.abstractionClass := by rw [abstraction]
@[simp, grind =] theorem InterfaceGraph.abstraction_val {k : ℕ} {V : Type*}
    (𝔾 : InterfaceGraph k V) : 𝔾.abstraction.val = 𝔾.abstractionClass := by rw [abstraction]
@[simp, grind =] theorem InterfaceClass.toAbstraction_isoClass {k : ℕ} {V : Type*} [Finite V]
    (𝔾 : InterfaceGraph k V) : 𝔾.isoClass.toAbstraction = 𝔾.abstraction := Subtype.ext (by simp)

/-- Isomorphic `k`-interface graphs have the same abstraction in `Abstraction k`. -/
theorem InterfaceIso.abstraction_eq {k : ℕ} {V₁ V₂ : Type*}
    {𝔾₁ : InterfaceGraph k V₁} {𝔾₂ : InterfaceGraph k V₂} (e : InterfaceIso 𝔾₁ 𝔾₂) :
    𝔾₁.abstraction = 𝔾₂.abstraction := Subtype.ext (by simpa using e.abstractionClass_eq)

/-- If `𝔾` represents `I`, then `I.toAbstraction = 𝔾.abstraction`. -/
theorem InterfaceGraph.Represents.toAbstraction_eq {k : ℕ} {V : Type*} [Finite V]
    {𝔾 : InterfaceGraph k V} {I : InterfaceClass k} (h : 𝔾.Represents I) :
    I.toAbstraction = 𝔾.abstraction := Subtype.ext (by simpa using h.abstraction_eq)

private def emptyInterfaceGraph (k : ℕ) : InterfaceGraph k (Fin 0) :=
  ⟨⊥, Fin.elim0, ∅, ∅, Set.injOn_empty _, Set.injOn_empty _⟩

/-- `Abstraction k` is nonempty for every `k : ℕ`, witnessed by the empty `k`-interface graph. -/
instance instNonemptyAbstraction {k : ℕ} : Nonempty (Abstraction k) :=
  ⟨(emptyInterfaceGraph k).abstraction⟩

section CardBound
private abbrev BasicCode (k : ℕ) : Type :=
  Finset (Fin k) × Finset (Fin k) × Finset (Fin k) × ((Fin k × Bool) × (Fin k × Bool) → Bool)
private noncomputable def vertexCode {k : ℕ} {W : Type*}
    (ℍ : InterfaceGraph k W) (u : W) : Fin k × Bool := by
  classical exact (ℍ.label u, decide (u ∉ ℍ.leftSet))
private noncomputable def basicCodeOfGraph {k : ℕ} {W : Type*}
    (ℍ : InterfaceGraph k W) : BasicCode k := by
  classical exact (Finset.univ.filter (fun α ↦ ∃ u ∈ ℍ.leftSet, ℍ.label u = α),
    Finset.univ.filter (fun α ↦ ∃ u ∈ ℍ.rightSet, ℍ.label u = α),
    Finset.univ.filter (fun α ↦ ∃ u ∈ ℍ.leftSet ∩ ℍ.rightSet, ℍ.label u = α),
    fun pq ↦ decide (∃ u v : W,
      vertexCode ℍ u = pq.1 ∧ vertexCode ℍ v = pq.2 ∧ ℍ.graph.Adj u v))
private theorem vertexCode_inj_of_isBasic {k : ℕ} {W : Type*} {ℍ : InterfaceGraph k W}
    (hB : ℍ.IsBasic) : Function.Injective (vertexCode ℍ) := by
  classical intro u v h
  simp only [vertexCode, Prod.mk.injEq, decide_eq_decide] at h; obtain ⟨hlbl, hs⟩ := h
  by_cases huL : u ∈ ℍ.leftSet
  · exact ℍ.injOn_leftSet huL (by by_contra hvL; exact (hs.mpr hvL) huL) hlbl
  · exact ℍ.injOn_rightSet
      (((InterfaceGraph.isBasic_iff.mp hB).symm ▸ Set.mem_univ u).resolve_left huL)
      (((InterfaceGraph.isBasic_iff.mp hB).symm ▸ Set.mem_univ v).resolve_left (hs.mp huL)) hlbl
private theorem mem_range_vertexCode_iff {k : ℕ} {W : Type*} {ℍ : InterfaceGraph k W}
    (hB : ℍ.IsBasic) (p : Fin k × Bool) :
    p ∈ Set.range (vertexCode ℍ) ↔ if p.2 = false then p.1 ∈ (basicCodeOfGraph ℍ).1
      else p.1 ∈ (basicCodeOfGraph ℍ).2.1 ∧ p.1 ∉ (basicCodeOfGraph ℍ).2.2.1 := by
  classical rcases p with ⟨α, false | true⟩
  · simp only [vertexCode, basicCodeOfGraph, Set.mem_range, Prod.mk.injEq,
      decide_eq_false_iff_not, not_not, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨u, hlbl, huL⟩ ↦ ⟨u, huL, hlbl⟩, fun ⟨u, huL, hlbl⟩ ↦ ⟨u, hlbl, huL⟩⟩
  · simp only [vertexCode, basicCodeOfGraph, Set.mem_range, Prod.mk.injEq, decide_eq_true_eq,
      Bool.true_eq_false, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_inter_iff]
    refine ⟨fun ⟨u, hlbl, huL⟩ ↦ ?_,
      fun ⟨⟨u, huR, hlbl⟩, hnotLR⟩ ↦ ⟨u, hlbl, fun huL ↦ hnotLR ⟨u, ⟨huL, huR⟩, hlbl⟩⟩⟩
    have huR := ((InterfaceGraph.isBasic_iff.mp hB).symm ▸ Set.mem_univ u).resolve_left huL
    exact ⟨⟨u, huR, hlbl⟩, fun ⟨w, ⟨hwL, hwR⟩, hwlbl⟩ ↦
      huL (ℍ.injOn_rightSet hwR huR (hwlbl.trans hlbl.symm) ▸ hwL)⟩
private theorem mem_rightSet_iff_vertexCode {k : ℕ} {W : Type*} {ℍ : InterfaceGraph k W}
    (hB : ℍ.IsBasic) (u : W) : u ∈ ℍ.rightSet ↔ (vertexCode ℍ u).2 = true ∨
      (vertexCode ℍ u).1 ∈ (basicCodeOfGraph ℍ).2.2.1 := by
  classical
  simp only [vertexCode, basicCodeOfGraph, decide_eq_true_eq, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_inter_iff]
  refine ⟨fun huR ↦ if huL : u ∈ ℍ.leftSet then Or.inr ⟨u, ⟨huL, huR⟩, rfl⟩ else Or.inl huL, ?_⟩
  rintro (huL | ⟨w, ⟨hwL, hwR⟩, hwlbl⟩)
  · exact ((InterfaceGraph.isBasic_iff.mp hB).symm ▸ Set.mem_univ u).resolve_left huL
  · exact if huL : u ∈ ℍ.leftSet then ℍ.injOn_leftSet hwL huL hwlbl ▸ hwR
      else ((InterfaceGraph.isBasic_iff.mp hB).symm ▸ Set.mem_univ u).resolve_left huL
private theorem adj_iff_basicCodeOfGraph {k : ℕ} {W : Type*} {ℍ : InterfaceGraph k W}
    (hB : ℍ.IsBasic) (u v : W) :
    ℍ.graph.Adj u v ↔ (basicCodeOfGraph ℍ).2.2.2 (vertexCode ℍ u, vertexCode ℍ v) = true := by
  classical simp only [basicCodeOfGraph, decide_eq_true_eq]
  exact ⟨fun hadj ↦ ⟨u, v, rfl, rfl, hadj⟩, fun ⟨_, _, hu, hv, hadj⟩ ↦
    vertexCode_inj_of_isBasic hB hu ▸ vertexCode_inj_of_isBasic hB hv ▸ hadj⟩
private theorem iso_of_basicCodeOfGraph_eq {k : ℕ} {W₁ W₂ : Type*}
    {ℍ₁ : InterfaceGraph k W₁} {ℍ₂ : InterfaceGraph k W₂} (hB₁ : ℍ₁.IsBasic) (hB₂ : ℍ₂.IsBasic)
    (hcode : basicCodeOfGraph ℍ₁ = basicCodeOfGraph ℍ₂) : Nonempty (InterfaceIso ℍ₁ ℍ₂) := by
  classical
  have hr : Set.range (vertexCode ℍ₁) = Set.range (vertexCode ℍ₂) := by
    ext p; rw [mem_range_vertexCode_iff hB₁, mem_range_vertexCode_iff hB₂, hcode]
  let e₁ := Equiv.ofInjective (vertexCode ℍ₁) (vertexCode_inj_of_isBasic hB₁)
  let e₂ := Equiv.ofInjective (vertexCode ℍ₂) (vertexCode_inj_of_isBasic hB₂)
  let er : Set.range (vertexCode ℍ₁) ≃ Set.range (vertexCode ℍ₂) :=
    ⟨fun x ↦ ⟨x.1, hr ▸ x.2⟩, fun y ↦ ⟨y.1, hr.symm ▸ y.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let e : W₁ ≃ W₂ := (e₁.trans er).trans e₂.symm
  have hvc : ∀ u : W₁, vertexCode ℍ₂ (e u) = vertexCode ℍ₁ u := fun u ↦ by
    change (e₂ (e u) : Fin k × Bool) = vertexCode ℍ₁ u; simp [e, er, e₁]
  refine ⟨⟨e, fun {u v} ↦ by
      rw [adj_iff_basicCodeOfGraph hB₂, adj_iff_basicCodeOfGraph hB₁, hvc u, hvc v, hcode],
    fun u ↦ congrArg Prod.fst (hvc u), fun u ↦ ?_, fun u ↦ by
      rw [mem_rightSet_iff_vertexCode hB₂, mem_rightSet_iff_vertexCode hB₁, hvc u, hcode]⟩⟩
  simpa only [vertexCode, decide_eq_decide, not_iff_not] using congrArg Prod.snd (hvc u)
private noncomputable def abstractionCode {k : ℕ} (A : Abstraction k) : BasicCode k :=
  basicCodeOfGraph A.val.exists_rep.choose_spec.choose.torsoBasic
private theorem abstractionCode_injective {k : ℕ} :
    Function.Injective (abstractionCode (k := k)) := by
  intro A₁ A₂ hcode
  have hrep₁ := A₁.val.exists_rep.choose_spec.choose_spec
  have hrep₂ := A₂.val.exists_rep.choose_spec.choose_spec
  obtain ⟨iso⟩ := iso_of_basicCodeOfGraph_eq
    A₁.val.exists_rep.choose_spec.choose.isBasic_torsoBasic
    A₂.val.exists_rep.choose_spec.choose.isBasic_torsoBasic hcode
  apply Abstraction.ext
  rw [← A₁.abstraction_val, ← A₂.abstraction_val, hrep₁.abstraction_eq, hrep₂.abstraction_eq,
    InterfaceGraph.abstractionClass_def, InterfaceGraph.abstractionClass_def]
  exact InterfaceGraph.isoClass_eq_iff.mpr ⟨iso⟩

/-- `Abstraction k` is a `Finite` type for every `k : ℕ`. -/
theorem finite_abstraction {k : ℕ} : Finite (Abstraction k) :=
  Finite.of_injective abstractionCode abstractionCode_injective

/-- Finite type structure on `Abstraction k`. -/
noncomputable instance instFintypeAbstraction {k : ℕ} : Fintype (Abstraction k) :=
  @Fintype.ofFinite _ finite_abstraction

/-- Explicit upper bound `|𝒜_k| ≤ 2^k 2^k 2^k 2^{(2k)^2}` on the size of `Abstraction k`. -/
theorem card_abstraction_le (k : ℕ) :
    Fintype.card (Abstraction k) ≤ 2 ^ k * 2 ^ k * 2 ^ k * 2 ^ ((2 * k) ^ 2) := by
  refine (Fintype.card_le_of_injective abstractionCode abstractionCode_injective).trans_eq ?_
  simp only [BasicCode, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]
  rw [show (k * 2) * (k * 2) = (2 * k) ^ 2 by rw [pow_two, Nat.mul_comm k 2]]
  simp only [Nat.mul_assoc]
end CardBound

/-! ### Compatibility of Basic Torsos, Associativity of `⊞`, and the Abstraction Morphism -/

private theorem labelImage_eq_of_eq {k : ℕ} {U : Type*} {H G : SubInterfaceGraph k U}
    {S T : Set U} (hST : S = T) (hS : S ⊆ H.verts) (hT : T ⊆ G.verts)
    (hlbl : ∀ {u : U} (hG : u ∈ G.verts) (hH : u ∈ H.verts),
      H.label ⟨u, hH⟩ = G.label ⟨u, hG⟩) : H.labelImage S = G.labelImage T := by
  ext α; simp only [SubInterfaceGraph.mem_labelImage_iff, hST]
  exact ⟨fun ⟨u, hu, huH, h⟩ ↦ ⟨u, hu, hT hu, (hlbl (hT hu) huH).symm.trans h⟩,
    fun ⟨u, hu, huG, h⟩ ↦ ⟨u, hu, hS (hST.symm ▸ hu), (hlbl huG _).trans h⟩⟩

private theorem sep_label_eq_of_eq {k : ℕ} {U : Type*} {H G : SubInterfaceGraph k U}
    {S T : Set U} {J : Set (Fin k)} (hST : S = T) (hS : S ⊆ H.verts) (hT : T ⊆ G.verts)
    (hlbl : ∀ {u : U} (hG : u ∈ G.verts) (hH : u ∈ H.verts),
      H.label ⟨u, hH⟩ = G.label ⟨u, hG⟩) :
    {u ∈ S | ∃ hu : u ∈ H.verts, H.label ⟨u, hu⟩ ∈ J} =
      {u ∈ T | ∃ hu : u ∈ G.verts, G.label ⟨u, hu⟩ ∈ J} := by
  rw [hST]; ext u; simp only [Set.mem_sep_iff]; exact and_congr_right fun hu ↦
    ⟨fun ⟨huH, hJ⟩ ↦ ⟨hT hu, by rwa [hlbl (hT hu) huH] at hJ⟩,
      fun ⟨huG, hJ⟩ ↦ ⟨hS (hST.symm ▸ hu), by rwa [hlbl huG]⟩⟩

private theorem areCompatible_of_boundary_congr {k : ℕ} {U : Type*}
    {H₁ H₂ G₁ G₂ : SubInterfaceGraph k U} (hadj : AreCompatible G₁ G₂)
    (hinter : H₁.verts ∩ H₂.verts = G₁.verts ∩ G₂.verts)
    (hR : H₁.rightSet = G₁.rightSet) (hL : H₂.leftSet = G₂.leftSet)
    (hlbl₁ : ∀ {u : U} (hG : u ∈ G₁.verts) (hH : u ∈ H₁.verts),
      H₁.label ⟨u, hH⟩ = G₁.label ⟨u, hG⟩)
    (hlbl₂ : ∀ {u : U} (hG : u ∈ G₂.verts) (hH : u ∈ H₂.verts),
      H₂.label ⟨u, hH⟩ = G₂.label ⟨u, hG⟩) : AreCompatible H₁ H₂ := by
  obtain ⟨h₁, h₂, h₃⟩ := areCompatible_iff.mp hadj
  rw [areCompatible_iff]; dsimp only
  rw [labelImage_eq_of_eq hR H₁.rightSet_subset G₁.rightSet_subset hlbl₁,
    labelImage_eq_of_eq hL H₂.leftSet_subset G₂.leftSet_subset hlbl₂, hinter,
    sep_label_eq_of_eq hR H₁.rightSet_subset G₁.rightSet_subset hlbl₁,
    sep_label_eq_of_eq hL H₂.leftSet_subset G₂.leftSet_subset hlbl₂]
  refine ⟨h₁, h₂, fun u hu₁ hu₂ ↦ ?_⟩
  have hm : u ∈ G₁.verts ∩ G₂.verts := hinter ▸ ⟨hu₁, hu₂⟩
  rw [hlbl₁ hm.1 hu₁, hlbl₂ hm.2 hu₂]; exact h₃ u hm.1 hm.2

/-- If `(𝔾₁, 𝔾₂)` are compatible, then `(𝔾₁.torsoBasic, 𝔾₂)` are compatible. -/
theorem AreCompatible.torsoBasic_left {k : ℕ} {U : Type*} {𝔾₁ 𝔾₂ : SubInterfaceGraph k U}
    (h : AreCompatible 𝔾₁ 𝔾₂) : AreCompatible 𝔾₁.torsoBasic 𝔾₂ := by
  refine areCompatible_of_boundary_congr h ?_ 𝔾₁.torsoBasic_rightSet rfl
    (fun hG hH ↦ 𝔾₁.torsoBasic_label _ hH hG) (fun _ _ ↦ rfl)
  ext u; refine ⟨fun ⟨huT, hu₂⟩ ↦ ⟨(Set.union_subset 𝔾₁.leftSet_subset 𝔾₁.rightSet_subset)
    (𝔾₁.torsoBasic_verts ▸ huT), hu₂⟩, fun hu ↦ ?_⟩
  exact ⟨(𝔾₁.torsoBasic_verts).symm ▸ Or.inr (h.verts_inter_eq_right_inter_left ▸ hu).1, hu.2⟩

/-- If `(𝔾₁, 𝔾₂)` are compatible, then `(𝔾₁, 𝔾₂.torsoBasic)` are compatible. -/
theorem AreCompatible.torsoBasic_right {k : ℕ} {U : Type*} {𝔾₁ 𝔾₂ : SubInterfaceGraph k U}
    (h : AreCompatible 𝔾₁ 𝔾₂) : AreCompatible 𝔾₁ 𝔾₂.torsoBasic := by
  refine areCompatible_of_boundary_congr h ?_ rfl 𝔾₂.torsoBasic_leftSet
    (fun _ _ ↦ rfl) (fun hG hH ↦ 𝔾₂.torsoBasic_label _ hH hG)
  ext u; refine ⟨fun ⟨hu₁, huT⟩ ↦ ⟨hu₁, (Set.union_subset 𝔾₂.leftSet_subset 𝔾₂.rightSet_subset)
    (𝔾₂.torsoBasic_verts ▸ huT)⟩, fun hu ↦ ?_⟩
  exact ⟨hu.1, (𝔾₂.torsoBasic_verts).symm ▸ Or.inl (h.verts_inter_eq_right_inter_left ▸ hu).2⟩

/-- If `(𝔾₁, 𝔾₂)` are compatible, then `(𝔾₁.torsoBasic, 𝔾₂.torsoBasic)` are compatible. -/
theorem AreCompatible.torsoBasic {k : ℕ} {U : Type*} {𝔾₁ 𝔾₂ : SubInterfaceGraph k U}
    (h : AreCompatible 𝔾₁ 𝔾₂) : AreCompatible 𝔾₁.torsoBasic 𝔾₂.torsoBasic :=
  h.torsoBasic_left.torsoBasic_right

section TorsoReplacement
private theorem walk_mem_of_adj_mem {U : Type*} {G : SimpleGraph U} {V : Set U}
    (hG : ∀ ⦃u v : U⦄, G.Adj u v → u ∈ V ∧ v ∈ V) {u v : U} (hu : u ∈ V) (p : G.Walk u v) :
    ∀ z ∈ p.support, z ∈ V := by
  induction p with
  | nil => simp [hu]
  | cons hadj _ ih =>
    intro z hz; exact (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hu) (ih (hG hadj).2 z)
private theorem walk_left_of_not_adj_right {U : Type*} {G₁ G₂ : SimpleGraph U} {u v : U}
    (p : (G₁ ⊔ G₂).Walk u v)
    (hno : ∀ ⦃a b : U⦄, a ∈ p.support → b ∈ p.support → ¬ G₂.Adj a b) :
    ∃ q : G₁.Walk u v, q.support = p.support := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | cons hadj r ih =>
    rw [SimpleGraph.sup_adj] at hadj
    obtain ⟨q, hq⟩ := ih fun _ _ hx hy ↦
      hno (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)
    exact ⟨.cons (hadj.resolve_right
      (hno List.mem_cons_self (List.mem_cons_of_mem _ r.start_mem_support))) q, by simp [hq]⟩
private theorem torso_sup_walk_expand {U : Type*} {G₁ G₂ : SimpleGraph U} {V₁ V₂ B₁ B : Set U}
    (hG₁ : ∀ ⦃u v : U⦄, G₁.Adj u v → u ∈ V₁ ∧ v ∈ V₁) (hB₁ : B₁ ⊆ V₁)
    (hinter : V₁ ∩ V₂ ⊆ B₁) (hB : B ⊆ B₁ ∪ V₂) {x y u v : U}
    (p : (ambientTorsoGraph G₁ B₁ ⊔ G₂).Walk x y)
    (havoid : ∀ z ∈ p.support, z ∈ B → z = u ∨ z = v) :
    ∃ q : (G₁ ⊔ G₂).Walk x y, ∀ z ∈ q.support, z ∈ B → z = u ∨ z = v := by
  induction p with
  | nil => exact ⟨.nil, havoid⟩
  | @cons a b _ hadj r ih =>
    obtain ⟨r', hr'⟩ := ih fun z hz hzB ↦ havoid z (List.mem_cons_of_mem _ hz) hzB
    rw [SimpleGraph.sup_adj] at hadj; rcases hadj with hadj₁ | hadj₂
    · obtain ⟨_, haB₁, _, q₀, _, hq₀⟩ := ambientTorsoGraph_adj.mp hadj₁
      refine ⟨(q₀.map (SimpleGraph.Hom.ofLE le_sup_left)).append r', fun z hz hzB ↦ ?_⟩
      rw [Walk.support_append, List.mem_append] at hz; rcases hz with hzq | hzr
      · rw [Walk.support_map, List.mem_map] at hzq; obtain ⟨w, hw, rfl⟩ := hzq
        have hwB₁ : w ∈ B₁ := (hB hzB).elim id (fun hwV₂ ↦
          hinter ⟨walk_mem_of_adj_mem hG₁ (hB₁ haB₁) q₀ w hw, hwV₂⟩)
        rcases hq₀ w hw hwB₁ with rfl | rfl
        · exact havoid w List.mem_cons_self hzB
        · exact havoid w (List.mem_cons_of_mem _ r.start_mem_support) hzB
      · exact hr' z (List.tail_subset _ hzr) hzB
    · have hadj₂' : (G₁ ⊔ G₂).Adj a b := by rw [SimpleGraph.sup_adj]; exact Or.inr hadj₂
      refine ⟨.cons hadj₂' r', fun z hz hzB ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzr
      · exact havoid z List.mem_cons_self hzB
      · exact hr' z hzr hzB
private theorem torso_sup_walk_compress {U : Type*} {G₁ G₂ : SimpleGraph U} {V₁ V₂ B₁ : Set U}
    (hG₁ : ∀ ⦃u v : U⦄, G₁.Adj u v → u ∈ V₁ ∧ v ∈ V₁)
    (hG₂ : ∀ ⦃u v : U⦄, G₂.Adj u v → u ∈ V₂ ∧ v ∈ V₂)
    (hinter : V₁ ∩ V₂ ⊆ B₁) : ∀ (n : ℕ) {x y : U}, x ∈ B₁ ∪ V₂ → y ∈ B₁ ∪ V₂ →
      ∀ (p : (G₁ ⊔ G₂).Walk x y), p.IsPath → p.length ≤ n →
        ∃ p' : (ambientTorsoGraph G₁ B₁ ⊔ G₂).Walk x y, p'.support ⊆ p.support
  | _, _, _, _, _, .nil, _, _ => ⟨.nil, fun _ h ↦ h⟩
  | 0, _, _, _, _, .cons _ _, _, hlen => by simp at hlen
  | n + 1, x, y, hx, hy, .cons hadj₀ r₀, hp, hlen => by
    classical
    set p₀ : (G₁ ⊔ G₂).Walk x y := Walk.cons hadj₀ r₀
    have hne : x ≠ y := fun h ↦
      ((Walk.cons_isPath_iff hadj₀ r₀).mp hp).2 (h ▸ r₀.end_mem_support)
    have hsub_two : ∀ {z : U}, z ∈ ([x, y] : List U) → z ∈ p₀.support := fun hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact p₀.start_mem_support
      · exact (List.mem_singleton.mp hz') ▸ p₀.end_mem_support
    by_cases hmid : ∃ w ∈ p₀.support, w ∈ B₁ ∪ V₂ ∧ w ≠ x ∧ w ≠ y
    · obtain ⟨w, hw, hwS, hwx, hwy⟩ := hmid
      let p₁ := p₀.takeUntil w hw; let p₂ := p₀.dropUntil w hw
      have hlen_eq : p₁.length + p₂.length = p₀.length := by
        rw [← Walk.length_append, p₀.take_spec hw]
      have hlen₁_lt : p₁.length < p₀.length := p₀.length_takeUntil_lt_length hw hwy
      have hlen₁_pos : 1 ≤ p₁.length := by
        cases p₁ with | nil => exact absurd rfl hwx.symm | cons _ _ => simp
      obtain ⟨p₁', hs₁⟩ :=
        torso_sup_walk_compress hG₁ hG₂ hinter n hx hwS p₁ (hp.takeUntil hw) (by omega)
      obtain ⟨p₂', hs₂⟩ :=
        torso_sup_walk_compress hG₁ hG₂ hinter n hwS hy p₂ (hp.dropUntil hw) (by omega)
      refine ⟨p₁'.append p₂', fun z hz ↦ ?_⟩
      rw [Walk.support_append, List.mem_append] at hz
      exact hz.elim (fun h ↦ (p₀.support_takeUntil_prefix_support hw).subset (hs₁ h))
        (fun h ↦ (p₀.support_dropUntil_suffix_support hw).subset (hs₂ (List.tail_subset _ h)))
    · have havoid : ∀ w ∈ p₀.support, w ∈ B₁ ∪ V₂ → w = x ∨ w = y := fun w hw hwS ↦ by
        by_contra hnot; push Not at hnot; exact hmid ⟨w, hw, hwS, hnot⟩
      by_cases hadj₂ : G₂.Adj x y
      · have hadj₂' : (ambientTorsoGraph G₁ B₁ ⊔ G₂).Adj x y := by
          rw [SimpleGraph.sup_adj]; exact Or.inr hadj₂
        exact ⟨.cons hadj₂' .nil, fun _ hz ↦ hsub_two hz⟩
      · have hno : ∀ ⦃u v : U⦄, u ∈ p₀.support → v ∈ p₀.support → ¬ G₂.Adj u v :=
          fun u v hu hv huv ↦ by
            have huv_ne := G₂.ne_of_adj huv; obtain ⟨huV₂, hvV₂⟩ := hG₂ huv
            rcases havoid u hu (Or.inr huV₂) with rfl | rfl <;>
              rcases havoid v hv (Or.inr hvV₂) with rfl | rfl
            · exact huv_ne rfl
            · exact hadj₂ huv
            · exact hadj₂ huv.symm
            · exact huv_ne rfl
        obtain ⟨q, hq⟩ := walk_left_of_not_adj_right p₀ hno
        have hxV₁ : x ∈ V₁ := by
          cases q with | nil => exact absurd rfl hne | cons h _ => exact (hG₁ h).1
        have hyV₁ : y ∈ V₁ := by
          generalize q.reverse = qr; cases qr with
          | nil => exact absurd rfl hne.symm | cons h _ => exact (hG₁ h).1
        have htorso : (ambientTorsoGraph G₁ B₁).Adj x y :=
          ambientTorsoGraph_adj_iff_exists_walk.mpr
            ⟨hne, hx.elim id (fun h ↦ hinter ⟨hxV₁, h⟩), hy.elim id (fun h ↦ hinter ⟨hyV₁, h⟩),
              q, fun z hz hzB₁ ↦ havoid z (hq ▸ hz) (Or.inl hzB₁)⟩
        have htorso' : (ambientTorsoGraph G₁ B₁ ⊔ G₂).Adj x y := by
          rw [SimpleGraph.sup_adj]; exact Or.inl htorso
        exact ⟨.cons htorso' .nil, fun _ hz ↦ hsub_two hz⟩
private theorem ambientTorsoGraph_torso_sup {U : Type*} {G₁ G₂ : SimpleGraph U}
    {V₁ V₂ B₁ B : Set U}
    (hG₁ : ∀ ⦃u v : U⦄, G₁.Adj u v → u ∈ V₁ ∧ v ∈ V₁)
    (hG₂ : ∀ ⦃u v : U⦄, G₂.Adj u v → u ∈ V₂ ∧ v ∈ V₂)
    (hB₁ : B₁ ⊆ V₁) (hinter : V₁ ∩ V₂ ⊆ B₁) (hB : B ⊆ B₁ ∪ V₂) :
    ambientTorsoGraph (ambientTorsoGraph G₁ B₁ ⊔ G₂) B = ambientTorsoGraph (G₁ ⊔ G₂) B := by
  ext u v; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hne, huB, hvB, p, _, havoid⟩ := ambientTorsoGraph_adj.mp h
    obtain ⟨q, hq⟩ := torso_sup_walk_expand hG₁ hB₁ hinter hB p havoid
    exact ambientTorsoGraph_adj_iff_exists_walk.mpr ⟨hne, huB, hvB, q, hq⟩
  · obtain ⟨hne, huB, hvB, p, hp, havoid⟩ := ambientTorsoGraph_adj.mp h
    obtain ⟨p', hs⟩ :=
      torso_sup_walk_compress hG₁ hG₂ hinter p.length (hB huB) (hB hvB) p hp le_rfl
    exact ambientTorsoGraph_adj_iff_exists_walk.mpr
      ⟨hne, huB, hvB, p', fun z hz hzB ↦ havoid z (hs hz) hzB⟩
end TorsoReplacement

/-- Replacing the left factor `𝔾₁` by `𝔾₁.torsoBasic` in a compatible pair preserves the ambient
torso with respect to `𝔾₁.leftSet ∪ 𝔾₂.rightSet`. -/
theorem ambientTorsoGraph_torsoBasic_sup_left {k : ℕ} {U : Type*}
    {𝔾₁ 𝔾₂ : SubInterfaceGraph k U} (h : AreCompatible 𝔾₁ 𝔾₂) :
    ambientTorsoGraph (𝔾₁.torsoBasic.graph ⊔ 𝔾₂.graph) (𝔾₁.leftSet ∪ 𝔾₂.rightSet) =
      ambientTorsoGraph (𝔾₁.graph ⊔ 𝔾₂.graph) (𝔾₁.leftSet ∪ 𝔾₂.rightSet) := by
  rw [SubInterfaceGraph.torsoBasic_graph]
  exact ambientTorsoGraph_torso_sup 𝔾₁.adj_mem_verts 𝔾₂.adj_mem_verts
    (Set.union_subset 𝔾₁.leftSet_subset 𝔾₁.rightSet_subset)
    (fun _ hu ↦ Or.inr (h.verts_inter_eq_right_inter_left ▸ hu).1)
    (Set.union_subset (Set.subset_union_left.trans Set.subset_union_left)
      (𝔾₂.rightSet_subset.trans Set.subset_union_right))

/-- Replacing the right factor `𝔾₂` by `𝔾₂.torsoBasic` in a compatible pair preserves the ambient
torso with respect to `𝔾₁.leftSet ∪ 𝔾₂.rightSet`. -/
theorem ambientTorsoGraph_sup_torsoBasic_right {k : ℕ} {U : Type*}
    {𝔾₁ 𝔾₂ : SubInterfaceGraph k U} (h : AreCompatible 𝔾₁ 𝔾₂) :
    ambientTorsoGraph (𝔾₁.graph ⊔ 𝔾₂.torsoBasic.graph) (𝔾₁.leftSet ∪ 𝔾₂.rightSet) =
      ambientTorsoGraph (𝔾₁.graph ⊔ 𝔾₂.graph) (𝔾₁.leftSet ∪ 𝔾₂.rightSet) := by
  rw [SubInterfaceGraph.torsoBasic_graph, sup_comm, sup_comm 𝔾₁.graph]
  exact ambientTorsoGraph_torso_sup 𝔾₂.adj_mem_verts 𝔾₁.adj_mem_verts
    (Set.union_subset 𝔾₂.leftSet_subset 𝔾₂.rightSet_subset)
    (fun u hu ↦ by
      have hu' : u ∈ 𝔾₁.verts ∩ 𝔾₂.verts := ⟨hu.2, hu.1⟩
      exact Or.inl (h.verts_inter_eq_right_inter_left ▸ hu').2)
    (Set.union_subset (𝔾₁.leftSet_subset.trans Set.subset_union_right)
      (Set.subset_union_right.trans Set.subset_union_left))

/-- Replacing both factors in a compatible pair by their basic torsos preserves the ambient torso
with respect to `𝔾₁.leftSet ∪ 𝔾₂.rightSet`. -/
theorem ambientTorsoGraph_torsoBasic_sup_torsoBasic {k : ℕ} {U : Type*}
    {𝔾₁ 𝔾₂ : SubInterfaceGraph k U} (h : AreCompatible 𝔾₁ 𝔾₂) :
    ambientTorsoGraph (𝔾₁.torsoBasic.graph ⊔ 𝔾₂.torsoBasic.graph) (𝔾₁.leftSet ∪ 𝔾₂.rightSet) =
      ambientTorsoGraph (𝔾₁.graph ⊔ 𝔾₂.graph) (𝔾₁.leftSet ∪ 𝔾₂.rightSet) := by
  have h1 := ambientTorsoGraph_torsoBasic_sup_left h.torsoBasic_right
  rw [𝔾₂.torsoBasic_rightSet] at h1
  exact h1.trans (ambientTorsoGraph_sup_torsoBasic_right h)

/-- Triple ambient torso identity `torso(T ∪ G₃, L₁ ∪ R₃) = torso(G₁ ∪ G₂ ∪ G₃, L₁ ∪ R₃)` where
`T = torso(G₁ ∪ G₂, L₁ ∪ R₂)` for a compatible triple `(𝔾₁, 𝔾₂, 𝔾₃)`. -/
theorem ambientTorsoGraph_glue_torsoBasic_sup {k : ℕ} {U : Type*}
    {𝔾₁ 𝔾₂ 𝔾₃ : SubInterfaceGraph k U} (h₁₂ : AreCompatible 𝔾₁ 𝔾₂) (h₂₃ : AreCompatible 𝔾₂ 𝔾₃)
    (h₁₃ : 𝔾₁.verts ∩ 𝔾₃.verts ⊆ 𝔾₂.verts) :
    ambientTorsoGraph ((𝔾₁.glue 𝔾₂ h₁₂).torsoBasic.graph ⊔ 𝔾₃.graph) (𝔾₁.leftSet ∪ 𝔾₃.rightSet) =
      ambientTorsoGraph (𝔾₁.graph ⊔ 𝔾₂.graph ⊔ 𝔾₃.graph) (𝔾₁.leftSet ∪ 𝔾₃.rightSet) := by
  have hcomp : AreCompatible (𝔾₁.glue 𝔾₂ h₁₂) 𝔾₃ := AreCompatible.glue_left h₁₂ h₂₃ h₁₃
  have hL : (𝔾₁.glue 𝔾₂ h₁₂).leftSet = 𝔾₁.leftSet := SubInterfaceGraph.glue_leftSet _ _ _
  rw [← hL, ambientTorsoGraph_torsoBasic_sup_left hcomp, SubInterfaceGraph.glue_graph]

private theorem glue_torsoBasic_eq_aux {k : ℕ} {U : Type*} {H₁ H₂ G₁ G₂ : SubInterfaceGraph k U}
    (hH : AreCompatible H₁ H₂) (hG : AreCompatible G₁ G₂)
    (hL : H₁.leftSet = G₁.leftSet) (hR : H₂.rightSet = G₂.rightSet)
    (hgr : ambientTorsoGraph (H₁.graph ⊔ H₂.graph) (G₁.leftSet ∪ G₂.rightSet) =
      ambientTorsoGraph (G₁.graph ⊔ G₂.graph) (G₁.leftSet ∪ G₂.rightSet))
    (hlbl₁ : ∀ (u : U) (h₁ : u ∈ H₁.verts) (h₂ : u ∈ G₁.verts),
      H₁.label ⟨u, h₁⟩ = G₁.label ⟨u, h₂⟩)
    (hlbl₂ : ∀ (u : U) (h₁ : u ∈ H₂.verts) (h₂ : u ∈ G₂.verts),
      H₂.label ⟨u, h₁⟩ = G₂.label ⟨u, h₂⟩) :
    (H₁.glue H₂ hH).torsoBasic = (G₁.glue G₂ hG).torsoBasic := by
  refine SubInterfaceGraph.ext_of_eq (by simp [hL, hR]) ?_ ?_ (by simp [hL]) (by simp [hR])
  · simp only [SubInterfaceGraph.torsoBasic_graph, SubInterfaceGraph.glue_graph,
      SubInterfaceGraph.glue_leftSet, SubInterfaceGraph.glue_rightSet, hL, hR, hgr]
  · intro u h₁ h₂
    rcases (by simpa using h₂ : u ∈ G₁.leftSet ∪ G₂.rightSet) with huL | huR
    · have huH := H₁.leftSet_subset (hL.symm ▸ huL); have huG := G₁.leftSet_subset huL
      have hLhs : u ∈ (H₁.glue H₂ hH).verts :=
        (SubInterfaceGraph.glue_verts _ _ _).symm ▸ Or.inl huH
      have hRhs : u ∈ (G₁.glue G₂ hG).verts :=
        (SubInterfaceGraph.glue_verts _ _ _).symm ▸ Or.inl huG
      rw [SubInterfaceGraph.torsoBasic_label _ u h₁ hLhs,
        SubInterfaceGraph.torsoBasic_label _ u h₂ hRhs, SubInterfaceGraph.glue_label_left _ huH,
        SubInterfaceGraph.glue_label_left _ huG, hlbl₁ u huH huG]
    · have huH := H₂.rightSet_subset (hR.symm ▸ huR); have huG := G₂.rightSet_subset huR
      have hLhs : u ∈ (H₁.glue H₂ hH).verts :=
        (SubInterfaceGraph.glue_verts _ _ _).symm ▸ Or.inr huH
      have hRhs : u ∈ (G₁.glue G₂ hG).verts :=
        (SubInterfaceGraph.glue_verts _ _ _).symm ▸ Or.inr huG
      rw [SubInterfaceGraph.torsoBasic_label _ u h₁ hLhs,
        SubInterfaceGraph.torsoBasic_label _ u h₂ hRhs, SubInterfaceGraph.glue_label_right _ huH,
        SubInterfaceGraph.glue_label_right _ huG, hlbl₂ u huH huG]

/-- Taking `torsoBasic` after gluing `(𝔾₁.torsoBasic, 𝔾₂)` yields `(𝔾₁.glue 𝔾₂ h).torsoBasic`. -/
theorem SubInterfaceGraph.glue_torsoBasic_left {k : ℕ} {U : Type*}
    {𝔾₁ 𝔾₂ : SubInterfaceGraph k U} (h : AreCompatible 𝔾₁ 𝔾₂) :
    (𝔾₁.torsoBasic.glue 𝔾₂ h.torsoBasic_left).torsoBasic = (𝔾₁.glue 𝔾₂ h).torsoBasic :=
  glue_torsoBasic_eq_aux h.torsoBasic_left h 𝔾₁.torsoBasic_leftSet rfl
    (ambientTorsoGraph_torsoBasic_sup_left h) (fun u h₁ h₂ ↦ 𝔾₁.torsoBasic_label u h₁ h₂)
    (fun _ _ _ ↦ rfl)

/-- Taking `torsoBasic` after gluing `(𝔾₁.torsoBasic, 𝔾₂.torsoBasic)` yields
`(𝔾₁.glue 𝔾₂ h).torsoBasic`. -/
theorem SubInterfaceGraph.glue_torsoBasic {k : ℕ} {U : Type*}
    {𝔾₁ 𝔾₂ : SubInterfaceGraph k U} (h : AreCompatible 𝔾₁ 𝔾₂) :
    (𝔾₁.torsoBasic.glue 𝔾₂.torsoBasic h.torsoBasic).torsoBasic = (𝔾₁.glue 𝔾₂ h).torsoBasic :=
  glue_torsoBasic_eq_aux h.torsoBasic h 𝔾₁.torsoBasic_leftSet 𝔾₂.torsoBasic_rightSet
    (ambientTorsoGraph_torsoBasic_sup_torsoBasic h) (fun u h₁ h₂ ↦ 𝔾₁.torsoBasic_label u h₁ h₂)
    (fun u h₁ h₂ ↦ 𝔾₂.torsoBasic_label u h₁ h₂)

/-- Binary operation `A₁ ⊞ A₂ := ⟦A₁ ⊕ A₂⟧` on `Abstraction k`. -/
noncomputable def Abstraction.boxplus {k : ℕ} (A₁ A₂ : Abstraction k) : Abstraction k :=
  InterfaceClass.toAbstraction (A₁.val * A₂.val)

theorem Abstraction.boxplus_def {k : ℕ} (A₁ A₂ : Abstraction k) :
    A₁.boxplus A₂ = InterfaceClass.toAbstraction (A₁.val * A₂.val) := by rw [boxplus]
@[simp, grind =] theorem Abstraction.boxplus_val {k : ℕ} (A₁ A₂ : Abstraction k) :
    (A₁.boxplus A₂).val = InterfaceClass.abstraction (A₁.val * A₂.val) := by
  rw [boxplus, InterfaceClass.toAbstraction_val]

private theorem toInterfaceGraph_isoClass_congr {k : ℕ} {U : Type*}
    {H₁ H₂ : SubInterfaceGraph k U} [Finite H₁.verts] [Finite H₂.verts] (h : H₁ = H₂) :
    H₁.toInterfaceGraph.isoClass = H₂.toInterfaceGraph.isoClass := by subst h; congr

/-- Key morphism identity on `InterfaceClass k`: `⟦I₁ ⊕ I₂⟧ = ⟦⟦I₁⟧ ⊕ ⟦I₂⟧⟧`. -/
theorem InterfaceClass.abstraction_mul {k : ℕ} (I₁ I₂ : InterfaceClass k) :
    InterfaceClass.abstraction (I₁ * I₂) =
      InterfaceClass.abstraction
        (InterfaceClass.abstraction I₁ * InterfaceClass.abstraction I₂) := by
  obtain ⟨N, 𝔾, hcomp, hrep⟩ := exists_compatibleSeq_representing
    (fun i : Fin 2 ↦ if i.1 = 0 then I₁ else I₂)
  have h₀₁ : AreCompatible (𝔾 0) (𝔾 1) := isCompatibleSeq_two_iff.mp hcomp
  have hrep₀ : (𝔾 0).toInterfaceGraph.isoClass = I₁ := InterfaceGraph.represents_iff.mp (hrep 0)
  have hrep₁ : (𝔾 1).toInterfaceGraph.isoClass = I₂ := InterfaceGraph.represents_iff.mp (hrep 1)
  rw [← hrep₀, ← hrep₁, InterfaceClass.mul_eq_of_compatible h₀₁,
    InterfaceClass.abstraction_isoClass, InterfaceClass.abstraction_isoClass,
    InterfaceClass.abstraction_isoClass, ← SubInterfaceGraph.torsoBasic_toInterfaceGraph_isoClass,
    ← SubInterfaceGraph.torsoBasic_toInterfaceGraph_isoClass,
    ← SubInterfaceGraph.torsoBasic_toInterfaceGraph_isoClass,
    InterfaceClass.mul_eq_of_compatible h₀₁.torsoBasic,
    InterfaceClass.abstraction_isoClass, ← SubInterfaceGraph.torsoBasic_toInterfaceGraph_isoClass]
  exact (toInterfaceGraph_isoClass_congr (SubInterfaceGraph.glue_torsoBasic h₀₁)).symm

/-- Triple `⊞` identity `(A₁ ⊞ A₂) ⊞ A₃ = ⟦A₁ ⊕ A₂ ⊕ A₃⟧`. -/
theorem Abstraction.boxplus_three_eq {k : ℕ} (A₁ A₂ A₃ : Abstraction k) :
    (A₁.boxplus A₂).boxplus A₃ = InterfaceClass.toAbstraction (A₁.val * A₂.val * A₃.val) := by
  apply Abstraction.ext
  rw [boxplus_val, boxplus_val, ← A₃.abstraction_val, ← InterfaceClass.abstraction_mul,
    A₃.abstraction_val, InterfaceClass.toAbstraction_val]

/-- Associativity of `⊞` on `Abstraction k`:
`(A₁ ⊞ A₂) ⊞ A₃ = ⟦A₁ ⊕ A₂ ⊕ A₃⟧ = A₁ ⊞ (A₂ ⊞ A₃)`. -/
theorem Abstraction.boxplus_assoc {k : ℕ} (A₁ A₂ A₃ : Abstraction k) :
    (A₁.boxplus A₂).boxplus A₃ = A₁.boxplus (A₂.boxplus A₃) := by
  apply Abstraction.ext
  rw [congrArg Subtype.val (boxplus_three_eq A₁ A₂ A₃), InterfaceClass.toAbstraction_val,
    mul_assoc, InterfaceClass.abstraction_mul A₁.val, A₁.abstraction_val, ← boxplus_val,
    ← boxplus_val]

/-- Semigroup structure `(𝒜_k, ⊞)` on `Abstraction k`. -/
noncomputable instance instSemigroupAbstraction {k : ℕ} : Semigroup (Abstraction k) where
  mul := Abstraction.boxplus; mul_assoc := Abstraction.boxplus_assoc

theorem Abstraction.mul_eq_boxplus {k : ℕ} (A₁ A₂ : Abstraction k) :
    A₁ * A₂ = A₁.boxplus A₂ := by change Abstraction.boxplus A₁ A₂ = A₁.boxplus A₂; rfl
@[simp, grind =] theorem Abstraction.mul_val {k : ℕ} (A₁ A₂ : Abstraction k) :
    (A₁ * A₂).val = InterfaceClass.abstraction (A₁.val * A₂.val) := by
  rw [mul_eq_boxplus, boxplus_val]

/-- The semigroup homomorphism `⟦·⟧ : (ℐ_k, ⊕) → (𝒜_k, ⊞)` sending an interface isomorphism
class to its abstraction. -/
noncomputable def abstractionHom {k : ℕ} : InterfaceClass k →ₙ* Abstraction k where
  toFun := InterfaceClass.toAbstraction
  map_mul' I₁ I₂ := Abstraction.ext (InterfaceClass.abstraction_mul I₁ I₂)

theorem abstractionHom_def {k : ℕ} :
    (abstractionHom : InterfaceClass k → Abstraction k) = InterfaceClass.toAbstraction := by
  rw [abstractionHom]; rfl
theorem abstractionHom_eq_toAbstraction {k : ℕ} (I : InterfaceClass k) :
    abstractionHom I = InterfaceClass.toAbstraction I := by rw [abstractionHom]; rfl
@[simp, grind =] theorem abstractionHom_apply {k : ℕ} (I : InterfaceClass k) :
    (abstractionHom I).val = InterfaceClass.abstraction I := by
  rw [abstractionHom_eq_toAbstraction, InterfaceClass.toAbstraction_val]
@[simp, grind =] theorem abstractionHom_coe {k : ℕ} (A : Abstraction k) :
    abstractionHom A.val = A := by
  rw [abstractionHom_eq_toAbstraction, InterfaceClass.toAbstraction_coe]
@[simp, grind =] theorem abstractionHom_isoClass {k : ℕ} {V : Type*} [Finite V]
    (𝔾 : InterfaceGraph k V) : abstractionHom 𝔾.isoClass = 𝔾.abstraction := by
  rw [abstractionHom_eq_toAbstraction, InterfaceClass.toAbstraction_isoClass]

/-- Any semigroup homomorphism commutes with `semigroupFinProd` on nonempty `Fin n`-tuples. -/
theorem map_semigroupFinProd {S T : Type*} [Semigroup S] [Semigroup T] (f : S →ₙ* T) :
    ∀ {n : ℕ} (s : Fin n → S) (hn : 1 ≤ n),
      f (semigroupFinProd s hn) = semigroupFinProd (fun i ↦ f (s i)) hn
  | 0, _, hn => absurd hn (Nat.not_succ_le_zero 0)
  | 1, _, _ => by simp
  | m + 2, s, _ => by
    rw [semigroupFinProd_succ, map_mul,
      map_semigroupFinProd f (fun i : Fin (m + 1) ↦ s i.succ) (Nat.succ_pos m),
      semigroupFinProd_succ]

/-- `abstractionHom` commutes with `semigroupFinProd`. -/
theorem abstractionHom_semigroupFinProd {k n : ℕ} (I : Fin n → InterfaceClass k) (hn : 1 ≤ n) :
    abstractionHom (semigroupFinProd I hn) = semigroupFinProd (fun i ↦ abstractionHom (I i)) hn :=
  map_semigroupFinProd abstractionHom I hn

/-! ### Word Interface Evaluation `I_w` and Abstraction Identity -/

/-- Evaluation homomorphism `w ↦ I_w := A₁ ⊕ ⋯ ⊕ A_n` from nonempty words in
`FreeSemigroup (Abstraction k)` to `InterfaceClass k`. -/
noncomputable def evalInterfaceWord {k : ℕ} :
    FreeSemigroup (Abstraction k) →ₙ* InterfaceClass k :=
  FreeSemigroup.lift (Subtype.val : Abstraction k → InterfaceClass k)

theorem evalInterfaceWord_def {k : ℕ} :
    (evalInterfaceWord : FreeSemigroup (Abstraction k) →ₙ* InterfaceClass k) =
      FreeSemigroup.lift (Subtype.val : Abstraction k → InterfaceClass k) := by
  rw [evalInterfaceWord]; rfl
@[simp, grind =] theorem evalInterfaceWord_of {k : ℕ} (A : Abstraction k) :
    evalInterfaceWord (FreeSemigroup.of A) = A.val := by rw [evalInterfaceWord]; rfl
theorem evalInterfaceWord_mul {k : ℕ} (w₁ w₂ : FreeSemigroup (Abstraction k)) :
    evalInterfaceWord (w₁ * w₂) = evalInterfaceWord w₁ * evalInterfaceWord w₂ :=
  map_mul evalInterfaceWord w₁ w₂

/-- Evaluating `freeSemigroupOfFn A hn` via `evalInterfaceWord` yields the semigroup product
`A 0 ⊕ ⋯ ⊕ A (n - 1)` in `InterfaceClass k`. -/
@[simp, grind =] theorem evalInterfaceWord_freeSemigroupOfFn {k : ℕ} :
    ∀ {n : ℕ} (A : Fin n → Abstraction k) (hn : 1 ≤ n),
      evalInterfaceWord (freeSemigroupOfFn A hn) = semigroupFinProd (fun i ↦ (A i).val) hn
  | 0, _, hn => absurd hn (Nat.not_succ_le_zero 0)
  | 1, _, _ => by simp
  | m + 2, A, _ => by
    rw [freeSemigroupOfFn_succ, map_mul, evalInterfaceWord_of,
      evalInterfaceWord_freeSemigroupOfFn (fun i : Fin (m + 1) ↦ A i.succ) (Nat.succ_pos m),
      semigroupFinProd_succ]

/-- For every nonempty word `w` over `Abstraction k`, the abstraction `⟦I_w⟧` of `I_w` equals the
evaluation `[w]_{𝒜_k}` (`FreeSemigroup.lift id w`) in the semigroup `Abstraction k`. -/
@[simp, grind =] theorem abstractionHom_evalInterfaceWord {k : ℕ}
    (w : FreeSemigroup (Abstraction k)) :
    abstractionHom (evalInterfaceWord w) = FreeSemigroup.lift id w := by
  change (abstractionHom.comp evalInterfaceWord) w = FreeSemigroup.lift id w
  refine DFunLike.congr_fun (FreeSemigroup.hom_ext ?_) w; funext A; simp

/-! ### Boundary Transfer Across Equal Abstractions -/

/-- Two ambient `k`-interface graphs have the same abstraction iff their `torsoBasic` interface
graphs are isomorphic. -/
theorem SubInterfaceGraph.abstraction_eq_iff {k : ℕ} {U₁ U₂ : Type*}
    {𝔾₁ : SubInterfaceGraph k U₁} {𝔾₂ : SubInterfaceGraph k U₂} :
    𝔾₁.toInterfaceGraph.abstraction = 𝔾₂.toInterfaceGraph.abstraction ↔
      Nonempty (InterfaceIso 𝔾₁.torsoBasic.toInterfaceGraph 𝔾₂.torsoBasic.toInterfaceGraph) := by
  rw [Abstraction.ext_iff, InterfaceGraph.abstraction_val, InterfaceGraph.abstraction_val,
    ← torsoBasic_toInterfaceGraph_isoClass, ← torsoBasic_toInterfaceGraph_isoClass,
    InterfaceGraph.isoClass_eq_iff]

/-- If `𝔾₁` and `𝔾₂` have the same abstraction and `v ∈ L₁ ∩ R₁`, then `𝔾₂` has a vertex in
`L₂ ∩ R₂` with the same label. -/
theorem SubInterfaceGraph.exists_mem_left_inter_right_of_abstraction_eq {k : ℕ} {U₁ U₂ : Type*}
    {𝔾₁ : SubInterfaceGraph k U₁} {𝔾₂ : SubInterfaceGraph k U₂}
    (habst : 𝔾₁.toInterfaceGraph.abstraction = 𝔾₂.toInterfaceGraph.abstraction)
    {v : U₁} (hv : v ∈ 𝔾₁.leftSet ∩ 𝔾₁.rightSet) :
    ∃ v' : U₂, ∃ hv' : v' ∈ 𝔾₂.leftSet ∩ 𝔾₂.rightSet,
      𝔾₂.label ⟨v', 𝔾₂.leftSet_subset hv'.1⟩ = 𝔾₁.label ⟨v, 𝔾₁.leftSet_subset hv.1⟩ := by
  obtain ⟨e⟩ := abstraction_eq_iff.mp habst
  let x : 𝔾₁.torsoBasic.verts := ⟨v, (𝔾₁.torsoBasic_verts).symm ▸ Or.inl hv.1⟩
  let y : 𝔾₂.torsoBasic.verts := e.toEquiv x
  have hyL : y.1 ∈ 𝔾₂.leftSet := by
    simpa using (e.mem_leftSet_iff x).mpr (by simpa [x] using hv.1)
  have hyR : y.1 ∈ 𝔾₂.rightSet := by
    simpa using (e.mem_rightSet_iff x).mpr (by simpa [x] using hv.2)
  refine ⟨y.1, ⟨hyL, hyR⟩, ?_⟩
  have hlbl := e.map_label x; simp only [toInterfaceGraph_label] at hlbl
  rw [← 𝔾₂.torsoBasic_label y.1 y.2 (𝔾₂.leftSet_subset hyL), hlbl,
    𝔾₁.torsoBasic_label v x.2 (𝔾₁.leftSet_subset hv.1)]

/-- If two ambient `k`-interface graphs `𝔾₁` and `𝔾₂` share the same abstraction, the same right
boundary `R`, and vertex labels on `R`, then their `torsoBasic` graphs agree on `R`. -/
theorem SubInterfaceGraph.torsoBasic_adj_rightSet_iff_of_abstraction_eq {k : ℕ} {U : Type*}
    {𝔾₁ 𝔾₂ : SubInterfaceGraph k U}
    (habst : 𝔾₁.toInterfaceGraph.abstraction = 𝔾₂.toInterfaceGraph.abstraction)
    (hR : 𝔾₁.rightSet = 𝔾₂.rightSet)
    (hlbl : ∀ {u : U} (h₁ : u ∈ 𝔾₁.verts) (h₂ : u ∈ 𝔾₂.verts),
      𝔾₁.label ⟨u, h₁⟩ = 𝔾₂.label ⟨u, h₂⟩)
    {u v : U} (hu : u ∈ 𝔾₁.rightSet) (hv : v ∈ 𝔾₁.rightSet) :
    𝔾₁.torsoBasic.graph.Adj u v ↔ 𝔾₂.torsoBasic.graph.Adj u v := by
  obtain ⟨e⟩ := abstraction_eq_iff.mp habst
  have hfix : ∀ {w : U} (hw : w ∈ 𝔾₁.rightSet),
      (e.toEquiv ⟨w, (𝔾₁.torsoBasic_verts).symm ▸ Or.inr hw⟩).1 = w := fun {w} hw ↦ by
    let xw : 𝔾₁.torsoBasic.verts := ⟨w, (𝔾₁.torsoBasic_verts).symm ▸ Or.inr hw⟩
    have hyR : (e.toEquiv xw).1 ∈ 𝔾₂.rightSet := by
      simpa using (e.mem_rightSet_iff xw).mpr (by simpa [xw] using hw)
    apply 𝔾₂.injOn_rightSet hyR (hR ▸ hw)
    have hm := e.map_label xw; simp only [toInterfaceGraph_label] at hm
    rw [← 𝔾₂.torsoBasic_label _ (e.toEquiv xw).2 (𝔾₂.rightSet_subset hyR), hm,
      𝔾₁.torsoBasic_label w xw.2 (𝔾₁.rightSet_subset hw)]
    exact hlbl (𝔾₁.rightSet_subset hw) (𝔾₂.rightSet_subset (hR ▸ hw))
  let xu : 𝔾₁.torsoBasic.verts := ⟨u, (𝔾₁.torsoBasic_verts).symm ▸ Or.inr hu⟩
  let xv : 𝔾₁.torsoBasic.verts := ⟨v, (𝔾₁.torsoBasic_verts).symm ▸ Or.inr hv⟩
  simpa [xu, xv, hfix hu, hfix hv] using (e.map_adj_iff (u := xu) (v := xv)).symm

end Papers.arxiv_2602_24270
