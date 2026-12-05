module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford Green, Cornell Holmes, Mee Seong
   Im, "Multisymmetric polynomials on set-theoretic quiver representations", arXiv:2606.16956,
   https://arxiv.org/abs/2606.16956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16956.Graphs
public import Papers.arxiv_2606_16956.QuiverReps

import Mathlib.Data.Fintype.Pi

/-!
# Graph Encodings of Set-Valued Representations and Generating Functions

Formalizes Section 2.5 of Radford Green, Cornell Holmes, and Mee Seong Im,
"Multisymmetric polynomials on set-theoretic quiver representations" (`arXiv:2606.16956`).

## Main declarations

- `PartialRepMap`, `partialRepGraph`, `repGraph`, `repGraphsTo`, `repGraphs`,
  `repOnEquivRepGraphs`: subgraph encoding $G(W)$ and representable sets
  $\mathcal{R}_U(T \to S)$ and $\mathcal{R}(U)$.
- `isClosedUnder_iff_isSuccessorClosed`, `walkOfPath`, `pathOfWalk`, `repGraph_walk_iff`,
  `mem_stabilizingReps_iff_repGraph`: walk-path correspondence and stabilization on $G(W)$.
- `edgeGenFunOn`, `edgeGenFun`, `targetGenFunOn`, `targetGenFun`: generating functions in edge and
  vertex variables.

## Source correspondence

- `main.tex`: Section 2.5, Figure `\label{fig_00021}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16956

open Finset
open scoped Papers.arxiv_2606_16956

/-! ### Graph Encoding of Representations and Generating Functions -/

section GraphEncoding

variable {Q₀ : Type*} [DecidableEq Q₀] [Quiver Q₀]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- A $Q_1$-indexed tuple of partial maps $(W_\alpha : T_{s(\alpha)} \to U_{t(\alpha)})$. -/
abbrev PartialRepMap (V : Q₀ → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (T U : Finset (RepVertex V)) : Type _ :=
  ∀ {a b : Q₀}, (a ⟶ b) → (↥(fiber T a) → ↥(fiber U b))

/-- Equivalence between `PartialRepMap V T U` and total-edge-indexed maps. -/
def partialRepMapEquivTotal (T U : Finset (RepVertex V)) :
    PartialRepMap V T U ≃
      ∀ e : Quiver.Total Q₀, ↥(fiber T e.left) → ↥(fiber U e.right) where
  toFun W e u := W e.hom u
  invFun f _ _ α u := f ⟨_, _, α⟩ u
  left_inv _ := rfl
  right_inv _ := rfl

section SubgraphConstruction

variable [Fintype Q₀] [∀ a b : Q₀, Fintype (a ⟶ b)]

/-- Subgraph $G(W)$ on `U` induced by $W : \mathrm{PartialRepMap}(V, T, U)$. -/
noncomputable def partialRepGraph {T U : Finset (RepVertex V)}
    (W : PartialRepMap V T U) : Subgraph (RepVertex V) := by
  classical
  exact
    { verts := U
      edges := Finset.univ.filter fun e : Quiver.Total (RepVertex V) ↦
        ∃ (huT : e.left ∈ T) (_ : e.left ∈ U),
          (W e.hom ⟨e.left.elem, mem_fiber.2 huT⟩).1 = e.right.elem
      src_mem := fun _ he ↦ (Finset.mem_filter.1 he).2.2.1
      tgt_mem := fun e he ↦ by
        obtain ⟨huT, _, hright⟩ := (Finset.mem_filter.1 he).2
        have hmem := (W e.hom ⟨_, mem_fiber.2 huT⟩).2
        rw [hright, mem_fiber] at hmem; exact hmem }

@[simp] theorem partialRepGraph_verts {T U : Finset (RepVertex V)}
    (W : PartialRepMap V T U) : (partialRepGraph W).verts = U := rfl

theorem mem_partialRepGraph_edges {T U : Finset (RepVertex V)} {W : PartialRepMap V T U}
    {e : Quiver.Total (RepVertex V)} :
    e ∈ (partialRepGraph W).edges ↔
      ∃ (huT : e.left ∈ T) (_ : e.left ∈ U),
        (W e.hom ⟨e.left.elem, mem_fiber.2 huT⟩).1 = e.right.elem := by
  classical simp [partialRepGraph]

theorem mem_partialRepGraph_edges_of_subset {T U : Finset (RepVertex V)} (hTU : T ⊆ U)
    {W : PartialRepMap V T U} {e : Quiver.Total (RepVertex V)} :
    e ∈ (partialRepGraph W).edges ↔
      ∃ huT : e.left ∈ T, (W e.hom ⟨e.left.elem, mem_fiber.2 huT⟩).1 = e.right.elem := by
  rw [mem_partialRepGraph_edges]
  exact ⟨fun ⟨huT, _, h⟩ ↦ ⟨huT, h⟩, fun ⟨huT, h⟩ ↦ ⟨huT, hTU huT, h⟩⟩

theorem partialRepGraph_injective {T U : Finset (RepVertex V)} (hTU : T ⊆ U) :
    Function.Injective (partialRepGraph (T := T) (U := U)) := by
  intro W₁ W₂ h; funext a b α u
  let e : Quiver.Total (RepVertex V) := ⟨⟨a, u.1⟩, ⟨b, (W₁ α u).1⟩, α⟩
  have he₁ : e ∈ (partialRepGraph W₁).edges :=
    (mem_partialRepGraph_edges_of_subset hTU).2 ⟨mem_fiber.1 u.2, rfl⟩
  rw [h] at he₁
  exact Subtype.ext ((mem_partialRepGraph_edges_of_subset hTU).1 he₁).2.symm

/-- Subgraph $G(W)$ of $G(Q)$ associated to `W : RepOn V U`. -/
noncomputable def repGraph {U : Finset (RepVertex V)} (W : RepOn V U) :
    Subgraph (RepVertex V) :=
  partialRepGraph (T := U) (U := U) fun α u ↦ W.map α u

@[simp] theorem repGraph_verts {U : Finset (RepVertex V)} (W : RepOn V U) :
    (repGraph W).verts = U := rfl

theorem mem_repGraph_edges {U : Finset (RepVertex V)} {W : RepOn V U}
    {e : Quiver.Total (RepVertex V)} :
    e ∈ (repGraph W).edges ↔
      ∃ hu : e.left ∈ U, (W.map e.hom ⟨e.left.elem, mem_fiber.2 hu⟩).1 = e.right.elem :=
  mem_partialRepGraph_edges_of_subset Subset.rfl

theorem repGraph_injective {U : Finset (RepVertex V)} :
    Function.Injective (repGraph (V := V) (U := U)) := by
  intro W₁ W₂ h; ext a b α u
  exact congrArg (fun f : PartialRepMap V U U ↦ (f α u).1)
    (partialRepGraph_injective Subset.rfl h)

section RepGraphsFinset

variable [∀ a b : Q₀, DecidableEq (a ⟶ b)]

/-- The set $\mathcal R_U(T \to S)$ (guarded to `∅` unless $T, S \subseteq U$). -/
noncomputable def repGraphsTo (U T S : Finset (RepVertex V)) :
    Finset (Subgraph (RepVertex V)) := by
  classical
  exact if h : T ⊆ U ∧ S ⊆ U then
    (Finset.univ : Finset (∀ e : Quiver.Total Q₀,
      ↥(fiber T e.left) → ↥(fiber S e.right))).image
      fun f ↦ partialRepGraph (T := T) (U := U)
        fun {a b} α u ↦ ⟨(f ⟨a, b, α⟩ u).1, mem_fiber.2 (h.2 (mem_fiber.1 (f ⟨a, b, α⟩ u).2))⟩
  else ∅

theorem mem_repGraphsTo {U T S : Finset (RepVertex V)} {H : Subgraph (RepVertex V)} :
    H ∈ repGraphsTo U T S ↔
      T ⊆ U ∧ ∃ (hSU : S ⊆ U) (W : PartialRepMap V T S),
        H = partialRepGraph (T := T) (U := U)
          fun α u ↦ ⟨(W α u).1, mem_fiber.2 (hSU (mem_fiber.1 (W α u).2))⟩ := by
  classical
  simp only [repGraphsTo]
  split_ifs with h
  · rw [Finset.mem_image]
    exact ⟨fun ⟨f, _, heq⟩ ↦ ⟨h.1, h.2, (partialRepMapEquivTotal T S).symm f, heq.symm⟩,
      fun ⟨_, _, W, heq⟩ ↦ ⟨partialRepMapEquivTotal T S W, Finset.mem_univ _, heq.symm⟩⟩
  · exact ⟨fun hm ↦ False.elim (Finset.notMem_empty _ hm),
      fun ⟨hTU, hSU, _⟩ ↦ False.elim (h ⟨hTU, hSU⟩)⟩

/-- Intrinsic edge-uniqueness characterization of $\mathcal R_U(T \to S)$. -/
theorem mem_repGraphsTo_iff {U T S : Finset (RepVertex V)} {H : Subgraph (RepVertex V)} :
    H ∈ repGraphsTo U T S ↔
      T ⊆ U ∧ S ⊆ U ∧ H.verts = U ∧
        (∀ e ∈ H.edges, e.left ∈ T ∧ e.right ∈ S) ∧
        ∀ {a b : Q₀} (α : a ⟶ b) (u : ↥(fiber T a)),
          ∃! v : ↥(fiber S b),
            (⟨⟨a, u.1⟩, ⟨b, v.1⟩, α⟩ : Quiver.Total (RepVertex V)) ∈ H.edges := by
  constructor
  · intro hH
    obtain ⟨hTU, hSU, W, rfl⟩ := mem_repGraphsTo.1 hH
    refine ⟨hTU, hSU, rfl, fun e he ↦ ?_, fun α u ↦ ?_⟩
    · obtain ⟨huT, hright⟩ := (mem_partialRepGraph_edges_of_subset hTU).1 he
      exact ⟨huT, mem_fiber.1 (hright ▸ (W e.hom ⟨e.left.elem, mem_fiber.2 huT⟩).2)⟩
    · refine ⟨W α u, (mem_partialRepGraph_edges_of_subset hTU).2 ⟨mem_fiber.1 u.2, rfl⟩,
        fun v hv ↦ Subtype.ext ((mem_partialRepGraph_edges_of_subset hTU).1 hv).2.symm⟩
  · rintro ⟨hTU, hSU, hverts, hedges, huniq⟩
    rw [mem_repGraphsTo]
    let W : PartialRepMap V T S := fun {a b} α u ↦ Classical.choose (huniq α u).exists
    refine ⟨hTU, hSU, W, ?_⟩
    ext x
    · rw [partialRepGraph_verts, hverts]
    · rcases x with ⟨⟨la, lu⟩, ⟨rb, rv⟩, hom⟩
      rw [mem_partialRepGraph_edges_of_subset hTU]
      constructor
      · intro hx
        obtain ⟨hxT, hxS⟩ := hedges _ hx
        have hspec := Classical.choose_spec (huniq hom ⟨lu, mem_fiber.2 hxT⟩).exists
        have hEq := (huniq hom ⟨lu, mem_fiber.2 hxT⟩).unique hspec
          (y₂ := ⟨rv, mem_fiber.2 hxS⟩) hx
        exact ⟨hxT, congrArg Subtype.val hEq⟩
      · rintro ⟨hxT, hx_eq⟩
        have hspec := Classical.choose_spec (huniq hom ⟨lu, mem_fiber.2 hxT⟩).exists
        change _ ∈ H.edges at hspec
        dsimp [W] at hx_eq
        rw [← hx_eq]
        exact hspec

/-- The set $\mathcal R(U) = \mathcal R_U(U \to U)$ of representation subgraphs on `U`. -/
noncomputable def repGraphs (U : Finset (RepVertex V)) : Finset (Subgraph (RepVertex V)) :=
  repGraphsTo U U U
theorem repGraphs_def (U : Finset (RepVertex V)) : repGraphs U = repGraphsTo U U U := rfl

theorem mem_repGraphs {U : Finset (RepVertex V)} {H : Subgraph (RepVertex V)} :
    H ∈ repGraphs U ↔ ∃ W : RepOn V U, repGraph W = H := by
  rw [repGraphs, mem_repGraphsTo]
  exact ⟨fun ⟨_, _, W, h⟩ ↦ ⟨⟨fun α u ↦ W α u⟩, h.symm⟩,
    fun ⟨W, h⟩ ↦ ⟨Subset.rfl, Subset.rfl, fun α u ↦ W.map α u, h.symm⟩⟩

theorem repGraph_mem_repGraphs {U : Finset (RepVertex V)} (W : RepOn V U) :
    repGraph W ∈ repGraphs U := mem_repGraphs.2 ⟨W, rfl⟩

/-- Bijection $\Rep(Q, (U_a)) \simeq \mathcal R(U)$ sending $W \mapsto G(W)$. -/
noncomputable def repOnEquivRepGraphs (U : Finset (RepVertex V)) : RepOn V U ≃ ↥(repGraphs U) :=
  Equiv.ofBijective (fun W ↦ ⟨repGraph W, repGraph_mem_repGraphs W⟩)
    ⟨fun _ _ h ↦ repGraph_injective (congrArg Subtype.val h),
     fun ⟨_, hH⟩ ↦ let ⟨W, hW⟩ := mem_repGraphs.1 hH; ⟨W, Subtype.ext hW⟩⟩

theorem card_repGraphs (U : Finset (RepVertex V)) :
    #(repGraphs U) = Fintype.card (RepOn V U) := by
  rw [← Fintype.card_coe, Fintype.card_congr (repOnEquivRepGraphs U)]

end RepGraphsFinset

/-- Closure of `S` under `W` is equivalent to successor closure in $G(W)$. -/
theorem isClosedUnder_iff_isSuccessorClosed {U S : Finset (RepVertex V)} {W : RepOn V U} :
    IsClosedUnder S W ↔ (repGraph W).IsSuccessorClosed S := by
  rw [Subgraph.isSuccessorClosed_iff_direct]
  constructor
  · intro hclosed u hu v ⟨e, he, hleft, hright⟩
    obtain ⟨huU, he_eq⟩ := mem_repGraph_edges.1 he
    cases e with | mk l r hom =>
    dsimp at hleft hright huU he_eq; subst hleft; subst hright
    have hmap := hclosed hom ⟨l.elem, mem_fiber.2 huU⟩ (mem_fiber.2 hu)
    have hr_eq : r = ⟨r.vertex, (W.map hom ⟨l.elem, mem_fiber.2 huU⟩).1⟩ := by
      ext <;> [rfl; exact heq_of_eq he_eq.symm]
    exact hr_eq ▸ mem_fiber.1 hmap
  · intro hsc a b α u hu
    let e : Quiver.Total (RepVertex V) := ⟨⟨a, u.1⟩, ⟨b, (W.map α u).1⟩, α⟩
    have he : e ∈ (repGraph W).edges := mem_repGraph_edges.2 ⟨mem_fiber.1 u.2, rfl⟩
    exact mem_fiber.2 (hsc ⟨a, u.1⟩ (mem_fiber.1 hu) ⟨b, (W.map α u).1⟩ ⟨e, he, rfl, rfl⟩)

/-- Lift a path `p : Quiver.Path a b` starting at `u₁ : fiber U a` to a walk in $G(W)$. -/
noncomputable def walkOfPath {U : Finset (RepVertex V)} (W : RepOn V U) {a : Q₀} :
    ∀ {b : Q₀} (p : Quiver.Path a b) (u₁ : ↥(fiber U a)),
      (repGraph W).Walk ⟨a, u₁.1⟩ ⟨b, (W.evalPath p u₁).1⟩
  | _, .nil, _ => .nil
  | _, .cons p α, u₁ =>
    (walkOfPath W p u₁).cons
      ⟨⟨⟨_, (W.evalPath p u₁).1⟩, ⟨_, (W.evalPath (p.cons α) u₁).1⟩, α⟩,
        mem_repGraph_edges.2 ⟨mem_fiber.1 (W.evalPath p u₁).2, rfl⟩, rfl, rfl⟩

@[simp] theorem length_walkOfPath {U : Finset (RepVertex V)} (W : RepOn V U) {a b : Q₀}
    (p : Quiver.Path a b) (u₁ : ↥(fiber U a)) : (walkOfPath W p u₁).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [walkOfPath, ih]

/-- Project a walk in $G(W)$ to its underlying quiver path. -/
def pathOfWalk {U : Finset (RepVertex V)} (W : RepOn V U) {u : RepVertex V} :
    ∀ {nv : Subgraph.Node (repGraph W)},
      Quiver.Path (⟨u⟩ : Subgraph.Node (repGraph W)) nv → Quiver.Path u.vertex nv.val.vertex
  | _, .nil => .nil
  | _, .cons q e =>
    (pathOfWalk W q).cons (Quiver.homOfEq e.1.hom
      (congrArg RepVertex.vertex e.2.2.1) (congrArg RepVertex.vertex e.2.2.2))

private lemma length_pathOfWalk_node {U : Finset (RepVertex V)} (W : RepOn V U) {u : RepVertex V}
    {nv : Subgraph.Node (repGraph W)}
    (q : Quiver.Path (⟨u⟩ : Subgraph.Node (repGraph W)) nv) :
    (pathOfWalk W q).length = q.length := by
  induction q with | nil => rfl | cons _ _ ih => simp [pathOfWalk, ih]

@[simp] theorem length_pathOfWalk {U : Finset (RepVertex V)} (W : RepOn V U) {u v : RepVertex V}
    (q : (repGraph W).Walk u v) : (pathOfWalk W q).length = q.length :=
  length_pathOfWalk_node W q

private lemma pathOfWalk_evalPath {U : Finset (RepVertex V)} (W : RepOn V U) {u : RepVertex V}
    (hu : u ∈ U) : ∀ {nv : Subgraph.Node (repGraph W)}
    (q : Quiver.Path (⟨u⟩ : Subgraph.Node (repGraph W)) nv),
    nv.val = ⟨nv.val.vertex, (W.evalPath (pathOfWalk W q) ⟨u.elem, mem_fiber.2 hu⟩).1⟩
  | _, .nil => rfl
  | _, .cons (b := nb) q e => by
    have ih := pathOfWalk_evalPath W hu q
    obtain ⟨hbU, he_eq⟩ := mem_repGraph_edges.1 e.2.1
    cases e with | mk tot htot => cases tot with | mk l r hom =>
    rcases htot with ⟨_, hleft, hright⟩; cases nb with | mk nbv =>
    dsimp at hleft hright he_eq ih ⊢; subst hleft; subst hright
    cases l with | mk lv le =>
    have helem : (⟨le, mem_fiber.2 hbU⟩ : ↥(fiber U lv)) =
        W.evalPath (pathOfWalk W q) ⟨u.elem, mem_fiber.2 hu⟩ :=
      Subtype.ext (eq_of_heq (RepVertex.mk.inj ih).2)
    simp only [pathOfWalk, SetRep.evalPath_cons, Quiver.homOfEq_rfl, ← helem, he_eq]

/-- Every walk in $G(W)$ starting at `u ∈ U` lands at `W.evalPath (pathOfWalk W q) u`. -/
theorem repGraph_walk_evalPath {U : Finset (RepVertex V)} (W : RepOn V U) {u v : RepVertex V}
    (hu : u ∈ U) (q : (repGraph W).Walk u v) :
    v = ⟨v.vertex, (W.evalPath (pathOfWalk W q) ⟨u.elem, mem_fiber.2 hu⟩).1⟩ :=
  pathOfWalk_evalPath W hu q

/-- Walk-path correspondence in $G(W)$ (`walk_in_mathcal F`). -/
theorem repGraph_walk_iff {U : Finset (RepVertex V)} (W : RepOn V U) {u v : RepVertex V} :
    (∃ q : (repGraph W).Walk u v, 0 < q.length) ↔
      ∃ (hu : u ∈ U) (p : Quiver.Path u.vertex v.vertex),
        0 < p.length ∧ v = ⟨v.vertex, (W.evalPath p ⟨u.elem, mem_fiber.2 hu⟩).1⟩ := by
  constructor
  · rintro ⟨q, hq⟩
    have hu : u ∈ U := (Subgraph.Walk.endpoints_mem_verts q hq).1
    exact ⟨hu, pathOfWalk W q, by simpa using hq, repGraph_walk_evalPath W hu q⟩
  · rintro ⟨hu, p, hp, hv⟩
    cases u with | mk ua ue => cases v with | mk vb ve =>
    dsimp at p hv
    have hve : ve = (W.evalPath p ⟨ue, mem_fiber.2 hu⟩).1 :=
      eq_of_heq (RepVertex.mk.inj hv).2
    subst hve
    exact ⟨walkOfPath W p ⟨ue, mem_fiber.2 hu⟩, by simpa using hp⟩

section GeneratingFunctions

variable [∀ a b : Q₀, DecidableEq (a ⟶ b)]

/-- Stabilization in $S$ via the representation graph $G(W)$. -/
theorem mem_stabilizingReps_iff_repGraph {U S : Finset (RepVertex V)} {W : RepOn V U} :
    W ∈ stabilizingReps V S U ↔
      (repGraph W).IsSuccessorClosed S ∧
        ∃ B : ℕ, ∀ (u v : RepVertex V) (q : (repGraph W).Walk u v), B < q.length → v ∈ S := by
  rw [mem_stabilizingReps, stabilizesIn_def, isClosedUnder_iff_isSuccessorClosed]
  refine and_congr_right fun _ ↦ ⟨fun ⟨l₀, hl₀⟩ ↦ ⟨l₀, fun u v q hq ↦ ?_⟩,
      fun ⟨B, hB⟩ ↦ ⟨B, fun {a b} p hp u ↦ ?_⟩⟩
  · have hu : u ∈ U := (Subgraph.Walk.endpoints_mem_verts q (by omega)).1
    exact (repGraph_walk_evalPath W hu q) ▸
      mem_fiber.1 (hl₀ (pathOfWalk W q) (by simpa using hq) ⟨u.elem, mem_fiber.2 hu⟩)
  · exact mem_fiber.2 (hB ⟨a, u.1⟩ ⟨b, (W.evalPath p u).1⟩ (walkOfPath W p u) (by simpa using hp))

/-- Edge-variable generating function $P_U(\mathbf x) \in R_{G(Q)_E}$. -/
noncomputable def edgeGenFunOn (V : Q₀ → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (U : Finset (RepVertex V)) : EdgePoly (RepVertex V) :=
  ∑ W ∈ eventuallyConstantRepsOn V U, graphWeight (repGraph W)
theorem edgeGenFunOn_def (V : Q₀ → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (U : Finset (RepVertex V)) :
    edgeGenFunOn V U = ∑ W ∈ eventuallyConstantRepsOn V U, graphWeight (repGraph W) := rfl

/-- Edge-variable generating function $P(\mathbf x) = P_{\overline V}(\mathbf x)$. -/
noncomputable def edgeGenFun (V : Q₀ → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] :
    EdgePoly (RepVertex V) := edgeGenFunOn V Finset.univ
theorem edgeGenFun_def (V : Q₀ → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] :
    edgeGenFun V = edgeGenFunOn V Finset.univ := rfl

/-- Target-variable generating function $P_U(\mathbf x) \in R_{\overline V}$ on `U`. -/
noncomputable def targetGenFunOn (V : Q₀ → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (U : Finset (RepVertex V)) : VertexPoly (RepVertex V) :=
  targetSpec (RepVertex V) (edgeGenFunOn V U)
theorem targetGenFunOn_def (V : Q₀ → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (U : Finset (RepVertex V)) :
    targetGenFunOn V U = targetSpec (RepVertex V) (edgeGenFunOn V U) := rfl

/-- Target-variable generating function $P(\mathbf x) \in R_{\overline V}$ on $\overline V$. -/
noncomputable def targetGenFun (V : Q₀ → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] :
    VertexPoly (RepVertex V) := targetSpec (RepVertex V) (edgeGenFun V)
theorem targetGenFun_def (V : Q₀ → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] :
    targetGenFun V = targetSpec (RepVertex V) (edgeGenFun V) := rfl

end GeneratingFunctions

end SubgraphConstruction

end GraphEncoding

end Papers.arxiv_2606_16956
