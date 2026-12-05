module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Arrighi, Marin Costes, Luidnel
   Maignan, "Causal graph rewriting", arXiv:2609.25188 (v1), https://arxiv.org/abs/2609.25188v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2609_25188.GraphExamples
public import Papers.arxiv_2609_25188.LocalRules

/-!
# Time-Dilation Port Alphabet, State Space, and Closed Line-Graph Family

This module formalizes the basic definitions and structural invariants for Section 4.3 of Pablo
Arrighi, Marin Costes, and Luidnel Maignan, *Causal graph rewriting*
(`arXiv:2609.25188v1`), under standard Lean axioms.

## Main declarations and source correspondence

* `main.tex` (Section 4.3, lines 1914–1974):
  - Three-port alphabet (`\pi = \{l, l', r\}`) and state space: `TDPort`, `TDPort.isLeft`,
    `TDPort.otherLeft`, `TDState`, `TDState.leftParticle`, `TDState.rightParticle`,
    `TDState.clearLeft`, `TDState.clearRight`, `TDState.nextCenter`, `TDState.isRed`.
  - Closed family of 1D time-dilation line graphs: `IsTDStandardLineGraph`,
    `tdInfiniteLineGraphs`, `tdClosedFamily`, `isClosedFamily_tdClosedFamily`, `tdLineGraph`,
    `TDSymAdj`, `TDSymAdjWithout`, `HasTDLineStructure`, and structural port/bridge/forest
    invariants on `tdClosedFamily`.
-/

public section

namespace Papers.arxiv_2609_25188

open Digraph Digraph.PortGraph Function Relation

/-! ### 1. Three-Port Alphabet `TDPort` and Time-Dilation State Alphabet `TDState` -/

/-- Three-element spatial port alphabet `{l, l', r}` supporting anomalous `.l'` links. -/
inductive TDPort : Type | l | l' | r deriving DecidableEq

/-- Explicit finite-type enumeration `{.l, .l', .r}` of `TDPort`. -/
instance TDPort.instFintype : Fintype TDPort :=
  ⟨{.l, .l', .r}, fun p ↦ by cases p <;> simp⟩

namespace TDPort

/-- Predicate distinguishing left-side ports `{.l, .l'}` (`true`) from `.r` (`false`). -/
def isLeft : TDPort → Bool | .l => true | .l' => true | .r => false

theorem isLeft_def : isLeft = fun | .l => true | .l' => true | .r => false := by rfl
@[simp, grind =] theorem isLeft_l : isLeft .l = true := by rfl
@[simp, grind =] theorem isLeft_l' : isLeft .l' = true := by rfl
@[simp, grind =] theorem isLeft_r : isLeft .r = false := by rfl
theorem isLeft_iff {p : TDPort} : p.isLeft = true ↔ p = .l ∨ p = .l' := by cases p <;> decide
theorem not_isLeft_iff {p : TDPort} : p.isLeft = false ↔ p = .r := by cases p <;> decide
@[simp] theorem card : Fintype.card TDPort = 3 := by decide

/-- Complementary left-side port (`otherLeft .l = .l'`, `otherLeft .l' = .l`). -/
def otherLeft : TDPort → TDPort | .l => .l' | .l' => .l | .r => .l

@[simp, grind =] theorem otherLeft_l : otherLeft .l = .l' := by rfl
@[simp, grind =] theorem otherLeft_l' : otherLeft .l' = .l := by rfl
theorem otherLeft_isLeft {p : TDPort} : p.otherLeft.isLeft = true := by cases p <;> decide
theorem otherLeft_ne {p : TDPort} (hp : p.isLeft = true) : p.otherLeft ≠ p := by
  cases p <;> simp at hp ⊢
theorem eq_or_eq_otherLeft {p q : TDPort} (hp : p.isLeft = true) (hq : q.isLeft = true) :
    q = p ∨ q = p.otherLeft := by cases p <;> cases q <;> simp at hp hq ⊢

end TDPort

/-- Internal vertex states extending `ParticleState` (`Bool × Bool`) with `.green` and `.red`
time-dilation clock states. -/
inductive TDState : Type
  | normal : ParticleState → TDState
  | green
  | red
  deriving DecidableEq

namespace TDState

/-- Left-moving particle bit extracted from a state (`.green` and `.red` carry no particles). -/
def leftParticle : TDState → Bool | .normal (l, _) => l | _ => false

/-- Right-moving particle bit extracted from a state (`.green` and `.red` carry no particles). -/
def rightParticle : TDState → Bool | .normal (_, r) => r | _ => false

/-- Clears the left-moving half of a `.normal` state while leaving `.green` and `.red` fixed. -/
def clearLeft : TDState → TDState | .normal (_, r) => .normal (false, r) | s => s

/-- Clears the right-moving half of a `.normal` state while leaving `.green` and `.red` fixed. -/
def clearRight : TDState → TDState | .normal (l, _) => .normal (l, false) | s => s

/-- Updated state of the active centre vertex `u' = ⟨u.time + 1, u.pos⟩`: `.normal` shifts
`(sw.leftParticle, sv.rightParticle)` while `.green` and `.red` oscillate. -/
def nextCenter : TDState → TDState → TDState → TDState
  | .normal _, sv, sw => .normal (sw.leftParticle, sv.rightParticle)
  | .green, _, _ => .red
  | .red, _, _ => .green

/-- Predicate identifying `.red` dilation vertices (`true` iff `.red`). -/
def isRed : TDState → Bool | .red => true | _ => false

@[simp, grind =] theorem leftParticle_normal (l r : Bool) :
    leftParticle (.normal (l, r)) = l := by rfl
@[simp, grind =] theorem leftParticle_green : leftParticle .green = false := by rfl
@[simp, grind =] theorem leftParticle_red : leftParticle .red = false := by rfl
@[simp, grind =] theorem rightParticle_normal (l r : Bool) :
    rightParticle (.normal (l, r)) = r := by rfl
@[simp, grind =] theorem rightParticle_green : rightParticle .green = false := by rfl
@[simp, grind =] theorem rightParticle_red : rightParticle .red = false := by rfl
@[simp, grind =] theorem clearLeft_normal (l r : Bool) :
    clearLeft (.normal (l, r)) = .normal (false, r) := by rfl
@[simp, grind =] theorem clearLeft_green : clearLeft .green = .green := by rfl
@[simp, grind =] theorem clearLeft_red : clearLeft .red = .red := by rfl
@[simp, grind =] theorem clearRight_normal (l r : Bool) :
    clearRight (.normal (l, r)) = .normal (l, false) := by rfl
@[simp, grind =] theorem clearRight_green : clearRight .green = .green := by rfl
@[simp, grind =] theorem clearRight_red : clearRight .red = .red := by rfl
@[simp, grind =] theorem nextCenter_normal (ul ur : Bool) (sv sw : TDState) :
    nextCenter (.normal (ul, ur)) sv sw =
      .normal (sw.leftParticle, sv.rightParticle) := by rfl
@[simp, grind =] theorem nextCenter_green (sv sw : TDState) :
    nextCenter .green sv sw = .red := by rfl
@[simp, grind =] theorem nextCenter_red (sv sw : TDState) :
    nextCenter .red sv sw = .green := by rfl
@[simp, grind =] theorem isRed_normal (p : ParticleState) : isRed (.normal p) = false := by rfl
@[simp, grind =] theorem isRed_green : isRed .green = false := by rfl
@[simp, grind =] theorem isRed_red : isRed .red = true := by rfl

end TDState

/-! ### 2. Bi-Infinite Time-Dilation Line Graphs, `tdClosedFamily`, and Structural Invariants -/

private lemma state_mk_apply {X Pi Sigma : Type*} (P : PortGraph (Name X) Pi Sigma)
    (hP : IsCausalGraph P) (u : Name X) : CausalGraph.state ⟨P, hP⟩ u = P.state u :=
  congrFun (CausalGraph.state_def ⟨P, hP⟩) u

private lemma mem_actGraph_edges_iff {X Pi Sigma : Type*} (R : Renaming X)
    (G : CausalGraph X Pi Sigma) {u v : Name X} {p q : Pi} :
    (⟨u, p⟩, ⟨v, q⟩) ∈ (R.actGraph G).edges ↔
      (⟨R.toNameEquiv.symm u, p⟩, ⟨R.toNameEquiv.symm v, q⟩) ∈ G.edges := by
  rw [R.actGraph_edges]
  refine ⟨fun ⟨⟨⟨a, pa⟩, ⟨b, pb⟩⟩, he, hEq⟩ ↦ ?_, fun h ↦ ⟨_, h, by simp⟩⟩
  simp only [Prod.map_apply, PortRef.mapEquiv_apply, Prod.mk.injEq, PortRef.mk.injEq] at hEq
  rcases hEq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; simpa using he

private lemma actGraph_edge_map_iff {X Pi Sigma : Type*} (R : Renaming X)
    (G : CausalGraph X Pi Sigma) {u v : Name X} {p q : Pi} :
    (⟨R.toNameEquiv u, p⟩, ⟨R.toNameEquiv v, q⟩) ∈ (R.actGraph G).edges ↔
      (⟨u, p⟩, ⟨v, q⟩) ∈ G.edges := by
  rw [mem_actGraph_edges_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma reflTransGen_symm {V : Type*} {R S : V → V → Prop}
    (hRS : ∀ {x y}, R x y → S y x) {x y : V} (h : ReflTransGen R x y) :
    ReflTransGen S y x := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .trans (.single (hRS hbc)) ih

/-- Predicate for a borderless bi-infinite 1D time-dilation line causal graph: after some
renaming `R`, internal vertices are `{⟨0, k⟩ | k : ℤ}`, border is `∅`, states are `some (σ k)`,
and each bond `(k, k + 1)` links `⟨⟨0, k⟩, .r⟩` with `⟨⟨0, k + 1⟩, q⟩` where `q ∈ {.l, .l'}`. -/
def IsTDStandardLineGraph (G : CausalGraph ℤ TDPort TDState) : Prop :=
  ∃ (R : Renaming ℤ) (dir lp : ℤ → Bool) (σ : ℤ → TDState),
    (∀ u : Name ℤ, u ∈ (R.actGraph G).internal ↔ u.time = 0) ∧
    (R.actGraph G).border = ∅ ∧
    (∀ x : ℤ, (R.actGraph G).state ⟨0, x⟩ = some (σ x)) ∧
    (R.actGraph G).edges = {e | ∃ k : ℤ,
      let q : TDPort := if lp k then .l else .l'
      if dir k then e = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, q⟩)
      else e = (⟨⟨0, k + 1⟩, q⟩, ⟨⟨0, k⟩, .r⟩)}

theorem isTDStandardLineGraph_def (G : CausalGraph ℤ TDPort TDState) :
    IsTDStandardLineGraph G = ∃ (R : Renaming ℤ) (dir lp : ℤ → Bool) (σ : ℤ → TDState),
      (∀ u : Name ℤ, u ∈ (R.actGraph G).internal ↔ u.time = 0) ∧
      (R.actGraph G).border = ∅ ∧ (∀ x : ℤ, (R.actGraph G).state ⟨0, x⟩ = some (σ x)) ∧
      (R.actGraph G).edges = {e | ∃ k : ℤ,
        let q : TDPort := if lp k then .l else .l'
        if dir k then e = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, q⟩)
        else e = (⟨⟨0, k + 1⟩, q⟩, ⟨⟨0, k⟩, .r⟩)} := by rfl

/-- Generator set of borderless bi-infinite 1D time-dilation line causal graphs. -/
def tdInfiniteLineGraphs : Set (CausalGraph ℤ TDPort TDState) := {G | IsTDStandardLineGraph G}

theorem tdInfiniteLineGraphs_def : tdInfiniteLineGraphs = {G | IsTDStandardLineGraph G} := by rfl

@[simp, grind =] theorem mem_tdInfiniteLineGraphs_iff {G : CausalGraph ℤ TDPort TDState} :
    G ∈ tdInfiniteLineGraphs ↔ IsTDStandardLineGraph G := by rfl

/-- Closed family generated by `tdInfiniteLineGraphs` under renaming, induced subgraphs, and
vertex-disjoint compatible joins. -/
def tdClosedFamily : Set (CausalGraph ℤ TDPort TDState) := closedClosure tdInfiniteLineGraphs

theorem tdClosedFamily_def : tdClosedFamily = closedClosure tdInfiniteLineGraphs := by rfl

/-- Every standard bi-infinite time-dilation line graph belongs to `tdClosedFamily`. -/
theorem tdInfiniteLineGraphs_subset_tdClosedFamily :
    tdInfiniteLineGraphs ⊆ tdClosedFamily := subset_closedClosure _

/-- `tdClosedFamily` is a closed family of causal graphs. -/
theorem isClosedFamily_tdClosedFamily : IsClosedFamily tdClosedFamily :=
  isClosedFamily_closedClosure tdInfiniteLineGraphs

private lemma acyclic_and_chainFinite_of_rank {V : Type*} {D : Digraph V} (r : V → ℕ) (M : ℕ)
    (hr : ∀ v, r v ≤ M) (hstep : ∀ u v, D.Adj u v → r u < r v) :
    D.IsAcyclic ∧ D.IsChainFinite := by
  have htr {u v} (huv : TransGen D.Adj u v) : r u < r v := by
    induction huv with
    | single h => exact hstep _ _ h
    | tail _ h i => exact i.trans (hstep _ _ h)
  have hacyc : D.IsAcyclic := fun u hu ↦ Nat.lt_irrefl _ (htr hu)
  have hfwd : ¬ ∃ f : ℕ → V, ∀ n : ℕ, D.Adj (f n) (f (n + 1)) := fun ⟨f, hf⟩ ↦ by
    have hle : ∀ n, r (f 0) + n ≤ r (f n) := fun n ↦ by
      induction n with | zero => simp | succ n ih => have := hstep _ _ (hf n); omega
    have := hle (M + 1); have := hr (f (M + 1)); omega
  have hbwd : ¬ ∃ f : ℕ → V, ∀ n : ℕ, D.Adj (f (n + 1)) (f n) := fun ⟨f, hf⟩ ↦ by
    have hle : ∀ n, r (f n) + n ≤ r (f 0) := fun n ↦ by
      induction n with | zero => simp | succ n ih => have := hstep _ _ (hf n); omega
    have := hle (M + 1); have := hr (f 0); omega
  exact ⟨hacyc, (isChainFinite_iff_no_infinite_walk hacyc).mpr ⟨hfwd, hbwd⟩⟩

private def tdLinePortGraph (dir lp : ℤ → Bool) (σ : ℤ → TDState) :
    PortGraph (Name ℤ) TDPort TDState where
  internal := {u | u.time = 0}; border := ∅
  edges := {e | ∃ k : ℤ, let q : TDPort := if lp k then .l else .l'
    if dir k then e = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, q⟩)
    else e = (⟨⟨0, k + 1⟩, q⟩, ⟨⟨0, k⟩, .r⟩)}
  state u := if u.time = 0 then some (σ u.pos) else none

/-- Bi-infinite 1D time-dilation line causal graph at time `0` with bond orientations `dir`,
left-port choices `lp`, and states `σ`, certified acyclic and chain-finite by bounded spatial rank
`r : ℤ → ℕ`. -/
def tdLineGraph (dir lp : ℤ → Bool) (σ : ℤ → TDState) (r : ℤ → ℕ) (M : ℕ)
    (hrmax : ∀ x : ℤ, r x ≤ M)
    (hdir : ∀ k : ℤ, if dir k then r k < r (k + 1) else r (k + 1) < r k) :
    CausalGraph ℤ TDPort TDState :=
  let P := tdLinePortGraph dir lp σ
  have hb := acyclic_and_chainFinite_of_rank (D := P.toDigraph) (fun u ↦ r u.pos) M
    (fun u ↦ hrmax u.pos) fun u v huv ↦ by
      rw [PortGraph.toDigraph_adj, PortGraph.adj_iff] at huv
      rcases huv with ⟨_, _, k, hk⟩; have hk' := hdir k
      by_cases hd : dir k <;> simp only [hd, ↓reduceIte] at hk hk' <;> cases hk <;> exact hk'
  ⟨P, { state_none := fun u hu ↦ by simpa [P, tdLinePortGraph] using hu,
        disjoint_internal_border := by simp [P, tdLinePortGraph],
        edges_mem_verts := fun _ ⟨k, hk⟩ ↦ by
          by_cases hd : dir k <;> simp only [hd, ↓reduceIte] at hk <;> subst hk <;>
            simp [P, PortGraph.verts_def, tdLinePortGraph],
        edges_not_both_border := fun _ ⟨k, hk⟩ ↦ by
          by_cases hd : dir k <;> simp only [hd, ↓reduceIte] at hk <;> subst hk <;>
            simp [P, tdLinePortGraph],
        border_attached := fun _ hu ↦ hu.elim,
        port_saturated := fun _ ⟨k₁, hk₁⟩ _ ⟨k₂, hk₂⟩ ↦ by
          have hne : ∀ b : Bool, TDPort.r ≠ (if b then .l else .l') := by decide
          by_cases h₁ : dir k₁ <;> by_cases h₂ : dir k₂ <;>
            simp only [h₁, h₂, ↓reduceIte] at hk₁ hk₂ <;> subst hk₁ hk₂ <;>
            refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> first
            | exact absurd (congrArg PortRef.port h) (hne _)
            | exact absurd (congrArg PortRef.port h).symm (hne _)
            | (have hk : k₁ = k₂ := by
                 have hv := congrArg (·.vertex.pos) h; dsimp at hv; omega
               subst hk; first | rfl | exact absurd h₁ h₂ | exact absurd h₂ h₁),
        acyclic := hb.1,
        unique_pos := fun u hu v hv hp ↦ by
          simp only [P, PortGraph.verts_def, tdLinePortGraph, Set.union_empty,
            Set.mem_ofPred] at hu hv
          exact Name.ext (hu.trans hv.symm) hp,
        chainFinite := hb.2 }⟩

@[simp, grind =] theorem tdLineGraph_internal (dir lp : ℤ → Bool) (σ : ℤ → TDState)
    (r : ℤ → ℕ) (M : ℕ) (hrmax : ∀ x : ℤ, r x ≤ M)
    (hdir : ∀ k : ℤ, if dir k then r k < r (k + 1) else r (k + 1) < r k) :
    (tdLineGraph dir lp σ r M hrmax hdir).internal = {u | u.time = 0} := by
  rw [CausalGraph.internal_def]; rfl
@[simp, grind =] theorem tdLineGraph_border (dir lp : ℤ → Bool) (σ : ℤ → TDState)
    (r : ℤ → ℕ) (M : ℕ) (hrmax : ∀ x : ℤ, r x ≤ M)
    (hdir : ∀ k : ℤ, if dir k then r k < r (k + 1) else r (k + 1) < r k) :
    (tdLineGraph dir lp σ r M hrmax hdir).border = ∅ := by rw [CausalGraph.border_def]; rfl
@[simp, grind =] theorem tdLineGraph_state_zero (dir lp : ℤ → Bool) (σ : ℤ → TDState)
    (r : ℤ → ℕ) (M : ℕ) (hrmax : ∀ x : ℤ, r x ≤ M)
    (hdir : ∀ k : ℤ, if dir k then r k < r (k + 1) else r (k + 1) < r k) (x : ℤ) :
    (tdLineGraph dir lp σ r M hrmax hdir).state ⟨0, x⟩ = some (σ x) := by
  rw [tdLineGraph, state_mk_apply]; simp [tdLinePortGraph]

/-- Explicit edge set of `tdLineGraph dir lp σ r M hrmax hdir`. -/
theorem tdLineGraph_edges (dir lp : ℤ → Bool) (σ : ℤ → TDState) (r : ℤ → ℕ) (M : ℕ)
    (hrmax : ∀ x : ℤ, r x ≤ M)
    (hdir : ∀ k : ℤ, if dir k then r k < r (k + 1) else r (k + 1) < r k) :
    (tdLineGraph dir lp σ r M hrmax hdir).edges = {e | ∃ k : ℤ,
      let q : TDPort := if lp k then .l else .l'
      if dir k then e = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, q⟩)
      else e = (⟨⟨0, k + 1⟩, q⟩, ⟨⟨0, k⟩, .r⟩)} := by rw [CausalGraph.edges_def]; rfl

/-- Every `tdLineGraph` belongs to `tdInfiniteLineGraphs`. -/
theorem tdLineGraph_mem_tdInfiniteLineGraphs (dir lp : ℤ → Bool) (σ : ℤ → TDState)
    (r : ℤ → ℕ) (M : ℕ) (hrmax : ∀ x : ℤ, r x ≤ M)
    (hdir : ∀ k : ℤ, if dir k then r k < r (k + 1) else r (k + 1) < r k) :
    tdLineGraph dir lp σ r M hrmax hdir ∈ tdInfiniteLineGraphs :=
  ⟨Renaming.refl ℤ, dir, lp, σ, by simp, by simp, by simp, by simp [tdLineGraph_edges]⟩

/-- Every `tdLineGraph` belongs to `tdClosedFamily`. -/
theorem tdLineGraph_mem_tdClosedFamily (dir lp : ℤ → Bool) (σ : ℤ → TDState)
    (r : ℤ → ℕ) (M : ℕ) (hrmax : ∀ x : ℤ, r x ≤ M)
    (hdir : ∀ k : ℤ, if dir k then r k < r (k + 1) else r (k + 1) < r k) :
    tdLineGraph dir lp σ r M hrmax hdir ∈ tdClosedFamily :=
  tdInfiniteLineGraphs_subset_tdClosedFamily
    (tdLineGraph_mem_tdInfiniteLineGraphs dir lp σ r M hrmax hdir)

/-- Undirected vertex adjacency in a causal graph: `G.Adj x y ∨ G.Adj y x`. -/
def TDSymAdj {X Pi Sigma : Type*} (G : CausalGraph X Pi Sigma) (x y : Name X) : Prop :=
  G.Adj x y ∨ G.Adj y x

theorem tdSymAdj_iff {X Pi Sigma : Type*} (G : CausalGraph X Pi Sigma) (x y : Name X) :
    TDSymAdj G x y ↔ G.Adj x y ∨ G.Adj y x := by rfl

/-- Undirected vertex adjacency of `G` with the undirected edge `{a, b}` removed. -/
def TDSymAdjWithout {X Pi Sigma : Type*} (G : CausalGraph X Pi Sigma) (a b x y : Name X) : Prop :=
  TDSymAdj G x y ∧ ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))

theorem tdSymAdjWithout_iff {X Pi Sigma : Type*} (G : CausalGraph X Pi Sigma)
    (a b x y : Name X) :
    TDSymAdjWithout G a b x y ↔ TDSymAdj G x y ∧ ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by rfl

/-- Structural line-forest invariant for graphs in `tdClosedFamily`. -/
def HasTDLineStructure (G : CausalGraph ℤ TDPort TDState) : Prop :=
  (∀ e ∈ G.edges, (e.1.port.isLeft = true ∧ e.2.port = .r) ∨
    (e.1.port = .r ∧ e.2.port.isLeft = true)) ∧
  (∀ u : Name ℤ, ∀ e₁ ∈ G.edges, ∀ e₂ ∈ G.edges,
    (e₁.1 = ⟨u, .l⟩ ∨ e₁.2 = ⟨u, .l⟩) →
    (e₂.1 = ⟨u, .l'⟩ ∨ e₂.2 = ⟨u, .l'⟩) → False) ∧
  (∀ u ∈ G.internal, ∃ s : TDState, G.state u = some s) ∧
  (∀ u ∈ G.internal,
    (∃ v : Name ℤ, ∃ pl : TDPort, pl.isLeft = true ∧
      ((⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges ∨ (⟨v, .r⟩, ⟨u, pl⟩) ∈ G.edges)) ∧
    (∃ w : Name ℤ, ∃ pw : TDPort, pw.isLeft = true ∧
      ((⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges ∨ (⟨w, pw⟩, ⟨u, .r⟩) ∈ G.edges))) ∧
  (∀ {u v w : Name ℤ} {pl pw : TDPort}, pl.isLeft = true → pw.isLeft = true →
    ((⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges ∨ (⟨v, .r⟩, ⟨u, pl⟩) ∈ G.edges) →
    ((⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges ∨ (⟨w, pw⟩, ⟨u, .r⟩) ∈ G.edges) → v ≠ w) ∧
  (∀ a b : Name ℤ, G.Adj a b → ¬ ReflTransGen (TDSymAdjWithout G a b) a b)

private lemma hasTDLineStructure_renaming {G : CausalGraph ℤ TDPort TDState}
    (hG : HasTDLineStructure G) (R : Renaming ℤ) : HasTDLineStructure (R.actGraph G) := by
  rcases hG with ⟨hp, hmut, hst, hdeg, hne, hbr⟩
  refine ⟨fun _ he ↦ ?_, fun u _ he₁ _ he₂ h1 h2 ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_,
    fun hpl hpw hel her hvw ↦ ?_, fun a' b' hab' hw ↦ ?_⟩
  · rcases (R.actGraph_edges G ▸ he) with ⟨e₀, he₀, rfl⟩; simpa using hp e₀ he₀
  · rw [R.actGraph_edges] at he₁ he₂
    rcases he₁ with ⟨⟨⟨v₁, p₁⟩, ⟨w₁, q₁⟩⟩, he₁, rfl⟩
    rcases he₂ with ⟨⟨⟨v₂, p₂⟩, ⟨w₂, q₂⟩⟩, he₂, rfl⟩
    simp only [Prod.map_apply, PortRef.mapEquiv_apply, PortRef.mk.injEq,
      ← Equiv.eq_symm_apply] at h1 h2
    exact hmut (R.toNameEquiv.symm u) _ he₁ _ he₂ (by simpa using h1) (by simpa using h2)
  · rcases (R.actGraph_internal G ▸ hu) with ⟨u₀, hu₀, rfl⟩
    rw [R.actGraph_state, Equiv.symm_apply_apply]; exact hst u₀ hu₀
  · rcases (R.actGraph_internal G ▸ hu) with ⟨u₀, hu₀, rfl⟩
    rcases hdeg u₀ hu₀ with ⟨⟨v₀, pl, hpl, hv₀⟩, ⟨w₀, pw, hpw, hw₀⟩⟩
    exact ⟨⟨R.toNameEquiv v₀, pl, hpl, hv₀.imp (actGraph_edge_map_iff R G).mpr
      (actGraph_edge_map_iff R G).mpr⟩, ⟨R.toNameEquiv w₀, pw, hpw,
      hw₀.imp (actGraph_edge_map_iff R G).mpr (actGraph_edge_map_iff R G).mpr⟩⟩
  · exact hne hpl hpw (hel.imp (mem_actGraph_edges_iff R G).mp (mem_actGraph_edges_iff R G).mp)
      (her.imp (mem_actGraph_edges_iff R G).mp (mem_actGraph_edges_iff R G).mp)
      (congrArg R.toNameEquiv.symm hvw)
  · rw [R.actGraph_adj] at hab'
    refine hbr _ _ hab' (hw.lift R.toNameEquiv.symm fun {c d} hcd ↦
      ⟨hcd.1.imp (R.actGraph_adj G c d).mp (R.actGraph_adj G d c).mp, fun e ↦ hcd.2 (e.elim
        (fun h ↦ Or.inl ⟨R.toNameEquiv.symm.injective h.1, R.toNameEquiv.symm.injective h.2⟩)
        (fun h ↦ Or.inr ⟨R.toNameEquiv.symm.injective h.1, R.toNameEquiv.symm.injective h.2⟩))⟩)

private lemma hasTDLineStructure_tdClosedFamily {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) : HasTDLineStructure G := by
  refine closedClosure_minimal (S := {H | HasTDLineStructure H})
    ⟨fun hH R ↦ hasTDLineStructure_renaming hH R, fun {G₀ H₀} hG₀ hle ↦ ?_,
     fun {G₁ G₂} h₁ h₂ hdisj hcomp ↦ ?_⟩ (fun G₀ hG₀ ↦ ?_) hG
  · rcases hG₀ with ⟨hp, hmut, hst, hdeg, hne, hbr⟩
    have sub {e} (h : e ∈ H₀.edges) : e ∈ G₀.edges := CausalGraph.edges_subset_of_le hle h
    have adj_le {x y} (h : H₀.Adj x y) : G₀.Adj x y :=
      let ⟨p, q, he⟩ := H₀.adj_iff.mp h; G₀.adj_iff.mpr ⟨p, q, sub he⟩
    refine ⟨fun e he ↦ hp e (sub he), fun u _ he₁ _ he₂ ↦ hmut u _ (sub he₁) _ (sub he₂),
      fun u hu ↦ CausalGraph.state_eq_of_le hle hu ▸
        hst u (CausalGraph.internal_subset_of_le hle hu), fun u hu ↦ ?_,
      fun hpl hpw hel her ↦ hne hpl hpw (hel.imp sub sub) (her.imp sub sub),
      fun a b hab hw ↦ hbr a b (adj_le hab)
        (ReflTransGen.mono (fun _ _ h ↦ ⟨h.1.imp adj_le adj_le, h.2⟩) a b hw)⟩
    have hu_int : u ∈ G₀.internal ∩ H₀.internal :=
      ⟨CausalGraph.internal_subset_of_le hle hu, hu⟩
    rcases hdeg u hu_int.1 with ⟨⟨v, pl, hpl, hv⟩, ⟨w, pw, hpw, hw⟩⟩
    have lift {e} (he : e ∈ G₀.edges) (ht : e.1.vertex = u ∨ e.2.vertex = u) :
        e ∈ H₀.edges := by
      rw [CausalGraph.le_iff_eq_induce_internal.mp hle, CausalGraph.induce_edges]
      exact ⟨he, ht.elim (fun h ↦ Or.inl (h ▸ hu_int)) (fun h ↦ Or.inr (h ▸ hu_int))⟩
    exact ⟨⟨v, pl, hpl, hv.imp (lift · (Or.inl rfl)) (lift · (Or.inr rfl))⟩,
      ⟨w, pw, hpw, hw.imp (lift · (Or.inl rfl)) (lift · (Or.inr rfl))⟩⟩
  · rcases h₁ with ⟨hp₁, hm₁, hs₁, hd₁, hn₁, hb₁⟩
    rcases h₂ with ⟨hp₂, hm₂, hs₂, hd₂, hn₂, hb₂⟩
    have vo {A : CausalGraph ℤ TDPort TDState} {u : Name ℤ} {q : TDPort} {e}
        (he : e ∈ A.edges) (h : e.1 = ⟨u, q⟩ ∨ e.2 = ⟨u, q⟩) : u ∈ A.verts := by
      rcases h with h | h <;> (have hv := congrArg PortRef.vertex h; dsimp at hv) <;>
        [exact hv ▸ (A.edges_mem_verts he).1; exact hv ▸ (A.edges_mem_verts he).2]
    refine ⟨fun e he ↦ (CausalGraph.join_edges hcomp ▸ he).elim (hp₁ e) (hp₂ e),
      fun u e₁ he₁ e₂ he₂ h1 h2 ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_,
      fun hpl hpw hel her ↦ ?_, fun a b hab hw ↦ ?_⟩
    · rw [CausalGraph.join_edges hcomp] at he₁ he₂
      rcases he₁ with h₁e | h₁e <;> rcases he₂ with h₂e | h₂e
      exacts [hm₁ u e₁ h₁e e₂ h₂e h1 h2, Set.disjoint_left.mp hdisj (vo h₁e h1) (vo h₂e h2),
        Set.disjoint_left.mp hdisj (vo h₂e h2) (vo h₁e h1), hm₂ u e₁ h₁e e₂ h₂e h1 h2]
    · exact (CausalGraph.join_internal hcomp ▸ hu).elim
        (fun h ↦ CausalGraph.join_state_left hcomp h ▸ hs₁ u h)
        (fun h ↦ CausalGraph.join_state_right hcomp h ▸ hs₂ u h)
    · rw [CausalGraph.join_edges hcomp]
      rcases (CausalGraph.join_internal hcomp ▸ hu) with hu₁ | hu₂
      · rcases hd₁ u hu₁ with ⟨⟨v, pl, hpl, hv⟩, ⟨w, pw, hpw, hw⟩⟩
        exact ⟨⟨v, pl, hpl, hv.imp Or.inl Or.inl⟩, ⟨w, pw, hpw, hw.imp Or.inl Or.inl⟩⟩
      · rcases hd₂ u hu₂ with ⟨⟨v, pl, hpl, hv⟩, ⟨w, pw, hpw, hw⟩⟩
        exact ⟨⟨v, pl, hpl, hv.imp Or.inr Or.inr⟩, ⟨w, pw, hpw, hw.imp Or.inr Or.inr⟩⟩
    · have so {x y px py} (hm : (⟨x, px⟩, ⟨y, py⟩) ∈ (G₁.join G₂).edges ∨
          (⟨y, py⟩, ⟨x, px⟩) ∈ (G₁.join G₂).edges) :
          (((⟨x, px⟩, ⟨y, py⟩) ∈ G₁.edges ∨
              (⟨y, py⟩, ⟨x, px⟩) ∈ G₁.edges) ∧ x ∈ G₁.verts) ∨
          (((⟨x, px⟩, ⟨y, py⟩) ∈ G₂.edges ∨
              (⟨y, py⟩, ⟨x, px⟩) ∈ G₂.edges) ∧ x ∈ G₂.verts) := by
        simp only [CausalGraph.join_edges hcomp, Set.mem_union] at hm
        rcases hm with (h | h) | (h | h)
        exacts [Or.inl ⟨Or.inl h, (G₁.edges_mem_verts h).1⟩,
          Or.inr ⟨Or.inl h, (G₂.edges_mem_verts h).1⟩,
          Or.inl ⟨Or.inr h, (G₁.edges_mem_verts h).2⟩,
          Or.inr ⟨Or.inr h, (G₂.edges_mem_verts h).2⟩]
      rcases so hel with ⟨l₁, hu₁⟩ | ⟨l₂, hu₂⟩ <;> rcases so her with ⟨r₁, hu₁'⟩ | ⟨r₂, hu₂'⟩
      exacts [hn₁ hpl hpw l₁ r₁, absurd hu₂' (Set.disjoint_left.mp hdisj hu₁),
        absurd hu₂ (Set.disjoint_left.mp hdisj hu₁'), hn₂ hpl hpw l₂ r₂]
    · have hadj_sp {x y} (hxy : (G₁.join G₂).Adj x y) :
          (G₁.Adj x y ∧ x ∈ G₁.verts ∧ y ∈ G₁.verts) ∨
            (G₂.Adj x y ∧ x ∈ G₂.verts ∧ y ∈ G₂.verts) := by
        obtain ⟨p, q, he⟩ := (G₁.join G₂).adj_iff.mp hxy; rw [CausalGraph.join_edges hcomp] at he
        exact he.elim (fun h ↦ Or.inl ⟨G₁.adj_iff.mpr ⟨p, q, h⟩, G₁.edges_mem_verts h⟩)
          (fun h ↦ Or.inr ⟨G₂.adj_iff.mpr ⟨p, q, h⟩, G₂.edges_mem_verts h⟩)
      have hside {A B : CausalGraph ℤ TDPort TDState} (hAB : Disjoint A.verts B.verts)
          (hsp : ∀ {x y}, (G₁.join G₂).Adj x y →
            (A.Adj x y ∧ x ∈ A.verts ∧ y ∈ A.verts) ∨ (x ∈ B.verts ∧ y ∈ B.verts))
          (hbA : ∀ x y, A.Adj x y → ¬ ReflTransGen (TDSymAdjWithout A x y) x y)
          (habA : A.Adj a b) (haA : a ∈ A.verts) : False := by
        have hsp_sym {x y} (h : TDSymAdj (G₁.join G₂) x y) :
            (TDSymAdj A x y ∧ x ∈ A.verts ∧ y ∈ A.verts) ∨ (x ∈ B.verts ∧ y ∈ B.verts) :=
          h.elim (fun h1 ↦ (hsp h1).imp (fun ⟨hA, hV⟩ ↦ ⟨Or.inl hA, hV⟩) id)
            fun h2 ↦ (hsp h2).imp (fun ⟨hA, hy, hx⟩ ↦ ⟨Or.inr hA, hx, hy⟩) And.symm
        have hproj {z}
            (hz : ReflTransGen (TDSymAdjWithout (G₁.join G₂) a b) a z) :
            z ∈ A.verts ∧ ReflTransGen (TDSymAdjWithout A a b) a z := by
          induction hz with
          | refl => exact ⟨haA, .refl⟩
          | @tail c _ _ hcd ih =>
            rcases hsp_sym hcd.1 with ⟨hcA, _, hdV⟩ | ⟨hcB, _⟩
            · exact ⟨hdV, ih.2.tail ⟨hcA, hcd.2⟩⟩
            · exact absurd ih.1 (Set.disjoint_left.mp hAB.symm hcB)
        exact hbA a b habA (hproj hw).2
      rcases hadj_sp hab with ⟨hab₁, ha₁, _⟩ | ⟨hab₂, ha₂, _⟩
      · exact hside hdisj (fun h ↦ (hadj_sp h).imp id fun ⟨_, h⟩ ↦ h) hb₁ hab₁ ha₁
      · exact hside hdisj.symm
          (fun h ↦ (hadj_sp h).symm.imp id fun ⟨_, h⟩ ↦ h) hb₂ hab₂ ha₂
  · rcases hG₀ with ⟨R, dir, lp, σ, hI, _, hS, hE⟩
    suffices hRG : HasTDLineStructure (R.actGraph G₀) by
      simpa [Renaming.symm_actGraph_actGraph] using hasTDLineStructure_renaming hRG R.symm
    have hL : ∀ b : Bool, (if b then TDPort.l else TDPort.l').isLeft = true := by decide
    have hEdge {e} (he : e ∈ (R.actGraph G₀).edges) : ∃ k : ℤ,
        (dir k = true ∧
          e = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, if lp k then .l else .l'⟩)) ∨
        (dir k = false ∧
          e = (⟨⟨0, k + 1⟩, if lp k then .l else .l'⟩, ⟨⟨0, k⟩, .r⟩)) := by
      obtain ⟨k, hk⟩ := hE ▸ he
      by_cases hd : dir k <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hk
      exacts [⟨k, Or.inl ⟨hd, hk⟩⟩, ⟨k, Or.inr ⟨Bool.eq_false_iff.mpr hd, hk⟩⟩]
    refine ⟨fun e he ↦ ?_, fun u _ he₁ _ he₂ h1 h2 ↦ ?_, fun ⟨t, x⟩ hu ↦ ?_,
      fun ⟨t, k⟩ hu ↦ ?_, fun hpl hpw hel her ↦ ?_, fun a b hab hw ↦ ?_⟩
    · obtain ⟨k, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hEdge he
      exacts [Or.inr ⟨rfl, hL _⟩, Or.inl ⟨hL _, rfl⟩]
    · have gp {p : TDPort} {e} (hp : p.isLeft = true) (he : e ∈ (R.actGraph G₀).edges)
          (h : e.1 = ⟨u, p⟩ ∨ e.2 = ⟨u, p⟩) :
          ∃ k, u = ⟨0, k + 1⟩ ∧ (if lp k then TDPort.l else TDPort.l') = p := by
        obtain ⟨k, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hEdge he <;> rcases h with h | h <;> cases h <;>
          first | cases hp | exact ⟨k, rfl, rfl⟩
      obtain ⟨k₁, hu1, hl1⟩ := gp rfl he₁ h1; obtain ⟨k₂, hu2, hl2⟩ := gp rfl he₂ h2
      have hk : k₁ = k₂ := by
        have hp := congrArg Name.pos (hu1.symm.trans hu2); dsimp at hp; omega
      subst hk; rw [hl1] at hl2; cases hl2
    · have ht := (hI _).mp hu; subst ht; exact ⟨σ x, hS x⟩
    · have ht := (hI _).mp hu; subst ht; rw [hE]
      refine ⟨⟨⟨0, k - 1⟩, if lp (k - 1) then .l else .l', hL _, ?_⟩,
        ⟨⟨0, k + 1⟩, if lp k then .l else .l', hL _, ?_⟩⟩
      · have hk1 : (⟨0, k⟩ : Name ℤ) = ⟨0, (k - 1) + 1⟩ := by ext <;> simp
        by_cases hd : dir (k - 1)
        · exact Or.inr ⟨k - 1, by simp [hd, hk1]⟩
        · exact Or.inl ⟨k - 1, by simp [hd, hk1]⟩
      · by_cases hd : dir k
        · exact Or.inl ⟨k, by simp [hd]⟩
        · exact Or.inr ⟨k, by simp [hd]⟩
    · have get_lr {x y : Name ℤ} {px : TDPort} (hpx : px.isLeft = true)
          (h : (⟨x, px⟩, ⟨y, .r⟩) ∈ (R.actGraph G₀).edges ∨
            (⟨y, .r⟩, ⟨x, px⟩) ∈ (R.actGraph G₀).edges) : x.pos = y.pos + 1 := by
        rcases h with he | he <;> obtain ⟨k, ⟨_, hEq⟩ | ⟨_, hEq⟩⟩ := hEdge he
        · exact absurd (congrArg (·.1.port) hEq) (by cases px <;> simp_all)
        · have h1 := congrArg (·.1.vertex.pos) hEq; have h2 := congrArg (·.2.vertex.pos) hEq
          dsimp at h1 h2; omega
        · have h1 := congrArg (·.2.vertex.pos) hEq; have h2 := congrArg (·.1.vertex.pos) hEq
          dsimp at h1 h2; omega
        · exact absurd (congrArg (·.2.port) hEq) (by cases px <;> simp_all)
      have h1 := get_lr hpl hel; have h2 := get_lr hpw her.symm
      intro hvw; have hp := congrArg Name.pos hvw; omega
    · have hadj {x y} (h : (R.actGraph G₀).Adj x y) :
          ∃ k : ℤ, (x = ⟨0, k⟩ ∧ y = ⟨0, k + 1⟩) ∨ (x = ⟨0, k + 1⟩ ∧ y = ⟨0, k⟩) := by
        obtain ⟨p, q, he⟩ := (R.actGraph G₀).adj_iff.mp h
        obtain ⟨k, ⟨_, hEq⟩ | ⟨_, hEq⟩⟩ := hEdge he
        · exact ⟨k, Or.inl ⟨congrArg (·.1.vertex) hEq, congrArg (·.2.vertex) hEq⟩⟩
        · exact ⟨k, Or.inr ⟨congrArg (·.1.vertex) hEq, congrArg (·.2.vertex) hEq⟩⟩
      have hsym {x y} (h : TDSymAdj (R.actGraph G₀) x y) :=
        h.elim hadj fun h' ↦ let ⟨k, hk⟩ := hadj h'; ⟨k, hk.symm.imp And.symm And.symm⟩
      obtain ⟨k, hside⟩ := hsym (Or.inl hab)
      have hinv {z} (hz : ReflTransGen (TDSymAdjWithout (R.actGraph G₀) a b) a z) :
          (a.pos ≤ k ↔ z.pos ≤ k) := by
        induction hz with
        | refl => exact Iff.rfl
        | @tail c d _ hcd ih =>
          obtain ⟨m, hm⟩ := hsym hcd.1
          have hmk : m ≠ k := fun hmk ↦ by
            subst hmk
            rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hcd.2 (by simp)
          rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ih.trans (by dsimp; omega)
      have hp := hinv hw; rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp at hp; omega)

/-- Every edge of a graph in `tdClosedFamily` connects `.r` with a left port (`{.l, .l'}`). -/
theorem tdClosedFamily_edge_ports {G : CausalGraph ℤ TDPort TDState} (hG : G ∈ tdClosedFamily)
    {e : PortName ℤ TDPort × PortName ℤ TDPort} (he : e ∈ G.edges) :
    (e.1.port.isLeft = true ∧ e.2.port = .r) ∨ (e.1.port = .r ∧ e.2.port.isLeft = true) :=
  (hasTDLineStructure_tdClosedFamily hG).1 e he

/-- Mutual exclusion of `.l` and `.l'` at every vertex of a graph in `tdClosedFamily`. -/
theorem tdClosedFamily_left_port_mutex {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u : Name ℤ} {e₁ e₂ : PortName ℤ TDPort × PortName ℤ TDPort}
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges)
    (h1 : e₁.1 = ⟨u, .l⟩ ∨ e₁.2 = ⟨u, .l⟩)
    (h2 : e₂.1 = ⟨u, .l'⟩ ∨ e₂.2 = ⟨u, .l'⟩) : False :=
  (hasTDLineStructure_tdClosedFamily hG).2.1 u e₁ he₁ e₂ he₂ h1 h2

/-- Any two left-side ports (`isLeft = true`) attached at the same vertex `u` in a
`tdClosedFamily` graph are equal. -/
theorem tdClosedFamily_left_port_eq {G : CausalGraph ℤ TDPort TDState} (hG : G ∈ tdClosedFamily)
    {u : Name ℤ} {p pl : TDPort} (hp : p.isLeft = true) (hpl : pl.isLeft = true)
    {e₁ e₂ : PortName ℤ TDPort × PortName ℤ TDPort} (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges)
    (h1 : e₁.1 = ⟨u, p⟩ ∨ e₁.2 = ⟨u, p⟩) (h2 : e₂.1 = ⟨u, pl⟩ ∨ e₂.2 = ⟨u, pl⟩) : p = pl := by
  cases p <;> cases pl <;>
    first | rfl | exact absurd hp (by decide) | exact absurd hpl (by decide)
          | exact False.elim (tdClosedFamily_left_port_mutex hG he₁ he₂ h1 h2)
          | exact False.elim (tdClosedFamily_left_port_mutex hG he₂ he₁ h2 h1)

/-- Every internal vertex of a graph in `tdClosedFamily` carries a `TDState`. -/
theorem tdClosedFamily_state_isSome {G : CausalGraph ℤ TDPort TDState} (hG : G ∈ tdClosedFamily)
    {u : Name ℤ} (hu : u ∈ G.internal) : ∃ s : TDState, G.state u = some s :=
  (hasTDLineStructure_tdClosedFamily hG).2.2.1 u hu

/-- Every internal vertex of a graph in `tdClosedFamily` has both a left-port neighbor and a
right-port neighbor. -/
theorem tdClosedFamily_internal_port_edges {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u : Name ℤ} (hu : u ∈ G.internal) :
    (∃ v : Name ℤ, ∃ pl : TDPort, pl.isLeft = true ∧
      ((⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges ∨ (⟨v, .r⟩, ⟨u, pl⟩) ∈ G.edges)) ∧
    (∃ w : Name ℤ, ∃ pw : TDPort, pw.isLeft = true ∧
      ((⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges ∨ (⟨w, pw⟩, ⟨u, .r⟩) ∈ G.edges)) :=
  (hasTDLineStructure_tdClosedFamily hG).2.2.2.1 u hu

/-- Every past vertex of a graph in `tdClosedFamily` has outgoing edges `(⟨u, pl⟩, ⟨v, .r⟩)`
and `(⟨u, .r⟩, ⟨w, pw⟩)` with `pl.isLeft = true` and `pw.isLeft = true`. -/
theorem tdClosedFamily_past_out_edges {G : CausalGraph ℤ TDPort TDState} (hG : G ∈ tdClosedFamily)
    {u : Name ℤ} (hu : u ∈ G.past) :
    (∃ v : Name ℤ, ∃ pl : TDPort, pl.isLeft = true ∧ (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) ∧
    (∃ w : Name ℤ, ∃ pw : TDPort, pw.isLeft = true ∧ (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges) := by
  rw [CausalGraph.mem_past_iff] at hu
  rcases tdClosedFamily_internal_port_edges hG hu.1 with ⟨⟨v, pl, hpl, hv⟩, ⟨w, pw, hpw, hw⟩⟩
  exact ⟨⟨v, pl, hpl, hv.resolve_right fun h ↦ hu.2 v (G.adj_iff.mpr ⟨.r, pl, h⟩)⟩,
    ⟨w, pw, hpw, hw.resolve_right fun h ↦ hu.2 w (G.adj_iff.mpr ⟨pw, .r, h⟩)⟩⟩

/-- Distinctness of the left-port neighbor `v` and right-port neighbor `w` of any vertex `u` in a
`tdClosedFamily` graph. -/
theorem tdClosedFamily_neighbors_ne {G : CausalGraph ℤ TDPort TDState} (hG : G ∈ tdClosedFamily)
    {u v w : Name ℤ} {pl pw : TDPort} (hpl : pl.isLeft = true) (hpw : pw.isLeft = true)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges ∨ (⟨v, .r⟩, ⟨u, pl⟩) ∈ G.edges)
    (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges ∨ (⟨w, pw⟩, ⟨u, .r⟩) ∈ G.edges) : v ≠ w :=
  (hasTDLineStructure_tdClosedFamily hG).2.2.2.2.1 hpl hpw hel her

/-- Undirected bridge property: in every graph `G ∈ tdClosedFamily`, deleting any edge `{a, b}`
leaves no undirected path between `a` and `b`. -/
theorem tdClosedFamily_edge_is_bridge {G : CausalGraph ℤ TDPort TDState} (hG : G ∈ tdClosedFamily)
    {a b : Name ℤ} (hab : G.Adj a b) : ¬ ReflTransGen (TDSymAdjWithout G a b) a b :=
  (hasTDLineStructure_tdClosedFamily hG).2.2.2.2.2 a b hab

/-- Undirected forest invariant: removing any vertex `u` whose left-side and right-side port
neighbors `v, w` are distinct leaves no undirected path between `v` and `w` avoiding `u`. -/
theorem tdClosedFamily_no_walk_avoiding_vertex {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u v w : Name ℤ} {pl pw : TDPort}
    (hpl : pl.isLeft = true) (hpw : pw.isLeft = true)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges ∨ (⟨v, .r⟩, ⟨u, pl⟩) ∈ G.edges)
    (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges ∨ (⟨w, pw⟩, ⟨u, .r⟩) ∈ G.edges) :
    ¬ ReflTransGen (fun x y ↦ TDSymAdj G x y ∧ x ≠ u ∧ y ≠ u) v w := by
  intro hwalk
  have hvw := tdClosedFamily_neighbors_ne hG hpl hpw hel her
  have huv : TDSymAdj G u v := hel.elim (fun h ↦ Or.inl (G.adj_iff.mpr ⟨pl, .r, h⟩))
    (fun h ↦ Or.inr (G.adj_iff.mpr ⟨.r, pl, h⟩))
  have huw : TDSymAdj G u w := her.elim (fun h ↦ Or.inl (G.adj_iff.mpr ⟨.r, pw, h⟩))
    (fun h ↦ Or.inr (G.adj_iff.mpr ⟨pw, .r, h⟩))
  have hne : u ≠ w := fun h ↦ huw.elim
    (fun h1 ↦ G.acyclic u (.single ((G.toDigraph_adj u u).mpr (h ▸ h1))))
    (fun h2 ↦ G.acyclic u (.single ((G.toDigraph_adj u u).mpr (h ▸ h2))))
  have hloop : ReflTransGen (TDSymAdjWithout G u w) u w := .trans (.single ⟨huv, fun h ↦
    h.elim (fun ⟨_, hv⟩ ↦ hvw hv) (fun ⟨h1, _⟩ ↦ hne h1)⟩) (ReflTransGen.mono (fun _ _ hcd ↦
      ⟨hcd.1, fun h ↦ h.elim (fun ⟨hc, _⟩ ↦ hcd.2.1 hc) (fun ⟨_, hd⟩ ↦ hcd.2.2 hd)⟩) v w hwalk)
  rcases huw with h1 | h2
  · exact tdClosedFamily_edge_is_bridge hG h1 hloop
  · exact tdClosedFamily_edge_is_bridge hG h2
      (reflTransGen_symm (fun hcd ↦ ⟨hcd.1.symm, fun e ↦
        hcd.2 (e.elim (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩))⟩) hloop)

/-- Directed forest separation: in any `G ∈ tdClosedFamily`, there is no directed walk from the
right-port neighbor `w` to the left-port neighbor `v` of an internal source `u`. -/
theorem tdClosedFamily_no_directed_walk_right_to_left {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u v w : Name ℤ} {pl pw : TDPort}
    (hpl : pl.isLeft = true) (hpw : pw.isLeft = true)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges) :
    ¬ ReflTransGen G.Adj w v := fun hwv ↦ by
  have huw : G.toDigraph.Adj u w := (G.toDigraph_adj u w).mpr (G.adj_iff.mpr ⟨.r, pw, her⟩)
  have hwalk {z} (hz : ReflTransGen G.Adj w z) : TransGen G.toDigraph.Adj u z ∧
      ReflTransGen (fun a b ↦ TDSymAdj G a b ∧ a ≠ u ∧ b ≠ u) w z := by
    induction hz with
    | refl => exact ⟨.single huw, .refl⟩
    | @tail c d _ hcd ih =>
      have hud := ih.1.tail ((G.toDigraph_adj c d).mpr hcd)
      exact ⟨hud, ih.2.tail ⟨Or.inl hcd, fun h ↦ G.acyclic u (h ▸ ih.1),
        fun h ↦ G.acyclic u (h ▸ hud)⟩⟩
  exact tdClosedFamily_no_walk_avoiding_vertex hG hpl hpw (Or.inl hel) (Or.inl her)
    (reflTransGen_symm (fun h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩) (hwalk hwv).2)

end Papers.arxiv_2609_25188
