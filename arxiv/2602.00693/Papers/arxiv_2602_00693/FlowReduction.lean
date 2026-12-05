module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Nurisso, Pierrick Leroy, Giovanni
   Petri, Francesco Vaccarino, "Topology and Geometry of the Learning Space of ReLU Networks:
   Connectivity and Singularities", arXiv:2602.00693 (v1), https://arxiv.org/abs/2602.00693.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00693.Defs
public import Papers.arxiv_2602_00693.NonEmptiness
public import TauCeti.Combinatorics.Network.Excess
public import Mathlib.Data.EReal.Basic

import Mathlib.Tactic.Linarith

/-!
# Induced Network Flow Reduction and Bottleneck Flow Equivalence

This module formalizes Appendix D.1 and Appendix D.2a of `arXiv:2602.00693v1`, translating the
connectedness of feed-forward ReLU invariant sets $\mathcal{H}_G(c)$ into feasibility of induced
network circulation problems $(FF_v^+)$ and $(FF_w^-)$ at out- and in-bottleneck hidden neurons,
under strictly standard Lean axioms.

1. **Induced flow multigraph `(FF_v^+)` and dual `(FF_w^-)`**:
   - `FlowNode G v` models $N_v = \overline{\mathrm{Anc}}(v) \sqcup \{s, t\}$.
   - `FlowHom G c v` models the five arc classes $A_o$ (`internal`), $A_i$ (`incoming`),
     $A_s$ (`source`), $A_t$ (`sink`), and $(t, s)$ (`circ`), with sum and `Fintype` APIs.
   - `flowLower`, `flowUpper`, `IsOutFlowFeasible`, `reverseBalance`, and `IsInFlowFeasible`
     formalize circulation conservation and lower/upper capacity bounds.
2. **Pure ancestors, pure descendants, and reverse duality**:
   - `pureAncestors_forwardClosed`, `pureDescendants_backwardClosed`, `outBottleneck_unique_edge`,
     `inBottleneck_unique_edge`, `mem_pureAncestors_reverse_iff`, `isForwardStable_reverse_iff`,
     `disjoint_pureAncestors_pureDescendants`, and `mem_columnCone_deleteCol_reverse_iff`.
3. **Lemma 1 (`lem:flow_connected`)**:
   - `exists_isOutFlowFeasible_of_isConnected` and `exists_isInFlowFeasible_of_isConnected`
     construct feasible circulations from deleted-column cone witnesses.
   - The converse proves `c ∈ Matrix.columnCone (Matrix.deleteCol (reducedIncidenceMatrix G) e)`
     across all three bottleneck cases, yielding
     `isConnected_invariantSet_iff_forall_flowFeasible`.

## Main declarations

- `Papers.arxiv_2602_00693.FlowNode`, `Papers.arxiv_2602_00693.FlowHom`
- `Papers.arxiv_2602_00693.flowLower`, `Papers.arxiv_2602_00693.flowUpper`
- `Papers.arxiv_2602_00693.IsOutFlowFeasible`, `Papers.arxiv_2602_00693.reverseBalance`,
  `Papers.arxiv_2602_00693.IsInFlowFeasible`
- `Papers.arxiv_2602_00693.pureAncestors_forwardClosed`,
  `Papers.arxiv_2602_00693.outBottleneck_unique_edge`,
  `Papers.arxiv_2602_00693.mem_pureAncestors_reverse_iff`,
  `Papers.arxiv_2602_00693.isForwardStable_reverse_iff`,
  `Papers.arxiv_2602_00693.disjoint_pureAncestors_pureDescendants`,
  `Papers.arxiv_2602_00693.mem_columnCone_deleteCol_reverse_iff`
- `Papers.arxiv_2602_00693.exists_isOutFlowFeasible_of_isConnected`,
  `Papers.arxiv_2602_00693.exists_isInFlowFeasible_of_isConnected`,
  `Papers.arxiv_2602_00693.isConnected_invariantSet_iff_forall_flowFeasible`

## Source correspondence

- `main.tex` (`arXiv:2602.00693v1`) and `Figures/fig_suppl.pdf`:
  - Appendix D.1 (L704–738): `FlowNode`, `FlowHom`, `flowLower`, `flowUpper`,
    `IsOutFlowFeasible`, `reverseBalance`, `IsInFlowFeasible`.
  - Appendix D.2a (`lem:flow_connected`, `eq:eq_flow`, L740–915):
    `exists_isOutFlowFeasible_of_isConnected`, `exists_isInFlowFeasible_of_isConnected`,
    `isConnected_invariantSet_iff_forall_flowFeasible`.
-/

public section

namespace Papers.arxiv_2602_00693

open Finset Matrix Relation Set

section InducedFlowNetwork

universe u
variable {V : Type u}

/-- Vertex set `N_v = pureAncestors G v ⊔ {s, t}` of the induced flow multigraph `(FF_v^+)`. -/
inductive FlowNode (G : FeedForwardDAG V) (v : Hidden G) : Type u
  | pure : {w : Hidden G // w ∈ pureAncestors G v} → FlowNode G v
  | src : FlowNode G v
  | snk : FlowNode G v

instance instDecidableEqFlowNode [DecidableEq V] (G : FeedForwardDAG V) (v : Hidden G) :
    DecidableEq (FlowNode G v)
  | .pure u, .pure w =>
      decidable_of_iff (u = w) ⟨congrArg FlowNode.pure, fun h ↦ by cases h; rfl⟩
  | .pure _, .src | .pure _, .snk | .src, .pure _ | .src, .snk | .snk, .pure _ | .snk, .src =>
      isFalse (by rintro ⟨⟩)
  | .src, .src | .snk, .snk => isTrue rfl

noncomputable instance instFintypeFlowNode [Fintype V] (G : FeedForwardDAG V) (v : Hidden G) :
    Fintype (FlowNode G v) := by
  classical
  exact Fintype.ofEquiv (Sum {w : Hidden G // w ∈ pureAncestors G v} Bool)
    { toFun := fun s ↦ match s with
        | .inl w => .pure w
        | .inr true => .src
        | .inr false => .snk
      invFun := fun x ↦ match x with
        | .pure w => .inl w
        | .src => .inr true
        | .snk => .inr false
      left_inv := fun s ↦ by rcases s with _ | (_ | _) <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Decomposition of sums over `FlowNode G v` into pure-ancestor nodes, `src`, and `snk`. -/
theorem sum_flowNode [Fintype V] (G : FeedForwardDAG V) (v : Hidden G)
    [Fintype {w : Hidden G // w ∈ pureAncestors G v}]
    {M : Type*} [AddCommMonoid M] (g : FlowNode G v → M) :
    ∑ x : FlowNode G v, g x =
      (∑ w : {w : Hidden G // w ∈ pureAncestors G v}, g (.pure w)) + g .src + g .snk := by
  let eqv : FlowNode G v ≃ Sum {w : Hidden G // w ∈ pureAncestors G v} Bool :=
    { toFun := fun x ↦ match x with | .pure w => .inl w | .src => .inr true | .snk => .inr false
      invFun := fun s ↦ match s with | .inl w => .pure w | .inr true => .src | .inr false => .snk
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun s ↦ by rcases s with _ | (_ | _) <;> rfl }
  rw [Fintype.sum_equiv eqv g (fun s ↦ g (eqv.symm s)) (fun x ↦ by cases x <;> rfl),
    Fintype.sum_sum_type, Fintype.sum_bool, ← add_assoc]
  rfl

/-- Arc family `A_v = A_o ⊔ A_i ⊔ A_s ⊔ A_t ⊔ {(t, s)}` of the induced flow multigraph `(FF_v^+)`.
-/
inductive FlowHom (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G) :
    FlowNode G v → FlowNode G v → Type u
  | internal {u w : {x : Hidden G // x ∈ pureAncestors G v}} (e : Edge G)
      (hsrc : e.src = u.1.val) (hdst : e.dst = w.1.val) :
      FlowHom G c v (.pure u) (.pure w)
  | incoming {w : {x : Hidden G // x ∈ pureAncestors G v}} (e : Edge G)
      (hsrc : ¬ ∃ u ∈ pureAncestors G v, u.val = e.src) (hdst : e.dst = w.1.val) :
      FlowHom G c v .src (.pure w)
  | source {w : {x : Hidden G // x ∈ pureAncestors G v}} (hc : c w.1 < 0) :
      FlowHom G c v .src (.pure w)
  | sink {w : {x : Hidden G // x ∈ pureAncestors G v}} (hc : 0 < c w.1) :
      FlowHom G c v (.pure w) .snk
  | circ : FlowHom G c v .snk .src

instance instIsEmptyFlowHomPureSrc (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    (u : {x : Hidden G // x ∈ pureAncestors G v}) :
    IsEmpty (FlowHom G c v (.pure u) .src) := ⟨fun h ↦ by cases h⟩

instance instIsEmptyFlowHomSrcSrc (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G) :
    IsEmpty (FlowHom G c v .src .src) := ⟨fun h ↦ by cases h⟩

instance instIsEmptyFlowHomSrcSnk (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G) :
    IsEmpty (FlowHom G c v .src .snk) := ⟨fun h ↦ by cases h⟩

instance instIsEmptyFlowHomSnkPure (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    (w : {x : Hidden G // x ∈ pureAncestors G v}) :
    IsEmpty (FlowHom G c v .snk (.pure w)) := ⟨fun h ↦ by cases h⟩

instance instIsEmptyFlowHomSnkSnk (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G) :
    IsEmpty (FlowHom G c v .snk .snk) := ⟨fun h ↦ by cases h⟩

instance instDecidableEqFlowHom [DecidableEq V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) (a b : FlowNode G v) : DecidableEq (FlowHom G c v a b) := by
  intro x y
  cases x with
  | internal e₁ _ _ =>
    cases y with
    | internal e₂ _ _ =>
      exact decidable_of_iff (e₁ = e₂) ⟨by rintro rfl; rfl, fun h ↦ by cases h; rfl⟩
  | incoming e₁ _ _ =>
    cases y with
    | incoming e₂ _ _ =>
      exact decidable_of_iff (e₁ = e₂) ⟨by rintro rfl; rfl, fun h ↦ by cases h; rfl⟩
    | source _ => exact isFalse (by rintro ⟨⟩)
  | source _ =>
    cases y with
    | incoming _ _ _ => exact isFalse (by rintro ⟨⟩)
    | source _ => exact isTrue rfl
  | sink _ => cases y with | sink _ => exact isTrue rfl
  | circ => cases y with | circ => exact isTrue rfl

noncomputable instance instFintypeFlowHom [Fintype V] (G : FeedForwardDAG V)
    (c : Hidden G → ℝ) (v : Hidden G) (a b : FlowNode G v) : Fintype (FlowHom G c v a b) := by
  classical
  match a, b with
  | .pure u, .pure w =>
    refine Fintype.ofEquiv {e : Edge G // e.src = u.1.val ∧ e.dst = w.1.val}
      { toFun := fun e ↦ .internal e.1 e.2.1 e.2.2
        invFun := fun h ↦ match h with | .internal e hs hd => ⟨e, hs, hd⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun h ↦ match h with | .internal _ _ _ => rfl }
  | .src, .pure w =>
    refine Fintype.ofEquiv
      (Sum {e : Edge G // (¬ ∃ u ∈ pureAncestors G v, u.val = e.src) ∧ e.dst = w.1.val}
        { _u : Unit // c w.1 < 0 })
      { toFun := fun s ↦ match s with
          | .inl e => .incoming e.1 e.2.1 e.2.2
          | .inr h => .source h.2
        invFun := fun h ↦ match h with
          | .incoming e hs hd => .inl ⟨e, hs, hd⟩
          | .source hc => .inr ⟨(), hc⟩
        left_inv := fun s ↦ by rcases s with ⟨_, _, _⟩ | ⟨⟨⟩, _⟩ <;> rfl
        right_inv := fun h ↦ by cases h <;> rfl }
  | .pure w, .snk =>
    refine Fintype.ofEquiv { _u : Unit // 0 < c w.1 }
      { toFun := fun h ↦ .sink h.2
        invFun := fun h ↦ match h with | .sink hc => ⟨(), hc⟩
        left_inv := fun ⟨⟨⟩, _⟩ ↦ rfl
        right_inv := fun h ↦ match h with | .sink _ => rfl }
  | .snk, .src =>
    refine Fintype.ofEquiv Unit
      { toFun := fun _ ↦ .circ, invFun := fun _ ↦ (), left_inv := fun ⟨⟩ ↦ rfl,
        right_inv := fun h ↦ match h with | .circ => rfl }
  | .pure _, .src | .src, .src | .src, .snk | .snk, .pure _ | .snk, .snk =>
    exact Fintype.ofIsEmpty

private lemma sum_subtype_eq_sum_dite {α M : Type*} [Fintype α] [AddCommMonoid M]
    (P : α → Prop) [DecidablePred P] (f : {a : α // P a} → M) :
    ∑ a : {a : α // P a}, f a = ∑ a : α, if h : P a then f ⟨a, h⟩ else 0 := by
  let e : {a : α // P a} ≃ {a : α // a ∈ Finset.univ.filter P} :=
    Equiv.subtypeEquivRight (by simp)
  rw [Fintype.sum_equiv e f (fun a ↦ if h : P a.1 then f ⟨a.1, h⟩ else 0)
      (fun a ↦ by simp [e, a.2]),
    ← Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ by simp)
      (fun a ↦ if h : P a then f ⟨a, h⟩ else 0), Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : P a <;> simp [h]

/-- Sum of a function over internal arcs `.pure u → .pure w`. -/
theorem sum_flowHom_pure_pure [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) (u w : {x : Hidden G // x ∈ pureAncestors G v})
    [DecidablePred (fun e : Edge G ↦ e.src = u.1.val ∧ e.dst = w.1.val)]
    {M : Type*} [AddCommMonoid M] (g : FlowHom G c v (.pure u) (.pure w) → M) :
    ∑ e : FlowHom G c v (.pure u) (.pure w), g e =
      ∑ e : Edge G, if h : e.src = u.1.val ∧ e.dst = w.1.val then
        g (.internal e h.1 h.2) else 0 := by
  let eqv : FlowHom G c v (.pure u) (.pure w) ≃
      {e : Edge G // e.src = u.1.val ∧ e.dst = w.1.val} :=
    { toFun := fun h ↦ match h with | .internal e hs hd => ⟨e, hs, hd⟩
      invFun := fun e ↦ .internal e.1 e.2.1 e.2.2
      left_inv := fun h ↦ match h with | .internal _ _ _ => rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv eqv g (fun e ↦ g (.internal e.1 e.2.1 e.2.2)) (fun h ↦ by cases h; rfl)]
  exact sum_subtype_eq_sum_dite (fun e : Edge G ↦ e.src = u.1.val ∧ e.dst = w.1.val)
    (fun e ↦ g (.internal e.1 e.2.1 e.2.2))

/-- Sum of a function over arcs `.src → .pure w` (`incoming` plus `source`). -/
theorem sum_flowHom_src_pure [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) (w : {x : Hidden G // x ∈ pureAncestors G v})
    [DecidablePred (fun e : Edge G ↦
      (¬ ∃ u ∈ pureAncestors G v, u.val = e.src) ∧ e.dst = w.1.val)]
    [Decidable (c w.1 < 0)]
    {M : Type*} [AddCommMonoid M] (g : FlowHom G c v .src (.pure w) → M) :
    ∑ e : FlowHom G c v .src (.pure w), g e =
      (∑ e : Edge G, if h : (¬ ∃ u ∈ pureAncestors G v, u.val = e.src) ∧ e.dst = w.1.val then
          g (.incoming e h.1 h.2) else 0) +
        (if hc : c w.1 < 0 then g (.source hc) else 0) := by
  let eqv : FlowHom G c v .src (.pure w) ≃
      Sum {e : Edge G // (¬ ∃ u ∈ pureAncestors G v, u.val = e.src) ∧ e.dst = w.1.val}
        { _u : Unit // c w.1 < 0 } :=
    { toFun := fun h ↦ match h with
        | .incoming e hs hd => .inl ⟨e, hs, hd⟩
        | .source hc => .inr ⟨(), hc⟩
      invFun := fun s ↦ match s with
        | .inl e => .incoming e.1 e.2.1 e.2.2
        | .inr h => .source h.2
      left_inv := fun h ↦ by cases h <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨_, _, _⟩ | ⟨⟨⟩, _⟩ <;> rfl }
  rw [Fintype.sum_equiv eqv g
    (Sum.elim (fun e ↦ g (.incoming e.1 e.2.1 e.2.2)) (fun h ↦ g (.source h.2)))
    (fun h ↦ by cases h <;> rfl), Fintype.sum_sum_type]
  congr 1
  · exact sum_subtype_eq_sum_dite
      (fun e : Edge G ↦ (¬ ∃ u ∈ pureAncestors G v, u.val = e.src) ∧ e.dst = w.1.val)
      (fun e ↦ g (.incoming e.1 e.2.1 e.2.2))
  · by_cases hc : c w.1 < 0 <;> simp only [hc, ↓reduceDIte]
    · exact Fintype.sum_eq_single ⟨(), hc⟩ fun x hx ↦ (hx (by rcases x with ⟨⟨⟩, _⟩; rfl)).elim
    · exact Finset.sum_eq_zero fun x _ ↦ False.elim (hc x.2)

/-- Sum of a function over sink arcs `.pure w → .snk`. -/
theorem sum_flowHom_pure_snk [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) (w : {x : Hidden G // x ∈ pureAncestors G v}) [Decidable (0 < c w.1)]
    {M : Type*} [AddCommMonoid M] (g : FlowHom G c v (.pure w) .snk → M) :
    ∑ e : FlowHom G c v (.pure w) .snk, g e = if hc : 0 < c w.1 then g (.sink hc) else 0 := by
  by_cases hc : 0 < c w.1 <;> simp only [hc, ↓reduceDIte]
  · exact Fintype.sum_eq_single (FlowHom.sink hc) fun e he ↦ (he (by cases e; rfl)).elim
  · exact Finset.sum_eq_zero fun e _ ↦ by cases e with | sink h => exact False.elim (hc h)

/-- Sum over sink arcs when `0 < c w.1`. -/
theorem sum_flowHom_pure_snk_of_pos [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) (w : {x : Hidden G // x ∈ pureAncestors G v}) (hc : 0 < c w.1)
    {M : Type*} [AddCommMonoid M] (g : FlowHom G c v (.pure w) .snk → M) :
    ∑ e : FlowHom G c v (.pure w) .snk, g e = g (.sink hc) := by
  classical rw [sum_flowHom_pure_snk]; simp [hc]

/-- Sum over sink arcs when `¬ 0 < c w.1`. -/
theorem sum_flowHom_pure_snk_of_not_pos [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) (w : {x : Hidden G // x ∈ pureAncestors G v}) (hc : ¬ 0 < c w.1)
    {M : Type*} [AddCommMonoid M] (g : FlowHom G c v (.pure w) .snk → M) :
    ∑ e : FlowHom G c v (.pure w) .snk, g e = 0 := by
  classical rw [sum_flowHom_pure_snk]; simp [hc]

/-- Sum of a function over the unique circulation arc `.snk → .src`. -/
@[simp]
theorem sum_flowHom_snk_src [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) {M : Type*} [AddCommMonoid M] (g : FlowHom G c v .snk .src → M) :
    ∑ e : FlowHom G c v .snk .src, g e = g .circ :=
  Fintype.sum_eq_single FlowHom.circ fun e he ↦ (he (by cases e; rfl)).elim

/-- Lower capacity bounds `l_e` on the arcs of `(FF_v^+)`. -/
def flowLower (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G) :
    TauCeti.Assignment (FlowHom G c v) ℝ
  | _, _, .internal _ _ _ | _, _, .incoming _ _ _ | _, _, .circ => 0
  | _, _, .source (w := w) _ => -c w.1
  | _, _, .sink (w := w) _ => c w.1

@[simp] theorem flowLower_internal (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    {u w : {x : Hidden G // x ∈ pureAncestors G v}} (e : Edge G)
    (hsrc : e.src = u.1.val) (hdst : e.dst = w.1.val) :
    flowLower G c v (FlowHom.internal e hsrc hdst) = 0 := by rfl

@[simp] theorem flowLower_incoming (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    {w : {x : Hidden G // x ∈ pureAncestors G v}} (e : Edge G)
    (hsrc : ¬ ∃ u ∈ pureAncestors G v, u.val = e.src) (hdst : e.dst = w.1.val) :
    flowLower G c v (FlowHom.incoming e hsrc hdst) = 0 := by rfl

@[simp] theorem flowLower_source (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    {w : {x : Hidden G // x ∈ pureAncestors G v}} (hc : c w.1 < 0) :
    flowLower G c v (FlowHom.source hc) = -c w.1 := by rfl

@[simp] theorem flowLower_sink (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    {w : {x : Hidden G // x ∈ pureAncestors G v}} (hc : 0 < c w.1) :
    flowLower G c v (FlowHom.sink hc) = c w.1 := by rfl

@[simp] theorem flowLower_circ (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G) :
    flowLower G c v FlowHom.circ = 0 := by rfl

/-- Every arc lower bound of `(FF_v^+)` is nonnegative. -/
theorem flowLower_nonneg (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    ⦃a b : FlowNode G v⦄ (e : FlowHom G c v a b) : 0 ≤ flowLower G c v e := by
  cases e with
  | internal | incoming | circ => simp
  | source hc | sink hc => simp; linarith

/-- Upper capacity bounds `m_e ∈ EReal` on the arcs of `(FF_v^+)`. -/
noncomputable def flowUpper (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G) :
    TauCeti.Assignment (FlowHom G c v) EReal
  | _, _, .internal _ _ _ | _, _, .incoming _ _ _ | _, _, .circ => ⊤
  | _, _, .source (w := w) _ => ((-c w.1 : ℝ) : EReal)
  | _, _, .sink (w := w) _ => ((c w.1 : ℝ) : EReal)

@[simp] theorem flowUpper_internal (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    {u w : {x : Hidden G // x ∈ pureAncestors G v}} (e : Edge G)
    (hsrc : e.src = u.1.val) (hdst : e.dst = w.1.val) :
    flowUpper G c v (FlowHom.internal e hsrc hdst) = ⊤ := by rfl

@[simp] theorem flowUpper_incoming (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    {w : {x : Hidden G // x ∈ pureAncestors G v}} (e : Edge G)
    (hsrc : ¬ ∃ u ∈ pureAncestors G v, u.val = e.src) (hdst : e.dst = w.1.val) :
    flowUpper G c v (FlowHom.incoming e hsrc hdst) = ⊤ := by rfl

@[simp] theorem flowUpper_source (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    {w : {x : Hidden G // x ∈ pureAncestors G v}} (hc : c w.1 < 0) :
    flowUpper G c v (FlowHom.source hc) = ((-c w.1 : ℝ) : EReal) := by rfl

@[simp] theorem flowUpper_sink (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    {w : {x : Hidden G // x ∈ pureAncestors G v}} (hc : 0 < c w.1) :
    flowUpper G c v (FlowHom.sink hc) = ((c w.1 : ℝ) : EReal) := by rfl

@[simp] theorem flowUpper_circ (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G) :
    flowUpper G c v FlowHom.circ = ⊤ := by rfl

/-- On every arc of `(FF_v^+)`, the lower bound is at most the upper bound. -/
theorem flowLower_le_flowUpper (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    ⦃a b : FlowNode G v⦄ (e : FlowHom G c v a b) :
    (flowLower G c v e : EReal) ≤ flowUpper G c v e := by cases e <;> simp

/-- Feasibility of a real-valued flow assignment `f` for `(FF_v^+)`: `f` is a
`TauCeti.IsCirculation` satisfying `flowLower ≤ f ≤ flowUpper`. -/
def IsOutFlowFeasible [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    (f : TauCeti.Assignment (FlowHom G c v) ℝ) : Prop :=
  TauCeti.IsCirculation f ∧
    ∀ ⦃a b : FlowNode G v⦄ (e : FlowHom G c v a b),
      flowLower G c v e ≤ f e ∧ (f e : EReal) ≤ flowUpper G c v e

theorem isOutFlowFeasible_def [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    (f : TauCeti.Assignment (FlowHom G c v) ℝ) :
    IsOutFlowFeasible G c v f =
      (TauCeti.IsCirculation f ∧
        ∀ ⦃a b : FlowNode G v⦄ (e : FlowHom G c v a b),
          flowLower G c v e ≤ f e ∧ (f e : EReal) ≤ flowUpper G c v e) := by rfl

theorem isOutFlowFeasible_iff [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    (f : TauCeti.Assignment (FlowHom G c v) ℝ) :
    IsOutFlowFeasible G c v f ↔
      TauCeti.IsCirculation f ∧
        ∀ ⦃a b : FlowNode G v⦄ (e : FlowHom G c v a b),
          flowLower G c v e ≤ f e ∧ (f e : EReal) ≤ flowUpper G c v e := Iff.rfl

theorem IsOutFlowFeasible.isCirculation [Fintype V] {G : FeedForwardDAG V} {c : Hidden G → ℝ}
    {v : Hidden G} {f : TauCeti.Assignment (FlowHom G c v) ℝ}
    (hf : IsOutFlowFeasible G c v f) : TauCeti.IsCirculation f := hf.1

theorem IsOutFlowFeasible.lower_le [Fintype V] {G : FeedForwardDAG V} {c : Hidden G → ℝ}
    {v : Hidden G} {f : TauCeti.Assignment (FlowHom G c v) ℝ}
    (hf : IsOutFlowFeasible G c v f) ⦃a b : FlowNode G v⦄ (e : FlowHom G c v a b) :
    flowLower G c v e ≤ f e := (hf.2 e).1

theorem IsOutFlowFeasible.le_upper [Fintype V] {G : FeedForwardDAG V} {c : Hidden G → ℝ}
    {v : Hidden G} {f : TauCeti.Assignment (FlowHom G c v) ℝ}
    (hf : IsOutFlowFeasible G c v f) ⦃a b : FlowNode G v⦄ (e : FlowHom G c v a b) :
    (f e : EReal) ≤ flowUpper G c v e := (hf.2 e).2

theorem IsOutFlowFeasible.nonneg [Fintype V] {G : FeedForwardDAG V} {c : Hidden G → ℝ}
    {v : Hidden G} {f : TauCeti.Assignment (FlowHom G c v) ℝ}
    (hf : IsOutFlowFeasible G c v f) ⦃a b : FlowNode G v⦄ (e : FlowHom G c v a b) :
    0 ≤ f e := le_trans (flowLower_nonneg G c v e) (hf.lower_le e)

theorem IsOutFlowFeasible.source_eq [Fintype V] {G : FeedForwardDAG V} {c : Hidden G → ℝ}
    {v : Hidden G} {f : TauCeti.Assignment (FlowHom G c v) ℝ}
    (hf : IsOutFlowFeasible G c v f) {w : {x : Hidden G // x ∈ pureAncestors G v}}
    (hc : c w.1 < 0) : f (FlowHom.source hc) = -c w.1 := by
  have hlo : -c w.1 ≤ f (FlowHom.source hc) := by simpa using hf.lower_le (FlowHom.source hc)
  have hhi : f (FlowHom.source hc) ≤ -c w.1 := by
    have h := hf.le_upper (FlowHom.source hc); rw [flowUpper_source] at h
    exact EReal.coe_le_coe_iff.mp h
  exact le_antisymm hhi hlo

theorem IsOutFlowFeasible.sink_eq [Fintype V] {G : FeedForwardDAG V} {c : Hidden G → ℝ}
    {v : Hidden G} {f : TauCeti.Assignment (FlowHom G c v) ℝ}
    (hf : IsOutFlowFeasible G c v f) {w : {x : Hidden G // x ∈ pureAncestors G v}}
    (hc : 0 < c w.1) : f (FlowHom.sink hc) = c w.1 := by
  have hlo : c w.1 ≤ f (FlowHom.sink hc) := by simpa using hf.lower_le (FlowHom.sink hc)
  have hhi : f (FlowHom.sink hc) ≤ c w.1 := by
    have h := hf.le_upper (FlowHom.sink hc); rw [flowUpper_sink] at h
    exact EReal.coe_le_coe_iff.mp h
  exact le_antisymm hhi hlo

/-- Dualized balance vector `-c` on `Hidden G.reverse`. -/
def reverseBalance (G : FeedForwardDAG V) (c : Hidden G → ℝ) : Hidden G.reverse → ℝ :=
  fun u ↦ -c ((reverseHiddenEquiv G).symm u)

theorem reverseBalance_def (G : FeedForwardDAG V) (c : Hidden G → ℝ) :
    reverseBalance G c = fun u ↦ -c ((reverseHiddenEquiv G).symm u) := by rfl

@[simp, grind =]
theorem reverseBalance_apply (G : FeedForwardDAG V) (c : Hidden G → ℝ) (u : Hidden G.reverse) :
    reverseBalance G c u = -c ((reverseHiddenEquiv G).symm u) := by rfl

theorem reverseBalance_reverseHiddenEquiv (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (u : Hidden G) : reverseBalance G c (reverseHiddenEquiv G u) = -c u := by
  simp [reverseBalance_apply]

/-- Feasibility of a real-valued flow assignment `f` for `(FF_w^-)`, defined as `(FF_w^+)` on
`G.reverse` with negated balance `reverseBalance G c`. -/
def IsInFlowFeasible [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ) (w : Hidden G)
    (f : TauCeti.Assignment
      (FlowHom G.reverse (reverseBalance G c) (reverseHiddenEquiv G w)) ℝ) : Prop :=
  IsOutFlowFeasible G.reverse (reverseBalance G c) (reverseHiddenEquiv G w) f

theorem isInFlowFeasible_def [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ) (w : Hidden G)
    (f : TauCeti.Assignment
      (FlowHom G.reverse (reverseBalance G c) (reverseHiddenEquiv G w)) ℝ) :
    IsInFlowFeasible G c w f =
      IsOutFlowFeasible G.reverse (reverseBalance G c) (reverseHiddenEquiv G w) f := by rfl

@[simp]
theorem isInFlowFeasible_iff [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ) (w : Hidden G)
    (f : TauCeti.Assignment
      (FlowHom G.reverse (reverseBalance G c) (reverseHiddenEquiv G w)) ℝ) :
    IsInFlowFeasible G c w f ↔
      IsOutFlowFeasible G.reverse (reverseBalance G c) (reverseHiddenEquiv G w) f := Iff.rfl

end InducedFlowNetwork

section PureAncestorsAndDuality

universe u
variable {V : Type u}

private lemma reflTransGen_of_mem_vertices {D : Digraph V} {s t x : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) (hx : x ∈ TauCeti.ArrowWalk.vertices p) :
    ReflTransGen D.Adj s x ∧ ReflTransGen D.Adj x t := by
  induction p with
  | nil =>
    rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hx
    subst hx; exact ⟨ReflTransGen.refl, ReflTransGen.refl⟩
  | @cons _ _ q a ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨h1, h2⟩ := ih hx; exact ⟨h1, h2.tail a.down⟩
    · exact ⟨((Digraph.nonempty_arrowWalk_iff_reflTransGen).mp ⟨q⟩).tail a.down,
        ReflTransGen.refl⟩

private def revWalk {D : Digraph V} {s : V} :
    ∀ {t : V}, TauCeti.ArrowWalk D.reverse.AdjHom s t → TauCeti.ArrowWalk D.AdjHom t s
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil _
  | _, @Quiver.Path.cons _ .(_) _ _ z q e =>
      ((TauCeti.ArrowWalk.nil z).cons ⟨e.down⟩).comp (revWalk q)

private lemma revWalk_vertices {D : Digraph V} {s t : V}
    (p : TauCeti.ArrowWalk D.reverse.AdjHom s t) :
    TauCeti.ArrowWalk.vertices (revWalk p) = (TauCeti.ArrowWalk.vertices p).reverse := by
  induction p with
  | nil => simp [revWalk]
  | @cons _ z q e ih =>
    rw [revWalk, TauCeti.ArrowWalk.vertices_nil_cons_comp, ih, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append]

private def fwdWalk {D : Digraph V} {s : V} :
    ∀ {t : V}, TauCeti.ArrowWalk D.AdjHom s t → TauCeti.ArrowWalk D.reverse.AdjHom t s
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil _
  | _, @Quiver.Path.cons _ .(_) _ _ z q e =>
      ((TauCeti.ArrowWalk.nil z).cons ⟨e.down⟩).comp (fwdWalk q)

private lemma fwdWalk_vertices {D : Digraph V} {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    TauCeti.ArrowWalk.vertices (fwdWalk p) = (TauCeti.ArrowWalk.vertices p).reverse := by
  induction p with
  | nil => simp [fwdWalk]
  | @cons _ z q e ih =>
    rw [fwdWalk, TauCeti.ArrowWalk.vertices_nil_cons_comp, ih, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append]

private lemma vertices_cast_src {D : Digraph V} {s s' t : V} (h : s = s')
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    TauCeti.ArrowWalk.vertices (h ▸ p) = TauCeti.ArrowWalk.vertices p := by
  cases h; rfl

private lemma vertices_cast_dst {D : Digraph V} {s t t' : V} (h : t = t')
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    TauCeti.ArrowWalk.vertices (h ▸ p) = TauCeti.ArrowWalk.vertices p := by
  cases h; rfl

/-- Every out-neighbor of a node `u ∈ pureAncestors G v` with `u ≠ v` lies in
`pureAncestors G v`. -/
theorem pureAncestors_forwardClosed [Finite V] (G : FeedForwardDAG V) {v u : Hidden G}
    (hu : u ∈ pureAncestors G v) (hne : u ≠ v) {w : V} (hadj : G.graph.Adj u.val w) :
    ∃ w' ∈ pureAncestors G v, w'.val = w := by
  have hu' := mem_pureAncestors_iff.mp hu
  have hwi : w ∉ G.inputs := fun hmem ↦ G.not_adj_inputs hmem hadj
  have hwo : w ∉ G.outputs := by
    intro hmem
    let p : TauCeti.ArrowWalk G.graph.AdjHom u.val w := (TauCeti.ArrowWalk.nil u.val).cons ⟨hadj⟩
    have hvmem : v.val ∈ TauCeti.ArrowWalk.vertices p := hu'.2 w hmem p
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil, List.concat_eq_append,
      List.mem_append, List.mem_singleton, List.mem_singleton] at hvmem
    rcases hvmem with hvu | hvw
    · exact hne (Hidden.ext hvu.symm)
    · exact v.notMem_outputs (hvw ▸ hmem)
  refine ⟨⟨w, hwi, hwo⟩, mem_pureAncestors_iff.mpr ⟨?_, ?_⟩, rfl⟩
  · obtain ⟨t, ht, ⟨q⟩⟩ := G.exists_walk_to_outputs w hwi hwo
    have hvmem := hu'.2 t ht (((TauCeti.ArrowWalk.nil u.val).cons ⟨hadj⟩).comp q)
    rw [TauCeti.ArrowWalk.vertices_nil_cons_comp, List.mem_cons] at hvmem
    rcases hvmem with hvu | hvq
    · exact (hne (Hidden.ext hvu.symm)).elim
    · exact (reflTransGen_of_mem_vertices q hvq).1
  · intro t ht r
    have hvmem := hu'.2 t ht (((TauCeti.ArrowWalk.nil u.val).cons ⟨hadj⟩).comp r)
    rw [TauCeti.ArrowWalk.vertices_nil_cons_comp, List.mem_cons] at hvmem
    rcases hvmem with hvu | hvr
    · exact (hne (Hidden.ext hvu.symm)).elim
    · exact hvr

/-- In any finite `FeedForwardDAG`, `pureAncestors G v` is forward-stable at `v`. -/
theorem isForwardStable_pureAncestors [Finite V] (G : FeedForwardDAG V) (v : Hidden G) :
    IsForwardStable G v (pureAncestors G v) :=
  (isForwardStable_def G v (pureAncestors G v)).mpr
    ⟨Subset.rfl, fun _ hu hne _ hadj ↦ pureAncestors_forwardClosed G hu hne hadj⟩

/-- Every out-bottleneck `v ∈ outBottlenecks G` has a unique outgoing edge in `G`. -/
theorem outBottleneck_unique_edge [Fintype V] (G : FeedForwardDAG V) {v : Hidden G}
    (hv : v ∈ outBottlenecks G) :
    ∃! e : Edge G, e.src = v.val := by
  have hdeg : G.graph.outDegree v.val = 1 := mem_outBottlenecks_iff.mp hv
  rw [Digraph.outDegree_def, Set.ncard_eq_one] at hdeg
  obtain ⟨w, hw⟩ := hdeg
  have hadj : G.graph.Adj v.val w := by
    rw [← Digraph.mem_outNeighborSet_iff, hw]; exact Set.mem_singleton w
  refine ⟨⟨v.val, w, hadj⟩, rfl, fun e he ↦ Edge.ext he ?_⟩
  have hmem : e.dst ∈ G.graph.outNeighborSet v.val :=
    Digraph.mem_outNeighborSet_iff.mpr (he ▸ e.adj)
  rwa [hw, Set.mem_singleton_iff] at hmem

/-- No edge starting at `v` can end at a vertex in `pureAncestors G v`. -/
theorem not_mem_pureAncestors_of_src_eq (G : FeedForwardDAG V) {v : Hidden G} {e : Edge G}
    (hsrc : e.src = v.val) : ¬ ∃ w ∈ pureAncestors G v, w.val = e.dst := by
  rintro ⟨w, hw, hwdst⟩
  exact G.acyclic v.val (TransGen.head' (hsrc ▸ e.adj) (hwdst ▸ (mem_pureAncestors_iff.mp hw).1))

/-- Reversal duality between `pureAncestors` of `G.reverse` and `pureDescendants` of `G`. -/
theorem mem_pureAncestors_reverse_iff (G : FeedForwardDAG V) (v : Hidden G)
    (u : Hidden G.reverse) :
    u ∈ pureAncestors G.reverse (reverseHiddenEquiv G v) ↔
      (reverseHiddenEquiv G).symm u ∈ pureDescendants G v := by
  rw [mem_pureAncestors_iff, mem_pureDescendants_iff, FeedForwardDAG.reverse_graph,
    FeedForwardDAG.reverse_outputs, reverseHiddenEquiv_apply_val,
    reverseHiddenEquiv_symm_apply_val, Digraph.reflTransGen_reverse_iff]
  refine and_congr_right fun _ ↦ ⟨fun h s hs p ↦ ?_, fun h t ht p ↦ ?_⟩
  · have hmem : v.val ∈ TauCeti.ArrowWalk.vertices (fwdWalk p) := h s hs (fwdWalk p)
    rwa [fwdWalk_vertices, List.mem_reverse] at hmem
  · have hmem : v.val ∈ TauCeti.ArrowWalk.vertices (revWalk p) := h t ht (revWalk p)
    rwa [revWalk_vertices, List.mem_reverse] at hmem

/-- Reversal duality between `pureDescendants` of `G.reverse` and `pureAncestors` of `G`. -/
theorem mem_pureDescendants_reverse_iff (G : FeedForwardDAG V) (v : Hidden G)
    (u : Hidden G.reverse) :
    u ∈ pureDescendants G.reverse (reverseHiddenEquiv G v) ↔
      (reverseHiddenEquiv G).symm u ∈ pureAncestors G v := by
  rw [mem_pureDescendants_iff, mem_pureAncestors_iff, FeedForwardDAG.reverse_graph,
    FeedForwardDAG.reverse_inputs, reverseHiddenEquiv_apply_val,
    reverseHiddenEquiv_symm_apply_val, Digraph.reflTransGen_reverse_iff]
  refine and_congr_right fun _ ↦ ⟨fun h t ht p ↦ ?_, fun h s hs p ↦ ?_⟩
  · have hmem : v.val ∈ TauCeti.ArrowWalk.vertices (fwdWalk p) := h t ht (fwdWalk p)
    rwa [fwdWalk_vertices, List.mem_reverse] at hmem
  · have hmem : v.val ∈ TauCeti.ArrowWalk.vertices (revWalk p) := h s hs (revWalk p)
    rwa [revWalk_vertices, List.mem_reverse] at hmem

/-- Every in-neighbor of a node `u ∈ pureDescendants G v` with `u ≠ v` lies in
`pureDescendants G v`. -/
theorem pureDescendants_backwardClosed [Finite V] (G : FeedForwardDAG V) {v u : Hidden G}
    (hu : u ∈ pureDescendants G v) (hne : u ≠ v) {w : V} (hadj : G.graph.Adj w u.val) :
    ∃ w' ∈ pureDescendants G v, w'.val = w := by
  have hu' : reverseHiddenEquiv G u ∈ pureAncestors G.reverse (reverseHiddenEquiv G v) := by
    rw [mem_pureAncestors_reverse_iff]; simpa using hu
  have hne' : reverseHiddenEquiv G u ≠ reverseHiddenEquiv G v :=
    fun h ↦ hne ((reverseHiddenEquiv G).injective h)
  have hadj' : G.reverse.graph.Adj (reverseHiddenEquiv G u).val w := by
    simpa [Digraph.reverse_adj] using hadj
  obtain ⟨w', hw', hval⟩ := pureAncestors_forwardClosed G.reverse hu' hne' hadj'
  rw [mem_pureAncestors_reverse_iff] at hw'
  exact ⟨(reverseHiddenEquiv G).symm w', hw', by simpa using hval⟩

/-- In any finite `FeedForwardDAG`, `pureDescendants G v` is backward-stable at `v`. -/
theorem isBackwardStable_pureDescendants [Finite V] (G : FeedForwardDAG V) (v : Hidden G) :
    IsBackwardStable G v (pureDescendants G v) :=
  (isBackwardStable_def G v (pureDescendants G v)).mpr
    ⟨Subset.rfl, fun _ hu hne _ hadj ↦ pureDescendants_backwardClosed G hu hne hadj⟩

/-- Every in-bottleneck `w ∈ inBottlenecks G` has a unique incoming edge in `G`. -/
theorem inBottleneck_unique_edge [Fintype V] (G : FeedForwardDAG V) {w : Hidden G}
    (hw : w ∈ inBottlenecks G) : ∃! e : Edge G, e.dst = w.val := by
  have hw' := mem_outBottlenecks_reverse_iff.mpr hw
  obtain ⟨e', he', huniq⟩ := outBottleneck_unique_edge G.reverse hw'
  refine ⟨(reverseEdgeEquiv G).symm e', by simpa using he', fun e he ↦ ?_⟩
  exact (Equiv.eq_symm_apply (reverseEdgeEquiv G)).mpr
    (huniq (reverseEdgeEquiv G e) (by simpa using he))

/-- No edge ending at `w` can start at a vertex in `pureDescendants G w`. -/
theorem not_mem_pureDescendants_of_dst_eq (G : FeedForwardDAG V) {w : Hidden G} {e : Edge G}
    (hdst : e.dst = w.val) : ¬ ∃ u ∈ pureDescendants G w, u.val = e.src := by
  rintro ⟨u, hu, husrc⟩
  exact G.acyclic w.val
    (TransGen.tail' (husrc ▸ (mem_pureDescendants_iff.mp hu).1) (hdst ▸ e.adj))

/-- Reversal duality between `IsForwardStable` in `G.reverse` and `IsBackwardStable` in `G`. -/
theorem isForwardStable_reverse_iff (G : FeedForwardDAG V) (v : Hidden G)
    (T : Set (Hidden G.reverse)) :
    IsForwardStable G.reverse (reverseHiddenEquiv G v) T ↔
      IsBackwardStable G v ((reverseHiddenEquiv G).symm '' T) := by
  rw [isForwardStable_def, isBackwardStable_def]
  refine and_congr ?_ ?_
  · constructor
    · rintro hsub _ ⟨u', hu', rfl⟩; exact (mem_pureAncestors_reverse_iff G v u').mp (hsub hu')
    · intro hsub u' hu'; rw [mem_pureAncestors_reverse_iff]; exact hsub ⟨u', hu', rfl⟩
  · constructor
    · rintro h _ ⟨u', hu', rfl⟩ hne w hadj
      have hne' : u' ≠ reverseHiddenEquiv G v := fun hEq ↦ hne (by rw [hEq]; simp)
      obtain ⟨w', hw', hval⟩ := h u' hu' hne' w (by simpa [Digraph.reverse_adj] using hadj)
      exact ⟨(reverseHiddenEquiv G).symm w', ⟨w', hw', rfl⟩, by simpa using hval⟩
    · intro h u' hu' hne w hadj'
      have hne' : (reverseHiddenEquiv G).symm u' ≠ v :=
        fun hEq ↦ hne ((Equiv.symm_apply_eq (reverseHiddenEquiv G)).mp hEq)
      obtain ⟨_, ⟨w'', hw'', rfl⟩, hval⟩ :=
        h _ ⟨u', hu', rfl⟩ hne' w (by simpa [Digraph.reverse_adj] using hadj')
      exact ⟨w'', hw'', by simpa using hval⟩

/-- Reversal duality between `IsBackwardStable` in `G.reverse` and `IsForwardStable` in `G`. -/
theorem isBackwardStable_reverse_iff (G : FeedForwardDAG V) (v : Hidden G)
    (T : Set (Hidden G.reverse)) :
    IsBackwardStable G.reverse (reverseHiddenEquiv G v) T ↔
      IsForwardStable G v ((reverseHiddenEquiv G).symm '' T) := by
  rw [isBackwardStable_def, isForwardStable_def]
  refine and_congr ?_ ?_
  · constructor
    · rintro hsub _ ⟨u', hu', rfl⟩; exact (mem_pureDescendants_reverse_iff G v u').mp (hsub hu')
    · intro hsub u' hu'; rw [mem_pureDescendants_reverse_iff]; exact hsub ⟨u', hu', rfl⟩
  · constructor
    · rintro h _ ⟨u', hu', rfl⟩ hne w hadj
      have hne' : u' ≠ reverseHiddenEquiv G v := fun hEq ↦ hne (by rw [hEq]; simp)
      obtain ⟨w', hw', hval⟩ := h u' hu' hne' w (by simpa [Digraph.reverse_adj] using hadj)
      exact ⟨(reverseHiddenEquiv G).symm w', ⟨w', hw', rfl⟩, by simpa using hval⟩
    · intro h u' hu' hne w hadj'
      have hne' : (reverseHiddenEquiv G).symm u' ≠ v :=
        fun hEq ↦ hne ((Equiv.symm_apply_eq (reverseHiddenEquiv G)).mp hEq)
      obtain ⟨_, ⟨w'', hw'', rfl⟩, hval⟩ :=
        h _ ⟨u', hu', rfl⟩ hne' w (by simpa [Digraph.reverse_adj] using hadj')
      exact ⟨w'', hw'', by simpa using hval⟩

/-- For any edge `e = (u, w)` between hidden neurons `u` and `w`, `pureAncestors G u` and
`pureDescendants G w` are disjoint. -/
theorem disjoint_pureAncestors_pureDescendants (G : FeedForwardDAG V) (e : Edge G)
    (u w : Hidden G) (hsrc : e.src = u.val) (hdst : e.dst = w.val) :
    Disjoint (pureAncestors G u) (pureDescendants G w) := by
  refine Set.disjoint_left.mpr fun z hzu hzw ↦ G.acyclic u.val ?_
  exact TransGen.head' (hsrc ▸ hdst ▸ e.adj)
    ((mem_pureDescendants_iff.mp hzw).1.trans (mem_pureAncestors_iff.mp hzu).1)

/-- Reversing the DAG and negating `c` preserves column-cone membership after deleting an edge. -/
theorem mem_columnCone_deleteCol_reverse_iff [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) (e : Edge G) :
    c ∈ Matrix.columnCone (Matrix.deleteCol (reducedIncidenceMatrix G) e) ↔
      reverseBalance G c ∈
        Matrix.columnCone (Matrix.deleteCol (reducedIncidenceMatrix G.reverse)
          (reverseEdgeEquiv G e)) := by
  rw [Matrix.mem_columnCone_deleteCol_iff, Matrix.mem_columnCone_deleteCol_iff]
  constructor
  · rintro ⟨x, hx_nonneg, hx_zero, hx_mul⟩
    refine ⟨fun e' ↦ x ((reverseEdgeEquiv G).symm e'), fun _ ↦ hx_nonneg _,
      by simpa using hx_zero, ?_⟩
    ext v'
    let v := (reverseHiddenEquiv G).symm v'
    have hv : reverseHiddenEquiv G v = v' := (reverseHiddenEquiv G).apply_symm_apply v'
    have hsum : (reducedIncidenceMatrix G.reverse *ᵥ fun e' ↦ x ((reverseEdgeEquiv G).symm e'))
        v' = -(reducedIncidenceMatrix G *ᵥ x) v := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp (reverseEdgeEquiv G), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
      rw [← hv, Equiv.symm_apply_apply, reducedIncidenceMatrix_reverse_apply, neg_mul]
    rw [hsum, hx_mul]; rfl
  · rintro ⟨x', hx'_nonneg, hx'_zero, hx'_mul⟩
    refine ⟨fun e₀ ↦ x' (reverseEdgeEquiv G e₀), fun _ ↦ hx'_nonneg _, hx'_zero, ?_⟩
    ext v
    have hsum : (reducedIncidenceMatrix G *ᵥ fun e₀ ↦ x' (reverseEdgeEquiv G e₀)) v =
        -(reducedIncidenceMatrix G.reverse *ᵥ x') (reverseHiddenEquiv G v) := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp (reverseEdgeEquiv G)
        (fun e' ↦ reducedIncidenceMatrix G.reverse (reverseHiddenEquiv G v) e' * x' e'),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
      rw [reducedIncidenceMatrix_reverse_apply]; ring
    rw [hsum, hx'_mul, reverseBalance_reverseHiddenEquiv, neg_neg]

/-- Connectedness of the invariant set is invariant under DAG reversal and balance negation. -/
theorem isConnected_invariantSet_reverse_iff [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) :
    IsConnected (invariantSet G c) ↔
      IsConnected (invariantSet G.reverse (reverseBalance G c)) := by
  rw [isConnected_invariantSet_iff_forall_mem_columnCone_deleteCol,
    isConnected_invariantSet_iff_forall_mem_columnCone_deleteCol]
  constructor
  · intro h e'
    have he := (mem_columnCone_deleteCol_reverse_iff G c ((reverseEdgeEquiv G).symm e')).mp
      (h ((reverseEdgeEquiv G).symm e'))
    rwa [(reverseEdgeEquiv G).apply_symm_apply] at he
  · intro h e
    exact (mem_columnCone_deleteCol_reverse_iff G c e).mpr (h (reverseEdgeEquiv G e))

end PureAncestorsAndDuality

section FlowConnectedness

universe u
variable {V : Type u}

private lemma mulVec_sub_eq_excessAt_pure [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) {v : Hidden G}
    {e_star : Edge G} (he_uniq : ∀ e : Edge G, e.src = v.val → e = e_star)
    (f : TauCeti.Assignment (FlowHom G c v) ℝ) (x : Edge G → ℝ) (hx_star : x e_star = 0)
    (hf_source : ∀ (w : {x : Hidden G // x ∈ pureAncestors G v}) (hc : c w.1 < 0),
      f (.source hc) = -c w.1)
    (hf_sink : ∀ (w : {x : Hidden G // x ∈ pureAncestors G v}) (hc : 0 < c w.1),
      f (.sink hc) = c w.1)
    (hx_int : ∀ (u w : {x : Hidden G // x ∈ pureAncestors G v}) (e : Edge G)
      (hs : e.src = u.1.val) (hd : e.dst = w.1.val), x e = f (.internal e hs hd))
    (hx_inc : ∀ (w : {x : Hidden G // x ∈ pureAncestors G v}) (e : Edge G)
      (hs : ¬ ∃ u ∈ pureAncestors G v, u.val = e.src) (hd : e.dst = w.1.val),
      x e = f (.incoming e hs hd))
    (w : {x : Hidden G // x ∈ pureAncestors G v}) :
    (reducedIncidenceMatrix G *ᵥ x) w.1 - c w.1 = TauCeti.excessAt f (.pure w) := by
  classical
  have hin_eq : (∑ y : FlowNode G v, ∑ e : FlowHom G c v y (.pure w), f e) =
      (∑ e : Edge G, if e.dst = w.1.val then x e else 0) +
        (if c w.1 < 0 then -c w.1 else 0) := by
    rw [sum_flowNode]
    have hsnk : (∑ e : FlowHom G c v .snk (.pure w), f e) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by cases e
    rw [hsnk, add_zero]
    simp only [sum_flowHom_pure_pure, sum_flowHom_src_pure]
    rw [Finset.sum_comm, ← add_assoc]
    congr 1
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hdw : e.dst = w.1.val
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hdw).elim]
        by_cases hsrc : ∃ u ∈ pureAncestors G v, u.val = e.src
        · obtain ⟨u₀, hu₀, hu₀_eq⟩ := hsrc
          rw [Fintype.sum_eq_single (⟨u₀, hu₀⟩ : {x : Hidden G // x ∈ pureAncestors G v})
            (fun u' hu' ↦ dite_eq_right_of_eq_false
              (eq_false fun h ↦ hu' (Subtype.ext (Hidden.ext (h.1.symm.trans hu₀_eq.symm))))),
            dite_eq_left_of_eq_true (eq_true ⟨hu₀_eq.symm, hdw⟩),
            dite_eq_right_of_eq_false (eq_false fun h ↦ h.1 ⟨u₀, hu₀, hu₀_eq⟩), add_zero]
          exact (hx_int ⟨u₀, hu₀⟩ w e hu₀_eq.symm hdw).symm
        · rw [Finset.sum_eq_zero (fun u _ ↦ dite_eq_right_of_eq_false
              (eq_false fun h ↦ hsrc ⟨u.1, u.2, h.1.symm⟩)), zero_add,
            dite_eq_left_of_eq_true (eq_true ⟨hsrc, hdw⟩)]
          exact (hx_inc w e hsrc hdw).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ (hdw h).elim,
          dite_eq_right_of_eq_false (eq_false fun h ↦ hdw h.2), add_zero]
        exact Finset.sum_eq_zero fun _ _ ↦ dite_eq_right_of_eq_false (eq_false fun h ↦ hdw h.2)
    · by_cases hc : c w.1 < 0 <;> simp [hc, hf_source]
  have hout_eq : (∑ y : FlowNode G v, ∑ e : FlowHom G c v (.pure w) y, f e) =
      (∑ e : Edge G, if e.src = w.1.val then x e else 0) +
        (if 0 < c w.1 then c w.1 else 0) := by
    rw [sum_flowNode]
    have hsrc_zero : (∑ e : FlowHom G c v (.pure w) .src, f e) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by cases e
    simp only [hsrc_zero, add_zero, sum_flowHom_pure_pure, sum_flowHom_pure_snk]
    rw [Finset.sum_comm]
    congr 1
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hsw : e.src = w.1.val
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hsw).elim]
        by_cases hdst : ∃ z ∈ pureAncestors G v, z.val = e.dst
        · obtain ⟨z₀, hz₀, hz₀_eq⟩ := hdst
          rw [Fintype.sum_eq_single (⟨z₀, hz₀⟩ : {x : Hidden G // x ∈ pureAncestors G v})
            (fun z' hz' ↦ dite_eq_right_of_eq_false
              (eq_false fun h ↦ hz' (Subtype.ext (Hidden.ext (h.2.symm.trans hz₀_eq.symm))))),
            dite_eq_left_of_eq_true (eq_true ⟨hsw, hz₀_eq.symm⟩)]
          exact (hx_int w ⟨z₀, hz₀⟩ e hsw hz₀_eq.symm).symm
        · have hwv : w.1 = v := by
            by_contra hne
            exact hdst (pureAncestors_forwardClosed G w.2 hne (hsw ▸ e.adj))
          rw [Finset.sum_eq_zero (fun z _ ↦ dite_eq_right_of_eq_false
              (eq_false fun h ↦ hdst ⟨z.1, z.2, h.2.symm⟩)),
            he_uniq e (hsw.trans (congrArg Hidden.val hwv)), hx_star]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hsw h).elim]
        exact Finset.sum_eq_zero fun _ _ ↦ dite_eq_right_of_eq_false (eq_false fun h ↦ hsw h.1)
    · by_cases hc : 0 < c w.1 <;> simp [hc, hf_sink]
  have hmul : (reducedIncidenceMatrix G *ᵥ x) w.1 =
      (∑ e : Edge G, if e.dst = w.1.val then x e else 0) -
        (∑ e : Edge G, if e.src = w.1.val then x e else 0) := by
    simp only [Matrix.mulVec, dotProduct, reducedIncidenceMatrix_apply, sub_mul, one_mul,
      zero_mul, ite_mul, Finset.sum_sub_distrib, eq_comm]
  have hcw : (if c w.1 < 0 then -c w.1 else 0) - (if 0 < c w.1 then c w.1 else 0) = -c w.1 := by
    split_ifs <;> linarith
  rw [TauCeti.excessAt_def, hin_eq, hout_eq, hmul]
  linarith

/-- Forward direction of Lemma 1 (`lem:flow_connected`) for out-bottlenecks: if `invariantSet G c`
is connected, then `(FF_v^+)` admits a feasible circulation for every `v ∈ outBottlenecks G`. -/
theorem exists_isOutFlowFeasible_of_isConnected [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (hconn : IsConnected (invariantSet G c)) {v : Hidden G} (hv : v ∈ outBottlenecks G) :
    ∃ f, IsOutFlowFeasible G c v f := by
  classical
  have hcone := (isConnected_invariantSet_iff_forall_mem_columnCone_deleteCol G c).mp hconn
  obtain ⟨e_star, _, he_uniq⟩ := outBottleneck_unique_edge G hv
  obtain ⟨x_star, hx_nonneg, hx_zero, hx_mul⟩ :=
    Matrix.mem_columnCone_deleteCol_iff.mp (hcone e_star)
  let f : TauCeti.Assignment (FlowHom G c v) ℝ := fun _ _ e ↦
    match e with
    | .internal e' _ _ | .incoming e' _ _ => x_star e'
    | .source (w := w) _ => -c w.1
    | .sink (w := w) _ => c w.1
    | .circ => ∑ w : {w : Hidden G // w ∈ pureAncestors G v}, if 0 < c w.1 then c w.1 else 0
  refine ⟨f, ?_, ?_⟩
  · have h_pure : ∀ w : {x : Hidden G // x ∈ pureAncestors G v},
        TauCeti.excessAt f (.pure w) = 0 := fun w ↦ by
      rw [← mulVec_sub_eq_excessAt_pure G c he_uniq f x_star hx_zero
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) w,
        hx_mul, sub_self]
    have h_snk : TauCeti.excessAt f .snk = 0 := by
      rw [TauCeti.excessAt_def, sum_flowNode, sum_flowNode]
      have h1 : (∑ e : FlowHom G c v .src .snk, f e) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ by cases e
      have h2 : (∑ e : FlowHom G c v .snk .snk, f e) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ by cases e
      have h3 : (∑ z : {x : Hidden G // x ∈ pureAncestors G v},
          ∑ e : FlowHom G c v .snk (.pure z), f e) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by cases e
      simp only [h1, h2, h3, add_zero, zero_add, sum_flowHom_snk_src]
      have hsum_sink : (∑ w : {x : Hidden G // x ∈ pureAncestors G v},
          ∑ e : FlowHom G c v (.pure w) .snk, f e) =
          ∑ w : {x : Hidden G // x ∈ pureAncestors G v}, if 0 < c w.1 then c w.1 else 0 := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [sum_flowHom_pure_snk]
        by_cases hc : 0 < c w.1 <;> simp [f, hc]
      rw [hsum_sink, sub_self]
    have h_src : TauCeti.excessAt f .src = 0 := by
      have htot := TauCeti.sum_excessAt f
      rw [sum_flowNode] at htot
      simp only [h_pure, Finset.sum_const_zero, zero_add, h_snk, add_zero] at htot
      exact htot
    exact (TauCeti.isCirculation_iff f).mpr fun x ↦ by
      cases x with
      | pure w => exact h_pure w
      | src => exact h_src
      | snk => exact h_snk
  · intro a b e
    cases e with
    | internal e' _ _ =>
      simp only [f, flowLower_internal, flowUpper_internal, le_top, and_true]; exact hx_nonneg e'
    | incoming e' _ _ =>
      simp only [f, flowLower_incoming, flowUpper_incoming, le_top, and_true]; exact hx_nonneg e'
    | source | sink => simp [f]
    | circ =>
      simp only [f, flowLower_circ, flowUpper_circ, le_top, and_true]
      exact Finset.sum_nonneg fun w _ ↦ by split_ifs with hc <;> [exact hc.le; exact le_rfl]

/-- Forward direction of Lemma 1 (`lem:flow_connected`) for in-bottlenecks: if `invariantSet G c`
is connected, then `(FF_w^-)` admits a feasible circulation for every `w ∈ inBottlenecks G`. -/
theorem exists_isInFlowFeasible_of_isConnected [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (hconn : IsConnected (invariantSet G c)) {w : Hidden G} (hw : w ∈ inBottlenecks G) :
    ∃ f, IsInFlowFeasible G c w f := by
  have hconn' := (isConnected_invariantSet_reverse_iff G c).mp hconn
  have hw' := mem_outBottlenecks_reverse_iff.mpr hw
  obtain ⟨f, hf⟩ :=
    exists_isOutFlowFeasible_of_isConnected G.reverse (reverseBalance G c) hconn' hw'
  exact ⟨f, (isInFlowFeasible_iff G c w f).mpr hf⟩

private def liftWalk {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {s : V} :
    ∀ {t : V}, TauCeti.ArrowWalk D₁.AdjHom s t → TauCeti.ArrowWalk D₂.AdjHom s t
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil s
  | _, @Quiver.Path.cons _ .(_) _ _ _ q e =>
      TauCeti.ArrowWalk.cons (liftWalk hle q) ⟨hle e.down⟩

private lemma arrows_liftWalk {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {s t : V}
    (p : TauCeti.ArrowWalk D₁.AdjHom s t) :
    ∀ a ∈ TauCeti.ArrowWalk.arrows (liftWalk hle p), D₁.Adj a.1 a.2.1 := by
  induction p with
  | nil => simp [liftWalk, TauCeti.ArrowWalk.arrows_nil]
  | @cons _ _ q e ih =>
    intro a ha
    rw [liftWalk, TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact ih a ha
    · exact e.down

private def revWalkDAG (G : FeedForwardDAG V) {s : V} :
    ∀ {t : V}, TauCeti.ArrowWalk G.reverse.graph.AdjHom s t → TauCeti.ArrowWalk G.graph.AdjHom t s
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil _
  | _, @Quiver.Path.cons _ .(_) _ _ z q e =>
      ((TauCeti.ArrowWalk.nil z).cons ⟨by
        have h := e.down
        rw [FeedForwardDAG.reverse_graph, Digraph.reverse_adj] at h
        exact h⟩).comp (revWalkDAG G q)

private lemma revWalkDAG_vertices (G : FeedForwardDAG V) {s t : V}
    (p : TauCeti.ArrowWalk G.reverse.graph.AdjHom s t) :
    TauCeti.ArrowWalk.vertices (revWalkDAG G p) = (TauCeti.ArrowWalk.vertices p).reverse := by
  induction p with
  | nil => simp [revWalkDAG]
  | @cons _ z q e ih =>
    rw [revWalkDAG, TauCeti.ArrowWalk.vertices_nil_cons_comp, ih, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append]

private lemma exists_walk_from_inputs_deleteEdge [Fintype V] (G : FeedForwardDAG V)
    (e_star : Edge G)
    (hdst : ∀ h1 h2, (⟨e_star.dst, h1, h2⟩ : Hidden G) ∉ inBottlenecks G)
    (z : Hidden G) :
    ∃ s ∈ G.inputs, ∃ p : TauCeti.ArrowWalk G.graph.AdjHom s z.val,
      ∀ a ∈ TauCeti.ArrowWalk.arrows p, (⟨a.1, a.2.1, a.2.2.down⟩ : Edge G) ≠ e_star := by
  let D' := deleteEdgeDigraph G e_star
  have hwf : WellFounded (fun u v : V ↦ TransGen D'.Adj u v) :=
    have : IsTrans V (TransGen D'.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
    have : Std.Irrefl (TransGen D'.Adj) := ⟨deleteEdgeDigraph_isAcyclic G e_star⟩
    Finite.wellFounded_of_trans_of_irrefl _
  have hwalk : ∀ v : V, v ∉ G.inputs → v ∉ G.outputs →
      ∃ s ∈ G.inputs, Nonempty (TauCeti.ArrowWalk D'.AdjHom s v) := by
    intro v
    refine hwf.induction (C := fun v ↦
      v ∉ G.inputs → v ∉ G.outputs →
        ∃ s ∈ G.inputs, Nonempty (TauCeti.ArrowWalk D'.AdjHom s v)) v ?_
    intro y ih hyi hyo
    have hpred : ∃ x : V, D'.Adj x y := by
      by_cases hye : y = e_star.dst
      · subst hye; by_contra hnone; push Not at hnone
        have hinSet : G.graph.inNeighborSet e_star.dst = {e_star.src} := by
          ext x; rw [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
          constructor
          · intro hxe; by_contra hne
            exact hnone x ((deleteEdgeDigraph_adj G e_star x e_star.dst).mpr
              ⟨hxe, fun heq ↦ hne (congrArg Prod.fst heq)⟩)
          · rintro rfl; exact e_star.adj
        exact hdst hyi hyo (mem_inBottlenecks_iff.mpr (by
          rw [Digraph.inDegree_def, hinSet, Set.ncard_singleton]))
      · obtain ⟨x, hxy⟩ := G.exists_in_of_mem_hidden y hyi hyo
        exact ⟨x, (deleteEdgeDigraph_adj G e_star x y).mpr
          ⟨hxy, fun heq ↦ hye (congrArg Prod.snd heq)⟩⟩
    obtain ⟨x, hx⟩ := hpred
    have hx_orig := (deleteEdgeDigraph_adj G e_star x y).mp hx
    by_cases hxi : x ∈ G.inputs
    · exact ⟨x, hxi, ⟨(TauCeti.ArrowWalk.nil x).cons ⟨hx⟩⟩⟩
    · have hxo : x ∉ G.outputs := fun hmem ↦ G.not_adj_outputs hmem hx_orig.1
      obtain ⟨s, hsi, ⟨q⟩⟩ := ih x (.single hx) hxi hxo
      exact ⟨s, hsi, ⟨q.cons ⟨hx⟩⟩⟩
  obtain ⟨s, hs, ⟨p⟩⟩ := hwalk z.val z.notMem_inputs z.notMem_outputs
  refine ⟨s, hs, liftWalk (deleteEdgeDigraph_le G e_star) p, fun a ha heq ↦ ?_⟩
  have hadj := (deleteEdgeDigraph_adj G e_star a.1 a.2.1).mp
    (arrows_liftWalk (deleteEdgeDigraph_le G e_star) p a ha)
  exact hadj.2 (Prod.ext (congrArg Edge.src heq) (congrArg Edge.dst heq))

private lemma pureAncestors_mem_of_walk_avoiding [Fintype V] (G : FeedForwardDAG V)
    {u : Hidden G} (hu : u ∈ outBottlenecks G) {e_star : Edge G} (he : e_star.src = u.val)
    {x y : V} (p : TauCeti.ArrowWalk G.graph.AdjHom x y)
    (hp : ∀ a ∈ TauCeti.ArrowWalk.arrows p, (⟨a.1, a.2.1, a.2.2.down⟩ : Edge G) ≠ e_star)
    (hx : ∃ x' ∈ pureAncestors G u, x'.val = x) :
    ∃ y' ∈ pureAncestors G u, y'.val = y := by
  induction p with
  | nil => exact hx
  | @cons m n q a ih =>
    rw [TauCeti.ArrowWalk.arrows_cons] at hp
    obtain ⟨m', hm', hm'_val⟩ := ih fun b hb ↦ hp b (List.mem_append_left _ hb)
    have hne : m' ≠ u := by
      intro hmu
      have he' : (⟨m, n, a.down⟩ : Edge G).src = u.val :=
        hm'_val.symm.trans (congrArg Hidden.val hmu)
      obtain ⟨_, _, h0⟩ := outBottleneck_unique_edge G hu
      exact hp ⟨m, n, a⟩ (List.mem_append_right _ (List.mem_singleton_self _))
        ((h0 _ he').trans (h0 _ he).symm)
    exact pureAncestors_forwardClosed G hm' hne (hm'_val ▸ a.down)

private lemma pureDescendants_mem_of_walk_avoiding [Fintype V] (G : FeedForwardDAG V)
    {w : Hidden G} (hw : w ∈ inBottlenecks G) {e_star : Edge G} (he : e_star.dst = w.val)
    {x y : V} (p : TauCeti.ArrowWalk G.graph.AdjHom x y)
    (hp : ∀ a ∈ TauCeti.ArrowWalk.arrows p, (⟨a.1, a.2.1, a.2.2.down⟩ : Edge G) ≠ e_star)
    (hy : ∃ y' ∈ pureDescendants G w, y'.val = y) :
    ∃ x' ∈ pureDescendants G w, x'.val = x := by
  induction p with
  | nil => exact hy
  | @cons m n q a ih =>
    rw [TauCeti.ArrowWalk.arrows_cons] at hp
    obtain ⟨n', hn', hn'_val⟩ := hy
    have hne : n' ≠ w := by
      intro hnw
      have he' : (⟨m, n, a.down⟩ : Edge G).dst = w.val :=
        hn'_val.symm.trans (congrArg Hidden.val hnw)
      obtain ⟨_, _, h0⟩ := inBottleneck_unique_edge G hw
      exact hp ⟨m, n, a⟩ (List.mem_append_right _ (List.mem_singleton_self _))
        ((h0 _ he').trans (h0 _ he).symm)
    exact ih (fun b hb ↦ hp b (List.mem_append_left _ hb))
      (pureDescendants_backwardClosed G hn' hne (hn'_val ▸ a.down))

private lemma exists_walk_to_outputs_avoiding_of_not_mem_pureAncestors [Finite V]
    (G : FeedForwardDAG V) {u z : Hidden G} (hz : z ∉ pureAncestors G u) :
    ∃ t ∈ G.outputs, ∃ p : TauCeti.ArrowWalk G.graph.AdjHom z.val t,
      u.val ∉ TauCeti.ArrowWalk.vertices p := by
  rw [mem_pureAncestors_iff, not_and] at hz
  by_cases hreach : ReflTransGen G.graph.Adj z.val u.val
  · have hnot := hz hreach; push Not at hnot; exact hnot
  · obtain ⟨t, ht, ⟨p⟩⟩ := G.exists_walk_to_outputs z.val z.notMem_inputs z.notMem_outputs
    exact ⟨t, ht, p, fun humem ↦ hreach (reflTransGen_of_mem_vertices p humem).1⟩

private lemma arrows_not_mem_pureAncestors_of_walk_to_end [Fintype V] (G : FeedForwardDAG V)
    {u : Hidden G} (hu : u ∈ outBottlenecks G) {e_star : Edge G} (he : e_star.src = u.val)
    {s : V} {z : Hidden G} (hz : z ∉ pureAncestors G u)
    (p : TauCeti.ArrowWalk G.graph.AdjHom s z.val)
    (hp : ∀ a ∈ TauCeti.ArrowWalk.arrows p, (⟨a.1, a.2.1, a.2.2.down⟩ : Edge G) ≠ e_star) :
    ∀ a ∈ TauCeti.ArrowWalk.arrows p, ¬ ∃ y ∈ pureAncestors G u, y.val = a.2.1 := by
  intro a ha ⟨y, hy, hya⟩
  obtain ⟨_, p₂, hp_eq⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
  have hp₂ : ∀ b ∈ TauCeti.ArrowWalk.arrows p₂,
      (⟨b.1, b.2.1, b.2.2.down⟩ : Edge G) ≠ e_star := fun b hb ↦ hp b (by
    rw [hp_eq, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_comp]
    exact List.mem_append_right _ (List.mem_append_right _ hb))
  obtain ⟨z', hz', hz'_val⟩ := pureAncestors_mem_of_walk_avoiding G hu he p₂ hp₂ ⟨y, hy, hya⟩
  exact hz (Hidden.ext hz'_val.symm ▸ hz')

private lemma arrows_not_mem_pureDescendants_of_walk_from_start [Fintype V] (G : FeedForwardDAG V)
    {w : Hidden G} (hw : w ∈ inBottlenecks G) {e_star : Edge G} (he : e_star.dst = w.val)
    {t : V} {z : Hidden G} (hz : z ∉ pureDescendants G w)
    (p : TauCeti.ArrowWalk G.graph.AdjHom z.val t)
    (hp : ∀ a ∈ TauCeti.ArrowWalk.arrows p, (⟨a.1, a.2.1, a.2.2.down⟩ : Edge G) ≠ e_star) :
    ∀ a ∈ TauCeti.ArrowWalk.arrows p, ¬ ∃ y ∈ pureDescendants G w, y.val = a.1 := by
  intro a ha ⟨y, hy, hya⟩
  obtain ⟨p₁, _, hp_eq⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
  have hp₁ : ∀ b ∈ TauCeti.ArrowWalk.arrows p₁,
      (⟨b.1, b.2.1, b.2.2.down⟩ : Edge G) ≠ e_star := fun b hb ↦ hp b (by
    rw [hp_eq, TauCeti.ArrowWalk.arrows_comp]; exact List.mem_append_left _ hb)
  obtain ⟨z', hz', hz'_val⟩ := pureDescendants_mem_of_walk_avoiding G hw he p₁ hp₁ ⟨y, hy, hya⟩
  exact hz (Hidden.ext hz'_val.symm ▸ hz')

private lemma exists_walk_to_outputs_not_mem_pureAncestors [Finite V]
    (G : FeedForwardDAG V) {u z : Hidden G} (hz : z ∉ pureAncestors G u)
    (e_star : Edge G) (he_src : e_star.src = u.val) :
    ∃ t ∈ G.outputs, ∃ p : TauCeti.ArrowWalk G.graph.AdjHom z.val t,
      (∀ a ∈ TauCeti.ArrowWalk.arrows p, (⟨a.1, a.2.1, a.2.2.down⟩ : Edge G) ≠ e_star) ∧
      (∀ a ∈ TauCeti.ArrowWalk.arrows p, ¬ ∃ w ∈ pureAncestors G u, w.val = a.2.1) := by
  obtain ⟨t, ht, p, hp⟩ := exists_walk_to_outputs_avoiding_of_not_mem_pureAncestors G hz
  refine ⟨t, ht, p, ?_, ?_⟩
  · intro a ha heq
    exact hp ((by rw [← he_src, ← heq] : a.1 = u.val) ▸
      TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows p ha)
  · rintro a ha ⟨w, hw, hwa⟩
    obtain ⟨_, p₂, hp_eq⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
    have hu_p₂ : u.val ∈ TauCeti.ArrowWalk.vertices p₂ :=
      (vertices_cast_src (Eq.symm hwa) p₂).symm ▸
        (mem_pureAncestors_iff.mp hw).2 t ht ((Eq.symm hwa) ▸ p₂)
    have hu_p : u.val ∈ TauCeti.ArrowWalk.vertices p := by
      rw [hp_eq, TauCeti.ArrowWalk.vertices_comp, TauCeti.ArrowWalk.vertices_nil_cons_comp]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hu_p₂)
    exact hp hu_p

private lemma exists_walk_from_inputs_not_mem_pureDescendants [Finite V]
    (G : FeedForwardDAG V) {w z : Hidden G} (hz : z ∉ pureDescendants G w)
    (e_star : Edge G) (he_dst : e_star.dst = w.val) :
    ∃ s ∈ G.inputs, ∃ p : TauCeti.ArrowWalk G.graph.AdjHom s z.val,
      (∀ a ∈ TauCeti.ArrowWalk.arrows p, (⟨a.1, a.2.1, a.2.2.down⟩ : Edge G) ≠ e_star) ∧
      (∀ a ∈ TauCeti.ArrowWalk.arrows p, ¬ ∃ y ∈ pureDescendants G w, y.val = a.1) := by
  have hz' : reverseHiddenEquiv G z ∉ pureAncestors G.reverse (reverseHiddenEquiv G w) := by
    rw [mem_pureAncestors_reverse_iff]; simpa using hz
  obtain ⟨s, hs, q, hq⟩ := exists_walk_to_outputs_avoiding_of_not_mem_pureAncestors G.reverse hz'
  rw [FeedForwardDAG.reverse_outputs] at hs
  let p : TauCeti.ArrowWalk G.graph.AdjHom s z.val :=
    (reverseHiddenEquiv_apply_val G z) ▸ revWalkDAG G q
  have hp_w : w.val ∉ TauCeti.ArrowWalk.vertices p := by
    intro hwmem
    rw [vertices_cast_dst (reverseHiddenEquiv_apply_val G z) (revWalkDAG G q),
      revWalkDAG_vertices, List.mem_reverse, ← reverseHiddenEquiv_apply_val G w] at hwmem
    exact hq hwmem
  have hp_star : ∀ a ∈ TauCeti.ArrowWalk.arrows p,
      (⟨a.1, a.2.1, a.2.2.down⟩ : Edge G) ≠ e_star := by
    intro a ha heq
    have hw_mem : w.val ∈ TauCeti.ArrowWalk.vertices p := by
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.mem_cons]
      exact Or.inr (List.mem_map.mpr ⟨a, ha, by rw [← he_dst, ← heq]⟩)
    exact hp_w hw_mem
  refine ⟨s, hs, p, hp_star, ?_⟩
  rintro a ha ⟨y, hy, hya⟩
  obtain ⟨p₁, _, hp_eq⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
  have hw_p₁ : w.val ∈ TauCeti.ArrowWalk.vertices p₁ :=
    (vertices_cast_dst (Eq.symm hya) p₁).symm ▸
      (mem_pureDescendants_iff.mp hy).2 s hs ((Eq.symm hya) ▸ p₁)
  have hp₁_sub : TauCeti.ArrowWalk.arrows p₁ ⊆ TauCeti.ArrowWalk.arrows p := fun b hb ↦ by
    rw [hp_eq, TauCeti.ArrowWalk.arrows_comp]; exact List.mem_append_left _ hb
  exact hp_w (TauCeti.ArrowWalk.vertices_subset_of_arrows_subset hp₁_sub hw_p₁)

private noncomputable def flowToEdge (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (u : Hidden G) (f : TauCeti.Assignment (FlowHom G c u) ℝ) (e : Edge G) : ℝ :=
  let _ := Classical.propDecidable
  if hd : ∃ w ∈ pureAncestors G u, w.val = e.dst then
    if hs : ∃ y ∈ pureAncestors G u, y.val = e.src then
      f (.internal (u := ⟨hs.choose, hs.choose_spec.1⟩) (w := ⟨hd.choose, hd.choose_spec.1⟩)
        e hs.choose_spec.2.symm hd.choose_spec.2.symm)
    else
      f (.incoming (w := ⟨hd.choose, hd.choose_spec.1⟩) e hs hd.choose_spec.2.symm)
  else 0

private lemma flowToEdge_nonneg [Fintype V] {G : FeedForwardDAG V} {c : Hidden G → ℝ}
    {u : Hidden G} {f : TauCeti.Assignment (FlowHom G c u) ℝ}
    (hf : IsOutFlowFeasible G c u f) (e : Edge G) : 0 ≤ flowToEdge G c u f e := by
  classical dsimp [flowToEdge]; split_ifs <;> [exact hf.nonneg _; exact hf.nonneg _; exact le_rfl]

private lemma flowHom_internal_eq {G : FeedForwardDAG V} {c : Hidden G → ℝ} {u : Hidden G}
    (f : TauCeti.Assignment (FlowHom G c u) ℝ)
    {y₁ y₂ w₁ w₂ : {x : Hidden G // x ∈ pureAncestors G u}} (e : Edge G)
    (hs₁ : e.src = y₁.1.val) (hs₂ : e.src = y₂.1.val)
    (hd₁ : e.dst = w₁.1.val) (hd₂ : e.dst = w₂.1.val) :
    f (.internal e hs₁ hd₁) = f (.internal e hs₂ hd₂) := by
  have hy : y₁ = y₂ := Subtype.ext (Hidden.ext (hs₁.symm.trans hs₂))
  have hw : w₁ = w₂ := Subtype.ext (Hidden.ext (hd₁.symm.trans hd₂))
  cases hy; cases hw; rfl

private lemma flowHom_incoming_eq {G : FeedForwardDAG V} {c : Hidden G → ℝ} {u : Hidden G}
    (f : TauCeti.Assignment (FlowHom G c u) ℝ)
    {w₁ w₂ : {x : Hidden G // x ∈ pureAncestors G u}} (e : Edge G)
    (hs : ¬ ∃ y ∈ pureAncestors G u, y.val = e.src)
    (hd₁ : e.dst = w₁.1.val) (hd₂ : e.dst = w₂.1.val) :
    f (.incoming e hs hd₁) = f (.incoming e hs hd₂) := by
  have hw : w₁ = w₂ := Subtype.ext (Hidden.ext (hd₁.symm.trans hd₂))
  cases hw; rfl

private lemma flowToEdge_internal {G : FeedForwardDAG V} {c : Hidden G → ℝ}
    {u : Hidden G} (f : TauCeti.Assignment (FlowHom G c u) ℝ)
    (y w : {x : Hidden G // x ∈ pureAncestors G u}) (e : Edge G)
    (hs : e.src = y.1.val) (hd : e.dst = w.1.val) :
    flowToEdge G c u f e = f (.internal e hs hd) := by
  classical
  have hd_ex : ∃ w' ∈ pureAncestors G u, w'.val = e.dst := ⟨w.1, w.2, hd.symm⟩
  have hs_ex : ∃ y' ∈ pureAncestors G u, y'.val = e.src := ⟨y.1, y.2, hs.symm⟩
  dsimp [flowToEdge]
  simp only [hd_ex, hs_ex, ↓reduceDIte]
  exact flowHom_internal_eq f e _ _ _ _

private lemma flowToEdge_incoming {G : FeedForwardDAG V} {c : Hidden G → ℝ}
    {u : Hidden G} (f : TauCeti.Assignment (FlowHom G c u) ℝ)
    (w : {x : Hidden G // x ∈ pureAncestors G u}) (e : Edge G)
    (hs : ¬ ∃ y ∈ pureAncestors G u, y.val = e.src) (hd : e.dst = w.1.val) :
    flowToEdge G c u f e = f (.incoming e hs hd) := by
  classical
  have hd_ex : ∃ w' ∈ pureAncestors G u, w'.val = e.dst := ⟨w.1, w.2, hd.symm⟩
  dsimp [flowToEdge]
  simp only [hd_ex, hs, ↓reduceDIte]
  exact flowHom_incoming_eq f e hs _ _

private lemma flowToEdge_of_not_dst {G : FeedForwardDAG V} {c : Hidden G → ℝ}
    {u : Hidden G} (f : TauCeti.Assignment (FlowHom G c u) ℝ) {e : Edge G}
    (hd : ¬ ∃ w ∈ pureAncestors G u, w.val = e.dst) : flowToEdge G c u f e = 0 := by
  classical dsimp [flowToEdge]; simp only [hd, ↓reduceDIte]

/-- Case 2a of Lemma 1 (`lem:flow_connected`): if `e_star.src = u` is an out-bottleneck admitting
a feasible circulation and `e_star.dst` is not an in-bottleneck, then `c` lies in the column cone
after deleting column `e_star`. -/
theorem mem_columnCone_deleteCol_of_isOutFlowFeasible [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) (e_star : Edge G) {u : Hidden G}
    (hu : u ∈ outBottlenecks G) (he_src : e_star.src = u.val)
    (hdst : ∀ h1 h2, (⟨e_star.dst, h1, h2⟩ : Hidden G) ∉ inBottlenecks G)
    (hf_ex : ∃ f, IsOutFlowFeasible G c u f) :
    c ∈ Matrix.columnCone (Matrix.deleteCol (reducedIncidenceMatrix G) e_star) := by
  classical
  obtain ⟨f, hf⟩ := hf_ex
  obtain ⟨e₀, _, he₀_uniq⟩ := outBottleneck_unique_edge G hu
  have he_star_uniq : ∀ e : Edge G, e.src = u.val → e = e_star :=
    fun e he ↦ (he₀_uniq e he).trans (he₀_uniq e_star he_src).symm
  let E_allow : Set (Edge G) :=
    {e : Edge G | e ≠ e_star ∧ ¬ ∃ w ∈ pureAncestors G u, w.val = e.dst}
  let U : Finset (Hidden G) := Finset.univ.filter (fun z : Hidden G ↦ z ∉ pureAncestors G u)
  let x₀ : Edge G → ℝ := fun e ↦ flowToEdge G c u f e
  have hx₀_star : x₀ e_star = 0 :=
    flowToEdge_of_not_dst f (not_mem_pureAncestors_of_src_eq G he_src)
  have hx₀_nonneg : ∀ e, 0 ≤ x₀ e := fun e ↦ flowToEdge_nonneg hf e
  have h_in : ∀ z ∈ U, (reducedIncidenceMatrix G *ᵥ x₀) z < c z →
      ∃ s ∈ G.inputs, ∃ p : TauCeti.ArrowWalk G.graph.AdjHom s z.val,
        ∀ a ∈ TauCeti.ArrowWalk.arrows p, (⟨a.1, a.2.1, a.2.2.down⟩ : Edge G) ∈ E_allow := by
    intro z hz _
    obtain ⟨s, hs, p, hp⟩ := exists_walk_from_inputs_deleteEdge G e_star hdst z
    exact ⟨s, hs, p, fun a ha ↦ ⟨hp a ha, arrows_not_mem_pureAncestors_of_walk_to_end
      G hu he_src (Finset.mem_filter.mp hz).2 p hp a ha⟩⟩
  have h_out : ∀ z ∈ U, c z < (reducedIncidenceMatrix G *ᵥ x₀) z →
      ∃ t ∈ G.outputs, ∃ p : TauCeti.ArrowWalk G.graph.AdjHom z.val t,
        ∀ a ∈ TauCeti.ArrowWalk.arrows p, (⟨a.1, a.2.1, a.2.2.down⟩ : Edge G) ∈ E_allow := by
    intro z hz _
    obtain ⟨t, ht, p, hp1, hp2⟩ :=
      exists_walk_to_outputs_not_mem_pureAncestors G (Finset.mem_filter.mp hz).2 e_star he_src
    exact ⟨t, ht, p, fun a ha ↦ ⟨hp1 a ha, hp2 a ha⟩⟩
  obtain ⟨x, hx_le, hx_supp, hx_U, hx_out⟩ :=
    exists_nonneg_supported_adjustment G E_allow U x₀ c h_in h_out
  refine Matrix.mem_columnCone_deleteCol_iff.mpr
    ⟨x, fun e ↦ le_trans (hx₀_nonneg e) (hx_le e),
      by rw [hx_supp e_star (fun h ↦ h.1 rfl), hx₀_star], ?_⟩
  ext z
  by_cases hz : z ∈ U
  · exact hx_U z hz
  · have hz_mem : z ∈ pureAncestors G u := by
      by_contra hnot; exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hnot⟩)
    rw [hx_out z hz]
    have hdiff := mulVec_sub_eq_excessAt_pure G c he_star_uniq f x₀ hx₀_star
      (fun w hc ↦ hf.source_eq hc) (fun w hc ↦ hf.sink_eq hc)
      (fun y w e hs hd ↦ flowToEdge_internal f y w e hs hd)
      (fun w e hs hd ↦ flowToEdge_incoming f w e hs hd) ⟨z, hz_mem⟩
    rw [(TauCeti.isCirculation_iff f).mp hf.isCirculation (.pure ⟨z, hz_mem⟩)] at hdiff
    linarith

/-- Case 3 of Lemma 1 (`lem:flow_connected`): if `e_star = (u, w)` connects an out-bottleneck
`u` to an in-bottleneck `w` and both `(FF_u^+)` and `(FF_w^-)` admit feasible circulations, then
`c` lies in the column cone after deleting column `e_star`. -/
theorem mem_columnCone_deleteCol_of_isOutFlowFeasible_of_isInFlowFeasible
    [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) (e_star : Edge G) {u w : Hidden G}
    (hu : u ∈ outBottlenecks G) (he_src : e_star.src = u.val)
    (hw : w ∈ inBottlenecks G) (he_dst : e_star.dst = w.val)
    (hf_u : ∃ f, IsOutFlowFeasible G c u f)
    (hf_w : ∃ g, IsInFlowFeasible G c w g) :
    c ∈ Matrix.columnCone (Matrix.deleteCol (reducedIncidenceMatrix G) e_star) := by
  classical
  obtain ⟨f, hf⟩ := hf_u
  obtain ⟨g, hg⟩ := hf_w
  rw [isInFlowFeasible_iff] at hg
  obtain ⟨e₀, _, he₀_uniq⟩ := outBottleneck_unique_edge G hu
  have he_star_uniq : ∀ e : Edge G, e.src = u.val → e = e_star :=
    fun e he ↦ (he₀_uniq e he).trans (he₀_uniq e_star he_src).symm
  let w' := reverseHiddenEquiv G w
  let e_star' := reverseEdgeEquiv G e_star
  have hw' : w' ∈ outBottlenecks G.reverse := mem_outBottlenecks_reverse_iff.mpr hw
  have he_src' : e_star'.src = w'.val := by simp [e_star', w', he_dst]
  obtain ⟨e₁', _, he₁'_uniq⟩ := outBottleneck_unique_edge G.reverse hw'
  have he_star'_uniq : ∀ e' : Edge G.reverse, e'.src = w'.val → e' = e_star' :=
    fun e' he' ↦ (he₁'_uniq e' he').trans (he₁'_uniq e_star' he_src').symm
  let x₀ : Edge G → ℝ := fun e ↦
    if ∃ y ∈ pureAncestors G u, y.val = e.dst then flowToEdge G c u f e
    else flowToEdge G.reverse (reverseBalance G c) w' g (reverseEdgeEquiv G e)
  have hx₀_nonneg : ∀ e : Edge G, 0 ≤ x₀ e := fun e ↦ by
    dsimp [x₀]; split_ifs
    · exact flowToEdge_nonneg hf e
    · exact flowToEdge_nonneg hg (reverseEdgeEquiv G e)
  have hx₀_star : x₀ e_star = 0 := by
    have hnot1 := not_mem_pureAncestors_of_src_eq G he_src
    have hnot2 := not_mem_pureAncestors_of_src_eq G.reverse he_src'
    dsimp [x₀]; simp only [hnot1, ↓reduceIte]; exact flowToEdge_of_not_dst g hnot2
  have hdisj_edges : ∀ e : Edge G,
      (∃ y ∈ pureAncestors G u, y.val = e.dst) →
      ¬ (∃ y' ∈ pureAncestors G.reverse w', y'.val = (reverseEdgeEquiv G e).dst) := by
    intro e ⟨y, hy, hyd⟩ ⟨y', hy', hys⟩
    have hy'_desc := (mem_pureAncestors_reverse_iff G w y').mp hy'
    have h1 : ReflTransGen G.graph.Adj w.val e.src := by
      have hval : ((reverseHiddenEquiv G).symm y').val = e.src := by simpa using hys
      exact hval ▸ (mem_pureDescendants_iff.mp hy'_desc).1
    exact G.acyclic u.val (TransGen.head' (he_src ▸ he_dst ▸ e_star.adj)
      (h1.trans ((ReflTransGen.single e.adj).trans (hyd ▸ (mem_pureAncestors_iff.mp hy).1))))
  have hx₀_pureAnc : ∀ y ∈ pureAncestors G u, (reducedIncidenceMatrix G *ᵥ x₀) y = c y := by
    intro y hy
    have hdiff := mulVec_sub_eq_excessAt_pure G c he_star_uniq f x₀ hx₀_star
      (fun z hc ↦ hf.source_eq hc) (fun z hc ↦ hf.sink_eq hc)
      (fun a b e hs hd ↦ by
        have hda : ∃ b' ∈ pureAncestors G u, b'.val = e.dst := ⟨b.1, b.2, hd.symm⟩
        dsimp [x₀]; simp only [hda, ↓reduceIte]; exact flowToEdge_internal f a b e hs hd)
      (fun b e hs hd ↦ by
        have hda : ∃ b' ∈ pureAncestors G u, b'.val = e.dst := ⟨b.1, b.2, hd.symm⟩
        dsimp [x₀]; simp only [hda, ↓reduceIte]; exact flowToEdge_incoming f b e hs hd)
      ⟨y, hy⟩
    rw [(TauCeti.isCirculation_iff f).mp hf.isCirculation (.pure ⟨y, hy⟩)] at hdiff; linarith
  have hx₀_pureDesc : ∀ z ∈ pureDescendants G w, (reducedIncidenceMatrix G *ᵥ x₀) z = c z := by
    intro z hz
    let x₀' : Edge G.reverse → ℝ := fun e' ↦ x₀ ((reverseEdgeEquiv G).symm e')
    have hx₀'_star : x₀' e_star' = 0 := by dsimp [x₀', e_star']; simpa using hx₀_star
    have hz' : reverseHiddenEquiv G z ∈ pureAncestors G.reverse w' := by
      rw [mem_pureAncestors_reverse_iff]; simpa using hz
    have hdiff := mulVec_sub_eq_excessAt_pure G.reverse (reverseBalance G c)
      he_star'_uniq g x₀' hx₀'_star (fun z₀ hc ↦ hg.source_eq hc) (fun z₀ hc ↦ hg.sink_eq hc)
      (fun a' b' e' hs' hd' ↦ by
        have he' := (reverseEdgeEquiv G).apply_symm_apply e'
        have hnot_anc : ¬ ∃ y ∈ pureAncestors G u,
            y.val = ((reverseEdgeEquiv G).symm e').dst := fun h ↦
          hdisj_edges _ h ⟨b'.1, b'.2, by simpa [he'] using hd'.symm⟩
        dsimp [x₀', x₀]; simp only [hnot_anc, ↓reduceIte]
        rw [he', flowToEdge_internal g a' b' e' hs' hd'])
      (fun b' e' hs' hd' ↦ by
        have he' := (reverseEdgeEquiv G).apply_symm_apply e'
        have hnot_anc : ¬ ∃ y ∈ pureAncestors G u,
            y.val = ((reverseEdgeEquiv G).symm e').dst := fun h ↦
          hdisj_edges _ h ⟨b'.1, b'.2, by simpa [he'] using hd'.symm⟩
        dsimp [x₀', x₀]; simp only [hnot_anc, ↓reduceIte]
        rw [he', flowToEdge_incoming g b' e' hs' hd'])
      ⟨reverseHiddenEquiv G z, hz'⟩
    rw [(TauCeti.isCirculation_iff g).mp hg.isCirculation (.pure ⟨reverseHiddenEquiv G z, hz'⟩)]
      at hdiff
    have hmul_rev : (reducedIncidenceMatrix G.reverse *ᵥ x₀') (reverseHiddenEquiv G z) =
        -(reducedIncidenceMatrix G *ᵥ x₀) z := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp (reverseEdgeEquiv G)]
      simp only [x₀', Equiv.symm_apply_apply, reducedIncidenceMatrix_reverse_apply, neg_mul,
        Finset.sum_neg_distrib]
    rw [hmul_rev, reverseBalance_reverseHiddenEquiv] at hdiff; linarith
  let E_allow : Set (Edge G) :=
    {e : Edge G | e ≠ e_star ∧ (¬ ∃ y ∈ pureAncestors G u, y.val = e.dst) ∧
      (¬ ∃ z ∈ pureDescendants G w, z.val = e.src)}
  let U : Finset (Hidden G) :=
    Finset.univ.filter (fun z : Hidden G ↦ z ∉ pureAncestors G u ∧ z ∉ pureDescendants G w)
  have h_in : ∀ z ∈ U, (reducedIncidenceMatrix G *ᵥ x₀) z < c z →
      ∃ s ∈ G.inputs, ∃ p : TauCeti.ArrowWalk G.graph.AdjHom s z.val,
        ∀ a ∈ TauCeti.ArrowWalk.arrows p, (⟨a.1, a.2.1, a.2.2.down⟩ : Edge G) ∈ E_allow := by
    intro z hz _
    obtain ⟨s, hs, p, hp1, hp2⟩ := exists_walk_from_inputs_not_mem_pureDescendants G
      (Finset.mem_filter.mp hz).2.2 e_star he_dst
    exact ⟨s, hs, p, fun a ha ↦ ⟨hp1 a ha, arrows_not_mem_pureAncestors_of_walk_to_end
      G hu he_src (Finset.mem_filter.mp hz).2.1 p hp1 a ha, hp2 a ha⟩⟩
  have h_out : ∀ z ∈ U, c z < (reducedIncidenceMatrix G *ᵥ x₀) z →
      ∃ t ∈ G.outputs, ∃ p : TauCeti.ArrowWalk G.graph.AdjHom z.val t,
        ∀ a ∈ TauCeti.ArrowWalk.arrows p, (⟨a.1, a.2.1, a.2.2.down⟩ : Edge G) ∈ E_allow := by
    intro z hz _
    obtain ⟨t, ht, p, hp1, hp2⟩ := exists_walk_to_outputs_not_mem_pureAncestors G
      (Finset.mem_filter.mp hz).2.1 e_star he_src
    exact ⟨t, ht, p, fun a ha ↦ ⟨hp1 a ha, hp2 a ha,
      arrows_not_mem_pureDescendants_of_walk_from_start G hw he_dst
        (Finset.mem_filter.mp hz).2.2 p hp1 a ha⟩⟩
  obtain ⟨x, hx_le, hx_supp, hx_U, hx_out⟩ :=
    exists_nonneg_supported_adjustment G E_allow U x₀ c h_in h_out
  refine Matrix.mem_columnCone_deleteCol_iff.mpr
    ⟨x, fun e ↦ le_trans (hx₀_nonneg e) (hx_le e),
      by rw [hx_supp e_star (fun h ↦ h.1 rfl), hx₀_star], ?_⟩
  ext z
  by_cases hz : z ∈ U
  · exact hx_U z hz
  · rw [hx_out z hz]
    have hz_or : z ∈ pureAncestors G u ∨ z ∈ pureDescendants G w := by
      by_contra hnot; rw [not_or] at hnot
      exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hnot⟩)
    rcases hz_or with hza | hzd
    · exact hx₀_pureAnc z hza
    · exact hx₀_pureDesc z hzd

/-- Reverse direction of Lemma 1 (`lem:flow_connected`): feasibility of all out- and in-bottleneck
flow problems implies `c ∈ Matrix.columnCone (Matrix.deleteCol (reducedIncidenceMatrix G) e)` for
every edge `e`. -/
theorem forall_mem_columnCone_deleteCol_of_forall_flowFeasible [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (h_out : ∀ v ∈ outBottlenecks G, ∃ f, IsOutFlowFeasible G c v f)
    (h_in : ∀ w ∈ inBottlenecks G, ∃ f, IsInFlowFeasible G c w f) :
    ∀ e : Edge G, c ∈ Matrix.columnCone (Matrix.deleteCol (reducedIncidenceMatrix G) e) := by
  intro e_star
  by_cases hsrc : ∃ h1 h2, (⟨e_star.src, h1, h2⟩ : Hidden G) ∈ outBottlenecks G
  · obtain ⟨hs1, hs2, hu⟩ := hsrc
    let u : Hidden G := ⟨e_star.src, hs1, hs2⟩
    by_cases hdst : ∃ h1 h2, (⟨e_star.dst, h1, h2⟩ : Hidden G) ∈ inBottlenecks G
    · obtain ⟨hd1, hd2, hw⟩ := hdst
      let w : Hidden G := ⟨e_star.dst, hd1, hd2⟩
      exact mem_columnCone_deleteCol_of_isOutFlowFeasible_of_isInFlowFeasible G c e_star
        hu rfl hw rfl (h_out u hu) (h_in w hw)
    · push Not at hdst
      exact mem_columnCone_deleteCol_of_isOutFlowFeasible G c e_star hu rfl hdst (h_out u hu)
  · push Not at hsrc
    by_cases hdst : ∃ h1 h2, (⟨e_star.dst, h1, h2⟩ : Hidden G) ∈ inBottlenecks G
    · obtain ⟨hd1, hd2, hw⟩ := hdst
      let w : Hidden G := ⟨e_star.dst, hd1, hd2⟩
      rw [mem_columnCone_deleteCol_reverse_iff]
      have hw' := mem_outBottlenecks_reverse_iff.mpr hw
      have hdst' : ∀ h1 h2, (⟨(reverseEdgeEquiv G e_star).dst, h1, h2⟩ : Hidden G.reverse) ∉
          inBottlenecks G.reverse := by
        intro h1 h2 hmem
        let v' : Hidden G.reverse := ⟨(reverseEdgeEquiv G e_star).dst, h1, h2⟩
        let v : Hidden G := (reverseHiddenEquiv G).symm v'
        have hv_mem := (mem_inBottlenecks_reverse_iff (G := G) (v := v)).mp
          ((reverseHiddenEquiv G).apply_symm_apply v' ▸ hmem)
        have hv_src : v.val = e_star.src := by simp [v, v']
        have : (⟨e_star.src, hv_src ▸ v.notMem_inputs,
            hv_src ▸ v.notMem_outputs⟩ : Hidden G) = v := Hidden.ext hv_src.symm
        exact hsrc _ _ (this ▸ hv_mem)
      obtain ⟨f, hf⟩ := h_in w hw
      exact mem_columnCone_deleteCol_of_isOutFlowFeasible G.reverse (reverseBalance G c)
        (reverseEdgeEquiv G e_star) hw' (by simp) hdst'
        ⟨f, (isInFlowFeasible_iff G c w f).mp hf⟩
    · push Not at hdst
      exact mem_columnCone_deleteCol_of_not_bottleneck G e_star hsrc hdst c

/-- **Lemma 1** (`lem:flow_connected`, `eq:eq_flow`): the invariant set `invariantSet G c` is
connected if and only if every out-bottleneck `v ∈ outBottlenecks G` admits a feasible circulation
for `(FF_v^+)` and every in-bottleneck `w ∈ inBottlenecks G` admits a feasible circulation for
`(FF_w^-)`. -/
theorem isConnected_invariantSet_iff_forall_flowFeasible [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) :
    IsConnected (invariantSet G c) ↔
      (∀ v ∈ outBottlenecks G, ∃ f, IsOutFlowFeasible G c v f) ∧
      (∀ w ∈ inBottlenecks G, ∃ f, IsInFlowFeasible G c w f) := by
  constructor
  · intro hconn
    exact ⟨fun _ hv ↦ exists_isOutFlowFeasible_of_isConnected G c hconn hv,
      fun _ hw ↦ exists_isInFlowFeasible_of_isConnected G c hconn hw⟩
  · rintro ⟨h_out, h_in⟩
    rw [isConnected_invariantSet_iff_forall_mem_columnCone_deleteCol]
    exact forall_mem_columnCone_deleteCol_of_forall_flowFeasible G c h_out h_in

end FlowConnectedness

end Papers.arxiv_2602_00693
