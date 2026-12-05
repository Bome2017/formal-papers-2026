module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Treisman, "Loop content of bond
   percolation on hyperbolic triangulations: an exact identity and a $1/\lambda$ expansion",
   arXiv:2609.30347 (v1), https://arxiv.org/abs/2609.30347v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2609_30347.BulkExpansion

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Outer-Ring Bridging Gadget

Formalizes the finite outer-ring bridging gadget of `arXiv:2609.30347v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `BridgingVertex`, `bridgingGadgetGraph`, `bridgingGadgetPercolated`, `bridgingGadgetEdgeProb`,
  `bridgingGadgetProb`, `oneSideBridgeProb`, `bridgingGadgetProb_eq`,
  `tendsto_bridgingGadgetProb`, `abs_bridgingGadgetProb_sub_bridgingProb_le`.

## Source correspondence

* `curvature-percolation-homology.tex`, Section 4.3
  (`\label{sec:bulk}`, lines 191–195).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30347

open Filter Topology

/-! ### 1. Finite Outer-Ring Bridging Gadget -/

/-- Vertices of the finite outer-ring bridging gadget of half-width `M`. -/
inductive BridgingVertex (M : ℕ) : Type
  | u : BridgingVertex M
  | u' : BridgingVertex M
  | w : BridgingVertex M
  | left : Fin M → BridgingVertex M
  | right : Fin M → BridgingVertex M
  deriving DecidableEq, Repr

instance instFintypeBridgingVertex (M : ℕ) : Fintype (BridgingVertex M) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ Unit ⊕ Fin M ⊕ Fin M)
    { toFun := fun
        | .inl () => .u
        | .inr (.inl ()) => .u'
        | .inr (.inr (.inl ())) => .w
        | .inr (.inr (.inr (.inl j))) => .left j
        | .inr (.inr (.inr (.inr j))) => .right j
      invFun := fun
        | .u => .inl ()
        | .u' => .inr (.inl ())
        | .w => .inr (.inr (.inl ()))
        | .left j => .inr (.inr (.inr (.inl j)))
        | .right j => .inr (.inr (.inr (.inr j)))
      left_inv := fun x ↦ by rcases x with ⟨⟩ | ⟨⟩ | ⟨⟩ | j | j <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Symmetric adjacency predicate for `bridgingGadgetGraph M`. -/
@[expose]
def bridgingGadgetAdj (M : ℕ) : BridgingVertex M → BridgingVertex M → Bool
  | .w, .u | .u, .w | .w, .u' | .u', .w => true
  | .w, .left j | .left j, .w | .w, .right j | .right j, .w => decide (j.1 = 0)
  | .u, .left _ | .left _, .u | .u', .right _ | .right _, .u' => true
  | .left j, .left k | .right j, .right k => decide (j.1 + 1 = k.1 ∨ k.1 + 1 = j.1)
  | _, _ => false

/-- Finite simple graph `bridgingGadgetGraph M`. -/
def bridgingGadgetGraph (M : ℕ) : SimpleGraph (BridgingVertex M) where
  Adj x y := bridgingGadgetAdj M x y = true
  symm := ⟨fun _ _ h ↦ by cases ‹BridgingVertex M› <;> cases ‹BridgingVertex M› <;>
    simp_all [bridgingGadgetAdj, or_comm]⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp [bridgingGadgetAdj] at h⟩

instance instDecidableRelBridgingGadgetAdj (M : ℕ) :
    DecidableRel (bridgingGadgetGraph M).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (bridgingGadgetAdj M x y = true))

/-- Percolated subgraph of `bridgingGadgetGraph M` retaining edges `e` with `ω e = true`. -/
@[expose]
def bridgingGadgetPercolated (M : ℕ) (ω : (bridgingGadgetGraph M).edgeFinset → Bool) :
    SimpleGraph (BridgingVertex M) where
  Adj x y := ∃ h : s(x, y) ∈ (bridgingGadgetGraph M).edgeFinset, ω ⟨s(x, y), h⟩ = true
  symm := ⟨fun _ _ ⟨h, hω⟩ ↦ ⟨by rwa [Sym2.eq_swap], by
    convert hω using 2; exact Subtype.ext Sym2.eq_swap⟩⟩
  loopless := ⟨fun x ⟨h, _⟩ ↦
    (bridgingGadgetGraph M).loopless.irrefl x ((bridgingGadgetGraph M).mem_edgeFinset.mp h)⟩

instance instDecidableRelBridgingGadgetPercolated (M : ℕ)
    (ω : (bridgingGadgetGraph M).edgeFinset → Bool) :
    DecidableRel (bridgingGadgetPercolated M ω).Adj :=
  fun x y ↦
    if h : s(x, y) ∈ (bridgingGadgetGraph M).edgeFinset then
      if hω : ω ⟨s(x, y), h⟩ = true then isTrue ⟨h, hω⟩
      else isFalse (fun ⟨_, h'⟩ ↦ hω h')
    else isFalse (fun ⟨h', _⟩ ↦ h h')

/-- Product Bernoulli(`p`) edge probability weight on `bridgingGadgetGraph M`. -/
noncomputable def bridgingGadgetEdgeProb (M : ℕ) (p : ℝ)
    (ω : (bridgingGadgetGraph M).edgeFinset → Bool) : ℝ :=
  ∏ e : (bridgingGadgetGraph M).edgeFinset, if ω e then p else 1 - p

@[simp]
theorem bridgingGadgetEdgeProb_apply (M : ℕ) (p : ℝ)
    (ω : (bridgingGadgetGraph M).edgeFinset → Bool) :
    bridgingGadgetEdgeProb M p ω =
      ∏ e : (bridgingGadgetGraph M).edgeFinset, if ω e then p else 1 - p := by
  unfold bridgingGadgetEdgeProb; rfl

theorem bridgingGadgetEdgeProb_nonneg (M : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ω : (bridgingGadgetGraph M).edgeFinset → Bool) :
    0 ≤ bridgingGadgetEdgeProb M p ω := by
  rw [bridgingGadgetEdgeProb_apply]
  exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith [hp.1, hp.2]

theorem sum_bridgingGadgetEdgeProb_eq_one (M : ℕ) (p : ℝ) :
    ∑ ω : (bridgingGadgetGraph M).edgeFinset → Bool, bridgingGadgetEdgeProb M p ω = 1 := by
  simp_rw [bridgingGadgetEdgeProb_apply]
  rw [← Fintype.prod_sum
    (fun (_ : (bridgingGadgetGraph M).edgeFinset) (b : Bool) ↦ if b then p else 1 - p)]
  simp

/-- Probability that `u` and `u'` are connected in the i.i.d. Bernoulli(`p`) percolated
subgraph of `bridgingGadgetGraph M`. -/
noncomputable def bridgingGadgetProb (M : ℕ) (p : ℝ) : ℝ := by
  classical
  exact ∑ ω : (bridgingGadgetGraph M).edgeFinset → Bool,
    if (bridgingGadgetPercolated M ω).Reachable .u .u' then
      bridgingGadgetEdgeProb M p ω
    else 0

theorem bridgingGadgetProb_apply (M : ℕ) (p : ℝ) :
    bridgingGadgetProb M p =
      ∑ ω : (bridgingGadgetGraph M).edgeFinset → Bool,
        @ite ℝ ((bridgingGadgetPercolated M ω).Reachable .u .u') (Classical.propDecidable _)
          (bridgingGadgetEdgeProb M p ω) 0 := by
  classical
  unfold bridgingGadgetProb
  rfl

/-- Exact one-sided connection probability in `bridgingGadgetGraph M`. -/
noncomputable def oneSideBridgeProb (M : ℕ) (p : ℝ) : ℝ :=
  ∑ L ∈ Finset.range M, (1 - p) * p ^ L * (1 - (1 - p) ^ (L + 1)) +
    p ^ M * (1 - (1 - p) ^ (M + 1))

@[simp]
theorem oneSideBridgeProb_apply (M : ℕ) (p : ℝ) :
    oneSideBridgeProb M p =
      ∑ L ∈ Finset.range M, (1 - p) * p ^ L * (1 - (1 - p) ^ (L + 1)) +
        p ^ M * (1 - (1 - p) ^ (M + 1)) := by
  unfold oneSideBridgeProb; rfl

private abbrev OneSideEdge (M : ℕ) : Type := Unit ⊕ Fin M ⊕ Fin M

private def sideEnd (M : ℕ) (isRight : Bool) : BridgingVertex M :=
  if isRight then .u' else .u

private def sideNode (M : ℕ) (isRight : Bool) (j : Fin M) : BridgingVertex M :=
  if isRight then .right j else .left j

private def sideEdgeSym2 (M : ℕ) (isRight : Bool) : OneSideEdge M → Sym2 (BridgingVertex M)
  | .inl () => s(.w, sideEnd M isRight)
  | .inr (.inl j) => s(sideNode M isRight j, sideEnd M isRight)
  | .inr (.inr j) =>
    if _ : j.1 = 0 then s(.w, sideNode M isRight j)
    else s(sideNode M isRight ⟨j.1 - 1, by omega⟩, sideNode M isRight j)

private lemma sideEdgeSym2_mem {M : ℕ} (isRight : Bool) (x : OneSideEdge M) :
    sideEdgeSym2 M isRight x ∈ (bridgingGadgetGraph M).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  cases isRight <;> rcases x with ⟨⟩ | j | j <;>
    dsimp only [sideEdgeSym2, sideEnd, sideNode] <;>
    simp [bridgingGadgetGraph, bridgingGadgetAdj]
  · split_ifs with hj <;> simp [hj]; omega
  · split_ifs with hj <;> simp [hj]; omega

private def gadgetEdgeMap (M : ℕ) :
    OneSideEdge M ⊕ OneSideEdge M → (bridgingGadgetGraph M).edgeFinset
  | .inl x => ⟨sideEdgeSym2 M false x, sideEdgeSym2_mem false x⟩
  | .inr x => ⟨sideEdgeSym2 M true x, sideEdgeSym2_mem true x⟩

private def gadgetEdgeInvPair (M : ℕ) :
    BridgingVertex M → BridgingVertex M → OneSideEdge M ⊕ OneSideEdge M
  | .w, .u | .u, .w => .inl (.inl ())
  | .w, .u' | .u', .w => .inr (.inl ())
  | .w, .left j | .left j, .w => .inl (.inr (.inr j))
  | .w, .right j | .right j, .w => .inr (.inr (.inr j))
  | .u, .left j | .left j, .u => .inl (.inr (.inl j))
  | .u', .right j | .right j, .u' => .inr (.inr (.inl j))
  | .left j, .left k => .inl (.inr (.inr (if j.1 < k.1 then k else j)))
  | .right j, .right k => .inr (.inr (.inr (if j.1 < k.1 then k else j)))
  | _, _ => .inl (.inl ())

private def gadgetEdgeInv (M : ℕ) (e : (bridgingGadgetGraph M).edgeFinset) :
    OneSideEdge M ⊕ OneSideEdge M :=
  Sym2.lift ⟨fun
    | .w, .u | .u, .w => .inl (.inl ())
    | .w, .u' | .u', .w => .inr (.inl ())
    | .w, .left j | .left j, .w => .inl (.inr (.inr j))
    | .w, .right j | .right j, .w => .inr (.inr (.inr j))
    | .u, .left j | .left j, .u => .inl (.inr (.inl j))
    | .u', .right j | .right j, .u' => .inr (.inr (.inl j))
    | .left j, .left k => .inl (.inr (.inr (if j.1 < k.1 then k else j)))
    | .right j, .right k => .inr (.inr (.inr (if j.1 < k.1 then k else j)))
    | _, _ => .inl (.inl ()), fun a b ↦ by
    cases a <;> cases b <;> simp only
    · rename_i j k
      by_cases h1 : j.1 < k.1
      · simp [h1, show ¬ k.1 < j.1 by omega]
      · by_cases h2 : k.1 < j.1
        · simp [h1, h2]
        · obtain rfl : j = k := Fin.ext (by omega); rfl
    · rename_i j k
      by_cases h1 : j.1 < k.1
      · simp [h1, show ¬ k.1 < j.1 by omega]
      · by_cases h2 : k.1 < j.1
        · simp [h1, h2]
        · obtain rfl : j = k := Fin.ext (by omega); rfl⟩ e.1

private lemma gadgetEdgeMap_bijective (M : ℕ) : Function.Bijective (gadgetEdgeMap M) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨gadgetEdgeInv M, fun x ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · rcases x with (⟨⟩ | j | j) | (⟨⟩ | j | j)
    · rfl
    · rfl
    · by_cases hj : j.1 = 0
      · simp [gadgetEdgeMap, gadgetEdgeInv, sideEdgeSym2, sideNode, hj]
      · have hle : ¬ j ≤ (⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hj) zero_lt_one)
            j.2⟩ : Fin M) := Fin.not_le.mpr (by change j.1 - 1 < j.1; omega)
        simp [gadgetEdgeMap, gadgetEdgeInv, sideEdgeSym2, sideNode, hj, hle]
    · rfl
    · rfl
    · by_cases hj : j.1 = 0
      · simp [gadgetEdgeMap, gadgetEdgeInv, sideEdgeSym2, sideNode, hj]
      · have hle : ¬ j ≤ (⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hj) zero_lt_one)
            j.2⟩ : Fin M) := Fin.not_le.mpr (by change j.1 - 1 < j.1; omega)
        simp [gadgetEdgeMap, gadgetEdgeInv, sideEdgeSym2, sideNode, hj, hle]
  · rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      change bridgingGadgetAdj M a b = true at he
      match a, b with
      | .u, .w => exact Subtype.ext Sym2.eq_swap
      | .w, .u => rfl
      | .u', .w => exact Subtype.ext Sym2.eq_swap
      | .w, .u' => rfl
      | .u, .left j => exact Subtype.ext Sym2.eq_swap
      | .left j, .u => rfl
      | .u', .right j => exact Subtype.ext Sym2.eq_swap
      | .right j, .u' => rfl
      | .w, .left j =>
        have hj : j.1 = 0 := by simpa [bridgingGadgetAdj] using he
        exact Subtype.ext (by simp [gadgetEdgeMap, gadgetEdgeInv, sideEdgeSym2, sideNode, hj])
      | .left j, .w =>
        have hj : j.1 = 0 := by simpa [bridgingGadgetAdj] using he
        exact Subtype.ext (by
          simp [gadgetEdgeMap, gadgetEdgeInv, sideEdgeSym2, sideNode, hj, Sym2.eq_swap])
      | .w, .right j =>
        have hj : j.1 = 0 := by simpa [bridgingGadgetAdj] using he
        exact Subtype.ext (by simp [gadgetEdgeMap, gadgetEdgeInv, sideEdgeSym2, sideNode, hj])
      | .right j, .w =>
        have hj : j.1 = 0 := by simpa [bridgingGadgetAdj] using he
        exact Subtype.ext (by
          simp [gadgetEdgeMap, gadgetEdgeInv, sideEdgeSym2, sideNode, hj, Sym2.eq_swap])
      | .left j, .left k =>
        have hjk : j.1 + 1 = k.1 ∨ k.1 + 1 = j.1 := by simpa [bridgingGadgetAdj] using he
        refine Subtype.ext ?_
        change sideEdgeSym2 M false (.inr (.inr (if j.1 < k.1 then k else j))) =
          s(.left j, .left k)
        split_ifs with hlt
        · have hk0 : k.1 ≠ 0 := by omega
          have hp : (⟨k.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one)
              k.2⟩ : Fin M) = j := Fin.ext (by dsimp; omega)
          rw [sideEdgeSym2, dite_eq_right hk0, sideNode, hp]; rfl
        · have hj0 : j.1 ≠ 0 := by omega
          have hp : (⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hj0) zero_lt_one)
              j.2⟩ : Fin M) = k := Fin.ext (by dsimp; omega)
          rw [sideEdgeSym2, dite_eq_right hj0, sideNode, hp]; exact Sym2.eq_swap
      | .right j, .right k =>
        have hjk : j.1 + 1 = k.1 ∨ k.1 + 1 = j.1 := by simpa [bridgingGadgetAdj] using he
        refine Subtype.ext ?_
        change sideEdgeSym2 M true (.inr (.inr (if j.1 < k.1 then k else j))) =
          s(.right j, .right k)
        split_ifs with hlt
        · have hk0 : k.1 ≠ 0 := by omega
          have hp : (⟨k.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one)
              k.2⟩ : Fin M) = j := Fin.ext (by dsimp; omega)
          rw [sideEdgeSym2, dite_eq_right hk0, sideNode, hp]; rfl
        · have hj0 : j.1 ≠ 0 := by omega
          have hp : (⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hj0) zero_lt_one)
              j.2⟩ : Fin M) = k := Fin.ext (by dsimp; omega)
          rw [sideEdgeSym2, dite_eq_right hj0, sideNode, hp]; exact Sym2.eq_swap
      | .u, .u | .u, .u' | .u', .u | .u', .u' | .w, .w | .u, .right _ | .right _, .u
      | .u', .left _ | .left _, .u' | .left _, .right _ | .right _, .left _ =>
        simp [bridgingGadgetAdj] at he

private def oneSideReach {M : ℕ} (c : OneSideEdge M → Bool) : Prop :=
  c (.inl ()) = true ∨
    ∃ j : Fin M, c (.inr (.inl j)) = true ∧ ∀ m : Fin M, m.1 ≤ j.1 → c (.inr (.inr m)) = true

private instance instDecidableOneSideReach {M : ℕ} (c : OneSideEdge M → Bool) :
    Decidable (oneSideReach c) :=
  inferInstanceAs (Decidable (c (.inl ()) = true ∨
    ∃ j : Fin M, c (.inr (.inl j)) = true ∧ ∀ m : Fin M, m.1 ≤ j.1 → c (.inr (.inr m)) = true))

private lemma adj_sideEnd_iff (M : ℕ) (isRight : Bool) (y : BridgingVertex M) :
    bridgingGadgetAdj M (sideEnd M isRight) y = true ↔
      y = .w ∨ ∃ k : Fin M, y = sideNode M isRight k := by
  cases isRight <;> cases y <;> simp [sideEnd, sideNode, bridgingGadgetAdj]

private lemma adj_sideNode_iff (M : ℕ) (isRight : Bool) (j : Fin M) (y : BridgingVertex M) :
    bridgingGadgetAdj M (sideNode M isRight j) y = true ↔
      y = sideEnd M isRight ∨ (y = .w ∧ j.1 = 0) ∨
        ∃ k : Fin M, y = sideNode M isRight k ∧ (j.1 + 1 = k.1 ∨ k.1 + 1 = j.1) := by
  cases isRight <;> cases y <;> simp [sideEnd, sideNode, bridgingGadgetAdj]

private lemma reachable_side_w {M : ℕ} (isRight : Bool)
    {ω : (bridgingGadgetGraph M).edgeFinset → Bool}
    (h : oneSideReach (fun x ↦ ω ⟨sideEdgeSym2 M isRight x, sideEdgeSym2_mem isRight x⟩)) :
    (bridgingGadgetPercolated M ω).Reachable (sideEnd M isRight) .w := by
  rcases h with h0 | ⟨j, hj_spoke, hj_rim⟩
  · exact (SimpleGraph.Adj.reachable
      (⟨sideEdgeSym2_mem isRight (.inl ()), h0⟩ :
        (bridgingGadgetPercolated M ω).Adj .w (sideEnd M isRight))).symm
  · have hwalk : ∀ k : ℕ, (hk : k < M) → (∀ m : Fin M, m.1 ≤ k →
        ω ⟨sideEdgeSym2 M isRight (.inr (.inr m)),
          sideEdgeSym2_mem isRight (.inr (.inr m))⟩ = true) →
        (bridgingGadgetPercolated M ω).Reachable .w (sideNode M isRight ⟨k, hk⟩) := by
      intro k hk hrim
      induction k with
      | zero =>
        have hsym : s(.w, sideNode M isRight ⟨0, hk⟩) =
            sideEdgeSym2 M isRight (.inr (.inr ⟨0, hk⟩)) := by simp [sideEdgeSym2]
        exact SimpleGraph.Adj.reachable ⟨hsym ▸ sideEdgeSym2_mem isRight (.inr (.inr ⟨0, hk⟩)),
          by convert hrim ⟨0, hk⟩ le_rfl using 2; exact Subtype.ext hsym⟩
      | succ k' ih =>
        have hk' : k' < M := by omega
        have hsym : s(sideNode M isRight ⟨k', hk'⟩, sideNode M isRight ⟨k' + 1, hk⟩) =
            sideEdgeSym2 M isRight (.inr (.inr ⟨k' + 1, hk⟩)) := by simp [sideEdgeSym2]
        exact (ih hk' (fun m hm ↦ hrim m (by omega))).trans (SimpleGraph.Adj.reachable
          ⟨hsym ▸ sideEdgeSym2_mem isRight (.inr (.inr ⟨k' + 1, hk⟩)), by
            convert hrim ⟨k' + 1, hk⟩ le_rfl using 2; exact Subtype.ext hsym⟩)
    exact ((hwalk j.1 j.2 hj_rim).trans
      (SimpleGraph.Adj.reachable ⟨sideEdgeSym2_mem isRight (.inr (.inl j)), hj_spoke⟩)).symm

private lemma walk_invariant {V : Type*} {G : SimpleGraph V} (P : V → Prop)
    (hstep : ∀ u v, G.Adj u v → P u → P v) {u v : V} (w : G.Walk u v) : P u → P v := by
  induction w with
  | nil => exact id
  | cons hadj _ ih => intro hu; exact ih (hstep _ _ hadj hu)

private lemma side_of_reachable_u_u' {M : ℕ} (isRight : Bool)
    {ω : (bridgingGadgetGraph M).edgeFinset → Bool}
    (hreach : (bridgingGadgetPercolated M ω).Reachable .u .u') :
    oneSideReach (fun x ↦ ω ⟨sideEdgeSym2 M isRight x, sideEdgeSym2_mem isRight x⟩) := by
  by_contra hnot
  let rimTrue : Fin M → Prop := fun m ↦
    ω ⟨sideEdgeSym2 M isRight (.inr (.inr m)), sideEdgeSym2_mem isRight (.inr (.inr m))⟩ = true
  let U : BridgingVertex M → Prop := fun v ↦
    v = sideEnd M isRight ∨
      ∃ j : Fin M, v = sideNode M isRight j ∧ ¬ (∀ m : Fin M, m.1 ≤ j.1 → rimTrue m)
  have hstep : ∀ x y, (bridgingGadgetPercolated M ω).Adj x y → U x → U y := by
    rintro x y ⟨hadj, hω⟩ hx
    have hadjG : bridgingGadgetAdj M x y = true := (bridgingGadgetGraph M).mem_edgeFinset.mp hadj
    rcases hx with rfl | ⟨j, rfl, hj⟩
    · rw [adj_sideEnd_iff] at hadjG
      rcases hadjG with rfl | ⟨k, rfl⟩
      · refine absurd (Or.inl ?_) hnot
        convert hω using 2; exact Subtype.ext (by simp [sideEdgeSym2, Sym2.eq_swap])
      · by_contra hk
        refine absurd (Or.inr ⟨k, ?_, fun m hm ↦ ?_⟩) hnot
        · convert hω using 2; exact Subtype.ext (by simp [sideEdgeSym2, Sym2.eq_swap])
        · by_contra hc; exact hk (Or.inr ⟨k, rfl, fun h2 ↦ hc (h2 m hm)⟩)
    · rw [adj_sideNode_iff] at hadjG
      rcases hadjG with rfl | ⟨rfl, hj0⟩ | ⟨k, rfl, hjk⟩
      · exact Or.inl rfl
      · have h1 : rimTrue j := by
          convert hω using 2; exact Subtype.ext (by simp [sideEdgeSym2, hj0, Sym2.eq_swap])
        exact absurd (fun m hm ↦ (Fin.ext (by omega) : m = j) ▸ h1) hj
      · by_contra hk
        have hk_all : ∀ m : Fin M, m.1 ≤ k.1 → rimTrue m := by
          by_contra hc; exact hk (Or.inr ⟨k, rfl, hc⟩)
        rcases hjk with h1 | h1
        · exact absurd (fun m hm ↦ hk_all m (by omega)) hj
        · have hj0 : j.1 ≠ 0 := by omega
          have hrimj : rimTrue j := by
            convert hω using 2
            exact Subtype.ext
              (by simp [sideEdgeSym2, hj0, show j.1 - 1 = k.1 by omega, Sym2.eq_swap])
          exact absurd (fun m hm ↦ if hmj : m.1 = j.1 then
            (Fin.ext hmj) ▸ hrimj else hk_all m (by omega)) hj
  obtain ⟨walk⟩ : (bridgingGadgetPercolated M ω).Reachable
      (sideEnd M isRight) (sideEnd M (!isRight)) :=
    match isRight with | false => hreach | true => hreach.symm
  rcases walk_invariant U hstep walk (Or.inl rfl) with h1 | ⟨j, h2, _⟩
  · cases isRight <;> simp [sideEnd] at h1
  · cases isRight <;> simp [sideEnd, sideNode] at h2

private lemma reachable_u_u'_iff (M : ℕ) (ω : (bridgingGadgetGraph M).edgeFinset → Bool) :
    (bridgingGadgetPercolated M ω).Reachable .u .u' ↔
      oneSideReach (fun x ↦ ω ⟨sideEdgeSym2 M false x, sideEdgeSym2_mem false x⟩) ∧
      oneSideReach (fun x ↦ ω ⟨sideEdgeSym2 M true x, sideEdgeSym2_mem true x⟩) :=
  ⟨fun h ↦ ⟨side_of_reachable_u_u' false h, side_of_reachable_u_u' true h⟩,
   fun ⟨hL, hR⟩ ↦ (reachable_side_w false hL).trans (reachable_side_w true hR).symm⟩

private lemma oneSideBridgeProb_eq_geom_sum (M : ℕ) (p : ℝ) :
    oneSideBridgeProb M p = p * ∑ j ∈ Finset.range (M + 1), (p * (1 - p)) ^ j := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hprev : (∑ L ∈ Finset.range k, (1 - p) * p ^ L * (1 - (1 - p) ^ (L + 1))) =
        oneSideBridgeProb k p - p ^ k * (1 - (1 - p) ^ (k + 1)) := by
      rw [oneSideBridgeProb_apply]; ring
    have hsum_succ : (∑ j ∈ Finset.range (k + 2), (p * (1 - p)) ^ j) =
        (∑ j ∈ Finset.range (k + 1), (p * (1 - p)) ^ j) + (p * (1 - p)) ^ (k + 1) :=
      Finset.sum_range_succ (fun j ↦ (p * (1 - p)) ^ j) (k + 1)
    rw [oneSideBridgeProb_apply, Finset.sum_range_succ, hprev, hsum_succ, mul_add, ← ih, mul_pow]
    ring

private def oneSideReachSplit (M : ℕ) : (OneSideEdge (M + 1) → Bool) ≃
    Bool × Bool × (OneSideEdge M → Bool) where
  toFun c :=
    (c (.inl ()), c (.inr (.inr 0)), fun
      | .inl () => c (.inr (.inl 0))
      | .inr (.inl j) => c (.inr (.inl j.succ))
      | .inr (.inr j) => c (.inr (.inr j.succ)))
  invFun x := fun
    | .inl () => x.1
    | .inr (.inl j) => Fin.cases (x.2.2 (.inl ())) (fun k ↦ x.2.2 (.inr (.inl k))) j
    | .inr (.inr j) => Fin.cases x.2.1 (fun k ↦ x.2.2 (.inr (.inr k))) j
  left_inv c := by
    ext (⟨⟩ | j | j)
    · rfl
    · exact Fin.cases rfl (fun _ ↦ rfl) j
    · exact Fin.cases rfl (fun _ ↦ rfl) j
  right_inv x := by
    rcases x with ⟨a, b, f⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ext (⟨⟩ | j | j) <;> rfl

private lemma oneSideReach_succ_iff {M : ℕ} (c : OneSideEdge (M + 1) → Bool) :
    oneSideReach c ↔
      (oneSideReachSplit M c).1 = true ∨
        ((oneSideReachSplit M c).2.1 = true ∧ oneSideReach (oneSideReachSplit M c).2.2) := by
  dsimp only [oneSideReach, oneSideReachSplit]
  constructor
  · rintro (h0 | ⟨j, hj_sp, hj_rm⟩)
    · exact Or.inl h0
    · refine Or.inr ⟨hj_rm 0 (Nat.zero_le _), ?_⟩
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · exact Or.inl hj_sp
      · exact Or.inr ⟨k, hj_sp, fun m hm ↦ hj_rm m.succ (Nat.succ_le_succ hm)⟩
  · rintro (h0 | ⟨hrm0, hsp0 | ⟨j, hspj, hrmj⟩⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨0, hsp0, fun m hm ↦ (Fin.ext (Nat.le_zero.mp hm) : m = 0) ▸ hrm0⟩
    · refine Or.inr ⟨j.succ, hspj, fun m hm ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨k, rfl⟩
      · exact hrm0
      · exact hrmj k (Nat.succ_le_succ_iff.mp hm)

private lemma prod_oneSideEdge_succ (M : ℕ) (p : ℝ) (c : OneSideEdge (M + 1) → Bool) :
    (∏ x : OneSideEdge (M + 1), if c x then p else 1 - p) =
      (if (oneSideReachSplit M c).1 then p else 1 - p) *
      (if (oneSideReachSplit M c).2.1 then p else 1 - p) *
      (∏ x : OneSideEdge M, if (oneSideReachSplit M c).2.2 x then p else 1 - p) := by
  simp only [oneSideReachSplit, Equiv.coe_fn_mk]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type,
    Fin.prod_univ_succ, Fin.prod_univ_succ, Fintype.prod_subsingleton _ (),
    Fintype.prod_subsingleton _ ()]
  have h1 : (if c (Sum.inl PUnit.unit) = true then p else 1 - p) =
      if c (Sum.inl ()) = true then p else 1 - p := rfl
  rw [h1]
  set a := if c (Sum.inl ()) = true then p else 1 - p
  set b := if c (Sum.inr (Sum.inl 0)) = true then p else 1 - p
  set d := ∏ x : Fin M, if c (Sum.inr (Sum.inl x.succ)) = true then p else 1 - p
  set e := if c (Sum.inr (Sum.inr 0)) = true then p else 1 - p
  set f := ∏ x : Fin M, if c (Sum.inr (Sum.inr x.succ)) = true then p else 1 - p
  change a * (b * d * (e * f)) = a * e * (b * (d * f))
  ring

private lemma sum_oneSideReach_eq (M : ℕ) (p : ℝ) :
    (∑ c : OneSideEdge M → Bool,
      if oneSideReach c then (∏ x : OneSideEdge M, if c x then p else 1 - p) else 0) =
      oneSideBridgeProb M p := by
  classical
  rw [oneSideBridgeProb_eq_geom_sum]
  induction M with
  | zero =>
    let e0 : (OneSideEdge 0 → Bool) ≃ Bool :=
      { toFun := fun c ↦ c (.inl ())
        invFun := fun b ↦ fun
          | .inl () => b | .inr (.inl j) => Fin.elim0 j | .inr (.inr j) => Fin.elim0 j
        left_inv := fun c ↦ funext fun
          | .inl () => rfl | .inr (.inl j) => Fin.elim0 j | .inr (.inr j) => Fin.elim0 j
        right_inv := fun _ ↦ rfl }
    have h0 : ∀ c : OneSideEdge 0 → Bool,
        (if oneSideReach c then (∏ x : OneSideEdge 0, if c x then p else 1 - p) else 0) =
        if e0 c then p else 0 := fun c ↦ by
      have hr : oneSideReach c ↔ c (.inl ()) = true := by
        simp only [oneSideReach, or_iff_left_iff_imp]; rintro ⟨j, _⟩; exact Fin.elim0 j
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_subsingleton _ (),
        Fin.prod_univ_zero, Fin.prod_univ_zero, one_mul, mul_one]
      change (if oneSideReach c then if c (.inl ()) = true then p else 1 - p else 0) =
        if c (.inl ()) = true then p else 0
      by_cases hc : c (.inl ()) = true
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hr.mpr hc) hn)]; simp [hc]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hr.mp hp) hc)]; simp [hc]
    simp_rw [h0]
    rw [Fintype.sum_equiv e0 (fun c ↦ if e0 c then p else 0) (fun b ↦ if b then p else 0)
      (fun _ ↦ rfl), Fintype.sum_bool]
    simp
  | succ k ih =>
    have hsum1 : (∑ c' : OneSideEdge k → Bool,
        ∏ x : OneSideEdge k, if c' x then p else 1 - p) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : OneSideEdge k) (b : Bool) ↦ if b then p else 1 - p)]; simp
    have hstep : ∀ (a b : Bool) (c' : OneSideEdge k → Bool),
        (if a = true ∨ (b = true ∧ oneSideReach c') then
          (if a then p else 1 - p) * (if b then p else 1 - p) *
            (∏ x : OneSideEdge k, if c' x then p else 1 - p)
        else 0) =
        (if a then p * (if b then p else 1 - p) *
            (∏ x : OneSideEdge k, if c' x then p else 1 - p)
        else if b then (1 - p) * p *
            (if oneSideReach c' then ∏ x : OneSideEdge k, if c' x then p else 1 - p else 0)
        else 0) := fun a b c' ↦ by cases a <;> cases b <;> simp
    rw [Fintype.sum_equiv (oneSideReachSplit k) _ (fun x ↦
      if x.1 = true ∨ (x.2.1 = true ∧ oneSideReach x.2.2) then
        (if x.1 then p else 1 - p) * (if x.2.1 then p else 1 - p) *
          (∏ z : OneSideEdge k, if x.2.2 z then p else 1 - p)
      else 0) (fun c ↦ by
        rw [prod_oneSideEdge_succ k p c]
        by_cases h : oneSideReach c
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd ((oneSideReach_succ_iff c).mp h) hn)]
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
            ite_eq_right_iff.mpr (fun hp ↦ absurd ((oneSideReach_succ_iff c).mpr hp) h)])]
    rw [Fintype.sum_prod_type]
    have h2 : ∀ a : Bool,
        (∑ y : Bool × (OneSideEdge k → Bool),
          if a = true ∨ (y.1 = true ∧ oneSideReach y.2) then
            (if a then p else 1 - p) * (if y.1 then p else 1 - p) *
              (∏ z : OneSideEdge k, if y.2 z then p else 1 - p)
          else 0) =
        if a then p else (1 - p) * p * (p * ∑ j ∈ Finset.range (k + 1), (p * (1 - p)) ^ j) := by
      intro a
      rw [Fintype.sum_prod_type]
      simp_rw [hstep a]
      cases a
      · simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_bool, Finset.sum_const_zero,
          add_zero, ← Finset.mul_sum]
        rw [ih]
      · simp only [↓reduceIte, Fintype.sum_bool, Bool.false_eq_true]
        have hf : ∀ b : ℝ,
            (∑ c' : OneSideEdge k → Bool,
              p * b * (∏ x : OneSideEdge k, if c' x then p else 1 - p)) =
            p * b := fun b ↦ by rw [← Finset.mul_sum, hsum1, mul_one]
        rw [hf p, hf (1 - p)]; ring
    simp_rw [h2, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [Finset.sum_range_succ' (fun j ↦ (p * (1 - p)) ^ j) (k + 1), pow_zero, mul_add, mul_one,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, add_comm p]
    refine congrArg (· + p) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [pow_succ']; ring

/-- Exact bridging probability formula for `bridgingGadgetGraph M`:
for all `M : ℕ` and `p : ℝ`, `bridgingGadgetProb M p = (oneSideBridgeProb M p) ^ 2`. -/
theorem bridgingGadgetProb_eq (M : ℕ) (p : ℝ) :
    bridgingGadgetProb M p = (oneSideBridgeProb M p) ^ 2 := by
  classical
  let eqv := Equiv.ofBijective (gadgetEdgeMap M) (gadgetEdgeMap_bijective M)
  let e : ((bridgingGadgetGraph M).edgeFinset → Bool) ≃
      (OneSideEdge M → Bool) × (OneSideEdge M → Bool) :=
    { toFun := fun ω ↦ (fun x ↦ ω (eqv (.inl x)), fun x ↦ ω (eqv (.inr x)))
      invFun := fun (cL, cR) edge ↦ match eqv.symm edge with | .inl x => cL x | .inr x => cR x
      left_inv := fun ω ↦ by
        ext edge; obtain ⟨s, rfl⟩ := eqv.surjective edge
        simp only [Equiv.symm_apply_apply]; rcases s with x | x <;> rfl
      right_inv := fun ⟨cL, cR⟩ ↦ by
        ext x
        · exact congrArg (fun s ↦ match s with | .inl y => cL y | .inr y => cR y)
            (eqv.symm_apply_apply (.inl x))
        · exact congrArg (fun s ↦ match s with | .inl y => cL y | .inr y => cR y)
            (eqv.symm_apply_apply (.inr x)) }
  have hprod : ∀ ω : (bridgingGadgetGraph M).edgeFinset → Bool,
      bridgingGadgetEdgeProb M p ω =
        (∏ x : OneSideEdge M, if (e ω).1 x then p else 1 - p) *
        (∏ x : OneSideEdge M, if (e ω).2 x then p else 1 - p) := fun ω ↦ by
    rw [bridgingGadgetEdgeProb_apply,
      ← Fintype.prod_equiv eqv (fun s ↦ if ω (eqv s) then p else 1 - p)
        (fun edge ↦ if ω edge then p else 1 - p) (fun _ ↦ rfl),
      Fintype.prod_sum_type]
    rfl
  rw [bridgingGadgetProb_apply, Fintype.sum_equiv e _ (fun pair ↦
    (if oneSideReach pair.1 then ∏ x : OneSideEdge M, if pair.1 x then p else 1 - p else 0) *
    (if oneSideReach pair.2 then ∏ x : OneSideEdge M, if pair.2 x then p else 1 - p else 0))
    (fun ω ↦ by
      rw [hprod ω]
      have hr := reachable_u_u'_iff M ω
      change (bridgingGadgetPercolated M ω).Reachable .u .u' ↔
        oneSideReach (e ω).1 ∧ oneSideReach (e ω).2 at hr
      by_cases h1 : oneSideReach (e ω).1 <;> by_cases h2 : oneSideReach (e ω).2
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hr.mpr ⟨h1, h2⟩) hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (h2 (hr.mp hp).2)),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (h1 (hr.mp hp).1)),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1), zero_mul]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (h1 (hr.mp hp).1)),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1), zero_mul])]
  rw [Fintype.sum_prod_type]
  have hfac : ∀ cL : OneSideEdge M → Bool,
      (∑ cR : OneSideEdge M → Bool,
        (if oneSideReach cL then ∏ x : OneSideEdge M, if cL x then p else 1 - p else 0) *
        (if oneSideReach cR then ∏ x : OneSideEdge M, if cR x then p else 1 - p else 0)) =
      (if oneSideReach cL then ∏ x : OneSideEdge M, if cL x then p else 1 - p else 0) *
        oneSideBridgeProb M p := fun cL ↦ by rw [← Finset.mul_sum, sum_oneSideReach_eq]
  simp_rw [hfac, ← Finset.sum_mul, sum_oneSideReach_eq]; ring

private lemma oneSideBridgeProb_sub_eq {M : ℕ} {p : ℝ} :
    p / (1 - p + p ^ 2) - oneSideBridgeProb M p =
      (p * (p * (1 - p)) ^ (M + 1)) / (1 - p + p ^ 2) := by
  have hden_ne : 1 - p + p ^ 2 ≠ 0 := by nlinarith [sq_nonneg (p - 1 / 2)]
  set q := p * (1 - p)
  have hgeom : ∀ n : ℕ, (1 - q) * (∑ j ∈ Finset.range n, q ^ j) = 1 - q ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ihn => rw [Finset.sum_range_succ, mul_add, ihn]; ring
  rw [oneSideBridgeProb_eq_geom_sum]
  change p / (1 - p + p ^ 2) - p * ∑ j ∈ Finset.range (M + 1), q ^ j =
    (p * q ^ (M + 1)) / (1 - p + p ^ 2)
  have hden_q : 1 - p + p ^ 2 = 1 - q := by dsimp [q]; ring
  rw [hden_q]
  have h1q : 1 - q ≠ 0 := hden_q ▸ hden_ne
  have hg := hgeom (M + 1)
  field_simp [h1q]
  rw [show p * (1 - (1 - q) * ∑ j ∈ Finset.range (M + 1), q ^ j) =
      p - p * ((1 - q) * ∑ j ∈ Finset.range (M + 1), q ^ j) by ring, hg]
  ring

/-- Convergence of the finite outer-ring bridging gadget probability `bridgingGadgetProb M p`
to `bridgingProb p` as half-width `M → ∞` for `p ∈ [0, 1)`. -/
theorem tendsto_bridgingGadgetProb {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun M : ℕ ↦ bridgingGadgetProb M p) atTop (𝓝 (bridgingProb p)) := by
  rcases hp with ⟨hp₀, hp₁⟩
  have hpow : Tendsto (fun M : ℕ ↦ (p * (1 - p)) ^ (M + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hp₀ (by linarith))
      (by nlinarith [sq_nonneg p])).comp (tendsto_add_atTop_nat 1)
  have hside : Tendsto (fun M : ℕ ↦ oneSideBridgeProb M p) atTop (𝓝 (p / (1 - p + p ^ 2))) := by
    have hsub := (tendsto_const_nhds (x := p / (1 - p + p ^ 2))).sub
      (((tendsto_const_nhds (x := p)).mul hpow).div_const (1 - p + p ^ 2))
    rw [show p / (1 - p + p ^ 2) - (p * 0) / (1 - p + p ^ 2) = p / (1 - p + p ^ 2) by ring] at hsub
    exact Filter.Tendsto.congr (fun M ↦ by linarith [oneSideBridgeProb_sub_eq (M := M) (p := p)])
      hsub
  simp_rw [bridgingGadgetProb_eq, bridgingProb_apply]
  exact hside.pow 2

/-- Explicit geometric error bound `|bridgingGadgetProb M p - bridgingProb p| ≤ 2 * p ^ M`
for all `M : ℕ` and `p ∈ [0, 1)`. -/
theorem abs_bridgingGadgetProb_sub_bridgingProb_le (M : ℕ) {p : ℝ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    |bridgingGadgetProb M p - bridgingProb p| ≤ 2 * p ^ M := by
  rcases hp with ⟨hp₀, hp₁⟩
  have hden_pos : 0 < 1 - p + p ^ 2 := by nlinarith [sq_nonneg p]
  have hsub := oneSideBridgeProb_sub_eq (M := M) (p := p)
  have hs_nonneg : 0 ≤ oneSideBridgeProb M p := by
    rw [oneSideBridgeProb_eq_geom_sum]
    exact mul_nonneg hp₀ (Finset.sum_nonneg fun j _ ↦ pow_nonneg (mul_nonneg hp₀ (by linarith)) j)
  have hlim_le : p / (1 - p + p ^ 2) ≤ 1 := by
    rw [div_le_one hden_pos]; nlinarith [sq_nonneg (1 - p)]
  have hs_le : oneSideBridgeProb M p ≤ p / (1 - p + p ^ 2) := by
    have : 0 ≤ (p * (p * (1 - p)) ^ (M + 1)) / (1 - p + p ^ 2) := by positivity
    linarith
  have hrem_le : p / (1 - p + p ^ 2) - oneSideBridgeProb M p ≤ p ^ M := by
    rw [hsub, show (p * (p * (1 - p)) ^ (M + 1)) / (1 - p + p ^ 2) =
      (p / (1 - p + p ^ 2)) * (p ^ M * (p * (1 - p) ^ (M + 1))) by rw [mul_pow, pow_succ']; ring]
    have hp1m : p * (1 - p) ^ (M + 1) ≤ 1 :=
      (mul_le_mul (le_of_lt hp₁) (pow_le_one₀ (by linarith) (by linarith))
        (by positivity) zero_le_one).trans (by simp)
    calc (p / (1 - p + p ^ 2)) * (p ^ M * (p * (1 - p) ^ (M + 1)))
        ≤ 1 * (p ^ M * 1) := mul_le_mul hlim_le (mul_le_mul_of_nonneg_left hp1m (pow_nonneg hp₀ M))
          (by positivity) zero_le_one
      _ = p ^ M := by ring
  rw [bridgingGadgetProb_eq, bridgingProb_apply,
    show (oneSideBridgeProb M p) ^ 2 - (p / (1 - p + p ^ 2)) ^ 2 =
      -((p / (1 - p + p ^ 2) - oneSideBridgeProb M p) *
        (p / (1 - p + p ^ 2) + oneSideBridgeProb M p)) by ring,
    abs_neg, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  calc (p / (1 - p + p ^ 2) - oneSideBridgeProb M p) *
        (p / (1 - p + p ^ 2) + oneSideBridgeProb M p)
      ≤ p ^ M * 2 := mul_le_mul hrem_le (by linarith) (by linarith) (pow_nonneg hp₀ M)
    _ = 2 * p ^ M := by ring

end Papers.arxiv_2609_30347
