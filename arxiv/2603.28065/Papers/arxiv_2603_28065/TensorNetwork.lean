module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Muñiz Subiñas, Alejandro Mata Ali,
   Jorge Martínez Martín, Miguel Franco Hernando, Javier Sedano, Ángel Miguel García-Vico,
   "Quantum-inspired Tensor Network for QUBO, QUDO and Tensor QUDO Problems with k-neighbors",
   arXiv:2603.28065, https://arxiv.org/abs/2603.28065. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork
public import Papers.arxiv_2603_28065.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card

/-!
# Staircase Tensor Network Constructions for General and $k$-Neighbors QUDO / T-QUDO

Constructs the dense staircase tensor network (Sec. 3.1.1, Fig. 1, Appendix A) and the
$k$-neighbors banded staircase tensor network (Sec. 3.2.1, Figs. 3–4, Sec. 3.3) directly
as `Cslib.Circuits.Frontier.TensorNetwork ℝ (Fin d)` instances using the exact Appendix A
elementary tensors (`+`, `P^+`, `S^l`, `S^{n-1,m}`, `C`, `S^{lm}`).

## Main definitions

* `StaircaseVertex`, `StaircaseEdge`: vertex and edge index types of the $k$-neighbors
  staircase multigraph.
* `staircaseTN`: the $k$-neighbors staircase `Cslib.Circuits.Frontier.TensorNetwork`
  computing component `j` of the marginal `|P^r⟩` (`main.tex:248-278, 334-336, 363, 594-679`).
* `denseStaircaseTN`: the general dense staircase tensor network (`k = n - 1`).

## Main results

* `staircaseTN_loopless`, `staircaseTN_maxDegreeLE_four`: the staircase tensor network is
  loopless and every tensor has order (degree) at most `4` (`main.tex:104, 575, 594-679`).
* `staircaseTN_rowCut_ncard`: the vertical edge cut between rows `< cut` and rows `≥ cut`
  has exact cardinality `min cut k` (`≤ k` for $k$-neighbors, `≤ n - 1` for dense)
  (`main.tex:304, 355`).
* `staircaseTN_contraction`: exact contraction identity for $k$-neighbors T-QUDO
  (`main.tex:270, 334-336, 363`).
* `kNeighborStaircaseTN_qudo_contraction`, `denseStaircaseTN_contraction`,
  `denseStaircaseTN_qudo_contraction`, `denseStaircaseTN_qubo_contraction`: exact
  contraction identities for $k$-neighbors QUDO and dense T-QUDO / QUDO / QUBO
  (`main.tex:125, 250-272`).
-/

public section

namespace Papers.arxiv_2603_28065

open scoped BigOperators
open Cslib.Circuits.Frontier

/-! ### Staircase Multigraph Types -/

/-- Active cross-interaction pairs `(l, m)` with `m < l ≤ m + k` (`l` is the row carrying `x_l`
horizontally and `m` is the column carrying `x_m` vertically). -/
abbrev CrossPair (n k : ℕ) : Type :=
  { p : Fin n × Fin n // p.2 < p.1 ∧ (p.1 : ℕ) ≤ (p.2 : ℕ) + k }

/-- Rows `l` that emit a downward vertical column via a 3-index control tensor `C`. -/
abbrev CtrlRow (n k : ℕ) : Type :=
  { l : Fin n // (l : ℕ) + 1 < n ∧ 1 ≤ k }

/-- Vertices of the $k$-neighbors staircase tensor network (`main.tex:594-679`):
initial superposition `+`, diagonal evolution `S^l`, cross-interaction `S^{lm}` / `S^{l,m}`,
control/copy `C`, and right boundary `P^+` (or clamping at `(r, j)`). -/
inductive StaircaseVertex (n k : ℕ) : Type
  | plus (l : Fin n)
  | diag (l : Fin n)
  | cross (p : CrossPair n k)
  | ctrl (c : CtrlRow n k)
  | rightEnd (l : Fin n)
  deriving DecidableEq

/-- Edges (wires) of the $k$-neighbors staircase tensor network:
left initial horizontal edge `hInit`, horizontal row segments `hSeg`, post-control right edge
`hOut`, and downward vertical column edges `vEdge`. -/
inductive StaircaseEdge (n k : ℕ) : Type
  | hInit (l : Fin n)
  | hSeg (l : Fin n) (t : Fin (min (l : ℕ) k + 1))
  | hOut (c : CtrlRow n k)
  | vEdge (p : CrossPair n k)
  deriving DecidableEq

/-- Equivalence packaging `StaircaseVertex n k` as a finite sum type. -/
def staircaseVertexEquiv (n k : ℕ) :
    StaircaseVertex n k ≃
      Fin n ⊕ Fin n ⊕ CrossPair n k ⊕ CtrlRow n k ⊕ Fin n where
  toFun
    | .plus l => .inl l
    | .diag l => .inr (.inl l)
    | .cross p => .inr (.inr (.inl p))
    | .ctrl c => .inr (.inr (.inr (.inl c)))
    | .rightEnd l => .inr (.inr (.inr (.inr l)))
  invFun
    | .inl l => .plus l
    | .inr (.inl l) => .diag l
    | .inr (.inr (.inl p)) => .cross p
    | .inr (.inr (.inr (.inl c))) => .ctrl c
    | .inr (.inr (.inr (.inr l))) => .rightEnd l
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with l | l | p | c | l <;> rfl

/-- Equivalence packaging `StaircaseEdge n k` as a finite sum type. -/
def staircaseEdgeEquiv (n k : ℕ) :
    StaircaseEdge n k ≃
      Fin n ⊕ (Σ l : Fin n, Fin (min (l : ℕ) k + 1)) ⊕ CtrlRow n k ⊕ CrossPair n k where
  toFun
    | .hInit l => .inl l
    | .hSeg l t => .inr (.inl ⟨l, t⟩)
    | .hOut c => .inr (.inr (.inl c))
    | .vEdge p => .inr (.inr (.inr p))
  invFun
    | .inl l => .hInit l
    | .inr (.inl ⟨l, t⟩) => .hSeg l t
    | .inr (.inr (.inl c)) => .hOut c
    | .inr (.inr (.inr p)) => .vEdge p
  left_inv e := by cases e <;> rfl
  right_inv e := by rcases e with l | ⟨l, t⟩ | c | p <;> rfl

/-- Fintype instance for `StaircaseVertex n k`. -/
instance instFintypeStaircaseVertex (n k : ℕ) : Fintype (StaircaseVertex n k) :=
  Fintype.ofEquiv _ (staircaseVertexEquiv n k).symm

/-- Fintype instance for `StaircaseEdge n k`. -/
instance instFintypeStaircaseEdge (n k : ℕ) : Fintype (StaircaseEdge n k) :=
  Fintype.ofEquiv _ (staircaseEdgeEquiv n k).symm

/-! ### Multigraph Incidence and Helper Indexing -/

private def crossColAt {n k : ℕ} (l : Fin n) (s : ℕ) (hs : s < min (l : ℕ) k) :
    CrossPair n k :=
  ⟨(l, ⟨(l : ℕ) - min (l : ℕ) k + s, by omega⟩), by
    refine ⟨?_, ?_⟩
    · change (l : ℕ) - min (l : ℕ) k + s < (l : ℕ); omega
    · change (l : ℕ) ≤ (l : ℕ) - min (l : ℕ) k + s + k; omega⟩

private def crossLeftIdx {n k : ℕ} (p : CrossPair n k) : Fin (min (p.1.1 : ℕ) k + 1) :=
  ⟨(p.1.2 : ℕ) - ((p.1.1 : ℕ) - min (p.1.1 : ℕ) k), by
    have h1 : (p.1.2 : ℕ) < (p.1.1 : ℕ) := p.2.1
    have h2 : (p.1.1 : ℕ) ≤ (p.1.2 : ℕ) + k := p.2.2
    omega⟩

private def crossRightIdx {n k : ℕ} (p : CrossPair n k) : Fin (min (p.1.1 : ℕ) k + 1) :=
  ⟨(p.1.2 : ℕ) - ((p.1.1 : ℕ) - min (p.1.1 : ℕ) k) + 1, by
    have h1 : (p.1.2 : ℕ) < (p.1.1 : ℕ) := p.2.1
    have h2 : (p.1.1 : ℕ) ≤ (p.1.2 : ℕ) + k := p.2.2
    omega⟩

private theorem crossColAt_crossLeftIdx {n k : ℕ} (p : CrossPair n k) :
    crossColAt p.1.1 (crossLeftIdx p).val (by
      have : (p.1.2 : ℕ) < (p.1.1 : ℕ) := p.2.1
      have : (p.1.1 : ℕ) ≤ (p.1.2 : ℕ) + k := p.2.2
      change (p.1.2 : ℕ) - ((p.1.1 : ℕ) - min (p.1.1 : ℕ) k) < min (p.1.1 : ℕ) k
      omega) = p := by
  rcases p with ⟨⟨l, m⟩, hml, hk⟩
  apply Subtype.ext
  refine Prod.ext rfl (Fin.ext ?_)
  change (l : ℕ) - min (l : ℕ) k + ((m : ℕ) - ((l : ℕ) - min (l : ℕ) k)) = (m : ℕ)
  have h1 : (m : ℕ) < (l : ℕ) := hml
  have h2 : (l : ℕ) ≤ (m : ℕ) + k := hk
  omega

/-- Source endpoint of each edge in the staircase multigraph. -/
private def staircaseSrc {n k : ℕ} : StaircaseEdge n k → StaircaseVertex n k
  | .hInit l => .plus l
  | .hSeg l t =>
    if ht : t.val = 0 then .diag l
    else .cross (crossColAt l (t.val - 1) (by omega))
  | .hOut c => .ctrl c
  | .vEdge p =>
    if h1 : (p.1.2 : ℕ) + 1 = (p.1.1 : ℕ) then
      .ctrl ⟨p.1.2, by omega, by
        have hml : (p.1.2 : ℕ) < (p.1.1 : ℕ) := p.2.1
        have hle : (p.1.1 : ℕ) ≤ (p.1.2 : ℕ) + k := p.2.2
        omega⟩
    else
      .cross ⟨(⟨(p.1.1 : ℕ) - 1, by omega⟩, p.1.2), by
        have hml : (p.1.2 : ℕ) < (p.1.1 : ℕ) := p.2.1
        have hle : (p.1.1 : ℕ) ≤ (p.1.2 : ℕ) + k := p.2.2
        refine ⟨?_, ?_⟩
        · change (p.1.2 : ℕ) < (p.1.1 : ℕ) - 1; omega
        · change (p.1.1 : ℕ) - 1 ≤ (p.1.2 : ℕ) + k; omega⟩

/-- Target endpoint of each edge in the staircase multigraph. -/
private def staircaseTgt {n k : ℕ} : StaircaseEdge n k → StaircaseVertex n k
  | .hInit l => .diag l
  | .hSeg l t =>
    if ht : t.val < min (l : ℕ) k then .cross (crossColAt l t.val ht)
    else if hc : (l : ℕ) + 1 < n ∧ 1 ≤ k then .ctrl ⟨l, hc⟩
    else .rightEnd l
  | .hOut c => .rightEnd c.1
  | .vEdge p => .cross p

/-- Row index of each vertex in the staircase multigraph. -/
def vertexRow {n k : ℕ} : StaircaseVertex n k → ℕ
  | .plus l => l.val
  | .diag l => l.val
  | .cross p => p.1.1.val
  | .ctrl c => c.1.val
  | .rightEnd l => l.val

/-- Incoming right-boundary edge of row `l`. -/
private def rightEndEdge {n k : ℕ} (l : Fin n) : StaircaseEdge n k :=
  if hc : (l : ℕ) + 1 < n ∧ 1 ≤ k then .hOut ⟨l, hc⟩
  else .hSeg l ⟨min (l : ℕ) k, by omega⟩

/-- Transposed cost tensor helper aligning Appendix A `S^{l,m}` (`main.tex:649`) with
upper-triangular T-QUDO entries `Q̂_{m,l,x_m,x_l}` (`m < l`). -/
private def transposeQhat {n d : ℕ} (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) :
    Fin n → Fin n → Fin d → Fin d → ℝ :=
  fun l m a b ↦ Qhat m l b a

/-- The $k$-neighbors staircase tensor network (`Cslib.Circuits.Frontier.TensorNetwork`)
evaluating component `j` of the marginal vector `|P^r⟩` for T-QUDO cost tensor `Qhat`
(`main.tex:248-278, 334-336, 363, 594-679`). -/
noncomputable def staircaseTN {n d : ℕ} (k : ℕ)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (r : Fin n) (j : Fin d) :
    TensorNetwork ℝ (Fin d) (StaircaseVertex n k) (StaircaseEdge n k) where
  src := staircaseSrc
  tgt := staircaseTgt
  tensor
    | .plus l, y => plusTensor d (y (.hInit l))
    | .diag l, y =>
      diagEvolTensorTqudo Qhat τ l (y (.hInit l)) (y (.hSeg l ⟨0, by omega⟩))
    | .cross p, y =>
      let eL : StaircaseEdge n k := .hSeg p.1.1 (crossLeftIdx p)
      let eR : StaircaseEdge n k := .hSeg p.1.1 (crossRightIdx p)
      let eT : StaircaseEdge n k := .vEdge p
      if hdown : (p.1.1 : ℕ) + 1 < n ∧ (p.1.1 : ℕ) + 1 ≤ (p.1.2 : ℕ) + k then
        let pNext : CrossPair n k :=
          ⟨(⟨(p.1.1 : ℕ) + 1, hdown.1⟩, p.1.2), by
            have hml : (p.1.2 : ℕ) < (p.1.1 : ℕ) := p.2.1
            refine ⟨?_, hdown.2⟩
            change (p.1.2 : ℕ) < (p.1.1 : ℕ) + 1; omega⟩
        let eB : StaircaseEdge n k := .vEdge pNext
        crossEvolTensorTqudo Qhat τ p.1.2 p.1.1 (y eT) (y eB) (y eL) (y eR)
      else
        lastRowCrossTensorTqudo (transposeQhat Qhat) τ p.1.1 p.1.2 (y eL) (y eR) (y eT)
    | .ctrl c, y =>
      let eL : StaircaseEdge n k := .hSeg c.1 ⟨min (c.1 : ℕ) k, by omega⟩
      let eR : StaircaseEdge n k := .hOut c
      let pDown : CrossPair n k :=
        ⟨(⟨(c.1 : ℕ) + 1, c.2.1⟩, c.1), by
          refine ⟨?_, ?_⟩
          · change (c.1 : ℕ) < (c.1 : ℕ) + 1; omega
          · change (c.1 : ℕ) + 1 ≤ (c.1 : ℕ) + k; exact Nat.add_le_add_left c.2.2 _⟩
      let eB : StaircaseEdge n k := .vEdge pDown
      controlTensor d (y eL) (y eR) (y eB)
    | .rightEnd l, y =>
      if l = r then
        if y (rightEndEdge l) = j then 1 else 0
      else
        partialTracePlusTensor d (y (rightEndEdge l))
  tensor_congr := by
    intro v y₁ y₂ h
    cases v with
    | plus l =>
      have h1 : y₁ (.hInit l) = y₂ (.hInit l) := h (.hInit l) (Or.inl rfl)
      simp only [h1]
    | diag l =>
      have h1 : y₁ (.hInit l) = y₂ (.hInit l) := h (.hInit l) (Or.inr rfl)
      have h2 : y₁ (.hSeg l ⟨0, by omega⟩) = y₂ (.hSeg l ⟨0, by omega⟩) :=
        h (.hSeg l ⟨0, by omega⟩) (Or.inl (by simp [staircaseSrc]))
      simp only [h1, h2]
    | cross p =>
      have hL : y₁ (.hSeg p.1.1 (crossLeftIdx p)) = y₂ (.hSeg p.1.1 (crossLeftIdx p)) := by
        refine h (.hSeg p.1.1 (crossLeftIdx p)) (Or.inr ?_)
        have hlt : (crossLeftIdx p).val < min (p.1.1 : ℕ) k := by
          have h1 : (p.1.2 : ℕ) < (p.1.1 : ℕ) := p.2.1
          have h2 : (p.1.1 : ℕ) ≤ (p.1.2 : ℕ) + k := p.2.2
          change (p.1.2 : ℕ) - ((p.1.1 : ℕ) - min (p.1.1 : ℕ) k) < min (p.1.1 : ℕ) k
          omega
        simp only [staircaseTgt, hlt, ↓reduceDIte]
        congr 1
        exact crossColAt_crossLeftIdx p
      have hR : y₁ (.hSeg p.1.1 (crossRightIdx p)) = y₂ (.hSeg p.1.1 (crossRightIdx p)) := by
        refine h (.hSeg p.1.1 (crossRightIdx p)) (Or.inl ?_)
        have hne : (crossRightIdx p).val ≠ 0 := by
          change (p.1.2 : ℕ) - ((p.1.1 : ℕ) - min (p.1.1 : ℕ) k) + 1 ≠ 0
          omega
        simp only [staircaseSrc, hne, ↓reduceDIte]
        congr 1
        have hsub : (crossRightIdx p).val - 1 = (crossLeftIdx p).val := by
          change (p.1.2 : ℕ) - ((p.1.1 : ℕ) - min (p.1.1 : ℕ) k) + 1 - 1 =
            (p.1.2 : ℕ) - ((p.1.1 : ℕ) - min (p.1.1 : ℕ) k)
          omega
        simpa [hsub] using crossColAt_crossLeftIdx p
      have hT : y₁ (.vEdge p) = y₂ (.vEdge p) := h (.vEdge p) (Or.inr rfl)
      by_cases hdown : (p.1.1 : ℕ) + 1 < n ∧ (p.1.1 : ℕ) + 1 ≤ (p.1.2 : ℕ) + k
      · dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hdown), dite_eq_left_of_eq_true (eq_true hdown)]
        let pNext : CrossPair n k :=
          ⟨(⟨(p.1.1 : ℕ) + 1, hdown.1⟩, p.1.2), by
            have hml : (p.1.2 : ℕ) < (p.1.1 : ℕ) := p.2.1
            exact ⟨by change (p.1.2 : ℕ) < (p.1.1 : ℕ) + 1; omega, hdown.2⟩⟩
        have hB : y₁ (.vEdge pNext) = y₂ (.vEdge pNext) := by
          refine h (.vEdge pNext) (Or.inl ?_)
          have hne1 : ¬((pNext.1.2 : ℕ) + 1 = (pNext.1.1 : ℕ)) := by
            have hml : (p.1.2 : ℕ) < (p.1.1 : ℕ) := p.2.1
            change ¬((p.1.2 : ℕ) + 1 = (p.1.1 : ℕ) + 1)
            omega
          simp only [staircaseSrc, hne1, ↓reduceDIte]
          congr 1
        rw [hL, hR, hT, hB]
      · dsimp only
        rw [dite_eq_right_of_eq_false (eq_false hdown),
          dite_eq_right_of_eq_false (eq_false hdown), hL, hR, hT]
    | ctrl c =>
      dsimp only
      have hL : y₁ (.hSeg c.1 ⟨min (c.1 : ℕ) k, by omega⟩) =
          y₂ (.hSeg c.1 ⟨min (c.1 : ℕ) k, by omega⟩) := by
        refine h (.hSeg c.1 ⟨min (c.1 : ℕ) k, by omega⟩) (Or.inr ?_)
        simp [staircaseTgt, c.2]
      have hR : y₁ (.hOut c) = y₂ (.hOut c) := h (.hOut c) (Or.inl rfl)
      let pDown : CrossPair n k :=
        ⟨(⟨(c.1 : ℕ) + 1, c.2.1⟩, c.1),
          ⟨by change (c.1 : ℕ) < (c.1 : ℕ) + 1; omega,
           by change (c.1 : ℕ) + 1 ≤ (c.1 : ℕ) + k; exact Nat.add_le_add_left c.2.2 _⟩⟩
      have hB : y₁ (.vEdge pDown) = y₂ (.vEdge pDown) := by
        refine h (.vEdge pDown) (Or.inl ?_)
        simp [staircaseSrc, pDown]
      rw [hL, hR, hB]
    | rightEnd l =>
      have hIn : y₁ (rightEndEdge l) = y₂ (rightEndEdge l) := by
        refine h (rightEndEdge l) (Or.inr ?_)
        unfold rightEndEdge
        by_cases hc : (l : ℕ) + 1 < n ∧ 1 ≤ k
        · simp [hc, staircaseTgt]
        · simp [hc, staircaseTgt]
      simp only [hIn]

/-- Dense staircase tensor network for general T-QUDO / QUDO / QUBO (`k = n - 1`,
`main.tex:248-278`). -/
noncomputable def denseStaircaseTN {n d : ℕ}
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (r : Fin n) (j : Fin d) :
    TensorNetwork ℝ (Fin d) (StaircaseVertex n (n - 1)) (StaircaseEdge n (n - 1)) :=
  staircaseTN (n - 1) Qhat τ r j

/-! ### Graph-Theoretic Properties: Looplessness, Degree ≤ 4, and Cut Width -/

/-- The staircase tensor network is loopless. -/
theorem staircaseTN_loopless {n d : ℕ} (k : ℕ)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (r : Fin n) (j : Fin d) :
    (staircaseTN k Qhat τ r j).Loopless := by
  intro e hEq
  cases e with
  | hInit l =>
    dsimp only [staircaseTN, staircaseSrc, staircaseTgt] at hEq
    cases hEq
  | hSeg l t =>
    dsimp only [staircaseTN, staircaseSrc, staircaseTgt] at hEq
    split_ifs at hEq
    injection hEq with hp
    have hm := congrArg (fun p : CrossPair n k ↦ (p.1.2 : ℕ)) hp
    change (l : ℕ) - min (l : ℕ) k + (t.val - 1) = (l : ℕ) - min (l : ℕ) k + t.val at hm
    omega
  | hOut c =>
    dsimp only [staircaseTN, staircaseSrc, staircaseTgt] at hEq
    cases hEq
  | vEdge p =>
    dsimp only [staircaseTN, staircaseSrc, staircaseTgt] at hEq
    split_ifs at hEq
    injection hEq with hp
    have hl := congrArg (fun q : CrossPair n k ↦ (q.1.1 : ℕ)) hp
    change (p.1.1 : ℕ) - 1 = (p.1.1 : ℕ) at hl
    have hml : (p.1.2 : ℕ) < (p.1.1 : ℕ) := p.2.1
    omega

/-- Every vertex in the staircase tensor network has degree at most `4`, matching the
order-`≤ 4` elementary tensors of Appendix A (`main.tex:104, 575, 594-679`). -/
theorem staircaseTN_maxDegreeLE_four {n d : ℕ} (k : ℕ)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (r : Fin n) (j : Fin d) :
    (staircaseTN k Qhat τ r j).MaxDegreeLE 4 := by
  classical
  intro v
  have hbound : ∀ (S : Finset (StaircaseEdge n k)),
      ((staircaseTN k Qhat τ r j).incidenceSet v ⊆ (S : Set (StaircaseEdge n k))) →
      S.card ≤ 4 →
      ((staircaseTN k Qhat τ r j).incidenceSet v).ncard ≤ 4 := by
    intro S hsub hcard
    exact (Set.ncard_le_ncard hsub S.finite_toSet).trans
      (by simpa [Set.ncard_coe_finset] using hcard)
  cases v with
  | plus l =>
    refine hbound {.hInit l} ?_ (by simp)
    intro e he
    rcases he with hs | ht
    · cases e with
      | hInit l' =>
        dsimp only [staircaseTN, staircaseSrc] at hs
        injection hs with h; subst h; simp
      | hSeg l' t =>
        dsimp only [staircaseTN, staircaseSrc] at hs; split_ifs at hs
      | hOut c =>
        dsimp only [staircaseTN, staircaseSrc] at hs; cases hs
      | vEdge p =>
        dsimp only [staircaseTN, staircaseSrc] at hs; split_ifs at hs
    · cases e with
      | hInit l' =>
        dsimp only [staircaseTN, staircaseTgt] at ht; cases ht
      | hSeg l' t =>
        dsimp only [staircaseTN, staircaseTgt] at ht; split_ifs at ht
      | hOut c =>
        dsimp only [staircaseTN, staircaseTgt] at ht; cases ht
      | vEdge p =>
        dsimp only [staircaseTN, staircaseTgt] at ht; cases ht
  | diag l =>
    refine hbound {.hInit l, .hSeg l ⟨0, by omega⟩} ?_ (by
      exact (Finset.card_insert_le _ _).trans (by simp))
    intro e he
    rcases he with hs | ht
    · cases e with
      | hInit l' =>
        dsimp only [staircaseTN, staircaseSrc] at hs; cases hs
      | hSeg l' t =>
        dsimp only [staircaseTN, staircaseSrc] at hs
        split_ifs at hs with ht0
        injection hs with hl; subst hl
        have htEq : t = ⟨0, by omega⟩ := Fin.ext ht0
        rw [htEq]; simp
      | hOut c =>
        dsimp only [staircaseTN, staircaseSrc] at hs; cases hs
      | vEdge p =>
        dsimp only [staircaseTN, staircaseSrc] at hs; split_ifs at hs
    · cases e with
      | hInit l' =>
        dsimp only [staircaseTN, staircaseTgt] at ht
        injection ht with hl; subst hl; simp
      | hSeg l' t =>
        dsimp only [staircaseTN, staircaseTgt] at ht; split_ifs at ht
      | hOut c =>
        dsimp only [staircaseTN, staircaseTgt] at ht; cases ht
      | vEdge p =>
        dsimp only [staircaseTN, staircaseTgt] at ht; cases ht
  | rightEnd l =>
    refine hbound {rightEndEdge l} ?_ (by simp)
    intro e he
    rcases he with hs | ht
    · cases e with
      | hInit l' =>
        dsimp only [staircaseTN, staircaseSrc] at hs; cases hs
      | hSeg l' t =>
        dsimp only [staircaseTN, staircaseSrc] at hs; split_ifs at hs
      | hOut c =>
        dsimp only [staircaseTN, staircaseSrc] at hs; cases hs
      | vEdge p =>
        dsimp only [staircaseTN, staircaseSrc] at hs; split_ifs at hs
    · cases e with
      | hInit l' =>
        dsimp only [staircaseTN, staircaseTgt] at ht; cases ht
      | hSeg l' t =>
        dsimp only [staircaseTN, staircaseTgt] at ht
        split_ifs at ht with hlt hc
        injection ht with hl; subst hl
        simp only [Finset.mem_coe, Finset.mem_singleton, rightEndEdge, hc, ↓reduceDIte]
        congr 1; apply Fin.ext; change t.val = min (l' : ℕ) k; omega
      | hOut c =>
        dsimp only [staircaseTN, staircaseTgt] at ht
        injection ht with hl
        simp only [Finset.mem_coe, Finset.mem_singleton, rightEndEdge]
        have hc : (l : ℕ) + 1 < n ∧ 1 ≤ k := hl ▸ c.2
        rw [dite_eq_left_of_eq_true (eq_true hc)]
        congr 1; exact Subtype.ext hl
      | vEdge p =>
        dsimp only [staircaseTN, staircaseTgt] at ht; cases ht
  | ctrl c =>
    let pDown : CrossPair n k :=
      ⟨(⟨(c.1 : ℕ) + 1, c.2.1⟩, c.1),
        ⟨by change (c.1 : ℕ) < (c.1 : ℕ) + 1; omega,
         by change (c.1 : ℕ) + 1 ≤ (c.1 : ℕ) + k; exact Nat.add_le_add_left c.2.2 _⟩⟩
    refine hbound {.hSeg c.1 ⟨min (c.1 : ℕ) k, by omega⟩, .hOut c, .vEdge pDown} ?_ (by
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1))
    intro e he
    rcases he with hs | ht
    · cases e with
      | hInit l' =>
        dsimp only [staircaseTN, staircaseSrc] at hs; cases hs
      | hSeg l' t =>
        dsimp only [staircaseTN, staircaseSrc] at hs; split_ifs at hs
      | hOut c' =>
        dsimp only [staircaseTN, staircaseSrc] at hs
        injection hs with hc; subst hc; simp
      | vEdge p =>
        dsimp only [staircaseTN, staircaseSrc] at hs
        split_ifs at hs with h1
        injection hs with hc
        have hm : p.1.2 = c.1 := congrArg Subtype.val hc
        have hpEq : p = pDown := by
          apply Subtype.ext; refine Prod.ext (Fin.ext ?_) hm
          change (p.1.1 : ℕ) = (c.1 : ℕ) + 1; rw [← h1, hm]
        rw [hpEq]; simp
    · cases e with
      | hInit l' =>
        dsimp only [staircaseTN, staircaseTgt] at ht; cases ht
      | hSeg l' t =>
        dsimp only [staircaseTN, staircaseTgt] at ht
        split_ifs at ht with hlt hc
        injection ht with hcEq
        have hl : l' = c.1 := congrArg Subtype.val hcEq
        subst hl
        have htEq : t = ⟨min (c.1 : ℕ) k, by omega⟩ := by
          apply Fin.ext; change t.val = min (c.1 : ℕ) k; omega
        rw [htEq]; simp
      | hOut c' =>
        dsimp only [staircaseTN, staircaseTgt] at ht; cases ht
      | vEdge p =>
        dsimp only [staircaseTN, staircaseTgt] at ht; cases ht
  | cross p =>
    let Sbase : Finset (StaircaseEdge n k) :=
      {.hSeg p.1.1 (crossLeftIdx p), .hSeg p.1.1 (crossRightIdx p), .vEdge p}
    let S : Finset (StaircaseEdge n k) :=
      if hdown : (p.1.1 : ℕ) + 1 < n ∧ (p.1.1 : ℕ) + 1 ≤ (p.1.2 : ℕ) + k then
        insert (.vEdge ⟨(⟨(p.1.1 : ℕ) + 1, hdown.1⟩, p.1.2), by
          have hml : (p.1.2 : ℕ) < (p.1.1 : ℕ) := p.2.1
          exact ⟨by change (p.1.2 : ℕ) < (p.1.1 : ℕ) + 1; omega, hdown.2⟩⟩) Sbase
      else Sbase
    have hSbase : Sbase.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    have hScard : S.card ≤ 4 := by
      dsimp only [S]
      split_ifs
      · exact (Finset.card_insert_le _ _).trans (by omega)
      · omega
    refine hbound S ?_ hScard
    intro e he
    rcases he with hs | ht
    · cases e with
      | hInit l' =>
        dsimp only [staircaseTN, staircaseSrc] at hs; cases hs
      | hSeg l' t =>
        dsimp only [staircaseTN, staircaseSrc] at hs
        split_ifs at hs with ht0
        injection hs with hp
        have hl : l' = p.1.1 := congrArg (fun q : CrossPair n k ↦ q.1.1) hp
        have hm := congrArg (fun q : CrossPair n k ↦ (q.1.2 : ℕ)) hp
        subst hl
        have htEq : t = crossRightIdx p := by
          apply Fin.ext
          change t.val = (p.1.2 : ℕ) - ((p.1.1 : ℕ) - min (p.1.1 : ℕ) k) + 1
          change (p.1.1 : ℕ) - min (p.1.1 : ℕ) k + (t.val - 1) = (p.1.2 : ℕ) at hm
          omega
        rw [htEq]
        have hmem : StaircaseEdge.hSeg p.1.1 (crossRightIdx p) ∈ Sbase := by simp [Sbase]
        dsimp only [S]; split_ifs
        · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hmem)
        · exact Finset.mem_coe.mpr hmem
      | hOut c =>
        dsimp only [staircaseTN, staircaseSrc] at hs; cases hs
      | vEdge q =>
        dsimp only [staircaseTN, staircaseSrc] at hs
        split_ifs at hs with h1
        injection hs with hp
        have hl := congrArg (fun x : CrossPair n k ↦ (x.1.1 : ℕ)) hp
        have hm := congrArg (fun x : CrossPair n k ↦ x.1.2) hp
        change q.1.2 = p.1.2 at hm
        change (q.1.1 : ℕ) - 1 = (p.1.1 : ℕ) at hl
        have hq1 : (q.1.2 : ℕ) < (q.1.1 : ℕ) := q.2.1
        have hq2 : (q.1.1 : ℕ) ≤ (q.1.2 : ℕ) + k := q.2.2
        have hdown : (p.1.1 : ℕ) + 1 < n ∧ (p.1.1 : ℕ) + 1 ≤ (p.1.2 : ℕ) + k := by
          rw [← hm]; omega
        dsimp only [S]; rw [dite_eq_left_of_eq_true (eq_true hdown)]
        have hqEq : q = ⟨(⟨(p.1.1 : ℕ) + 1, hdown.1⟩, p.1.2), by
            have hml : (p.1.2 : ℕ) < (p.1.1 : ℕ) := p.2.1
            exact ⟨by change (p.1.2 : ℕ) < (p.1.1 : ℕ) + 1; omega, hdown.2⟩⟩ := by
          apply Subtype.ext; refine Prod.ext (Fin.ext ?_) hm
          change (q.1.1 : ℕ) = (p.1.1 : ℕ) + 1; omega
        rw [hqEq]; simp
    · cases e with
      | hInit l' =>
        dsimp only [staircaseTN, staircaseTgt] at ht; cases ht
      | hSeg l' t =>
        dsimp only [staircaseTN, staircaseTgt] at ht
        split_ifs at ht with hlt hc
        injection ht with hp
        have hl : l' = p.1.1 := congrArg (fun q : CrossPair n k ↦ q.1.1) hp
        have hm := congrArg (fun q : CrossPair n k ↦ (q.1.2 : ℕ)) hp
        subst hl
        have htEq : t = crossLeftIdx p := by
          apply Fin.ext
          change t.val = (p.1.2 : ℕ) - ((p.1.1 : ℕ) - min (p.1.1 : ℕ) k)
          change (p.1.1 : ℕ) - min (p.1.1 : ℕ) k + t.val = (p.1.2 : ℕ) at hm
          omega
        rw [htEq]
        have hmem : StaircaseEdge.hSeg p.1.1 (crossLeftIdx p) ∈ Sbase := by simp [Sbase]
        dsimp only [S]; split_ifs
        · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hmem)
        · exact Finset.mem_coe.mpr hmem
      | hOut c =>
        dsimp only [staircaseTN, staircaseTgt] at ht; cases ht
      | vEdge q =>
        dsimp only [staircaseTN, staircaseTgt] at ht
        injection ht with hqp; subst hqp
        have hmem : StaircaseEdge.vEdge q ∈ Sbase := by simp [Sbase]
        dsimp only [S]; split_ifs
        · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hmem)
        · exact Finset.mem_coe.mpr hmem

/-- Vertical row-cut cardinality (`main.tex:304, 355`): in the $k$-neighbors staircase
tensor network, the `Multigraph.edgeCut` separating rows `< cut` from rows `≥ cut`
(`cut < n`) has exact cardinality `min cut k` (hence `≤ k`, and `= cut ≤ n - 1` for the
dense staircase `k = n - 1`). -/
theorem staircaseTN_rowCut_ncard {n d : ℕ} (k : ℕ)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (r : Fin n) (j : Fin d)
    {cut : ℕ} (hcut : cut < n) :
    ((staircaseTN k Qhat τ r j).edgeCut {v | vertexRow v < cut}).ncard = min cut k := by
  classical
  have hrowSrc : ∀ e : StaircaseEdge n k,
      vertexRow ((staircaseTN k Qhat τ r j).src e) =
        match e with
        | .hInit l => l.val
        | .hSeg l _ => l.val
        | .hOut c => c.1.val
        | .vEdge p => (p.1.1 : ℕ) - 1 := by
    intro e
    cases e with
    | hInit l => rfl
    | hSeg l t =>
      dsimp only [staircaseTN, staircaseSrc]; split_ifs <;> rfl
    | hOut c => rfl
    | vEdge p =>
      dsimp only [staircaseTN, staircaseSrc]
      split_ifs with h1
      · change (p.1.2 : ℕ) = (p.1.1 : ℕ) - 1; omega
      · rfl
  have hrowTgt : ∀ e : StaircaseEdge n k,
      vertexRow ((staircaseTN k Qhat τ r j).tgt e) =
        match e with
        | .hInit l => l.val
        | .hSeg l _ => l.val
        | .hOut c => c.1.val
        | .vEdge p => (p.1.1 : ℕ) := by
    intro e
    cases e with
    | hInit l => rfl
    | hSeg l t =>
      dsimp only [staircaseTN, staircaseTgt]; split_ifs <;> rfl
    | hOut c => rfl
    | vEdge p => rfl
  let f : Fin (min cut k) → StaircaseEdge n k :=
    fun s ↦ .vEdge (crossColAt ⟨cut, hcut⟩ s.val s.isLt)
  have hcutEq : (staircaseTN k Qhat τ r j).edgeCut {v | vertexRow v < cut} = Set.range f := by
    ext e
    simp only [Multigraph.mem_edgeCut, Set.mem_ofPred_eq, hrowSrc, hrowTgt, Set.mem_range]
    cases e with
    | hInit l =>
      dsimp only
      exact ⟨fun h ↦ absurd Iff.rfl h, fun ⟨_, hs⟩ ↦ by cases hs⟩
    | hSeg l t =>
      dsimp only
      exact ⟨fun h ↦ absurd Iff.rfl h, fun ⟨_, hs⟩ ↦ by cases hs⟩
    | hOut c =>
      dsimp only
      exact ⟨fun h ↦ absurd Iff.rfl h, fun ⟨_, hs⟩ ↦ by cases hs⟩
    | vEdge p =>
      dsimp only
      have hml : (p.1.2 : ℕ) < (p.1.1 : ℕ) := p.2.1
      have hle : (p.1.1 : ℕ) ≤ (p.1.2 : ℕ) + k := p.2.2
      constructor
      · intro hne
        have hpRow : (p.1.1 : ℕ) = cut := by omega
        let s : Fin (min cut k) := ⟨(p.1.2 : ℕ) - (cut - min cut k), by omega⟩
        refine ⟨s, ?_⟩
        dsimp only [f]
        congr 1
        apply Subtype.ext
        refine Prod.ext (Fin.ext hpRow.symm) (Fin.ext ?_)
        change cut - min cut k + ((p.1.2 : ℕ) - (cut - min cut k)) = (p.1.2 : ℕ)
        omega
      · rintro ⟨s, hs⟩
        injection hs with hp
        have hpRow : (p.1.1 : ℕ) = cut :=
          (congrArg (fun q : CrossPair n k ↦ (q.1.1 : ℕ)) hp).symm
        rw [hpRow]
        have hpos : 0 < cut := by omega
        have h1 : cut - 1 < cut := by omega
        simp [h1]
  have hfInj : Function.Injective f := by
    intro s₁ s₂ hEq
    injection hEq with hp
    have hm := congrArg (fun q : CrossPair n k ↦ (q.1.2 : ℕ)) hp
    change cut - min cut k + s₁.val = cut - min cut k + s₂.val at hm
    exact Fin.ext (by omega)
  rw [hcutEq, Set.ncard_range_of_injective hfInj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### Exact Contraction Identity (`staircaseTN_contraction`) -/

/-- Canonical edge assignment induced by a variable configuration `x : Config n d`:
every horizontal edge on row `l` carries `x l` and every vertical edge in column `m`
carries `x m`. -/
private def embedConfig {n d : ℕ} (k : ℕ) (x : Config n d) : StaircaseEdge n k → Fin d
  | .hInit l => x l
  | .hSeg l _ => x l
  | .hOut c => x c.1
  | .vEdge p => x p.1.2

private theorem embedConfig_injective {n d : ℕ} (k : ℕ) :
    Function.Injective (embedConfig (n := n) (d := d) k) := by
  intro x₁ x₂ hEq
  funext l
  exact congrFun hEq (.hInit l)

private theorem prod_staircaseTN_eq_zero_of_not_embed {n d : ℕ} (k : ℕ)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (r : Fin n) (j : Fin d)
    (y : StaircaseEdge n k → Fin d)
    (hne : ∏ v : StaircaseVertex n k, (staircaseTN k Qhat τ r j).tensor v y ≠ 0) :
    y = embedConfig k (fun l ↦ y (.hInit l)) ∧ y (.hInit r) = j := by
  have hv : ∀ v : StaircaseVertex n k, (staircaseTN k Qhat τ r j).tensor v y ≠ 0 := by
    intro v hv0
    exact hne (Finset.prod_eq_zero (Finset.mem_univ v) hv0)
  have hSegZero : ∀ l : Fin n, y (.hSeg l ⟨0, by omega⟩) = y (.hInit l) := by
    intro l
    have h := hv (.diag l)
    change diagEvolTensorTqudo Qhat τ l (y (.hInit l)) (y (.hSeg l ⟨0, by omega⟩)) ≠ 0 at h
    rw [diagEvolTensorTqudo_apply] at h
    by_contra hne0
    exact h (ite_eq_right fun hEq ↦ absurd hEq hne0)
  have hSegAll : ∀ (l : Fin n) (t : Fin (min (l : ℕ) k + 1)), y (.hSeg l t) = y (.hInit l) := by
    intro l ⟨t, ht⟩
    induction t with
    | zero => exact hSegZero l
    | succ s ih =>
      have hs : s < min (l : ℕ) k := by omega
      let p : CrossPair n k := crossColAt l s hs
      have hp1 : p.1.1 = l := rfl
      have hL : crossLeftIdx p = ⟨s, by omega⟩ := by
        apply Fin.ext
        change (l : ℕ) - min (l : ℕ) k + s - ((l : ℕ) - min (l : ℕ) k) = s
        omega
      have hR : crossRightIdx p = ⟨s + 1, ht⟩ := by
        apply Fin.ext
        change (l : ℕ) - min (l : ℕ) k + s - ((l : ℕ) - min (l : ℕ) k) + 1 = s + 1
        omega
      have hc := hv (.cross p)
      have hstep : y (.hSeg p.1.1 (crossRightIdx p)) = y (.hSeg p.1.1 (crossLeftIdx p)) := by
        dsimp only [staircaseTN] at hc
        by_cases hdown : (p.1.1 : ℕ) + 1 < n ∧ (p.1.1 : ℕ) + 1 ≤ (p.1.2 : ℕ) + k
        · rw [dite_eq_left_of_eq_true (eq_true hdown), crossEvolTensorTqudo_apply] at hc
          by_contra hneR
          exact hc (ite_eq_right fun h ↦ absurd h.2 hneR)
        · rw [dite_eq_right_of_eq_false (eq_false hdown), lastRowCrossTensorTqudo_apply] at hc
          by_contra hneR
          exact hc (ite_eq_right fun h ↦ absurd h hneR)
      have hEq : y (.hSeg l ⟨s + 1, ht⟩) = y (.hSeg l ⟨s, by omega⟩) := by
        rw [hL, hR] at hstep
        exact hstep
      exact hEq.trans (ih (by omega))
  have hOutAll : ∀ c : CtrlRow n k, y (.hOut c) = y (.hInit c.1) := by
    intro c
    have hc := hv (.ctrl c)
    dsimp only [staircaseTN] at hc
    rw [controlTensor_apply] at hc
    have hEq : y (.hOut c) = y (.hSeg c.1 ⟨min (c.1 : ℕ) k, by omega⟩) := by
      by_contra hneO
      exact hc (ite_eq_right fun h ↦ absurd h.1 hneO)
    exact hEq.trans (hSegAll c.1 ⟨min (c.1 : ℕ) k, by omega⟩)
  have hVert : ∀ (gap : ℕ) (p : CrossPair n k),
      (p.1.1 : ℕ) - (p.1.2 : ℕ) = gap + 1 → y (.vEdge p) = y (.hInit p.1.2) := by
    intro gap
    induction gap with
    | zero =>
      intro p hgap
      have h1 : (p.1.1 : ℕ) = (p.1.2 : ℕ) + 1 := by
        have hml : (p.1.2 : ℕ) < (p.1.1 : ℕ) := p.2.1; omega
      let c : CtrlRow n k := ⟨p.1.2, by omega, by
        have hle : (p.1.1 : ℕ) ≤ (p.1.2 : ℕ) + k := p.2.2; omega⟩
      have hc := hv (.ctrl c)
      dsimp only [staircaseTN] at hc
      rw [controlTensor_apply] at hc
      let pDown : CrossPair n k :=
        ⟨(⟨(c.1 : ℕ) + 1, c.2.1⟩, c.1),
          ⟨by change (c.1 : ℕ) < (c.1 : ℕ) + 1; omega,
           by change (c.1 : ℕ) + 1 ≤ (c.1 : ℕ) + k; exact Nat.add_le_add_left c.2.2 _⟩⟩
      have hpEq : pDown = p := by
        apply Subtype.ext; exact Prod.ext (Fin.ext h1.symm) rfl
      have hEq : y (.vEdge pDown) = y (.hSeg c.1 ⟨min (c.1 : ℕ) k, by omega⟩) := by
        by_contra hneV
        exact hc (ite_eq_right fun h ↦ absurd h.2 hneV)
      rw [hpEq] at hEq
      exact hEq.trans (hSegAll p.1.2 ⟨min (p.1.2 : ℕ) k, by omega⟩)
    | succ g ih =>
      intro p hgap
      have hml : (p.1.2 : ℕ) < (p.1.1 : ℕ) := p.2.1
      have hle : (p.1.1 : ℕ) ≤ (p.1.2 : ℕ) + k := p.2.2
      let pPrev : CrossPair n k :=
        ⟨(⟨(p.1.1 : ℕ) - 1, by omega⟩, p.1.2), by
          refine ⟨?_, ?_⟩
          · change (p.1.2 : ℕ) < (p.1.1 : ℕ) - 1; omega
          · change (p.1.1 : ℕ) - 1 ≤ (p.1.2 : ℕ) + k; omega⟩
      have hdown : (pPrev.1.1 : ℕ) + 1 < n ∧ (pPrev.1.1 : ℕ) + 1 ≤ (pPrev.1.2 : ℕ) + k := by
        change ((p.1.1 : ℕ) - 1) + 1 < n ∧ ((p.1.1 : ℕ) - 1) + 1 ≤ (p.1.2 : ℕ) + k
        omega
      have hc := hv (.cross pPrev)
      dsimp only [staircaseTN] at hc
      rw [dite_eq_left_of_eq_true (eq_true hdown), crossEvolTensorTqudo_apply] at hc
      let pNext : CrossPair n k :=
        ⟨(⟨(pPrev.1.1 : ℕ) + 1, hdown.1⟩, pPrev.1.2), by
          have hml' : (pPrev.1.2 : ℕ) < (pPrev.1.1 : ℕ) := pPrev.2.1
          exact ⟨by change (pPrev.1.2 : ℕ) < (pPrev.1.1 : ℕ) + 1; omega, hdown.2⟩⟩
      have hpEq : pNext = p := by
        apply Subtype.ext; refine Prod.ext (Fin.ext ?_) rfl
        change (p.1.1 : ℕ) - 1 + 1 = (p.1.1 : ℕ); omega
      have hEq : y (.vEdge pNext) = y (.vEdge pPrev) := by
        by_contra hneV
        exact hc (ite_eq_right fun h ↦ absurd h.1 hneV)
      rw [hpEq] at hEq
      have hgapPrev : (pPrev.1.1 : ℕ) - (pPrev.1.2 : ℕ) = g + 1 := by
        change (p.1.1 : ℕ) - 1 - (p.1.2 : ℕ) = g + 1; omega
      exact hEq.trans (ih pPrev hgapPrev)
  have hEmbed : y = embedConfig k (fun l ↦ y (.hInit l)) := by
    funext e
    cases e with
    | hInit l => rfl
    | hSeg l t => exact hSegAll l t
    | hOut c => exact hOutAll c
    | vEdge p =>
      have hml : (p.1.2 : ℕ) < (p.1.1 : ℕ) := p.2.1
      exact hVert ((p.1.1 : ℕ) - (p.1.2 : ℕ) - 1) p (by omega)
  have hClamp : y (.hInit r) = j := by
    have hr := hv (.rightEnd r)
    dsimp only [staircaseTN] at hr
    simp only [↓reduceIte] at hr
    have hIn : y (rightEndEdge r) = j := by
      by_contra hneJ
      exact hr (ite_eq_right fun h ↦ absurd h hneJ)
    have hInInit : y (rightEndEdge r) = y (.hInit r) := by
      unfold rightEndEdge
      split_ifs
      · exact hOutAll _
      · exact hSegAll _ _
    exact hInInit.symm.trans hIn
  exact ⟨hEmbed, hClamp⟩

private theorem prod_staircaseTN_embed {n d : ℕ} (k : ℕ)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (r : Fin n) (j : Fin d)
    (x : Config n d) (hxr : x r = j) :
    ∏ v : StaircaseVertex n k, (staircaseTN k Qhat τ r j).tensor v (embedConfig k x) =
      Real.exp (-τ * kNeighborTqudoCost k Qhat x) := by
  classical
  rw [← (staircaseVertexEquiv n k).symm.prod_comp]
  simp only [Fintype.prod_sum_type, staircaseVertexEquiv, Equiv.coe_fn_symm_mk]
  have hPlus : ∏ l : Fin n,
      (staircaseTN k Qhat τ r j).tensor (.plus l) (embedConfig k x) = 1 :=
    Finset.prod_eq_one fun l _ ↦ by simp [staircaseTN, plusTensor_apply]
  have hCtrl : ∏ c : CtrlRow n k,
      (staircaseTN k Qhat τ r j).tensor (.ctrl c) (embedConfig k x) = 1 :=
    Finset.prod_eq_one fun c _ ↦ by
      simp [staircaseTN, controlTensor_apply, embedConfig]
  have hRight : ∏ l : Fin n,
      (staircaseTN k Qhat τ r j).tensor (.rightEnd l) (embedConfig k x) = 1 :=
    Finset.prod_eq_one fun l _ ↦ by
      dsimp only [staircaseTN]
      have hIn : embedConfig k x (rightEndEdge l) = x l := by
        unfold rightEndEdge; split_ifs <;> rfl
      rw [hIn]
      by_cases hlr : l = r
      · subst hlr; simp [hxr]
      · simp [hlr, partialTracePlusTensor_apply]
  have hDiag : ∏ l : Fin n,
      (staircaseTN k Qhat τ r j).tensor (.diag l) (embedConfig k x) =
      ∏ l : Fin n, Real.exp (-τ * Qhat l l (x l) (x l)) := by
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    simp [staircaseTN, diagEvolTensorTqudo_apply, phiDiagTqudo_eq, embedConfig]
  have hCross : ∏ p : CrossPair n k,
      (staircaseTN k Qhat τ r j).tensor (.cross p) (embedConfig k x) =
      ∏ p : CrossPair n k, Real.exp (-τ * Qhat p.1.2 p.1.1 (x p.1.2) (x p.1.1)) := by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    dsimp only [staircaseTN]
    split_ifs
    · simp [crossEvolTensorTqudo_apply, phiCrossTqudo_eq, embedConfig]
    · simp [lastRowCrossTensorTqudo_apply, phiCrossTqudo_eq, transposeQhat, embedConfig]
  rw [hPlus, hCtrl, hRight, hDiag, hCross, one_mul, mul_one, mul_one]
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  rw [kNeighborTqudoCost_eq_sum, Finset.mul_sum]
  have hSplit :
      ∑ i : Fin n, -τ *
          ∑ j' ∈ Finset.univ.filter (fun j' : Fin n ↦ i ≤ j' ∧ (j' : ℕ) ≤ (i : ℕ) + k),
            Qhat i j' (x i) (x j') =
      (∑ i : Fin n, -τ * Qhat i i (x i) (x i)) +
      ∑ i : Fin n, ∑ j' ∈ Finset.univ.filter (fun j' : Fin n ↦ i < j' ∧ (j' : ℕ) ≤ (i : ℕ) + k),
        -τ * Qhat i j' (x i) (x j') := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    have hdisj : i ∉ Finset.univ.filter (fun j' : Fin n ↦ i < j' ∧ (j' : ℕ) ≤ (i : ℕ) + k) := by
      simp
    have hins :
        insert i (Finset.univ.filter (fun j' : Fin n ↦ i < j' ∧ (j' : ℕ) ≤ (i : ℕ) + k)) =
        Finset.univ.filter (fun j' : Fin n ↦ i ≤ j' ∧ (j' : ℕ) ≤ (i : ℕ) + k) := by
      ext j'
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨hlt, hle⟩)
        · exact ⟨le_rfl, Nat.le_add_right _ _⟩
        · exact ⟨le_of_lt hlt, hle⟩
      · rintro ⟨hle, hk'⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt, hk'⟩
    rw [← hins, Finset.sum_insert hdisj]
  rw [hSplit]
  congr 1
  have hSigma :
      ∑ p : CrossPair n k, -τ * Qhat p.1.2 p.1.1 (x p.1.2) (x p.1.1) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2 ∧ (q.2 : ℕ) ≤ (q.1 : ℕ) + k),
        -τ * Qhat q.1 q.2 (x q.1) (x q.2) := by
    refine Finset.sum_bij (fun p _ ↦ (p.1.2, p.1.1)) ?_ ?_ ?_ ?_
    · intro p _; simp [p.2.1, p.2.2]
    · intro p₁ _ p₂ _ hEq
      simp only [Prod.mk.injEq] at hEq
      exact Subtype.ext (Prod.ext hEq.2 hEq.1)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨⟨(q.2, q.1), hq.1, hq.2⟩, Finset.mem_univ _, rfl⟩
    · intro p _; rfl
  rw [hSigma, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]

/-- Exact contraction identity for the $k$-neighbors staircase tensor network
(`main.tex:270, 334-336, 363`): contracting `staircaseTN k Qhat τ r j` equals the exact
MeLoCoToN marginal `ω^r_j(τ)` for `kNeighborTqudoCost k Qhat`. -/
theorem staircaseTN_contraction {n d : ℕ} (k : ℕ)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (r : Fin n) (j : Fin d) :
    (staircaseTN k Qhat τ r j).contraction =
      marginalWeight (kNeighborTqudoCost k Qhat) τ r j := by
  classical
  rw [TensorNetwork.contraction, marginalWeight_eq_sum]
  let img : Finset (StaircaseEdge n k → Fin d) :=
    (Finset.univ.filter (fun x : Config n d ↦ x r = j)).image (embedConfig k)
  have hsub :
      ∑ y : StaircaseEdge n k → Fin d,
        ∏ v : StaircaseVertex n k, (staircaseTN k Qhat τ r j).tensor v y =
      ∑ y ∈ img,
        ∏ v : StaircaseVertex n k, (staircaseTN k Qhat τ r j).tensor v y := by
    symm
    refine Finset.sum_subset (Finset.subset_univ img) fun y _ hyNot ↦ ?_
    by_contra hne
    obtain ⟨hEmb, hClamp⟩ := prod_staircaseTN_eq_zero_of_not_embed k Qhat τ r j y hne
    apply hyNot
    refine Finset.mem_image.mpr ⟨fun l ↦ y (.hInit l), ?_, hEmb.symm⟩
    simp [hClamp]
  rw [hsub, Finset.sum_image (fun x₁ _ x₂ _ h ↦ embedConfig_injective k h)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact prod_staircaseTN_embed k Qhat τ r j x hx

/-- Exact contraction identity for $k$-neighbors QUDO (`main.tex:315, 334-336`). -/
theorem kNeighborStaircaseTN_qudo_contraction {n d : ℕ} (k : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) (τ : ℝ) (r : Fin n) (j : Fin d) :
    (staircaseTN k (qudoToTqudo Q D) τ r j).contraction =
      marginalWeight (kNeighborQudoCost k Q D) τ r j := by
  rw [staircaseTN_contraction]
  simp_rw [marginalWeight_eq_sum, kNeighborQudoCost_eq_kNeighborTqudoCost]

/-- Exact contraction identity for the general dense staircase tensor network on T-QUDO
(`main.tex:270, 363`). -/
theorem denseStaircaseTN_contraction {n d : ℕ}
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (r : Fin n) (j : Fin d) :
    (denseStaircaseTN Qhat τ r j).contraction = marginalWeight (tqudoCost Qhat) τ r j := by
  unfold denseStaircaseTN
  rw [staircaseTN_contraction]
  simp_rw [marginalWeight_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 2
  rw [kNeighborTqudoCost_eq_sum, tqudoCost_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro _
  omega

/-- Exact contraction identity for the general dense staircase tensor network on QUDO
(`main.tex:125, 250-272`). -/
theorem denseStaircaseTN_qudo_contraction {n d : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) (τ : ℝ) (r : Fin n) (j : Fin d) :
    (denseStaircaseTN (qudoToTqudo Q D) τ r j).contraction =
      marginalWeight (qudoCost Q D) τ r j := by
  rw [denseStaircaseTN_contraction]
  simp_rw [marginalWeight_eq_sum, qudoCost_eq_tqudoCost]

/-- Exact contraction identity for the general dense staircase tensor network on QUBO
(`main.tex:125, 140, 270`). -/
theorem denseStaircaseTN_qubo_contraction {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (r : Fin n) (j : Fin 2) :
    (denseStaircaseTN (quboToTqudo Q) τ r j).contraction =
      marginalWeight (quboCost Q) τ r j := by
  rw [denseStaircaseTN_contraction]
  simp_rw [marginalWeight_eq_sum, quboCost_eq_tqudoCost]

end Papers.arxiv_2603_28065

end
