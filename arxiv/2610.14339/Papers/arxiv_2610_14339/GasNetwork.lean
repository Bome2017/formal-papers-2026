module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Novel
Kumar Dey, Afrooz Jalilzadeh, Erfan Yazdandoost Hamedani, Saif R. Kazi, and Anatoly Zlotnik, "A
Bilevel Market Equilibrium Model for Natural Gas Pipeline Network Operations: Convex Relaxations
and Single-level Reformulations", arXiv:2610.14339 (2026-10-09),
https://arxiv.org/abs/2610.14339. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements, network formulations, and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Analysis.PDE.IsothermalFlow.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bilevel Gas Network Market Equilibrium Model

Formalizes Section `\ref{sec:bilevel}` of Dey–Jalilzadeh–Yazdandoost Hamedani–Kazi–Zlotnik
(*A Bilevel Market Equilibrium Model for Natural Gas Pipeline Network Operations: Convex Relaxations
and Single-level Reformulations*, `arXiv:2610.14339`), modeling:

1. **Gas network carrier (`GasMarketNetwork`, `UpperAlloc`, `NetworkState`)**: finite nodes `N`,
   producers `G`, consumers `D`, pipes `P`, and compressors `C`, with oriented incidence matrix `A`
   and placement matrices `B_g`, `B_d`.
2. **Upper-level market equilibrium problem (`upperObj`, `IsUpperFeasible`)**: economic surplus
   objective `\Phi_u`, supply/demand box bounds, global market balance, and
   network-agnostic invariance when `\theta = 0`.
3. **Lower-level exact optimal gas flow (`IsExactNetworkFeasible`, `exactLowerObj`,
   `IsBilevelExactFeasible`)**: nodal flow balance (, automatically
   implying global supply–demand balance), exact signed-quadratic Weymouth pressure drop
   (`IsothermalFlow.signedSq`, ), bilinear compressor pressure boost, slack pressure,
   flow/pressure bounds, adiabatic compressor work, and the exact bilevel problem.
4. **Concrete three-node witness (`threeNodeGasNetwork`)**: non-degenerate network with active
   compression (`\alpha = 2`) and nonzero Weymouth pipe flow (`f = 2`).

## Main declarations

- `GasMarket.UpperAlloc`, `GasMarket.NetworkState`, `GasMarket.GasMarketNetwork`.
- `GasMarket.GasMarketNetwork.incidenceMatrix`, `GasMarket.GasMarketNetwork.prodPlacementMatrix`,
  `GasMarket.GasMarketNetwork.consPlacementMatrix`,
  `GasMarket.GasMarketNetwork.nodalBalance_implies_marketBalance`.
- `GasMarket.GasMarketNetwork.upperObj`,
  `GasMarket.GasMarketNetwork.upperObj_eq_of_tariffParam_zero`,
  `GasMarket.GasMarketNetwork.IsUpperFeasible`, `GasMarket.GasMarketNetwork.upperFeasibleSet`.
- `GasMarket.GasMarketNetwork.IsExactNetworkFeasible`,
  `GasMarket.GasMarketNetwork.exactFlowPressureSet`,
  `GasMarket.GasMarketNetwork.compressorWork`, `GasMarket.GasMarketNetwork.exactLowerObj`,
  `GasMarket.GasMarketNetwork.IsExactLowerOptimal`,
  `GasMarket.GasMarketNetwork.IsBilevelExactFeasible`.
- `GasMarket.threeNodeGasNetwork`, `GasMarket.threeNodeGasNetwork_feasible`.

## Source correspondence (`root.tex`)

- Section 2:
  - , : `upperObj`, `IsUpperFeasible`, `upperFeasibleSet`.
  - : `incidenceMatrix`, `prodPlacementMatrix`, `consPlacementMatrix`,
    `nodalBalance_implies_marketBalance`.
  - : exact Weymouth constraint via `IsothermalFlow.signedSq`.
  - –: `IsExactNetworkFeasible`,
    `exactFlowPressureSet`, `compressorWork`, `exactLowerObj`, `IsExactLowerOptimal`,
    `IsBilevelExactFeasible`.

## Formalization Notes

None in this section. Note that  (`A f = B_g g - B_d d`) and the physical
forward-flow orientation (`f_{ij} > 0` from `i` to `j` with injection `g` and withdrawal `d`) use
the standard out-minus-in graph incidence convention `(A f)_n = \sum_{out} f - \sum_{in} f`.
-/

@[expose] public section

open Matrix Set PaperLib
open scoped BigOperators

namespace GasMarket

/-- Upper-level market allocation `x = (g, d)` of producer injections `g : G → ℝ` and
consumer withdrawals `d : D → ℝ`. -/
abbrev UpperAlloc (G D : Type*) := (G → ℝ) × (D → ℝ)

/-- Lower-level network flow and squared-pressure state `y = (f, Π)` in the Euclidean space
`WithLp 2 (EuclideanSpace ℝ (P ⊕ C) × EuclideanSpace ℝ N)`. -/
abbrev NetworkState (P C N : Type*) := WithLp 2 (EuclideanSpace ℝ (P ⊕ C) × EuclideanSpace ℝ N)

/-- Complete structural specification of a natural gas pipeline network and wholesale market,
indexed by nodes `N`, producers `G`, consumers `D`, pipes `P`, and compressors `C`. -/
@[ext]
structure GasMarketNetwork (N G D P C : Type*) where
  /-- Node hosting each producer `j : G`. -/
  prodNode : G → N
  /-- Node hosting each consumer `i : D`. -/
  consNode : D → N
  /-- Reference inlet node of each pipe `p : P`. -/
  pipeSrc : P → N
  /-- Reference outlet node of each pipe `p : P`. -/
  pipeDst : P → N
  /-- Weymouth resistance coefficient `ω_{ij}` of each pipe `p : P`. -/
  resistance : P → ℝ
  /-- Bidirectional (or fixed-direction upper) flow capacity `\overline{f}_{ij}` of pipe `p`. -/
  pipeCap : P → ℝ
  /-- Suction (inlet) node of each compressor `c : C`. -/
  compSrc : C → N
  /-- Discharge (outlet) node of each compressor `c : C`. -/
  compDst : C → N
  /-- Flow capacity `\overline{f}_{ij}` of each compressor `c : C`. -/
  compCap : C → ℝ
  /-- Maximum pressure-boost ratio `α^{max}` across compressors. -/
  compRatioMax : ℝ
  /-- Prescribed slack node `s : N`. -/
  slackNode : N
  /-- Prescribed squared pressure `K` at the slack node. -/
  slackSqPressure : ℝ
  /-- Lower production limit `\underline{g}_j`. -/
  prodMin : G → ℝ
  /-- Upper production limit `\overline{g}_j`. -/
  prodMax : G → ℝ
  /-- Lower consumption limit `\underline{d}_i`. -/
  consMin : D → ℝ
  /-- Upper consumption limit `\overline{d}_i`. -/
  consMax : D → ℝ
  /-- Lower squared-pressure limit `\underline{Π}_n` at node `n`. -/
  sqPressMin : N → ℝ
  /-- Upper squared-pressure limit `\overline{Π}_n` at node `n`. -/
  sqPressMax : N → ℝ
  /-- Producer cost function `C_j(g_j)`. -/
  prodCost : G → ℝ → ℝ
  /-- Consumer utility/value function `V_i(d_i)`. -/
  consVal : D → ℝ → ℝ
  /-- Pipeline flow tariff scaling parameter `θ`. -/
  tariffParam : ℝ
  /-- Per-unit pipeline flow tariff `c_T`. -/
  tariffRate : ℝ
  /-- Per-unit compressor electricity price `c_e`. -/
  elecRate : ℝ
  /-- Isotropic compression exponent `m`. -/
  isotropicExp : ℝ
  /-- Surrogate compressor pressure-rise cost weight `β_c`. -/
  surrScale : ℝ

namespace GasMarketNetwork

section GraphAndMatrices

variable {N G D P C : Type*}

/-- Source (tail) node of an edge `e : P ⊕ C`. -/
def edgeSrc (net : GasMarketNetwork N G D P C) : P ⊕ C → N :=
  Sum.elim net.pipeSrc net.compSrc

/-- Target (head) node of an edge `e : P ⊕ C`. -/
def edgeDst (net : GasMarketNetwork N G D P C) : P ⊕ C → N :=
  Sum.elim net.pipeDst net.compDst

/-- Flow capacity of an edge `e : P ⊕ C`. -/
def edgeCap (net : GasMarketNetwork N G D P C) : P ⊕ C → ℝ :=
  Sum.elim net.pipeCap net.compCap

@[simp, grind =] theorem edgeSrc_inl (net : GasMarketNetwork N G D P C) (p : P) :
    net.edgeSrc (Sum.inl p) = net.pipeSrc p := rfl
@[simp, grind =] theorem edgeSrc_inr (net : GasMarketNetwork N G D P C) (c : C) :
    net.edgeSrc (Sum.inr c) = net.compSrc c := rfl
@[simp, grind =] theorem edgeDst_inl (net : GasMarketNetwork N G D P C) (p : P) :
    net.edgeDst (Sum.inl p) = net.pipeDst p := rfl
@[simp, grind =] theorem edgeDst_inr (net : GasMarketNetwork N G D P C) (c : C) :
    net.edgeDst (Sum.inr c) = net.compDst c := rfl
@[simp, grind =] theorem edgeCap_inl (net : GasMarketNetwork N G D P C) (p : P) :
    net.edgeCap (Sum.inl p) = net.pipeCap p := rfl
@[simp, grind =] theorem edgeCap_inr (net : GasMarketNetwork N G D P C) (c : C) :
    net.edgeCap (Sum.inr c) = net.compCap c := rfl

/-- Oriented node–edge incidence matrix `A ∈ ℝ^{|N| × |E|}` with `(A f)_n = ∑_{out} f - ∑_{in} f`
for injection-minus-withdrawal balance `A f = B_g g - B_d d`. -/
noncomputable def incidenceMatrix (net : GasMarketNetwork N G D P C) : Matrix N (P ⊕ C) ℝ :=
  let _ := Classical.decEq N
  fun n e ↦ (if n = net.edgeSrc e then 1 else 0) - (if n = net.edgeDst e then 1 else 0)

/-- Producer placement matrix `B_g ∈ ℝ^{|N| × |G|}` with unit entry at `(prodNode j, j)`. -/
noncomputable def prodPlacementMatrix (net : GasMarketNetwork N G D P C) : Matrix N G ℝ :=
  let _ := Classical.decEq N
  fun n j ↦ if n = net.prodNode j then 1 else 0

/-- Consumer placement matrix `B_d ∈ ℝ^{|N| × |D|}` with unit entry at `(consNode i, i)`. -/
noncomputable def consPlacementMatrix (net : GasMarketNetwork N G D P C) : Matrix N D ℝ :=
  let _ := Classical.decEq N
  fun n i ↦ if n = net.consNode i then 1 else 0

theorem incidenceMatrix_def (net : GasMarketNetwork N G D P C) :
    net.incidenceMatrix =
      (let _ := Classical.decEq N
       fun n e ↦ (if n = net.edgeSrc e then 1 else 0) - (if n = net.edgeDst e then 1 else 0)) :=
  rfl

theorem prodPlacementMatrix_def (net : GasMarketNetwork N G D P C) :
    net.prodPlacementMatrix =
      (let _ := Classical.decEq N; fun n j ↦ if n = net.prodNode j then 1 else 0) := rfl

theorem consPlacementMatrix_def (net : GasMarketNetwork N G D P C) :
    net.consPlacementMatrix =
      (let _ := Classical.decEq N; fun n i ↦ if n = net.consNode i then 1 else 0) := rfl

section Conservation

/-- Every column of `incidenceMatrix` sums to zero over all nodes. -/
theorem sum_incidenceMatrix_col [Fintype N] (net : GasMarketNetwork N G D P C) (e : P ⊕ C) :
    ∑ n : N, net.incidenceMatrix n e = 0 := by
  classical
  simp [incidenceMatrix, Finset.sum_sub_distrib]

/-- The total nodal net outflow `∑_n (A f)_n` vanishes identically. -/
theorem sum_mulVec_incidenceMatrix [Fintype N] [Fintype P] [Fintype C]
    (net : GasMarketNetwork N G D P C) (f : P ⊕ C → ℝ) :
    ∑ n : N, (net.incidenceMatrix *ᵥ f) n = 0 := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun e _ ↦ by
    rw [← Finset.sum_mul, net.sum_incidenceMatrix_col e, zero_mul]

/-- Summing `B_g g` across all nodes recovers total production `∑ j, g j`. -/
theorem sum_mulVec_prodPlacementMatrix [Fintype N] [Fintype G]
    (net : GasMarketNetwork N G D P C) (g : G → ℝ) :
    ∑ n : N, (net.prodPlacementMatrix *ᵥ g) n = ∑ j : G, g j := by
  classical
  simp only [mulVec, dotProduct, prodPlacementMatrix]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Summing `B_d d` across all nodes recovers total consumption `∑ i, d i`. -/
theorem sum_mulVec_consPlacementMatrix [Fintype N] [Fintype D]
    (net : GasMarketNetwork N G D P C) (d : D → ℝ) :
    ∑ n : N, (net.consPlacementMatrix *ᵥ d) n = ∑ i : D, d i := by
  classical
  simp only [mulVec, dotProduct, consPlacementMatrix]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Nodal flow balance `A f = B_g g - B_d d` automatically implies the global market clearing
constraint `∑ j, g j - ∑ i, d i = 0`. -/
theorem nodalBalance_implies_marketBalance [Finite N] [Fintype G] [Fintype D] [Fintype P]
    [Fintype C] (net : GasMarketNetwork N G D P C)
    {f : P ⊕ C → ℝ} {g : G → ℝ} {d : D → ℝ}
    (hbal : net.incidenceMatrix *ᵥ f =
      net.prodPlacementMatrix *ᵥ g - net.consPlacementMatrix *ᵥ d) :
    (∑ j : G, g j) - (∑ i : D, d i) = 0 := by
  let _ := Fintype.ofFinite N
  have hsum := congrArg (fun v : N → ℝ ↦ ∑ n : N, v n) hbal
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, net.sum_mulVec_incidenceMatrix,
    net.sum_mulVec_prodPlacementMatrix, net.sum_mulVec_consPlacementMatrix] at hsum
  exact hsum.symm

end Conservation

end GraphAndMatrices

section UpperProblem

variable {N G D P C : Type*}

/-- Upper-level market equilibrium objective:
`Φ_u(g, d, f) = ∑_{j ∈ G} C_j(g_j) - ∑_{i ∈ D} V_i(d_i) + θ c_T ∑_{p ∈ P} f_p`. -/
def upperObj [Fintype G] [Fintype D] [Fintype P] (net : GasMarketNetwork N G D P C)
    (x : UpperAlloc G D) (y : NetworkState P C N) : ℝ :=
  (∑ j : G, net.prodCost j (x.1 j)) - (∑ i : D, net.consVal i (x.2 i)) +
    net.tariffParam * net.tariffRate * ∑ p : P, y.fst (Sum.inl p)

theorem upperObj_def [Fintype G] [Fintype D] [Fintype P] (net : GasMarketNetwork N G D P C)
    (x : UpperAlloc G D) (y : NetworkState P C N) :
    net.upperObj x y = (∑ j : G, net.prodCost j (x.1 j)) - (∑ i : D, net.consVal i (x.2 i)) +
      net.tariffParam * net.tariffRate * ∑ p : P, y.fst (Sum.inl p) := rfl

/-- When `θ = 0`, the upper-level market equilibrium objective is independent of pipeline flows. -/
theorem upperObj_eq_of_tariffParam_zero [Fintype G] [Fintype D] [Fintype P]
    (net : GasMarketNetwork N G D P C) (hθ : net.tariffParam = 0)
    (x : UpperAlloc G D) (y₁ y₂ : NetworkState P C N) :
    net.upperObj x y₁ = net.upperObj x y₂ := by
  simp [upperObj_def, hθ]

/-- Upper-level market feasibility: supply/demand box bounds and global production–consumption
balance `∑ g - ∑ d = 0`. -/
def IsUpperFeasible [Fintype G] [Fintype D] (net : GasMarketNetwork N G D P C)
    (x : UpperAlloc G D) : Prop :=
  (∀ j : G, net.prodMin j ≤ x.1 j ∧ x.1 j ≤ net.prodMax j) ∧
  (∀ i : D, net.consMin i ≤ x.2 i ∧ x.2 i ≤ net.consMax i) ∧
  (∑ j : G, x.1 j) - (∑ i : D, x.2 i) = 0

theorem isUpperFeasible_def [Fintype G] [Fintype D] (net : GasMarketNetwork N G D P C)
    (x : UpperAlloc G D) :
    net.IsUpperFeasible x =
      ((∀ j : G, net.prodMin j ≤ x.1 j ∧ x.1 j ≤ net.prodMax j) ∧
       (∀ i : D, net.consMin i ≤ x.2 i ∧ x.2 i ≤ net.consMax i) ∧
       (∑ j : G, x.1 j) - (∑ i : D, x.2 i) = 0) := rfl

@[simp, grind =] theorem isUpperFeasible_iff [Fintype G] [Fintype D]
    (net : GasMarketNetwork N G D P C) (x : UpperAlloc G D) :
    net.IsUpperFeasible x ↔
      (∀ j : G, net.prodMin j ≤ x.1 j ∧ x.1 j ≤ net.prodMax j) ∧
      (∀ i : D, net.consMin i ≤ x.2 i ∧ x.2 i ≤ net.consMax i) ∧
      (∑ j : G, x.1 j) - (∑ i : D, x.2 i) = 0 := Iff.rfl

/-- The upper-level market feasible set `𝕏 ⊆ UpperAlloc G D`. -/
def upperFeasibleSet [Fintype G] [Fintype D] (net : GasMarketNetwork N G D P C) :
    Set (UpperAlloc G D) :=
  {x | net.IsUpperFeasible x}

theorem upperFeasibleSet_def [Fintype G] [Fintype D] (net : GasMarketNetwork N G D P C) :
    net.upperFeasibleSet = {x | net.IsUpperFeasible x} := rfl

@[simp, grind =] theorem mem_upperFeasibleSet_iff [Fintype G] [Fintype D]
    (net : GasMarketNetwork N G D P C) {x : UpperAlloc G D} :
    x ∈ net.upperFeasibleSet ↔ net.IsUpperFeasible x := Iff.rfl

end UpperProblem

section ExactLowerAndBilevel

variable {N G D P C : Type*}

section ExactFeasible

variable [Fintype G] [Fintype D] [Fintype P] [Fintype C]

/-- Exact lower-level optimal gas flow feasibility at fixed market allocation `x = (g, d)` for
network state `y = (f, Π)` and compressor ratios `α : C → ℝ`. -/
def IsExactNetworkFeasible (net : GasMarketNetwork N G D P C) (x : UpperAlloc G D)
    (y : NetworkState P C N) (α : C → ℝ) : Prop :=
  (net.incidenceMatrix *ᵥ y.fst =
    net.prodPlacementMatrix *ᵥ x.1 - net.consPlacementMatrix *ᵥ x.2) ∧
  (∀ p : P, y.snd (net.pipeSrc p) - y.snd (net.pipeDst p) =
    net.resistance p * IsothermalFlow.signedSq (y.fst (Sum.inl p))) ∧
  (∀ c : C, y.snd (net.compDst c) - α c * y.snd (net.compSrc c) = 0 ∧
    1 ≤ α c ∧ α c ≤ net.compRatioMax) ∧
  (y.snd net.slackNode = net.slackSqPressure) ∧
  (∀ p : P, -(net.pipeCap p) ≤ y.fst (Sum.inl p) ∧ y.fst (Sum.inl p) ≤ net.pipeCap p) ∧
  (∀ c : C, 0 ≤ y.fst (Sum.inr c) ∧ y.fst (Sum.inr c) ≤ net.compCap c) ∧
  (∀ n : N, net.sqPressMin n ≤ y.snd n ∧ y.snd n ≤ net.sqPressMax n)

theorem isExactNetworkFeasible_def (net : GasMarketNetwork N G D P C) (x : UpperAlloc G D)
    (y : NetworkState P C N) (α : C → ℝ) :
    net.IsExactNetworkFeasible x y α =
      ((net.incidenceMatrix *ᵥ y.fst =
        net.prodPlacementMatrix *ᵥ x.1 - net.consPlacementMatrix *ᵥ x.2) ∧
       (∀ p : P, y.snd (net.pipeSrc p) - y.snd (net.pipeDst p) =
        net.resistance p * IsothermalFlow.signedSq (y.fst (Sum.inl p))) ∧
       (∀ c : C, y.snd (net.compDst c) - α c * y.snd (net.compSrc c) = 0 ∧
        1 ≤ α c ∧ α c ≤ net.compRatioMax) ∧
       (y.snd net.slackNode = net.slackSqPressure) ∧
       (∀ p : P, -(net.pipeCap p) ≤ y.fst (Sum.inl p) ∧ y.fst (Sum.inl p) ≤ net.pipeCap p) ∧
       (∀ c : C, 0 ≤ y.fst (Sum.inr c) ∧ y.fst (Sum.inr c) ≤ net.compCap c) ∧
       (∀ n : N, net.sqPressMin n ≤ y.snd n ∧ y.snd n ≤ net.sqPressMax n)) := rfl

@[simp, grind =] theorem isExactNetworkFeasible_iff (net : GasMarketNetwork N G D P C)
    (x : UpperAlloc G D) (y : NetworkState P C N) (α : C → ℝ) :
    net.IsExactNetworkFeasible x y α ↔
      (net.incidenceMatrix *ᵥ y.fst =
        net.prodPlacementMatrix *ᵥ x.1 - net.consPlacementMatrix *ᵥ x.2) ∧
      (∀ p : P, y.snd (net.pipeSrc p) - y.snd (net.pipeDst p) =
        net.resistance p * IsothermalFlow.signedSq (y.fst (Sum.inl p))) ∧
      (∀ c : C, y.snd (net.compDst c) - α c * y.snd (net.compSrc c) = 0 ∧
        1 ≤ α c ∧ α c ≤ net.compRatioMax) ∧
      (y.snd net.slackNode = net.slackSqPressure) ∧
      (∀ p : P, -(net.pipeCap p) ≤ y.fst (Sum.inl p) ∧ y.fst (Sum.inl p) ≤ net.pipeCap p) ∧
      (∀ c : C, 0 ≤ y.fst (Sum.inr c) ∧ y.fst (Sum.inr c) ≤ net.compCap c) ∧
      (∀ n : N, net.sqPressMin n ≤ y.snd n ∧ y.snd n ≤ net.sqPressMax n) := Iff.rfl

/-- Exact network flow–pressure feasible set `𝕐_{ex}(x)`, obtained by projecting out compressor
ratio variables `α`. -/
def exactFlowPressureSet (net : GasMarketNetwork N G D P C) (x : UpperAlloc G D) :
    Set (NetworkState P C N) :=
  {y | ∃ α : C → ℝ, net.IsExactNetworkFeasible x y α}

theorem exactFlowPressureSet_def (net : GasMarketNetwork N G D P C) (x : UpperAlloc G D) :
    net.exactFlowPressureSet x = {y | ∃ α : C → ℝ, net.IsExactNetworkFeasible x y α} := rfl

@[simp, grind =] theorem mem_exactFlowPressureSet_iff (net : GasMarketNetwork N G D P C)
    {x : UpperAlloc G D} {y : NetworkState P C N} :
    y ∈ net.exactFlowPressureSet x ↔ ∃ α : C → ℝ, net.IsExactNetworkFeasible x y α := Iff.rfl

end ExactFeasible

section ExactObj

variable [Fintype C]

/-- Total adiabatic compressor work `W_c(f, α) = ∑_{c ∈ C} f_c (α_c^m - 1)`. -/
noncomputable def compressorWork (net : GasMarketNetwork N G D P C)
    (f : P ⊕ C → ℝ) (α : C → ℝ) : ℝ :=
  ∑ c : C, f (Sum.inr c) * (α c ^ net.isotropicExp - 1)

theorem compressorWork_def (net : GasMarketNetwork N G D P C)
    (f : P ⊕ C → ℝ) (α : C → ℝ) :
    net.compressorWork f α = ∑ c : C, f (Sum.inr c) * (α c ^ net.isotropicExp - 1) := rfl

/-- Exact lower-level operating cost `Φ_l = c_e W_c(f, α)`. -/
noncomputable def exactLowerObj (net : GasMarketNetwork N G D P C)
    (f : P ⊕ C → ℝ) (α : C → ℝ) : ℝ :=
  net.elecRate * net.compressorWork f α

theorem exactLowerObj_def (net : GasMarketNetwork N G D P C)
    (f : P ⊕ C → ℝ) (α : C → ℝ) :
    net.exactLowerObj f α = net.elecRate * net.compressorWork f α := rfl

end ExactObj

section BilevelExact

variable [Fintype G] [Fintype D] [Fintype P] [Fintype C]

/-- Optimality predicate for the exact lower-level optimal gas flow problem at allocation `x`. -/
def IsExactLowerOptimal (net : GasMarketNetwork N G D P C) (x : UpperAlloc G D)
    (y : NetworkState P C N) (α : C → ℝ) : Prop :=
  net.IsExactNetworkFeasible x y α ∧
  ∀ (y' : NetworkState P C N) (α' : C → ℝ),
    net.IsExactNetworkFeasible x y' α' → net.exactLowerObj y.fst α ≤ net.exactLowerObj y'.fst α'

theorem isExactLowerOptimal_def (net : GasMarketNetwork N G D P C) (x : UpperAlloc G D)
    (y : NetworkState P C N) (α : C → ℝ) :
    net.IsExactLowerOptimal x y α =
      (net.IsExactNetworkFeasible x y α ∧
       ∀ (y' : NetworkState P C N) (α' : C → ℝ),
         net.IsExactNetworkFeasible x y' α' →
           net.exactLowerObj y.fst α ≤ net.exactLowerObj y'.fst α') := rfl

@[simp, grind =] theorem isExactLowerOptimal_iff (net : GasMarketNetwork N G D P C)
    (x : UpperAlloc G D) (y : NetworkState P C N) (α : C → ℝ) :
    net.IsExactLowerOptimal x y α ↔
      net.IsExactNetworkFeasible x y α ∧
      ∀ (y' : NetworkState P C N) (α' : C → ℝ),
        net.IsExactNetworkFeasible x y' α' →
          net.exactLowerObj y.fst α ≤ net.exactLowerObj y'.fst α' := Iff.rfl

/-- Feasibility for the exact bilevel market equilibrium problem: upper supply/demand bounds
together with exact lower-level optimality. -/
def IsBilevelExactFeasible (net : GasMarketNetwork N G D P C) (x : UpperAlloc G D)
    (y : NetworkState P C N) (α : C → ℝ) : Prop :=
  (∀ j : G, net.prodMin j ≤ x.1 j ∧ x.1 j ≤ net.prodMax j) ∧
  (∀ i : D, net.consMin i ≤ x.2 i ∧ x.2 i ≤ net.consMax i) ∧
  net.IsExactLowerOptimal x y α

theorem isBilevelExactFeasible_def (net : GasMarketNetwork N G D P C) (x : UpperAlloc G D)
    (y : NetworkState P C N) (α : C → ℝ) :
    net.IsBilevelExactFeasible x y α =
      ((∀ j : G, net.prodMin j ≤ x.1 j ∧ x.1 j ≤ net.prodMax j) ∧
       (∀ i : D, net.consMin i ≤ x.2 i ∧ x.2 i ≤ net.consMax i) ∧
       net.IsExactLowerOptimal x y α) := rfl

/-- Exact bilevel feasibility automatically entails full upper-level market clearing feasibility
`IsUpperFeasible net x`. -/
theorem IsBilevelExactFeasible.isUpperFeasible [Finite N] {net : GasMarketNetwork N G D P C}
    {x : UpperAlloc G D} {y : NetworkState P C N} {α : C → ℝ}
    (h : net.IsBilevelExactFeasible x y α) : net.IsUpperFeasible x :=
  ⟨h.1, h.2.1, net.nodalBalance_implies_marketBalance h.2.2.1.1⟩

end BilevelExact

end ExactLowerAndBilevel

end GasMarketNetwork

/-! ### Non-Degenerate Three-Node Gas Network Witness -/

section Witness

/-- Concrete three-node gas pipeline network (`0 →c 1 →p 2`) with one producer at node `0`, one
compressor from `0` to `1`, one pipe from `1` to `2`, and one consumer at node `2`. -/
noncomputable def threeNodeGasNetwork :
    GasMarketNetwork (Fin 3) (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  prodNode := fun _ ↦ 0
  consNode := fun _ ↦ 2
  pipeSrc := fun _ ↦ 1
  pipeDst := fun _ ↦ 2
  resistance := fun _ ↦ 1
  pipeCap := fun _ ↦ 5
  compSrc := fun _ ↦ 0
  compDst := fun _ ↦ 1
  compCap := fun _ ↦ 5
  compRatioMax := 3
  slackNode := 0
  slackSqPressure := 4
  prodMin := fun _ ↦ 0
  prodMax := fun _ ↦ 5
  consMin := fun _ ↦ 0
  consMax := fun _ ↦ 5
  sqPressMin := fun _ ↦ 1
  sqPressMax := fun _ ↦ 16
  prodCost := fun _ g ↦ 2 * g
  consVal := fun _ d ↦ 5 * d
  tariffParam := 0.05
  tariffRate := 1
  elecRate := 1
  isotropicExp := 1 / 4
  surrScale := 1

/-- Non-vacuity witness: `threeNodeGasNetwork` admits an upper- and exact-network-feasible flow
`f = 2`, squared pressures `(4, 8, 4)`, and active compression ratio `α = 2`. -/
theorem threeNodeGasNetwork_feasible :
    let x : UpperAlloc (Fin 1) (Fin 1) := (fun _ ↦ 2, fun _ ↦ 2)
    let y : NetworkState (Fin 1) (Fin 1) (Fin 3) :=
      WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ 2), WithLp.toLp 2 ![4, 8, 4])
    threeNodeGasNetwork.IsUpperFeasible x ∧
      threeNodeGasNetwork.IsExactNetworkFeasible x y (fun _ ↦ 2) ∧
      0 < threeNodeGasNetwork.compressorWork y.fst (fun _ ↦ 2) := by
  intro x y
  have hupper : threeNodeGasNetwork.IsUpperFeasible x := by
    refine ⟨fun _ ↦ by norm_num [threeNodeGasNetwork, x],
      fun _ ↦ by norm_num [threeNodeGasNetwork, x], by norm_num [x]⟩
  have hbal : threeNodeGasNetwork.incidenceMatrix *ᵥ y.fst =
      threeNodeGasNetwork.prodPlacementMatrix *ᵥ x.1 -
        threeNodeGasNetwork.consPlacementMatrix *ᵥ x.2 := by
    ext n
    fin_cases n <;>
      simp [GasMarketNetwork.incidenceMatrix, GasMarketNetwork.prodPlacementMatrix,
        GasMarketNetwork.consPlacementMatrix, threeNodeGasNetwork, mulVec, dotProduct, x, y]
  have hweym : ∀ p : Fin 1, y.snd (threeNodeGasNetwork.pipeSrc p) -
      y.snd (threeNodeGasNetwork.pipeDst p) =
      threeNodeGasNetwork.resistance p * IsothermalFlow.signedSq (y.fst (Sum.inl p)) := by
    intro p; fin_cases p
    have hs : IsothermalFlow.signedSq (2 : ℝ) = 4 := by
      rw [IsothermalFlow.signedSq_of_nonneg (by norm_num)]; norm_num
    change (8 : ℝ) - 4 = 1 * IsothermalFlow.signedSq (2 : ℝ)
    rw [hs]; norm_num
  have hcomp : ∀ c : Fin 1, y.snd (threeNodeGasNetwork.compDst c) -
      2 * y.snd (threeNodeGasNetwork.compSrc c) = 0 ∧
      1 ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ threeNodeGasNetwork.compRatioMax := by
    intro c; fin_cases c
    refine ⟨?_, by norm_num, by norm_num [threeNodeGasNetwork]⟩
    change (8 : ℝ) - 2 * 4 = 0; norm_num
  have hslack : y.snd threeNodeGasNetwork.slackNode = threeNodeGasNetwork.slackSqPressure := rfl
  have hpf : ∀ p : Fin 1, -(threeNodeGasNetwork.pipeCap p) ≤ y.fst (Sum.inl p) ∧
      y.fst (Sum.inl p) ≤ threeNodeGasNetwork.pipeCap p := fun _ ↦ by
    change -(5 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 5; norm_num
  have hcf : ∀ c : Fin 1, 0 ≤ y.fst (Sum.inr c) ∧
      y.fst (Sum.inr c) ≤ threeNodeGasNetwork.compCap c := fun _ ↦ by
    change (0 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 5; norm_num
  have hpr : ∀ n : Fin 3, threeNodeGasNetwork.sqPressMin n ≤ y.snd n ∧
      y.snd n ≤ threeNodeGasNetwork.sqPressMax n := fun n ↦ by
    fin_cases n <;> simp [threeNodeGasNetwork, y] <;> norm_num
  have hwork : 0 < threeNodeGasNetwork.compressorWork y.fst (fun _ ↦ 2) := by
    rw [GasMarketNetwork.compressorWork_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hpow : (1 : ℝ) < (2 : ℝ) ^ threeNodeGasNetwork.isotropicExp :=
      Real.one_lt_rpow (by norm_num) (by norm_num [threeNodeGasNetwork])
    have hy0 : (y.fst (Sum.inr 0) : ℝ) = 2 := rfl
    rw [hy0]
    linarith
  exact ⟨hupper, ⟨hbal, hweym, hcomp, hslack, hpf, hcf, hpr⟩, hwork⟩

end Witness

end GasMarket
