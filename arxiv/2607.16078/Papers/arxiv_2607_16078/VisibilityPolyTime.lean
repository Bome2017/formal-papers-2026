module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16078.CramerLP
public import Papers.arxiv_2607_16078.PseudopolyPolyTime
public import Papers.arxiv_2607_16078.VisibilityNumber
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Bounded-Budget Visibility-Component DP

This module implements the polynomial-time unary-padded decider for the visibility-parameterized
algorithm in Section 3.1 (lines 838–850) of Dominik Scheder and Johannes Tantow, *Solving
Stackelberg Vertex Cover on trees using split and join* (`arXiv:2607.16078`):

* **Component tree minimum vertex cover** (`compMinVCNat`) and bitmask LP RHS builder
  (`compRhsList`, `solveSoldLP`) calling `cramerSolveLP` (`CramerLP.lean`).
* **Unified visibility-component solver** (`solveVisComponent`) handling both priceable branches
  `T_u^i` (including base components with empty border `V_i = ∅`) and a fixed-price root component
  `T_{r, V_r}`.
* **Bottom-up visibility DP and unary-padded decider** (`visDPAllTables`, `visValList`,
  `visDecidePadded`), proved `ComputableInPolyTime` on `(inst, budget)` with `budget` in `encUnary`.

Exactness on trees and the resulting `FPT` (`treeVisibility`) and `P` (`StackelbergVCLCA`)
membership theorems are proved in `VisibilityFPT.lean`.

## Main definitions

* `Papers.arxiv_2607_16078.sumWeightsNat`, `addCapNat`, `optAddCapNat`, `optMinNat`,
  `compMinVCNat`, `maskComplementList`, `maskSelectList`, `compRhsList`, `solveSoldLP`.
* `Papers.arxiv_2607_16078.solveVisComponent`, `branchCompVerts`, `branchBorderList`,
  `computeVisVertexDP`, `visDPAllTables`, `visValList`, `visDecidePadded`.

## Main results

* `Papers.arxiv_2607_16078.computableInPolyTime_visDecidePadded`.
-/

public section

namespace Papers.arxiv_2607_16078

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section VisDPDefs

/-- Sum of all vertex weights in `inst` (exact upper bound on every finite VC and revenue value on
valid independent-`P` trees). -/
def sumWeightsNat (inst : StackelbergVCTreeInstance) : ℕ :=
  (inst.graph.distinctVertices.map fun v => weightLookup inst.weights v).sum

theorem sumWeightsNat_eq_list_sum (inst : StackelbergVCTreeInstance) :
    sumWeightsNat inst =
      (inst.graph.distinctVertices.map fun v => weightLookup inst.weights v).sum := by rfl

/-- Capped binary addition keeping intermediate DP sums within `[0, cap]`. -/
def addCapNat (cap a b : ℕ) : ℕ :=
  if decide (cap < a + b) then cap else a + b

theorem addCapNat_eq_min (cap a b : ℕ) : addCapNat cap a b = min cap (a + b) := by
  dsimp only [addCapNat]
  split_ifs with h
  · simp only [decide_eq_true_eq] at h; omega
  · simp only [decide_eq_true_eq, not_lt] at h; omega

/-- Capped binary addition on `Option ℕ` (`none` represents `+∞`). -/
def optAddCapNat (cap : ℕ) (a b : Option ℕ) : Option ℕ :=
  if a.isSome && b.isSome then some (addCapNat cap (a.getD 0) (b.getD 0)) else none

@[simp]
theorem optAddCapNat_none_left (cap : ℕ) (b : Option ℕ) : optAddCapNat cap none b = none := by
  simp [optAddCapNat]

@[simp]
theorem optAddCapNat_none_right (cap : ℕ) (a : Option ℕ) : optAddCapNat cap a none = none := by
  simp [optAddCapNat]

@[simp]
theorem optAddCapNat_some (cap x y : ℕ) :
    optAddCapNat cap (some x) (some y) = some (min cap (x + y)) := by
  simp [optAddCapNat, addCapNat_eq_min]

/-- Minimum on `Option ℕ` (`none` represents `+∞`). -/
def optMinNat (a b : Option ℕ) : Option ℕ :=
  if a.isSome then
    if b.isSome then
      some (if decide (b.getD 0 < a.getD 0) then b.getD 0 else a.getD 0)
    else a
  else b

@[simp]
theorem optMinNat_none_left (b : Option ℕ) : optMinNat none b = b := by
  simp [optMinNat]

@[simp]
theorem optMinNat_none_right (a : Option ℕ) : optMinNat a none = a := by
  cases a <;> simp [optMinNat]

@[simp]
theorem optMinNat_some (x y : ℕ) : optMinNat (some x) (some y) = some (min x y) := by
  simp only [optMinNat, Option.isSome_some, ↓reduceIte, Option.getD_some, Option.some.injEq]
  split_ifs with h
  · simp only [decide_eq_true_eq] at h; omega
  · simp only [decide_eq_true_eq, not_lt] at h; omega

/-- Lookup `(incCost, excCost)` in the component VC DP association list. -/
def lookupVC (vcMap : List (ℕ × (Option ℕ × Option ℕ))) (v : ℕ) :
    Option ℕ × Option ℕ :=
  ((vcMap.find? fun e => e.1 == v).map Prod.snd).getD (some 0, some 0)

theorem lookupVC_cons_eq (v : ℕ) (entry : Option ℕ × Option ℕ)
    (rest : List (ℕ × (Option ℕ × Option ℕ))) :
    lookupVC ((v, entry) :: rest) v = entry := by
  simp [lookupVC]

theorem lookupVC_cons_ne {u v : ℕ} (hne : u ≠ v) (entry : Option ℕ × Option ℕ)
    (rest : List (ℕ × (Option ℕ × Option ℕ))) :
    lookupVC ((u, entry) :: rest) v = lookupVC rest v := by
  simp [lookupVC, hne]

/-- One bottom-up step of the component tree minimum vertex cover DP. -/
def compVCStep (inst : StackelbergVCTreeInstance) (ord compVerts soldQ : List ℕ)
    (cap : ℕ) (vcMap : List (ℕ × (Option ℕ × Option ℕ))) (v : ℕ) :
    List (ℕ × (Option ℕ × Option ℕ)) :=
  let cs := (childrenOf inst.graph ord v).filter fun c => compVerts.contains c
  let sumMin := cs.foldl
    (fun acc c => optAddCapNat cap acc (optMinNat (lookupVC vcMap c).1 (lookupVC vcMap c).2))
    (some 0)
  let sumInc := cs.foldl
    (fun acc c => optAddCapNat cap acc (lookupVC vcMap c).1) (some 0)
  let entry : Option ℕ × Option ℕ :=
    if inst.priceable.contains v then
      if soldQ.contains v then (sumMin, sumInc) else (none, sumInc)
    else
      let wv := weightLookup inst.weights v
      let wCap := if decide (cap < wv) then cap else wv
      (optAddCapNat cap (some wCap) sumMin, sumInc)
  (v, entry) :: vcMap

theorem compVCStep_eq_cons (inst : StackelbergVCTreeInstance) (ord compVerts soldQ : List ℕ)
    (cap : ℕ) (vcMap : List (ℕ × (Option ℕ × Option ℕ))) (v : ℕ) :
    compVCStep inst ord compVerts soldQ cap vcMap v =
      let cs := (childrenOf inst.graph ord v).filter fun c => compVerts.contains c
      let sumMin := cs.foldl
        (fun acc c => optAddCapNat cap acc (optMinNat (lookupVC vcMap c).1 (lookupVC vcMap c).2))
        (some 0)
      let sumInc := cs.foldl
        (fun acc c => optAddCapNat cap acc (lookupVC vcMap c).1) (some 0)
      let entry : Option ℕ × Option ℕ :=
        if inst.priceable.contains v then
          if soldQ.contains v then (sumMin, sumInc) else (none, sumInc)
        else
          let wv := weightLookup inst.weights v
          let wCap := if decide (cap < wv) then cap else wv
          (optAddCapNat cap (some wCap) sumMin, sumInc)
      (v, entry) :: vcMap := by rfl

/-- Minimum weighted vertex cover cost on connected component `compVerts` (in BFS order) with
weight `0` on `soldQ`, `⊤` on `P \ soldQ`, and `w` on fixed-price vertices, capped at `cap`. -/
def compMinVCNat (inst : StackelbergVCTreeInstance) (ord compVerts soldQ : List ℕ)
    (cap : ℕ) : ℕ :=
  let vcMap := compVerts.reverse.foldl (compVCStep inst ord compVerts soldQ cap) []
  let root := compVerts.headD 0
  (optMinNat (lookupVC vcMap root).1 (lookupVC vcMap root).2).getD 0

theorem compMinVCNat_eq_lookup (inst : StackelbergVCTreeInstance) (ord compVerts soldQ : List ℕ)
    (cap : ℕ) :
    compMinVCNat inst ord compVerts soldQ cap =
      let vcMap := compVerts.reverse.foldl (compVCStep inst ord compVerts soldQ cap) []
      let root := compVerts.headD 0
      (optMinNat (lookupVC vcMap root).1 (lookupVC vcMap root).2).getD 0 := by rfl

/-- Elements of `soldList` whose bit in `mask` is `0` (complement `Q = S \ D`). -/
def maskComplementList (soldList : List ℕ) (mask : ℕ) : List ℕ :=
  (soldList.zipIdx.filter fun p => !(mask.testBit p.2)).map Prod.fst

theorem maskComplementList_eq_map (soldList : List ℕ) (mask : ℕ) :
    maskComplementList soldList mask =
      (soldList.zipIdx.filter fun p => !(mask.testBit p.2)).map Prod.fst := by rfl

/-- Elements of `border` whose bit in `mask` is `1` (selected sold border subset `A ⊆ V_i`). -/
def maskSelectList (border : List ℕ) (mask : ℕ) : List ℕ :=
  (border.zipIdx.filter fun p => mask.testBit p.2).map Prod.fst

theorem maskSelectList_eq_map (border : List ℕ) (mask : ℕ) :
    maskSelectList border mask =
      (border.zipIdx.filter fun p => mask.testBit p.2).map Prod.fst := by rfl

/-- LP right-hand side vector `vcOpt(S \ D(mask)) - vcOpt(S)` for `mask < min budget 2^|S|`. -/
def compRhsList (inst : StackelbergVCTreeInstance) (ord compVerts soldList : List ℕ)
    (cap budget : ℕ) : List ℕ :=
  let vcBase := compMinVCNat inst ord compVerts soldList cap
  let numMasks := min budget (2 ^ soldList.length)
  (List.range numMasks).map fun mask =>
    compMinVCNat inst ord compVerts (maskComplementList soldList mask) cap - vcBase

theorem compRhsList_eq_map (inst : StackelbergVCTreeInstance) (ord compVerts soldList : List ℕ)
    (cap budget : ℕ) :
    compRhsList inst ord compVerts soldList cap budget =
      let vcBase := compMinVCNat inst ord compVerts soldList cap
      (List.range (min budget (2 ^ soldList.length))).map fun mask =>
        compMinVCNat inst ord compVerts (maskComplementList soldList mask) cap - vcBase := by rfl

/-- Exact Cramer LP solver for a sold subset `soldList` on `compVerts`, capped at `cap`. -/
def solveSoldLP (inst : StackelbergVCTreeInstance) (ord compVerts soldList : List ℕ)
    (cap budget : ℕ) : ℕ :=
  let rhs := compRhsList inst ord compVerts soldList cap budget
  let raw := cramerSolveLP soldList.length rhs budget
  if decide (cap < raw) then cap else raw

theorem solveSoldLP_eq_min (inst : StackelbergVCTreeInstance) (ord compVerts soldList : List ℕ)
    (cap budget : ℕ) :
    solveSoldLP inst ord compVerts soldList cap budget =
      min cap (cramerSolveLP soldList.length
        (compRhsList inst ord compVerts soldList cap budget) budget) := by
  dsimp only [solveSoldLP]
  split_ifs with h
  · simp only [decide_eq_true_eq] at h; omega
  · simp only [decide_eq_true_eq, not_lt] at h; omega

/-- Lookup `(yesOpt, noOpt)` for priceable vertex `v` in the visibility DP table. -/
def lookupVisDP (dpMap : List (ℕ × (ℕ × ℕ))) (v : ℕ) : ℕ × ℕ :=
  ((dpMap.find? fun e => e.1 == v).map Prod.snd).getD (0, 0)

theorem lookupVisDP_cons_eq (v : ℕ) (entry : ℕ × ℕ) (rest : List (ℕ × (ℕ × ℕ))) :
    lookupVisDP ((v, entry) :: rest) v = entry := by
  simp [lookupVisDP]

theorem lookupVisDP_cons_ne {u v : ℕ} (hne : u ≠ v) (entry : ℕ × ℕ)
    (rest : List (ℕ × (ℕ × ℕ))) :
    lookupVisDP ((u, entry) :: rest) v = lookupVisDP rest v := by
  simp [lookupVisDP, hne]

/-- Candidate revenue for a single commitment bitmask `mask` on `border`. -/
def evalVisBorderMask (inst : StackelbergVCTreeInstance) (ord : List ℕ)
    (cap budget : ℕ) (dpMap : List (ℕ × (ℕ × ℕ))) (compVerts pinnedSold border : List ℕ)
    (mask : ℕ) : ℕ :=
  let soldList := pinnedSold ++ maskSelectList border mask
  let compRev := solveSoldLP inst ord compVerts soldList cap budget
  let childSum := border.zipIdx.foldl
    (fun acc p =>
      let entry := lookupVisDP dpMap p.1
      addCapNat cap acc (if mask.testBit p.2 then entry.1 else entry.2)) 0
  addCapNat cap compRev childSum

theorem evalVisBorderMask_eq_addCap (inst : StackelbergVCTreeInstance) (ord : List ℕ)
    (cap budget : ℕ) (dpMap : List (ℕ × (ℕ × ℕ))) (compVerts pinnedSold border : List ℕ)
    (mask : ℕ) :
    evalVisBorderMask inst ord cap budget dpMap compVerts pinnedSold border mask =
      let soldList := pinnedSold ++ maskSelectList border mask
      let compRev := solveSoldLP inst ord compVerts soldList cap budget
      let childSum := border.zipIdx.foldl
        (fun acc p =>
          let entry := lookupVisDP dpMap p.1
          addCapNat cap acc (if mask.testBit p.2 then entry.1 else entry.2)) 0
      addCapNat cap compRev childSum := by rfl

/-- Optimal revenue over a visibility component `(compVerts, pinnedSold, border)` branching over
all `min budget (2 ^ border.length)` commitments on `border`. -/
def solveVisComponent (inst : StackelbergVCTreeInstance) (ord : List ℕ)
    (cap budget : ℕ) (dpMap : List (ℕ × (ℕ × ℕ))) (compVerts pinnedSold border : List ℕ) : ℕ :=
  let numMasks := min budget (2 ^ border.length)
  (List.range numMasks).foldl
    (fun best mask =>
      let cur := evalVisBorderMask inst ord cap budget dpMap compVerts pinnedSold border mask
      if decide (best < cur) then cur else best) 0

theorem solveVisComponent_eq_foldl (inst : StackelbergVCTreeInstance) (ord : List ℕ)
    (cap budget : ℕ) (dpMap : List (ℕ × (ℕ × ℕ))) (compVerts pinnedSold border : List ℕ) :
    solveVisComponent inst ord cap budget dpMap compVerts pinnedSold border =
      (List.range (min budget (2 ^ border.length))).foldl
        (fun best mask =>
          let cur := evalVisBorderMask inst ord cap budget dpMap compVerts pinnedSold border mask
          if decide (best < cur) then cur else best) 0 := by rfl

/-- Branch priceable border `V_c` for a child `c` of `u ∈ P`. -/
def branchBorderList (inst : StackelbergVCTreeInstance) (u c : ℕ) : List ℕ :=
  (visiblePriceableList inst c).filter fun q => !(q == u)

theorem branchBorderList_eq_filter (inst : StackelbergVCTreeInstance) (u c : ℕ) :
    branchBorderList inst u c =
      (visiblePriceableList inst c).filter fun q => !(q == u) := by rfl

/-- Branch visibility component vertices `(u, fixedReach c, border)` for a child `c` of `u ∈ P`. -/
def branchCompVerts (inst : StackelbergVCTreeInstance) (ord : List ℕ) (u c : ℕ) :
    List ℕ :=
  let reach := fixedReach inst c
  let border := branchBorderList inst u c
  ord.filter fun v => (v == u) || reach.contains v || border.contains v

theorem branchCompVerts_eq_filter (inst : StackelbergVCTreeInstance) (ord : List ℕ) (u c : ℕ) :
    branchCompVerts inst ord u c =
      ord.filter fun v =>
        (v == u) || (fixedReach inst c).contains v || (branchBorderList inst u c).contains v := by
  rfl

/-- Compute `(opt(T_u, {u}), opt(T_u, {ū}))` for a priceable vertex `u ∈ P` by summing over all
children `c` of `u`. -/
def computeVisVertexDP (inst : StackelbergVCTreeInstance) (ord : List ℕ)
    (cap budget : ℕ) (dpMap : List (ℕ × (ℕ × ℕ))) (u : ℕ) : ℕ × ℕ :=
  (childrenOf inst.graph ord u).foldl
    (fun acc c =>
      let compVerts := branchCompVerts inst ord u c
      let border := branchBorderList inst u c
      let yVal := solveVisComponent inst ord cap budget dpMap compVerts [u] border
      let nVal := solveVisComponent inst ord cap budget dpMap compVerts [] border
      (addCapNat cap acc.1 yVal, addCapNat cap acc.2 nVal)) (0, 0)

theorem computeVisVertexDP_eq_foldl (inst : StackelbergVCTreeInstance) (ord : List ℕ)
    (cap budget : ℕ) (dpMap : List (ℕ × (ℕ × ℕ))) (u : ℕ) :
    computeVisVertexDP inst ord cap budget dpMap u =
      (childrenOf inst.graph ord u).foldl
        (fun acc c =>
          let compVerts := branchCompVerts inst ord u c
          let border := branchBorderList inst u c
          let yVal := solveVisComponent inst ord cap budget dpMap compVerts [u] border
          let nVal := solveVisComponent inst ord cap budget dpMap compVerts [] border
          (addCapNat cap acc.1 yVal, addCapNat cap acc.2 nVal)) (0, 0) := by rfl

/-- Bottom-up visibility DP over `ord.reverse` computing `(yesOpt, noOpt)` for every `u ∈ P`. -/
def visDPAllTables (inst : StackelbergVCTreeInstance) (budget : ℕ) :
    List (ℕ × (ℕ × ℕ)) :=
  let ord := bfsOrder inst.graph
  let cap := sumWeightsNat inst
  ord.reverse.foldl
    (fun dpMap u =>
      if inst.priceable.contains u then
        (u, computeVisVertexDP inst ord cap budget dpMap u) :: dpMap
      else dpMap) []

theorem visDPAllTables_eq_foldl (inst : StackelbergVCTreeInstance) (budget : ℕ) :
    visDPAllTables inst budget =
      let ord := bfsOrder inst.graph
      let cap := sumWeightsNat inst
      ord.reverse.foldl
        (fun dpMap u =>
          if inst.priceable.contains u then
            (u, computeVisVertexDP inst ord cap budget dpMap u) :: dpMap
          else dpMap) [] := by rfl

/-- Top-level optimal revenue computed by the visibility DP on `inst` with budget `budget`. -/
def visValList (inst : StackelbergVCTreeInstance) (budget : ℕ) : ℕ :=
  let ord := bfsOrder inst.graph
  let cap := sumWeightsNat inst
  let dpMap := visDPAllTables inst budget
  let root := ord.headD 0
  if inst.priceable.contains root then
    let entry := lookupVisDP dpMap root
    if decide (entry.1 < entry.2) then entry.2 else entry.1
  else
    let reach := fixedReach inst root
    let border := visiblePriceableList inst root
    let compVerts := ord.filter fun v => reach.contains v || border.contains v
    solveVisComponent inst ord cap budget dpMap compVerts [] border

theorem visValList_of_priceable {inst : StackelbergVCTreeInstance} (budget : ℕ)
    (h : (bfsOrder inst.graph).headD 0 ∈ inst.priceable) :
    let entry := lookupVisDP (visDPAllTables inst budget) ((bfsOrder inst.graph).headD 0)
    visValList inst budget = max entry.1 entry.2 := by
  dsimp only [visValList]
  have hc : inst.priceable.contains ((bfsOrder inst.graph).headD 0) = true :=
    List.contains_iff_mem.mpr h
  simp only [hc, ↓reduceIte]
  split_ifs with hlt
  · simp only [decide_eq_true_eq] at hlt; omega
  · simp only [decide_eq_true_eq, not_lt] at hlt; omega

theorem visValList_of_fixed {inst : StackelbergVCTreeInstance} (budget : ℕ)
    (h : (bfsOrder inst.graph).headD 0 ∉ inst.priceable) :
    let ord := bfsOrder inst.graph
    let r := ord.headD 0
    let compVerts := ord.filter fun v =>
      (fixedReach inst r).contains v || (visiblePriceableList inst r).contains v
    visValList inst budget =
      solveVisComponent inst ord (sumWeightsNat inst) budget (visDPAllTables inst budget)
        compVerts [] (visiblePriceableList inst r) := by
  dsimp only [visValList]
  have hc : inst.priceable.contains ((bfsOrder inst.graph).headD 0) = false := by
    rw [Bool.eq_false_iff]; intro hm; exact h (List.contains_iff_mem.mp hm)
  simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- Unary-padded decider for Stackelberg Vertex Cover on bounded-visibility trees. -/
def visDecidePadded (p : StackelbergVCTreeInstance × ℕ) : Bool :=
  if !(isTreeBool p.1.graph) then false
  else if hasAdjPriceableBool p.1 then true
  else decide (p.1.target ≤ visValList p.1 p.2)

theorem visDecidePadded_eq_ite (inst : StackelbergVCTreeInstance) (budget : ℕ) :
    visDecidePadded (inst, budget) =
      if !(isTreeBool inst.graph) then false
      else if hasAdjPriceableBool inst then true
      else decide (inst.target ≤ visValList inst budget) := by rfl

end VisDPDefs

section VisDPPolyTime

private def encInst : StackelbergVCTreeInstance ↪ List Bool := encStackelbergVCTreeInstance
private def encNatList : List ℕ ↪ List Bool := encList encNat
private def encOptN : Option ℕ ↪ List Bool := encOption encNat
private def encVCPair : (Option ℕ × Option ℕ) ↪ List Bool := encPair encOptN encOptN
private def encVCEntry : (ℕ × (Option ℕ × Option ℕ)) ↪ List Bool := encPair encNat encVCPair
private def encVCMap : List (ℕ × (Option ℕ × Option ℕ)) ↪ List Bool := encList encVCEntry
private def encDPPair : (ℕ × ℕ) ↪ List Bool := encPair encNat encNat
private def encDPEntry : (ℕ × (ℕ × ℕ)) ↪ List Bool := encPair encNat encDPPair
private def encVisDPMap : List (ℕ × (ℕ × ℕ)) ↪ List Bool := encList encDPEntry

private lemma pt_notB {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x => !(f x)) enc encBool :=
  (ComputableInPolyTime.ite' hf (ComputableInPolyTime.const false)
    (ComputableInPolyTime.const true)).of_enc_eq fun x => by cases f x <;> rfl

private lemma pt_andB {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x && g x) enc encBool :=
  (ComputableInPolyTime.ite' hf hg (ComputableInPolyTime.const false)).of_enc_eq fun x => by
    cases f x <;> rfl

private lemma pt_orB {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x || g x) enc encBool :=
  (ComputableInPolyTime.ite' hf (ComputableInPolyTime.const true) hg).of_enc_eq fun x => by
    cases f x <;> rfl

private lemma addCapNat_le (cap a b : ℕ) : addCapNat cap a b ≤ cap := by
  dsimp only [addCapNat]
  by_cases h : cap < a + b
  · simp [h]
  · simp [h]; omega

private def optLeB (cap : ℕ) (o : Option ℕ) : Prop :=
  ∀ r, o = some r → r ≤ cap

private lemma optLeB_none (cap : ℕ) : optLeB cap none := fun _ h => nomatch h

private lemma optLeB_some {cap r : ℕ} (h : r ≤ cap) : optLeB cap (some r) := fun _ hr => by
  cases hr; exact h

private lemma optLeB_optAddCapNat (cap : ℕ) (a b : Option ℕ) :
    optLeB cap (optAddCapNat cap a b) := by
  dsimp only [optAddCapNat]
  split_ifs
  · exact optLeB_some (addCapNat_le _ _ _)
  · exact optLeB_none cap

private lemma length_encOptN_le {cap : ℕ} {o : Option ℕ} (h : optLeB cap o) :
    (encOptN o).length ≤ (encNat cap).length + 1 := by
  cases o with
  | none => simp [encOptN, encOption]
  | some r =>
    have hr := length_encNat_mono (h r rfl)
    simp only [encOptN, encOption_some, List.length_cons]
    omega

private lemma length_encVCPair_le {cap : ℕ} {p : Option ℕ × Option ℕ}
    (h1 : optLeB cap p.1) (h2 : optLeB cap p.2) :
    (encVCPair p).length ≤ 3 * (encNat cap).length + 4 := by
  dsimp only [encVCPair]
  rw [length_encPair]
  have h1' := length_encOptN_le h1
  have h2' := length_encOptN_le h2
  omega

private lemma length_encDPPair_le {cap : ℕ} {p : ℕ × ℕ} (h1 : p.1 ≤ cap) (h2 : p.2 ≤ cap) :
    (encDPPair p).length ≤ 3 * (encNat cap).length + 1 := by
  dsimp only [encDPPair]
  rw [length_encPair]
  have h1' := length_encNat_mono h1
  have h2' := length_encNat_mono h2
  omega

private lemma pt_sumWeightsNat :
    ComputableInPolyTime sumWeightsNat encInst encNat := by
  have hid : ComputableInPolyTime (fun inst : StackelbergVCTreeInstance => inst) encInst encInst :=
    ComputableInPolyTime.id' (encIn := encInst)
  have hG := encStackelbergVCTreeInstance_graph_polyTime hid
  have hDV := Graph.computableInPolyTime_distinctVertices.comp hG
  have hW := encStackelbergVCTreeInstance_weights_polyTime hid
  have hmap : ComputableInPolyTime
      (fun inst : StackelbergVCTreeInstance =>
        inst.graph.distinctVertices.map fun v => weightLookup inst.weights v)
      encInst (encList encNat) :=
    ComputableInPolyTime.mapWith computableInPolyTime_weightLookup hW hDV
  exact (ComputableInPolyTime.binary_sum.comp hmap).of_enc_eq fun _ => congrArg encNat rfl

private lemma pt_addCapNat :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => addCapNat p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encNat) encNat := by
  let encIn := encPair (encPair encNat encNat) encNat
  have hcap : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.fst _ encNat)
  have ha : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.fst _ encNat)
  have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encNat :=
    ComputableInPolyTime.snd _ encNat
  have hsum := ComputableInPolyTime.binary_add' ha hb
  exact (ComputableInPolyTime.ite' (ComputableInPolyTime.binary_lt' hcap hsum) hcap hsum).of_enc_eq
    fun _ => congrArg encNat rfl

private lemma pt_optionIsSome {α : Type} {enc : α ↪ List Bool} :
    ComputableInPolyTime (Option.isSome : Option α → Bool) (encOption enc) encBool :=
  (ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : Option α) (_ : α) => true)
    (ComputableInPolyTime.id' (encIn := encOption enc))
    (ComputableInPolyTime.const false)
    (ComputableInPolyTime.const true)).of_enc_eq fun o => by cases o <;> rfl

private lemma pt_optAddCapNat :
    ComputableInPolyTime (fun p : (ℕ × Option ℕ) × Option ℕ => optAddCapNat p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encOptN) encOptN) encOptN := by
  let encIn := encPair (encPair encNat encOptN) encOptN
  have hcap : ComputableInPolyTime (fun p : (ℕ × Option ℕ) × Option ℕ => p.1.1) encIn encNat :=
    (ComputableInPolyTime.fst encNat encOptN).comp (ComputableInPolyTime.fst _ encOptN)
  have ha : ComputableInPolyTime (fun p : (ℕ × Option ℕ) × Option ℕ => p.1.2) encIn encOptN :=
    (ComputableInPolyTime.snd encNat encOptN).comp (ComputableInPolyTime.fst _ encOptN)
  have hb : ComputableInPolyTime (fun p : (ℕ × Option ℕ) × Option ℕ => p.2) encIn encOptN :=
    ComputableInPolyTime.snd _ encOptN
  have hcond := pt_andB (pt_optionIsSome.comp ha) (pt_optionIsSome.comp hb)
  have hga := ComputableInPolyTime.optionGetDWithInput ha (ComputableInPolyTime.const 0)
  have hgb := ComputableInPolyTime.optionGetDWithInput hb (ComputableInPolyTime.const 0)
  have hsome := (ComputableInPolyTime.optionSome encNat).comp
    (pt_addCapNat.comp ((hcap.prod hga).prod hgb))
  exact (ComputableInPolyTime.ite' hcond hsome (ComputableInPolyTime.const none)).of_enc_eq
    fun _ => congrArg encOptN rfl

private lemma pt_optMinNat :
    ComputableInPolyTime (fun p : Option ℕ × Option ℕ => optMinNat p.1 p.2)
      (encPair encOptN encOptN) encOptN := by
  let encIn := encPair encOptN encOptN
  have ha : ComputableInPolyTime (fun p : Option ℕ × Option ℕ => p.1) encIn encOptN :=
    ComputableInPolyTime.fst encOptN encOptN
  have hb : ComputableInPolyTime (fun p : Option ℕ × Option ℕ => p.2) encIn encOptN :=
    ComputableInPolyTime.snd encOptN encOptN
  have hga := ComputableInPolyTime.optionGetDWithInput ha (ComputableInPolyTime.const 0)
  have hgb := ComputableInPolyTime.optionGetDWithInput hb (ComputableInPolyTime.const 0)
  have hboth := (ComputableInPolyTime.optionSome encNat).comp
    (ComputableInPolyTime.ite' (ComputableInPolyTime.binary_lt' hgb hga) hgb hga)
  exact (ComputableInPolyTime.ite' (pt_optionIsSome.comp ha)
    (ComputableInPolyTime.ite' (pt_optionIsSome.comp hb) hboth ha) hb).of_enc_eq
    fun _ => congrArg encOptN rfl

/-! ### Component tree minimum vertex cover in polynomial time -/

private lemma pt_lookupVC :
    ComputableInPolyTime
      (fun p : List (ℕ × (Option ℕ × Option ℕ)) × ℕ => lookupVC p.1 p.2)
      (encPair encVCMap encNat) encVCPair := by
  let encIn := encPair encVCMap encNat
  have hfind : ComputableInPolyTime
      (fun p : List (ℕ × (Option ℕ × Option ℕ)) × ℕ => p.1.find? fun e => e.1 == p.2)
      encIn (encOption encVCEntry) :=
    ComputableInPolyTime.findWithInput
      (test := fun p e => e.1 == p.2)
      (ComputableInPolyTime.fst encVCMap encNat)
      (ComputableInPolyTime.beq
        ((ComputableInPolyTime.fst encNat encVCPair).comp
          (ComputableInPolyTime.snd encIn encVCEntry))
        ((ComputableInPolyTime.snd encVCMap encNat).comp
          (ComputableInPolyTime.fst encIn encVCEntry)))
  have hmap : ComputableInPolyTime
      (fun p : List (ℕ × (Option ℕ × Option ℕ)) × ℕ =>
        (p.1.find? fun e => e.1 == p.2).map Prod.snd)
      encIn (encOption encVCPair) :=
    ComputableInPolyTime.optionMapWithInput hfind
      ((ComputableInPolyTime.snd encNat encVCPair).comp
        (ComputableInPolyTime.snd encIn encVCEntry))
  exact (ComputableInPolyTime.optionGetDWithInput hmap
    (ComputableInPolyTime.const (some 0, some 0))).of_enc_eq fun _ => congrArg encVCPair rfl

private def encIO : (StackelbergVCTreeInstance × List ℕ) ↪ List Bool :=
  encPair encInst encNatList
private def encIOC : ((StackelbergVCTreeInstance × List ℕ) × List ℕ) ↪ List Bool :=
  encPair encIO encNatList
private def encIOCS : (((StackelbergVCTreeInstance × List ℕ) × List ℕ) × List ℕ) ↪ List Bool :=
  encPair encIOC encNatList
private def encVCPar :
    ((((StackelbergVCTreeInstance × List ℕ) × List ℕ) × List ℕ) × ℕ) ↪ List Bool :=
  encPair encIOCS encNat
private def encVCSumPar : (ℕ × List (ℕ × (Option ℕ × Option ℕ))) ↪ List Bool :=
  encPair encNat encVCMap
private def encVCStepIn :
    (((((StackelbergVCTreeInstance × List ℕ) × List ℕ) × List ℕ) × ℕ) ×
      List (ℕ × (Option ℕ × Option ℕ))) × ℕ ↪ List Bool :=
  encPair (encPair encVCPar encVCMap) encNat

private def vcSumMinStep (par : ℕ × List (ℕ × (Option ℕ × Option ℕ)))
    (acc : Option ℕ) (c : ℕ) : Option ℕ :=
  optAddCapNat par.1 acc (optMinNat (lookupVC par.2 c).1 (lookupVC par.2 c).2)

private def vcSumIncStep (par : ℕ × List (ℕ × (Option ℕ × Option ℕ)))
    (acc : Option ℕ) (c : ℕ) : Option ℕ :=
  optAddCapNat par.1 acc (lookupVC par.2 c).1

private lemma pt_vcSumMinStep :
    ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × (Option ℕ × Option ℕ))) × Option ℕ) × ℕ =>
        vcSumMinStep q.1.1 q.1.2 q.2)
      (encPair (encPair encVCSumPar encOptN) encNat) encOptN := by
  let encQ := encPair (encPair encVCSumPar encOptN) encNat
  have hpar := (ComputableInPolyTime.fst encVCSumPar encOptN).comp
    (ComputableInPolyTime.fst (encPair encVCSumPar encOptN) encNat)
  have hacc := (ComputableInPolyTime.snd encVCSumPar encOptN).comp
    (ComputableInPolyTime.fst (encPair encVCSumPar encOptN) encNat)
  have hc := ComputableInPolyTime.snd (encPair encVCSumPar encOptN) encNat
  have hcap := (ComputableInPolyTime.fst encNat encVCMap).comp hpar
  have hmap := (ComputableInPolyTime.snd encNat encVCMap).comp hpar
  have hmin := pt_optMinNat.comp (pt_lookupVC.comp (hmap.prod hc))
  exact (pt_optAddCapNat.comp ((hcap.prod hacc).prod hmin)).of_enc_eq fun _ => congrArg encOptN rfl

private lemma pt_vcSumIncStep :
    ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × (Option ℕ × Option ℕ))) × Option ℕ) × ℕ =>
        vcSumIncStep q.1.1 q.1.2 q.2)
      (encPair (encPair encVCSumPar encOptN) encNat) encOptN := by
  let encQ := encPair (encPair encVCSumPar encOptN) encNat
  have hpar := (ComputableInPolyTime.fst encVCSumPar encOptN).comp
    (ComputableInPolyTime.fst (encPair encVCSumPar encOptN) encNat)
  have hacc := (ComputableInPolyTime.snd encVCSumPar encOptN).comp
    (ComputableInPolyTime.fst (encPair encVCSumPar encOptN) encNat)
  have hc := ComputableInPolyTime.snd (encPair encVCSumPar encOptN) encNat
  have hcap := (ComputableInPolyTime.fst encNat encVCMap).comp hpar
  have hmap := (ComputableInPolyTime.snd encNat encVCMap).comp hpar
  have hlu1 := (ComputableInPolyTime.fst encOptN encOptN).comp (pt_lookupVC.comp (hmap.prod hc))
  exact (pt_optAddCapNat.comp ((hcap.prod hacc).prod hlu1)).of_enc_eq fun _ => congrArg encOptN rfl

private lemma pt_vcChildren :
    ComputableInPolyTime
      (fun q : (((((StackelbergVCTreeInstance × List ℕ) × List ℕ) × List ℕ) × ℕ) ×
          List (ℕ × (Option ℕ × Option ℕ))) × ℕ =>
        (childrenOf q.1.1.1.1.1.1.graph q.1.1.1.1.1.2 q.2).filter fun c =>
          q.1.1.1.1.2.contains c)
      encVCStepIn encNatList := by
  have hpar := (ComputableInPolyTime.fst encVCPar encVCMap).comp
    (ComputableInPolyTime.fst (encPair encVCPar encVCMap) encNat)
  have hv := ComputableInPolyTime.snd (encPair encVCPar encVCMap) encNat
  have h1 := (ComputableInPolyTime.fst encIOCS encNat).comp hpar
  have h2 := (ComputableInPolyTime.fst encIOC encNatList).comp h1
  have h3 := (ComputableInPolyTime.fst encIO encNatList).comp h2
  have hinst := (ComputableInPolyTime.fst encInst encNatList).comp h3
  have hord := (ComputableInPolyTime.snd encInst encNatList).comp h3
  have hcomp := (ComputableInPolyTime.snd encIO encNatList).comp h2
  have hcs := computableInPolyTime_childrenOf.comp
    (((encStackelbergVCTreeInstance_graph_polyTime hinst).prod hord).prod hv)
  exact ComputableInPolyTime.filterWithInput
    (test := fun q c => q.1.1.1.1.2.contains c) hcs
    (ComputableInPolyTime.contains (hcomp.comp (ComputableInPolyTime.fst encVCStepIn encNat))
      (ComputableInPolyTime.snd encVCStepIn encNat))

private lemma pt_compVCStep :
    ComputableInPolyTime
      (fun q : (((((StackelbergVCTreeInstance × List ℕ) × List ℕ) × List ℕ) × ℕ) ×
          List (ℕ × (Option ℕ × Option ℕ))) × ℕ =>
        compVCStep q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      encVCStepIn encVCMap := by
  have hpar := (ComputableInPolyTime.fst encVCPar encVCMap).comp
    (ComputableInPolyTime.fst (encPair encVCPar encVCMap) encNat)
  have hmap := (ComputableInPolyTime.snd encVCPar encVCMap).comp
    (ComputableInPolyTime.fst (encPair encVCPar encVCMap) encNat)
  have hv := ComputableInPolyTime.snd (encPair encVCPar encVCMap) encNat
  have hcap := (ComputableInPolyTime.snd encIOCS encNat).comp hpar
  have h1 := (ComputableInPolyTime.fst encIOCS encNat).comp hpar
  have hsold := (ComputableInPolyTime.snd encIOC encNatList).comp h1
  have h2 := (ComputableInPolyTime.fst encIOC encNatList).comp h1
  have h3 := (ComputableInPolyTime.fst encIO encNatList).comp h2
  have hinst := (ComputableInPolyTime.fst encInst encNatList).comp h3
  have hsumPar : ComputableInPolyTime (fun q : _ => (q.1.1.2, q.1.2)) encVCStepIn encVCSumPar :=
    hcap.prod hmap
  have hoptBound : PolyBounded (fun q => (encVCStepIn q).length)
      (fun q => (encNat q.1.1.2).length + 1) :=
    hcap.polyBounded_length.add (PolyBounded.const 1)
  have hsumMin := (ComputableInPolyTime.foldlWith_spec
    (encIn := encVCStepIn) (encP := encVCSumPar) (encB := encOptN) (encA := encNat)
    (encL := encList encNat)
    (par := fun q => (q.1.1.2, q.1.2))
    (list := fun q => (childrenOf q.1.1.1.1.1.1.graph q.1.1.1.1.1.2 q.2).filter fun c =>
      q.1.1.1.1.2.contains c)
    (init := fun _ => some 0)
    (step := vcSumMinStep)
    hsumPar pt_vcChildren (ComputableInPolyTime.const (some 0)) pt_vcSumMinStep
    (invariant := fun q _ acc => optLeB q.1.1.2 acc)
    (fun _ => optLeB_some (Nat.zero_le _))
    (fun _ _ _ _ _ _ => optLeB_optAddCapNat _ _ _)
    hoptBound
    (fun _ _ _ _ hinv => length_encOptN_le hinv)).1
  have hsumInc := (ComputableInPolyTime.foldlWith_spec
    (encIn := encVCStepIn) (encP := encVCSumPar) (encB := encOptN) (encA := encNat)
    (encL := encList encNat)
    (par := fun q => (q.1.1.2, q.1.2))
    (list := fun q => (childrenOf q.1.1.1.1.1.1.graph q.1.1.1.1.1.2 q.2).filter fun c =>
      q.1.1.1.1.2.contains c)
    (init := fun _ => some 0)
    (step := vcSumIncStep)
    hsumPar pt_vcChildren (ComputableInPolyTime.const (some 0)) pt_vcSumIncStep
    (invariant := fun q _ acc => optLeB q.1.1.2 acc)
    (fun _ => optLeB_some (Nat.zero_le _))
    (fun _ _ _ _ _ _ => optLeB_optAddCapNat _ _ _)
    hoptBound
    (fun _ _ _ _ hinv => length_encOptN_le hinv)).1
  have hisP := ComputableInPolyTime.contains
    (encStackelbergVCTreeInstance_priceable_polyTime hinst) hv
  have hisSold := ComputableInPolyTime.contains hsold hv
  have hwv := computableInPolyTime_weightLookup.comp
    ((encStackelbergVCTreeInstance_weights_polyTime hinst).prod hv)
  have hwCap := ComputableInPolyTime.ite' (ComputableInPolyTime.binary_lt' hcap hwv) hcap hwv
  have hfixedInc := pt_optAddCapNat.comp
    ((hcap.prod ((ComputableInPolyTime.optionSome encNat).comp hwCap)).prod hsumMin)
  have hentry := ComputableInPolyTime.ite' hisP
    (ComputableInPolyTime.ite' hisSold (hsumMin.prod hsumInc)
      ((ComputableInPolyTime.const none).prod hsumInc))
    (hfixedInc.prod hsumInc)
  exact ((hv.prod hentry).cons' hmap).of_enc_eq fun _ => congrArg encVCMap rfl

private lemma compVCStep_inv (inst : StackelbergVCTreeInstance) (ord compVerts soldQ : List ℕ)
    (cap : ℕ) (vcMap : List (ℕ × (Option ℕ × Option ℕ))) (v : ℕ)
    (hinv : ∀ e ∈ vcMap, e.1 ∈ compVerts ∧ optLeB cap e.2.1 ∧ optLeB cap e.2.2)
    (hv : v ∈ compVerts) :
    ∀ e ∈ compVCStep inst ord compVerts soldQ cap vcMap v,
      e.1 ∈ compVerts ∧ optLeB cap e.2.1 ∧ optLeB cap e.2.2 := by
  intro e he
  dsimp only [compVCStep] at he
  rcases List.mem_cons.mp he with rfl | hrest
  · refine ⟨hv, ?_, ?_⟩
    · have hfoldM : ∀ (l : List ℕ) (acc : Option ℕ), optLeB cap acc →
          optLeB cap (l.foldl (fun a c => optAddCapNat cap a
            (optMinNat (lookupVC vcMap c).1 (lookupVC vcMap c).2)) acc) := by
        intro l; induction l with
        | nil => intro acc h; exact h
        | cons _ _ ih => intro _ _; exact ih _ (optLeB_optAddCapNat _ _ _)
      split_ifs <;>
        first
        | exact hfoldM _ _ (optLeB_some (Nat.zero_le _))
        | exact optLeB_none cap
        | exact optLeB_optAddCapNat _ _ _
    · have hfoldI : ∀ (l : List ℕ) (acc : Option ℕ), optLeB cap acc →
          optLeB cap (l.foldl (fun a c => optAddCapNat cap a (lookupVC vcMap c).1) acc) := by
        intro l; induction l with
        | nil => intro acc h; exact h
        | cons _ _ ih => intro _ _; exact ih _ (optLeB_optAddCapNat _ _ _)
      split_ifs <;> exact hfoldI _ _ (optLeB_some (Nat.zero_le _))
  · exact hinv e hrest

private lemma pt_compMinVCNat :
    ComputableInPolyTime
      (fun p : ((((StackelbergVCTreeInstance × List ℕ) × List ℕ) × List ℕ) × ℕ) =>
        compMinVCNat p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      encVCPar encNat := by
  have hid : ComputableInPolyTime (fun p : _ => p) encVCPar encVCPar :=
    ComputableInPolyTime.id' (encIn := encVCPar)
  have hcap := ComputableInPolyTime.snd encIOCS encNat
  have h1 := ComputableInPolyTime.fst encIOCS encNat
  have h2 := (ComputableInPolyTime.fst encIOC encNatList).comp h1
  have hcomp := (ComputableInPolyTime.snd encIO encNatList).comp h2
  have hrev := ComputableInPolyTime.listReverseWithInput hcomp
  have hcompLen : PolyBounded (fun p => (encVCPar p).length)
      (fun p => (encList encNat p.1.1.2).length) := hcomp.polyBounded_length
  have hcapLen : PolyBounded (fun p => (encVCPar p).length)
      (fun p => (encNat p.2).length) := hcap.polyBounded_length
  have hmapBound : PolyBounded (fun p => (encVCPar p).length)
      (fun p => (encList encNat p.1.1.2).length *
        (2 * (2 * (encList encNat p.1.1.2).length + 3 * (encNat p.2).length + 5) + 1)) :=
    hcompLen.mul
      (((PolyBounded.const 2).mul
        ((((PolyBounded.const 2).mul hcompLen).add
          ((PolyBounded.const 3).mul hcapLen)).add (PolyBounded.const 5))).add
        (PolyBounded.const 1))
  have hvcMap := (ComputableInPolyTime.foldlWith_spec
    (encIn := encVCPar) (encP := encVCPar) (encB := encVCMap) (encA := encNat)
    (encL := encList encNat)
    (par := id)
    (list := fun p => p.1.1.2.reverse)
    (init := fun _ => [])
    (step := fun p vcMap v => compVCStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 vcMap v)
    hid hrev (ComputableInPolyTime.const []) pt_compVCStep
    (invariant := fun p consumed vcMap =>
      vcMap.length ≤ consumed.length ∧
      ∀ e ∈ vcMap, e.1 ∈ p.1.1.2 ∧ optLeB p.2 e.2.1 ∧ optLeB p.2 e.2.2)
    (fun _ => ⟨le_rfl, fun _ h => nomatch h⟩)
    (fun p consumed vcMap v hpref hinv => by
      have hv : v ∈ p.1.1.2 := List.mem_reverse.mp (hpref.subset (by simp))
      refine ⟨by simp [compVCStep]; omega, compVCStep_inv _ _ _ _ _ _ v hinv.2 hv⟩)
    hmapBound
    (fun p consumed vcMap hpref ⟨hlen, hall⟩ => by
      have hclen : vcMap.length ≤ (encList encNat p.1.1.2).length := by
        have h1 : consumed.length ≤ p.1.1.2.length := by simpa using hpref.length_le
        have h2 := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.1.1.2
        omega
      have helem : ∀ e ∈ vcMap,
          (encVCEntry e).length ≤ 2 * (encList encNat p.1.1.2).length +
            3 * (encNat p.2).length + 5 := fun e he => by
        obtain ⟨hmem, h1, h2⟩ := hall e he
        dsimp only [encVCEntry]
        rw [length_encPair]
        have he1 := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          p.1.1.2 e.1 hmem
        have he2 := length_encVCPair_le h1 h2
        omega
      exact (length_encList_le encVCEntry vcMap helem).trans
        (Nat.mul_le_mul_right _ hclen))).1
  have hroot := ComputableInPolyTime.listHeadDWithInput hcomp (ComputableInPolyTime.const 0)
  have hlu := pt_lookupVC.comp (hvcMap.prod hroot)
  exact (ComputableInPolyTime.optionGetDWithInput (pt_optMinNat.comp hlu)
    (ComputableInPolyTime.const 0)).of_enc_eq fun _ => congrArg encNat rfl

/-! ### Component LP & visibility-border solver in polynomial time -/

private lemma pt_maskComplementList :
    ComputableInPolyTime
      (fun p : List ℕ × ℕ => maskComplementList p.1 p.2)
      (encPair encNatList encUnary) encNatList := by
  let encIn := encPair encNatList encUnary
  have hzip : ComputableInPolyTime
      (fun p : List ℕ × ℕ => p.1.zipIdx) encIn (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp (ComputableInPolyTime.fst encNatList encUnary)
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (p : List ℕ × ℕ) (q : ℕ × ℕ) => !(p.2.testBit q.2))
    hzip
    (pt_notB (ComputableInPolyTime.unary_testBit'
      ((ComputableInPolyTime.snd encNatList encUnary).comp
        (ComputableInPolyTime.fst encIn (encPair encNat encUnary)))
      ((ComputableInPolyTime.snd encNat encUnary).comp
        (ComputableInPolyTime.snd encIn (encPair encNat encUnary)))))
  have hmap := ComputableInPolyTime.mapWith
    (f := fun q : Bool × (ℕ × ℕ) => q.2.1)
    ((ComputableInPolyTime.fst encNat encUnary).comp
      (ComputableInPolyTime.snd encBool (encPair encNat encUnary)))
    (ComputableInPolyTime.const false) hfilt
  exact hmap.of_enc_eq fun _ => congrArg encNatList rfl

private lemma pt_maskSelectList :
    ComputableInPolyTime
      (fun p : List ℕ × ℕ => maskSelectList p.1 p.2)
      (encPair encNatList encUnary) encNatList := by
  let encIn := encPair encNatList encUnary
  have hzip : ComputableInPolyTime
      (fun p : List ℕ × ℕ => p.1.zipIdx) encIn (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp (ComputableInPolyTime.fst encNatList encUnary)
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (p : List ℕ × ℕ) (q : ℕ × ℕ) => p.2.testBit q.2)
    hzip
    (ComputableInPolyTime.unary_testBit'
      ((ComputableInPolyTime.snd encNatList encUnary).comp
        (ComputableInPolyTime.fst encIn (encPair encNat encUnary)))
      ((ComputableInPolyTime.snd encNat encUnary).comp
        (ComputableInPolyTime.snd encIn (encPair encNat encUnary))))
  have hmap := ComputableInPolyTime.mapWith
    (f := fun q : Bool × (ℕ × ℕ) => q.2.1)
    ((ComputableInPolyTime.fst encNat encUnary).comp
      (ComputableInPolyTime.snd encBool (encPair encNat encUnary)))
    (ComputableInPolyTime.const false) hfilt
  exact hmap.of_enc_eq fun _ => congrArg encNatList rfl

private def encLPPar :
    (((((StackelbergVCTreeInstance × List ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ) ↪ List Bool :=
  encPair encVCPar encUnary

private lemma pt_compRhsList :
    ComputableInPolyTime
      (fun p : ((((StackelbergVCTreeInstance × List ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ =>
        compRhsList p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      encLPPar encNatList := by
  have hvcPar := ComputableInPolyTime.fst encVCPar encUnary
  have hB := ComputableInPolyTime.snd encVCPar encUnary
  have hbase := pt_compMinVCNat.comp hvcPar
  have h1 := (ComputableInPolyTime.fst encIOCS encNat).comp hvcPar
  have hsold := (ComputableInPolyTime.snd encIOC encNatList).comp h1
  have hsoldLen := (ComputableInPolyTime.length_list encNat).comp hsold
  have hnumMasks := ComputableInPolyTime.binary_min_unary' hB
    (ComputableInPolyTime.binary_two_pow.comp hsoldLen)
  have hmasks := ComputableInPolyTime.unary_range' hnumMasks
  let encMaskPar := encPair encVCPar encNat
  have hmaskEval : ComputableInPolyTime
      (fun q : (((((StackelbergVCTreeInstance × List ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
        compMinVCNat q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2
          (maskComplementList q.1.1.1.2 q.2) q.1.1.2 - q.1.2)
      (encPair encMaskPar encUnary) encNat := by
    have hvp := (ComputableInPolyTime.fst encVCPar encNat).comp
      (ComputableInPolyTime.fst encMaskPar encUnary)
    have hvb := (ComputableInPolyTime.snd encVCPar encNat).comp
      (ComputableInPolyTime.fst encMaskPar encUnary)
    have hm := ComputableInPolyTime.snd encMaskPar encUnary
    have hcap := (ComputableInPolyTime.snd encIOCS encNat).comp hvp
    have h1' := (ComputableInPolyTime.fst encIOCS encNat).comp hvp
    have hsold' := (ComputableInPolyTime.snd encIOC encNatList).comp h1'
    have h2' := (ComputableInPolyTime.fst encIOC encNatList).comp h1'
    have hcompQ := pt_maskComplementList.comp (hsold'.prod hm)
    have hvc := pt_compMinVCNat.comp ((h2'.prod hcompQ).prod hcap)
    exact ComputableInPolyTime.binary_sub' hvc hvb
  exact (ComputableInPolyTime.mapWith hmaskEval (hvcPar.prod hbase) hmasks).of_enc_eq
    fun _ => congrArg encNatList rfl

private lemma pt_solveSoldLP :
    ComputableInPolyTime
      (fun p : ((((StackelbergVCTreeInstance × List ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ =>
        solveSoldLP p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      encLPPar encNat := by
  have hvcPar := ComputableInPolyTime.fst encVCPar encUnary
  have hB := ComputableInPolyTime.snd encVCPar encUnary
  have hcap := (ComputableInPolyTime.snd encIOCS encNat).comp hvcPar
  have h1 := (ComputableInPolyTime.fst encIOCS encNat).comp hvcPar
  have hsold := (ComputableInPolyTime.snd encIOC encNatList).comp h1
  have hsoldLen := (ComputableInPolyTime.length_list encNat).comp hsold
  have hrhs := pt_compRhsList
  have hraw := computableInPolyTime_cramerSolveLP.comp ((hsoldLen.prod hrhs).prod hB)
  exact (ComputableInPolyTime.ite' (ComputableInPolyTime.binary_lt' hcap hraw) hcap hraw).of_enc_eq
    fun _ => congrArg encNat rfl

private lemma pt_lookupVisDP :
    ComputableInPolyTime
      (fun p : List (ℕ × (ℕ × ℕ)) × ℕ => lookupVisDP p.1 p.2)
      (encPair encVisDPMap encNat) encDPPair := by
  let encIn := encPair encVisDPMap encNat
  have hfind : ComputableInPolyTime
      (fun p : List (ℕ × (ℕ × ℕ)) × ℕ => p.1.find? fun e => e.1 == p.2)
      encIn (encOption encDPEntry) :=
    ComputableInPolyTime.findWithInput
      (test := fun p e => e.1 == p.2)
      (ComputableInPolyTime.fst encVisDPMap encNat)
      (ComputableInPolyTime.beq
        ((ComputableInPolyTime.fst encNat encDPPair).comp
          (ComputableInPolyTime.snd encIn encDPEntry))
        ((ComputableInPolyTime.snd encVisDPMap encNat).comp
          (ComputableInPolyTime.fst encIn encDPEntry)))
  have hmap : ComputableInPolyTime
      (fun p : List (ℕ × (ℕ × ℕ)) × ℕ => (p.1.find? fun e => e.1 == p.2).map Prod.snd)
      encIn (encOption encDPPair) :=
    ComputableInPolyTime.optionMapWithInput hfind
      ((ComputableInPolyTime.snd encNat encDPPair).comp
        (ComputableInPolyTime.snd encIn encDPEntry))
  exact (ComputableInPolyTime.optionGetDWithInput hmap
    (ComputableInPolyTime.const (0, 0))).of_enc_eq fun _ => congrArg encDPPair rfl

private def encVisAllPar :
    (((StackelbergVCTreeInstance × List ℕ) × ℕ) × ℕ) ↪ List Bool :=
  encPair (encPair encIO encNat) encUnary
private def encVisBase :
    ((((StackelbergVCTreeInstance × List ℕ) × ℕ) × ℕ) × List (ℕ × (ℕ × ℕ))) ↪ List Bool :=
  encPair encVisAllPar encVisDPMap
private def encComp1 :
    (((((StackelbergVCTreeInstance × List ℕ) × ℕ) × ℕ) × List (ℕ × (ℕ × ℕ))) × List ℕ) ↪
      List Bool :=
  encPair encVisBase encNatList
private def encComp2 :
    ((((((StackelbergVCTreeInstance × List ℕ) × ℕ) × ℕ) × List (ℕ × (ℕ × ℕ))) × List ℕ) ×
      List ℕ) ↪ List Bool :=
  encPair encComp1 encNatList
private def encCompPar :
    (((((((StackelbergVCTreeInstance × List ℕ) × ℕ) × ℕ) × List (ℕ × (ℕ × ℕ))) × List ℕ) ×
      List ℕ) × List ℕ) ↪ List Bool :=
  encPair encComp2 encNatList
private def encChildSumPar : ((ℕ × List (ℕ × (ℕ × ℕ))) × ℕ) ↪ List Bool :=
  encPair (encPair encNat encVisDPMap) encUnary

private def childSumStep (par : (ℕ × List (ℕ × (ℕ × ℕ))) × ℕ) (acc : ℕ) (p : ℕ × ℕ) : ℕ :=
  let entry := lookupVisDP par.1.2 p.1
  addCapNat par.1.1 acc (if par.2.testBit p.2 then entry.1 else entry.2)

private lemma pt_childSumStep :
    ComputableInPolyTime
      (fun q : (((ℕ × List (ℕ × (ℕ × ℕ))) × ℕ) × ℕ) × (ℕ × ℕ) =>
        childSumStep q.1.1 q.1.2 q.2)
      (encPair (encPair encChildSumPar encNat) (encPair encNat encUnary)) encNat := by
  let encElem := encPair encNat encUnary
  have hpar := (ComputableInPolyTime.fst encChildSumPar encNat).comp
    (ComputableInPolyTime.fst (encPair encChildSumPar encNat) encElem)
  have hacc := (ComputableInPolyTime.snd encChildSumPar encNat).comp
    (ComputableInPolyTime.fst (encPair encChildSumPar encNat) encElem)
  have helem := ComputableInPolyTime.snd (encPair encChildSumPar encNat) encElem
  have hcap := (ComputableInPolyTime.fst encNat encVisDPMap).comp
    ((ComputableInPolyTime.fst (encPair encNat encVisDPMap) encUnary).comp hpar)
  have hdp := (ComputableInPolyTime.snd encNat encVisDPMap).comp
    ((ComputableInPolyTime.fst (encPair encNat encVisDPMap) encUnary).comp hpar)
  have hmask := (ComputableInPolyTime.snd (encPair encNat encVisDPMap) encUnary).comp hpar
  have hv := (ComputableInPolyTime.fst encNat encUnary).comp helem
  have hidx := (ComputableInPolyTime.snd encNat encUnary).comp helem
  have hentry := pt_lookupVisDP.comp (hdp.prod hv)
  have hval := ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_testBit' hmask hidx)
    ((ComputableInPolyTime.fst encNat encNat).comp hentry)
    ((ComputableInPolyTime.snd encNat encNat).comp hentry)
  exact (pt_addCapNat.comp ((hcap.prod hacc).prod hval)).of_enc_eq fun _ => congrArg encNat rfl

private lemma pt_evalVisBorderMask :
    ComputableInPolyTime
      (fun q : (((((((StackelbergVCTreeInstance × List ℕ) × ℕ) × ℕ) × List (ℕ × (ℕ × ℕ))) ×
          List ℕ) × List ℕ) × List ℕ) × ℕ =>
        evalVisBorderMask q.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2
          q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair encCompPar encUnary) encNat := by
  let encQ := encPair encCompPar encUnary
  have hpar := ComputableInPolyTime.fst encCompPar encUnary
  have hmask := ComputableInPolyTime.snd encCompPar encUnary
  have hborder := (ComputableInPolyTime.snd encComp2 encNatList).comp hpar
  have hp1 := (ComputableInPolyTime.fst encComp2 encNatList).comp hpar
  have hpinned := (ComputableInPolyTime.snd encComp1 encNatList).comp hp1
  have hp2 := (ComputableInPolyTime.fst encComp1 encNatList).comp hp1
  have hcompV := (ComputableInPolyTime.snd encVisBase encNatList).comp hp2
  have hp3 := (ComputableInPolyTime.fst encVisBase encNatList).comp hp2
  have hdp := (ComputableInPolyTime.snd encVisAllPar encVisDPMap).comp hp3
  have hp4 := (ComputableInPolyTime.fst encVisAllPar encVisDPMap).comp hp3
  have hB := (ComputableInPolyTime.snd (encPair encIO encNat) encUnary).comp hp4
  have hp5 := (ComputableInPolyTime.fst (encPair encIO encNat) encUnary).comp hp4
  have hcap := (ComputableInPolyTime.snd encIO encNat).comp hp5
  have hinstOrd := (ComputableInPolyTime.fst encIO encNat).comp hp5
  have hsold := (ComputableInPolyTime.listAppend encNat).comp
    (hpinned.prod (pt_maskSelectList.comp (hborder.prod hmask)))
  have hcompRev := pt_solveSoldLP.comp
    (((((hinstOrd.prod hcompV).prod hsold).prod hcap).prod hB))
  have hzipBorder := (ComputableInPolyTime.zipIdx encNat).comp hborder
  have hcapBound : PolyBounded (fun q => (encQ q).length)
      (fun q => (encNat q.1.1.1.1.1.1.2).length) := hcap.polyBounded_length
  have hchildSum := (ComputableInPolyTime.foldlWith_spec
    (encIn := encQ) (encP := encChildSumPar) (encB := encNat)
    (encA := encPair encNat encUnary) (encL := encList (encPair encNat encUnary))
    (par := fun q => ((q.1.1.1.1.1.1.2, q.1.1.1.1.2), q.2))
    (list := fun q => q.1.2.zipIdx)
    (init := fun _ => 0)
    (step := childSumStep)
    ((hcap.prod hdp).prod hmask) hzipBorder (ComputableInPolyTime.const 0) pt_childSumStep
    (invariant := fun q _ acc => acc ≤ q.1.1.1.1.1.1.2)
    (fun _ => Nat.zero_le _)
    (fun _ _ _ _ _ _ => addCapNat_le _ _ _)
    hcapBound
    (fun _ _ _ _ hinv => length_encNat_mono hinv)).1
  exact (pt_addCapNat.comp ((hcap.prod hcompRev).prod hchildSum)).of_enc_eq
    fun _ => congrArg encNat rfl

private def visCompMaskStep
    (par : ((((((StackelbergVCTreeInstance × List ℕ) × ℕ) × ℕ) × List (ℕ × (ℕ × ℕ))) ×
      List ℕ) × List ℕ) × List ℕ) (best mask : ℕ) : ℕ :=
  let cur := evalVisBorderMask par.1.1.1.1.1.1.1 par.1.1.1.1.1.1.2 par.1.1.1.1.1.2 par.1.1.1.1.2
    par.1.1.1.2 par.1.1.2 par.1.2 par.2 mask
  if decide (best < cur) then cur else best

private lemma pt_visCompMaskStep :
    ComputableInPolyTime
      (fun q : ((((((((StackelbergVCTreeInstance × List ℕ) × ℕ) × ℕ) × List (ℕ × (ℕ × ℕ))) ×
          List ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ =>
        visCompMaskStep q.1.1 q.1.2 q.2)
      (encPair (encPair encCompPar encNat) encUnary) encNat := by
  have hpar := (ComputableInPolyTime.fst encCompPar encNat).comp
    (ComputableInPolyTime.fst (encPair encCompPar encNat) encUnary)
  have hbest := (ComputableInPolyTime.snd encCompPar encNat).comp
    (ComputableInPolyTime.fst (encPair encCompPar encNat) encUnary)
  have hmask := ComputableInPolyTime.snd (encPair encCompPar encNat) encUnary
  have hcur := pt_evalVisBorderMask.comp (hpar.prod hmask)
  exact (ComputableInPolyTime.ite'
    (ComputableInPolyTime.binary_lt' hbest hcur) hcur hbest).of_enc_eq
    fun _ => congrArg encNat rfl

private lemma pt_solveVisComponent :
    ComputableInPolyTime
      (fun p : ((((((StackelbergVCTreeInstance × List ℕ) × ℕ) × ℕ) × List (ℕ × (ℕ × ℕ))) ×
          List ℕ) × List ℕ) × List ℕ =>
        solveVisComponent p.1.1.1.1.1.1.1 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2
          p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      encCompPar encNat := by
  have hid : ComputableInPolyTime (fun p : _ => p) encCompPar encCompPar :=
    ComputableInPolyTime.id' (encIn := encCompPar)
  have hborder := (ComputableInPolyTime.snd encComp2 encNatList).comp hid
  have hp1 := (ComputableInPolyTime.fst encComp2 encNatList).comp hid
  have hp2 := (ComputableInPolyTime.fst encComp1 encNatList).comp hp1
  have hp3 := (ComputableInPolyTime.fst encVisBase encNatList).comp hp2
  have hp4 := (ComputableInPolyTime.fst encVisAllPar encVisDPMap).comp hp3
  have hB := (ComputableInPolyTime.snd (encPair encIO encNat) encUnary).comp hp4
  have hp5 := (ComputableInPolyTime.fst (encPair encIO encNat) encUnary).comp hp4
  have hcap := (ComputableInPolyTime.snd encIO encNat).comp hp5
  have hnumMasks := ComputableInPolyTime.binary_min_unary' hB
    (ComputableInPolyTime.binary_two_pow.comp
      ((ComputableInPolyTime.length_list encNat).comp hborder))
  have hmasks := ComputableInPolyTime.unary_range' hnumMasks
  have hcapBound : PolyBounded (fun p => (encCompPar p).length)
      (fun p => (encNat p.1.1.1.1.1.2).length) := hcap.polyBounded_length
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encCompPar) (encP := encCompPar) (encB := encNat) (encA := encUnary)
    (encL := encList encUnary)
    (par := id)
    (list := fun p => List.range (min p.1.1.1.1.2 (2 ^ p.2.length)))
    (init := fun _ => 0)
    (step := visCompMaskStep)
    hid hmasks (ComputableInPolyTime.const 0) pt_visCompMaskStep
    (invariant := fun p _ best => best ≤ p.1.1.1.1.1.2)
    (fun _ => Nat.zero_le _)
    (fun p _ best mask _ hinv => by
      dsimp only [visCompMaskStep, evalVisBorderMask]
      split_ifs
      · exact addCapNat_le _ _ _
      · exact hinv)
    hcapBound
    (fun _ _ _ _ hinv => length_encNat_mono hinv)
  exact hfold.1.of_enc_eq fun _ => congrArg encNat rfl

/-! ### Bottom-up visibility DP and decider in polynomial time -/

private lemma pt_branchBorderList :
    ComputableInPolyTime
      (fun p : (StackelbergVCTreeInstance × ℕ) × ℕ => branchBorderList p.1.1 p.1.2 p.2)
      (encPair (encPair encInst encNat) encNat) encNatList := by
  let encIn := encPair (encPair encInst encNat) encNat
  have hinst := (ComputableInPolyTime.fst encInst encNat).comp
    (ComputableInPolyTime.fst (encPair encInst encNat) encNat)
  have hu := (ComputableInPolyTime.snd encInst encNat).comp
    (ComputableInPolyTime.fst (encPair encInst encNat) encNat)
  have hc := ComputableInPolyTime.snd (encPair encInst encNat) encNat
  have hvis := computableInPolyTime_visiblePriceableList.comp (hinst.prod hc)
  exact (ComputableInPolyTime.filterWithInput
    (test := fun p q => !(q == p.1.2)) hvis
    (pt_notB (ComputableInPolyTime.beq
      (ComputableInPolyTime.snd encIn encNat)
      (hu.comp (ComputableInPolyTime.fst encIn encNat))))).of_enc_eq
    fun _ => congrArg encNatList rfl

private lemma pt_branchCompVerts :
    ComputableInPolyTime
      (fun p : ((StackelbergVCTreeInstance × List ℕ) × ℕ) × ℕ =>
        branchCompVerts p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair encIO encNat) encNat) encNatList := by
  have h1 := ComputableInPolyTime.fst (encPair encIO encNat) encNat
  have hio := (ComputableInPolyTime.fst encIO encNat).comp h1
  have hinst := (ComputableInPolyTime.fst encInst encNatList).comp hio
  have hord := (ComputableInPolyTime.snd encInst encNatList).comp hio
  have hu := (ComputableInPolyTime.snd encIO encNat).comp h1
  have hc := ComputableInPolyTime.snd (encPair encIO encNat) encNat
  have hreach := computableInPolyTime_fixedReach.comp (hinst.prod hc)
  have hborder := pt_branchBorderList.comp ((hinst.prod hu).prod hc)
  let encAux1 := encPair encNatList encNat
  let encAux2 := encPair encAux1 encNatList
  let encAux := encPair encAux2 encNatList
  have hfilt : ComputableInPolyTime
      (fun r : ((List ℕ × ℕ) × List ℕ) × List ℕ =>
        r.1.1.1.filter fun v => (v == r.1.1.2) || r.1.2.contains v || r.2.contains v)
      encAux encNatList := by
    have hordR := (ComputableInPolyTime.fst encNatList encNat).comp
      ((ComputableInPolyTime.fst encAux1 encNatList).comp
        (ComputableInPolyTime.fst encAux2 encNatList))
    have huR := (ComputableInPolyTime.snd encNatList encNat).comp
      ((ComputableInPolyTime.fst encAux1 encNatList).comp
        (ComputableInPolyTime.fst encAux2 encNatList))
    have hreachR := (ComputableInPolyTime.snd encAux1 encNatList).comp
      (ComputableInPolyTime.fst encAux2 encNatList)
    have hborderR := ComputableInPolyTime.snd encAux2 encNatList
    exact ComputableInPolyTime.filterWithInput
      (test := fun r v => (v == r.1.1.2) || r.1.2.contains v || r.2.contains v) hordR
      (pt_orB
        (pt_orB
          (ComputableInPolyTime.beq (ComputableInPolyTime.snd encAux encNat)
            (huR.comp (ComputableInPolyTime.fst encAux encNat)))
          (ComputableInPolyTime.contains (hreachR.comp (ComputableInPolyTime.fst encAux encNat))
            (ComputableInPolyTime.snd encAux encNat)))
        (ComputableInPolyTime.contains (hborderR.comp (ComputableInPolyTime.fst encAux encNat))
          (ComputableInPolyTime.snd encAux encNat)))
  exact (hfilt.comp (((hord.prod hu).prod hreach).prod hborder)).of_enc_eq
    fun _ => congrArg encNatList rfl

private def encVisVertexPar :
    (((((StackelbergVCTreeInstance × List ℕ) × ℕ) × ℕ) × List (ℕ × (ℕ × ℕ))) × ℕ) ↪ List Bool :=
  encPair encVisBase encNat

private def visBranchStep
    (par : ((((StackelbergVCTreeInstance × List ℕ) × ℕ) × ℕ) × List (ℕ × (ℕ × ℕ))) × ℕ)
    (acc : ℕ × ℕ) (c : ℕ) : ℕ × ℕ :=
  let inst := par.1.1.1.1.1
  let ord := par.1.1.1.1.2
  let cap := par.1.1.1.2
  let budget := par.1.1.2
  let dpMap := par.1.2
  let u := par.2
  let compVerts := branchCompVerts inst ord u c
  let border := branchBorderList inst u c
  let yVal := solveVisComponent inst ord cap budget dpMap compVerts [u] border
  let nVal := solveVisComponent inst ord cap budget dpMap compVerts [] border
  (addCapNat cap acc.1 yVal, addCapNat cap acc.2 nVal)

private lemma pt_visBranchStep :
    ComputableInPolyTime
      (fun q : ((((((StackelbergVCTreeInstance × List ℕ) × ℕ) × ℕ) ×
          List (ℕ × (ℕ × ℕ))) × ℕ) × (ℕ × ℕ)) × ℕ =>
        visBranchStep q.1.1 q.1.2 q.2)
      (encPair (encPair encVisVertexPar encDPPair) encNat) encDPPair := by
  have hpar := (ComputableInPolyTime.fst encVisVertexPar encDPPair).comp
    (ComputableInPolyTime.fst (encPair encVisVertexPar encDPPair) encNat)
  have hacc := (ComputableInPolyTime.snd encVisVertexPar encDPPair).comp
    (ComputableInPolyTime.fst (encPair encVisVertexPar encDPPair) encNat)
  have hc := ComputableInPolyTime.snd (encPair encVisVertexPar encDPPair) encNat
  have hbase := (ComputableInPolyTime.fst encVisBase encNat).comp hpar
  have hu := (ComputableInPolyTime.snd encVisBase encNat).comp hpar
  have hp4 := (ComputableInPolyTime.fst encVisAllPar encVisDPMap).comp hbase
  have hp5 := (ComputableInPolyTime.fst (encPair encIO encNat) encUnary).comp hp4
  have hcap := (ComputableInPolyTime.snd encIO encNat).comp hp5
  have hio := (ComputableInPolyTime.fst encIO encNat).comp hp5
  have hinst := (ComputableInPolyTime.fst encInst encNatList).comp hio
  have hcompV := pt_branchCompVerts.comp ((hio.prod hu).prod hc)
  have hborder := pt_branchBorderList.comp ((hinst.prod hu).prod hc)
  have hpinY := hu.cons' (ComputableInPolyTime.const [])
  have hpinN : ComputableInPolyTime
      (fun _ : ((((((StackelbergVCTreeInstance × List ℕ) × ℕ) × ℕ) ×
          List (ℕ × (ℕ × ℕ))) × ℕ) × (ℕ × ℕ)) × ℕ => ([] : List ℕ))
      (encPair (encPair encVisVertexPar encDPPair) encNat) encNatList :=
    ComputableInPolyTime.const []
  have hyVal := pt_solveVisComponent.comp (((hbase.prod hcompV).prod hpinY).prod hborder)
  have hnVal := pt_solveVisComponent.comp (((hbase.prod hcompV).prod hpinN).prod hborder)
  have ha1 := (ComputableInPolyTime.fst encNat encNat).comp hacc
  have ha2 := (ComputableInPolyTime.snd encNat encNat).comp hacc
  exact ((pt_addCapNat.comp ((hcap.prod ha1).prod hyVal)).prod
    (pt_addCapNat.comp ((hcap.prod ha2).prod hnVal))).of_enc_eq
    fun _ => congrArg encDPPair rfl

private lemma pt_computeVisVertexDP :
    ComputableInPolyTime
      (fun p : ((((StackelbergVCTreeInstance × List ℕ) × ℕ) × ℕ) × List (ℕ × (ℕ × ℕ))) × ℕ =>
        computeVisVertexDP p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      encVisVertexPar encDPPair := by
  have hid : ComputableInPolyTime (fun p : _ => p) encVisVertexPar encVisVertexPar :=
    ComputableInPolyTime.id' (encIn := encVisVertexPar)
  have hbase := (ComputableInPolyTime.fst encVisBase encNat).comp hid
  have hu := (ComputableInPolyTime.snd encVisBase encNat).comp hid
  have hp4 := (ComputableInPolyTime.fst encVisAllPar encVisDPMap).comp hbase
  have hp5 := (ComputableInPolyTime.fst (encPair encIO encNat) encUnary).comp hp4
  have hcap := (ComputableInPolyTime.snd encIO encNat).comp hp5
  have hio := (ComputableInPolyTime.fst encIO encNat).comp hp5
  have hinst := (ComputableInPolyTime.fst encInst encNatList).comp hio
  have hord := (ComputableInPolyTime.snd encInst encNatList).comp hio
  have hcs := computableInPolyTime_childrenOf.comp
    (((encStackelbergVCTreeInstance_graph_polyTime hinst).prod hord).prod hu)
  have hbound : PolyBounded (fun p => (encVisVertexPar p).length)
      (fun p => 3 * (encNat p.1.1.1.2).length + 1) :=
    ((PolyBounded.const 3).mul hcap.polyBounded_length).add (PolyBounded.const 1)
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encVisVertexPar) (encP := encVisVertexPar) (encB := encDPPair) (encA := encNat)
    (encL := encList encNat)
    (par := id)
    (list := fun p => childrenOf p.1.1.1.1.1.graph p.1.1.1.1.2 p.2)
    (init := fun _ => (0, 0))
    (step := visBranchStep)
    hid hcs (ComputableInPolyTime.const (0, 0)) pt_visBranchStep
    (invariant := fun p _ acc => acc.1 ≤ p.1.1.1.2 ∧ acc.2 ≤ p.1.1.1.2)
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun _ _ _ _ _ _ => ⟨addCapNat_le _ _ _, addCapNat_le _ _ _⟩)
    hbound
    (fun _ _ _ _ hinv => length_encDPPair_le hinv.1 hinv.2)
  exact hfold.1.of_enc_eq fun _ => congrArg encDPPair rfl

private def visAllStep (par : ((StackelbergVCTreeInstance × List ℕ) × ℕ) × ℕ)
    (dpMap : List (ℕ × (ℕ × ℕ))) (u : ℕ) : List (ℕ × (ℕ × ℕ)) :=
  if par.1.1.1.priceable.contains u then
    (u, computeVisVertexDP par.1.1.1 par.1.1.2 par.1.2 par.2 dpMap u) :: dpMap
  else dpMap

private lemma pt_visAllStep :
    ComputableInPolyTime
      (fun q : ((((StackelbergVCTreeInstance × List ℕ) × ℕ) × ℕ) × List (ℕ × (ℕ × ℕ))) × ℕ =>
        visAllStep q.1.1 q.1.2 q.2)
      encVisVertexPar encVisDPMap := by
  have hid : ComputableInPolyTime (fun q : _ => q) encVisVertexPar encVisVertexPar :=
    ComputableInPolyTime.id' (encIn := encVisVertexPar)
  have hbase := (ComputableInPolyTime.fst encVisBase encNat).comp hid
  have hu := (ComputableInPolyTime.snd encVisBase encNat).comp hid
  have hdp := (ComputableInPolyTime.snd encVisAllPar encVisDPMap).comp hbase
  have hp4 := (ComputableInPolyTime.fst encVisAllPar encVisDPMap).comp hbase
  have hp5 := (ComputableInPolyTime.fst (encPair encIO encNat) encUnary).comp hp4
  have hio := (ComputableInPolyTime.fst encIO encNat).comp hp5
  have hinst := (ComputableInPolyTime.fst encInst encNatList).comp hio
  have hisP := ComputableInPolyTime.contains
    (encStackelbergVCTreeInstance_priceable_polyTime hinst) hu
  have hpair := pt_computeVisVertexDP
  exact (ComputableInPolyTime.ite' hisP ((hu.prod hpair).cons' hdp) hdp).of_enc_eq
    fun _ => congrArg encVisDPMap rfl

private lemma computeVisVertexDP_le (inst : StackelbergVCTreeInstance) (ord : List ℕ)
    (cap budget : ℕ) (dpMap : List (ℕ × (ℕ × ℕ))) (u : ℕ) :
    (computeVisVertexDP inst ord cap budget dpMap u).1 ≤ cap ∧
    (computeVisVertexDP inst ord cap budget dpMap u).2 ≤ cap := by
  dsimp only [computeVisVertexDP]
  have hfold : ∀ (l : List ℕ) (acc : ℕ × ℕ), acc.1 ≤ cap ∧ acc.2 ≤ cap →
      (l.foldl (fun a c =>
        let compVerts := branchCompVerts inst ord u c
        let border := branchBorderList inst u c
        let yVal := solveVisComponent inst ord cap budget dpMap compVerts [u] border
        let nVal := solveVisComponent inst ord cap budget dpMap compVerts [] border
        (addCapNat cap a.1 yVal, addCapNat cap a.2 nVal)) acc).1 ≤ cap ∧
      (l.foldl (fun a c =>
        let compVerts := branchCompVerts inst ord u c
        let border := branchBorderList inst u c
        let yVal := solveVisComponent inst ord cap budget dpMap compVerts [u] border
        let nVal := solveVisComponent inst ord cap budget dpMap compVerts [] border
        (addCapNat cap a.1 yVal, addCapNat cap a.2 nVal)) acc).2 ≤ cap := by
    intro l; induction l with
    | nil => intro acc h; exact h
    | cons _ _ ih => intro _ _; exact ih _ ⟨addCapNat_le _ _ _, addCapNat_le _ _ _⟩
  exact hfold _ _ ⟨Nat.zero_le _, Nat.zero_le _⟩

private lemma pt_visDPAllTables :
    ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ => visDPAllTables p.1 p.2)
      (encPair encInst encUnary) encVisDPMap := by
  let encIn := encPair encInst encUnary
  have hinst := ComputableInPolyTime.fst encInst encUnary
  have hB := ComputableInPolyTime.snd encInst encUnary
  have hord := computableInPolyTime_bfsOrder.comp
    (encStackelbergVCTreeInstance_graph_polyTime hinst)
  have hcap := pt_sumWeightsNat.comp hinst
  have hrev := ComputableInPolyTime.listReverseWithInput hord
  have hpar : ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ =>
        (((p.1, bfsOrder p.1.graph), sumWeightsNat p.1), p.2))
      encIn encVisAllPar :=
    ((hinst.prod hord).prod hcap).prod hB
  have hordLen : PolyBounded (fun p => (encIn p).length)
      (fun p => (encList encNat (bfsOrder p.1.graph)).length) := hord.polyBounded_length
  have hcapLen : PolyBounded (fun p => (encIn p).length)
      (fun p => (encNat (sumWeightsNat p.1)).length) := hcap.polyBounded_length
  have hmapBound : PolyBounded (fun p => (encIn p).length)
      (fun p => (encList encNat (bfsOrder p.1.graph)).length *
        (2 * (2 * (encList encNat (bfsOrder p.1.graph)).length +
          3 * (encNat (sumWeightsNat p.1)).length + 2) + 1)) :=
    hordLen.mul
      (((PolyBounded.const 2).mul
        ((((PolyBounded.const 2).mul hordLen).add
          ((PolyBounded.const 3).mul hcapLen)).add (PolyBounded.const 2))).add
        (PolyBounded.const 1))
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encVisAllPar) (encB := encVisDPMap) (encA := encNat)
    (encL := encList encNat)
    (par := fun p => (((p.1, bfsOrder p.1.graph), sumWeightsNat p.1), p.2))
    (list := fun p => (bfsOrder p.1.graph).reverse)
    (init := fun _ => [])
    (step := visAllStep)
    hpar hrev (ComputableInPolyTime.const []) pt_visAllStep
    (invariant := fun p consumed dpMap =>
      dpMap.length ≤ consumed.length ∧
      ∀ e ∈ dpMap, e.1 ∈ bfsOrder p.1.graph ∧
        e.2.1 ≤ sumWeightsNat p.1 ∧ e.2.2 ≤ sumWeightsNat p.1)
    (fun _ => ⟨le_rfl, fun _ h => nomatch h⟩)
    (fun p consumed dpMap u hpref hinv => by
      dsimp only [visAllStep]
      by_cases huP : p.1.priceable.contains u
      · simp only [huP, ↓reduceIte]
        have huMem : u ∈ bfsOrder p.1.graph := List.mem_reverse.mp (hpref.subset (by simp))
        have hle := computeVisVertexDP_le p.1 (bfsOrder p.1.graph) (sumWeightsNat p.1) p.2 dpMap u
        refine ⟨by simp; omega, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨huMem, hle.1, hle.2⟩
        · exact hinv.2 e hrest
      · simp only [huP, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by simp; omega, hinv.2⟩)
    hmapBound
    (fun p consumed dpMap hpref ⟨hlen, hall⟩ => by
      have hdlen : dpMap.length ≤ (encList encNat (bfsOrder p.1.graph)).length := by
        have h1 : consumed.length ≤ (bfsOrder p.1.graph).length := by simpa using hpref.length_le
        have h2 := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
          (bfsOrder p.1.graph)
        omega
      have helem : ∀ e ∈ dpMap,
          (encDPEntry e).length ≤ 2 * (encList encNat (bfsOrder p.1.graph)).length +
            3 * (encNat (sumWeightsNat p.1)).length + 2 := fun e he => by
        obtain ⟨hmem, h1, h2⟩ := hall e he
        dsimp only [encDPEntry]
        rw [length_encPair]
        have he1 := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          (bfsOrder p.1.graph) e.1 hmem
        have he2 := length_encDPPair_le h1 h2
        omega
      exact (length_encList_le encDPEntry dpMap helem).trans
        (Nat.mul_le_mul_right _ hdlen))
  exact hfold.1.of_enc_eq fun _ => congrArg encVisDPMap rfl

private lemma pt_visValList :
    ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ => visValList p.1 p.2)
      (encPair encInst encUnary) encNat := by
  have hinst := ComputableInPolyTime.fst encInst encUnary
  have hB := ComputableInPolyTime.snd encInst encUnary
  have hord := computableInPolyTime_bfsOrder.comp
    (encStackelbergVCTreeInstance_graph_polyTime hinst)
  have hcap := pt_sumWeightsNat.comp hinst
  have hdp := pt_visDPAllTables
  have hroot := ComputableInPolyTime.listHeadDWithInput hord (ComputableInPolyTime.const 0)
  have hisP := ComputableInPolyTime.contains
    (encStackelbergVCTreeInstance_priceable_polyTime hinst) hroot
  have hlu := pt_lookupVisDP.comp (hdp.prod hroot)
  have he1 := (ComputableInPolyTime.fst encNat encNat).comp hlu
  have he2 := (ComputableInPolyTime.snd encNat encNat).comp hlu
  have hbranchP := ComputableInPolyTime.ite' (ComputableInPolyTime.binary_lt' he1 he2) he2 he1
  have hreach := computableInPolyTime_fixedReach.comp (hinst.prod hroot)
  have hborder := computableInPolyTime_visiblePriceableList.comp (hinst.prod hroot)
  let encTop1 := encPair encNatList encNatList
  let encTopAux := encPair encTop1 encNatList
  have htopComp : ComputableInPolyTime
      (fun r : (List ℕ × List ℕ) × List ℕ =>
        r.1.1.filter fun v => r.1.2.contains v || r.2.contains v)
      encTopAux encNatList :=
    ComputableInPolyTime.filterWithInput
      (test := fun r v => r.1.2.contains v || r.2.contains v)
      ((ComputableInPolyTime.fst encNatList encNatList).comp
        (ComputableInPolyTime.fst encTop1 encNatList))
      (pt_orB
        (ComputableInPolyTime.contains
          (((ComputableInPolyTime.snd encNatList encNatList).comp
            (ComputableInPolyTime.fst encTop1 encNatList)).comp
            (ComputableInPolyTime.fst encTopAux encNat))
          (ComputableInPolyTime.snd encTopAux encNat))
        (ComputableInPolyTime.contains
          ((ComputableInPolyTime.snd encTop1 encNatList).comp
            (ComputableInPolyTime.fst encTopAux encNat))
          (ComputableInPolyTime.snd encTopAux encNat)))
  have hcompV := htopComp.comp ((hord.prod hreach).prod hborder)
  have hbase := ((((hinst.prod hord).prod hcap).prod hB).prod hdp)
  have hbranchF := pt_solveVisComponent.comp
    (((hbase.prod hcompV).prod (ComputableInPolyTime.const ([] : List ℕ))).prod hborder)
  exact (ComputableInPolyTime.ite' hisP hbranchP hbranchF).of_enc_eq fun _ => congrArg encNat rfl

/-- Polynomial-time computability of `visDecidePadded` on `(inst, budget)` with `budget` in
unary (`encUnary`). -/
theorem computableInPolyTime_visDecidePadded :
    ComputableInPolyTime visDecidePadded
      (encPair encStackelbergVCTreeInstance encUnary) encBool := by
  have hinst := ComputableInPolyTime.fst encInst encUnary
  have hnotTree := pt_notB (computableInPolyTime_isTreeBool.comp
    (encStackelbergVCTreeInstance_graph_polyTime hinst))
  have hadj := computableInPolyTime_hasAdjPriceableBool.comp hinst
  have htarget := encStackelbergVCTreeInstance_target_polyTime hinst
  have hval := pt_visValList
  have hge := pt_notB (ComputableInPolyTime.binary_lt' hval htarget)
  refine (ComputableInPolyTime.ite' hnotTree (ComputableInPolyTime.const false)
    (ComputableInPolyTime.ite' hadj (ComputableInPolyTime.const true) hge)).of_enc_eq fun p => ?_
  dsimp only [visDecidePadded]
  cases ht : isTreeBool p.1.graph
  · simp [ht]
  · cases ha : hasAdjPriceableBool p.1
    · by_cases hle : p.1.target ≤ visValList p.1 p.2
      · have hnotlt : ¬visValList p.1 p.2 < p.1.target := by omega
        simp [ht, ha, hle, hnotlt]
      · have hlt : visValList p.1 p.2 < p.1.target := by omega
        simp [ht, ha, hle, hlt]
    · simp [ht, ha]

end VisDPPolyTime

end Papers.arxiv_2607_16078
