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

public import Papers.arxiv_2607_16078.LCABase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time LCA-Tree Dynamic Program and Branch Transition

This module defines the linear-time bottom-up dynamic programming algorithm (`lcaDPAux`), top-down
pricing extractor (`extractPricesAcc`), and general solver (`solveLCATree`, `solveLCATreeGeneral`)
for Stackelberg Vertex Cover on LCA trees (Section 1.2, lines 252–254; Section 3.1,
lines 758–836 of `arXiv:2607.16078`), proves their `O(|V|)` runtime bounds in
`Cslib.Algorithms.Lean.TimeM ℕ`, and establishes the exact correctness of the component branch
transition `lcaBranchCombine`.

## Main definitions

* `Papers.arxiv_2607_16078.RootedTree.IsLCASubtree`.
* `Papers.arxiv_2607_16078.LCAChoice`, `LCANodeRes`, `priceLookup`.
* `Papers.arxiv_2607_16078.lcaBranchCombine`, `lcaDPAux`, `solveLCATree`, `hasAdjPriceable`,
  `solveLCATreeGeneral`.

## Main results

* `Papers.arxiv_2607_16078.RootedTree.isLCASubtree_of_isLCATree`.
* `Papers.arxiv_2607_16078.lcaDPAux_time_le`, `solveLCATree_time_le`,
  `hasAdjPriceable_time_le`, `hasAdjPriceable_ret_iff`, `solveLCATreeGeneral_time_le`.
* `Papers.arxiv_2607_16078.lcaBranchCombine_spec`.
-/

public section

namespace Papers.arxiv_2607_16078

open scoped ENNReal NNReal BigOperators
open Cslib.Algorithms.Lean
open SimpleGraph

section LCADPDefs

variable {V : Type*}

/-- Compact top-down choice tree produced by `lcaDPAux`, allowing `O(|V|)` reconstruction of an
optimal pricing without repeated list concatenation. -/
inductive LCAChoice (V : Type*)
  | mk (u : V) (sold : Bool) (localPrice : ℝ≥0) (children : List (ℝ≥0 × LCAChoice V))

/-- Structural induction principle for `LCAChoice`. -/
theorem LCAChoice.recOn' {P : LCAChoice V → Prop}
    (h : ∀ u sold loc cs, (∀ p ∈ cs, P p.2) → P (.mk u sold loc cs)) :
    ∀ ch, P ch
  | .mk u sold loc cs => h u sold loc cs (recList cs)
where
  recList : ∀ (l : List (ℝ≥0 × LCAChoice V)), ∀ p ∈ l, P p.2
  | [], _, hp => nomatch hp
  | (_, ch) :: rest, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact LCAChoice.recOn' h ch
    · exact recList rest p hrest

/-- Root vertex of an `LCAChoice` tree. -/
def LCAChoice.root : LCAChoice V → V
  | .mk u _ _ _ => u

@[simp] theorem LCAChoice.root_mk (u : V) (s : Bool) (loc : ℝ≥0)
    (cs : List (ℝ≥0 × LCAChoice V)) : (LCAChoice.mk u s loc cs).root = u := by rfl

/-- Whether the root vertex of an `LCAChoice` tree is sold. -/
def LCAChoice.sold : LCAChoice V → Bool
  | .mk _ s _ _ => s

@[simp] theorem LCAChoice.sold_mk (u : V) (s : Bool) (loc : ℝ≥0)
    (cs : List (ℝ≥0 × LCAChoice V)) : (LCAChoice.mk u s loc cs).sold = s := by rfl

mutual
/-- Number of choice-tree nodes (bounded by the number of priceable vertices in the subtree). -/
def LCAChoice.size : LCAChoice V → ℕ
  | .mk _ _ _ cs => 1 + LCAChoice.sizeList cs

/-- Sum of `LCAChoice.size` over a list of child choices. -/
def LCAChoice.sizeList : List (ℝ≥0 × LCAChoice V) → ℕ
  | [] => 0
  | (_, ch) :: rest => ch.size + LCAChoice.sizeList rest
end

mutual
/-- Single-pass top-down pricing extraction in `TimeM ℕ` using a difference-list accumulator
(`O(1)` per node, linear total time). -/
def extractPricesAcc (extra : ℝ≥0) (acc : List (V × ℝ≥0∞)) :
    LCAChoice V → TimeM ℕ (List (V × ℝ≥0∞))
  | .mk u sold loc cs =>
    let entry : V × ℝ≥0∞ := if sold then (u, ((extra + loc : ℝ≥0) : ℝ≥0∞)) else (u, ⊤)
    let r := extractPricesFold cs (entry :: acc)
    ⟨r.ret, r.time + 1⟩

/-- Fold `extractPricesAcc` across a list of child choices. -/
def extractPricesFold : List (ℝ≥0 × LCAChoice V) → List (V × ℝ≥0∞) → TimeM ℕ (List (V × ℝ≥0∞))
  | [], acc => ⟨acc, 0⟩
  | (pv, ch) :: rest, acc =>
    let r1 := extractPricesAcc pv acc ch
    let r2 := extractPricesFold rest r1.ret
    ⟨r2.ret, r1.time + r2.time + 1⟩
end

theorem extractPricesAcc_time_le (extra : ℝ≥0) (acc : List (V × ℝ≥0∞)) (ch : LCAChoice V) :
    (extractPricesAcc extra acc ch).time + 1 ≤ 2 * ch.size := by
  refine LCAChoice.recOn' (P := fun c => ∀ e a, (extractPricesAcc e a c).time + 1 ≤ 2 * c.size)
    (fun u sold loc cs ih e a => ?_) ch extra acc
  simp only [extractPricesAcc, LCAChoice.size]
  suffices h : ∀ (l : List (ℝ≥0 × LCAChoice V)) (a' : List (V × ℝ≥0∞)),
      (∀ p ∈ l, ∀ e' a'', (extractPricesAcc e' a'' p.2).time + 1 ≤ 2 * p.2.size) →
      (extractPricesFold l a').time ≤ 2 * LCAChoice.sizeList l by
    have := h cs ((if sold then (u, ((e + loc : ℝ≥0) : ℝ≥0∞)) else (u, ⊤)) :: a) ih
    omega
  intro l
  induction l with
  | nil => intro _ _; simp [extractPricesFold, LCAChoice.sizeList]
  | cons p rest ihr =>
    intro a' hall; rcases p with ⟨pv, c⟩
    simp only [extractPricesFold, LCAChoice.sizeList]
    have h1 := hall (pv, c) List.mem_cons_self pv a'
    dsimp only at h1
    have h2 := ihr (extractPricesAcc pv a' c).ret fun q hq => hall q (List.mem_cons_of_mem _ hq)
    omega

/-- Convert an association list of `(u, price)` pairs into a `Pricing V` (defaulting to `⊤`). -/
def priceLookup [DecidableEq V] (ls : List (V × ℝ≥0∞)) (v : V) : ℝ≥0∞ :=
  match ls.find? (fun p => decide (p.1 = v)) with
  | some (_, c) => c
  | none => ⊤

mutual
/-- Semantics of an `LCAChoice` tree as a `Pricing V` given an extra price `extra : ℝ≥0`
contributed to the choice root by its parent component. -/
def LCAChoice.evalPricing [DecidableEq V] (extra : ℝ≥0) : LCAChoice V → Pricing V
  | .mk u sold loc cs => fun v =>
    if v = u then (if sold then ((extra + loc : ℝ≥0) : ℝ≥0∞) else ⊤)
    else LCAChoice.evalPricingList cs v

/-- Pointwise minimum of `LCAChoice.evalPricing` across a list of child choices. -/
def LCAChoice.evalPricingList [DecidableEq V] : List (ℝ≥0 × LCAChoice V) → Pricing V
  | [] => fun _ => ⊤
  | (pv, ch) :: rest => fun v => min (ch.evalPricing pv v) (LCAChoice.evalPricingList rest v)
end

theorem LCAChoice.evalPricing_mk [DecidableEq V] (extra : ℝ≥0) (u : V) (sold : Bool) (loc : ℝ≥0)
    (cs : List (ℝ≥0 × LCAChoice V)) (v : V) :
    (LCAChoice.mk u sold loc cs).evalPricing extra v =
      if v = u then (if sold then ((extra + loc : ℝ≥0) : ℝ≥0∞) else ⊤)
      else LCAChoice.evalPricingList cs v := by rfl

theorem LCAChoice.evalPricingList_nil [DecidableEq V] (v : V) :
    LCAChoice.evalPricingList ([] : List (ℝ≥0 × LCAChoice V)) v = ⊤ := by rfl

theorem LCAChoice.evalPricingList_cons [DecidableEq V] (pv : ℝ≥0) (ch : LCAChoice V)
    (rest : List (ℝ≥0 × LCAChoice V)) (v : V) :
    LCAChoice.evalPricingList ((pv, ch) :: rest) v =
      min (ch.evalPricing pv v) (LCAChoice.evalPricingList rest v) := by rfl

mutual
/-- Vertices recorded in an `LCAChoice` tree. -/
def LCAChoice.keys : LCAChoice V → List V
  | .mk u _ _ cs => u :: LCAChoice.keysList cs

/-- Concatenated list of vertices recorded across a list of child choices. -/
def LCAChoice.keysList : List (ℝ≥0 × LCAChoice V) → List V
  | [] => []
  | (_, ch) :: rest => ch.keys ++ LCAChoice.keysList rest
end

theorem LCAChoice.keys_mk (u : V) (sold : Bool) (loc : ℝ≥0) (cs : List (ℝ≥0 × LCAChoice V)) :
    (LCAChoice.mk u sold loc cs).keys = u :: LCAChoice.keysList cs := by rfl

theorem LCAChoice.keysList_nil :
    LCAChoice.keysList ([] : List (ℝ≥0 × LCAChoice V)) = [] := by rfl

theorem LCAChoice.keysList_cons (pv : ℝ≥0) (ch : LCAChoice V) (rest : List (ℝ≥0 × LCAChoice V)) :
    LCAChoice.keysList ((pv, ch) :: rest) = ch.keys ++ LCAChoice.keysList rest := by rfl

/-- Bottom-up DP state returned at each node of `t : RootedTree V`. -/
inductive LCANodeRes (V : Type*)
  | priceable (u : V) (revYes revNo : ℝ≥0) (chYes chNo : LCAChoice V)
  | pureFixed (vcInc vcExc : ℝ≥0)
  | fixedWithPrice (v : V) (m11 m10 m01 : ℝ≥0) (m00 : WithTop ℝ≥0)
      (revYes revNo : ℝ≥0) (chYes chNo : LCAChoice V)

/-- Component transition for a single priceable branch `T_{u, v}` with boundary costs
`(m11, m10, m01, m00)` and subtree DP values `(revYes, revNo)`:
returns `((bestYesVal, puYes, pvYes, chForYes), (bestNoVal, pvNo, chForNo))`. -/
noncomputable def lcaBranchCombine (m11 m10 m01 : ℝ≥0) (m00 : WithTop ℝ≥0)
    (revYes revNo : ℝ≥0) (chYes chNo : LCAChoice V) :
    (ℝ≥0 × ℝ≥0 × ℝ≥0 × LCAChoice V) × (ℝ≥0 × ℝ≥0 × LCAChoice V) :=
  let duv := min m11 m01
  let du := minNNWithTop m10 m00
  let dv := m11
  let d0 := m10
  let a := dv - duv
  let b := du - duv
  let c := d0 - duv
  let puYY := min a c
  let pvYY := min b (c - puYY)
  let valYY := puYY + pvYY + revYes
  let puYN := d0 - du
  let valYN := puYN + revNo
  let bestYes :=
    if valYN ≤ valYY then (valYY, puYY, pvYY, chYes) else (valYN, puYN, 0, chNo)
  let pvNY := d0 - dv
  let valNY := pvNY + revYes
  let valNN := revNo
  let bestNo :=
    if valNN ≤ valNY then (valNY, pvNY, chYes) else (valNN, 0, chNo)
  (bestYes, bestNo)

/-- Accumulator while folding children of a priceable node `u ∈ P`. -/
structure PriceableAcc (V : Type*) where
  /-- Accumulated optimal revenue when `u` is sold. -/
  sumYes : ℝ≥0
  /-- Accumulated local price contribution at `u` when `u` is sold. -/
  locYes : ℝ≥0
  /-- Child pricing choice trees when `u` is sold. -/
  csYes : List (ℝ≥0 × LCAChoice V)
  /-- Accumulated optimal revenue when `u` is not sold. -/
  sumNo : ℝ≥0
  /-- Child pricing choice trees when `u` is not sold. -/
  csNo : List (ℝ≥0 × LCAChoice V)

/-- Accumulator while folding children of a fixed-price node `x ∉ P`. -/
structure FixedAcc (V : Type*) where
  /-- Accumulated minimum vertex cover cost across pure-fixed child subtrees. -/
  sumMin : ℝ≥0
  /-- Accumulated root-included vertex cover cost across pure-fixed child subtrees. -/
  sumInc : ℝ≥0
  /-- Unique child branch seeing a priceable descendant `v`, if one exists. -/
  priceChild : Option (V × ℝ≥0 × ℝ≥0 × ℝ≥0 × WithTop ℝ≥0 × ℝ≥0 × ℝ≥0 × LCAChoice V × LCAChoice V)

mutual
/-- Single-pass bottom-up linear-time LCA-tree DP in `TimeM ℕ`. -/
noncomputable def lcaDPAux [DecidableEq V] (P : Finset V) (w : V → ℝ≥0) :
    RootedTree V → TimeM ℕ (LCANodeRes V)
  | .node x cs =>
    if x ∈ P then
      let f := lcaFoldPriceable P w cs
      let chYes := LCAChoice.mk x true f.ret.locYes f.ret.csYes
      let chNo := LCAChoice.mk x false 0 f.ret.csNo
      ⟨.priceable x f.ret.sumYes f.ret.sumNo chYes chNo, f.time + 1⟩
    else
      let f := lcaFoldFixed P w cs
      match f.ret.priceChild with
      | none => ⟨.pureFixed (w x + f.ret.sumMin) f.ret.sumInc, f.time + 1⟩
      | some (v, a11, a10, b11, b10, revY, revN, chY, chN) =>
        ⟨.fixedWithPrice v (w x + f.ret.sumMin + a11) (w x + f.ret.sumMin + a10)
          (f.ret.sumInc + b11) (addNNWithTop f.ret.sumInc b10) revY revN chY chN,
          f.time + 1⟩

/-- Fold `lcaDPAux` across the children of a priceable node `x ∈ P`. -/
noncomputable def lcaFoldPriceable [DecidableEq V] (P : Finset V) (w : V → ℝ≥0) :
    List (RootedTree V) → TimeM ℕ (PriceableAcc V)
  | [] => ⟨⟨0, 0, [], 0, []⟩, 0⟩
  | c :: rest =>
    let rC := lcaDPAux P w c
    let rR := lcaFoldPriceable P w rest
    let acc := rR.ret
    let next : PriceableAcc V :=
      match rC.ret with
      | .pureFixed inc exc =>
        let p0 := inc - min inc exc
        { acc with sumYes := p0 + acc.sumYes, locYes := p0 + acc.locYes }
      | .fixedWithPrice _ m11 m10 m01 m00 revY revN chY chN =>
        let ((vY, puY, pvY, cY), (vN, pvN, cN)) :=
          lcaBranchCombine m11 m10 m01 m00 revY revN chY chN
        { acc with
          sumYes := vY + acc.sumYes
          locYes := puY + acc.locYes
          csYes := (pvY, cY) :: acc.csYes
          sumNo := vN + acc.sumNo
          csNo := (pvN, cN) :: acc.csNo }
      | .priceable _ _ _ _ _ => acc
    ⟨next, rC.time + rR.time + 1⟩

/-- Fold `lcaDPAux` across the children of a fixed-price node `x ∉ P`. -/
noncomputable def lcaFoldFixed [DecidableEq V] (P : Finset V) (w : V → ℝ≥0) :
    List (RootedTree V) → TimeM ℕ (FixedAcc V)
  | [] => ⟨⟨0, 0, none⟩, 0⟩
  | c :: rest =>
    let rC := lcaDPAux P w c
    let rR := lcaFoldFixed P w rest
    let acc := rR.ret
    let next : FixedAcc V :=
      match rC.ret with
      | .pureFixed inc exc =>
        { acc with sumMin := min inc exc + acc.sumMin, sumInc := inc + acc.sumInc }
      | .priceable v revY revN chY chN =>
        { acc with priceChild := some (v, 0, 0, 0, ⊤, revY, revN, chY, chN) }
      | .fixedWithPrice v m11 m10 m01 m00 revY revN chY chN =>
        { acc with
          priceChild := some (v, min m11 m01, minNNWithTop m10 m00, m11, some m10,
            revY, revN, chY, chN) }
    ⟨next, rC.time + rR.time + 1⟩
end

theorem lcaDPAux_node_mem [DecidableEq V] {P : Finset V} (w : V → ℝ≥0) {x : V} (hx : x ∈ P)
    (cs : List (RootedTree V)) :
    (lcaDPAux P w (.node x cs)).ret =
      let f := (lcaFoldPriceable P w cs).ret
      .priceable x f.sumYes f.sumNo (.mk x true f.locYes f.csYes) (.mk x false 0 f.csNo) := by
  simp [lcaDPAux, hx]

theorem lcaDPAux_node_notMem [DecidableEq V] {P : Finset V} (w : V → ℝ≥0) {x : V} (hx : x ∉ P)
    (cs : List (RootedTree V)) :
    (lcaDPAux P w (.node x cs)).ret =
      let f := (lcaFoldFixed P w cs).ret
      match f.priceChild with
      | none => .pureFixed (w x + f.sumMin) f.sumInc
      | some (v, a11, a10, b11, b10, revY, revN, chY, chN) =>
        .fixedWithPrice v (w x + f.sumMin + a11) (w x + f.sumMin + a10)
          (f.sumInc + b11) (addNNWithTop f.sumInc b10) revY revN chY chN := by
  simp only [lcaDPAux, hx, ↓reduceIte]
  cases (lcaFoldFixed P w cs).ret.priceChild <;> rfl

theorem lcaFoldPriceable_nil [DecidableEq V] (P : Finset V) (w : V → ℝ≥0) :
    (lcaFoldPriceable P w []).ret = ⟨0, 0, [], 0, []⟩ := by rfl

theorem lcaFoldPriceable_cons [DecidableEq V] (P : Finset V) (w : V → ℝ≥0) (c : RootedTree V)
    (rest : List (RootedTree V)) :
    (lcaFoldPriceable P w (c :: rest)).ret =
      let acc := (lcaFoldPriceable P w rest).ret
      match (lcaDPAux P w c).ret with
      | .pureFixed inc exc =>
        let p0 := inc - min inc exc
        { acc with sumYes := p0 + acc.sumYes, locYes := p0 + acc.locYes }
      | .fixedWithPrice _ m11 m10 m01 m00 revY revN chY chN =>
        let ((vY, puY, pvY, cY), (vN, pvN, cN)) :=
          lcaBranchCombine m11 m10 m01 m00 revY revN chY chN
        { acc with
          sumYes := vY + acc.sumYes
          locYes := puY + acc.locYes
          csYes := (pvY, cY) :: acc.csYes
          sumNo := vN + acc.sumNo
          csNo := (pvN, cN) :: acc.csNo }
      | .priceable _ _ _ _ _ => acc := by rfl

theorem lcaFoldFixed_nil [DecidableEq V] (P : Finset V) (w : V → ℝ≥0) :
    (lcaFoldFixed P w []).ret = ⟨0, 0, none⟩ := by rfl

theorem lcaFoldFixed_cons [DecidableEq V] (P : Finset V) (w : V → ℝ≥0) (c : RootedTree V)
    (rest : List (RootedTree V)) :
    (lcaFoldFixed P w (c :: rest)).ret =
      let acc := (lcaFoldFixed P w rest).ret
      match (lcaDPAux P w c).ret with
      | .pureFixed inc exc =>
        { acc with sumMin := min inc exc + acc.sumMin, sumInc := inc + acc.sumInc }
      | .priceable v revY revN chY chN =>
        { acc with priceChild := some (v, 0, 0, 0, ⊤, revY, revN, chY, chN) }
      | .fixedWithPrice v m11 m10 m01 m00 revY revN chY chN =>
        { acc with
          priceChild := some (v, min m11 m01, minNNWithTop m10 m00, m11, some m10,
            revY, revN, chY, chN) } := by rfl

/-- Linear-time `lcaDPAux` runtime bound: strictly `≤ 2 * t.size - 1`. -/
theorem lcaDPAux_time_le [DecidableEq V] (P : Finset V) (w : V → ℝ≥0) (t : RootedTree V) :
    (lcaDPAux P w t).time + 1 ≤ 2 * t.size := by
  refine RootedTree.recOn' (P := fun t => (lcaDPAux P w t).time + 1 ≤ 2 * t.size)
    (fun x cs ih => ?_) t
  rw [RootedTree.size_node]
  simp only [lcaDPAux]
  split_ifs
  · suffices h : (lcaFoldPriceable P w cs).time ≤ 2 * (cs.map RootedTree.size).sum by
      dsimp only; omega
    induction cs with
    | nil => simp [lcaFoldPriceable]
    | cons d rest ihr =>
      simp only [lcaFoldPriceable, List.map_cons, List.sum_cons]
      have h1 := ih d List.mem_cons_self
      have h2 := ihr fun e he => ih e (List.mem_cons_of_mem _ he)
      omega
  · suffices h : (lcaFoldFixed P w cs).time ≤ 2 * (cs.map RootedTree.size).sum by
      cases (lcaFoldFixed P w cs).ret.priceChild <;> dsimp only <;> omega
    induction cs with
    | nil => simp [lcaFoldFixed]
    | cons d rest ihr =>
      simp only [lcaFoldFixed, List.map_cons, List.sum_cons]
      have h1 := ih d List.mem_cons_self
      have h2 := ihr fun e he => ih e (List.mem_cons_of_mem _ he)
      omega

theorem lcaDPAux_choiceSize_le [DecidableEq V] (P : Finset V) (w : V → ℝ≥0) :
    ∀ t : RootedTree V,
      match (lcaDPAux P w t).ret with
      | .priceable _ _ _ chY chN => chY.size ≤ t.size ∧ chN.size ≤ t.size
      | .pureFixed _ _ => True
      | .fixedWithPrice _ _ _ _ _ _ _ chY chN => chY.size ≤ t.size ∧ chN.size ≤ t.size := by
  refine RootedTree.recOn' (P := fun t =>
      match (lcaDPAux P w t).ret with
      | .priceable _ _ _ chY chN => chY.size ≤ t.size ∧ chN.size ≤ t.size
      | .pureFixed _ _ => True
      | .fixedWithPrice _ _ _ _ _ _ _ chY chN => chY.size ≤ t.size ∧ chN.size ≤ t.size)
    (fun x cs ih => ?_)
  rw [RootedTree.size_node]
  simp only [lcaDPAux]
  split_ifs
  · dsimp only [LCAChoice.size]
    suffices h : LCAChoice.sizeList (lcaFoldPriceable P w cs).ret.csYes ≤
          (cs.map RootedTree.size).sum ∧
        LCAChoice.sizeList (lcaFoldPriceable P w cs).ret.csNo ≤
          (cs.map RootedTree.size).sum by omega
    induction cs with
    | nil => simp [lcaFoldPriceable, LCAChoice.sizeList]
    | cons d rest ihr =>
      simp only [lcaFoldPriceable, List.map_cons, List.sum_cons]
      have h1 := ih d List.mem_cons_self
      have h2 := ihr fun e he => ih e (List.mem_cons_of_mem _ he)
      cases hret : (lcaDPAux P w d).ret with
      | pureFixed inc exc => dsimp only; omega
      | priceable u rY rN cY cN => dsimp only; omega
      | fixedWithPrice v m11 m10 m01 m00 rY rN cY cN =>
        rw [hret] at h1; dsimp only [lcaBranchCombine]
        split_ifs <;> simp only [LCAChoice.sizeList] <;> omega
  · suffices h :
        match (lcaFoldFixed P w cs).ret.priceChild with
        | none => True
        | some (_, _, _, _, _, _, _, chY, chN) =>
          chY.size ≤ (cs.map RootedTree.size).sum ∧ chN.size ≤ (cs.map RootedTree.size).sum by
      cases hpc : (lcaFoldFixed P w cs).ret.priceChild with
      | none => trivial
      | some val => rw [hpc] at h; dsimp only; omega
    induction cs with
    | nil => simp [lcaFoldFixed]
    | cons d rest ihr =>
      simp only [lcaFoldFixed, List.map_cons, List.sum_cons]
      have h1 := ih d List.mem_cons_self
      have h2 := ihr fun e he => ih e (List.mem_cons_of_mem _ he)
      cases hret : (lcaDPAux P w d).ret with
      | pureFixed inc exc =>
        cases hpc : (lcaFoldFixed P w rest).ret.priceChild with
        | none => trivial
        | some val => rw [hpc] at h2; dsimp only; omega
      | priceable v rY rN cY cN => rw [hret] at h1; dsimp only; omega
      | fixedWithPrice v m11 m10 m01 m00 rY rN cY cN => rw [hret] at h1; dsimp only; omega

/-- Linear-time LCA-tree solver returning `(optVal, priceList)` in `TimeM ℕ`. -/
noncomputable def solveLCATree [DecidableEq V] (P : Finset V) (w : V → ℝ≥0) (t : RootedTree V) :
    TimeM ℕ (ℝ≥0 × List (V × ℝ≥0∞)) :=
  let r := lcaDPAux P w t
  match r.ret with
  | .priceable _ revYes revNo chYes chNo =>
    if revNo ≤ revYes then
      let e := extractPricesAcc 0 [] chYes
      ⟨(revYes, e.ret), r.time + e.time + 1⟩
    else
      let e := extractPricesAcc 0 [] chNo
      ⟨(revNo, e.ret), r.time + e.time + 1⟩
  | _ => ⟨(0, []), r.time + 1⟩

theorem solveLCATree_of_priceable [DecidableEq V] {P : Finset V} {w : V → ℝ≥0} {t : RootedTree V}
    {u : V} {revYes revNo : ℝ≥0} {chYes chNo : LCAChoice V}
    (h : (lcaDPAux P w t).ret = .priceable u revYes revNo chYes chNo) :
    solveLCATree P w t =
      if revNo ≤ revYes then
        let e := extractPricesAcc 0 [] chYes
        ⟨(revYes, e.ret), (lcaDPAux P w t).time + e.time + 1⟩
      else
        let e := extractPricesAcc 0 [] chNo
        ⟨(revNo, e.ret), (lcaDPAux P w t).time + e.time + 1⟩ := by
  dsimp only [solveLCATree]; rw [h]

/-- **Linear runtime of `solveLCATree` (`thm:LCA-correct`)**: at most `4 * t.size` steps. -/
theorem solveLCATree_time_le [DecidableEq V] (P : Finset V) (w : V → ℝ≥0) (t : RootedTree V) :
    (solveLCATree P w t).time ≤ 4 * t.size := by
  dsimp only [solveLCATree]
  have h1 := lcaDPAux_time_le P w t
  have hsz := lcaDPAux_choiceSize_le P w t
  cases hret : (lcaDPAux P w t).ret with
  | priceable u rY rN cY cN =>
    rw [hret] at hsz; dsimp only
    split_ifs
    · have h2 := extractPricesAcc_time_le 0 [] cY; dsimp only; omega
    · have h2 := extractPricesAcc_time_le 0 [] cN; dsimp only; omega
  | pureFixed _ _ => dsimp only; omega
  | fixedWithPrice _ _ _ _ _ _ _ _ _ => dsimp only; omega

/-- Check in linear time `O(|V|)` whether a rooted tree contains an edge between two priceable
vertices (in which case `optRev = ⊤`). -/
def hasAdjPriceable [DecidableEq V] (P : Finset V) : RootedTree V → TimeM ℕ Bool
  | .node x cs =>
    let r := foldCheck x cs
    ⟨r.ret, r.time + 1⟩
where
  foldCheck (x : V) : List (RootedTree V) → TimeM ℕ Bool
  | [] => ⟨false, 0⟩
  | c :: rest =>
    let rC := hasAdjPriceable P c
    let rR := foldCheck x rest
    let hit := (x ∈ P && c.root ∈ P) || rC.ret || rR.ret
    ⟨hit, rC.time + rR.time + 1⟩

theorem hasAdjPriceable_time_le [DecidableEq V] (P : Finset V) (t : RootedTree V) :
    (hasAdjPriceable P t).time + 1 ≤ 2 * t.size := by
  refine RootedTree.recOn' (P := fun t => (hasAdjPriceable P t).time + 1 ≤ 2 * t.size)
    (fun x cs ih => ?_) t
  rw [RootedTree.size_node]
  simp only [hasAdjPriceable]
  suffices h : (hasAdjPriceable.foldCheck P x cs).time ≤ 2 * (cs.map RootedTree.size).sum by omega
  induction cs with
  | nil => simp [hasAdjPriceable.foldCheck]
  | cons d rest ihr =>
    simp only [hasAdjPriceable.foldCheck, List.map_cons, List.sum_cons]
    have h1 := ih d List.mem_cons_self
    have h2 := ihr fun e he => ih e (List.mem_cons_of_mem _ he)
    omega

theorem hasAdjPriceable_ret_iff [DecidableEq V] (P : Finset V) (t : RootedTree V) :
    (hasAdjPriceable P t).ret = true ↔ ∃ a b, t.AdjRel a b ∧ a ∈ P ∧ b ∈ P := by
  refine RootedTree.recOn' (P := fun t => (hasAdjPriceable P t).ret = true ↔
      ∃ a b, t.AdjRel a b ∧ a ∈ P ∧ b ∈ P) (fun x cs ih => ?_) t
  simp only [hasAdjPriceable]
  suffices h : (hasAdjPriceable.foldCheck P x cs).ret = true ↔
      (∃ c ∈ cs, x ∈ P ∧ c.root ∈ P) ∨ (∃ c ∈ cs, ∃ a b, c.AdjRel a b ∧ a ∈ P ∧ b ∈ P) by
    rw [h]
    constructor
    · rintro (⟨c, hc, hxP, hcP⟩ | ⟨c, hc, a, b, hab, haP, hbP⟩)
      · exact ⟨x, c.root, (RootedTree.adjRel_node_iff x cs x c.root).mpr
          (Or.inl ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩), hxP, hcP⟩
      · exact ⟨a, b, (RootedTree.adjRel_node_iff x cs a b).mpr (Or.inr ⟨c, hc, hab⟩), haP, hbP⟩
    · rintro ⟨a, b, hab, haP, hbP⟩
      rw [RootedTree.adjRel_node_iff] at hab
      rcases hab with ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨c, hc, hsub⟩
      · exact Or.inl ⟨c, hc, haP, hbP⟩
      · exact Or.inl ⟨c, hc, hbP, haP⟩
      · exact Or.inr ⟨c, hc, a, b, hsub, haP, hbP⟩
  induction cs with
  | nil => simp [hasAdjPriceable.foldCheck]
  | cons d rest ihr =>
    have h1 := ih d List.mem_cons_self
    have h2 := ihr fun e he => ih e (List.mem_cons_of_mem _ he)
    simp only [hasAdjPriceable.foldCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      h1, h2]
    constructor
    · rintro ((⟨hx, hd⟩ | ⟨a, b, hab, ha, hb⟩) | (⟨c, hc, hx, hcr⟩ | ⟨c, hc, a, b, hab, ha, hb⟩))
      · exact Or.inl ⟨d, List.mem_cons_self, hx, hd⟩
      · exact Or.inr ⟨d, List.mem_cons_self, a, b, hab, ha, hb⟩
      · exact Or.inl ⟨c, List.mem_cons_of_mem _ hc, hx, hcr⟩
      · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, a, b, hab, ha, hb⟩
    · rintro (⟨c, hc, hx, hcr⟩ | ⟨c, hc, a, b, hab, ha, hb⟩)
      · rcases List.mem_cons.mp hc with rfl | hrest
        · exact Or.inl (Or.inl ⟨hx, hcr⟩)
        · exact Or.inr (Or.inl ⟨c, hrest, hx, hcr⟩)
      · rcases List.mem_cons.mp hc with rfl | hrest
        · exact Or.inl (Or.inr ⟨a, b, hab, ha, hb⟩)
        · exact Or.inr (Or.inr ⟨c, hrest, a, b, hab, ha, hb⟩)

/-- General linear-time LCA-tree solver handling arbitrary `P` (including adjacent priceable
vertices, where `optRev = ⊤`): returns `⊤` if unbounded, or `some (optVal, priceList)`. -/
noncomputable def solveLCATreeGeneral [DecidableEq V] (P : Finset V) (w : V → ℝ≥0)
    (t : RootedTree V) : TimeM ℕ (WithTop (ℝ≥0 × List (V × ℝ≥0∞))) :=
  let chk := hasAdjPriceable P t
  if chk.ret then ⟨⊤, chk.time + 1⟩
  else
    let res := solveLCATree P w t
    ⟨some res.ret, chk.time + res.time + 1⟩

theorem solveLCATreeGeneral_of_hasAdj [DecidableEq V] {P : Finset V} {w : V → ℝ≥0}
    {t : RootedTree V} (h : (hasAdjPriceable P t).ret = true) :
    (solveLCATreeGeneral P w t).ret = ⊤ := by
  simp [solveLCATreeGeneral, h]

theorem solveLCATreeGeneral_of_not_hasAdj [DecidableEq V] {P : Finset V} {w : V → ℝ≥0}
    {t : RootedTree V} (h : (hasAdjPriceable P t).ret = false) :
    (solveLCATreeGeneral P w t).ret = some (solveLCATree P w t).ret := by
  dsimp only [solveLCATreeGeneral]; rw [h]; rfl

theorem solveLCATreeGeneral_time_le [DecidableEq V] (P : Finset V) (w : V → ℝ≥0)
    (t : RootedTree V) : (solveLCATreeGeneral P w t).time ≤ 6 * t.size := by
  dsimp only [solveLCATreeGeneral]
  have h1 := hasAdjPriceable_time_le P t
  have h2 := solveLCATree_time_le P w t
  split_ifs <;> dsimp only <;> omega

/-! ### Choice-Tree Evaluation and Extractor Correctness -/

theorem evalPricing_eq_top_of_notMem_keys [DecidableEq V] :
    ∀ (ch : LCAChoice V) (e : ℝ≥0) {v : V}, v ∉ ch.keys → ch.evalPricing e v = ⊤ := by
  refine LCAChoice.recOn' (P := fun ch => ∀ e {v}, v ∉ ch.keys → ch.evalPricing e v = ⊤)
    (fun u sold loc cs ih e v hnot => ?_)
  simp only [LCAChoice.keys, List.mem_cons, not_or] at hnot
  simp only [LCAChoice.evalPricing, hnot.1, ↓reduceIte]
  have hlist : ∀ l : List (ℝ≥0 × LCAChoice V),
      (∀ q ∈ l, ∀ e', v ∉ q.2.keys → q.2.evalPricing e' v = ⊤) →
      v ∉ LCAChoice.keysList l →
      LCAChoice.evalPricingList l v = ⊤ := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons q rest ihr =>
      intro hall hnotl; rcases q with ⟨qv, qc⟩
      simp only [LCAChoice.keysList, List.mem_append, not_or] at hnotl
      have h1 := hall (qv, qc) List.mem_cons_self qv hnotl.1
      have h2 := ihr (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hnotl.2
      simp only [LCAChoice.evalPricingList, h1, h2, min_self]
  exact hlist cs (fun q hq e' hqnot => ih q hq e' hqnot) hnot.2

theorem evalPricing_add_root [DecidableEq V] (ch : LCAChoice V) (e : ℝ≥0) (v : V) :
    match ch with
    | .mk u true _ _ =>
      ch.evalPricing e v =
        if v = u then (e : ℝ≥0∞) + ch.evalPricing 0 u else ch.evalPricing 0 v
    | .mk _ false _ _ =>
      ch.evalPricing e v = ch.evalPricing 0 v := by
  cases ch with
  | mk u sold loc cs =>
    cases sold with
    | true =>
      dsimp only [LCAChoice.evalPricing]
      by_cases hvu : v = u
      · subst hvu; simp [ENNReal.coe_add]
      · simp [hvu]
    | false =>
      dsimp only [LCAChoice.evalPricing]
      by_cases hvu : v = u <;> simp [hvu]

theorem extractPricesAcc_spec [DecidableEq V] :
    ∀ (ch : LCAChoice V) (extra : ℝ≥0) (acc : List (V × ℝ≥0∞)),
      (extractPricesAcc extra acc ch).ret = (extractPricesAcc extra [] ch).ret ++ acc ∧
      (∀ v, v ∈ (extractPricesAcc extra [] ch).ret.map Prod.fst ↔ v ∈ ch.keys) ∧
      (ch.keys.Nodup →
        ∀ v, (v ∈ ch.keys →
            priceLookup (extractPricesAcc extra acc ch).ret v = ch.evalPricing extra v) ∧
          (v ∉ ch.keys →
            priceLookup (extractPricesAcc extra acc ch).ret v = priceLookup acc v)) := by
  refine LCAChoice.recOn' (P := fun ch => ∀ extra acc,
      (extractPricesAcc extra acc ch).ret = (extractPricesAcc extra [] ch).ret ++ acc ∧
      (∀ v, v ∈ (extractPricesAcc extra [] ch).ret.map Prod.fst ↔ v ∈ ch.keys) ∧
      (ch.keys.Nodup →
        ∀ v, (v ∈ ch.keys →
            priceLookup (extractPricesAcc extra acc ch).ret v = ch.evalPricing extra v) ∧
          (v ∉ ch.keys →
            priceLookup (extractPricesAcc extra acc ch).ret v = priceLookup acc v)))
    (fun u sold loc cs ih extra acc => ?_)
  have hfold_spec : ∀ (l : List (ℝ≥0 × LCAChoice V)) (a : List (V × ℝ≥0∞)),
      (∀ p ∈ l, ∀ e x,
        (extractPricesAcc e x p.2).ret = (extractPricesAcc e [] p.2).ret ++ x ∧
        (∀ v, v ∈ (extractPricesAcc e [] p.2).ret.map Prod.fst ↔ v ∈ p.2.keys) ∧
        (p.2.keys.Nodup →
          ∀ v, (v ∈ p.2.keys →
              priceLookup (extractPricesAcc e x p.2).ret v = p.2.evalPricing e v) ∧
            (v ∉ p.2.keys →
              priceLookup (extractPricesAcc e x p.2).ret v = priceLookup x v))) →
      (∀ b : List (V × ℝ≥0∞),
        (extractPricesFold l (a ++ b)).ret =
          (extractPricesFold l a).ret ++ b) ∧
      (∀ v, v ∈ (extractPricesFold l a).ret.map Prod.fst ↔
          v ∈ LCAChoice.keysList l ∨ v ∈ a.map Prod.fst) ∧
      ((LCAChoice.keysList l).Nodup →
        ∀ v, (v ∈ LCAChoice.keysList l →
            priceLookup (extractPricesFold l a).ret v = LCAChoice.evalPricingList l v) ∧
          (v ∉ LCAChoice.keysList l →
            priceLookup (extractPricesFold l a).ret v = priceLookup a v)) := by
    intro l
    induction l with
    | nil =>
      intro a _
      exact ⟨fun _ => rfl, by simp [extractPricesFold, LCAChoice.keysList],
        fun _ _ => by simp [extractPricesFold, LCAChoice.keysList]⟩
    | cons p rest ihr =>
      intro a hall
      rcases p with ⟨pv, c⟩
      have hc := hall (pv, c) List.mem_cons_self pv a
      have hr := ihr (extractPricesAcc pv a c).ret fun q hq => hall q (List.mem_cons_of_mem _ hq)
      refine ⟨fun b => ?_, fun v => ?_, fun hnd v => ?_⟩
      · simp only [extractPricesFold]
        rw [(hall (pv, c) List.mem_cons_self pv (a ++ b)).1, hc.1, ← List.append_assoc]
        have hr' := ihr ((extractPricesAcc pv [] c).ret ++ a)
          fun q hq => hall q (List.mem_cons_of_mem _ hq)
        exact hr'.1 b
      · simp only [extractPricesFold, LCAChoice.keysList, List.mem_append]
        rw [hr.2.1 v, hc.1, List.map_append, List.mem_append, hc.2.1]
        tauto
      · simp only [extractPricesFold, LCAChoice.keysList, List.nodup_append,
          List.mem_append] at hnd ⊢
        obtain ⟨hcNd, hrNd, hdisj⟩ := hnd
        constructor
        · intro hv
          by_cases hvr : v ∈ LCAChoice.keysList rest
          · rw [(hr.2.2 hrNd v).1 hvr]
            have hvc : v ∉ c.keys := fun h => hdisj v h v hvr rfl
            have htop := evalPricing_eq_top_of_notMem_keys c pv hvc
            simp only [LCAChoice.evalPricingList, htop, le_top, min_eq_right]
          · have hvc : v ∈ c.keys := hv.resolve_right hvr
            rw [(hr.2.2 hrNd v).2 hvr, (hc.2.2 hcNd v).1 hvc]
            have htop : LCAChoice.evalPricingList rest v = ⊤ := by
              clear hc hr ihr hall hdisj hcNd hrNd hvc hv
              induction rest with
              | nil => rfl
              | cons q rs ihq =>
                rcases q with ⟨qv, qc⟩
                simp only [LCAChoice.keysList, List.mem_append, not_or] at hvr
                have h1 := evalPricing_eq_top_of_notMem_keys qc qv hvr.1
                have h2 := ihq hvr.2
                simp only [LCAChoice.evalPricingList, h1, h2, min_self]
            simp only [LCAChoice.evalPricingList, htop, le_top, min_eq_left]
        · intro hnot
          rw [not_or] at hnot
          rw [(hr.2.2 hrNd v).2 hnot.2, (hc.2.2 hcNd v).2 hnot.1]
  let entry : V × ℝ≥0∞ := if sold then (u, ((extra + loc : ℝ≥0) : ℝ≥0∞)) else (u, ⊤)
  have hf := hfold_spec cs [entry] ih
  have hfAcc := hfold_spec cs (entry :: acc) ih
  refine ⟨by simpa [extractPricesAcc, entry] using hf.1 acc, fun v => ?_, fun hnd v => ?_⟩
  · dsimp only [extractPricesAcc]
    rw [hf.2.1 v]
    have hentry : entry.1 = u := by cases sold <;> rfl
    simp [LCAChoice.keys, hentry, or_comm]
  · simp only [LCAChoice.keys, List.nodup_cons] at hnd
    obtain ⟨huNot, hcsNd⟩ := hnd
    dsimp only [extractPricesAcc]
    have hentry : entry.1 = u := by cases sold <;> rfl
    constructor
    · intro hv
      simp only [LCAChoice.keys, List.mem_cons] at hv
      rcases hv with rfl | hvcs
      · rw [(hfAcc.2.2 hcsNd v).2 huNot]
        simp only [priceLookup, List.find?_cons, entry]
        cases sold <;> simp [LCAChoice.evalPricing]
      · have hvu : v ≠ u := fun h => huNot (h ▸ hvcs)
        rw [(hfAcc.2.2 hcsNd v).1 hvcs]
        simp [LCAChoice.evalPricing, hvu]
    · intro hnot
      simp only [LCAChoice.keys, List.mem_cons, not_or] at hnot
      rw [(hfAcc.2.2 hcsNd v).2 hnot.2]
      simp only [priceLookup, List.find?_cons]
      have hne : entry.1 ≠ v := hentry ▸ Ne.symm hnot.1
      simp [hne]

/-! ### Inductive DP Specification and Component Transition Correctness -/

/-- Specification of a `.priceable` DP result on subtree `s`. -/
abbrev LCAPriceableSpec [DecidableEq V] (T : SimpleGraph V) (P : Finset V)
    (w : V → ℝ≥0) (s : RootedTree V) (u : V) (revY revN : ℝ≥0) (chY chN : LCAChoice V) : Prop :=
  u = s.root ∧ s.root ∈ P ∧ chY.root = u ∧ chY.sold = true ∧ chN.root = u ∧ chN.sold = false ∧
  let S := s.verts.toFinset
  let Ts := inducedSubgraph T S
  let Ps := restrictFinset S P
  let ws : {v // v ∈ S} → ℝ≥0 := fun x => w x.1
  let uSub : {v // v ∈ S} := ⟨s.root, List.mem_toFinset.mpr (RootedTree.root_mem_verts s)⟩
  WithBot.some (revY : ℝ≥0∞) = optRev Ts Ps ws (Commitment.singletonYes uSub) ∧
  WithBot.some (revN : ℝ≥0∞) = optRev Ts Ps ws (Commitment.singletonNo uSub) ∧
  chY.keys.Nodup ∧ (∀ v, v ∈ chY.keys ↔ v ∈ S ∧ v ∈ P) ∧
  IsFeasiblePricing Ts Ps ws (Commitment.singletonYes uSub) (fun x => chY.evalPricing 0 x.1) ∧
  revenue Ps (fun x => chY.evalPricing 0 x.1) = revY ∧
  chN.keys.Nodup ∧ (∀ v, v ∈ chN.keys ↔ v ∈ S ∧ v ∈ P) ∧
  IsFeasiblePricing Ts Ps ws (Commitment.singletonNo uSub) (fun x => chN.evalPricing 0 x.1) ∧
  revenue Ps (fun x => chN.evalPricing 0 x.1) = revN

/-- Specification of a `.pureFixed` DP result on subtree `s`. -/
abbrev LCAPureFixedSpec [DecidableEq V] (T : SimpleGraph V) (P : Finset V) (w : V → ℝ≥0)
    (s : RootedTree V) (vcInc vcExc : ℝ≥0) : Prop :=
  (∀ v ∈ s.verts, v ∉ P) ∧
  let S := s.verts.toFinset
  (vcInc : ℝ≥0∞) = boundaryVC T S (fun v => (w v : ℝ≥0∞)) (fun X => s.root ∈ X) ∧
  (vcExc : ℝ≥0∞) = boundaryVC T S (fun v => (w v : ℝ≥0∞)) (fun X => s.root ∉ X)

/-- Specification of a `.fixedWithPrice` DP result on subtree `s`. -/
abbrev LCAFixedWithPriceSpec [DecidableEq V] (T : SimpleGraph V) (P : Finset V)
    (w : V → ℝ≥0) (s : RootedTree V) (v : V) (m11 m10 m01 : ℝ≥0) (m00 : WithTop ℝ≥0)
    (revY revN : ℝ≥0) (chY chN : LCAChoice V) : Prop :=
  s.root ∉ P ∧ v ∈ s.verts ∧ v ∈ P ∧
  chY.root = v ∧ chY.sold = true ∧ chN.root = v ∧ chN.sold = false ∧
  ∃ (topS botS : Finset V) (hvBot : v ∈ botS),
    let S := s.verts.toFinset
    s.root ∈ topS ∧ v ∈ topS ∧
    (∀ x ∈ topS, x ∈ P → x = v) ∧
    topS ∪ botS = S ∧ topS ∩ botS = {v} ∧
    (∀ x ∈ topS, ∀ y ∈ botS, T.Adj x y → x = v ∨ y = v) ∧
    let cTop : V → ℝ≥0∞ := fun x => if x = v then 0 else (w x : ℝ≥0∞)
    (m11 : ℝ≥0∞) = boundaryVC T topS cTop (fun X => s.root ∈ X ∧ v ∈ X) ∧
    (m10 : ℝ≥0∞) = boundaryVC T topS cTop (fun X => s.root ∈ X ∧ v ∉ X) ∧
    (m01 : ℝ≥0∞) = boundaryVC T topS cTop (fun X => s.root ∉ X ∧ v ∈ X) ∧
    coeWithTopNNReal m00 = boundaryVC T topS cTop (fun X => s.root ∉ X ∧ v ∉ X) ∧
    let Tbot := inducedSubgraph T botS
    let Pbot := restrictFinset botS P
    let wbot : {x // x ∈ botS} → ℝ≥0 := fun x => w x.1
    let vBot : {x // x ∈ botS} := ⟨v, hvBot⟩
    WithBot.some (revY : ℝ≥0∞) = optRev Tbot Pbot wbot (Commitment.singletonYes vBot) ∧
    WithBot.some (revN : ℝ≥0∞) = optRev Tbot Pbot wbot (Commitment.singletonNo vBot) ∧
    chY.keys.Nodup ∧ (∀ x, x ∈ chY.keys ↔ x ∈ botS ∧ x ∈ P) ∧
    IsFeasiblePricing Tbot Pbot wbot (Commitment.singletonYes vBot)
      (fun x => chY.evalPricing 0 x.1) ∧
    revenue Pbot (fun x => chY.evalPricing 0 x.1) = revY ∧
    chN.keys.Nodup ∧ (∀ x, x ∈ chN.keys ↔ x ∈ botS ∧ x ∈ P) ∧
    IsFeasiblePricing Tbot Pbot wbot (Commitment.singletonNo vBot)
      (fun x => chN.evalPricing 0 x.1) ∧
    revenue Pbot (fun x => chN.evalPricing 0 x.1) = revN

/-- Inductive specification of `lcaDPAux` on every subtree `s` of a rooted LCA tree `t`. -/
def LCANodeSpec [DecidableEq V] (T : SimpleGraph V) (P : Finset V)
    (w : V → ℝ≥0) (s : RootedTree V) : LCANodeRes V → Prop
  | .priceable u revY revN chY chN => LCAPriceableSpec T P w s u revY revN chY chN
  | .pureFixed vcInc vcExc => LCAPureFixedSpec T P w s vcInc vcExc
  | .fixedWithPrice v m11 m10 m01 m00 revY revN chY chN =>
    LCAFixedWithPriceSpec T P w s v m11 m10 m01 m00 revY revN chY chN

theorem LCANodeSpec_priceable_iff [DecidableEq V] (T : SimpleGraph V) (P : Finset V)
    (w : V → ℝ≥0) (s : RootedTree V) (u : V) (revY revN : ℝ≥0) (chY chN : LCAChoice V) :
    LCANodeSpec T P w s (.priceable u revY revN chY chN) ↔
      LCAPriceableSpec T P w s u revY revN chY chN := by rfl

theorem LCANodeSpec_pureFixed_iff [DecidableEq V] (T : SimpleGraph V) (P : Finset V)
    (w : V → ℝ≥0) (s : RootedTree V) (vcInc vcExc : ℝ≥0) :
    LCANodeSpec T P w s (.pureFixed vcInc vcExc) ↔ LCAPureFixedSpec T P w s vcInc vcExc := by rfl

theorem LCANodeSpec_fixedWithPrice_iff [DecidableEq V] (T : SimpleGraph V)
    (P : Finset V) (w : V → ℝ≥0) (s : RootedTree V) (v : V) (m11 m10 m01 : ℝ≥0)
    (m00 : WithTop ℝ≥0) (revY revN : ℝ≥0) (chY chN : LCAChoice V) :
    LCANodeSpec T P w s (.fixedWithPrice v m11 m10 m01 m00 revY revN chY chN) ↔
      LCAFixedWithPriceSpec T P w s v m11 m10 m01 m00 revY revN chY chN := by rfl

/-- Correctness of `lcaBranchCombine` on a single branch `T_u^i = insert u d.verts` where `d` is a
fixed-price child of `u ∈ P` satisfying the `.fixedWithPrice` specification. -/
theorem lcaBranchCombine_spec [Finite V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {P : Finset V} {w : V → ℝ≥0} {u : V} (huP : u ∈ P)
    {d : RootedTree V} (huNotD : u ∉ d.verts)
    (huAdj : ∀ y ∈ d.verts, T.Adj u y ↔ y = d.root)
    {v : V} {m11 m10 m01 : ℝ≥0} {m00 : WithTop ℝ≥0} {revY revN : ℝ≥0} {chY chN : LCAChoice V}
    (hspec : LCANodeSpec T P w d (.fixedWithPrice v m11 m10 m01 m00 revY revN chY chN)) :
    let brS := insert u d.verts.toFinset
    let Tbr := inducedSubgraph T brS
    let Pbr := restrictFinset brS P
    let wbr : {x // x ∈ brS} → ℝ≥0 := fun x => w x.1
    let uSub : {x // x ∈ brS} := ⟨u, Finset.mem_insert_self u _⟩
    let ((vY, puY, pvY, cY), (vN, pvN, cN)) :=
      lcaBranchCombine m11 m10 m01 m00 revY revN chY chN
    WithBot.some (vY : ℝ≥0∞) = optRev Tbr Pbr wbr (Commitment.singletonYes uSub) ∧
    WithBot.some (vN : ℝ≥0∞) = optRev Tbr Pbr wbr (Commitment.singletonNo uSub) ∧
    cY.keys.Nodup ∧ (∀ x, x ∈ cY.keys ↔ x ∈ d.verts.toFinset ∧ x ∈ P) ∧
    IsFeasiblePricing Tbr Pbr wbr (Commitment.singletonYes uSub)
      (fun x => if x.1 = u then (puY : ℝ≥0∞) else cY.evalPricing pvY x.1) ∧
    revenue Pbr (fun x => if x.1 = u then (puY : ℝ≥0∞) else cY.evalPricing pvY x.1) = vY ∧
    cN.keys.Nodup ∧ (∀ x, x ∈ cN.keys ↔ x ∈ d.verts.toFinset ∧ x ∈ P) ∧
    IsFeasiblePricing Tbr Pbr wbr (Commitment.singletonNo uSub)
      (fun x => if x.1 = u then ⊤ else cN.evalPricing pvN x.1) ∧
    revenue Pbr (fun x => if x.1 = u then ⊤ else cN.evalPricing pvN x.1) = vN := by
  rcases hspec with ⟨hdF, hvD, hvP, hchYrt, hchYs, hchNrt, hchNs, topS, botS, hvBot,
    hrtTop, hvTop, htopP, hunion, hinter, hnoCross, hm11, hm10, hm01, hm00,
    hoptY, hoptN, hchYNd, hchYKeys, hfeasY, hrevY, hchNNd, hchNKeys, hfeasN, hrevN⟩
  have huv : u ≠ v := fun h => huNotD (h ▸ hvD)
  have huNotTop : u ∉ topS :=
    fun h => huNotD (List.mem_toFinset.mp (hunion ▸ Finset.mem_union_left _ h))
  have huNotBot : u ∉ botS :=
    fun h => huNotD (List.mem_toFinset.mp (hunion ▸ Finset.mem_union_right _ h))
  set brS := insert u d.verts.toFinset
  set Tbr := inducedSubgraph T brS
  set Pbr := restrictFinset brS P
  set wbr : {x // x ∈ brS} → ℝ≥0 := fun x => w x.1
  set uSub : {x // x ∈ brS} := ⟨u, Finset.mem_insert_self u _⟩
  set vSub : {x // x ∈ brS} := ⟨v, Finset.mem_insert_of_mem (List.mem_toFinset.mpr hvD)⟩
  have hTbr_bip : Tbr.IsBipartite := (hT.isAcyclic.induce _).isBipartite
  set topU := insert u topS
  let topU_sub : Finset {x // x ∈ brS} := restrictFinset brS topU
  let botS_sub : Finset {x // x ∈ brS} := restrictFinset brS botS
  have htopU_sub_br : topU ⊆ brS := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hunion ▸ Finset.mem_union_left _ hx')
  have hbotS_sub_br : botS ⊆ brS := fun x hx =>
    Finset.mem_insert_of_mem (hunion ▸ Finset.mem_union_right _ hx)
  have hsplit_v : IsSplitAt Tbr vSub (fun b : Bool => if b then topU_sub else botS_sub) := by
    refine ⟨⟨true⟩, fun b => by cases b <;> simp [topU_sub, botS_sub, vSub, topU, hvTop, hvBot],
      fun x => ?_, fun i j hij x hx1 hx2 => ?_, fun {x y} hxy => ?_⟩
    · rcases Finset.mem_insert.mp x.2 with hxU | hxD
      · exact ⟨true, mem_restrictFinset.mpr (hxU ▸ Finset.mem_insert_self _ _)⟩
      · rw [← hunion, Finset.mem_union] at hxD
        rcases hxD with hxT | hxB
        · exact ⟨true, mem_restrictFinset.mpr (Finset.mem_insert_of_mem hxT)⟩
        · exact ⟨false, mem_restrictFinset.mpr hxB⟩
    · have h1 : x.1 ∈ topU ∧ x.1 ∈ botS := by
        cases i <;> cases j
        · exact absurd rfl hij
        · exact ⟨mem_restrictFinset.mp hx2, mem_restrictFinset.mp hx1⟩
        · exact ⟨mem_restrictFinset.mp hx1, mem_restrictFinset.mp hx2⟩
        · exact absurd rfl hij
      rcases Finset.mem_insert.mp h1.1 with hxU | hxT
      · exact absurd (hxU ▸ h1.2) huNotBot
      · exact Subtype.ext (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hxT, h1.2⟩))
    · by_cases hxT : x.1 ∈ topU
      · by_cases hyT : y.1 ∈ topU
        · exact ⟨true, mem_restrictFinset.mpr hxT, mem_restrictFinset.mpr hyT⟩
        · have hyD : y.1 ∈ d.verts.toFinset :=
            (Finset.mem_insert.mp y.2).resolve_left fun h => hyT (h ▸ Finset.mem_insert_self _ _)
          have hyB : y.1 ∈ botS := (Finset.mem_union.mp (hunion ▸ hyD)).resolve_left
            fun h => hyT (Finset.mem_insert_of_mem h)
          rcases Finset.mem_insert.mp hxT with hxU | hxT'
          · have hyrt : y.1 = d.root := (huAdj y.1 (List.mem_toFinset.mp hyD)).mp (hxU ▸ hxy)
            exact absurd (hyrt ▸ hrtTop) (fun h => hyT (Finset.mem_insert_of_mem h))
          · rcases hnoCross x.1 hxT' y.1 hyB hxy with hxv | hyv
            · exact ⟨false, mem_restrictFinset.mpr (hxv ▸ hvBot), mem_restrictFinset.mpr hyB⟩
            · exact absurd (hyv ▸ hvTop) (fun h => hyT (Finset.mem_insert_of_mem h))
      · have hxD : x.1 ∈ d.verts.toFinset :=
          (Finset.mem_insert.mp x.2).resolve_left fun h => hxT (h ▸ Finset.mem_insert_self _ _)
        have hxB : x.1 ∈ botS := (Finset.mem_union.mp (hunion ▸ hxD)).resolve_left
          fun h => hxT (Finset.mem_insert_of_mem h)
        by_cases hyB : y.1 ∈ botS
        · exact ⟨false, mem_restrictFinset.mpr hxB, mem_restrictFinset.mpr hyB⟩
        · have hyT : y.1 ∈ topU := by
            rcases Finset.mem_insert.mp y.2 with hyU | hyD
            · exact hyU ▸ Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                ((Finset.mem_union.mp (hunion ▸ hyD)).resolve_right hyB)
          rcases Finset.mem_insert.mp hyT with hyU | hyT'
          · have hxrt : x.1 = d.root := (huAdj x.1 (List.mem_toFinset.mp hxD)).mp (hyU ▸ hxy.symm)
            exact absurd (hxrt ▸ hrtTop) (fun h => hxT (Finset.mem_insert_of_mem h))
          · rcases hnoCross y.1 hyT' x.1 hxB hxy.symm with hyv | hxv
            · exact ⟨false, mem_restrictFinset.mpr hxB, mem_restrictFinset.mpr (hyv ▸ hvBot)⟩
            · exact absurd (hxv ▸ hvTop) (fun h => hxT (Finset.mem_insert_of_mem h))
  set Ttop := inducedSubgraph T topU
  set Ptop := restrictFinset topU P
  set wtop : {x // x ∈ topU} → ℝ≥0 := fun x => w x.1
  let uT : {x // x ∈ topU} := ⟨u, Finset.mem_insert_self u topS⟩
  let vT : {x // x ∈ topU} := ⟨v, Finset.mem_insert_of_mem hvTop⟩
  have hPtop_eq : Ptop = {uT, vT} := by
    ext x
    simp only [Ptop, mem_restrictFinset, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      uT, vT]
    constructor
    · intro hxP
      rcases Finset.mem_insert.mp x.2 with hxU | hxT
      · exact Or.inl hxU
      · exact Or.inr (htopP x.1 hxT hxP)
    · rintro (hxU | hxV)
      · exact hxU ▸ huP
      · exact hxV ▸ hvP
  have huT_P : uT ∈ Ptop := by rw [hPtop_eq]; simp
  have hvT_P : vT ∈ Ptop := by rw [hPtop_eq]; simp
  have huT_ne_vT : uT ≠ vT := fun h => huv (congrArg Subtype.val h)
  have huT_nb : ∀ y ∈ topS, T.Adj u y ↔ y ∈ ({d.root} : Finset V) := fun y hy => by
    have hyD : y ∈ d.verts := List.mem_toFinset.mp (hunion ▸ Finset.mem_union_left _ hy)
    simp [huAdj y hyD]
  let cTop : V → ℝ≥0∞ := fun x => if x = v then 0 else (w x : ℝ≥0∞)
  -- Compute the 4 `vcOpt Ttop (wQ Ptop Q wtop)` values.
  have hduv : vcOpt Ttop (wQ Ptop {uT, vT} wtop) = ((min m11 m01 : ℝ≥0) : ℝ≥0∞) := by
    have h1 : vcOpt Ttop (wQ Ptop {uT, vT} wtop) =
        boundaryVC T topU (fun x => if x = u then 0 else cTop x) (fun _ => True) := by
      rw [boundaryVC_eq_vcOpt]; congr 1; funext x
      by_cases hxu : x = uT
      · subst hxu; simp [wQ_of_mem, uT]
      · by_cases hxv : x = vT
        · subst hxv; simp [wQ_of_mem, cTop, huv.symm, vT]
        · have hxNotP : x ∉ Ptop := by rw [hPtop_eq]; simp [hxu, hxv]
          have hxNotQ : x ∉ ({uT, vT} : Finset _) := by simp [hxu, hxv]
          rw [wQ_of_notMem hxNotP hxNotQ]
          have h1 : x.1 ≠ u := fun h => hxu (Subtype.ext h)
          have h2 : x.1 ≠ v := fun h => hxv (Subtype.ext h)
          simp [wtop, cTop, h1, h2]
    rw [h1, boundaryVC_update_zero T cTop (Finset.mem_insert_self u topS) _ (fun _ => Iff.rfl)]
    rw [← (boundaryVC_insert_root T huNotTop (Finset.singleton_subset_iff.mpr hrtTop)
      huT_nb (fun x => if x = u then 0 else cTop x) (fun _ => True) (fun _ => Iff.rfl)).1]
    simp only [↓reduceIte, zero_add]
    rw [boundaryVC_congr_weight T topS (c₂ := cTop)
      (fun y hy => by
        have hne : y ≠ u := fun h => huNotTop (h ▸ hy)
        simp [hne])]
    rw [boundaryVC_update_zero T (fun x => (w x : ℝ≥0∞)) hvTop (fun _ => True) (fun _ => Iff.rfl),
      ← boundaryVC_min_split T topS cTop (fun X => v ∈ X ∧ True) d.root]
    have h1' : boundaryVC T topS cTop (fun X => d.root ∈ X ∧ v ∈ X ∧ True) = (m11 : ℝ≥0∞) := by
      rw [hm11]; exact boundaryVC_congr_pred T topS cTop fun _ _ => by simp
    have h2' : boundaryVC T topS cTop (fun X => d.root ∉ X ∧ v ∈ X ∧ True) = (m01 : ℝ≥0∞) := by
      rw [hm01]; exact boundaryVC_congr_pred T topS cTop fun _ _ => by simp
    rw [h1', h2', ENNReal.coe_min]
  have hdu : vcOpt Ttop (wQ Ptop {uT} wtop) = ((minNNWithTop m10 m00 : ℝ≥0) : ℝ≥0∞) := by
    have h1 : vcOpt Ttop (wQ Ptop {uT} wtop) =
        boundaryVC T topU (fun x => if x = u then 0 else if x = v then ⊤ else (w x : ℝ≥0∞))
          (fun _ => True) := by
      rw [boundaryVC_eq_vcOpt]; congr 1; funext x
      by_cases hxu : x = uT
      · subst hxu; simp [wQ_of_mem, uT]
      · by_cases hxv : x = vT
        · subst hxv
          rw [wQ_of_mem_sdiff hvT_P (by simp [huT_ne_vT.symm])]; simp [vT, huv.symm]
        · have hxNotP : x ∉ Ptop := by rw [hPtop_eq]; simp [hxu, hxv]
          rw [wQ_of_notMem hxNotP (by simp [hxu])]
          have h1 : x.1 ≠ u := fun h => hxu (Subtype.ext h)
          have h2 : x.1 ≠ v := fun h => hxv (Subtype.ext h)
          simp [wtop, h1, h2]
    rw [h1, boundaryVC_update_zero T _ (Finset.mem_insert_self u topS) _ (fun _ => Iff.rfl)]
    rw [← (boundaryVC_insert_root T huNotTop (Finset.singleton_subset_iff.mpr hrtTop)
      huT_nb (fun x => if x = u then 0 else if x = v then ⊤ else (w x : ℝ≥0∞))
      (fun _ => True) (fun _ => Iff.rfl)).1]
    simp only [↓reduceIte, zero_add]
    rw [boundaryVC_congr_weight T topS (c₂ := fun x => if x = v then ⊤ else cTop x)
      (fun y hy => by
        have hne : y ≠ u := fun h => huNotTop (h ▸ hy)
        simp only [hne, ↓reduceIte]
        by_cases hyv : y = v <;> simp [cTop, hyv])]
    rw [boundaryVC_update_top T topS cTop v (fun _ => True),
      ← boundaryVC_min_split T topS cTop (fun X => v ∉ X ∧ True) d.root]
    have h1' : boundaryVC T topS cTop (fun X => d.root ∈ X ∧ v ∉ X ∧ True) = (m10 : ℝ≥0∞) := by
      rw [hm10]; exact boundaryVC_congr_pred T topS cTop fun _ _ => by simp
    have h2' : boundaryVC T topS cTop (fun X => d.root ∉ X ∧ v ∉ X ∧ True) =
        coeWithTopNNReal m00 := by
      rw [hm00]; exact boundaryVC_congr_pred T topS cTop fun _ _ => by simp
    rw [h1', h2', coe_minNNWithTop]
  have hdv : vcOpt Ttop (wQ Ptop {vT} wtop) = (m11 : ℝ≥0∞) := by
    have h1 : vcOpt Ttop (wQ Ptop {vT} wtop) =
        boundaryVC T topU (fun x => if x = u then ⊤ else cTop x) (fun _ => True) := by
      rw [boundaryVC_eq_vcOpt]; congr 1; funext x
      by_cases hxu : x = uT
      · subst hxu; rw [wQ_of_mem_sdiff huT_P (by simp [huT_ne_vT])]; simp [uT]
      · by_cases hxv : x = vT
        · subst hxv; simp [wQ_of_mem, cTop, huv.symm, vT]
        · have hxNotP : x ∉ Ptop := by rw [hPtop_eq]; simp [hxu, hxv]
          rw [wQ_of_notMem hxNotP (by simp [hxv])]
          have h1 : x.1 ≠ u := fun h => hxu (Subtype.ext h)
          have h2 : x.1 ≠ v := fun h => hxv (Subtype.ext h)
          simp [wtop, cTop, h1, h2]
    rw [h1, boundaryVC_update_top T topU cTop u (fun _ => True),
      ← (boundaryVC_insert_root T huNotTop (Finset.singleton_subset_iff.mpr hrtTop)
        huT_nb cTop (fun _ => True) (fun _ => Iff.rfl)).2]
    have h2 : boundaryVC T topS cTop (fun X => ({d.root} : Finset V) ⊆ X ∧ True) =
        boundaryVC T topS cTop (fun X => d.root ∈ X) :=
      boundaryVC_congr_pred T topS cTop fun _ _ => by simp
    rw [h2, boundaryVC_update_zero T (fun x => (w x : ℝ≥0∞)) hvTop (fun X => d.root ∈ X)
      (fun X => by have hvNotRt : d.root ≠ v := fun h => hdF (h ▸ hvP); simp [hvNotRt]), hm11]
    exact boundaryVC_congr_pred T topS cTop fun _ _ => by tauto
  have hd0 : vcOpt Ttop (wQ Ptop ∅ wtop) = (m10 : ℝ≥0∞) := by
    have h1 : vcOpt Ttop (wQ Ptop ∅ wtop) =
        boundaryVC T topU (fun x => if x = u then ⊤ else if x = v then ⊤ else (w x : ℝ≥0∞))
          (fun _ => True) := by
      rw [boundaryVC_eq_vcOpt]; congr 1; funext x
      by_cases hxu : x = uT
      · subst hxu; rw [wQ_of_mem_sdiff huT_P (Finset.notMem_empty _)]; simp [uT]
      · by_cases hxv : x = vT
        · subst hxv; rw [wQ_of_mem_sdiff hvT_P (Finset.notMem_empty _)]; simp [vT, huv.symm]
        · have hxNotP : x ∉ Ptop := by rw [hPtop_eq]; simp [hxu, hxv]
          rw [wQ_of_notMem hxNotP (Finset.notMem_empty _)]
          have h1 : x.1 ≠ u := fun h => hxu (Subtype.ext h)
          have h2 : x.1 ≠ v := fun h => hxv (Subtype.ext h)
          simp [wtop, h1, h2]
    rw [h1, boundaryVC_update_top T topU _ u (fun _ => True)]
    have hc : boundaryVC T topU (fun x => if x = v then ⊤ else (w x : ℝ≥0∞))
        (fun X => u ∉ X ∧ True) =
        boundaryVC T topU (fun x => if x = v then ⊤ else cTop x) (fun X => u ∉ X ∧ True) :=
      boundaryVC_congr_weight T topU (fun y _ => by by_cases hyv : y = v <;> simp [cTop, hyv]) _
    rw [hc, ← (boundaryVC_insert_root T huNotTop (Finset.singleton_subset_iff.mpr hrtTop)
      huT_nb (fun x => if x = v then ⊤ else cTop x) (fun _ => True) (fun _ => Iff.rfl)).2,
      boundaryVC_update_top T topS cTop v, hm10]
    exact boundaryVC_congr_pred T topS cTop fun _ _ => by simp; tauto
  -- Canonical equivalences with the two split pieces `topU_sub` and `botS_sub`.
  let eTop : {x : {y // y ∈ brS} // x ∈ topU_sub} ≃ {y // y ∈ topU} :=
    { toFun := fun x => ⟨x.1.1, mem_restrictFinset.mp x.2⟩
      invFun := fun y => ⟨⟨y.1, htopU_sub_br y.2⟩, mem_restrictFinset.mpr y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eBot : {x : {y // y ∈ brS} // x ∈ botS_sub} ≃ {y // y ∈ botS} :=
    { toFun := fun x => ⟨x.1.1, mem_restrictFinset.mp x.2⟩
      invFun := fun y => ⟨⟨y.1, hbotS_sub_br y.2⟩, mem_restrictFinset.mpr y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have heTop_adj : ∀ a₁ a₂,
      (inducedSubgraph Tbr topU_sub).Adj a₁ a₂ ↔ Ttop.Adj (eTop a₁) (eTop a₂) :=
    fun _ _ => Iff.rfl
  have heBot_adj : ∀ a₁ a₂,
      (inducedSubgraph Tbr botS_sub).Adj a₁ a₂ ↔ (inducedSubgraph T botS).Adj (eBot a₁) (eBot a₂) :=
    fun _ _ => Iff.rfl
  -- Helper: join a feasible pricing on `Ttop` and `ch` on `Tbot` at `vSub`, and evaluate `optRev`.
  have hcase : ∀ (uSold vSold : Bool) (pu pv revTop revBot : ℝ≥0) (ch : LCAChoice V)
      (C : Commitment {x // x ∈ brS}) (hCv : C.HasAt vSub),
      ch.root = v → ch.sold = vSold →
      let Ctop : Commitment {y // y ∈ topU} :=
        if uSold then (if vSold then exactSoldCommitment Ptop {uT, vT}
          else exactSoldCommitment Ptop {uT})
        else (if vSold then exactSoldCommitment Ptop {vT} else exactSoldCommitment Ptop ∅)
      let Cbot : Commitment {y // y ∈ botS} :=
        if vSold then Commitment.singletonYes ⟨v, hvBot⟩ else Commitment.singletonNo ⟨v, hvBot⟩
      let pTop : Pricing {y // y ∈ topU} := fun y =>
        if y.1 = u then (if uSold then (pu : ℝ≥0∞) else ⊤)
        else if y.1 = v then (if vSold then (pv : ℝ≥0∞) else ⊤) else ⊤
      (∀ (x : {y // y ∈ brS}) (hx : x ∈ topU_sub),
        (x ∈ C.yes ↔ eTop ⟨x, hx⟩ ∈ Ctop.yes) ∧ (x ∈ C.no ↔ eTop ⟨x, hx⟩ ∈ Ctop.no)) →
      (∀ (x : {y // y ∈ brS}) (hx : x ∈ botS_sub),
        (x ∈ C.yes ↔ eBot ⟨x, hx⟩ ∈ Cbot.yes) ∧ (x ∈ C.no ↔ eBot ⟨x, hx⟩ ∈ Cbot.no)) →
      IsFeasiblePricing Ttop Ptop wtop Ctop pTop →
      revenue Ptop pTop = revTop →
      WithBot.some (revTop : ℝ≥0∞) = optRev Ttop Ptop wtop Ctop →
      IsFeasiblePricing (inducedSubgraph T botS) (restrictFinset botS P) (fun y => w y.1) Cbot
        (fun y => ch.evalPricing 0 y.1) →
      revenue (restrictFinset botS P) (fun y => ch.evalPricing 0 y.1) = revBot →
      WithBot.some (revBot : ℝ≥0∞) =
        optRev (inducedSubgraph T botS) (restrictFinset botS P) (fun y => w y.1) Cbot →
      WithBot.some (((revTop + revBot : ℝ≥0) : ℝ≥0∞)) = optRev Tbr Pbr wbr C ∧
      IsFeasiblePricing Tbr Pbr wbr C
        (fun x => if x.1 = u then (if uSold then (pu : ℝ≥0∞) else ⊤) else ch.evalPricing pv x.1) ∧
      revenue Pbr
        (fun x => if x.1 = u then (if uSold then (pu : ℝ≥0∞) else ⊤) else ch.evalPricing pv x.1) =
        revTop + revBot := by
    intro uSold vSold pu pv revTop revBot ch C hCv hrt hsold Ctop Cbot pTop hCtop hCbot
      hpTopF hpTopR hoptT hpBotF hpBotR hoptB
    have hopt_eq : WithBot.some (((revTop + revBot : ℝ≥0) : ℝ≥0∞)) = optRev Tbr Pbr wbr C := by
      rw [optRev_split_at_priceable hTbr_bip hsplit_v Pbr wbr C (mem_restrictFinset.mpr hvP) hCv,
        Fintype.sum_bool]
      have h1 : optRev (inducedSubgraph Tbr (if true then topU_sub else botS_sub))
          (restrictFinset (if true then topU_sub else botS_sub) Pbr)
          (fun x => wbr x.1) (C.restrictSub (if true then topU_sub else botS_sub)) =
          optRev Ttop Ptop wtop Ctop :=
        iso_optRev_eq eTop heTop_adj
          (PA := restrictFinset topU_sub Pbr) (PB := Ptop) (fun _ => by simp [Pbr, Ptop, eTop])
          (wA := fun x => wbr x.1) (wB := wtop) (fun _ => rfl)
          (CA := C.restrictSub topU_sub) (CB := Ctop)
          (fun x => by simpa [Commitment.mem_restrictSub_yes] using (hCtop x.1 x.2).1)
          (fun x => by simpa [Commitment.mem_restrictSub_no] using (hCtop x.1 x.2).2)
      have h2 : optRev (inducedSubgraph Tbr (if false then topU_sub else botS_sub))
          (restrictFinset (if false then topU_sub else botS_sub) Pbr)
          (fun x => wbr x.1) (C.restrictSub (if false then topU_sub else botS_sub)) =
          optRev (inducedSubgraph T botS) (restrictFinset botS P) (fun y => w y.1) Cbot :=
        iso_optRev_eq eBot heBot_adj
          (PA := restrictFinset botS_sub Pbr) (PB := restrictFinset botS P)
          (fun _ => by simp [Pbr, eBot])
          (wA := fun x => wbr x.1) (wB := fun y => w y.1) (fun _ => rfl)
          (CA := C.restrictSub botS_sub) (CB := Cbot)
          (fun x => by simpa [Commitment.mem_restrictSub_yes] using (hCbot x.1 x.2).1)
          (fun x => by simpa [Commitment.mem_restrictSub_no] using (hCbot x.1 x.2).2)
      rw [h1, h2, ← hoptT, ← hoptB]
      simp [WithBot.coe_add, ENNReal.coe_add]
    let ps : ∀ b : Bool, Pricing {x : {y // y ∈ brS} // x ∈ if b then topU_sub else botS_sub} :=
      fun b => match b with
      | true => fun x => pTop (eTop x)
      | false => fun x => ch.evalPricing 0 x.1.1
    have hisoTop := iso_isFeasiblePricing_iff eTop heTop_adj
      (PA := restrictFinset topU_sub Pbr) (PB := Ptop) (fun _ => by simp [Pbr, Ptop, eTop])
      (wA := fun x => wbr x.1) (wB := wtop) (fun _ => rfl)
      (CA := C.restrictSub topU_sub) (CB := Ctop)
      (fun x => by simpa [Commitment.mem_restrictSub_yes] using (hCtop x.1 x.2).1)
      (fun x => by simpa [Commitment.mem_restrictSub_no] using (hCtop x.1 x.2).2)
      (pA := ps true) (pB := pTop) (fun _ => rfl)
    have hisoBot := iso_isFeasiblePricing_iff eBot heBot_adj
      (PA := restrictFinset botS_sub Pbr) (PB := restrictFinset botS P)
      (fun _ => by simp [Pbr, eBot])
      (wA := fun x => wbr x.1) (wB := fun y => w y.1) (fun _ => rfl)
      (CA := C.restrictSub botS_sub) (CB := Cbot)
      (fun x => by simpa [Commitment.mem_restrictSub_yes] using (hCbot x.1 x.2).1)
      (fun x => by simpa [Commitment.mem_restrictSub_no] using (hCbot x.1 x.2).2)
      (pA := ps false) (pB := fun y => ch.evalPricing 0 y.1) (fun _ => rfl)
    have hpsF : ∀ b : Bool,
        IsFeasiblePricing (inducedSubgraph Tbr (if b then topU_sub else botS_sub))
          (restrictFinset (if b then topU_sub else botS_sub) Pbr) (fun x => wbr x.1)
          (C.restrictSub (if b then topU_sub else botS_sub)) (ps b) := by
      intro b; cases b
      · exact hisoBot.1.mpr hpBotF
      · exact hisoTop.1.mpr hpTopF
    have hpsRt : revenue (restrictFinset topU_sub Pbr) (ps true) = revTop := hisoTop.2.trans hpTopR
    have hpsRb : revenue (restrictFinset botS_sub Pbr) (ps false) = revBot := hisoBot.2.trans hpBotR
    obtain ⟨hJ, hJrev⟩ :=
      stackelbergSplitting_join hsplit_v Pbr C hCv (fun _ x => wbr x.1) ps hpsF
    have hsum_w : ∀ x ∉ Pbr, sumOnParts (fun b : Bool => if b then topU_sub else botS_sub)
        (fun _ x => wbr x.1) x = wbr x := fun x hxNot => by
      have hxv : x ≠ vSub := fun h => hxNot (h ▸ mem_restrictFinset.mpr hvP)
      obtain ⟨b, hxb⟩ := hsplit_v.cover_verts x
      exact sumOnParts_of_ne_cut hsplit_v _ hxb hxv
    have hsum_p : ∀ x ∈ Pbr,
        sumOnParts (fun b : Bool => if b then topU_sub else botS_sub) ps x =
          (if x.1 = u then (if uSold then (pu : ℝ≥0∞) else ⊤) else ch.evalPricing pv x.1) := by
      intro x hxP
      by_cases hxv : x = vSub
      · subst hxv
        rw [sumOnParts_at_cut hsplit_v ps, Fintype.sum_bool]
        have hev := evalPricing_add_root ch pv v
        cases ch with
        | mk r s loc cs =>
          dsimp only [LCAChoice.root, LCAChoice.sold] at hrt hsold
          subst hrt; subst hsold
          cases s with
          | true =>
            dsimp only [ps, pTop, eTop, vSub] at hev ⊢
            rw [hev]; simp [huv.symm]
          | false =>
            dsimp only [ps, pTop, eTop, vSub] at hev ⊢
            rw [hev]; simp [huv.symm, LCAChoice.evalPricing]
      · have hx1v : x.1 ≠ v := fun h => hxv (Subtype.ext h)
        by_cases hxu : x.1 = u
        · have hxT : x ∈ topU_sub := mem_restrictFinset.mpr (hxu ▸ Finset.mem_insert_self u topS)
          rw [sumOnParts_of_ne_cut hsplit_v ps (i := true) hxT hxv]; simp [ps, pTop, eTop, hxu]
        · have hxD : x.1 ∈ d.verts.toFinset := (Finset.mem_insert.mp x.2).resolve_left hxu
          have hxB : x.1 ∈ botS := by
            rcases Finset.mem_union.mp (hunion ▸ hxD) with hxT | hxB
            · exact absurd (htopP x.1 hxT (mem_restrictFinset.mp hxP)) hx1v
            · exact hxB
          rw [sumOnParts_of_ne_cut hsplit_v ps (i := false) (mem_restrictFinset.mpr hxB) hxv]
          simp only [ps, hxu, ↓reduceIte]
          have hev := evalPricing_add_root ch pv x.1
          cases ch with
          | mk r s loc cs =>
            dsimp only [LCAChoice.root, LCAChoice.sold] at hrt hsold
            subst hrt; subst hsold
            cases s with
            | true => dsimp only at hev; rw [hev]; simp [hx1v]
            | false => dsimp only at hev; rw [hev]
    have hfeasF := (isFeasiblePricing_congr hsum_w hsum_p).mp hJ
    have hrevF : revenue Pbr
        (fun x => if x.1 = u then (if uSold then (pu : ℝ≥0∞) else ⊤) else ch.evalPricing pv x.1) =
        revTop + revBot := by
      have hcr : revenue Pbr
          (fun x => if x.1 = u then (if uSold then (pu : ℝ≥0∞) else ⊤) else ch.evalPricing pv x.1) =
          revenue Pbr (sumOnParts (fun b : Bool => if b then topU_sub else botS_sub) ps) := by
        rw [revenue_eq_sum, revenue_eq_sum]
        exact Finset.sum_congr rfl fun x hx => congrArg ENNReal.toNNReal (hsum_p x hx).symm
      rw [hcr, hJrev, Fintype.sum_bool]
      exact congrArg₂ (· + ·) hpsRt hpsRb
    exact ⟨hopt_eq, hfeasF, hrevF⟩
  -- Instantiate `hcase` for all four `(uSold, vSold)` pairs.
  have hvNotU_y : vSub ∉ (Commitment.singletonYes uSub).yes := by
    simp [uSub, vSub, Subtype.ext_iff, huv.symm]
  have hvNotU_n : vSub ∉ (Commitment.singletonYes uSub).no := by simp
  have hvNotUN_y : vSub ∉ (Commitment.singletonNo uSub).yes := by simp
  have hvNotUN_n : vSub ∉ (Commitment.singletonNo uSub).no := by
    simp [uSub, vSub, Subtype.ext_iff, huv.symm]
  have hkeys_bot : ∀ x, (x ∈ botS ∧ x ∈ P) ↔ (x ∈ d.verts.toFinset ∧ x ∈ P) := fun x => by
    constructor
    · rintro ⟨hxB, hxP⟩; exact ⟨hunion ▸ Finset.mem_union_right _ hxB, hxP⟩
    · rintro ⟨hxD, hxP⟩
      rcases Finset.mem_union.mp (hunion ▸ hxD) with hxT | hxB
      · exact ⟨(htopP x hxT hxP) ▸ hvBot, hxP⟩
      · exact ⟨hxB, hxP⟩
  have hYY_pair := pairOptPricing_spec huT_P hvT_P huT_ne_vT hduv hdu hdv hd0
  have hYN_sing := singletonOptPricing_spec huT_P hdu hd0
  have hNY_sing := singletonOptPricing_spec hvT_P hdv hd0
  have hNN_emp := emptyOptPricing_spec (by rw [hd0]; exact ENNReal.coe_lt_top)
  let duv := min m11 m01
  let du := minNNWithTop m10 m00
  let dv := m11
  let d0 := m10
  let puYY := min (dv - duv) (d0 - duv)
  let pvYY := min (du - duv) ((d0 - duv) - puYY)
  have hYY := hcase true true puYY pvYY (puYY + pvYY) revY chY
    ((Commitment.singletonYes uSub).insertYes vSub hvNotU_n)
    (Commitment.hasAt_iff.mpr (Or.inl (by simp))) hchYrt hchYs
    (fun x hx => by
      simp only [↓reduceIte, Commitment.insertYes_yes, Commitment.insertYes_no,
        Commitment.singletonYes_yes, Commitment.singletonYes_no, exactSoldCommitment_yes,
        exactSoldCommitment_no, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff,
        Finset.notMem_empty, Subtype.ext_iff, eTop, uSub, vSub, uT, vT, hPtop_eq]
      tauto)
    (fun x hx => by
      simp only [↓reduceIte, Commitment.insertYes_yes, Commitment.insertYes_no,
        Commitment.singletonYes_yes, Commitment.singletonYes_no, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, Subtype.ext_iff, eBot, uSub, vSub]
      have hxu : x.1 ≠ u := fun h => huNotBot (h ▸ mem_restrictFinset.mp hx)
      simp [hxu])
    (by
      refine (isFeasiblePricing_congr (fun _ _ => rfl) fun y _ => ?_).mp hYY_pair.1
      simp only [Subtype.ext_iff, uT, vT]; rfl)
    (by
      rw [← hYY_pair.2.1, revenue_eq_sum, revenue_eq_sum]
      exact Finset.sum_congr rfl fun y _ => by simp only [Subtype.ext_iff, uT, vT]; rfl)
    hYY_pair.2.2.2 hfeasY hrevY hoptY
  have hYN := hcase true false (d0 - du) 0 (d0 - du) revN chN
    ((Commitment.singletonYes uSub).insertNo vSub hvNotU_y)
    (Commitment.hasAt_iff.mpr (Or.inr (by simp))) hchNrt hchNs
    (fun x hx => by
      simp only [Bool.false_eq_true, ↓reduceIte, Commitment.insertNo_yes, Commitment.insertNo_no,
        Commitment.singletonYes_yes, Commitment.singletonYes_no, exactSoldCommitment_yes,
        exactSoldCommitment_no, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff,
        Finset.notMem_empty, or_false, Subtype.ext_iff, eTop, uSub, vSub, uT, vT, hPtop_eq]
      refine ⟨Iff.rfl, ⟨fun h => ⟨Or.inr h, h ▸ huv.symm⟩, ?_⟩⟩
      rintro ⟨h | h, hne⟩
      · exact absurd h hne
      · exact h)
    (fun x hx => by
      simp only [Bool.false_eq_true, ↓reduceIte, Commitment.insertNo_yes, Commitment.insertNo_no,
        Commitment.singletonYes_yes, Commitment.singletonYes_no, Commitment.singletonNo_yes,
        Commitment.singletonNo_no, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        Subtype.ext_iff, eBot, uSub, vSub]
      have hxu : x.1 ≠ u := fun h => huNotBot (h ▸ mem_restrictFinset.mp hx)
      simp [hxu])
    (by
      refine (isFeasiblePricing_congr (fun _ _ => rfl) fun y _ => ?_).mp hYN_sing.1
      by_cases h1 : y = uT
      · subst h1; simp only [uT, ↓reduceIte]; rfl
      · have h1' : y.1 ≠ u := fun h => h1 (Subtype.ext h)
        simp only [h1, h1', ↓reduceIte]; by_cases h2 : y.1 = v <;> simp [h2])
    (by
      refine Eq.trans ?_ hYN_sing.2.1
      rw [revenue_eq_sum, revenue_eq_sum]
      refine Finset.sum_congr rfl fun y _ => congrArg ENNReal.toNNReal ?_
      by_cases h1 : y = uT
      · subst h1; simp only [uT, ↓reduceIte]; rfl
      · have h1' : y.1 ≠ u := fun h => h1 (Subtype.ext h)
        simp only [h1, h1', ↓reduceIte]; by_cases h2 : y.1 = v <;> simp [h2])
    hYN_sing.2.2 hfeasN hrevN hoptN
  have hNY := hcase false true 0 (d0 - dv) (d0 - dv) revY chY
    ((Commitment.singletonNo uSub).insertYes vSub hvNotUN_n)
    (Commitment.hasAt_iff.mpr (Or.inl (by simp))) hchYrt hchYs
    (fun x hx => by
      simp only [Bool.false_eq_true, ↓reduceIte, Commitment.insertYes_yes, Commitment.insertYes_no,
        Commitment.singletonNo_yes, Commitment.singletonNo_no, exactSoldCommitment_yes,
        exactSoldCommitment_no, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff,
        Finset.notMem_empty, or_false, Subtype.ext_iff, eTop, uSub, vSub, uT, vT, hPtop_eq]
      refine ⟨Iff.rfl, ⟨fun h => ⟨Or.inl h, h ▸ huv⟩, ?_⟩⟩
      rintro ⟨h | h, hne⟩
      · exact h
      · exact absurd h hne)
    (fun x hx => by
      simp only [↓reduceIte, Commitment.insertYes_yes, Commitment.insertYes_no,
        Commitment.singletonNo_yes, Commitment.singletonNo_no, Commitment.singletonYes_yes,
        Commitment.singletonYes_no, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        Subtype.ext_iff, eBot, uSub, vSub]
      have hxu : x.1 ≠ u := fun h => huNotBot (h ▸ mem_restrictFinset.mp hx)
      simp [hxu])
    (by
      refine (isFeasiblePricing_congr (fun _ _ => rfl) fun y _ => ?_).mp hNY_sing.1
      by_cases h1 : y = vT
      · subst h1; simp only [vT, huv.symm, ↓reduceIte]; rfl
      · have h1' : y.1 ≠ v := fun h => h1 (Subtype.ext h)
        by_cases h2 : y.1 = u
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        · simp only [h1, h1', h2, ↓reduceIte])
    (by
      refine Eq.trans ?_ hNY_sing.2.1
      rw [revenue_eq_sum, revenue_eq_sum]
      refine Finset.sum_congr rfl fun y _ => congrArg ENNReal.toNNReal ?_
      by_cases h1 : y = vT
      · subst h1; simp only [vT, huv.symm, ↓reduceIte]; rfl
      · have h1' : y.1 ≠ v := fun h => h1 (Subtype.ext h)
        by_cases h2 : y.1 = u
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        · simp only [h1, h1', h2, ↓reduceIte])
    hNY_sing.2.2 hfeasY hrevY hoptY
  have hNN := hcase false false 0 0 0 revN chN
    ((Commitment.singletonNo uSub).insertNo vSub hvNotUN_y)
    (Commitment.hasAt_iff.mpr (Or.inr (by simp))) hchNrt hchNs
    (fun x hx => by
      simp only [Bool.false_eq_true, ↓reduceIte, Commitment.insertNo_yes, Commitment.insertNo_no,
        Commitment.singletonNo_yes, Commitment.singletonNo_no, exactSoldCommitment_yes,
        exactSoldCommitment_no, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, Subtype.ext_iff, eTop, uSub, vSub, uT, vT, hPtop_eq,
        Finset.sdiff_empty]
      tauto)
    (fun x hx => by
      simp only [Bool.false_eq_true, ↓reduceIte, Commitment.insertNo_yes, Commitment.insertNo_no,
        Commitment.singletonNo_yes, Commitment.singletonNo_no, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, Subtype.ext_iff, eBot, uSub, vSub]
      have hxu : x.1 ≠ u := fun h => huNotBot (h ▸ mem_restrictFinset.mp hx)
      simp [hxu])
    (by
      refine (isFeasiblePricing_congr (fun _ _ => rfl) fun y _ => ?_).mp hNN_emp.1
      by_cases h1 : y.1 = u <;> by_cases h2 : y.1 = v <;> simp [h1, h2])
    (by
      rw [← hNN_emp.2.1, revenue_eq_sum, revenue_eq_sum]
      exact Finset.sum_congr rfl fun y _ => by
        by_cases h1 : y.1 = u <;> by_cases h2 : y.1 = v <;> simp [h1, h2])
    hNN_emp.2.2 hfeasN hrevN hoptN
  -- Combine via `optRev_eq_max_insertYes_insertNo` at `vSub` for both `u = Yes` and `u = No`.
  have hmaxY : optRev Tbr Pbr wbr (Commitment.singletonYes uSub) =
      WithBot.some ((max (puYY + pvYY + revY) (d0 - du + revN) : ℝ≥0) : ℝ≥0∞) := by
    rw [optRev_eq_max_insertYes_insertNo Tbr Pbr wbr (Commitment.singletonYes uSub)
      hvNotU_y hvNotU_n, ← hYY.1, ← hYN.1]
    simp [ENNReal.coe_max]
  have hmaxN : optRev Tbr Pbr wbr (Commitment.singletonNo uSub) =
      WithBot.some ((max (d0 - dv + revY) revN : ℝ≥0) : ℝ≥0∞) := by
    rw [optRev_eq_max_insertYes_insertNo Tbr Pbr wbr (Commitment.singletonNo uSub)
      hvNotUN_y hvNotUN_n, ← hNY.1, ← hNN.1, zero_add]
    simp [ENNReal.coe_max]
  have hweaken : ∀ {C₁ C₂ : Commitment {x // x ∈ brS}} {p : Pricing {x // x ∈ brS}},
      C₁.yes ⊆ C₂.yes → C₁.no ⊆ C₂.no →
      IsFeasiblePricing Tbr Pbr wbr C₂ p → IsFeasiblePricing Tbr Pbr wbr C₁ p := by
    intro C₁ C₂ p hY hN hp
    obtain ⟨X, h1, h2, h3, h4⟩ := hp.exists_witness
    refine isFeasiblePricing_of_witness h1 h2 h3 ?_
    rw [Commitment.satisfies_iff] at h4 ⊢
    exact ⟨hY.trans h4.1, h4.2.mono_left hN⟩
  have hYY_f : IsFeasiblePricing Tbr Pbr wbr (Commitment.singletonYes uSub)
      (fun x => if x.1 = u then (puYY : ℝ≥0∞) else chY.evalPricing pvYY x.1) := by
    refine hweaken ?_ ?_ (by simpa only [eq_self, ↓reduceIte] using hYY.2.1) <;> simp [uSub]
  have hYY_r : revenue Pbr (fun x => if x.1 = u then (puYY : ℝ≥0∞) else chY.evalPricing pvYY x.1) =
      puYY + pvYY + revY := by simpa only [eq_self, ↓reduceIte] using hYY.2.2
  have hYN_f : IsFeasiblePricing Tbr Pbr wbr (Commitment.singletonYes uSub)
      (fun x => if x.1 = u then ((d0 - du : ℝ≥0) : ℝ≥0∞) else chN.evalPricing 0 x.1) := by
    refine hweaken ?_ ?_ (by simpa only [eq_self, ↓reduceIte] using hYN.2.1) <;> simp [uSub]
  have hYN_r : revenue Pbr
      (fun x => if x.1 = u then ((d0 - du : ℝ≥0) : ℝ≥0∞) else chN.evalPricing 0 x.1) =
      d0 - du + revN := by simpa only [eq_self, ↓reduceIte] using hYN.2.2
  have hNY_f : IsFeasiblePricing Tbr Pbr wbr (Commitment.singletonNo uSub)
      (fun x => if x.1 = u then ⊤ else chY.evalPricing (d0 - dv) x.1) := by
    refine hweaken ?_ ?_ (by simpa only [Bool.false_eq_true, ↓reduceIte] using hNY.2.1) <;>
      simp [uSub]
  have hNY_r : revenue Pbr (fun x => if x.1 = u then ⊤ else chY.evalPricing (d0 - dv) x.1) =
      d0 - dv + revY := by simpa only [Bool.false_eq_true, ↓reduceIte] using hNY.2.2
  have hNN_f : IsFeasiblePricing Tbr Pbr wbr (Commitment.singletonNo uSub)
      (fun x => if x.1 = u then ⊤ else chN.evalPricing 0 x.1) := by
    refine hweaken ?_ ?_ (by simpa only [Bool.false_eq_true, ↓reduceIte] using hNN.2.1) <;>
      simp [uSub]
  have hNN_r : revenue Pbr (fun x => if x.1 = u then ⊤ else chN.evalPricing 0 x.1) = revN := by
    simpa only [Bool.false_eq_true, ↓reduceIte, zero_add] using hNN.2.2
  dsimp only [lcaBranchCombine]
  by_cases h1 : d0 - du + revN ≤ puYY + pvYY + revY <;>
    by_cases h2 : revN ≤ d0 - dv + revY
  · have h1' := h1; have h2' := h2
    dsimp only [duv, du, dv, d0, puYY, pvYY] at h1' h2'
    simp only [h1', h2', ↓reduceIte]
    exact ⟨by rw [hmaxY, max_eq_left h1], by rw [hmaxN, max_eq_left h2],
      hchYNd, fun x => (hchYKeys x).trans (hkeys_bot x), hYY_f, hYY_r,
      hchYNd, fun x => (hchYKeys x).trans (hkeys_bot x), hNY_f, hNY_r⟩
  · have h1' := h1; have h2' := h2
    dsimp only [duv, du, dv, d0, puYY, pvYY] at h1' h2'
    simp only [h1', h2', ↓reduceIte]
    exact ⟨by rw [hmaxY, max_eq_left h1], by rw [hmaxN, max_eq_right (le_of_not_ge h2)],
      hchYNd, fun x => (hchYKeys x).trans (hkeys_bot x), hYY_f, hYY_r,
      hchNNd, fun x => (hchNKeys x).trans (hkeys_bot x), hNN_f, hNN_r⟩
  · have h1' := h1; have h2' := h2
    dsimp only [duv, du, dv, d0, puYY, pvYY] at h1' h2'
    simp only [h1', h2', ↓reduceIte]
    exact ⟨by rw [hmaxY, max_eq_right (le_of_not_ge h1)], by rw [hmaxN, max_eq_left h2],
      hchNNd, fun x => (hchNKeys x).trans (hkeys_bot x), hYN_f, hYN_r,
      hchYNd, fun x => (hchYKeys x).trans (hkeys_bot x), hNY_f, hNY_r⟩
  · have h1' := h1; have h2' := h2
    dsimp only [duv, du, dv, d0, puYY, pvYY] at h1' h2'
    simp only [h1', h2', ↓reduceIte]
    exact ⟨by rw [hmaxY, max_eq_right (le_of_not_ge h1)],
      by rw [hmaxN, max_eq_right (le_of_not_ge h2)],
      hchNNd, fun x => (hchNKeys x).trans (hkeys_bot x), hYN_f, hYN_r,
      hchNNd, fun x => (hchNKeys x).trans (hkeys_bot x), hNN_f, hNN_r⟩

end LCADPDefs

end Papers.arxiv_2607_16078
