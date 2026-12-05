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

public import Papers.arxiv_2607_16078.FPTPad
public import Papers.arxiv_2607_16078.PseudopolyBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Capped List DP for Stackelberg Vertex Cover on Trees

This module constructs the polynomial-time Turing-machine building blocks for the unary-padded
Section 5 dynamic program of Dominik Scheder and Johannes Tantow, *Solving Stackelberg Vertex
Cover on trees using split and join* (`arXiv:2607.16078`):

* `computableInPolyTime_weightLookup`, `computableInPolyTime_maxFixedWeight`, and
  `hasAdjPriceableBool` (shared with `VisibilityFPT.lean`).
* The revenue-capped bottom-up list-table DP `pseudoDPAllTables`, `pseudoDPValList`, and decider
  `pseudoDPDecidePadded` on unary-padded `(inst, wMax)`, proved `ComputableInPolyTime`.

## Main definitions

* `Papers.arxiv_2607_16078.hasAdjPriceableBool`.
* `Papers.arxiv_2607_16078.dpCap`, `addOptNatCap`, `PseudoTable`, `getTab`, `effWeightCap`,
  `pseudoDPBaseTable`, `combineEntryCap`, `combineTableCap`, `lookupDPTable`,
  `computeVertexTable`, `pseudoDPAllTables`, `pseudoDPValList`, `pseudoDPDecidePadded`.

## Main results

* `Papers.arxiv_2607_16078.computableInPolyTime_weightLookup`,
  `computableInPolyTime_maxFixedWeight`, `computableInPolyTime_hasAdjPriceableBool`.
* `Papers.arxiv_2607_16078.hasAdjPriceableBool_eq_true_iff`,
  `isIndepSet_of_hasAdjPriceableBool_false`.
* `Papers.arxiv_2607_16078.computableInPolyTime_pseudoDPDecidePadded`.
-/

public section

namespace Papers.arxiv_2607_16078

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section PolyTimeHelpers

private lemma pt_not {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x => !(f x)) enc encBool :=
  (ComputableInPolyTime.ite' hf (ComputableInPolyTime.const false)
    (ComputableInPolyTime.const true)).of_enc_eq fun x => by cases f x <;> rfl

private lemma pt_and {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x && g x) enc encBool :=
  (ComputableInPolyTime.ite' hf hg (ComputableInPolyTime.const false)).of_enc_eq fun x => by
    cases f x <;> rfl

private lemma length_encNat_le_succ (n cap : ℕ) (h : n ≤ cap) :
    (encNat n).length ≤ cap + 1 := by
  have h1 : (encNat n).length ≤ Nat.log2 cap + 1 := length_encNat_le_log2 h
  have h2 : Nat.log2 cap ≤ cap := Nat.log2_le_self cap
  omega

/-- Polynomial-time computability of `weightLookup`. -/
theorem computableInPolyTime_weightLookup :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => weightLookup p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  let encIn := encPair (encList (encPair encNat encNat)) encNat
  have hfind : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => p.1.find? (fun q => q.1 == p.2))
      encIn (encOption (encPair encNat encNat)) :=
    ComputableInPolyTime.findWithInput
      (test := fun (p : List (ℕ × ℕ) × ℕ) (q : ℕ × ℕ) => q.1 == p.2)
      (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.beq
        ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd encIn _))
        ((ComputableInPolyTime.snd _ encNat).comp (ComputableInPolyTime.fst encIn _)))
  have hmap : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => (p.1.find? (fun q => q.1 == p.2)).map Prod.snd)
      encIn (encOption encNat) :=
    ComputableInPolyTime.optionMapWithInput hfind
      ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd encIn _))
  have hget : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => ((p.1.find? (fun q => q.1 == p.2)).map Prod.snd).getD 0)
      encIn encNat :=
    ComputableInPolyTime.optionGetDWithInput hmap (ComputableInPolyTime.const 0)
  refine hget.of_enc_eq fun p => congrArg encNat ?_
  cases h : p.1.find? (fun q => q.1 == p.2) with
  | none =>
    have hw : weightLookup p.1 p.2 = 0 := by
      refine weightLookup_eq_zero_of_not_mem fun q hq heq => ?_
      have := List.find?_eq_none.mp h q hq
      simp [heq] at this
    simp [hw]
  | some q =>
    have hp := List.find?_some h
    have hq1 : q.1 = p.2 := beq_iff_eq.mp hp
    have h' : p.1.find? (fun r => r.1 == p.2) = some (p.2, q.2) := by
      rcases q with ⟨q1, q2⟩
      dsimp only at hq1
      subst hq1
      exact h
    simp [weightLookup_eq_of_find? h']

/-- Polynomial-time computability of `maxFixedWeight` in binary (`encNat`). -/
theorem computableInPolyTime_maxFixedWeight :
    ComputableInPolyTime maxFixedWeight encStackelbergVCTreeInstance encNat := by
  let encI := encStackelbergVCTreeInstance
  have hid : ComputableInPolyTime (fun inst : StackelbergVCTreeInstance => inst) encI encI :=
    ComputableInPolyTime.id' (encIn := encI)
  have hG : ComputableInPolyTime StackelbergVCTreeInstance.graph encI encGraph :=
    encStackelbergVCTreeInstance_graph_polyTime hid
  have hverts : ComputableInPolyTime (fun inst : StackelbergVCTreeInstance => inst.graph.vertices)
      encI (encList encNat) :=
    encGraph_vertices_polyTime hG
  have hprice : ComputableInPolyTime StackelbergVCTreeInstance.priceable encI (encList encNat) :=
    encStackelbergVCTreeInstance_priceable_polyTime hid
  have hweights : ComputableInPolyTime StackelbergVCTreeInstance.weights encI
      (encList (encPair encNat encNat)) :=
    encStackelbergVCTreeInstance_weights_polyTime hid
  have hfilt : ComputableInPolyTime
      (fun inst : StackelbergVCTreeInstance =>
        inst.graph.vertices.filter (fun v => !(inst.priceable.contains v)))
      encI (encList encNat) :=
    ComputableInPolyTime.filterWithInput
      (test := fun inst v => !(inst.priceable.contains v))
      hverts
      (pt_not (ComputableInPolyTime.contains
        (hprice.comp (ComputableInPolyTime.fst encI encNat))
        (ComputableInPolyTime.snd encI encNat)))
  have hstep : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × ℕ) × ℕ => max p.1.2 (weightLookup p.1.1 p.2))
      (encPair (encPair (encList (encPair encNat encNat)) encNat) encNat) encNat :=
    ComputableInPolyTime.binary_max'
      ((ComputableInPolyTime.snd _ encNat).comp (ComputableInPolyTime.fst _ encNat))
      (computableInPolyTime_weightLookup.comp
        (((ComputableInPolyTime.fst _ encNat).comp (ComputableInPolyTime.fst _ encNat)).prod
          (ComputableInPolyTime.snd _ encNat)))
  have hlenW : PolyBounded (fun inst => (encI inst).length)
      (fun inst => (encList (encPair encNat encNat) inst.weights).length + 1) :=
    hweights.polyBounded_length.add (PolyBounded.const 1)
  have hfold := ComputableInPolyTime.foldlWith_spec
    (par := StackelbergVCTreeInstance.weights)
    (list := fun inst => inst.graph.vertices.filter (fun v => !(inst.priceable.contains v)))
    (init := fun _ => (0 : ℕ))
    (step := fun ws acc v => max acc (weightLookup ws v))
    hweights hfilt (ComputableInPolyTime.const 0) hstep
    (invariant := fun inst _ acc =>
      (encNat acc).length ≤ (encList (encPair encNat encNat) inst.weights).length + 1)
    (fun _ => by
      have h0 : (encNat 0).length ≤ 1 := by decide
      omega)
    (fun inst _ acc v _ hinv => by
      have hwl : (encNat (weightLookup inst.weights v)).length ≤
          (encList (encPair encNat encNat) inst.weights).length + 1 := by
        cases hf : inst.weights.find? (fun q => q.1 == v) with
        | none =>
          have hw : weightLookup inst.weights v = 0 := by
            refine weightLookup_eq_zero_of_not_mem fun q hq heq => ?_
            have := List.find?_eq_none.mp hf q hq
            simp [heq] at this
          rw [hw]
          have h0 : (encNat 0).length ≤ 1 := by decide
          omega
        | some q =>
          have hmem : q ∈ inst.weights := List.mem_of_find?_eq_some hf
          have hp := List.find?_some hf
          have hq1 : q.1 = v := beq_iff_eq.mp hp
          have hw : weightLookup inst.weights v = q.2 := by
            rcases q with ⟨q1, q2⟩
            dsimp only at hq1
            subst hq1
            exact weightLookup_eq_of_find? hf
          rw [hw]
          have hpair : (encPair encNat encNat q).length ≤
              (encList (encPair encNat encNat) inst.weights).length :=
            SizedListEncoding.length_elem_le (encA := encPair encNat encNat)
              (encL := encList (encPair encNat encNat)) inst.weights q hmem
          have hsnd : (encNat q.2).length ≤ (encPair encNat encNat q).length :=
            length_le_encPair_right encNat encNat q
          omega
      rcases le_total acc (weightLookup inst.weights v) with hle | hle
      · rw [max_eq_right hle]; exact hwl
      · rw [max_eq_left hle]; exact hinv)
    hlenW
    (fun _ _ _ _ hinv => hinv)
  exact hfold.1.of_enc_eq fun inst => congrArg encNat (maxFixedWeight_eq inst)

/-- Boolean check whether `inst` contains two adjacent priceable vertices. -/
def hasAdjPriceableBool (inst : StackelbergVCTreeInstance) : Bool :=
  inst.graph.distinctVertices.any fun u =>
    inst.priceable.contains u &&
    inst.graph.distinctVertices.any fun v =>
      inst.priceable.contains v && inst.graph.adjBool u v

theorem computableInPolyTime_hasAdjPriceableBool :
    ComputableInPolyTime hasAdjPriceableBool encStackelbergVCTreeInstance encBool := by
  let encI := encStackelbergVCTreeInstance
  have hid : ComputableInPolyTime (fun inst : StackelbergVCTreeInstance => inst) encI encI :=
    ComputableInPolyTime.id' (encIn := encI)
  have hG : ComputableInPolyTime StackelbergVCTreeInstance.graph encI encGraph :=
    encStackelbergVCTreeInstance_graph_polyTime hid
  have hDV : ComputableInPolyTime
      (fun inst : StackelbergVCTreeInstance => inst.graph.distinctVertices) encI (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hP : ComputableInPolyTime StackelbergVCTreeInstance.priceable encI (encList encNat) :=
    encStackelbergVCTreeInstance_priceable_polyTime hid
  have hinnerTest : ComputableInPolyTime
      (fun q : (StackelbergVCTreeInstance × ℕ) × ℕ =>
        q.1.1.priceable.contains q.2 && q.1.1.graph.adjBool q.1.2 q.2)
      (encPair (encPair encI encNat) encNat) encBool :=
    pt_and
      (ComputableInPolyTime.contains
        (hP.comp ((ComputableInPolyTime.fst encI encNat).comp
          (ComputableInPolyTime.fst _ encNat)))
        (ComputableInPolyTime.snd _ encNat))
      (Graph.computableInPolyTime_adjBool_comp
        (hG.comp ((ComputableInPolyTime.fst encI encNat).comp (ComputableInPolyTime.fst _ encNat)))
        ((ComputableInPolyTime.snd encI encNat).comp (ComputableInPolyTime.fst _ encNat))
        (ComputableInPolyTime.snd _ encNat))
  have hinner : ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ =>
        p.1.graph.distinctVertices.any fun v =>
          p.1.priceable.contains v && p.1.graph.adjBool p.2 v)
      (encPair encI encNat) encBool :=
    ComputableInPolyTime.anyWithInput
      (test := fun (p : StackelbergVCTreeInstance × ℕ) (v : ℕ) =>
        p.1.priceable.contains v && p.1.graph.adjBool p.2 v)
      (hDV.comp (ComputableInPolyTime.fst encI encNat))
      hinnerTest
  have houterTest : ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ =>
        p.1.priceable.contains p.2 &&
        p.1.graph.distinctVertices.any fun v =>
          p.1.priceable.contains v && p.1.graph.adjBool p.2 v)
      (encPair encI encNat) encBool :=
    pt_and
      (ComputableInPolyTime.contains
        (hP.comp (ComputableInPolyTime.fst encI encNat))
        (ComputableInPolyTime.snd encI encNat))
      hinner
  exact ComputableInPolyTime.anyWithInput
    (test := fun inst u =>
      inst.priceable.contains u &&
      inst.graph.distinctVertices.any fun v =>
        inst.priceable.contains v && inst.graph.adjBool u v)
    hDV houterTest

theorem hasAdjPriceableBool_eq_true_iff (inst : StackelbergVCTreeInstance) :
    hasAdjPriceableBool inst = true ↔
      ∃ u v : {x // x ∈ inst.graph.vertices},
        u ∈ inst.toPriceable ∧ v ∈ inst.toPriceable ∧ inst.graph.induced.Adj u v := by
  dsimp only [hasAdjPriceableBool]
  simp only [List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem,
    Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨u, huD, huP, v, hvD, hvP, hadj⟩
    refine ⟨⟨u, Graph.mem_distinctVertices.mp huD⟩, ⟨v, Graph.mem_distinctVertices.mp hvD⟩, ?_, ?_,
      Graph.induced_adj.mpr hadj⟩
    · exact (StackelbergVCTreeInstance.mem_toPriceable inst _).mpr huP
    · exact (StackelbergVCTreeInstance.mem_toPriceable inst _).mpr hvP
  · rintro ⟨u, v, huP, hvP, hadj⟩
    refine ⟨u.1, Graph.mem_distinctVertices.mpr u.2,
      (StackelbergVCTreeInstance.mem_toPriceable inst u).mp huP,
      v.1, Graph.mem_distinctVertices.mpr v.2,
      (StackelbergVCTreeInstance.mem_toPriceable inst v).mp hvP,
      Graph.induced_adj.mp hadj⟩

theorem isIndepSet_of_hasAdjPriceableBool_false {inst : StackelbergVCTreeInstance}
    (hf : hasAdjPriceableBool inst = false) :
    inst.graph.induced.IsIndepSet (inst.toPriceable : Set {x // x ∈ inst.graph.vertices}) := by
  intro u hu v hv _ hadj
  have ht : hasAdjPriceableBool inst = true :=
    (hasAdjPriceableBool_eq_true_iff inst).mpr ⟨u, v, hu, hv, hadj⟩
  rw [hf] at ht
  exact Bool.false_ne_true ht

end PolyTimeHelpers

section CappedListDP

/-- Revenue upper bound used to cap intermediate sums so DP table bit-lengths stay polynomial
uniformly on all inputs (and exact on all valid trees). -/
def dpCap (inst : StackelbergVCTreeInstance) (wMax : ℕ) : ℕ :=
  (inst.graph.distinctVertices.length + 1) * (wMax + 1)

theorem dpCap_eq_mul (inst : StackelbergVCTreeInstance) (wMax : ℕ) :
    dpCap inst wMax = (inst.graph.distinctVertices.length + 1) * (wMax + 1) := by rfl

/-- Capped addition on `Option ℕ`. -/
def addOptNatCap (cap : ℕ) (a b : Option ℕ) : Option ℕ :=
  a.elim none fun x => b.elim none fun y => some (min cap (x + y))

@[simp]
theorem addOptNatCap_none_left (cap : ℕ) (b : Option ℕ) : addOptNatCap cap none b = none := by rfl

@[simp]
theorem addOptNatCap_none_right (cap : ℕ) (a : Option ℕ) : addOptNatCap cap a none = none := by
  cases a <;> rfl

@[simp]
theorem addOptNatCap_some (cap x y : ℕ) :
    addOptNatCap cap (some x) (some y) = some (min cap (x + y)) := by rfl

private def optLe (cap : ℕ) (o : Option ℕ) : Prop :=
  ∀ r, o = some r → r ≤ cap

private lemma optLe_none (cap : ℕ) : optLe cap none := fun _ h => nomatch h

private lemma optLe_addOptNatCap (cap : ℕ) (a b : Option ℕ) :
    optLe cap (addOptNatCap cap a b) := by
  cases a with
  | none => exact optLe_none cap
  | some x =>
    cases b with
    | none => exact optLe_none cap
    | some y =>
      intro r hr
      simp only [addOptNatCap_some, Option.some.injEq] at hr
      rw [← hr]
      exact Nat.min_le_left cap (x + y)

private lemma optLe_maxOptNat {cap : ℕ} {a b : Option ℕ} (ha : optLe cap a) (hb : optLe cap b) :
    optLe cap (maxOptNat a b) := by
  cases a with
  | none => simpa [maxOptNat_none_left] using hb
  | some x =>
    cases b with
    | none => simpa [maxOptNat_none_right] using ha
    | some y =>
      intro r hr
      simp only [maxOptNat_some, Option.some.injEq] at hr
      rw [← hr]
      exact max_le (ha x rfl) (hb y rfl)

private lemma length_encOption_le_of_optLe {cap : ℕ} {o : Option ℕ} (h : optLe cap o) :
    (encOption encNat o).length ≤ cap + 2 := by
  cases o with
  | none => simp [encOption_none]
  | some r =>
    rw [encOption_some, List.length_cons]
    have := length_encNat_le_succ r cap (h r rfl)
    omega

/-- Vertex DP table storing `(rev[u, x, true], rev[u, x, false])` for `0 ≤ x ≤ wMax`. -/
abbrev PseudoTable := List (Option ℕ × Option ℕ)

private def encPseudoTable : PseudoTable ↪ List Bool :=
  encList (encPair (encOption encNat) (encOption encNat))

private def encDPMap : List (ℕ × PseudoTable) ↪ List Bool :=
  encList (encPair encNat encPseudoTable)

/-- Look up `(x, b)` in a vertex DP table `tab`. -/
def getTab (tab : PseudoTable) (x : ℕ) (b : Bool) : Option ℕ :=
  let p := tab.getD x (none, none)
  if b then p.1 else p.2

theorem getTab_eq_getD (tab : PseudoTable) (x : ℕ) (b : Bool) :
    getTab tab x b = if b then (tab.getD x (none, none)).1 else (tab.getD x (none, none)).2 := by
  rfl

/-- Effective weight of `c` clamped to `wMax` (in `encUnary`). -/
def effWeightCap (inst : StackelbergVCTreeInstance) (wMax : ℕ) (c : ℕ) : ℕ :=
  if inst.priceable.contains c then 0 else min wMax (weightLookup inst.weights c)

theorem effWeightCap_of_mem {inst : StackelbergVCTreeInstance} {wMax c : ℕ}
    (hc : c ∈ inst.priceable) : effWeightCap inst wMax c = 0 := by
  simp [effWeightCap, hc]

theorem effWeightCap_of_notMem {inst : StackelbergVCTreeInstance} {wMax c : ℕ}
    (hc : c ∉ inst.priceable) :
    effWeightCap inst wMax c = min wMax (weightLookup inst.weights c) := by
  simp [effWeightCap, hc]

/-- Base table of length `wMax + 1` representing `pseudoDPBase`. -/
def pseudoDPBaseTable (wMax : ℕ) : PseudoTable :=
  (List.range (wMax + 1)).map fun x => (pseudoDPBase x true, pseudoDPBase x false)

theorem getTab_pseudoDPBaseTable (wMax : ℕ) {x : ℕ} (hx : x ≤ wMax) (b : Bool) :
    getTab (pseudoDPBaseTable wMax) x b = pseudoDPBase x b := by
  have hlt : x < (pseudoDPBaseTable wMax).length := by simp [pseudoDPBaseTable]; omega
  dsimp only [getTab]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [pseudoDPBaseTable, List.getElem_map, List.getElem_range]
  cases b <;> rfl

/-- Single-entry combination matching `combinePseudoChild edgeRev` with `addOptNatCap cap`. -/
def combineEntryCap (cap : ℕ) (isPu isPc : Bool) (wc : ℕ)
    (accTab cTab : PseudoTable) (x : ℕ) (bu : Bool) : Option ℕ :=
  (List.range (x + 1)).foldl (fun best y =>
    (List.range (wc + 1)).foldl (fun best2 z =>
      let ay := getTab accTab y bu
      let ct := getTab cTab z true
      let cf := getTab cTab z false
      let eT := edgeRev isPu isPc (x - y) (wc - z) bu true
      let eF := edgeRev isPu isPc (x - y) (wc - z) bu false
      let rT := addOptNatCap cap ay (addOptNatCap cap eT ct)
      let rF := addOptNatCap cap ay (addOptNatCap cap eF cf)
      maxOptNat best2 (maxOptNat rT rF)) best) none

theorem combineEntryCap_eq_foldl (cap : ℕ) (isPu isPc : Bool) (wc : ℕ)
    (accTab cTab : PseudoTable) (x : ℕ) (bu : Bool) :
    combineEntryCap cap isPu isPc wc accTab cTab x bu =
      (List.range (x + 1)).foldl (fun best y =>
        (List.range (wc + 1)).foldl (fun best2 z =>
          let ay := getTab accTab y bu
          let ct := getTab cTab z true
          let cf := getTab cTab z false
          let eT := edgeRev isPu isPc (x - y) (wc - z) bu true
          let eF := edgeRev isPu isPc (x - y) (wc - z) bu false
          let rT := addOptNatCap cap ay (addOptNatCap cap eT ct)
          let rF := addOptNatCap cap ay (addOptNatCap cap eF cf)
          maxOptNat best2 (maxOptNat rT rF)) best) none := by rfl

/-- Combine an accumulator table `accTab` with a child table `cTab` over `0 ≤ x ≤ wMax`. -/
def combineTableCap (cap wMax : ℕ) (isPu isPc : Bool) (wc : ℕ)
    (accTab cTab : PseudoTable) : PseudoTable :=
  (List.range (wMax + 1)).map fun x =>
    (combineEntryCap cap isPu isPc wc accTab cTab x true,
     combineEntryCap cap isPu isPc wc accTab cTab x false)

theorem getTab_combineTableCap (cap wMax : ℕ) (isPu isPc : Bool) (wc : ℕ)
    (accTab cTab : PseudoTable) {x : ℕ} (hx : x ≤ wMax) (b : Bool) :
    getTab (combineTableCap cap wMax isPu isPc wc accTab cTab) x b =
      combineEntryCap cap isPu isPc wc accTab cTab x b := by
  have hlt : x < (combineTableCap cap wMax isPu isPc wc accTab cTab).length := by
    simp [combineTableCap]; omega
  dsimp only [getTab]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [combineTableCap, List.getElem_map, List.getElem_range]
  cases b <;> rfl

/-- Look up vertex `v`'s DP table in the association list `dpMap`. -/
def lookupDPTable (dpMap : List (ℕ × PseudoTable)) (v : ℕ) : PseudoTable :=
  ((dpMap.find? fun e => e.1 == v).map Prod.snd).getD []

theorem lookupDPTable_cons_eq (v : ℕ) (tab : PseudoTable) (rest : List (ℕ × PseudoTable)) :
    lookupDPTable ((v, tab) :: rest) v = tab := by
  simp [lookupDPTable]

theorem lookupDPTable_cons_ne {u v : ℕ} (hne : u ≠ v) (tab : PseudoTable)
    (rest : List (ℕ × PseudoTable)) :
    lookupDPTable ((u, tab) :: rest) v = lookupDPTable rest v := by
  simp [lookupDPTable, hne]

/-- Compute vertex `u`'s DP table from the already-computed child tables in `dpMap`. -/
def computeVertexTable (inst : StackelbergVCTreeInstance) (wMax : ℕ) (ord : List ℕ)
    (dpMap : List (ℕ × PseudoTable)) (u : ℕ) : PseudoTable :=
  let cap := dpCap inst wMax
  let isPu := inst.priceable.contains u
  (childrenOf inst.graph ord u).foldl (fun accTab c =>
    combineTableCap cap wMax isPu (inst.priceable.contains c) (effWeightCap inst wMax c)
      accTab (lookupDPTable dpMap c)) (pseudoDPBaseTable wMax)

theorem computeVertexTable_eq_children_foldl (inst : StackelbergVCTreeInstance) (wMax : ℕ)
    (ord : List ℕ) (dpMap : List (ℕ × PseudoTable)) (u : ℕ) :
    computeVertexTable inst wMax ord dpMap u =
      (childrenOf inst.graph ord u).foldl (fun accTab c =>
        combineTableCap (dpCap inst wMax) wMax (inst.priceable.contains u)
          (inst.priceable.contains c) (effWeightCap inst wMax c)
          accTab (lookupDPTable dpMap c)) (pseudoDPBaseTable wMax) := by rfl

/-- Bottom-up DP over `(bfsOrder inst.graph).reverse`, returning `(v, table_v)` for all `v`. -/
def pseudoDPAllTables (inst : StackelbergVCTreeInstance) (wMax : ℕ) :
    List (ℕ × PseudoTable) :=
  let ord := bfsOrder inst.graph
  ord.reverse.foldl (fun dpMap u =>
    (u, computeVertexTable inst wMax ord dpMap u) :: dpMap) []

theorem pseudoDPAllTables_eq_foldl (inst : StackelbergVCTreeInstance) (wMax : ℕ) :
    pseudoDPAllTables inst wMax =
      (bfsOrder inst.graph).reverse.foldl (fun dpMap u =>
        (u, computeVertexTable inst wMax (bfsOrder inst.graph) dpMap u) :: dpMap) [] := by rfl

/-- Root optimal revenue extracted from the bottom-up DP map. -/
def pseudoDPValList (inst : StackelbergVCTreeInstance) (wMax : ℕ) : Option ℕ :=
  let ord := bfsOrder inst.graph
  let r := ord.headD 0
  let dpMap := pseudoDPAllTables inst wMax
  let rTab := lookupDPTable dpMap r
  let wr := effWeightCap inst wMax r
  maxOptNat (getTab rTab wr true) (getTab rTab wr false)

theorem pseudoDPValList_eq_max (inst : StackelbergVCTreeInstance) (wMax : ℕ) :
    pseudoDPValList inst wMax =
      let r := (bfsOrder inst.graph).headD 0
      let rTab := lookupDPTable (pseudoDPAllTables inst wMax) r
      let wr := effWeightCap inst wMax r
      maxOptNat (getTab rTab wr true) (getTab rTab wr false) := by rfl

/-- Padded polynomial-time decider for `StackelbergVCTree` taking `(inst, wMax)` with `wMax` in
unary (`encUnary`). -/
def pseudoDPDecidePadded (p : StackelbergVCTreeInstance × ℕ) : Bool :=
  let inst := p.1
  let wMax := p.2
  if !(isTreeBool inst.graph) then false
  else if hasAdjPriceableBool inst then true
  else
    match pseudoDPValList inst wMax with
    | none => false
    | some r => decide (inst.target ≤ r)

theorem pseudoDPDecidePadded_eq_ite (inst : StackelbergVCTreeInstance) (wMax : ℕ) :
    pseudoDPDecidePadded (inst, wMax) =
      if !(isTreeBool inst.graph) then false
      else if hasAdjPriceableBool inst then true
      else match pseudoDPValList inst wMax with
        | none => false
        | some r => decide (inst.target ≤ r) := by rfl

/-! ### Polynomial-Time Certificates for the Capped List DP -/

private lemma pt_addOptNatCap :
    ComputableInPolyTime (fun p : (ℕ × Option ℕ) × Option ℕ => addOptNatCap p.1.1 p.1.2 p.2)
      (encPair (encPair encNat (encOption encNat)) (encOption encNat)) (encOption encNat) := by
  let encA := encPair (encPair encNat (encOption encNat)) (encOption encNat)
  have hinner : ComputableInPolyTime
      (fun q : ((ℕ × Option ℕ) × Option ℕ) × ℕ =>
        q.1.2.elim none fun y => some (min q.1.1.1 (q.2 + y)))
      (encPair encA encNat) (encOption encNat) :=
    ComputableInPolyTime.optionElimWithInput
      (body := fun (q : ((ℕ × Option ℕ) × Option ℕ) × ℕ) (y : ℕ) => some (min q.1.1.1 (q.2 + y)))
      ((ComputableInPolyTime.snd _ (encOption encNat)).comp (ComputableInPolyTime.fst encA encNat))
      (ComputableInPolyTime.const none)
      ((ComputableInPolyTime.optionSome encNat).comp
        (ComputableInPolyTime.binary_min'
          (((ComputableInPolyTime.fst encNat _).comp (ComputableInPolyTime.fst _ _)).comp
            ((ComputableInPolyTime.fst encA encNat).comp (ComputableInPolyTime.fst _ encNat)))
          (ComputableInPolyTime.binary_add'
            ((ComputableInPolyTime.snd encA encNat).comp (ComputableInPolyTime.fst _ encNat))
            (ComputableInPolyTime.snd _ encNat))))
  exact ComputableInPolyTime.optionElimWithInput
    (body := fun (p : (ℕ × Option ℕ) × Option ℕ) (x : ℕ) =>
      p.2.elim none fun y => some (min p.1.1 (x + y)))
    ((ComputableInPolyTime.snd encNat _).comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.const none)
    hinner

private lemma pt_maxOptNat :
    ComputableInPolyTime (fun p : Option ℕ × Option ℕ => maxOptNat p.1 p.2)
      (encPair (encOption encNat) (encOption encNat)) (encOption encNat) := by
  let encA := encPair (encOption encNat) (encOption encNat)
  have hinner : ComputableInPolyTime
      (fun q : (Option ℕ × Option ℕ) × ℕ =>
        q.1.2.elim (some q.2) fun y => some (max q.2 y))
      (encPair encA encNat) (encOption encNat) :=
    ComputableInPolyTime.optionElimWithInput
      (body := fun (q : (Option ℕ × Option ℕ) × ℕ) (y : ℕ) => some (max q.2 y))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst encA encNat))
      ((ComputableInPolyTime.optionSome encNat).comp (ComputableInPolyTime.snd encA encNat))
      ((ComputableInPolyTime.optionSome encNat).comp
        (ComputableInPolyTime.binary_max'
          ((ComputableInPolyTime.snd encA encNat).comp (ComputableInPolyTime.fst _ encNat))
          (ComputableInPolyTime.snd _ encNat)))
  have h := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : Option ℕ × Option ℕ) (x : ℕ) =>
      p.2.elim (some x) fun y => some (max x y))
    (ComputableInPolyTime.fst _ _)
    (ComputableInPolyTime.snd _ _)
    hinner
  refine h.of_enc_eq fun p => congrArg (encOption encNat) ?_
  cases p.1 <;> cases p.2 <;> rfl

private lemma pt_edgeRev :
    ComputableInPolyTime
      (fun p : ((Bool × Bool) × (ℕ × ℕ)) × (Bool × Bool) =>
        edgeRev p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encBool encBool) (encPair encNat encNat))
        (encPair encBool encBool))
      (encOption encNat) := by
  let encA := encPair (encPair (encPair encBool encBool) (encPair encNat encNat))
    (encPair encBool encBool)
  have hisP1 : ComputableInPolyTime
      (fun p : ((Bool × Bool) × (ℕ × ℕ)) × (Bool × Bool) => p.1.1.1) encA encBool :=
    (ComputableInPolyTime.fst encBool encBool).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hisP2 : ComputableInPolyTime
      (fun p : ((Bool × Bool) × (ℕ × ℕ)) × (Bool × Bool) => p.1.1.2) encA encBool :=
    (ComputableInPolyTime.snd encBool encBool).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hw1 : ComputableInPolyTime
      (fun p : ((Bool × Bool) × (ℕ × ℕ)) × (Bool × Bool) => p.1.2.1) encA encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hw2 : ComputableInPolyTime
      (fun p : ((Bool × Bool) × (ℕ × ℕ)) × (Bool × Bool) => p.1.2.2) encA encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hb1 : ComputableInPolyTime
      (fun p : ((Bool × Bool) × (ℕ × ℕ)) × (Bool × Bool) => p.2.1) encA encBool :=
    (ComputableInPolyTime.fst encBool encBool).comp (ComputableInPolyTime.snd _ _)
  have hb2 : ComputableInPolyTime
      (fun p : ((Bool × Bool) × (ℕ × ℕ)) × (Bool × Bool) => p.2.2) encA encBool :=
    (ComputableInPolyTime.snd encBool encBool).comp (ComputableInPolyTime.snd _ _)
  have hw1z := ComputableInPolyTime.beq hw1 (ComputableInPolyTime.const 0)
  have hw2z := ComputableInPolyTime.beq hw2 (ComputableInPolyTime.const 0)
  have hw1le2 := ComputableInPolyTime.binary_le' hw1 hw2
  have hw2le1 := ComputableInPolyTime.binary_le' hw2 hw1
  have hTT : ComputableInPolyTime
      (fun p : ((Bool × Bool) × (ℕ × ℕ)) × (Bool × Bool) =>
        if p.1.1.1 && p.1.1.2 then none
        else if p.1.1.1 then (if p.1.2.2 == 0 then some 0 else none)
        else if p.1.1.2 then (if p.1.2.1 == 0 then some 0 else none)
        else if p.1.2.1 == 0 && p.1.2.2 == 0 then some 0 else none)
      encA (encOption encNat) :=
    ComputableInPolyTime.ite' (pt_and hisP1 hisP2) (ComputableInPolyTime.const none)
      (ComputableInPolyTime.ite' hisP1
        (ComputableInPolyTime.ite' hw2z (ComputableInPolyTime.const (some 0))
          (ComputableInPolyTime.const none))
        (ComputableInPolyTime.ite' hisP2
          (ComputableInPolyTime.ite' hw1z (ComputableInPolyTime.const (some 0))
            (ComputableInPolyTime.const none))
          (ComputableInPolyTime.ite' (pt_and hw1z hw2z)
            (ComputableInPolyTime.const (some 0)) (ComputableInPolyTime.const none))))
  have hTF : ComputableInPolyTime
      (fun p : ((Bool × Bool) × (ℕ × ℕ)) × (Bool × Bool) =>
        if p.1.1.1 then some p.1.2.2
        else if p.1.1.2 then some 0
        else if decide (p.1.2.1 ≤ p.1.2.2) then some 0 else none)
      encA (encOption encNat) :=
    ComputableInPolyTime.ite' hisP1
      ((ComputableInPolyTime.optionSome encNat).comp hw2)
      (ComputableInPolyTime.ite' hisP2 (ComputableInPolyTime.const (some 0))
        (ComputableInPolyTime.ite' hw1le2 (ComputableInPolyTime.const (some 0))
          (ComputableInPolyTime.const none)))
  have hFT : ComputableInPolyTime
      (fun p : ((Bool × Bool) × (ℕ × ℕ)) × (Bool × Bool) =>
        if p.1.1.1 then some 0
        else if p.1.1.2 then some p.1.2.1
        else if decide (p.1.2.2 ≤ p.1.2.1) then some 0 else none)
      encA (encOption encNat) :=
    ComputableInPolyTime.ite' hisP1 (ComputableInPolyTime.const (some 0))
      (ComputableInPolyTime.ite' hisP2
        ((ComputableInPolyTime.optionSome encNat).comp hw1)
        (ComputableInPolyTime.ite' hw2le1 (ComputableInPolyTime.const (some 0))
          (ComputableInPolyTime.const none)))
  have h := ComputableInPolyTime.ite' hb1
    (ComputableInPolyTime.ite' hb2 hTT hTF)
    (ComputableInPolyTime.ite' hb2 hFT (ComputableInPolyTime.const none))
  refine h.of_enc_eq fun p => congrArg (encOption encNat) ?_
  rcases p with ⟨⟨⟨isP1, isP2⟩, ⟨w1, w2⟩⟩, ⟨b1, b2⟩⟩
  cases b1 <;> cases b2 <;>
    simp [edgeRev_false_false, edgeRev_false_true, edgeRev_true_false, edgeRev_true_true]

private lemma pt_getTab :
    ComputableInPolyTime (fun p : (PseudoTable × ℕ) × Bool => getTab p.1.1 p.1.2 p.2)
      (encPair (encPair encPseudoTable encUnary) encBool) (encOption encNat) := by
  let encA := encPair (encPair encPseudoTable encUnary) encBool
  have hpair : ComputableInPolyTime
      (fun p : (PseudoTable × ℕ) × Bool => p.1.1.getD p.1.2 (none, none))
      encA (encPair (encOption encNat) (encOption encNat)) :=
    ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.fst encPseudoTable encUnary).comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.snd encPseudoTable encUnary).comp (ComputableInPolyTime.fst _ _))
      (none, none)
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.snd _ encBool)
    ((ComputableInPolyTime.fst _ _).comp hpair)
    ((ComputableInPolyTime.snd _ _).comp hpair)

private lemma pt_dpCap :
    ComputableInPolyTime (fun p : StackelbergVCTreeInstance × ℕ => dpCap p.1 p.2)
      (encPair encStackelbergVCTreeInstance encUnary) encUnary := by
  have hG : ComputableInPolyTime (fun p : StackelbergVCTreeInstance × ℕ => p.1.graph)
      (encPair encStackelbergVCTreeInstance encUnary) encGraph :=
    encStackelbergVCTreeInstance_graph_polyTime (ComputableInPolyTime.fst _ _)
  have hlen : ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ => p.1.graph.distinctVertices.length)
      (encPair encStackelbergVCTreeInstance encUnary) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp hG)
  exact ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_succ.comp hlen)
    (ComputableInPolyTime.unary_succ.comp (ComputableInPolyTime.snd _ _))

private lemma pt_effWeightCap :
    ComputableInPolyTime
      (fun p : (StackelbergVCTreeInstance × ℕ) × ℕ => effWeightCap p.1.1 p.1.2 p.2)
      (encPair (encPair encStackelbergVCTreeInstance encUnary) encNat) encUnary := by
  let encA := encPair (encPair encStackelbergVCTreeInstance encUnary) encNat
  have hinst : ComputableInPolyTime (fun p : (StackelbergVCTreeInstance × ℕ) × ℕ => p.1.1)
      encA encStackelbergVCTreeInstance :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hwMax : ComputableInPolyTime (fun p : (StackelbergVCTreeInstance × ℕ) × ℕ => p.1.2)
      encA encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hc : ComputableInPolyTime (fun p : (StackelbergVCTreeInstance × ℕ) × ℕ => p.2)
      encA encNat :=
    ComputableInPolyTime.snd _ _
  have hisP : ComputableInPolyTime
      (fun p : (StackelbergVCTreeInstance × ℕ) × ℕ => p.1.1.priceable.contains p.2) encA encBool :=
    ComputableInPolyTime.contains (encStackelbergVCTreeInstance_priceable_polyTime hinst) hc
  have hwl : ComputableInPolyTime
      (fun p : (StackelbergVCTreeInstance × ℕ) × ℕ => weightLookup p.1.1.weights p.2) encA encNat :=
    computableInPolyTime_weightLookup.comp
      ((encStackelbergVCTreeInstance_weights_polyTime hinst).prod hc)
  exact ComputableInPolyTime.ite' hisP
    (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.binary_min_unary' hwMax hwl)

private lemma pt_pseudoDPBaseTable :
    ComputableInPolyTime pseudoDPBaseTable encUnary encPseudoTable := by
  have hstep : ComputableInPolyTime
      (fun q : Bool × ℕ => (pseudoDPBase q.2 true, pseudoDPBase q.2 false))
      (encPair encBool encUnary) (encPair (encOption encNat) (encOption encNat)) := by
    have hzx := ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd encBool encUnary)
      (ComputableInPolyTime.const 0)
    have hT : ComputableInPolyTime (fun q : Bool × ℕ => pseudoDPBase q.2 true)
        (encPair encBool encUnary) (encOption encNat) :=
      (ComputableInPolyTime.ite' (pt_not hzx) (ComputableInPolyTime.const none)
        (ComputableInPolyTime.const (some 0))).of_enc_eq fun q => congrArg (encOption encNat) <| by
          by_cases h0 : q.2 = 0
          · simp [h0, pseudoDPBase_true_zero]
          · simp [pseudoDPBase_true_of_ne_zero h0, h0]
    have hF : ComputableInPolyTime (fun q : Bool × ℕ => pseudoDPBase q.2 false)
        (encPair encBool encUnary) (encOption encNat) :=
      (ComputableInPolyTime.const (some 0)).of_enc_eq fun _ => rfl
    exact hT.prod hF
  exact ComputableInPolyTime.mapWith hstep (ComputableInPolyTime.const false)
    (ComputableInPolyTime.unary_range' ComputableInPolyTime.unary_succ)

private lemma pt_combineEntryCap :
    ComputableInPolyTime
      (fun p : ((((ℕ × Bool) × Bool) × ℕ) × (PseudoTable × PseudoTable)) × (ℕ × Bool) =>
        combineEntryCap p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair
        (encPair (encPair (encPair (encPair encUnary encBool) encBool) encUnary)
          (encPair encPseudoTable encPseudoTable))
        (encPair encUnary encBool))
      (encOption encNat) := by
  let encCfg := encPair (encPair (encPair (encPair encUnary encBool) encBool) encUnary)
    (encPair encPseudoTable encPseudoTable)
  let encOuter := encPair encCfg (encPair encUnary encBool)
  let encInnerPar := encPair encOuter encUnary
  have hinnerStep : ComputableInPolyTime
      (fun q : (((((((ℕ × Bool) × Bool) × ℕ) × (PseudoTable × PseudoTable)) × (ℕ × Bool)) × ℕ) ×
          Option ℕ) × ℕ =>
        let cfg := q.1.1.1.1
        let x := q.1.1.1.2.1
        let bu := q.1.1.1.2.2
        let y := q.1.1.2
        let best2 := q.1.2
        let z := q.2
        let ay := getTab cfg.2.1 y bu
        let ct := getTab cfg.2.2 z true
        let cf := getTab cfg.2.2 z false
        let eT := edgeRev cfg.1.1.1.2 cfg.1.1.2 (x - y) (cfg.1.2 - z) bu true
        let eF := edgeRev cfg.1.1.1.2 cfg.1.1.2 (x - y) (cfg.1.2 - z) bu false
        let rT := addOptNatCap cfg.1.1.1.1 ay (addOptNatCap cfg.1.1.1.1 eT ct)
        let rF := addOptNatCap cfg.1.1.1.1 ay (addOptNatCap cfg.1.1.1.1 eF cf)
        maxOptNat best2 (maxOptNat rT rF))
      (encPair (encPair encInnerPar (encOption encNat)) encUnary) (encOption encNat) := by
    let encQ := encPair (encPair encInnerPar (encOption encNat)) encUnary
    have hpar : ComputableInPolyTime (fun q : _ => q.1.1) encQ encInnerPar :=
      (ComputableInPolyTime.fst encInnerPar (encOption encNat)).comp
        (ComputableInPolyTime.fst _ encUnary)
    have hbest2 : ComputableInPolyTime (fun q : _ => q.1.2) encQ (encOption encNat) :=
      (ComputableInPolyTime.snd encInnerPar (encOption encNat)).comp
        (ComputableInPolyTime.fst _ encUnary)
    have hz : ComputableInPolyTime (fun q : _ => q.2) encQ encUnary :=
      ComputableInPolyTime.snd _ encUnary
    have houter : ComputableInPolyTime (fun q : _ => q.1.1.1) encQ encOuter :=
      (ComputableInPolyTime.fst encOuter encUnary).comp hpar
    have hy : ComputableInPolyTime (fun q : _ => q.1.1.2) encQ encUnary :=
      (ComputableInPolyTime.snd encOuter encUnary).comp hpar
    have hcfg : ComputableInPolyTime (fun q : _ => q.1.1.1.1) encQ encCfg :=
      (ComputableInPolyTime.fst encCfg _).comp houter
    have hx : ComputableInPolyTime (fun q : _ => q.1.1.1.2.1) encQ encUnary :=
      (ComputableInPolyTime.fst encUnary encBool).comp
        ((ComputableInPolyTime.snd encCfg _).comp houter)
    have hbu : ComputableInPolyTime (fun q : _ => q.1.1.1.2.2) encQ encBool :=
      (ComputableInPolyTime.snd encUnary encBool).comp
        ((ComputableInPolyTime.snd encCfg _).comp houter)
    have hcapU : ComputableInPolyTime (fun q : _ => q.1.1.1.1.1.1.1.1) encQ encUnary :=
      (ComputableInPolyTime.fst encUnary encBool).comp
        ((ComputableInPolyTime.fst _ encBool).comp
          ((ComputableInPolyTime.fst _ encUnary).comp ((ComputableInPolyTime.fst _ _).comp hcfg)))
    have hcapB : ComputableInPolyTime (fun q : _ => q.1.1.1.1.1.1.1.1) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp hcapU
    have hisPu : ComputableInPolyTime (fun q : _ => q.1.1.1.1.1.1.1.2) encQ encBool :=
      (ComputableInPolyTime.snd encUnary encBool).comp
        ((ComputableInPolyTime.fst _ encBool).comp
          ((ComputableInPolyTime.fst _ encUnary).comp ((ComputableInPolyTime.fst _ _).comp hcfg)))
    have hisPc : ComputableInPolyTime (fun q : _ => q.1.1.1.1.1.1.2) encQ encBool :=
      (ComputableInPolyTime.snd _ encBool).comp
        ((ComputableInPolyTime.fst _ encUnary).comp ((ComputableInPolyTime.fst _ _).comp hcfg))
    have hwc : ComputableInPolyTime (fun q : _ => q.1.1.1.1.1.2) encQ encUnary :=
      (ComputableInPolyTime.snd _ encUnary).comp ((ComputableInPolyTime.fst _ _).comp hcfg)
    have haccTab : ComputableInPolyTime (fun q : _ => q.1.1.1.1.2.1) encQ encPseudoTable :=
      (ComputableInPolyTime.fst encPseudoTable encPseudoTable).comp
        ((ComputableInPolyTime.snd _ _).comp hcfg)
    have hcTab : ComputableInPolyTime (fun q : _ => q.1.1.1.1.2.2) encQ encPseudoTable :=
      (ComputableInPolyTime.snd encPseudoTable encPseudoTable).comp
        ((ComputableInPolyTime.snd _ _).comp hcfg)
    have hay := pt_getTab.comp ((haccTab.prod hy).prod hbu)
    have hct := pt_getTab.comp ((hcTab.prod hz).prod (ComputableInPolyTime.const true))
    have hcf := pt_getTab.comp ((hcTab.prod hz).prod (ComputableInPolyTime.const false))
    have hw1 := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_sub' hx hy)
    have hw2 := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_sub' hwc hz)
    have heT := pt_edgeRev.comp
      (((hisPu.prod hisPc).prod (hw1.prod hw2)).prod (hbu.prod (ComputableInPolyTime.const true)))
    have heF := pt_edgeRev.comp
      (((hisPu.prod hisPc).prod (hw1.prod hw2)).prod (hbu.prod (ComputableInPolyTime.const false)))
    have hrT := pt_addOptNatCap.comp
      ((hcapB.prod hay).prod (pt_addOptNatCap.comp ((hcapB.prod heT).prod hct)))
    have hrF := pt_addOptNatCap.comp
      ((hcapB.prod hay).prod (pt_addOptNatCap.comp ((hcapB.prod heF).prod hcf)))
    exact pt_maxOptNat.comp (hbest2.prod (pt_maxOptNat.comp (hrT.prod hrF)))
  have houterStep : ComputableInPolyTime
      (fun r : ((((((ℕ × Bool) × Bool) × ℕ) × (PseudoTable × PseudoTable)) × (ℕ × Bool)) ×
          Option ℕ) × ℕ =>
        let p := r.1.1
        let best := r.1.2
        let y := r.2
        (List.range (p.1.1.2 + 1)).foldl (fun best2 z =>
          let ay := getTab p.1.2.1 y p.2.2
          let ct := getTab p.1.2.2 z true
          let cf := getTab p.1.2.2 z false
          let eT := edgeRev p.1.1.1.1.2 p.1.1.1.2 (p.2.1 - y) (p.1.1.2 - z) p.2.2 true
          let eF := edgeRev p.1.1.1.1.2 p.1.1.1.2 (p.2.1 - y) (p.1.1.2 - z) p.2.2 false
          let rT := addOptNatCap p.1.1.1.1.1 ay (addOptNatCap p.1.1.1.1.1 eT ct)
          let rF := addOptNatCap p.1.1.1.1.1 ay (addOptNatCap p.1.1.1.1.1 eF cf)
          maxOptNat best2 (maxOptNat rT rF)) best)
      (encPair (encPair encOuter (encOption encNat)) encUnary) (encOption encNat) := by
    let encR := encPair (encPair encOuter (encOption encNat)) encUnary
    have hparR : ComputableInPolyTime (fun r : _ => (r.1.1, r.2)) encR encInnerPar :=
      ((ComputableInPolyTime.fst encOuter (encOption encNat)).comp
        (ComputableInPolyTime.fst _ encUnary)).prod (ComputableInPolyTime.snd _ encUnary)
    have hlistR : ComputableInPolyTime (fun r : _ => List.range (r.1.1.1.1.2 + 1)) encR
        (encList encUnary) :=
      ComputableInPolyTime.unary_range'
        (ComputableInPolyTime.unary_succ.comp
          ((ComputableInPolyTime.snd _ encUnary).comp
            ((ComputableInPolyTime.fst _ _).comp
              ((ComputableInPolyTime.fst encCfg _).comp
                ((ComputableInPolyTime.fst encOuter _).comp (ComputableInPolyTime.fst _ _))))))
    have hinitR : ComputableInPolyTime (fun r : _ => r.1.2) encR (encOption encNat) :=
      (ComputableInPolyTime.snd encOuter (encOption encNat)).comp
        (ComputableInPolyTime.fst _ encUnary)
    have hboundR : PolyBounded (fun r => (encR r).length) (fun r => (encR r).length + 2) :=
      PolyBounded.self.add (PolyBounded.const 2)
    have hfoldIn := ComputableInPolyTime.foldlWith_spec
      (par := fun r : ((((((ℕ × Bool) × Bool) × ℕ) × (PseudoTable × PseudoTable)) × (ℕ × Bool)) ×
          Option ℕ) × ℕ => (r.1.1, r.2))
      (list := fun r => List.range (r.1.1.1.1.2 + 1))
      (init := fun r => r.1.2)
      (step := fun par best2 z =>
        let cfg := par.1.1
        let x := par.1.2.1
        let bu := par.1.2.2
        let y := par.2
        let ay := getTab cfg.2.1 y bu
        let ct := getTab cfg.2.2 z true
        let cf := getTab cfg.2.2 z false
        let eT := edgeRev cfg.1.1.1.2 cfg.1.1.2 (x - y) (cfg.1.2 - z) bu true
        let eF := edgeRev cfg.1.1.1.2 cfg.1.1.2 (x - y) (cfg.1.2 - z) bu false
        let rT := addOptNatCap cfg.1.1.1.1 ay (addOptNatCap cfg.1.1.1.1 eT ct)
        let rF := addOptNatCap cfg.1.1.1.1 ay (addOptNatCap cfg.1.1.1.1 eF cf)
        maxOptNat best2 (maxOptNat rT rF))
      hparR hlistR hinitR hinnerStep
      (invariant := fun r _ best2 =>
        (encOption encNat best2).length ≤ (encR r).length + 2)
      (fun r => by
        have h1 : (encOption encNat r.1.2).length ≤
            (encPair encOuter (encOption encNat) r.1).length :=
          length_le_encPair_right encOuter (encOption encNat) r.1
        have h2 : (encPair encOuter (encOption encNat) r.1).length ≤ (encR r).length :=
          length_le_encPair_left _ encUnary r
        omega)
      (fun r _ best2 z _ hinv => by
        set cap := r.1.1.1.1.1.1.1
        have hcapLen : cap ≤ (encR r).length := by
          have h1 : cap = (encUnary cap).length := by simp [encUnary_apply]
          rw [h1]
          exact (((((((length_le_encPair_left encUnary encBool _).trans
            (length_le_encPair_left _ encBool _)).trans
            (length_le_encPair_left _ encUnary _)).trans
            (length_le_encPair_left _ _ _)).trans
            (length_le_encPair_left encCfg _ _)).trans
            (length_le_encPair_left encOuter _ _)).trans
            (length_le_encPair_left _ encUnary r))
        set M := maxOptNat
            (addOptNatCap cap (getTab r.1.1.1.2.1 r.2 r.1.1.2.2)
              (addOptNatCap cap
                (edgeRev r.1.1.1.1.1.1.2 r.1.1.1.1.1.2 (r.1.1.2.1 - r.2) (r.1.1.1.1.2 - z)
                  r.1.1.2.2 true)
                (getTab r.1.1.1.2.2 z true)))
            (addOptNatCap cap (getTab r.1.1.1.2.1 r.2 r.1.1.2.2)
              (addOptNatCap cap
                (edgeRev r.1.1.1.1.1.1.2 r.1.1.1.1.1.2 (r.1.1.2.1 - r.2) (r.1.1.1.1.2 - z)
                  r.1.1.2.2 false)
                (getTab r.1.1.1.2.2 z false)))
        have hmaxOpt : optLe cap M :=
          optLe_maxOptNat (optLe_addOptNatCap cap _ _) (optLe_addOptNatCap cap _ _)
        have hlenM : (encOption encNat M).length ≤ cap + 2 := length_encOption_le_of_optLe hmaxOpt
        change (encOption encNat (maxOptNat best2 M)).length ≤ (encR r).length + 2
        cases best2 with
        | none =>
          simp only [maxOptNat_none_left]
          omega
        | some b =>
          cases hM : M with
          | none => simpa [maxOptNat_none_right] using hinv
          | some m =>
            simp only [maxOptNat_some, encOption_some, List.length_cons]
            rcases le_total b m with hbm | hbm
            · rw [max_eq_right hbm]
              have hml : m ≤ cap := hmaxOpt m hM
              have := length_encNat_le_succ m cap hml
              omega
            · rw [max_eq_left hbm]
              simpa [encOption_some, List.length_cons] using hinv)
      hboundR
      (fun _ _ _ _ hinv => hinv)
    exact hfoldIn.1
  have hlistO : ComputableInPolyTime
      (fun p : ((((ℕ × Bool) × Bool) × ℕ) × (PseudoTable × PseudoTable)) × (ℕ × Bool) =>
        List.range (p.2.1 + 1))
      encOuter (encList encUnary) :=
    ComputableInPolyTime.unary_range'
      (ComputableInPolyTime.unary_succ.comp
        ((ComputableInPolyTime.fst encUnary encBool).comp (ComputableInPolyTime.snd encCfg _)))
  have hboundO : PolyBounded (fun p => (encOuter p).length) (fun p => (encOuter p).length + 2) :=
    PolyBounded.self.add (PolyBounded.const 2)
  have hfoldOut := ComputableInPolyTime.foldlWith_spec
    (par := id)
    (list := fun p => List.range (p.2.1 + 1))
    (init := fun _ => (none : Option ℕ))
    (step := fun p best y =>
      (List.range (p.1.1.2 + 1)).foldl (fun best2 z =>
        let ay := getTab p.1.2.1 y p.2.2
        let ct := getTab p.1.2.2 z true
        let cf := getTab p.1.2.2 z false
        let eT := edgeRev p.1.1.1.1.2 p.1.1.1.2 (p.2.1 - y) (p.1.1.2 - z) p.2.2 true
        let eF := edgeRev p.1.1.1.1.2 p.1.1.1.2 (p.2.1 - y) (p.1.1.2 - z) p.2.2 false
        let rT := addOptNatCap p.1.1.1.1.1 ay (addOptNatCap p.1.1.1.1.1 eT ct)
        let rF := addOptNatCap p.1.1.1.1.1 ay (addOptNatCap p.1.1.1.1.1 eF cf)
        maxOptNat best2 (maxOptNat rT rF)) best)
    (ComputableInPolyTime.id' (encIn := encOuter)) hlistO
    (ComputableInPolyTime.const none) houterStep
    (invariant := fun p _ best => optLe p.1.1.1.1.1 best)
    (fun p => optLe_none p.1.1.1.1.1)
    (fun p _ best y _ hinv => by
      have hfoldLe : ∀ (l : List ℕ) (acc : Option ℕ), optLe p.1.1.1.1.1 acc →
          optLe p.1.1.1.1.1 (l.foldl (fun best2 z =>
            let ay := getTab p.1.2.1 y p.2.2
            let ct := getTab p.1.2.2 z true
            let cf := getTab p.1.2.2 z false
            let eT := edgeRev p.1.1.1.1.2 p.1.1.1.2 (p.2.1 - y) (p.1.1.2 - z) p.2.2 true
            let eF := edgeRev p.1.1.1.1.2 p.1.1.1.2 (p.2.1 - y) (p.1.1.2 - z) p.2.2 false
            let rT := addOptNatCap p.1.1.1.1.1 ay (addOptNatCap p.1.1.1.1.1 eT ct)
            let rF := addOptNatCap p.1.1.1.1.1 ay (addOptNatCap p.1.1.1.1.1 eF cf)
            maxOptNat best2 (maxOptNat rT rF)) acc) := by
        intro l
        induction l with
        | nil => intro acc h; exact h
        | cons z rest ih =>
          intro acc h
          exact ih _ (optLe_maxOptNat h
            (optLe_maxOptNat (optLe_addOptNatCap _ _ _) (optLe_addOptNatCap _ _ _)))
      exact hfoldLe _ best hinv)
    hboundO
    (fun p _ best _ hinv => by
      have hcapLen : p.1.1.1.1.1 ≤ (encOuter p).length := by
        have h1 : p.1.1.1.1.1 = (encUnary p.1.1.1.1.1).length := by simp [encUnary_apply]
        rw [h1]
        exact (((((length_le_encPair_left encUnary encBool _).trans
          (length_le_encPair_left _ encBool _)).trans
          (length_le_encPair_left _ encUnary _)).trans
          (length_le_encPair_left _ _ _)).trans
          (length_le_encPair_left encCfg _ p))
      have := length_encOption_le_of_optLe hinv
      omega)
  exact hfoldOut.1

private lemma optLe_combineEntryCap (cap : ℕ) (isPu isPc : Bool) (wc : ℕ)
    (accTab cTab : PseudoTable) (x : ℕ) (bu : Bool) :
    optLe cap (combineEntryCap cap isPu isPc wc accTab cTab x bu) := by
  dsimp only [combineEntryCap]
  have h1 : ∀ (l : List ℕ) (acc : Option ℕ), optLe cap acc →
      optLe cap (l.foldl (fun best y =>
        (List.range (wc + 1)).foldl (fun best2 z =>
          let ay := getTab accTab y bu
          let ct := getTab cTab z true
          let cf := getTab cTab z false
          let eT := edgeRev isPu isPc (x - y) (wc - z) bu true
          let eF := edgeRev isPu isPc (x - y) (wc - z) bu false
          let rT := addOptNatCap cap ay (addOptNatCap cap eT ct)
          let rF := addOptNatCap cap ay (addOptNatCap cap eF cf)
          maxOptNat best2 (maxOptNat rT rF)) best) acc) := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons y rest ih =>
      intro acc h
      apply ih
      have h2 : ∀ (m : List ℕ) (acc2 : Option ℕ), optLe cap acc2 →
          optLe cap (m.foldl (fun best2 z =>
            let ay := getTab accTab y bu
            let ct := getTab cTab z true
            let cf := getTab cTab z false
            let eT := edgeRev isPu isPc (x - y) (wc - z) bu true
            let eF := edgeRev isPu isPc (x - y) (wc - z) bu false
            let rT := addOptNatCap cap ay (addOptNatCap cap eT ct)
            let rF := addOptNatCap cap ay (addOptNatCap cap eF cf)
            maxOptNat best2 (maxOptNat rT rF)) acc2) := by
        intro m
        induction m with
        | nil => intro acc2 h2; exact h2
        | cons z rest2 ih2 =>
          intro acc2 h2
          exact ih2 _ (optLe_maxOptNat h2
            (optLe_maxOptNat (optLe_addOptNatCap _ _ _) (optLe_addOptNatCap _ _ _)))
      exact h2 _ acc h
  exact h1 _ none (optLe_none cap)

private lemma length_encPseudoTable_le {cap wMax : ℕ} {tab : PseudoTable}
    (hlen : tab.length ≤ wMax + 1) (hcap : ∀ p ∈ tab, optLe cap p.1 ∧ optLe cap p.2) :
    (encPseudoTable tab).length ≤ (wMax + 1) * (6 * cap + 15) := by
  have helem : ∀ p ∈ tab,
      (encPair (encOption encNat) (encOption encNat) p).length ≤ 3 * cap + 7 := by
    intro p hp
    rw [length_encPair]
    have h1 := length_encOption_le_of_optLe (hcap p hp).1
    have h2 := length_encOption_le_of_optLe (hcap p hp).2
    omega
  have hL := length_encList_le (encPair (encOption encNat) (encOption encNat)) tab helem
  have hmul : tab.length * (2 * (3 * cap + 7) + 1) ≤ (wMax + 1) * (6 * cap + 15) :=
    Nat.mul_le_mul hlen (by omega)
  exact hL.trans hmul

private lemma pt_combineTableCap :
    ComputableInPolyTime
      (fun p : ((((ℕ × Bool) × Bool) × ℕ) × (PseudoTable × PseudoTable)) × ℕ =>
        combineTableCap p.1.1.1.1.1 p.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2)
      (encPair
        (encPair (encPair (encPair (encPair encUnary encBool) encBool) encUnary)
          (encPair encPseudoTable encPseudoTable))
        encUnary)
      encPseudoTable := by
  let encCfg := encPair (encPair (encPair (encPair encUnary encBool) encBool) encUnary)
    (encPair encPseudoTable encPseudoTable)
  let encIn := encPair encCfg encUnary
  have hrange : ComputableInPolyTime
      (fun p : ((((ℕ × Bool) × Bool) × ℕ) × (PseudoTable × PseudoTable)) × ℕ =>
        List.range (p.2 + 1)) encIn (encList encUnary) :=
    ComputableInPolyTime.unary_range'
      (ComputableInPolyTime.unary_succ.comp (ComputableInPolyTime.snd encCfg encUnary))
  have hbody : ComputableInPolyTime
      (fun q : ((((ℕ × Bool) × Bool) × ℕ) × (PseudoTable × PseudoTable)) × ℕ =>
        (combineEntryCap q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2 q.2 true,
         combineEntryCap q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2 q.2 false))
      (encPair encCfg encUnary) (encPair (encOption encNat) (encOption encNat)) :=
    (pt_combineEntryCap.comp
      ((ComputableInPolyTime.fst encCfg encUnary).prod
        ((ComputableInPolyTime.snd encCfg encUnary).prod (ComputableInPolyTime.const true)))).prod
    (pt_combineEntryCap.comp
      ((ComputableInPolyTime.fst encCfg encUnary).prod
        ((ComputableInPolyTime.snd encCfg encUnary).prod (ComputableInPolyTime.const false))))
  have hm := ComputableInPolyTime.mapWith hbody (ComputableInPolyTime.fst encCfg encUnary) hrange
  exact hm.of_enc_eq fun _ => rfl

private lemma pt_lookupDPTable :
    ComputableInPolyTime (fun p : List (ℕ × PseudoTable) × ℕ => lookupDPTable p.1 p.2)
      (encPair encDPMap encNat) encPseudoTable := by
  let encIn := encPair encDPMap encNat
  have hfind : ComputableInPolyTime
      (fun p : List (ℕ × PseudoTable) × ℕ => p.1.find? (fun e => e.1 == p.2))
      encIn (encOption (encPair encNat encPseudoTable)) :=
    ComputableInPolyTime.findWithInput
      (test := fun (p : List (ℕ × PseudoTable) × ℕ) (e : ℕ × PseudoTable) => e.1 == p.2)
      (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.beq
        ((ComputableInPolyTime.fst encNat encPseudoTable).comp (ComputableInPolyTime.snd encIn _))
        ((ComputableInPolyTime.snd encDPMap encNat).comp (ComputableInPolyTime.fst encIn _)))
  have hmap : ComputableInPolyTime
      (fun p : List (ℕ × PseudoTable) × ℕ => (p.1.find? (fun e => e.1 == p.2)).map Prod.snd)
      encIn (encOption encPseudoTable) :=
    ComputableInPolyTime.optionMapWithInput hfind
      ((ComputableInPolyTime.snd encNat encPseudoTable).comp (ComputableInPolyTime.snd encIn _))
  exact ComputableInPolyTime.optionGetDWithInput hmap (ComputableInPolyTime.const [])

private def encVertexIn :
    ((((StackelbergVCTreeInstance × ℕ) × List ℕ) × List (ℕ × PseudoTable)) × ℕ) ↪ List Bool :=
  encPair (encPair (encPair (encPair encStackelbergVCTreeInstance encUnary) (encList encNat))
    encDPMap) encNat

private def encVertexPar :
    (((StackelbergVCTreeInstance × ℕ) × Bool) × List (ℕ × PseudoTable)) ↪ List Bool :=
  encPair (encPair (encPair encStackelbergVCTreeInstance encUnary) encBool) encDPMap

private def computeVertexStep
    (par : ((StackelbergVCTreeInstance × ℕ) × Bool) × List (ℕ × PseudoTable))
    (accTab : PseudoTable) (c : ℕ) : PseudoTable :=
  combineTableCap (dpCap par.1.1.1 par.1.1.2) par.1.1.2 par.1.2
    (par.1.1.1.priceable.contains c) (effWeightCap par.1.1.1 par.1.1.2 c)
    accTab (lookupDPTable par.2 c)

private lemma pt_computeVertexStep :
    ComputableInPolyTime
      (fun q : ((((StackelbergVCTreeInstance × ℕ) × Bool) × List (ℕ × PseudoTable)) ×
          PseudoTable) × ℕ =>
        computeVertexStep q.1.1 q.1.2 q.2)
      (encPair (encPair encVertexPar encPseudoTable) encNat)
      encPseudoTable := by
  let encInstW := encPair encStackelbergVCTreeInstance encUnary
  let encQ := encPair (encPair encVertexPar encPseudoTable) encNat
  have hpQ : ComputableInPolyTime (fun q : _ => q.1.1) encQ encVertexPar :=
    (ComputableInPolyTime.fst encVertexPar encPseudoTable).comp (ComputableInPolyTime.fst _ encNat)
  have haccQ : ComputableInPolyTime (fun q : _ => q.1.2) encQ encPseudoTable :=
    (ComputableInPolyTime.snd encVertexPar encPseudoTable).comp (ComputableInPolyTime.fst _ encNat)
  have hcQ : ComputableInPolyTime (fun q : _ => q.2) encQ encNat :=
    ComputableInPolyTime.snd _ encNat
  have hiwQ : ComputableInPolyTime (fun q : _ => q.1.1.1.1) encQ encInstW :=
    (ComputableInPolyTime.fst encInstW encBool).comp
      ((ComputableInPolyTime.fst (encPair encInstW encBool) encDPMap).comp hpQ)
  have hisPuQ : ComputableInPolyTime (fun q : _ => q.1.1.1.2) encQ encBool :=
    (ComputableInPolyTime.snd encInstW encBool).comp
      ((ComputableInPolyTime.fst (encPair encInstW encBool) encDPMap).comp hpQ)
  have hdpQ : ComputableInPolyTime (fun q : _ => q.1.1.2) encQ encDPMap :=
    (ComputableInPolyTime.snd (encPair encInstW encBool) encDPMap).comp hpQ
  have hcapQ := pt_dpCap.comp hiwQ
  have hwMaxQ := (ComputableInPolyTime.snd encStackelbergVCTreeInstance encUnary).comp hiwQ
  have hinstQ := (ComputableInPolyTime.fst encStackelbergVCTreeInstance encUnary).comp hiwQ
  have hisPcQ := ComputableInPolyTime.contains
    (encStackelbergVCTreeInstance_priceable_polyTime hinstQ) hcQ
  have hwcQ := pt_effWeightCap.comp (hiwQ.prod hcQ)
  have hcTabQ := pt_lookupDPTable.comp (hdpQ.prod hcQ)
  have hcomp := pt_combineTableCap.comp
    ((((((hcapQ.prod hisPuQ).prod hisPcQ).prod hwcQ).prod (haccQ.prod hcTabQ))).prod hwMaxQ)
  exact hcomp.of_enc_eq fun _ => congrArg encPseudoTable rfl

private lemma computeVertexTable_eq_foldl
    (p : (((StackelbergVCTreeInstance × ℕ) × List ℕ) × List (ℕ × PseudoTable)) × ℕ) :
    (childrenOf p.1.1.1.1.graph p.1.1.2 p.2).foldl
      (computeVertexStep ((p.1.1.1, p.1.1.1.1.priceable.contains p.2), p.1.2))
      (pseudoDPBaseTable p.1.1.1.2) =
    computeVertexTable p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 := by
  rfl

private lemma pseudoDPBaseTable_inv (cap wMax : ℕ) :
    (pseudoDPBaseTable wMax).length ≤ wMax + 1 ∧
      ∀ q ∈ pseudoDPBaseTable wMax, optLe cap q.1 ∧ optLe cap q.2 := by
  refine ⟨by simp [pseudoDPBaseTable], fun q hq => ?_⟩
  simp only [pseudoDPBaseTable, List.mem_map, List.mem_range] at hq
  obtain ⟨x, _, rfl⟩ := hq
  constructor
  · intro r hr
    by_cases hx : x = 0
    · subst hx
      rw [pseudoDPBase_true_zero, Option.some.injEq] at hr
      rw [← hr]; exact Nat.zero_le _
    · rw [pseudoDPBase_true_of_ne_zero hx] at hr
      cases hr
  · intro r hr
    rw [pseudoDPBase_false, Option.some.injEq] at hr
    rw [← hr]; exact Nat.zero_le _

private lemma computeVertexStep_inv
    (par : ((StackelbergVCTreeInstance × ℕ) × Bool) × List (ℕ × PseudoTable))
    (accTab : PseudoTable) (c : ℕ) :
    (computeVertexStep par accTab c).length ≤ par.1.1.2 + 1 ∧
      ∀ q ∈ computeVertexStep par accTab c,
        optLe (dpCap par.1.1.1 par.1.1.2) q.1 ∧ optLe (dpCap par.1.1.1 par.1.1.2) q.2 := by
  refine ⟨by simp [computeVertexStep, combineTableCap], fun q hq => ?_⟩
  simp only [computeVertexStep, combineTableCap, List.mem_map, List.mem_range] at hq
  obtain ⟨x, _, rfl⟩ := hq
  exact ⟨optLe_combineEntryCap _ _ _ _ _ _ _ _, optLe_combineEntryCap _ _ _ _ _ _ _ _⟩

private lemma pt_vertex_instW :
    ComputableInPolyTime
      (fun p : (((StackelbergVCTreeInstance × ℕ) × List ℕ) × List (ℕ × PseudoTable)) × ℕ =>
        p.1.1.1)
      encVertexIn (encPair encStackelbergVCTreeInstance encUnary) :=
  (ComputableInPolyTime.fst (encPair encStackelbergVCTreeInstance encUnary) _).comp
    ((ComputableInPolyTime.fst _ encDPMap).comp (ComputableInPolyTime.fst _ encNat))

private lemma pt_vertex_par :
    ComputableInPolyTime
      (fun p : (((StackelbergVCTreeInstance × ℕ) × List ℕ) × List (ℕ × PseudoTable)) × ℕ =>
        ((p.1.1.1, p.1.1.1.1.priceable.contains p.2), p.1.2))
      encVertexIn encVertexPar := by
  have hinst := (ComputableInPolyTime.fst _ _).comp pt_vertex_instW
  have hdpMap : ComputableInPolyTime
      (fun p : (((StackelbergVCTreeInstance × ℕ) × List ℕ) × List (ℕ × PseudoTable)) × ℕ =>
        p.1.2) encVertexIn encDPMap :=
    (ComputableInPolyTime.snd _ encDPMap).comp (ComputableInPolyTime.fst _ encNat)
  have hu : ComputableInPolyTime
      (fun p : (((StackelbergVCTreeInstance × ℕ) × List ℕ) × List (ℕ × PseudoTable)) × ℕ => p.2)
      encVertexIn encNat :=
    ComputableInPolyTime.snd _ encNat
  have hisPu :=
    ComputableInPolyTime.contains (encStackelbergVCTreeInstance_priceable_polyTime hinst) hu
  exact (pt_vertex_instW.prod hisPu).prod hdpMap

private lemma pt_vertex_cs :
    ComputableInPolyTime
      (fun p : (((StackelbergVCTreeInstance × ℕ) × List ℕ) × List (ℕ × PseudoTable)) × ℕ =>
        childrenOf p.1.1.1.1.graph p.1.1.2 p.2)
      encVertexIn (encList encNat) := by
  have hinst := (ComputableInPolyTime.fst _ _).comp pt_vertex_instW
  have hord : ComputableInPolyTime
      (fun p : (((StackelbergVCTreeInstance × ℕ) × List ℕ) × List (ℕ × PseudoTable)) × ℕ =>
        p.1.1.2) encVertexIn (encList encNat) :=
    (ComputableInPolyTime.snd (encPair encStackelbergVCTreeInstance encUnary) _).comp
      ((ComputableInPolyTime.fst _ encDPMap).comp (ComputableInPolyTime.fst _ encNat))
  have hu : ComputableInPolyTime
      (fun p : (((StackelbergVCTreeInstance × ℕ) × List ℕ) × List (ℕ × PseudoTable)) × ℕ => p.2)
      encVertexIn encNat :=
    ComputableInPolyTime.snd _ encNat
  exact computableInPolyTime_childrenOf.comp
    (((encStackelbergVCTreeInstance_graph_polyTime hinst).prod hord).prod hu)

private lemma pt_vertex_init_and_bound :
    ComputableInPolyTime
      (fun p : (((StackelbergVCTreeInstance × ℕ) × List ℕ) × List (ℕ × PseudoTable)) × ℕ =>
        pseudoDPBaseTable p.1.1.1.2) encVertexIn encPseudoTable ∧
    PolyBounded (fun p => (encVertexIn p).length)
      (fun p => (p.1.1.1.2 + 1) * (6 * dpCap p.1.1.1.1 p.1.1.1.2 + 15)) := by
  have hwMax := (ComputableInPolyTime.snd _ _).comp pt_vertex_instW
  refine ⟨pt_pseudoDPBaseTable.comp hwMax, ?_⟩
  have h1 : PolyBounded (fun p => (encVertexIn p).length) (fun p => p.1.1.1.2 + 1) :=
    (hwMax.polyBounded_length.mono fun p => by simp [encUnary_apply]).add (PolyBounded.const 1)
  have h2 : PolyBounded (fun p => (encVertexIn p).length) (fun p => dpCap p.1.1.1.1 p.1.1.1.2) :=
    (pt_dpCap.comp pt_vertex_instW).polyBounded_length.mono fun p => by simp [encUnary_apply]
  exact h1.mul (((PolyBounded.const 6).mul h2).add (PolyBounded.const 15))

private lemma pt_computeVertexTable :
    ComputableInPolyTime
      (fun p : (((StackelbergVCTreeInstance × ℕ) × List ℕ) × List (ℕ × PseudoTable)) × ℕ =>
        computeVertexTable p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      encVertexIn encPseudoTable := by
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encVertexIn) (encP := encVertexPar) (encB := encPseudoTable)
    (encA := encNat) (encL := encList encNat)
    (par := fun p => ((p.1.1.1, p.1.1.1.1.priceable.contains p.2), p.1.2))
    (list := fun p => childrenOf p.1.1.1.1.graph p.1.1.2 p.2)
    (init := fun p => pseudoDPBaseTable p.1.1.1.2)
    (step := computeVertexStep)
    pt_vertex_par pt_vertex_cs pt_vertex_init_and_bound.1 pt_computeVertexStep
    (invariant := fun p _ accTab =>
      accTab.length ≤ p.1.1.1.2 + 1 ∧
        ∀ q ∈ accTab, optLe (dpCap p.1.1.1.1 p.1.1.1.2) q.1 ∧
          optLe (dpCap p.1.1.1.1 p.1.1.1.2) q.2)
    (fun p => pseudoDPBaseTable_inv (dpCap p.1.1.1.1 p.1.1.1.2) p.1.1.1.2)
    (fun p _ accTab c _ _ => computeVertexStep_inv _ accTab c)
    pt_vertex_init_and_bound.2
    (fun _ _ _ _ hinv => length_encPseudoTable_le hinv.1 hinv.2)
  exact hfold.1.of_enc_eq fun p => congrArg encPseudoTable (computeVertexTable_eq_foldl p)

private lemma pt_pseudoDPAllTables :
    ComputableInPolyTime (fun p : StackelbergVCTreeInstance × ℕ => pseudoDPAllTables p.1 p.2)
      (encPair encStackelbergVCTreeInstance encUnary) encDPMap := by
  let encIn := encPair encStackelbergVCTreeInstance encUnary
  have hord : ComputableInPolyTime (fun p : StackelbergVCTreeInstance × ℕ => bfsOrder p.1.graph)
      encIn (encList encNat) :=
    computableInPolyTime_bfsOrder.comp
      (encStackelbergVCTreeInstance_graph_polyTime (ComputableInPolyTime.fst _ _))
  have hrev : ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ => (bfsOrder p.1.graph).reverse)
      encIn (encList encNat) :=
    ComputableInPolyTime.listReverseWithInput hord
  have hpar : ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ => (p, bfsOrder p.1.graph))
      encIn (encPair encIn (encList encNat)) :=
    (ComputableInPolyTime.id' (encIn := encIn)).prod hord
  have hstep : ComputableInPolyTime
      (fun q : (((StackelbergVCTreeInstance × ℕ) × List ℕ) × List (ℕ × PseudoTable)) × ℕ =>
        (q.2, computeVertexTable q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) :: q.1.2)
      encVertexIn encDPMap :=
    ((ComputableInPolyTime.snd _ encNat).prod pt_computeVertexTable).cons'
      ((ComputableInPolyTime.snd _ encDPMap).comp (ComputableInPolyTime.fst _ encNat))
  have hordPoly : PolyBounded (fun p => (encIn p).length)
      (fun p => (encList encNat (bfsOrder p.1.graph)).length) :=
    hord.polyBounded_length
  have hcapPoly : PolyBounded (fun p => (encIn p).length)
      (fun p => (p.2 + 1) * (6 * dpCap p.1 p.2 + 15)) := by
    have h1 : PolyBounded (fun p => (encIn p).length) (fun p => p.2 + 1) :=
      ((ComputableInPolyTime.snd encStackelbergVCTreeInstance encUnary).polyBounded_length.mono
        fun p => by simp [encUnary_apply]).add (PolyBounded.const 1)
    have h2 : PolyBounded (fun p => (encIn p).length) (fun p => dpCap p.1 p.2) :=
      pt_dpCap.polyBounded_length.mono fun p => by simp [encUnary_apply]
    exact h1.mul (((PolyBounded.const 6).mul h2).add (PolyBounded.const 15))
  have hmapPoly : PolyBounded (fun p => (encIn p).length)
      (fun p => (encList encNat (bfsOrder p.1.graph)).length *
        (2 * (2 * (encList encNat (bfsOrder p.1.graph)).length + 1 +
          (p.2 + 1) * (6 * dpCap p.1 p.2 + 15)) + 1)) :=
    hordPoly.mul
      (((PolyBounded.const 2).mul
        ((((PolyBounded.const 2).mul hordPoly).add (PolyBounded.const 1)).add hcapPoly)).add
        (PolyBounded.const 1))
  have hfold := ComputableInPolyTime.foldlWith_spec
    (par := fun p : StackelbergVCTreeInstance × ℕ => (p, bfsOrder p.1.graph))
    (list := fun p => (bfsOrder p.1.graph).reverse)
    (init := fun _ => ([] : List (ℕ × PseudoTable)))
    (step := fun par dpMap u =>
      (u, computeVertexTable par.1.1 par.1.2 par.2 dpMap u) :: dpMap)
    hpar hrev (ComputableInPolyTime.const []) hstep
    (invariant := fun p consumed dpMap =>
      dpMap.length ≤ consumed.length ∧
      ∀ e ∈ dpMap, e.1 ∈ bfsOrder p.1.graph ∧
        e.2.length ≤ p.2 + 1 ∧
        ∀ q ∈ e.2, optLe (dpCap p.1 p.2) q.1 ∧ optLe (dpCap p.1 p.2) q.2)
    (fun _ => ⟨le_rfl, fun _ h => nomatch h⟩)
    (fun p consumed dpMap u hpref hinv => by
      have huMem : u ∈ bfsOrder p.1.graph :=
        List.mem_reverse.mp (hpref.subset (by simp))
      have htabProp :
          (computeVertexTable p.1 p.2 (bfsOrder p.1.graph) dpMap u).length ≤ p.2 + 1 ∧
          ∀ q ∈ computeVertexTable p.1 p.2 (bfsOrder p.1.graph) dpMap u,
            optLe (dpCap p.1 p.2) q.1 ∧ optLe (dpCap p.1 p.2) q.2 := by
        dsimp only [computeVertexTable]
        have hfoldTab : ∀ (l : List ℕ) (acc : PseudoTable),
            (acc.length ≤ p.2 + 1 ∧
              ∀ q ∈ acc, optLe (dpCap p.1 p.2) q.1 ∧ optLe (dpCap p.1 p.2) q.2) →
            (l.foldl (fun accTab c =>
              combineTableCap (dpCap p.1 p.2) p.2 (p.1.priceable.contains u)
                (p.1.priceable.contains c) (effWeightCap p.1 p.2 c)
                accTab (lookupDPTable dpMap c)) acc).length ≤ p.2 + 1 ∧
            ∀ q ∈ l.foldl (fun accTab c =>
              combineTableCap (dpCap p.1 p.2) p.2 (p.1.priceable.contains u)
                (p.1.priceable.contains c) (effWeightCap p.1 p.2 c)
                accTab (lookupDPTable dpMap c)) acc,
              optLe (dpCap p.1 p.2) q.1 ∧ optLe (dpCap p.1 p.2) q.2 := by
          intro l
          induction l with
          | nil => intro acc h; exact h
          | cons c rest ih =>
            intro acc _
            apply ih
            refine ⟨by simp [combineTableCap], fun q hq => ?_⟩
            simp only [combineTableCap, List.mem_map, List.mem_range] at hq
            obtain ⟨x, _, rfl⟩ := hq
            exact ⟨optLe_combineEntryCap _ _ _ _ _ _ _ _, optLe_combineEntryCap _ _ _ _ _ _ _ _⟩
        apply hfoldTab
        exact pseudoDPBaseTable_inv _ _
      refine ⟨by simp only [List.length_cons, List.length_append]; omega,
        fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | htail
      · exact ⟨huMem, htabProp⟩
      · exact hinv.2 e htail)
    hmapPoly
    (fun p consumed dpMap hpref hinv => by
      have hlenC : dpMap.length ≤ (encList encNat (bfsOrder p.1.graph)).length := by
        have h1 : consumed.length ≤ (bfsOrder p.1.graph).reverse.length := hpref.length_le
        rw [List.length_reverse] at h1
        have h2 : (bfsOrder p.1.graph).length ≤ (encList encNat (bfsOrder p.1.graph)).length :=
          SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
            (bfsOrder p.1.graph)
        omega
      have helem : ∀ e ∈ dpMap, (encPair encNat encPseudoTable e).length ≤
          2 * (encList encNat (bfsOrder p.1.graph)).length + 1 +
            (p.2 + 1) * (6 * dpCap p.1 p.2 + 15) := by
        intro e he
        obtain ⟨heOrd, heLen, heCap⟩ := hinv.2 e he
        rw [length_encPair]
        have hk := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          (bfsOrder p.1.graph) e.1 heOrd
        have ht := length_encPseudoTable_le heLen heCap
        omega
      exact (length_encList_le (encPair encNat encPseudoTable) dpMap helem).trans
        (Nat.mul_le_mul_right _ hlenC))
  exact hfold.1

/-- Polynomial-time computability of the unary-padded Section 5 decider `pseudoDPDecidePadded`. -/
theorem computableInPolyTime_pseudoDPDecidePadded :
    ComputableInPolyTime pseudoDPDecidePadded
      (encPair encStackelbergVCTreeInstance encUnary) encBool := by
  let encIn := encPair encStackelbergVCTreeInstance encUnary
  have hinst : ComputableInPolyTime (fun p : StackelbergVCTreeInstance × ℕ => p.1)
      encIn encStackelbergVCTreeInstance :=
    ComputableInPolyTime.fst _ _
  have hG : ComputableInPolyTime (fun p : StackelbergVCTreeInstance × ℕ => p.1.graph)
      encIn encGraph :=
    encStackelbergVCTreeInstance_graph_polyTime hinst
  have htree : ComputableInPolyTime (fun p : StackelbergVCTreeInstance × ℕ => isTreeBool p.1.graph)
      encIn encBool :=
    computableInPolyTime_isTreeBool.comp hG
  have hadj : ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ => hasAdjPriceableBool p.1) encIn encBool :=
    computableInPolyTime_hasAdjPriceableBool.comp hinst
  have hord : ComputableInPolyTime (fun p : StackelbergVCTreeInstance × ℕ => bfsOrder p.1.graph)
      encIn (encList encNat) :=
    computableInPolyTime_bfsOrder.comp hG
  have hroot : ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ => (bfsOrder p.1.graph).headD 0) encIn encNat :=
    (ComputableInPolyTime.listGetDWithInput hord (ComputableInPolyTime.const 0) 0).of_enc_eq
      fun p => congrArg encNat <| by cases bfsOrder p.1.graph <;> rfl
  have hrTab : ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ =>
        lookupDPTable (pseudoDPAllTables p.1 p.2) ((bfsOrder p.1.graph).headD 0))
      encIn encPseudoTable :=
    pt_lookupDPTable.comp (pt_pseudoDPAllTables.prod hroot)
  have hwr : ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ =>
        effWeightCap p.1 p.2 ((bfsOrder p.1.graph).headD 0)) encIn encUnary :=
    pt_effWeightCap.comp ((ComputableInPolyTime.id' (encIn := encIn)).prod hroot)
  have hval : ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ => pseudoDPValList p.1 p.2) encIn (encOption encNat) :=
    pt_maxOptNat.comp
      ((pt_getTab.comp ((hrTab.prod hwr).prod (ComputableInPolyTime.const true))).prod
       (pt_getTab.comp ((hrTab.prod hwr).prod (ComputableInPolyTime.const false))))
  have hcmp : ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ =>
        (pseudoDPValList p.1 p.2).elim false fun r => decide (p.1.target ≤ r))
      encIn encBool :=
    ComputableInPolyTime.optionElimWithInput
      (body := fun (p : StackelbergVCTreeInstance × ℕ) (r : ℕ) => decide (p.1.target ≤ r))
      hval (ComputableInPolyTime.const false)
      (ComputableInPolyTime.binary_le'
        (encStackelbergVCTreeInstance_target_polyTime
          (hinst.comp (ComputableInPolyTime.fst encIn encNat)))
        (ComputableInPolyTime.snd encIn encNat))
  have h := ComputableInPolyTime.ite' (pt_not htree) (ComputableInPolyTime.const false)
    (ComputableInPolyTime.ite' hadj (ComputableInPolyTime.const true) hcmp)
  refine h.of_enc_eq fun p => congrArg encBool ?_
  dsimp only [pseudoDPDecidePadded]
  cases isTreeBool p.1.graph <;> cases hasAdjPriceableBool p.1 <;>
    cases pseudoDPValList p.1 p.2 <;> rfl

end CappedListDP

end Papers.arxiv_2607_16078
