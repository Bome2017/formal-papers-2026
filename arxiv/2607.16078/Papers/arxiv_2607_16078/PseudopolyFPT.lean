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

public import Papers.arxiv_2607_16078.PseudopolyDP
public import Papers.arxiv_2607_16078.PseudopolyPolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# FPT Membership Parameterized by Maximum Fixed-Price Weight

This module completes the formalization of the abstract and Section 5 parameterized complexity
theorem of Dominik Scheder and Johannes Tantow, *Solving Stackelberg Vertex Cover on trees using
split and join* (`arXiv:2607.16078`): Stackelberg Vertex Cover on trees is fixed-parameter
tractable when parameterized by the maximum weight of a fixed-price vertex `maxFixedWeight`
(`w_max`).

We prove exact agreement between the revenue-capped bottom-up list DP `pseudoDPValList`
(`PseudopolyPolyTime.lean`) and the recursive Section 5 DP `pseudoDPVal edgeRev`
(`PseudopolyDP.lean`) on valid trees, verify `pseudoDPDecidePadded_eq_true_iff`, and compose with
`computableInFPTTime_pair_unary_of_poly` and `mem_FPT_of_polyTime_padded` (`FPTPad.lean`).

## Main results

* `Papers.arxiv_2607_16078.pseudoDPValList_eq_pseudoDPVal`.
* `Papers.arxiv_2607_16078.pseudoDPDecidePadded_eq_true_iff`.
* `Papers.arxiv_2607_16078.stackelbergVC_mem_FPT_maxWeight`:
  `StackelbergVCTree ∈ FPT encStackelbergVCTreeInstance maxFixedWeight`.
-/

public section

namespace Papers.arxiv_2607_16078

open scoped ENNReal NNReal
open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section CorrectnessAndFPT

private def optLe (cap : ℕ) (o : Option ℕ) : Prop :=
  ∀ r, o = some r → r ≤ cap

private lemma optLe_none (cap : ℕ) : optLe cap none := fun _ h => nomatch h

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

private lemma pseudoDPRec_val_le {V : Type*} [DecidableEq V] (P : Finset V) (w : V → ℕ)
    (wMax : ℕ) :
    ∀ (s : RootedTree V), (∀ v ∈ s.verts, v ∉ P → w v ≤ wMax) →
      ∀ (x : ℕ), x ≤ wMax → ∀ (bu : Bool) (r : ℕ),
        pseudoDPRec edgeRev P w s x bu = some r → r ≤ (s.size - 1) * wMax := by
  intro s
  induction s using RootedTree.recOn' with
  | h u cs ih =>
    intro hw
    have hfold : ∀ (l : List (RootedTree V)) (sz : ℕ) (acc : ℕ → Bool → Option ℕ),
        (∀ c ∈ l, c ∈ cs) →
        1 ≤ sz →
        (∀ x ≤ wMax, ∀ bu r, acc x bu = some r → r ≤ (sz - 1) * wMax) →
        ∀ x ≤ wMax, ∀ bu r,
          l.foldl (fun a c =>
            combinePseudoChild edgeRev (decide (u ∈ P)) (decide (c.root ∈ P)) (effWeight P w c.root)
              a (pseudoDPRec edgeRev P w c)) acc x bu = some r →
          r ≤ (sz + (l.map RootedTree.size).sum - 1) * wMax := by
      intro l
      induction l with
      | nil =>
        intro sz acc _ _ hacc x hx bu r hr
        simpa using hacc x hx bu r hr
      | cons c rest ihL =>
        intro sz acc hsub hsz hacc x hx bu r hr
        have hcMem : c ∈ cs := hsub c List.mem_cons_self
        have hcw : ∀ v ∈ c.verts, v ∉ P → w v ≤ wMax := fun v hv hvP =>
          hw v (by
            rw [RootedTree.verts_node]
            exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨c, hcMem, hv⟩)) hvP
        have hwcLe : effWeight P w c.root ≤ wMax := by
          by_cases hP : c.root ∈ P
          · rw [effWeight_of_mem hP]; exact Nat.zero_le _
          · rw [effWeight_of_notMem hP]; exact hcw c.root (RootedTree.root_mem_verts c) hP
        have hcSize : 1 ≤ c.size := by
          cases c with | node _ _ => rw [RootedTree.size_node]; omega
        have hstep : ∀ x' ≤ wMax, ∀ bu' r',
            combinePseudoChild edgeRev (decide (u ∈ P)) (decide (c.root ∈ P)) (effWeight P w c.root)
              acc (pseudoDPRec edgeRev P w c) x' bu' = some r' →
            r' ≤ (sz + c.size - 1) * wMax := by
          intro x' hx' bu' r' hr'
          rw [combinePseudoChild_eq_foldl] at hr'
          have houter : ∀ (ys : List ℕ) (init : Option ℕ),
              (∀ y ∈ ys, y ≤ x') →
              (∀ rv, init = some rv → rv ≤ (sz + c.size - 1) * wMax) →
              ∀ rv, ys.foldl (fun best y =>
                (List.range (effWeight P w c.root + 1)).foldl (fun best2 z =>
                  let rT := addOptNat (acc y bu')
                    (addOptNat (edgeRev (decide (u ∈ P)) (decide (c.root ∈ P))
                      (x' - y) (effWeight P w c.root - z) bu' true)
                      (pseudoDPRec edgeRev P w c z true))
                  let rF := addOptNat (acc y bu')
                    (addOptNat (edgeRev (decide (u ∈ P)) (decide (c.root ∈ P))
                      (x' - y) (effWeight P w c.root - z) bu' false)
                      (pseudoDPRec edgeRev P w c z false))
                  maxOptNat best2 (maxOptNat rT rF)) best) init = some rv →
              rv ≤ (sz + c.size - 1) * wMax := by
            intro ys
            induction ys with
            | nil => intro init _ hinit rv hrv; exact hinit rv hrv
            | cons y yrest ihY =>
              intro init hys hinit rv hrv
              apply ihY _ (fun y' hy' => hys y' (List.mem_cons_of_mem _ hy')) ?_ rv hrv
              have hyLe : y ≤ wMax := le_trans (hys y List.mem_cons_self) hx'
              have hinner : ∀ (zs : List ℕ) (init2 : Option ℕ),
                  (∀ z ∈ zs, z ≤ effWeight P w c.root) →
                  (∀ rv2, init2 = some rv2 → rv2 ≤ (sz + c.size - 1) * wMax) →
                  ∀ rv2, zs.foldl (fun best2 z =>
                    let rT := addOptNat (acc y bu')
                      (addOptNat (edgeRev (decide (u ∈ P)) (decide (c.root ∈ P))
                        (x' - y) (effWeight P w c.root - z) bu' true)
                        (pseudoDPRec edgeRev P w c z true))
                    let rF := addOptNat (acc y bu')
                      (addOptNat (edgeRev (decide (u ∈ P)) (decide (c.root ∈ P))
                        (x' - y) (effWeight P w c.root - z) bu' false)
                        (pseudoDPRec edgeRev P w c z false))
                    maxOptNat best2 (maxOptNat rT rF)) init2 = some rv2 →
                  rv2 ≤ (sz + c.size - 1) * wMax := by
                intro zs
                induction zs with
                | nil => intro init2 _ hinit2 rv2 hrv2; exact hinit2 rv2 hrv2
                | cons z zrest ihZ =>
                  intro init2 hzs hinit2 rv2 hrv2
                  apply ihZ _ (fun z' hz' => hzs z' (List.mem_cons_of_mem _ hz')) ?_ rv2 hrv2
                  have hzLe : z ≤ wMax := le_trans (hzs z List.mem_cons_self) hwcLe
                  have hbr (bc : Bool) : optLe ((sz + c.size - 1) * wMax)
                      (addOptNat (acc y bu')
                        (addOptNat (edgeRev (decide (u ∈ P)) (decide (c.root ∈ P))
                          (x' - y) (effWeight P w c.root - z) bu' bc)
                          (pseudoDPRec edgeRev P w c z bc))) := by
                    intro val hval
                    cases ha : acc y bu' with
                    | none => simp [ha, addOptNat_none_left] at hval
                    | some ra =>
                      cases he : edgeRev (decide (u ∈ P)) (decide (c.root ∈ P))
                          (x' - y) (effWeight P w c.root - z) bu' bc with
                      | none => simp [ha, he, addOptNat_none_left, addOptNat_none_right] at hval
                      | some re =>
                        cases hc : pseudoDPRec edgeRev P w c z bc with
                        | none =>
                          simp [ha, he, hc, addOptNat_none_right] at hval
                        | some rc =>
                          simp only [ha, he, hc, addOptNat_some, Option.some.injEq] at hval
                          have hra := hacc y hyLe bu' ra ha
                          have hre := edgeRev_le_of_eq_some he
                          have hreLe : re ≤ wMax := le_trans hre (max_le (by omega) (by omega))
                          have hrc := ih c hcMem hcw z hzLe bc rc hc
                          have hlin : (sz - 1) * wMax + wMax + (c.size - 1) * wMax =
                              (sz + c.size - 1) * wMax := by
                            have h1 : sz - 1 + 1 + (c.size - 1) = sz + c.size - 1 := by omega
                            calc (sz - 1) * wMax + wMax + (c.size - 1) * wMax
                                = (sz - 1 + 1 + (c.size - 1)) * wMax := by ring
                              _ = (sz + c.size - 1) * wMax := by rw [h1]
                          omega
                  exact optLe_maxOptNat hinit2 (optLe_maxOptNat (hbr true) (hbr false))
              exact hinner _ init (fun z hz => by rw [List.mem_range] at hz; omega) hinit
          exact houter _ none (fun y hy => by rw [List.mem_range] at hy; omega)
            (optLe_none _) r' hr'
        have hres := ihL (sz + c.size) _ (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
          (by omega) hstep x hx bu r hr
        simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using hres
    intro x hx bu r hr
    rw [pseudoDPRec_node] at hr
    rw [RootedTree.size_node]
    have hbase : ∀ x' ≤ wMax, ∀ bu' r', pseudoDPBase x' bu' = some r' → r' ≤ (1 - 1) * wMax := by
      intro x' _ bu' r' h'
      rw [pseudoDPBase_eq_ite] at h'
      split at h'
      · cases h'
      · cases h'; simp
    exact hfold cs 1 pseudoDPBase (fun _ h => h) le_rfl hbase x hx bu r hr

private lemma combineEntryCap_eq_combinePseudoChild {cap wMax : ℕ} {isPu isPc : Bool} {wc : ℕ}
    {accTab cTab : PseudoTable} {acc cFn : ℕ → Bool → Option ℕ} {x : ℕ} {bu : Bool}
    (hx : x ≤ wMax) (hwc : wc ≤ wMax)
    (hacc : ∀ y ≤ wMax, ∀ b, getTab accTab y b = acc y b)
    (hc : ∀ z ≤ wMax, ∀ b, getTab cTab z b = cFn z b)
    (hcap : ∀ y ≤ x, ∀ z ≤ wc, ∀ bc,
      ∀ r1 rE r2, acc y bu = some r1 →
        edgeRev isPu isPc (x - y) (wc - z) bu bc = some rE →
        cFn z bc = some r2 → r1 + (rE + r2) ≤ cap) :
    combineEntryCap cap isPu isPc wc accTab cTab x bu =
      combinePseudoChild edgeRev isPu isPc wc acc cFn x bu := by
  rw [combineEntryCap_eq_foldl, combinePseudoChild_eq_foldl]
  have houter : ∀ (ys : List ℕ) (init : Option ℕ), (∀ y ∈ ys, y ≤ x) →
      ys.foldl (fun best y =>
        (List.range (wc + 1)).foldl (fun best2 z =>
          let ay := getTab accTab y bu
          let ct := getTab cTab z true
          let cf := getTab cTab z false
          let eT := edgeRev isPu isPc (x - y) (wc - z) bu true
          let eF := edgeRev isPu isPc (x - y) (wc - z) bu false
          let rT := addOptNatCap cap ay (addOptNatCap cap eT ct)
          let rF := addOptNatCap cap ay (addOptNatCap cap eF cf)
          maxOptNat best2 (maxOptNat rT rF)) best) init =
      ys.foldl (fun best y =>
        (List.range (wc + 1)).foldl (fun best2 z =>
          let rT := addOptNat (acc y bu)
            (addOptNat (edgeRev isPu isPc (x - y) (wc - z) bu true) (cFn z true))
          let rF := addOptNat (acc y bu)
            (addOptNat (edgeRev isPu isPc (x - y) (wc - z) bu false) (cFn z false))
          maxOptNat best2 (maxOptNat rT rF)) best) init := by
    intro ys
    induction ys with
    | nil => intro _ _; rfl
    | cons y yrest ihY =>
      intro init hys
      simp only [List.foldl_cons]
      have hyLe : y ≤ x := hys y List.mem_cons_self
      have hinner : ∀ (zs : List ℕ) (init2 : Option ℕ), (∀ z ∈ zs, z ≤ wc) →
          zs.foldl (fun best2 z =>
            let ay := getTab accTab y bu
            let ct := getTab cTab z true
            let cf := getTab cTab z false
            let eT := edgeRev isPu isPc (x - y) (wc - z) bu true
            let eF := edgeRev isPu isPc (x - y) (wc - z) bu false
            let rT := addOptNatCap cap ay (addOptNatCap cap eT ct)
            let rF := addOptNatCap cap ay (addOptNatCap cap eF cf)
            maxOptNat best2 (maxOptNat rT rF)) init2 =
          zs.foldl (fun best2 z =>
            let rT := addOptNat (acc y bu)
              (addOptNat (edgeRev isPu isPc (x - y) (wc - z) bu true) (cFn z true))
            let rF := addOptNat (acc y bu)
              (addOptNat (edgeRev isPu isPc (x - y) (wc - z) bu false) (cFn z false))
            maxOptNat best2 (maxOptNat rT rF)) init2 := by
        intro zs
        induction zs with
        | nil => intro _ _; rfl
        | cons z zrest ihZ =>
          intro init2 hzs
          simp only [List.foldl_cons]
          have hzLe : z ≤ wc := hzs z List.mem_cons_self
          have hbr (bc : Bool) :
              addOptNatCap cap (getTab accTab y bu)
                (addOptNatCap cap (edgeRev isPu isPc (x - y) (wc - z) bu bc) (getTab cTab z bc)) =
              addOptNat (acc y bu)
                (addOptNat (edgeRev isPu isPc (x - y) (wc - z) bu bc) (cFn z bc)) := by
            rw [hacc y (le_trans hyLe hx) bu, hc z (le_trans hzLe hwc) bc]
            cases ha : acc y bu with
            | none => simp
            | some r1 =>
              cases he : edgeRev isPu isPc (x - y) (wc - z) bu bc with
              | none => simp
              | some rE =>
                cases hcF : cFn z bc with
                | none => simp
                | some r2 =>
                  have hle := hcap y hyLe z hzLe bc r1 rE r2 ha he hcF
                  have h1 : min cap (rE + r2) = rE + r2 := Nat.min_eq_right (by omega)
                  have h2 : min cap (r1 + (rE + r2)) = r1 + (rE + r2) := Nat.min_eq_right hle
                  simp [addOptNatCap_some, addOptNat_some, h1, h2]
          rw [hbr true, hbr false]
          exact ihZ _ fun z' hz' => hzs z' (List.mem_cons_of_mem _ hz')
      rw [hinner _ init (fun z hz => by rw [List.mem_range] at hz; omega)]
      exact ihY _ fun y' hy' => hys y' (List.mem_cons_of_mem _ hy')
  exact houter _ none fun y hy => by rw [List.mem_range] at hy; omega

private lemma getTab_map_range (wMax : ℕ) (f : ℕ → Bool → Option ℕ) {x : ℕ} (hx : x ≤ wMax)
    (b : Bool) :
    getTab ((List.range (wMax + 1)).map fun k => (f k true, f k false)) x b = f x b := by
  rw [getTab_eq_getD]
  have hlt : x < ((List.range (wMax + 1)).map fun k => (f k true, f k false)).length := by
    simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_map, List.getElem_range]
  cases b <;> rfl

private lemma rootedTree_size_eq_verts_length {V : Type*} (t : RootedTree V) :
    t.size = t.verts.length := by
  induction t using RootedTree.recOn' with
  | h u cs ih =>
    rw [RootedTree.size_node, RootedTree.verts_node, List.length_cons, List.length_flatMap]
    have hsum : (cs.map RootedTree.size).sum = (cs.map (fun c => c.verts.length)).sum := by
      congr 1
      exact List.map_congr_left ih
    omega

private lemma buildRootedTreeAux_size_le {G : Graph} (ht : isTreeBool G = true)
    (fuel : ℕ) (u : {v // v ∈ G.vertices}) (hu : u.1 ∈ bfsOrder G) :
    (buildRootedTreeAux G (bfsOrder G) (fun v hv => (mem_bfsOrder_of_isTreeBool ht v).mp hv)
      fuel u).size ≤ G.distinctVertices.length := by
  have hnd := nodup_buildRootedTreeAux_verts ht
    (fun v hv => (mem_bfsOrder_of_isTreeBool ht v).mp hv) fuel u hu
  rw [rootedTree_size_eq_verts_length]
  have hcard : (buildRootedTreeAux G (bfsOrder G)
      (fun v hv => (mem_bfsOrder_of_isTreeBool ht v).mp hv) fuel u).verts.length ≤
      Fintype.card {v // v ∈ G.vertices} := hnd.length_le_card
  rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices] at hcard
  exact hcard

private lemma mem_take_reverse_of_idxOf_lt {l : List ℕ} (hnd : l.Nodup) {u c : ℕ}
    (hu : u ∈ l) (hc : c ∈ l) (hlt : l.idxOf u < l.idxOf c) :
    c ∈ l.reverse.take (l.reverse.idxOf u) := by
  have hcRev : c ∈ l.reverse := List.mem_reverse.mpr hc
  have hrevIdx : ∀ {x : ℕ} (hx : x ∈ l), l.reverse.idxOf x = l.length - 1 - l.idxOf x := by
    intro x hx
    have hxlt : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hx
    have hpos : l.length - 1 - l.idxOf x < l.reverse.length := by
      rw [List.length_reverse]; omega
    have hget : l.reverse[l.length - 1 - l.idxOf x]'hpos = x := by
      rw [List.getElem_reverse]
      have hidx : l.length - 1 - (l.length - 1 - l.idxOf x) = l.idxOf x := by omega
      simp only [hidx]
      exact List.getElem_idxOf hxlt
    have hndRev : l.reverse.Nodup := List.nodup_reverse.mpr hnd
    have h1 := List.Nodup.idxOf_getElem hndRev (l.length - 1 - l.idxOf x) hpos
    rwa [hget] at h1
  have huIdx : l.idxOf u < l.length := List.idxOf_lt_length_of_mem hu
  have hcIdx : l.idxOf c < l.length := List.idxOf_lt_length_of_mem hc
  have hcLt : l.reverse.idxOf c < l.reverse.idxOf u := by
    rw [hrevIdx hu, hrevIdx hc]; omega
  rw [List.mem_iff_getElem]
  have hcRevLt : l.reverse.idxOf c < l.reverse.length := List.idxOf_lt_length_of_mem hcRev
  refine ⟨l.reverse.idxOf c, by rw [List.length_take]; exact lt_min hcLt hcRevLt, ?_⟩
  rw [List.getElem_take]
  exact List.getElem_idxOf hcRevLt

private lemma effWeightCap_eq_effWeight (inst : StackelbergVCTreeInstance)
    (v : {x // x ∈ inst.graph.vertices}) :
    effWeightCap inst (maxFixedWeight inst) v.1 =
      effWeight inst.toPriceable (fun x => weightLookup inst.weights x.1) v := by
  by_cases hvP : v ∈ inst.toPriceable
  · have hmem : v.1 ∈ inst.priceable := (StackelbergVCTreeInstance.mem_toPriceable inst v).mp hvP
    rw [effWeightCap_of_mem hmem, effWeight_of_mem hvP]
  · have hnot : v.1 ∉ inst.priceable := fun h =>
      hvP ((StackelbergVCTreeInstance.mem_toPriceable inst v).mpr h)
    have hle := weightLookup_le_maxFixedWeight inst v hvP
    rw [effWeightCap_of_notMem hnot, effWeight_of_notMem hvP, Nat.min_eq_right hle]

/-- Exact agreement between the capped bottom-up list DP and `pseudoDPVal edgeRev` on valid
trees. -/
theorem pseudoDPValList_eq_pseudoDPVal (inst : StackelbergVCTreeInstance)
    (ht : isTreeBool inst.graph = true) :
    pseudoDPValList inst (maxFixedWeight inst) =
      pseudoDPVal edgeRev inst.toPriceable (fun v => weightLookup inst.weights v.1)
        (buildRootedTree inst.graph ht) := by
  set wMax := maxFixedWeight inst
  set cap := dpCap inst wMax
  set ord := bfsOrder inst.graph
  set P := inst.toPriceable
  let w : {v // v ∈ inst.graph.vertices} → ℕ := fun v => weightLookup inst.weights v.1
  let hsub : ∀ v ∈ ord, v ∈ inst.graph.vertices := fun v hv =>
    (mem_bfsOrder_of_isTreeBool ht v).mp hv
  have hwBound : ∀ v : {x // x ∈ inst.graph.vertices}, v ∉ P → w v ≤ wMax :=
    fun v hvP => weightLookup_le_maxFixedWeight inst v hvP
  have hstepInv : ∀ (k : ℕ) (hk : k ≤ ord.reverse.length),
      ∀ u ∈ ord.reverse.take k, ∀ (hu : u ∈ inst.graph.vertices) (fuel : ℕ),
        ord.length - ord.idxOf u ≤ fuel →
        ∀ x ≤ wMax, ∀ b,
          getTab (lookupDPTable ((ord.reverse.take k).foldl
            (fun dpMap v => (v, computeVertexTable inst wMax ord dpMap v) :: dpMap) []) u) x b =
          pseudoDPRec edgeRev P w (buildRootedTreeAux inst.graph ord hsub fuel ⟨u, hu⟩) x b := by
    intro k
    induction k with
    | zero => intro _ _ h; simp at h
    | succ k ih =>
      intro hk
      set dpPrev := (ord.reverse.take k).foldl
        (fun dpMap v => (v, computeVertexTable inst wMax ord dpMap v) :: dpMap) []
      have hkLt : k < ord.reverse.length := by omega
      set u0 := ord.reverse[k]'hkLt
      have htakeSucc : ord.reverse.take (k + 1) = ord.reverse.take k ++ [u0] :=
        List.take_succ_eq_append_getElem hkLt
      have hfoldSucc : (ord.reverse.take (k + 1)).foldl
          (fun dpMap v => (v, computeVertexTable inst wMax ord dpMap v) :: dpMap) [] =
          (u0, computeVertexTable inst wMax ord dpPrev u0) :: dpPrev := by
        rw [htakeSucc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfoldSucc]
      intro u huMem hu fuel hfuel x hx b
      rw [htakeSucc, List.mem_append, List.mem_singleton] at huMem
      rcases huMem with huPrev | rfl
      · have hne : u0 ≠ u := by
          intro heq
          have hndRev : ord.reverse.Nodup := List.nodup_reverse.mpr (bfsOrder_nodup inst.graph)
          rw [List.mem_iff_getElem] at huPrev
          obtain ⟨j, hj, hjEq⟩ := huPrev
          rw [List.length_take] at hj
          rw [List.getElem_take] at hjEq
          have hjLt : j < ord.reverse.length := by omega
          have heq' : ord.reverse[j]'hjLt = ord.reverse[k]'hkLt := hjEq.trans heq.symm
          have := (List.Nodup.getElem_inj_iff hndRev).mp heq'
          omega
        rw [lookupDPTable_cons_ne hne]
        exact ih (by omega) u huPrev hu fuel hfuel x hx b
      · rw [lookupDPTable_cons_eq]
        have huOrd : u0 ∈ ord := List.mem_reverse.mp (List.getElem_mem hkLt)
        have huIdx : ord.idxOf u0 < ord.length := List.idxOf_lt_length_of_mem huOrd
        obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
        rw [buildRootedTreeAux_succ]
        have hTreeSize : (buildRootedTreeAux inst.graph ord hsub (fuel' + 1) ⟨u0, hu⟩).size ≤
            inst.graph.distinctVertices.length :=
          buildRootedTreeAux_size_le ht (fuel' + 1) ⟨u0, hu⟩ huOrd
        rw [buildRootedTreeAux_succ] at hTreeSize
        rw [RootedTree.size_node] at hTreeSize
        set cs := childrenOf inst.graph ord u0
        have hndRev : ord.reverse.Nodup := List.nodup_reverse.mpr (bfsOrder_nodup inst.graph)
        have hidxU0 : ord.reverse.idxOf u0 = k := List.Nodup.idxOf_getElem hndRev k hkLt
        have hchildSpec : ∀ c (hc : c ∈ cs),
            ∀ z ≤ wMax, ∀ bc,
              getTab (lookupDPTable dpPrev c) z bc =
              pseudoDPRec edgeRev P w
                (buildRootedTreeAux inst.graph ord hsub fuel' ⟨c, hsub c (childrenOf_subset_ord
                  inst.graph ord u0 c hc)⟩) z bc := by
          intro c hc z hz bc
          have ⟨hcOrd, hlt, _⟩ := (mem_childrenOf_iff (bfsOrder_nodup inst.graph)).mp hc
          have hlt' : ord.idxOf u0 < ord.idxOf c := hlt
          have hcPrev : c ∈ ord.reverse.take k := by
            rw [← hidxU0]
            exact mem_take_reverse_of_idxOf_lt (bfsOrder_nodup inst.graph) huOrd hcOrd hlt'
          exact ih (by omega) c hcPrev (hsub c hcOrd) fuel' (by omega) z hz bc
        have hfoldEq : ∀ (l : List ℕ) (hl : ∀ c ∈ l, c ∈ cs) (sz : ℕ)
            (accTab : PseudoTable) (accFn : ℕ → Bool → Option ℕ),
            1 ≤ sz →
            sz + (l.pmap (fun c hc => buildRootedTreeAux inst.graph ord hsub fuel' ⟨c, hc⟩)
              (fun c hc => hsub c (childrenOf_subset_ord inst.graph ord u0 c (hl c hc))) |>.map
                RootedTree.size).sum ≤ inst.graph.distinctVertices.length →
            (∀ y ≤ wMax, ∀ b', getTab accTab y b' = accFn y b') →
            (∀ y ≤ wMax, ∀ b' r, accFn y b' = some r → r ≤ (sz - 1) * wMax) →
            ∀ y ≤ wMax, ∀ b',
              getTab (l.foldl (fun aT c =>
                combineTableCap cap wMax (inst.priceable.contains u0) (inst.priceable.contains c)
                  (effWeightCap inst wMax c) aT (lookupDPTable dpPrev c)) accTab) y b' =
              (l.pmap (fun c hc => buildRootedTreeAux inst.graph ord hsub fuel' ⟨c, hc⟩)
                (fun c hc => hsub c (childrenOf_subset_ord inst.graph ord u0 c (hl c hc)))).foldl
                (fun aF cT => combinePseudoChild edgeRev (decide (⟨u0, hu⟩ ∈ P))
                  (decide (cT.root ∈ P)) (effWeight P w cT.root) aF (pseudoDPRec edgeRev P w cT))
                accFn y b' := by
          intro l
          induction l with
          | nil =>
            intro _ _ accTab accFn _ _ hEq _ y hy b'
            simpa using hEq y hy b'
          | cons c rest ihL =>
            intro hl sz accTab accFn hsz hszLe hEq hBound y hy b'
            have hcCs : c ∈ cs := hl c List.mem_cons_self
            have hcVert : c ∈ inst.graph.vertices :=
              hsub c (childrenOf_subset_ord inst.graph ord u0 c hcCs)
            set cTree := buildRootedTreeAux inst.graph ord hsub fuel' ⟨c, hcVert⟩
            have hcRoot : cTree.root = ⟨c, hcVert⟩ := buildRootedTreeAux_root ..
            have hisPu : inst.priceable.contains u0 = decide (⟨u0, hu⟩ ∈ P) := by
              by_cases h : (⟨u0, hu⟩ : {v // v ∈ inst.graph.vertices}) ∈ P
              · have hm := (StackelbergVCTreeInstance.mem_toPriceable inst _).mp h
                simp [h, hm]
              · have hm : u0 ∉ inst.priceable := fun hm =>
                  h ((StackelbergVCTreeInstance.mem_toPriceable inst _).mpr hm)
                simp [h, hm]
            have hisPc : inst.priceable.contains c = decide (cTree.root ∈ P) := by
              rw [hcRoot]
              by_cases h : (⟨c, hcVert⟩ : {v // v ∈ inst.graph.vertices}) ∈ P
              · have hm := (StackelbergVCTreeInstance.mem_toPriceable inst _).mp h
                simp [h, hm]
              · have hm : c ∉ inst.priceable := fun hm =>
                  h ((StackelbergVCTreeInstance.mem_toPriceable inst _).mpr hm)
                simp [h, hm]
            have hwcEq : effWeightCap inst wMax c = effWeight P w cTree.root := by
              rw [hcRoot]
              exact effWeightCap_eq_effWeight inst ⟨c, hcVert⟩
            have hwcLe : effWeight P w cTree.root ≤ wMax := by
              rw [← hwcEq]
              by_cases hcM : c ∈ inst.priceable
              · rw [effWeightCap_of_mem hcM]; exact Nat.zero_le _
              · rw [effWeightCap_of_notMem hcM]; exact Nat.min_le_left _ _
            have hcSizePos : 1 ≤ cTree.size := by
              cases cTree with | node _ _ => rw [RootedTree.size_node]; omega
            have hszLe' : sz + (cTree.size +
                ((rest.pmap (fun c' hc' => buildRootedTreeAux inst.graph ord hsub fuel' ⟨c', hc'⟩)
                  (fun c' hc' => hsub c' (childrenOf_subset_ord inst.graph ord u0 c'
                    (hl c' (List.mem_cons_of_mem _ hc'))))).map RootedTree.size).sum) ≤
                inst.graph.distinctVertices.length := by
              simpa only [List.pmap_cons, List.map_cons, List.sum_cons] using hszLe
            have hcSizeLe : sz + cTree.size ≤ inst.graph.distinctVertices.length := by omega
            have hstepEq : ∀ z ≤ wMax, ∀ bz,
                getTab (combineTableCap cap wMax (inst.priceable.contains u0)
                  (inst.priceable.contains c) (effWeightCap inst wMax c)
                  accTab (lookupDPTable dpPrev c)) z bz =
                combinePseudoChild edgeRev (decide (⟨u0, hu⟩ ∈ P)) (decide (cTree.root ∈ P))
                  (effWeight P w cTree.root) accFn (pseudoDPRec edgeRev P w cTree) z bz := by
              intro z hz bz
              rw [getTab_combineTableCap _ wMax _ _ _ _ _ hz bz, hisPu, hisPc, hwcEq]
              refine combineEntryCap_eq_combinePseudoChild hz hwcLe hEq
                (fun z' hz' bc' => hchildSpec c hcCs z' hz' bc') ?_
              intro y1 hy1 z1 hz1 bc1 r1 rE r2 hr1 hrE hr2
              have h1 := hBound y1 (le_trans hy1 hz) bz r1 hr1
              have hE := edgeRev_le_of_eq_some hrE
              have hELe : rE ≤ wMax := le_trans hE (max_le (by omega) (by omega))
              have h2 := pseudoDPRec_val_le P w wMax cTree (fun v _ hvP => hwBound v hvP)
                z1 (le_trans hz1 hwcLe) bc1 r2 hr2
              have hcapLe : (sz + cTree.size - 1) * wMax ≤ cap := by
                dsimp only [cap]
                rw [dpCap_eq_mul]
                exact Nat.mul_le_mul (by omega) (Nat.le_succ wMax)
              have hsumEq : (sz - 1) * wMax + wMax + (cTree.size - 1) * wMax =
                  (sz + cTree.size - 1) * wMax := by
                have h1' : sz - 1 + 1 + (cTree.size - 1) = sz + cTree.size - 1 := by omega
                calc (sz - 1) * wMax + wMax + (cTree.size - 1) * wMax
                    = (sz - 1 + 1 + (cTree.size - 1)) * wMax := by ring
                  _ = (sz + cTree.size - 1) * wMax := by rw [h1']
              omega
            have hstepBound : ∀ z ≤ wMax, ∀ bz r,
                combinePseudoChild edgeRev (decide (⟨u0, hu⟩ ∈ P)) (decide (cTree.root ∈ P))
                  (effWeight P w cTree.root) accFn (pseudoDPRec edgeRev P w cTree) z bz = some r →
                r ≤ (sz + cTree.size - 1) * wMax := by
              intro z hz bz r hr
              rw [combinePseudoChild_eq_foldl] at hr
              have houter : ∀ (ys : List ℕ) (init : Option ℕ), (∀ y1 ∈ ys, y1 ≤ z) →
                  optLe ((sz + cTree.size - 1) * wMax) init →
                  optLe ((sz + cTree.size - 1) * wMax) (ys.foldl (fun best y1 =>
                    (List.range (effWeight P w cTree.root + 1)).foldl (fun best2 z1 =>
                      let rT := addOptNat (accFn y1 bz)
                        (addOptNat (edgeRev (decide (⟨u0, hu⟩ ∈ P)) (decide (cTree.root ∈ P))
                          (z - y1) (effWeight P w cTree.root - z1) bz true)
                          (pseudoDPRec edgeRev P w cTree z1 true))
                      let rF := addOptNat (accFn y1 bz)
                        (addOptNat (edgeRev (decide (⟨u0, hu⟩ ∈ P)) (decide (cTree.root ∈ P))
                          (z - y1) (effWeight P w cTree.root - z1) bz false)
                          (pseudoDPRec edgeRev P w cTree z1 false))
                      maxOptNat best2 (maxOptNat rT rF)) best) init) := by
                intro ys
                induction ys with
                | nil => intro init _ h; exact h
                | cons y1 yrest ihY =>
                  intro init hys hinit
                  apply ihY _ (fun y' hy' => hys y' (List.mem_cons_of_mem _ hy'))
                  have hy1 : y1 ≤ z := hys y1 List.mem_cons_self
                  have hinner : ∀ (zs : List ℕ) (init2 : Option ℕ),
                      (∀ z1 ∈ zs, z1 ≤ effWeight P w cTree.root) →
                      optLe ((sz + cTree.size - 1) * wMax) init2 →
                      optLe ((sz + cTree.size - 1) * wMax) (zs.foldl (fun best2 z1 =>
                        let rT := addOptNat (accFn y1 bz)
                          (addOptNat (edgeRev (decide (⟨u0, hu⟩ ∈ P)) (decide (cTree.root ∈ P))
                            (z - y1) (effWeight P w cTree.root - z1) bz true)
                            (pseudoDPRec edgeRev P w cTree z1 true))
                        let rF := addOptNat (accFn y1 bz)
                          (addOptNat (edgeRev (decide (⟨u0, hu⟩ ∈ P)) (decide (cTree.root ∈ P))
                            (z - y1) (effWeight P w cTree.root - z1) bz false)
                            (pseudoDPRec edgeRev P w cTree z1 false))
                        maxOptNat best2 (maxOptNat rT rF)) init2) := by
                    intro zs
                    induction zs with
                    | nil => intro init2 _ h2; exact h2
                    | cons z1 zrest ihZ =>
                      intro init2 hzs hinit2
                      apply ihZ _ (fun z' hz' => hzs z' (List.mem_cons_of_mem _ hz'))
                      have hz1 : z1 ≤ effWeight P w cTree.root := hzs z1 List.mem_cons_self
                      have hbr (bc1 : Bool) : optLe ((sz + cTree.size - 1) * wMax)
                          (addOptNat (accFn y1 bz)
                            (addOptNat (edgeRev (decide (⟨u0, hu⟩ ∈ P)) (decide (cTree.root ∈ P))
                              (z - y1) (effWeight P w cTree.root - z1) bz bc1)
                              (pseudoDPRec edgeRev P w cTree z1 bc1))) := by
                        intro rv hrv
                        cases ha : accFn y1 bz with
                        | none => simp [ha, addOptNat_none_left] at hrv
                        | some r1 =>
                          cases he : edgeRev (decide (⟨u0, hu⟩ ∈ P)) (decide (cTree.root ∈ P))
                              (z - y1) (effWeight P w cTree.root - z1) bz bc1 with
                          | none => simp [ha, he, addOptNat_none_left, addOptNat_none_right] at hrv
                          | some rE =>
                            cases hc2 : pseudoDPRec edgeRev P w cTree z1 bc1 with
                            | none => simp [ha, he, hc2, addOptNat_none_right] at hrv
                            | some r2 =>
                              simp only [ha, he, hc2, addOptNat_some, Option.some.injEq] at hrv
                              have h1 := hBound y1 (le_trans hy1 hz) bz r1 ha
                              have hE := edgeRev_le_of_eq_some he
                              have hELe : rE ≤ wMax := le_trans hE (max_le (by omega) (by omega))
                              have h2 := pseudoDPRec_val_le P w wMax cTree
                                (fun v _ hvP => hwBound v hvP) z1 (le_trans hz1 hwcLe) bc1 r2 hc2
                              have hsumEq : (sz - 1) * wMax + wMax + (cTree.size - 1) * wMax =
                                  (sz + cTree.size - 1) * wMax := by
                                have h1' : sz - 1 + 1 + (cTree.size - 1) = sz + cTree.size - 1 := by
                                  omega
                                calc (sz - 1) * wMax + wMax + (cTree.size - 1) * wMax
                                    = (sz - 1 + 1 + (cTree.size - 1)) * wMax := by ring
                                  _ = (sz + cTree.size - 1) * wMax := by rw [h1']
                              omega
                      exact optLe_maxOptNat hinit2 (optLe_maxOptNat (hbr true) (hbr false))
                  exact hinner _ init (fun z1 hz1 => by rw [List.mem_range] at hz1; omega) hinit
              exact houter _ none (fun y1 hy1 => by rw [List.mem_range] at hy1; omega)
                (optLe_none _) r hr
            simp only [List.foldl_cons, List.pmap_cons]
            exact ihL (fun d hd => hl d (List.mem_cons_of_mem _ hd)) (sz + cTree.size) _ _
              (by omega) (by omega) hstepEq hstepBound y hy b'
        rw [computeVertexTable_eq_children_foldl, pseudoDPRec_node]
        have hbaseEq : ∀ y ≤ wMax, ∀ b',
            getTab (pseudoDPBaseTable wMax) y b' = pseudoDPBase y b' :=
          fun y hy b' => getTab_pseudoDPBaseTable wMax hy b'
        have hbaseBound : ∀ y ≤ wMax, ∀ b' r,
            pseudoDPBase y b' = some r → r ≤ (1 - 1) * wMax := by
          intro y _ b' r hr
          rw [pseudoDPBase_eq_ite] at hr
          split at hr
          · cases hr
          · cases hr; simp
        exact hfoldEq cs (fun _ h => h) 1 (pseudoDPBaseTable wMax) pseudoDPBase le_rfl hTreeSize
          hbaseEq hbaseBound x hx b
  have hne : ord ≠ [] := bfsOrder_ne_nil_of_isTreeBool ht
  set r0 := ord.head hne
  have hr0Ord : r0 ∈ ord := List.head_mem hne
  have hr0Vert : r0 ∈ inst.graph.vertices := hsub r0 hr0Ord
  have hheadD : ord.headD 0 = r0 := by
    cases h : ord with
    | nil => exact absurd h hne
    | cons a _ => simp [r0, h]
  have hwrLe : effWeightCap inst wMax r0 ≤ wMax := by
    by_cases hrM : r0 ∈ inst.priceable
    · rw [effWeightCap_of_mem hrM]; exact Nat.zero_le _
    · rw [effWeightCap_of_notMem hrM]; exact Nat.min_le_left _ _
  have hwrEq : effWeightCap inst wMax r0 = effWeight P w (buildRootedTree inst.graph ht).root := by
    rw [buildRootedTree_eq, buildRootedTreeAux_root]
    exact effWeightCap_eq_effWeight inst ⟨r0, hr0Vert⟩
  have hrootEval (b : Bool) :
      getTab (lookupDPTable (pseudoDPAllTables inst wMax) r0) (effWeightCap inst wMax r0) b =
      pseudoDPRec edgeRev P w (buildRootedTree inst.graph ht)
        (effWeight P w (buildRootedTree inst.graph ht).root) b := by
    rw [← hwrEq, buildRootedTree_eq]
    have h0 := hstepInv ord.reverse.length le_rfl r0
      (by rw [List.take_length]; exact List.mem_reverse.mpr hr0Ord)
      hr0Vert ord.length (Nat.sub_le _ _) (effWeightCap inst wMax r0) hwrLe b
    rw [pseudoDPAllTables_eq_foldl]
    simpa only [List.take_length] using h0
  rw [pseudoDPValList_eq_max, pseudoDPVal_eq_max]
  dsimp only
  rw [hheadD, hrootEval true, hrootEval false]

/-- Soundness and completeness of the unary-padded decider `pseudoDPDecidePadded`. -/
theorem pseudoDPDecidePadded_eq_true_iff (inst : StackelbergVCTreeInstance) :
    pseudoDPDecidePadded (inst, maxFixedWeight inst) = true ↔ inst ∈ StackelbergVCTree := by
  rw [pseudoDPDecidePadded_eq_ite]
  rw [mem_StackelbergVCTree_iff]
  by_cases htree : isTreeBool inst.graph = true
  · have hTreeProp : inst.graph.induced.IsTree := (isTreeBool_eq_true_iff inst.graph).mp htree
    simp only [htree, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hTreeProp, true_and]
    by_cases hadj : hasAdjPriceableBool inst = true
    · simp only [hadj, ↓reduceIte, true_iff]
      obtain ⟨u, v, huP, hvP, huv⟩ := (hasAdjPriceableBool_eq_true_iff inst).mp hadj
      rw [optRev_eq_top_of_adj_priceable huP hvP huv]
      exact WithBot.coe_le_coe.mpr le_top
    · have hadjF : hasAdjPriceableBool inst = false := Bool.eq_false_iff.mpr hadj
      simp only [hadjF, Bool.false_eq_true, ↓reduceIte]
      have hInd := isIndepSet_of_hasAdjPriceableBool_false hadjF
      have hval := pseudoDPValList_eq_pseudoDPVal inst htree
      have hopt := pseudoDPVal_eq_optRev (buildRootedTree_isRootingOf inst.graph htree)
        inst.toPriceable hInd (fun v => weightLookup inst.weights v.1)
      have htoW : (fun v : {x // x ∈ inst.graph.vertices} =>
          ((weightLookup inst.weights v.1 : ℕ) : ℝ≥0)) = inst.toWeight :=
        funext fun v => (StackelbergVCTreeInstance.toWeight_apply inst v).symm
      rw [htoW] at hopt
      rw [hval, ← hopt]
      cases pseudoDPVal edgeRev inst.toPriceable (fun v => weightLookup inst.weights v.1)
          (buildRootedTree inst.graph htree) with
      | none =>
        simp only [optNatToWithBot_none, Bool.false_eq_true, false_iff]
        intro hle
        exact WithBot.not_coe_le_bot _ hle
      | some r =>
        simp only [optNatToWithBot_some, decide_eq_true_eq]
        constructor
        · intro hle
          exact WithBot.coe_le_coe.mpr (ENNReal.coe_le_coe.mpr (Nat.cast_le.mpr hle))
        · intro hle
          exact Nat.cast_le.mp (ENNReal.coe_le_coe.mp (WithBot.coe_le_coe.mp hle))
  · have htreeF : isTreeBool inst.graph = false := Bool.eq_false_iff.mpr htree
    have hNotTree : ¬inst.graph.induced.IsTree := fun h =>
      htree ((isTreeBool_eq_true_iff inst.graph).mpr h)
    simp [htreeF, hNotTree]

/-- **FPT membership parameterized by `w_max`** (Abstract, line 108 & Section 5 of
`arXiv:2607.16078`): Stackelberg Vertex Cover on trees is fixed-parameter tractable when
parameterized by the maximum fixed-price vertex weight `maxFixedWeight`. -/
theorem stackelbergVC_mem_FPT_maxWeight :
    StackelbergVCTree ∈ FPT encStackelbergVCTreeInstance maxFixedWeight := by
  have hpad : ComputableInFPTTime (fun inst => (inst, maxFixedWeight inst))
      encStackelbergVCTreeInstance (encPair encStackelbergVCTreeInstance encUnary) maxFixedWeight :=
    computableInFPTTime_pair_unary_of_poly computableInPolyTime_maxFixedWeight (F := id)
      (fun _ => le_rfl)
  exact mem_FPT_of_polyTime_padded hpad computableInPolyTime_pseudoDPDecidePadded
    (fun inst => (pseudoDPDecidePadded_eq_true_iff inst).symm)

end CorrectnessAndFPT

end Papers.arxiv_2607_16078
