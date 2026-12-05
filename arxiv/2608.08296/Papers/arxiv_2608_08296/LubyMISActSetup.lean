module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08296.LubyMISExt
public import Papers.arxiv_2608_08296.LubyColoringCompactGraph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Strict-CREW Property (A2) Setup for Maximal Independent Set

This module implements the first two stages of `misExtendActProg`, the strict-CREW Property (A2)
active-subgraph reduction for Maximal Independent Set (**Corollary~\ref{cor:mis-linear}**,
`main.tex` L472–477):

1. `misExtendActAliveProg`: evaluates `misVertexCutProg` in parallel for every `v ∈ W_act`,
   recording `alive[i] = 1` iff `v` has no neighbor in `U ∩ M`.
2. `misExtendActIndexProg`: filters `W_act` to the surviving vertices `W_surv` (`origId[0..n')`)
   and populates `statusArr` on `W_act` and `posArr` on `W_surv` via zero-length allocations plus
   injective `parWrite`s (strict CREW, `O(|W_act|)` work).

## Main definitions

- `misAlivePred`: Boolean survival predicate on `0..hi-lo-1` for `W_act` against `(U, solArr)`.
- `misSurvEmb`: order-preserving embedding of surviving active vertices `Fin n'` into `Fin n`.
- `misExtendActAliveProg`, `misExtendActIndexProg`: strict-CREW Stages 1–2.

## Main results

- `misSurvEmb_degree_eq_sum`: exact surviving internal degree identity in terms of `statusArr`.
- `misSurvEmb_bounds`: `n' ≤ |W_act|` and `|E(H)| ≤ inducedEdgeCount G W_act`.
- `eval_misExtendActAliveProg`, `eval_misExtendActIndexProg`: exact strict-CREW PRAM specifications.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Surviving Active-Vertex Embedding and Degree/Edge Accounting -/

/-- Boolean survival predicate on active-slice positions `i < hi - lo`: `true` iff `actData[lo+i]`
has no neighbor in `U` with `solArr[u] ≠ 0`. -/
@[expose] def misAlivePred {n lo hi : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (mem : Mem) (actData solArr : ArrId) (i : ℕ) : Bool :=
  decide (i < hi - lo ∧
    ∀ u ∈ U, ∀ hv : mem actData (lo + i) < n,
      G.Adj ⟨mem actData (lo + i), hv⟩ u → mem solArr u.1 = 0)

/-- Order-preserving embedding of the surviving active vertices `Fin n'` into `Fin n`. -/
@[expose] def misSurvEmb {w n lo hi : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U W_act : Finset (Fin n)} {mem : Mem} {adjOff adjData leftDel rightDel actData solArr : ArrId}
    (hCut : OrderedCutAccess G w U W_act mem adjOff adjData leftDel rightDel actData lo hi)
    (q : Fin (filterCount (misAlivePred (hi := hi) (lo := lo) G U mem actData solArr) (hi - lo))) :
    Fin n :=
  let P := misAlivePred (hi := hi) (lo := lo) G U mem actData solArr
  let idx := (dropEmb P (hi - lo) q).1
  ⟨mem actData (lo + idx), hCut.list_lt (lo + idx) (by omega)
    (by have := (dropEmb P (hi - lo) q).isLt; have := hCut.slice_le; omega)⟩

/-- Every surviving vertex belongs to `W_act` and has no selected neighbor in `U`. -/
theorem misSurvEmb_spec {w n lo hi : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U W_act : Finset (Fin n)} {mem : Mem} {adjOff adjData leftDel rightDel actData solArr : ArrId}
    (hCut : OrderedCutAccess G w U W_act mem adjOff adjData leftDel rightDel actData lo hi)
    (q : Fin (filterCount (misAlivePred (hi := hi) (lo := lo) G U mem actData solArr) (hi - lo))) :
    misSurvEmb (solArr := solArr) hCut q ∈ W_act ∧
    ∀ u ∈ U, G.Adj (misSurvEmb (solArr := solArr) hCut q) u → mem solArr u.1 = 0 := by
  let P := misAlivePred (hi := hi) (lo := lo) G U mem actData solArr
  have hP : P (dropEmb P (hi - lo) q).1 = true := dropEmb_pred P (hi - lo) q
  have hLt := (dropEmb P (hi - lo) q).isLt
  have hSl := hCut.slice_le
  simp only [P, misAlivePred, decide_eq_true_eq] at hP
  refine ⟨(hCut.list_mem _).mpr ⟨lo + (dropEmb P (hi - lo) q).1, by omega, by omega, rfl⟩,
    fun u huU hadj ↦ hP.2 u huU _ hadj⟩

/-- `misSurvEmb` is injective. -/
theorem misSurvEmb_injective {w n lo hi : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U W_act : Finset (Fin n)} {mem : Mem} {adjOff adjData leftDel rightDel actData solArr : ArrId}
    (hCut : OrderedCutAccess G w U W_act mem adjOff adjData leftDel rightDel actData lo hi) :
    Function.Injective (misSurvEmb (solArr := solArr) hCut) := by
  intro q₁ q₂ hEq
  let P := misAlivePred (hi := hi) (lo := lo) G U mem actData solArr
  have hSl := hCut.slice_le
  have h1 := (dropEmb P (hi - lo) q₁).isLt
  have h2 := (dropEmb P (hi - lo) q₂).isLt
  have hVal : mem actData (lo + (dropEmb P (hi - lo) q₁).1) =
      mem actData (lo + (dropEmb P (hi - lo) q₂).1) := congrArg Fin.val hEq
  have hIdx := hCut.list_nodup _ _ (by omega) (by omega) (by omega) (by omega) hVal
  exact dropEmb_injective P (hi - lo) (Fin.ext (by omega))

/-- Exact characterization of the range of `misSurvEmb`. -/
theorem mem_range_misSurvEmb_iff {w n lo hi : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U W_act : Finset (Fin n)} {mem : Mem} {adjOff adjData leftDel rightDel actData solArr : ArrId}
    (hCut : OrderedCutAccess G w U W_act mem adjOff adjData leftDel rightDel actData lo hi)
    (v : Fin n) :
    (∃ q, misSurvEmb (solArr := solArr) hCut q = v) ↔
      v ∈ W_act ∧ ∀ u ∈ U, G.Adj v u → mem solArr u.1 = 0 := by
  let P := misAlivePred (hi := hi) (lo := lo) G U mem actData solArr
  have hSl := hCut.slice_le
  constructor
  · rintro ⟨q, rfl⟩; exact misSurvEmb_spec (solArr := solArr) hCut q
  · rintro ⟨hvW, hNo⟩
    rcases (hCut.list_mem v).mp hvW with ⟨idx, h1, h2, hEq⟩
    have hiLt : idx - lo < hi - lo := by omega
    have hlo : lo + (idx - lo) = idx := by omega
    have hPi : P (idx - lo) = true := by
      simp only [P, misAlivePred, decide_eq_true_eq]
      refine ⟨hiLt, fun u huU hv hadj ↦ ?_⟩
      have hV : (⟨mem actData (lo + (idx - lo)), hv⟩ : Fin n) = v :=
        Fin.ext (by dsimp only; rw [hlo]; exact hEq)
      exact hNo u huU (hV ▸ hadj)
    refine ⟨⟨filterCount P (idx - lo), filterCount_lt_of_true hiLt hPi⟩, Fin.ext ?_⟩
    change mem actData (lo + (dropEmb P (hi - lo) _).1) = v.1
    rw [dropEmb_filterCount P hiLt hPi, hlo, hEq]

/-- Cardinality, edge count, and degree-sum bounds for the surviving induced subgraph
`H = G.comap (misSurvEmb hCut)`. -/
theorem misSurvEmb_bounds {w n lo hi : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U W_act : Finset (Fin n)} {mem : Mem} {adjOff adjData leftDel rightDel actData solArr : ArrId}
    (hCut : OrderedCutAccess G w U W_act mem adjOff adjData leftDel rightDel actData lo hi) :
    let P := misAlivePred (hi := hi) (lo := lo) G U mem actData solArr
    let n' := filterCount P (hi - lo)
    let emb := misSurvEmb (solArr := solArr) hCut
    let H := G.comap emb
    hi - lo = W_act.card ∧
    n' ≤ W_act.card ∧
    H.edgeFinset.card ≤ inducedEdgeCount G W_act ∧
    ∑ q : Fin n', (1 + G.degree (emb q)) ≤ ∑ v ∈ W_act, (1 + G.degree v) := by
  intro P n' emb H
  have hSl := hCut.slice_le
  have hCard : hi - lo = W_act.card := by
    rw [← Nat.card_Ico lo hi]
    refine Finset.card_bij
      (fun idx hi' ↦ (⟨mem actData idx,
        hCut.list_lt idx (Finset.mem_Ico.mp hi').1 (Finset.mem_Ico.mp hi').2⟩ : Fin n)) ?_ ?_ ?_
    · intro idx hi'
      rcases Finset.mem_Ico.mp hi' with ⟨h1, h2⟩
      exact (hCut.list_mem _).mpr ⟨idx, h1, h2, rfl⟩
    · intro i₁ h1 i₂ h2 hEq
      rcases Finset.mem_Ico.mp h1 with ⟨a1, b1⟩
      rcases Finset.mem_Ico.mp h2 with ⟨a2, b2⟩
      exact hCut.list_nodup i₁ i₂ a1 b1 a2 b2 (congrArg Fin.val hEq)
    · intro v hvW
      rcases (hCut.list_mem v).mp hvW with ⟨idx, h1, h2, hEq⟩
      exact ⟨idx, Finset.mem_Ico.mpr ⟨h1, h2⟩, Fin.ext hEq⟩
  have hn'Le : n' ≤ W_act.card := by rw [← hCard]; exact filterCount_le P (hi - lo)
  have hInj := misSurvEmb_injective (solArr := solArr) hCut
  let W_surv : Finset (Fin n) := Finset.univ.image emb
  have hSub : W_surv ⊆ W_act := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩
    exact (misSurvEmb_spec (solArr := solArr) hCut q).1
  have hDegEq : ∀ q : Fin n', H.degree q = inducedDeg G W_surv (emb q) := fun q ↦ by
    rw [← H.card_neighborFinset_eq_degree, inducedDeg_eq_card_filter]
    refine Finset.card_bij (fun q' _ ↦ emb q') ?_ ?_ ?_
    · intro q' hq'
      rw [SimpleGraph.mem_neighborFinset] at hq'
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem emb (Finset.mem_univ q'), hq'⟩
    · intro _ _ _ _ hEq; exact hInj hEq
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huS, hadj⟩
      rcases Finset.mem_image.mp huS with ⟨q', _, rfl⟩
      exact ⟨q', (SimpleGraph.mem_neighborFinset H q q').mpr hadj, rfl⟩
  have hEdgeEq : H.edgeFinset.card = inducedEdgeCount G W_surv := by
    have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges H
    have h2 := two_mul_inducedEdgeCount G W_surv
    have hSum : ∑ q : Fin n', H.degree q = ∑ v ∈ W_surv, inducedDeg G W_surv v := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hInj h)]
      exact Finset.sum_congr rfl fun q _ ↦ hDegEq q
    have hEq2 : 2 * H.edgeFinset.card = 2 * inducedEdgeCount G W_surv := by
      rw [← h1, hSum, ← h2]
    omega
  have hEdgeLe : H.edgeFinset.card ≤ inducedEdgeCount G W_act :=
    hEdgeEq.symm ▸ inducedEdgeCount_mono G hSub
  have hSumLe : ∑ q : Fin n', (1 + G.degree (emb q)) ≤ ∑ v ∈ W_act, (1 + G.degree v) := by
    rw [← Finset.sum_image (f := fun v ↦ 1 + G.degree v) (fun a _ b _ h ↦ hInj h)]
    exact Finset.sum_le_sum_of_subset hSub
  exact ⟨hCard, hn'Le, hEdgeLe, hSumLe⟩

/-- Surviving degree `H.degree q` equals the sum of `statusArr[adjData[leftDel[v] + t]]` over
`t < rightDel[v] - leftDel[v]`. -/
theorem misSurvEmb_degree_eq_sum {w n lo hi : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U W_act : Finset (Fin n)} {mem : Mem} {adjOff adjData leftDel rightDel actData solArr : ArrId}
    (hCut : OrderedCutAccess G w U W_act mem adjOff adjData leftDel rightDel actData lo hi)
    (status : ℕ → ℕ)
    (hStat : ∀ v ∈ W_act, status v.1 =
      if ∀ u ∈ U, G.Adj v u → mem solArr u.1 = 0 then 1 else 0)
    (q : Fin (filterCount (misAlivePred (hi := hi) (lo := lo) G U mem actData solArr) (hi - lo))) :
    let emb := misSurvEmb (solArr := solArr) hCut
    let H := G.comap emb
    let v := emb q
    H.degree q = ∑ t ∈ Finset.range (mem rightDel v.1 - mem leftDel v.1),
      status (mem adjData (mem leftDel v.1 + t)) := by
  intro emb H v
  have hvW : v ∈ W_act := (misSurvEmb_spec (solArr := solArr) hCut q).1
  have hdb := hCut.del_bounds v
  have hInj := misSurvEmb_injective (solArr := solArr) hCut
  let intDeg := mem rightDel v.1 - mem leftDel v.1
  let Pnbr : ℕ → Bool := fun t ↦
    decide (t < intDeg ∧ status (mem adjData (mem leftDel v.1 + t)) = 1)
  have hSumCard : ∑ t ∈ Finset.range intDeg, status (mem adjData (mem leftDel v.1 + t)) =
      ((Finset.range intDeg).filter
        fun t ↦ status (mem adjData (mem leftDel v.1 + t)) = 1).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hti := Finset.mem_range.mp ht
    have hInt := (hCut.internal_mem v hvW (mem leftDel v.1 + t) (by omega) (by omega)).mp
      ⟨by omega, by omega⟩
    have hSt := hStat ⟨mem adjData (mem leftDel v.1 + t), hInt.1⟩ hInt.2
    dsimp only at hSt; rw [hSt]
    by_cases hA : ∀ u ∈ U, G.Adj ⟨mem adjData (mem leftDel v.1 + t), hInt.1⟩ u →
        mem solArr u.1 = 0 <;> simp [hA]
  have hEx : ∀ t ∈ (Finset.range intDeg).filter (fun t ↦
        status (mem adjData (mem leftDel v.1 + t)) = 1),
      ∃ q' : Fin (filterCount (misAlivePred (hi := hi) (lo := lo) G U mem actData solArr)
        (hi - lo)),
        (emb q').1 = mem adjData (mem leftDel v.1 + t) ∧ G.Adj v (emb q') := fun t ht ↦ by
    have hti := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have hInt := (hCut.internal_mem v hvW (mem leftDel v.1 + t) (by omega) (by omega)).mp
      ⟨by omega, by omega⟩
    have hSt := hStat ⟨mem adjData (mem leftDel v.1 + t), hInt.1⟩ hInt.2
    have hEq1 := (Finset.mem_filter.mp ht).2
    dsimp only at hSt; rw [hSt] at hEq1
    have hNoU : ∀ u ∈ U, G.Adj ⟨mem adjData (mem leftDel v.1 + t), hInt.1⟩ u →
        mem solArr u.1 = 0 := by
      by_contra hNot; simp [hNot] at hEq1
    rcases (mem_range_misSurvEmb_iff (solArr := solArr) hCut
        ⟨mem adjData (mem leftDel v.1 + t), hInt.1⟩).mpr ⟨hInt.2, hNoU⟩ with ⟨q', hq'⟩
    refine ⟨q', congrArg Fin.val hq', ?_⟩
    have hadj := (hCut.csr.adj_mem v (mem leftDel v.1 + t) (by omega) (by omega)).2
    exact (show emb q' = ⟨mem adjData (mem leftDel v.1 + t), hInt.1⟩ from hq') ▸ hadj
  rw [hSumCard, ← H.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun t ht ↦ Classical.choose (hEx t ht)) ?_ ?_ ?_
  · intro t ht
    rw [SimpleGraph.mem_neighborFinset]
    exact (Classical.choose_spec (hEx t ht)).2
  · intro t₁ ht₁ t₂ ht₂ hEq
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1
    have hS1 := (Classical.choose_spec (hEx t₁ ht₁)).1
    have hS2 := (Classical.choose_spec (hEx t₂ ht₂)).1
    have hAdjEq : mem adjData (mem leftDel v.1 + t₁) = mem adjData (mem leftDel v.1 + t₂) :=
      hS1.symm.trans ((congrArg (fun x ↦ (emb x).1) hEq).trans hS2)
    have hPosEq := hCut.csr.adj_nodup v _ _ (by omega) (by omega) (by omega) (by omega) hAdjEq
    omega
  · intro q' hq'
    rw [SimpleGraph.mem_neighborFinset] at hq'
    have hadj : G.Adj v (emb q') := hq'
    rcases hCut.csr.exists_pos_of_adj hadj with ⟨j, hj1, hj2, hjd⟩
    have hq'S := misSurvEmb_spec (solArr := solArr) hCut q'
    have hIntJ : mem leftDel v.1 ≤ j ∧ j < mem rightDel v.1 :=
      (hCut.internal_mem v hvW j hj1 hj2).mpr
        ⟨hjd.symm ▸ (emb q').isLt, by simpa [hjd] using hq'S.1⟩
    set t := j - mem leftDel v.1
    have htLt : t < intDeg := by omega
    have hjt : mem leftDel v.1 + t = j := by omega
    have hSt1 : status (mem adjData (mem leftDel v.1 + t)) = 1 := by
      rw [hjt, hjd, hStat (emb q') hq'S.1]
      dsimp only [emb]; exact ite_eq_left_iff.mpr fun h ↦ absurd hq'S.2 h
    have htMem : t ∈ (Finset.range intDeg).filter
        (fun t ↦ status (mem adjData (mem leftDel v.1 + t)) = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htLt, hSt1⟩
    refine ⟨t, htMem, ?_⟩
    apply hInj; apply Fin.ext
    exact (Classical.choose_spec (hEx t htMem)).1.trans (by rw [hjt, hjd])

/-! ### Stage 1: Cut-Dominance Flags (`misExtendActAliveProg`) -/

/-- Stage 1 of `misExtendActProg`: copies `actData[lo..hi)` to `arr 6` and computes survival flags
`alive[0..k)` in `arr 7` via `misVertexCutProg` in strict CREW.
Inputs: `env 0..2 = [n, lo, hi]`, `arr 0..5 = [adjOff, adjData, leftDel, rightDel, actData, sol]`.
Outputs: `env 3 = k`, `arr 6 = actSlice`, `arr 7 = alive`. -/
def misExtendActAliveProg : PRAMProg :=
  .seq (.setReg 3 (.sub (.reg 2) (.reg 1))) <|
  .seq (.allocFill 6 15 (.reg 3) (.load 4 (.add (.reg 1) (.reg 15)))) <|
  .seq (.allocFill 7 15 (.reg 3) (.const 0)) <|
  .parFor 10 (.reg 3)
    (.seq (.setReg 11 (.load 6 (.reg 10))) <|
     .seq (.call [.reg 11] [0, 1, 2, 5] [12] [] misVertexCutProg) <|
     .parWrite 15 (.const 1) (.const 1) 7 (.reg 10) (.reg 12))

/-- Exact strict-CREW specification of `misExtendActAliveProg`. -/
theorem eval_misExtendActAliveProg {w n lo hi : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U W_act : Finset (Fin n)} {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 64 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (he1 : s.env 1 = lo) (he2 : s.env 2 = hi)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCut : OrderedCutAccess G w U W_act s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      (s.arrEnv 3) (s.arrEnv 4) lo hi)
    (hSol01 : ∀ u : Fin n, s.mem (s.arrEnv 5) u.1 ≤ 1) :
    let k := hi - lo
    let P := misAlivePred (hi := hi) (lo := lo) G U s.mem (s.arrEnv 4) (s.arrEnv 5)
    ∃ s4 W D R T,
      Eval .crew w misExtendActAliveProg s s4 W D R T ∧
      s4.scope = s.scope ∧ s4.nextArr = s.nextArr + 3 ∧
      s4.env 3 = k ∧
      (∀ r ∈ [0, 1, 2, 3, 4, 5], s4.arrEnv r = s.arrEnv r) ∧
      (∀ r ∈ [6, 7], AllocUnder s.scope s.nextArr (s4.arrEnv r) ∧
        ¬ AllocUnder s4.scope s4.nextArr (s4.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j) ∧
      (∀ i < k, s4.mem (s4.arrEnv 6) i = s.mem (s.arrEnv 4) (lo + i)) ∧
      (∀ i < k, s4.mem (s4.arrEnv 7) i = if P i then 1 else 0) ∧
      W ≤ 500 * (∑ v ∈ W_act, (1 + G.degree v) + 1) ∧
      D ≤ 200 * (Nat.clog 2 (n + 2) + 1) + 50 := by
  intro k P
  have hSl := hCut.slice_le
  -- Step 1: `reg 3 := hi - lo`
  let s1 := s.setReg 3 k
  have hE1 : Eval .crew w (.setReg 3 (.sub (.reg 2) (.reg 1))) s s1 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_sub (WExpr.fits_reg (by rw [he2]; omega)) (WExpr.fits_reg (by rw [he1]; omega)))
      (by simp [he1, he2, k]) (by funext q; rfl)
  -- Step 2: `arr 6 := allocFill k (actData[lo + i])`
  have hs1E1 : s1.env 1 = lo := by simp [s1, he1]
  have hs1E3 : s1.env 3 = k := by simp [s1]
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 6) (var := 15)
      (lenExpr := .reg 3) (initExpr := .load 4 (.add (.reg 1) (.reg 15))) (s := s1)
      (WExpr.fits_reg (by rw [hs1E3]; omega))
      (fun i hi' ↦ by
        have hik : i < k := by simpa [hs1E3] using hi'
        have hvLt := hCut.list_lt (lo + i) (by omega) (by omega)
        exact ⟨by omega, WExpr.fits_load
          (WExpr.fits_add (WExpr.fits_reg (by simp [hs1E1]; omega))
            (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self,
                Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hs1E1]; omega))
          (by simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
              Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hs1E1]
              change s.mem (s.arrEnv 4) (lo + i) < 2 ^ w; omega)⟩) with
    ⟨mem2, hE2, hW2, hO2⟩
  set s2 : PRAMState :=
    { s1 with
      mem := mem2
      arrEnv := Function.update s1.arrEnv 6 (s1.nextArr :: s1.scope)
      nextArr := s1.nextArr + 1 }
  have hs2A6 : s2.arrEnv 6 = s.nextArr :: s.scope := by simp [s2, s1]
  have hs2A05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], s2.arrEnv r = s.arrEnv r := fun r hr ↦ by
    have hne : r ≠ 6 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
    simp [s2, hne, s1]
  have hs2Pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ hO2 aid j (Or.inl (AllocUnder.ne_of_not hNA (AllocUnder.self _ _)))
  have hs2Slice : ∀ i < k, s2.mem (s2.arrEnv 6) i = s.mem (s.arrEnv 4) (lo + i) := fun i hi' ↦ by
    change mem2 (s2.arrEnv 6) i = _
    rw [hs2A6, show s.nextArr :: s.scope = s1.nextArr :: s1.scope from rfl,
      hW2 i (by simpa [hs1E3] using hi')]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
        Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hs1E1]; rfl
  -- Step 3: `arr 7 := allocFill k 0`
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 7) (var := 15)
      (lenExpr := .reg 3) (initExpr := .const 0) (s := s2)
      (WExpr.fits_reg (by change s1.env 3 < 2 ^ w; rw [hs1E3]; omega))
      (fun i hi' ↦ by
        have hik : i < k := by simpa [s2, hs1E3] using hi'
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with
    ⟨mem3, hE3, _, hO3⟩
  set s3 : PRAMState :=
    { s2 with
      mem := mem3
      arrEnv := Function.update s2.arrEnv 7 (s2.nextArr :: s2.scope)
      nextArr := s2.nextArr + 1 }
  have hs3Sc : s3.scope = s.scope := rfl
  have hs3Nx : s3.nextArr = s.nextArr + 2 := rfl
  have hs3A6 : s3.arrEnv 6 = s.nextArr :: s.scope := by simp [s3, hs2A6]
  have hs3A7 : s3.arrEnv 7 = (s.nextArr + 1) :: s.scope := by simp [s3, s2, s1]
  have hs3A05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], s3.arrEnv r = s.arrEnv r := fun r hr ↦ by
    have hne : r ≠ 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
    simp [s3, hne, hs2A05 r hr]
  have hs3Pres2 : ∀ aid j, aid ≠ (s.nextArr + 1) :: s.scope → s3.mem aid j = s2.mem aid j :=
    fun aid j hne ↦ hO3 aid j (Or.inl hne)
  have hs3Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs3Pres2 aid j
        (AllocUnder.ne_of_not hNA (AllocUnder.mono (by omega) (AllocUnder.self _ _)))).trans
        (hs2Pres aid j hNA)
  have hs3Slice : ∀ i < k, s3.mem (s3.arrEnv 6) i = s.mem (s.arrEnv 4) (lo + i) := fun i hi' ↦ by
    rw [hs3A6, hs3Pres2 _ i (by intro h; injection h with h1; omega), ← hs2A6]
    exact hs2Slice i hi'
  have hCut3 : OrderedCutAccess G w U W_act s3.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      (s.arrEnv 3) (s.arrEnv 4) lo hi := by
    have h0 := fun j ↦ hs3Pres0 _ j (hFresh 0 (by decide))
    have h1 := fun j ↦ hs3Pres0 _ j (hFresh 1 (by decide))
    have h2 := fun j ↦ hs3Pres0 _ j (hFresh 2 (by decide))
    have h3 := fun j ↦ hs3Pres0 _ j (hFresh 3 (by decide))
    have h4 := fun j ↦ hs3Pres0 _ j (hFresh 4 (by decide))
    exact ⟨hCut.disj,
      ⟨by rw [h0 0]; exact hCut.csr.off_zero,
       fun v ↦ by rw [h0 _, h0 _]; exact hCut.csr.off_succ v,
       by rw [h0 _]; exact hCut.csr.total_lt, hCut.csr.n_lt,
       fun v j a b ↦ by rw [h0] at a b; rw [h1 _]; exact hCut.csr.adj_mem v j a b,
       fun v j₁ j₂ a b c d e ↦ by
         rw [h0] at a b c d; rw [h1 j₁, h1 j₂] at e; exact hCut.csr.adj_nodup v j₁ j₂ a b c d e⟩,
      fun v ↦ by rw [h0 _, h2 _, h3 _, h0 _]; exact hCut.del_bounds v,
      hCut.slice_le,
      fun p a b ↦ by rw [h4 _]; exact hCut.list_lt p a b,
      fun p₁ p₂ a b c d e ↦ by rw [h4 p₁, h4 p₂] at e; exact hCut.list_nodup p₁ p₂ a b c d e,
      fun v ↦ by simp only [h4]; exact hCut.list_mem v,
      fun v hv j a b ↦ by rw [h0] at a b; rw [h2 _, h1 _]; exact hCut.cut_mem v hv j a b,
      fun v hv j a b ↦ by rw [h0] at a b; rw [h2 _, h3 _, h1 _]; exact hCut.internal_mem v hv j a b⟩
  -- Step 4: `parFor` computing `alive[i]` via `misVertexCutProg`
  let body := PRAMProg.seq (.setReg 11 (.load 6 (.reg 10)))
    (.seq (.call [.reg 11] [0, 1, 2, 5] [12] [] misVertexCutProg)
      (.parWrite 15 (.const 1) (.const 1) 7 (.reg 10) (.reg 12)))
  let Post : ℕ → PRAMState → Prop := fun i stI ↦
    i < k → stI.mem (s3.arrEnv 7) i = if P i then 1 else 0
  let Wb : ℕ → ℕ := fun i ↦
    if hi' : i < k then
      450 * (G.degree
        ⟨s.mem (s.arrEnv 4) (lo + i), hCut.list_lt (lo + i) (by omega) (by omega)⟩ + 1)
    else 0
  let Db : ℕ → ℕ := fun _ ↦ 200 * (Nat.clog 2 (n + 2) + 1) + 30
  let Rb : ℕ → ArrId × ℕ → Prop := fun i p ↦
    p.1 ∈ [s.arrEnv 0, s.arrEnv 1, s.arrEnv 2, s.arrEnv 5, s3.arrEnv 6] ∨
    AllocUnder (i :: s3.nextArr :: s3.scope) 0 p.1
  let Tb : ℕ → ArrId × ℕ → Prop := fun i p ↦
    (p.1 = s3.arrEnv 7 ∧ p.2 = i) ∨ AllocUnder (i :: s3.nextArr :: s3.scope) 0 p.1
  rcases Eval.parFor_of_spec (mode := .crew) (w := w) (var := 10) (countExpr := .reg 3)
      (body := body) (s := s3) (WExpr.fits_reg (by change s1.env 3 < 2 ^ w; rw [hs1E3]; omega))
      Post Wb Db Rb Tb
      (fun i hi' ↦ by
        have hik : i < k := by simpa [s3, s2, hs1E3] using hi'
        have hvLt := hCut.list_lt (lo + i) (by omega) (by omega)
        let v : Fin n := ⟨s.mem (s.arrEnv 4) (lo + i), hvLt⟩
        have hvW : v ∈ W_act := (hCut.list_mem v).mpr ⟨lo + i, by omega, by omega, rfl⟩
        refine ⟨by omega, ?_⟩
        let st0 : PRAMState :=
          { s3 with
            env := Function.update s3.env 10 i
            scope := i :: s3.nextArr :: s3.scope
            nextArr := 0 }
        let st1 := st0.setReg 11 v.1
        have hSt1 : Eval .crew w (.setReg 11 (.load 6 (.reg 10))) st0 st1 2 2 _ _ :=
          Eval.setReg_eq
            (WExpr.fits_load (WExpr.fits_reg (by simp [st0]; omega))
              (by simp only [WExpr.eval_reg, st0, Function.update_self, hs3Slice i hik]; omega))
            (by simp only [WExpr.eval_reg, WExpr.eval_load, st0, Function.update_self,
                hs3Slice i hik]; rfl)
            (by funext q; rfl)
        let sc2 : PRAMState :=
          { mem := st1.mem
            env := fun q ↦ ([WExpr.reg 11].map (WExpr.eval w st1.mem st1.arrEnv st1.env)).getD q 0
            arrEnv := fun q ↦ st1.arrEnv ([0, 1, 2, 5].getD q 0)
            scope := st1.nextArr :: st1.scope
            nextArr := 0 }
        have hsc2_0 : sc2.env 0 = v.1 := by
          simp only [sc2, List.map_cons, List.map_nil, List.getD_cons_zero, WExpr.eval_reg, st1,
              PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv,
              Function.update_self]
        have hsc2A : sc2.arrEnv 0 = s.arrEnv 0 ∧ sc2.arrEnv 1 = s.arrEnv 1 ∧
            sc2.arrEnv 2 = s.arrEnv 2 ∧ sc2.arrEnv 3 = s.arrEnv 5 := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · change s3.arrEnv 0 = _; exact hs3A05 0 (by decide)
          · change s3.arrEnv 1 = _; exact hs3A05 1 (by decide)
          · change s3.arrEnv 2 = _; exact hs3A05 2 (by decide)
          · change s3.arrEnv 5 = _; exact hs3A05 5 (by decide)
        rcases eval_misVertexCutProg (w := w) (G := G) (U := U) (Wset := W_act)
            (rightDel := s.arrEnv 3) (listArr := s.arrEnv 4) (s := sc2) (v := v)
            hw (by omega) hsc2_0
            (fun r hr hA ↦ by
              have hL : AllocUnder s.scope s.nextArr (sc2.arrEnv r) :=
                AllocUnder.mono (by omega) (AllocUnder.of_parChild (AllocUnder.of_child hA))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl
              · rw [hsc2A.1] at hL; exact hFresh 0 (by decide) hL
              · rw [hsc2A.2.1] at hL; exact hFresh 1 (by decide) hL
              · rw [hsc2A.2.2.1] at hL; exact hFresh 2 (by decide) hL
              · rw [hsc2A.2.2.2] at hL; exact hFresh 5 (by decide) hL)
            (by rw [hsc2A.1, hsc2A.2.1, hsc2A.2.2.1]; exact hCut3) hvW
            (fun u ↦ by
              rw [hsc2A.2.2.2]; change s3.mem (s.arrEnv 5) u.1 ≤ 1
              rw [hs3Pres0 _ u.1 (hFresh 5 (by decide))]; exact hSol01 u) with
          ⟨sb2, W2, D2, R2, T2, hEb2, _, _, hTb2, hRb2, hBit01, hBitIff, hW2, hD2⟩
        have hCall2 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 11])
          (arrArgs := [0, 1, 2, 5]) (retRegs := [12]) (retArrs := [])
          (body := misVertexCutProg) (s := st1)
          (fun e he ↦ by
            simp only [List.mem_singleton] at he; subst he
            exact WExpr.fits_reg (by simp [st1]; omega)) hEb2
        set st2 : PRAMState :=
          { st1 with
            mem := sb2.mem
            env := writeRegs st1.env [12] ((List.range 1).map sb2.env)
            arrEnv := writeRegs st1.arrEnv [] ((List.range 0).map sb2.arrEnv)
            nextArr := st1.nextArr + 1 }
        have hst2A7 : st2.arrEnv 7 = s3.arrEnv 7 := rfl
        have hst2E10 : st2.env 10 = i := by
          simp [st2, List.range_one, st1, st0]
        have hst2E12 : st2.env 12 = sb2.env 0 := by simp [st2, List.range_one]
        rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15)
            (countExpr := .const 1) (condExpr := .const 1) (arrReg := 7) (idxExpr := .reg 10)
            (valExpr := .reg 12) (s := st2) (WExpr.fits_const (c := 1) (by omega))
            (fun t ht ↦ by
              have ht0 : t = 0 := by simp at ht; omega
              exact ⟨by omega, WExpr.fits_const (c := 1) (by omega), fun _ ↦
                ⟨WExpr.fits_reg (by simp [hst2E10]; omega),
                 WExpr.fits_reg (by simp [hst2E12]; omega)⟩⟩)
            (fun t₁ ht₁ t₂ ht₂ _ _ _ ↦ by simp at ht₁ ht₂; omega) with
          ⟨mem3', hE3', hWr3', _⟩
        set st3 : PRAMState := { st2 with mem := mem3' }
        have hBitEq : sb2.env 0 = if P i then 1 else 0 := by
          have hPiff : P i = true ↔ sb2.env 0 = 1 := by
            rw [hBitIff, hsc2A.2.2.2]
            have hik' : i < hi - lo := hik
            simp only [P, misAlivePred, decide_eq_true_eq, hik', true_and]
            constructor
            · intro hAll u huU hadj
              change s3.mem (s.arrEnv 5) u.1 = 0
              rw [hs3Pres0 _ u.1 (hFresh 5 (by decide))]
              exact hAll u huU hvLt hadj
            · intro hAll u huU hv' hadj
              have hEq := hAll u huU hadj
              change s3.mem (s.arrEnv 5) u.1 = 0 at hEq
              rwa [hs3Pres0 _ u.1 (hFresh 5 (by decide))] at hEq
          by_cases hp : P i = true
          · rw [hp]; simp [hPiff.mp hp]
          · have hne : sb2.env 0 ≠ 1 := fun h ↦ hp (hPiff.mpr h)
            simp [Bool.eq_false_iff.mpr hp]; omega
        have hWrI : st3.mem (s3.arrEnv 7) i = if P i then 1 else 0 := by
          have hw3 := hWr3' 0 (by simp) (by simp)
          simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (10 : ℕ) ≠ 15),
              Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), hst2E10, hst2E12, hst2A7] at hw3
          exact hw3.trans hBitEq
        refine ⟨st3, _, _, _, _, Eval.seq hSt1 (Eval.seq hCall2 hE3'),
          fun _ ↦ hWrI,
          by simp only [Wb, hik, ↓reduceDIte, WExpr.eval_const, WExpr.cost_const, WExpr.cost_reg,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
             have hW2' : W2 ≤ 400 * (G.degree v + 1) := hW2
             dsimp only [v] at hW2'
             omega,
          by simp only [Db, WExpr.cost_const, WExpr.cost_reg, List.map_cons, List.map_nil,
              List.foldr_cons, List.foldr_nil]
             omega,
          fun p hp ↦ by
            rcases hp with h1 | (⟨e, he, h2a⟩ | h2b) | h3
            · simp only [WExpr.reads_reg, WExpr.reads_load, false_or] at h1
              left; have ha : p.1 = s3.arrEnv 6 := congrArg Prod.fst h1; simp [ha]
            · simp only [List.mem_singleton] at he; subst he; simp at h2a
            · rcases hRb2 p.1 p.2 h2b with h | h | h | ⟨h, _⟩ | hCh
              · left; rw [hsc2A.1] at h; simp [h]
              · left; rw [hsc2A.2.1] at h; simp [h]
              · left; rw [hsc2A.2.2.1] at h; simp [h]
              · left; rw [hsc2A.2.2.2] at h; simp [h]
              · right; exact AllocUnder.of_child hCh
            · rcases h3 with h3a | ⟨_, _, h3b | ⟨_, h3c | h3d⟩⟩ <;> simp at *,
          fun p hp ↦ by
            simp only [false_or] at hp
            rcases hp with h2 | ⟨hA, t, ht, _, hIdx⟩
            · right; exact AllocUnder.of_child (hTb2 p.1 p.2 h2)
            · simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (10 : ℕ) ≠ 15),
                hst2E10] at hIdx
              left; exact ⟨hA.trans hst2A7, hIdx.symm⟩⟩)
      (fun t₁ _ t₂ _ hne p ⟨h1, h2⟩ ↦ by
        rcases h1 with ⟨h1a', h1b⟩ | h1a <;> rcases h2 with ⟨h2a', h2b⟩ | h2a
        · exact hne (h1b.symm.trans h2b)
        · have hA := AllocUnder.of_parChild h2a
          rw [h1a', hs3A7, hs3Sc, hs3Nx] at hA
          exact not_allocUnder_cons_of_lt (by omega) hA
        · have hA := AllocUnder.of_parChild h1a
          rw [h2a', hs3A7, hs3Sc, hs3Nx] at hA
          exact not_allocUnder_cons_of_lt (by omega) hA
        · exact not_allocUnder_both_of_ne hne ⟨h1a, h2a⟩)
      (fun t₁ _ t₂ _ hne p ⟨hR, hT⟩ ↦ by
        have hNotA7 : ∀ aid, aid ∈ [s.arrEnv 0, s.arrEnv 1, s.arrEnv 2, s.arrEnv 5, s3.arrEnv 6] →
            aid ≠ s3.arrEnv 7 ∧ ¬ AllocUnder s3.scope s3.nextArr aid := fun aid haid ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at haid
          rcases haid with rfl | rfl | rfl | rfl | rfl
          · exact ⟨AllocUnder.ne_of_not (hFresh 0 (by decide))
              (hs3A7 ▸ AllocUnder.mono (by omega) (AllocUnder.self _ _)),
              fun hA ↦ hFresh 0 (by decide) (AllocUnder.mono (by omega) hA)⟩
          · exact ⟨AllocUnder.ne_of_not (hFresh 1 (by decide))
              (hs3A7 ▸ AllocUnder.mono (by omega) (AllocUnder.self _ _)),
              fun hA ↦ hFresh 1 (by decide) (AllocUnder.mono (by omega) hA)⟩
          · exact ⟨AllocUnder.ne_of_not (hFresh 2 (by decide))
              (hs3A7 ▸ AllocUnder.mono (by omega) (AllocUnder.self _ _)),
              fun hA ↦ hFresh 2 (by decide) (AllocUnder.mono (by omega) hA)⟩
          · exact ⟨AllocUnder.ne_of_not (hFresh 5 (by decide))
              (hs3A7 ▸ AllocUnder.mono (by omega) (AllocUnder.self _ _)),
              fun hA ↦ hFresh 5 (by decide) (AllocUnder.mono (by omega) hA)⟩
          · exact ⟨by rw [hs3A6, hs3A7]; intro h; injection h with h1; omega,
              by rw [hs3A6, hs3Sc, hs3Nx]; exact not_allocUnder_cons_of_lt (by omega)⟩
        rcases hR with hRmem | hRal <;> rcases hT with ⟨hTa, _⟩ | hTal
        · exact (hNotA7 p.1 hRmem).1 hTa
        · exact (hNotA7 p.1 hRmem).2 (AllocUnder.of_parChild hTal)
        · have hA := AllocUnder.of_parChild hRal
          rw [hTa, hs3A7, hs3Sc, hs3Nx] at hA
          exact not_allocUnder_cons_of_lt (by omega) hA
        · exact not_allocUnder_both_of_ne hne ⟨hRal, hTal⟩) with
    ⟨mem4, stF, Wp, Dp, _, _, hEp, hPost, hWr, hOth, hWp, hDp, _, _⟩
  set s4 : PRAMState := { s3 with mem := mem4, nextArr := s3.nextArr + 1 }
  have hs4Pres3 : ∀ aid j, aid ≠ s3.arrEnv 7 → ¬ AllocUnder s3.scope s3.nextArr aid →
      s4.mem aid j = s3.mem aid j := fun aid j hne hNA ↦
    hOth aid j fun t _ hT ↦ by
      rcases hT with ⟨hA, _⟩ | hAl
      · exact hne hA
      · exact hNA (AllocUnder.of_parChild hAl)
  have hs4Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs4Pres3 aid j (AllocUnder.ne_of_not hNA
          (hs3A7 ▸ AllocUnder.mono (by omega) (AllocUnder.self _ _)))
        fun hA ↦ hNA (AllocUnder.mono (by omega) hA)).trans (hs3Pres0 aid j hNA)
  refine ⟨s4, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 hEp)),
    rfl, by change s3.nextArr + 1 = s.nextArr + 3; omega, hs1E3, hs3A05,
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · change AllocUnder s.scope s.nextArr (s3.arrEnv 6) ∧
          ¬ AllocUnder s.scope (s3.nextArr + 1) (s3.arrEnv 6)
        rw [hs3A6, hs3Nx]; exact ⟨AllocUnder.self _ _, not_allocUnder_cons_of_lt (by omega)⟩
      · change AllocUnder s.scope s.nextArr (s3.arrEnv 7) ∧
          ¬ AllocUnder s.scope (s3.nextArr + 1) (s3.arrEnv 7)
        rw [hs3A7, hs3Nx]
        exact ⟨AllocUnder.mono (by omega) (AllocUnder.self _ _),
          not_allocUnder_cons_of_lt (by omega)⟩,
    hs4Pres0,
    fun i hi' ↦ by
      change s4.mem (s3.arrEnv 6) i = _
      rw [hs4Pres3 _ i (by rw [hs3A6, hs3A7]; intro h; injection h with h1; omega)
        (by rw [hs3A6, hs3Sc, hs3Nx]; exact not_allocUnder_cons_of_lt (by omega))]
      exact hs3Slice i hi',
    fun i hi' ↦ by
      have hiEval : i < (WExpr.reg 3).eval w s3.mem s3.arrEnv s3.env := by
        change i < s1.env 3; rw [hs1E3]; exact hi'
      change s4.mem (s3.arrEnv 7) i = _
      exact (hWr i hiEval (s3.arrEnv 7) i (Or.inl ⟨rfl, rfl⟩)).trans (hPost i hiEval hi'),
    ?_, ?_⟩
  · have hCardEq : k = W_act.card := (misSurvEmb_bounds (solArr := s.arrEnv 5) hCut).1
    have hSumEq : ∑ i ∈ Finset.range k, Wb i = 450 * ∑ v ∈ W_act, (1 + G.degree v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij
        (fun i hi' ↦ (⟨s.mem (s.arrEnv 4) (lo + i),
          hCut.list_lt (lo + i) (by omega) (by have := Finset.mem_range.mp hi'; omega)⟩ : Fin n))
        ?_ ?_ ?_ ?_
      · intro i hi'
        have hik := Finset.mem_range.mp hi'
        exact (hCut.list_mem _).mpr ⟨lo + i, by omega, by omega, rfl⟩
      · intro i₁ h1 i₂ h2 hEq
        have h1k := Finset.mem_range.mp h1; have h2k := Finset.mem_range.mp h2
        have := hCut.list_nodup (lo + i₁) (lo + i₂) (by omega) (by omega) (by omega) (by omega)
          (congrArg Fin.val hEq)
        omega
      · intro v hvW
        rcases (hCut.list_mem v).mp hvW with ⟨idx, h1, h2, hEq⟩
        exact ⟨idx - lo, Finset.mem_range.mpr (by omega),
          Fin.ext (show s.mem (s.arrEnv 4) (lo + (idx - lo)) = v.1 by
            rw [show lo + (idx - lo) = idx by omega]; exact hEq)⟩
      · intro i hi'
        have hik := Finset.mem_range.mp hi'
        simp only [Wb, hik, ↓reduceDIte]; omega
    have hkLe : k ≤ ∑ v ∈ W_act, (1 + G.degree v) := by
      calc k = ∑ _v ∈ W_act, (1 : ℕ) := by rw [hCardEq]; simp
        _ ≤ ∑ v ∈ W_act, (1 + G.degree v) := Finset.sum_le_sum fun _ _ ↦ by omega
    have hL1 : (WExpr.reg 3).eval w s1.mem s1.arrEnv s1.env = k := hs1E3
    have hL2 : (WExpr.reg 3).eval w s2.mem s2.arrEnv s2.env = k := hs1E3
    have hL3 : (WExpr.reg 3).eval w s3.mem s3.arrEnv s3.env = k := hs1E3
    rw [hL3, hSumEq] at hWp
    rw [hL1, hL2]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop] at hWp ⊢
    have hMk : max 1 k ≤ k + 1 := max_le (by omega) (by omega)
    omega
  · have hSup : (Finset.range ((WExpr.reg 3).eval w s3.mem s3.arrEnv s3.env)).sup Db ≤
        200 * (Nat.clog 2 (n + 2) + 1) + 30 := Finset.sup_le fun _ _ ↦ le_refl _
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop] at hDp ⊢
    omega

/-! ### Stage 2: Compaction & Index Maps (`misExtendActIndexProg`) -/

/-- Stage 2 of `misExtendActProg`: filters `actSlice` by `alive` into `origId[0..n')` (`arr 8`,
`env 4 = n'`), and builds `statusArr` (`arr 9`) on `W_act` and `posArr` (`arr 10`) on `W_surv`
in `O(k + 1)` strict-CREW work. -/
def misExtendActIndexProg : PRAMProg :=
  .seq (.call [.reg 3] [6, 7] [4] [8] filterProg) <|
  .seq (.allocFill 9 15 (.const 0) (.const 0)) <|
  .seq (.parWrite 15 (.reg 3) (.const 1) 9 (.load 6 (.reg 15)) (.load 7 (.reg 15))) <|
  .seq (.allocFill 10 15 (.const 0) (.const 0)) <|
  .parWrite 15 (.reg 4) (.const 1) 10 (.load 8 (.reg 15)) (.reg 15)

/-- Exact strict-CREW specification of `misExtendActIndexProg`. -/
theorem eval_misExtendActIndexProg {w n lo hi : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U W_act : Finset (Fin n)} {s s4 : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 64 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (_hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCut : OrderedCutAccess G w U W_act s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      (s.arrEnv 3) (s.arrEnv 4) lo hi)
    (hs4Sc : s4.scope = s.scope) (hs4Nx : s4.nextArr = s.nextArr + 3)
    (hs4E3 : s4.env 3 = hi - lo)
    (hs4A05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], s4.arrEnv r = s.arrEnv r)
    (hs4A67 : ∀ r ∈ [6, 7], AllocUnder s.scope s.nextArr (s4.arrEnv r) ∧
      ¬ AllocUnder s4.scope s4.nextArr (s4.arrEnv r))
    (hs4Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j)
    (hs4Slice : ∀ i < hi - lo, s4.mem (s4.arrEnv 6) i = s.mem (s.arrEnv 4) (lo + i))
    (hs4Alive : ∀ i < hi - lo, s4.mem (s4.arrEnv 7) i =
      if misAlivePred (hi := hi) (lo := lo) G U s.mem (s.arrEnv 4) (s.arrEnv 5) i then 1 else 0) :
    let k := hi - lo
    let P := misAlivePred (hi := hi) (lo := lo) G U s.mem (s.arrEnv 4) (s.arrEnv 5)
    let n' := filterCount P k
    let emb := misSurvEmb (solArr := s.arrEnv 5) hCut
    ∃ s9 W D R T,
      Eval .crew w misExtendActIndexProg s4 s9 W D R T ∧
      s9.scope = s.scope ∧ s9.nextArr = s.nextArr + 6 ∧
      s9.env 4 = n' ∧
      (∀ r ∈ [0, 1, 2, 3, 4, 5], s9.arrEnv r = s.arrEnv r) ∧
      (∀ r ∈ [8, 9, 10], AllocUnder s.scope s.nextArr (s9.arrEnv r) ∧
        ¬ AllocUnder s9.scope s9.nextArr (s9.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s9.mem aid j = s.mem aid j) ∧
      (∀ q : Fin n', s9.mem (s9.arrEnv 8) q.1 = (emb q).1) ∧
      (∀ v ∈ W_act, s9.mem (s9.arrEnv 9) v.1 =
        if ∀ u ∈ U, G.Adj v u → s.mem (s.arrEnv 5) u.1 = 0 then 1 else 0) ∧
      (∀ q : Fin n', s9.mem (s9.arrEnv 10) (emb q).1 = q.1) ∧
      W ≤ 450 * (k + 1) ∧
      D ≤ 200 * (Nat.clog 2 (n + 2) + 1) + 40 := by
  intro k P n' emb
  have hSl := hCut.slice_le
  have hn'LeK : n' ≤ k := filterCount_le P k
  -- Step 5: `call filterProg [.reg 3] [6, 7] [4] [8]`
  let sc5 : PRAMState :=
    { mem := s4.mem
      env := fun q ↦ ([WExpr.reg 3].map (WExpr.eval w s4.mem s4.arrEnv s4.env)).getD q 0
      arrEnv := fun q ↦ s4.arrEnv ([6, 7].getD q 0)
      scope := s4.nextArr :: s4.scope
      nextArr := 0 }
  have hsc5_0 : sc5.env 0 = k := by
    simp only [sc5, List.map_cons, List.map_nil, List.getD_cons_zero, WExpr.eval_reg, hs4E3]; rfl
  have hsc5A0 : sc5.arrEnv 0 = s4.arrEnv 6 := rfl
  have hsc5A1 : sc5.arrEnv 1 = s4.arrEnv 7 := rfl
  have hPredEq : ∀ i < k, decide (sc5.mem (sc5.arrEnv 1) i ≠ 0) = P i := fun i hi' ↦ by
    change decide (s4.mem (s4.arrEnv 7) i ≠ 0) = P i
    rw [hs4Alive i hi']
    change decide ((if P i = true then 1 else 0) ≠ 0) = P i
    by_cases hP : P i = true
    · simp [hP]
    · have hPf : P i = false := Bool.eq_false_iff.mpr hP
      simp [hPf]
  have hCntEq : filterCount (fun i ↦ decide (sc5.mem (sc5.arrEnv 1) i ≠ 0)) k = n' := by
    change filterCount (fun i ↦ decide (sc5.mem (sc5.arrEnv 1) i ≠ 0)) k = filterCount P k
    rw [filterCount_eq_sum, filterCount_eq_sum]
    exact Finset.sum_congr rfl fun i hi' ↦ by rw [hPredEq i (Finset.mem_range.mp hi')]
  have hListEq : (List.range k).filter (fun i ↦ decide (sc5.mem (sc5.arrEnv 1) i ≠ 0)) =
      (List.range k).filter P :=
    List.filter_congr fun i hi' ↦ hPredEq i (List.mem_range.mp hi')
  rcases eval_filterProg (w := w) (s := sc5) hw (by rw [hsc5_0]; omega)
      (fun hA ↦ (hs4A67 6 (by decide)).2 (AllocUnder.of_child hA))
      (fun hA ↦ (hs4A67 7 (by decide)).2 (AllocUnder.of_child hA))
      (fun i hi' ↦ by
        rw [hsc5_0] at hi'; change s4.mem (s4.arrEnv 6) i < 2 ^ w
        rw [hs4Slice i hi']; have := hCut.list_lt (lo + i) (by omega) (by omega); omega)
      (fun i hi' ↦ by
        rw [hsc5_0] at hi'; change s4.mem (s4.arrEnv 7) i ≤ 1
        rw [hs4Alive i hi']; split_ifs <;> omega) with
    ⟨sb5, W5, D5, _, _, hEb5, _, _, hsb5A0, hTb5, _, hsb5E0, hsb5Mem, hW5, hD5⟩
  have hCall5 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 3]) (arrArgs := [6, 7])
    (retRegs := [4]) (retArrs := [8]) (body := filterProg) (s := s4)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs4E3]; omega)) hEb5
  set s5 : PRAMState :=
    { s4 with
      mem := sb5.mem
      env := writeRegs s4.env [4] ((List.range 1).map sb5.env)
      arrEnv := writeRegs s4.arrEnv [8] ((List.range 1).map sb5.arrEnv)
      nextArr := s4.nextArr + 1 }
  have hs5Sc : s5.scope = s.scope := hs4Sc
  have hs5Nx : s5.nextArr = s.nextArr + 4 := by change s4.nextArr + 1 = _; omega
  have hs5Pres4 : ∀ aid j, ¬ AllocUnder s4.scope s4.nextArr aid → s5.mem aid j = s4.mem aid j :=
    fun aid j hNA ↦
      Eval.mem_eq_of_not_writes hEb5 fun hT ↦ hNA (AllocUnder.of_child (hTb5 aid j hT))
  have hs5E3 : s5.env 3 = k := by
    simp [s5, List.range_one, hs4E3]; rfl
  have hs5E4 : s5.env 4 = n' := by
    simp only [s5, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons, List.map_nil,
        Function.update_self]
    rw [hsb5E0, hsc5_0, hCntEq]
  have hs5A6 : s5.arrEnv 6 = s4.arrEnv 6 := by simp [s5, List.range_one]
  have hs5A7 : s5.arrEnv 7 = s4.arrEnv 7 := by simp [s5, List.range_one]
  have hs5A8 : s5.arrEnv 8 = sb5.arrEnv 0 := by simp [s5, List.range_one]
  have hs5A8Alloc : AllocUnder s.scope (s.nextArr + 3) (s5.arrEnv 8) ∧
      ¬ AllocUnder s.scope (s.nextArr + 4) (s5.arrEnv 8) := by
    rw [hs5A8]
    have h1 := AllocUnder.of_child hsb5A0
    have h2 := not_allocUnder_succ_of_child hsb5A0
    rw [hs4Sc, hs4Nx] at h1 h2; exact ⟨h1, h2⟩
  have hs5Orig : ∀ q : Fin n', s5.mem (s5.arrEnv 8) q.1 = (emb q).1 := fun q ↦ by
    rw [hs5A8]; change sb5.mem (sb5.arrEnv 0) q.1 = _
    have hq' : q.1 < filterCount (fun i ↦ decide (sc5.mem (sc5.arrEnv 1) i ≠ 0)) (sc5.env 0) := by
      rw [hsc5_0, hCntEq]; exact q.isLt
    rw [hsb5Mem q.1 hq']
    have hIdxEq : ((List.range (sc5.env 0)).filter
        (fun i ↦ decide (sc5.mem (sc5.arrEnv 1) i ≠ 0)))[q.1]'hq' = (dropEmb P k q).1 := by
      have hGet := getElem_filter_range (dropEmb P k q).isLt (dropEmb_pred P k q)
      have hFc := filterCount_dropEmb P k q
      simp only [hFc] at hGet
      rw [← hGet]; simp only [hsc5_0, hListEq]
    rw [hIdxEq]; change s4.mem (s4.arrEnv 6) (dropEmb P k q).1 = _
    exact hs4Slice (dropEmb P k q).1 (dropEmb P k q).isLt
  -- Step 6: `arr 9 := allocFill 0 0` (`statusArr`)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 9) (var := 15)
      (lenExpr := .const 0) (initExpr := .const 0) (s := s5) (WExpr.fits_const (c := 0) (by omega))
      (fun _ hi' ↦ by simp at hi') with ⟨mem6, hE6, _, hO6⟩
  set s6 : PRAMState :=
    { s5 with
      mem := mem6
      arrEnv := Function.update s5.arrEnv 9 (s5.nextArr :: s5.scope)
      nextArr := s5.nextArr + 1 }
  have hs6A9 : s6.arrEnv 9 = (s.nextArr + 4) :: s.scope := by
    simp only [s6, Function.update_self, hs5Sc, hs5Nx]
  have hs6Pres5 : ∀ aid j, ¬ AllocUnder s.scope (s.nextArr + 4) aid → s6.mem aid j = s5.mem aid j :=
    fun aid j hNA ↦ hO6 aid j (Or.inl (AllocUnder.ne_of_not hNA
      (by rw [hs5Sc, hs5Nx]; exact AllocUnder.self _ _)))
  -- Step 7: `parWrite` writing `statusArr[actSlice[i]] := alive[i]`
  have hs6A6 : s6.arrEnv 6 = s4.arrEnv 6 := by simp [s6, hs5A6]
  have hs6A7 : s6.arrEnv 7 = s4.arrEnv 7 := by simp [s6, hs5A7]
  have hs6M6 : ∀ i < k, s6.mem (s6.arrEnv 6) i = s.mem (s.arrEnv 4) (lo + i) := fun i hi' ↦ by
    rw [hs6A6, hs6Pres5 _ i (fun hA ↦ (hs4A67 6 (by decide)).2
      (by rw [hs4Sc, hs4Nx]; exact AllocUnder.mono (by omega) hA)),
      hs5Pres4 _ i (hs4A67 6 (by decide)).2]
    exact hs4Slice i hi'
  have hs6M7 : ∀ i < k, s6.mem (s6.arrEnv 7) i = if P i then 1 else 0 := fun i hi' ↦ by
    rw [hs6A7, hs6Pres5 _ i (fun hA ↦ (hs4A67 7 (by decide)).2
      (by rw [hs4Sc, hs4Nx]; exact AllocUnder.mono (by omega) hA)),
      hs5Pres4 _ i (hs4A67 7 (by decide)).2]
    exact hs4Alive i hi'
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (countExpr := .reg 3)
      (condExpr := .const 1) (arrReg := 9) (idxExpr := .load 6 (.reg 15))
      (valExpr := .load 7 (.reg 15)) (s := s6)
      (WExpr.fits_reg (by change s5.env 3 < 2 ^ w; rw [hs5E3]; omega))
      (fun i hi' ↦ by
        have hik : i < k := by simpa [s6, hs5E3] using hi'
        have hvLt := hCut.list_lt (lo + i) (by omega) (by omega)
        exact ⟨by omega, WExpr.fits_const (c := 1) (by omega), fun _ ↦
          ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs6M6 i hik]; omega),
           WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self,
                hs6M7 i hik]; split_ifs <;> omega)⟩⟩)
      (fun i₁ h1 i₂ h2 _ _ hIdx ↦ by
        have h1k : i₁ < k := by simpa [s6, hs5E3] using h1
        have h2k : i₂ < k := by simpa [s6, hs5E3] using h2
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs6M6 i₁ h1k,
            hs6M6 i₂ h2k] at hIdx
        have := hCut.list_nodup (lo + i₁) (lo + i₂) (by omega) (by omega) (by omega) (by omega) hIdx
        omega) with
    ⟨mem7, hE7, hWr7, hOth7⟩
  set s7 : PRAMState := { s6 with mem := mem7 }
  have hs7Pres6 : ∀ aid j, aid ≠ (s.nextArr + 4) :: s.scope → s7.mem aid j = s6.mem aid j :=
    fun aid j hne ↦ hOth7 aid j (Or.inl (by rw [hs6A9]; exact hne))
  have hs7Stat : ∀ v ∈ W_act, s7.mem (s7.arrEnv 9) v.1 =
      if ∀ u ∈ U, G.Adj v u → s.mem (s.arrEnv 5) u.1 = 0 then 1 else 0 := fun v hvW ↦ by
    rcases (hCut.list_mem v).mp hvW with ⟨idx, h1, h2, hEq⟩
    have hiLt : idx - lo < k := by omega
    have hlo : lo + (idx - lo) = idx := by omega
    have hw7 := hWr7 (idx - lo) (by change idx - lo < s5.env 3; rw [hs5E3]; exact hiLt)
      (by simp)
    simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs6M6 (idx - lo) hiLt,
        hs6M7 (idx - lo) hiLt, hlo, hEq] at hw7
    change mem7 (s6.arrEnv 9) v.1 = _
    rw [hw7]
    have hPiff : P (idx - lo) = true ↔ ∀ u ∈ U, G.Adj v u → s.mem (s.arrEnv 5) u.1 = 0 := by
      have hiLt' : idx - lo < hi - lo := hiLt
      simp only [P, misAlivePred, decide_eq_true_eq, hiLt', true_and]
      constructor
      · intro hAll u huU hadj
        have hv' : s.mem (s.arrEnv 4) (lo + (idx - lo)) < n := by rw [hlo, hEq]; exact v.isLt
        have hV : (⟨s.mem (s.arrEnv 4) (lo + (idx - lo)), hv'⟩ : Fin n) = v :=
          Fin.ext (by dsimp only; rw [hlo]; exact hEq)
        exact hAll u huU hv' (hV.symm ▸ hadj)
      · intro hAll u huU hv' hadj
        have hV : (⟨s.mem (s.arrEnv 4) (lo + (idx - lo)), hv'⟩ : Fin n) = v :=
          Fin.ext (by dsimp only; rw [hlo]; exact hEq)
        exact hAll u huU (hV ▸ hadj)
    by_cases hA : ∀ u ∈ U, G.Adj v u → s.mem (s.arrEnv 5) u.1 = 0
    · simp only [hPiff.mpr hA, ↓reduceIte]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hA h).symm
    · have hPf : P (idx - lo) = false := Bool.eq_false_iff.mpr (fun h ↦ hA (hPiff.mp h))
      simp only [hPf, Bool.false_eq_true, ↓reduceIte]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hA).symm
  -- Step 8: `arr 10 := allocFill 0 0` (`posArr`)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 10) (var := 15)
      (lenExpr := .const 0) (initExpr := .const 0) (s := s7) (WExpr.fits_const (c := 0) (by omega))
      (fun _ hi' ↦ by simp at hi') with ⟨mem8, hE8, _, hO8⟩
  set s8 : PRAMState :=
    { s7 with
      mem := mem8
      arrEnv := Function.update s7.arrEnv 10 (s7.nextArr :: s7.scope)
      nextArr := s7.nextArr + 1 }
  have hs8A10 : s8.arrEnv 10 = (s.nextArr + 5) :: s.scope := by
    simp only [s8, Function.update_self]; change (s5.nextArr + 1) :: s5.scope = _
    rw [hs5Sc, hs5Nx]
  have hs8A8 : s8.arrEnv 8 = s5.arrEnv 8 := by simp [s8, s7, s6]
  have hs8Pres7 : ∀ aid j, ¬ AllocUnder s.scope (s.nextArr + 5) aid → s8.mem aid j = s7.mem aid j :=
    fun aid j hNA ↦ hO8 aid j (Or.inl (AllocUnder.ne_of_not hNA
      (by change AllocUnder s.scope (s.nextArr + 5) ((s5.nextArr + 1) :: s5.scope)
          rw [hs5Sc, hs5Nx]; exact AllocUnder.self _ _)))
  have hs8Orig : ∀ q : Fin n', s8.mem (s8.arrEnv 8) q.1 = (emb q).1 := fun q ↦ by
    rw [hs8A8,
      hs8Pres7 _ q.1 (fun hA ↦ hs5A8Alloc.2 (AllocUnder.mono (by omega) hA)),
      hs7Pres6 _ q.1 (AllocUnder.ne_of_not hs5A8Alloc.2 (AllocUnder.self _ _)),
      hs6Pres5 _ q.1 hs5A8Alloc.2]
    exact hs5Orig q
  -- Step 9: `parWrite` writing `posArr[origId[q]] := q`
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (countExpr := .reg 4)
      (condExpr := .const 1) (arrReg := 10) (idxExpr := .load 8 (.reg 15))
      (valExpr := .reg 15) (s := s8)
      (WExpr.fits_reg (by change s5.env 4 < 2 ^ w; rw [hs5E4]; omega))
      (fun q hq ↦ by
        have hqn : q < n' := by simpa [s8, s7, s6, hs5E4] using hq
        exact ⟨by omega, WExpr.fits_const (c := 1) (by omega), fun _ ↦
          ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs8Orig ⟨q, hqn⟩]
                have := (emb ⟨q, hqn⟩).isLt; omega),
           WExpr.fits_reg (by simp; omega)⟩⟩)
      (fun q₁ h1 q₂ h2 _ _ hIdx ↦ by
        have h1n : q₁ < n' := by simpa [s8, s7, s6, hs5E4] using h1
        have h2n : q₂ < n' := by simpa [s8, s7, s6, hs5E4] using h2
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs8Orig ⟨q₁, h1n⟩,
            hs8Orig ⟨q₂, h2n⟩] at hIdx
        exact congrArg Fin.val
          (misSurvEmb_injective (solArr := s.arrEnv 5) hCut (Fin.ext hIdx))) with
    ⟨mem9, hE9, hWr9, hOth9⟩
  set s9 : PRAMState := { s8 with mem := mem9 }
  have hs9Pres8 : ∀ aid j, aid ≠ (s.nextArr + 5) :: s.scope → s9.mem aid j = s8.mem aid j :=
    fun aid j hne ↦ hOth9 aid j (Or.inl (by rw [hs8A10]; exact hne))
  have hs9Pres4 : ∀ aid j, ¬ AllocUnder s.scope (s.nextArr + 3) aid → s9.mem aid j = s4.mem aid j :=
    fun aid j hNA ↦
      (hs9Pres8 aid j
        (AllocUnder.ne_of_not hNA (AllocUnder.mono (by omega) (AllocUnder.self _ _)))).trans
      ((hs8Pres7 aid j (fun hA ↦ hNA (AllocUnder.mono (by omega) hA))).trans
      ((hs7Pres6 aid j
        (AllocUnder.ne_of_not hNA (AllocUnder.mono (by omega) (AllocUnder.self _ _)))).trans
      ((hs6Pres5 aid j (fun hA ↦ hNA (AllocUnder.mono (by omega) hA))).trans
      (hs5Pres4 aid j (by rw [hs4Sc, hs4Nx]; exact hNA)))))
  refine ⟨s9, _, _, _, _, Eval.seq hCall5 (Eval.seq hE6 (Eval.seq hE7 (Eval.seq hE8 hE9))),
    hs5Sc, by change s5.nextArr + 1 + 1 = s.nextArr + 6; omega, hs5E4,
    fun r hr ↦ by
      have hne8 : r ≠ 8 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      have hne9 : r ≠ 9 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      have hne10 : r ≠ 10 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      simp [s9, s8, s7, s6, s5, List.range_one, hne8, hne9, hne10, hs4A05 r hr],
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · change AllocUnder s.scope s.nextArr (s8.arrEnv 8) ∧
          ¬ AllocUnder s5.scope (s5.nextArr + 1 + 1) (s8.arrEnv 8)
        rw [hs8A8, hs5Sc, hs5Nx]
        exact ⟨AllocUnder.mono (by omega) hs5A8Alloc.1,
          fun hA ↦ hs5A8Alloc.2 (AllocUnder.mono (by omega) hA)⟩
      · change AllocUnder s.scope s.nextArr (s8.arrEnv 9) ∧
          ¬ AllocUnder s5.scope (s5.nextArr + 1 + 1) (s8.arrEnv 9)
        have hA9 : s8.arrEnv 9 = (s.nextArr + 4) :: s.scope := by simp [s8, s7, hs6A9]
        rw [hA9, hs5Sc, hs5Nx]
        exact ⟨AllocUnder.mono (by omega) (AllocUnder.self _ _),
          not_allocUnder_cons_of_lt (by omega)⟩
      · change AllocUnder s.scope s.nextArr (s8.arrEnv 10) ∧
          ¬ AllocUnder s5.scope (s5.nextArr + 1 + 1) (s8.arrEnv 10)
        rw [hs8A10, hs5Sc, hs5Nx]
        exact ⟨AllocUnder.mono (by omega) (AllocUnder.self _ _),
          not_allocUnder_cons_of_lt (by omega)⟩,
    fun aid j hNA ↦
      (hs9Pres4 aid j (fun hA ↦ hNA (AllocUnder.mono (by omega) hA))).trans (hs4Pres0 aid j hNA),
    fun q ↦ by
      change s9.mem (s8.arrEnv 8) q.1 = _
      rw [hs8A8, hs9Pres8 _ q.1 (AllocUnder.ne_of_not
        (fun hA ↦ hs5A8Alloc.2 (AllocUnder.mono (by omega) hA)) (AllocUnder.self _ _)), ← hs8A8]
      exact hs8Orig q,
    fun v hvW ↦ by
      have hA9 : s9.arrEnv 9 = (s.nextArr + 4) :: s.scope := by simp [s9, s8, s7, hs6A9]
      rw [hA9, hs9Pres8 _ v.1 (by intro h; injection h with h1; omega),
        hs8Pres7 _ v.1 (not_allocUnder_cons_of_lt (by omega))]
      change s7.mem ((s.nextArr + 4) :: s.scope) v.1 = _
      rw [← hs6A9]; exact hs7Stat v hvW,
    fun q ↦ by
      have hw9 := hWr9 q.1 (by change q.1 < s5.env 4; rw [hs5E4]; exact q.isLt)
        (by simp)
      simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs8Orig q] at hw9
      exact hw9,
    ?_, ?_⟩
  · rw [hsc5_0] at hW5
    have hL6 : (WExpr.reg 3).eval w s6.mem s6.arrEnv s6.env = k := hs5E3
    have hL8 : (WExpr.reg 4).eval w s8.mem s8.arrEnv s8.env = n' := hs5E4
    rw [hL6, hL8]
    simp only [WExpr.eval_const, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
    have hMk : max 1 k ≤ k + 1 := max_le (by omega) (by omega)
    have hMn : max 1 n' ≤ k + 1 := max_le (by omega) (by omega)
    omega
  · rw [hsc5_0] at hD5
    have hC : Nat.clog 2 k ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
    simp
    omega

end Papers.arxiv_2608_08296
