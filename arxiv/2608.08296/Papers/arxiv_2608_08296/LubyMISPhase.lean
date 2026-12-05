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
public import Papers.arxiv_2608_08296.LubyMISPhaseSample
public import Papers.arxiv_2608_08296.LubyColoringCompactGraph
import Papers.arxiv_2608_08296.LubyColoringStep
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Full Contracting Phase (`lubyMISPhaseProg`) for Parallel Deterministic MIS

This module completes one full contracting MIS phase on a strict CREW PRAM:
1. Samples `U_q` via `lubyMISPhaseSampleProg`.
2. Extracts isolated vertices `I' = isolated(H[U_q])`, commits `I'` into `solArr[origId[v]] := 1`
   in strict CREW (conflict-free since `origId` is injective), marks surviving vertices outside
   `Elim = I' ∪ N_H(I')`, and compacts `(H, origId)` via `lubyCompactGraphProg`.
3. Proves the edge-contraction bound `m_r ≤ 64 * K^2 * (m_r - m_next)` via `mis_edges_removed_ge`
   and establishes `MISPhaseInv` preservation across phases.
-/

namespace Papers.arxiv_2608_08296

public section

private lemma ite_one_zero_le_one (p : Prop) [Decidable p] : (if p then 1 else 0) ≤ 1 := by
  by_cases h : p <;> simp [h]

/-! ### Partial-MIS Phase Invariant -/

/-- Loop invariant maintained across all contracting phases of `lubyMISSubProg` on input graph
`H0 : SimpleGraph (Fin n')`, active vertex embedding `orig : Fin n_r → Fin n'`, and global
solution array `solArr`. -/
@[expose] def MISPhaseInv {n' n_r : ℕ} (H0 : SimpleGraph (Fin n'))
    (orig : Fin n_r → Fin n') (mem : Mem) (solArr : ArrId) : Prop :=
  Function.Injective orig ∧
  (∀ u : Fin n', mem solArr u.1 ≤ 1) ∧
  (∀ v : Fin n_r, mem solArr (orig v).1 = 0) ∧
  (∀ u : Fin n', mem solArr u.1 = 1 → ∀ v : Fin n', H0.Adj u v → mem solArr v.1 = 0) ∧
  (∀ v : Fin n_r, ∀ u : Fin n', H0.Adj (orig v) u → mem solArr u.1 = 0) ∧
  (∀ u : Fin n', (∀ v : Fin n_r, orig v ≠ u) → mem solArr u.1 = 0 →
    ∃ w : Fin n', H0.Adj u w ∧ mem solArr w.1 = 1)

/-- Initial empty solution satisfies `MISPhaseInv` with `orig = id`. -/
theorem misPhaseInv_init {n' : ℕ} (H0 : SimpleGraph (Fin n'))
    {mem : Mem} {solArr : ArrId} (hZero : ∀ u : Fin n', mem solArr u.1 = 0) :
    MISPhaseInv H0 id mem solArr :=
  ⟨Function.injective_id, fun u ↦ by rw [hZero u]; omega, fun v ↦ hZero v,
   fun u hu ↦ by rw [hZero u] at hu; omega, fun _ u _ ↦ hZero u,
   fun u hNo _ ↦ absurd rfl (hNo u)⟩

/-- Committing an independent set `I'` of `H0.comap orig` into `solArr` and restricting to
vertices outside `I' ∪ N(I')` preserves `MISPhaseInv`. -/
theorem misPhaseInv_step {n' n_r n_next : ℕ} {H0 : SimpleGraph (Fin n')}
    {orig : Fin n_r → Fin n'} {emb : Fin n_next → Fin n_r}
    {I' : Finset (Fin n_r)} {mem mem' : Mem} {solArr : ArrId}
    (hInv : MISPhaseInv H0 orig mem solArr)
    (hInd : (H0.comap orig).IsIndepSet (I' : Set (Fin n_r)))
    (hEmbInj : Function.Injective emb)
    (hEmbImg : ∀ w : Fin n_r, (∃ k : Fin n_next, emb k = w) ↔
      w ∉ I' ∧ ∀ v ∈ I', ¬ (H0.comap orig).Adj w v)
    (hUpd : ∀ u : Fin n',
      (∃ v ∈ I', orig v = u) → mem' solArr u.1 = 1)
    (hPres : ∀ u : Fin n',
      (∀ v ∈ I', orig v ≠ u) → mem' solArr u.1 = mem solArr u.1) :
    MISPhaseInv H0 (orig ∘ emb) mem' solArr := by
  rcases hInv with ⟨hInj, h01, hAct0, hInd0, hNoNbr, hDom0⟩
  have hMono1 : ∀ u : Fin n', mem solArr u.1 = 1 → mem' solArr u.1 = 1 := fun u hu ↦ by
    by_cases hEx : ∃ v ∈ I', orig v = u
    · exact hUpd u hEx
    · push Not at hEx; rw [hPres u hEx]; exact hu
  refine ⟨hInj.comp hEmbInj, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    by_cases hEx : ∃ v ∈ I', orig v = u
    · rw [hUpd u hEx]
    · push Not at hEx; rw [hPres u hEx]; exact h01 u
  · intro k
    have hNot : ∀ v ∈ I', orig v ≠ orig (emb k) := fun v hv hEq ↦ by
      have hvw : v = emb k := hInj hEq
      have hOut := (hEmbImg (emb k)).mp ⟨k, rfl⟩
      exact hOut.1 (hvw ▸ hv)
    change mem' solArr (orig (emb k)).1 = 0
    rw [hPres (orig (emb k)) hNot]; exact hAct0 (emb k)
  · intro u hu v hadj
    by_cases huNew : ∃ x ∈ I', orig x = u
    · rcases huNew with ⟨x, hxI, rfl⟩
      by_cases hvNew : ∃ y ∈ I', orig y = v
      · rcases hvNew with ⟨y, hyI, rfl⟩
        exact absurd hadj (hInd hxI hyI (fun hEq ↦ H0.loopless.irrefl _ (hEq ▸ hadj)))
      · push Not at hvNew; rw [hPres v hvNew]; exact hNoNbr x v hadj
    · push Not at huNew
      have huOld : mem solArr u.1 = 1 := by rwa [hPres u huNew] at hu
      by_cases hvNew : ∃ y ∈ I', orig y = v
      · rcases hvNew with ⟨y, _, rfl⟩
        have h0 := hNoNbr y u hadj.symm; omega
      · push Not at hvNew; rw [hPres v hvNew]; exact hInd0 u huOld v hadj
  · intro k u hadj
    by_cases huNew : ∃ x ∈ I', orig x = u
    · rcases huNew with ⟨x, hxI, rfl⟩
      have hOut := (hEmbImg (emb k)).mp ⟨k, rfl⟩
      exact absurd hadj (hOut.2 x hxI)
    · push Not at huNew; rw [hPres u huNew]; exact hNoNbr (emb k) u hadj
  · intro u hNoNew hu0
    by_cases huAct : ∃ w : Fin n_r, orig w = u
    · rcases huAct with ⟨w, rfl⟩
      have hNotImg : ¬ ∃ k : Fin n_next, emb k = w := fun ⟨k, hk⟩ ↦
        hNoNew k (by simp [Function.comp, hk])
      have hNotSurv := mt (hEmbImg w).mpr hNotImg
      have hwNotI : w ∉ I' := fun hwI ↦ by
        have := hUpd (orig w) ⟨w, hwI, rfl⟩; omega
      have hExNbr : ∃ v ∈ I', (H0.comap orig).Adj w v := by
        by_contra hNo; push Not at hNo; exact hNotSurv ⟨hwNotI, hNo⟩
      rcases hExNbr with ⟨v, hvI, hadj⟩
      exact ⟨orig v, hadj, hUpd (orig v) ⟨v, hvI, rfl⟩⟩
    · push Not at huAct
      have hNotNew : ∀ v ∈ I', orig v ≠ u := fun v _ ↦ huAct v
      have huOld0 : mem solArr u.1 = 0 := by rwa [hPres u hNotNew] at hu0
      rcases hDom0 u huAct huOld0 with ⟨w, hadj, hw1⟩
      exact ⟨w, hadj, hMono1 w hw1⟩

/-- Finalization: once `H0.comap orig` has no edges, committing every remaining active vertex
`orig v` to `1` yields a full `MISSolValid H0 Finset.univ`. -/
theorem misPhaseInv_finish {n' n_r : ℕ} {H0 : SimpleGraph (Fin n')} [DecidableRel H0.Adj]
    {orig : Fin n_r → Fin n'} {mem mem' : Mem} {solArr : ArrId}
    (hInv : MISPhaseInv H0 orig mem solArr)
    (hNoEdges : (H0.comap orig).edgeFinset.card = 0)
    (hUpd : ∀ v : Fin n_r, mem' solArr (orig v).1 = 1)
    (hPres : ∀ u : Fin n', (∀ v : Fin n_r, orig v ≠ u) → mem' solArr u.1 = mem solArr u.1) :
    MISSolValid H0 Finset.univ mem' solArr := by
  rcases hInv with ⟨_, h01, _, hInd0, hNoNbr, hDom0⟩
  have hNoAdjAct : ∀ x y : Fin n_r, ¬ H0.Adj (orig x) (orig y) := fun x y hadj ↦ by
    have hMem : s(x, y) ∈ (H0.comap orig).edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
    have hPos : 0 < (H0.comap orig).edgeFinset.card := Finset.card_pos.mpr ⟨_, hMem⟩
    omega
  have hMono1 : ∀ u : Fin n', mem solArr u.1 = 1 → mem' solArr u.1 = 1 := fun u hu ↦ by
    by_cases hEx : ∃ v : Fin n_r, orig v = u
    · rcases hEx with ⟨v, rfl⟩; exact hUpd v
    · push Not at hEx; rw [hPres u hEx]; exact hu
  refine ⟨?_, fun v hv ↦ absurd (Finset.mem_univ v) hv, ?_, ?_⟩
  · intro u
    by_cases hEx : ∃ v : Fin n_r, orig v = u
    · rcases hEx with ⟨v, rfl⟩; rw [hUpd v]
    · push Not at hEx; rw [hPres u hEx]; exact h01 u
  · intro u _ v _ hadj hu1
    by_cases huA : ∃ x : Fin n_r, orig x = u
    · rcases huA with ⟨x, rfl⟩
      by_cases hvA : ∃ y : Fin n_r, orig y = v
      · rcases hvA with ⟨y, rfl⟩; exact absurd hadj (hNoAdjAct x y)
      · push Not at hvA; rw [hPres v hvA]; exact hNoNbr x v hadj
    · push Not at huA
      have huOld : mem solArr u.1 = 1 := by rwa [hPres u huA] at hu1
      by_cases hvA : ∃ y : Fin n_r, orig y = v
      · rcases hvA with ⟨y, rfl⟩; have := hNoNbr y u hadj.symm; omega
      · push Not at hvA; rw [hPres v hvA]; exact hInd0 u huOld v hadj
  · intro u _ hu0
    have hNoA : ∀ v : Fin n_r, orig v ≠ u := fun v hEq ↦ by
      have := hUpd v; rw [hEq] at this; omega
    have huOld0 : mem solArr u.1 = 0 := by rwa [hPres u hNoA] at hu0
    rcases hDom0 u hNoA huOld0 with ⟨w, hadj, hw1⟩
    exact ⟨w, Finset.mem_univ w, hadj, hMono1 w hw1⟩

/-- Bijection between edges of `H.comap (dropEmb Pv n_r)` and surviving edges of `H`. -/
private theorem card_edgeFinset_comap_dropEmb {n_r : ℕ} (H : SimpleGraph (Fin n_r))
    [DecidableRel H.Adj] (Elim : Finset (Fin n_r)) (Pv : ℕ → Bool)
    (hPv : ∀ w : Fin n_r, Pv w.1 = true ↔ w ∉ Elim) :
    (H.comap (dropEmb Pv n_r)).edgeFinset.card =
      (H.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∉ Elim).card := by
  classical
  refine Finset.card_bij (fun e _ ↦ Sym2.map (dropEmb Pv n_r) e) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      refine ⟨he, fun x hx ↦ ?_⟩
      change x ∈ s(dropEmb Pv n_r a, dropEmb Pv n_r b) at hx
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact (hPv _).mp (dropEmb_pred Pv n_r a)
      · exact (hPv _).mp (dropEmb_pred Pv n_r b)
  · intro e₁ _ e₂ _ hEq
    exact Sym2.map.injective (dropEmb_injective Pv n_r) hEq
  · intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    rcases he with ⟨hadj, hNotE⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxP : Pv x.1 = true := (hPv x).mpr (hNotE x (Sym2.mem_mk_left x y))
      have hyP : Pv y.1 = true := (hPv y).mpr (hNotE y (Sym2.mem_mk_right x y))
      let a : Fin (filterCount Pv n_r) := ⟨filterCount Pv x.1, filterCount_lt_of_true x.isLt hxP⟩
      let b : Fin (filterCount Pv n_r) := ⟨filterCount Pv y.1, filterCount_lt_of_true y.isLt hyP⟩
      have ha : dropEmb Pv n_r a = x := Fin.ext (dropEmb_filterCount Pv x.isLt hxP)
      have hb : dropEmb Pv n_r b = y := Fin.ext (dropEmb_filterCount Pv y.isLt hyP)
      refine ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr ?_, ?_⟩
      · change H.Adj (dropEmb Pv n_r a) (dropEmb Pv n_r b); rw [ha, hb]; exact hadj
      · change s(dropEmb Pv n_r a, dropEmb Pv n_r b) = s(x, y); rw [ha, hb]

/-! ### Stage B: Commit `I'` and Compact Surviving Graph (`lubyMISPhaseCommitProg`) -/

/-- Strict-CREW program taking `U_q` (`arr 4`), extracting `I' = isolated(H[U_q])`, committing
`solArr[origId[v]] := 1` for `v ∈ I'`, marking `keep = (I' ∪ N_H(I'))^c`, and compacting
`(H, origId)` via `lubyCompactGraphProg`.
Inputs: `env 0 = n_r`, `env 1 = 2 * m_r`,
`arr 0 = adjOff`, `arr 1 = adjData`, `arr 2 = origId`, `arr 3 = solArr`, `arr 4 = inUq`.
Outputs: `env 0 = n_next`, `env 1 = m_next`,
`arr 0 = adjOffNew`, `arr 1 = adjDataNew`, `arr 2 = origIdNew`, `arr 3 = solArr` (updated). -/
def lubyMISPhaseCommitProg : PRAMProg :=
  .seq (.allocFill 5 15 (.reg 1) (.load 4 (.load 1 (.reg 15)))) <|
  .seq (.call [.reg 1] [5] [2] [6] prefixSumProg) <|
  .seq (.allocFill 7 15 (.reg 0)
    (.mul (.load 4 (.reg 15))
      (.eq (.sub (.load 6 (.load 0 (.add (.reg 15) (.const 1))))
        (.load 6 (.load 0 (.reg 15)))) (.const 0)))) <|
  .seq (.parWrite 15 (.reg 0) (.load 7 (.reg 15)) 3 (.load 2 (.reg 15)) (.const 1)) <|
  .seq (.allocFill 8 15 (.reg 1) (.load 7 (.load 1 (.reg 15)))) <|
  .seq (.call [.reg 1] [8] [3] [9] prefixSumProg) <|
  .seq (.allocFill 10 15 (.reg 0)
    (.mul (.eq (.load 7 (.reg 15)) (.const 0))
      (.eq (.sub (.load 9 (.load 0 (.add (.reg 15) (.const 1))))
        (.load 9 (.load 0 (.reg 15)))) (.const 0)))) <|
  .seq (.call [.reg 0] [0, 1, 10, 2] [4] [11, 12, 13, 14, 15, 16] lubyCompactGraphProg) <|
  .seq (.setReg 5 (.div (.load 11 (.reg 4)) (.const 2))) <|
  .seq (.copyArrReg 0 11) <|
  .seq (.copyArrReg 1 12) <|
  .seq (.copyArrReg 2 13) <|
  .seq (.setReg 0 (.reg 4)) <|
  .setReg 1 (.reg 5)

/-- Exact strict-CREW specification of `lubyMISPhaseCommitProg`. -/
private theorem eval_lubyMISPhaseCommitProg {w n' n_r : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {orig : Fin n_r → Fin n'} {U_q : Finset (Fin n_r)} {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 16 * (n' + n_r + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = n_r) (he1 : s.env 1 = 2 * H.edgeFinset.card)
    (hFresh : ∀ q ∈ [0, 1, 2, 3, 4], ¬ AllocUnder s.scope s.nextArr (s.arrEnv q))
    (hDisjSol : ∀ q ∈ [0, 1, 2, 4], s.arrEnv 3 ≠ s.arrEnv q)
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hOrig : ∀ v : Fin n_r, s.mem (s.arrEnv 2) v.1 = (orig v).1)
    (hOrigInj : Function.Injective orig)
    (hInU : ∀ v : Fin n_r, s.mem (s.arrEnv 4) v.1 = if v ∈ U_q then 1 else 0) :
    let m_r := H.edgeFinset.card
    let I' := U_q.filter fun v ↦ ∀ u ∈ U_q, ¬ H.Adj v u
    let Elim := Finset.univ.filter fun w : Fin n_r ↦ w ∈ I' ∨ ∃ v ∈ I', H.Adj w v
    ∃ s' W D R T_set, ∃ (n_next : ℕ) (emb : Fin n_next → Fin n_r),
      Eval .crew w lubyMISPhaseCommitProg s s' W D R T_set ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      n_next ≤ n_r ∧
      s'.env 0 = n_next ∧ s'.env 1 = (H.comap emb).edgeFinset.card ∧
      (∀ q ∈ [0, 1, 2], AllocUnder s.scope s.nextArr (s'.arrEnv q)) ∧
      s'.arrEnv 3 = s.arrEnv 3 ∧
      (∀ aid idx, aid ≠ s.arrEnv 3 → ¬ AllocUnder s.scope s.nextArr aid →
        s'.mem aid idx = s.mem aid idx) ∧
      (∀ u : Fin n', (∃ v ∈ I', orig v = u) → s'.mem (s.arrEnv 3) u.1 = 1) ∧
      (∀ u : Fin n', (∀ v ∈ I', orig v ≠ u) → s'.mem (s.arrEnv 3) u.1 = s.mem (s.arrEnv 3) u.1) ∧
      Function.Injective emb ∧
      (∀ w : Fin n_r, (∃ k : Fin n_next, emb k = w) ↔ w ∉ Elim) ∧
      (H.comap emb).edgeFinset.card = (H.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∉ Elim).card ∧
      CSRGraph (H.comap emb) w s'.mem (s'.arrEnv 0) (s'.arrEnv 1) ∧
      (∀ k : Fin n_next, s'.mem (s'.arrEnv 2) k.1 = (orig (emb k)).1) ∧
      W ≤ 6500 * (n_r + 2 * m_r + 2) ∧
      D ≤ 2500 * (Nat.clog 2 (n_r + 2 * m_r + 2) + 1) + 2500 := by
  intro m_r I' Elim
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hEnd := hCSR.off_end_eq_two_mul_edges
  -- Step 1: `allocFill 5` (`uNbrFlag[j] = inUq[adjData[j]]`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 5) (var := 15) (countExpr := .reg 1)
      (valExpr := .load 4 (.load 1 (.reg 15))) (s := s)
      (WExpr.fits_reg (by rw [he1]; omega))
      (fun j hj ↦ by
        have hjm : j < 2 * m_r := by simpa [he1] using hj
        rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hjm)).exists with ⟨v, hv1, hv2⟩
        have huLt := (hCSR.adj_mem v j hv1 hv2).1
        have hF1 : (WExpr.load 1 (.reg 15)).Fits w s.mem s.arrEnv (Function.update s.env 15 j) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self]; omega)
        exact ⟨by omega, WExpr.fits_load hF1 (by
          simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self]
          change s.mem (s.arrEnv 4) (⟨s.mem (s.arrEnv 1) j, huLt⟩ : Fin n_r).1 < 2 ^ w
          rw [hInU]; split_ifs <;> omega)⟩) with
    ⟨s1, hE1, hs1Sc, hs1Nx, hs1A5, hs1AOth, hs1E, hs1W, hs1O, _, _⟩
  have hs1Pres0 : ∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid idx = s.mem aid idx :=
    fun aid idx hNA ↦ hs1O aid idx (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  -- Step 2: `call prefixSumProg` on `uNbrFlag` → `arr 6 = prefU`
  let sc2 : PRAMState :=
    { mem := s1.mem
      env := fun q ↦ ([WExpr.reg 1].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD q 0
      arrEnv := fun q ↦ s1.arrEnv ([5].getD q 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hsc2_0 : sc2.env 0 = 2 * m_r := by simp [sc2, hs1E, he1, m_r]
  have huFlagLe : ∀ j < 2 * m_r, sc2.mem (sc2.arrEnv 0) j ≤ 1 := fun j hj ↦ by
    change s1.mem (s1.arrEnv 5) j ≤ 1
    rw [hs1A5, hs1W j (by rw [WExpr.eval_reg, he1]; exact hj)]
    rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hj)).exists with ⟨v, hv1, hv2⟩
    have huLt := (hCSR.adj_mem v j hv1 hv2).1
    simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self]
    change s.mem (s.arrEnv 4) (⟨s.mem (s.arrEnv 1) j, huLt⟩ : Fin n_r).1 ≤ 1
    rw [hInU]; split_ifs <;> omega
  have hSumULe : ∑ j ∈ Finset.range (2 * m_r), sc2.mem (sc2.arrEnv 0) j ≤ 2 * m_r := by
    calc ∑ j ∈ Finset.range (2 * m_r), sc2.mem (sc2.arrEnv 0) j
        ≤ ∑ _j ∈ Finset.range (2 * m_r), 1 :=
          Finset.sum_le_sum fun j hj ↦ huFlagLe j (Finset.mem_range.mp hj)
      _ = 2 * m_r := by simp
  rcases eval_prefixSumProg (w := w) (s := sc2) hw (by rw [hsc2_0]; omega)
      (by rw [hsc2_0]; omega) with
    ⟨sb2, W2, D2, _, _, hEb2, _, _, hsb2A0, hTb2, _, _, hsb2Mem, hW2, hD2⟩
  have hCall2 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [5])
    (retRegs := [2]) (retArrs := [6]) (body := prefixSumProg) (s := s1)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs1E, he1]; omega)) hEb2
  set s2 : PRAMState :=
    { s1 with
      mem := sb2.mem
      env := writeRegs s1.env [2] ((List.range 1).map sb2.env)
      arrEnv := writeRegs s1.arrEnv [6] ((List.range 1).map sb2.arrEnv)
      nextArr := s1.nextArr + 1 }
  have hs2Nx : s2.nextArr = s1.nextArr + 1 := rfl
  have hs2Pres0 : ∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid idx = s.mem aid idx :=
    fun aid idx hNA ↦
      (Eval.mem_eq_of_not_writes hEb2 fun hT ↦
        hNA (AllocUnder.mono (by omega) (hs1Sc ▸ AllocUnder.of_child (hTb2 aid idx hT)))).trans
        (hs1Pres0 aid idx hNA)
  have hs2A : ∀ q ∈ [0, 1, 2, 3, 4], s2.arrEnv q = s.arrEnv q := fun q hq ↦ by
    have h5 : q ≠ 5 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    have h6 : q ≠ 6 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    simp [s2, List.range_one, h6, hs1AOth q h5]
  have hs2M : ∀ q ∈ [0, 1, 2, 3, 4], ∀ idx, s2.mem (s2.arrEnv q) idx = s.mem (s.arrEnv q) idx :=
    fun q hq idx ↦ by rw [hs2A q hq]; exact hs2Pres0 _ idx (hFresh q hq)
  have hs2PrefU : ∀ i ≤ 2 * m_r, s2.mem (s2.arrEnv 6) i =
      ∑ j ∈ Finset.range i, sc2.mem (sc2.arrEnv 0) j := fun i hi ↦ by
    have hA6 : s2.arrEnv 6 = sb2.arrEnv 0 := by simp [s2, List.range_one]
    rw [hA6]; change sb2.mem (sb2.arrEnv 0) i = _; exact hsb2Mem i (by rw [hsc2_0]; exact hi)
  have hs2NbrU : ∀ v : Fin n_r,
      s2.mem (s2.arrEnv 6) (s.mem (s.arrEnv 0) (v.1 + 1)) -
        s2.mem (s2.arrEnv 6) (s.mem (s.arrEnv 0) v.1) =
      (U_q.filter fun u ↦ H.Adj v u).card := fun v ↦ by
    have h1 : s.mem (s.arrEnv 0) v.1 ≤ s.mem (s.arrEnv 0) (v.1 + 1) := by
      have := hCSR.off_succ v; omega
    have h2 : s.mem (s.arrEnv 0) (v.1 + 1) ≤ 2 * m_r :=
      hEnd ▸ hCSR.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n_r)
    rw [hs2PrefU _ h2, hs2PrefU _ (le_trans h1 h2), sum_range_sub_eq_sum_Ico _ h1]
    have hEq : ∑ j ∈ Finset.Ico (s.mem (s.arrEnv 0) v.1) (s.mem (s.arrEnv 0) (v.1 + 1)),
        sc2.mem (sc2.arrEnv 0) j =
        ∑ j ∈ Finset.Ico (s.mem (s.arrEnv 0) v.1) (s.mem (s.arrEnv 0) (v.1 + 1)),
          (if h : s.mem (s.arrEnv 1) j < n_r then
            (if (⟨s.mem (s.arrEnv 1) j, h⟩ : Fin n_r) ∈ U_q then 1 else 0) else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Ico.mp hj with ⟨ha, hb⟩
      have huLt := (hCSR.adj_mem v j ha hb).1
      change s1.mem (s1.arrEnv 5) j = _
      rw [hs1A5, hs1W j (by rw [WExpr.eval_reg, he1]; exact lt_of_lt_of_le hb h2)]
      simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, huLt, ↓reduceDIte]
      change s.mem (s.arrEnv 4) (⟨s.mem (s.arrEnv 1) j, huLt⟩ : Fin n_r).1 = _
      exact hInU ⟨s.mem (s.arrEnv 1) j, huLt⟩
    rw [hEq, hCSR.sum_slice_eq_neighborFinset v (g := fun u ↦ if u ∈ U_q then 1 else 0)]
    rw [← Finset.card_filter]
    congr 1; ext u; simp [SimpleGraph.mem_neighborFinset, and_comm]
  -- Step 3: `allocFill 7` (`inI[v] = 1 ↔ v ∈ I'`)
  have hs2E0 : s2.env 0 = n_r := by simp [s2, List.range_one, hs1E, he0]
  have hs2E1 : s2.env 1 = 2 * m_r := by simp [s2, List.range_one, hs1E, he1, m_r]
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 7) (var := 15) (countExpr := .reg 0)
      (valExpr := .mul (.load 4 (.reg 15))
        (.eq (.sub (.load 6 (.load 0 (.add (.reg 15) (.const 1))))
          (.load 6 (.load 0 (.reg 15)))) (.const 0)))
      (s := s2) (WExpr.fits_reg (by rw [hs2E0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs2E0] using hv
        have hOff1 : s.mem (s.arrEnv 0) (v + 1) ≤ 2 * m_r :=
          hEnd ▸ hCSR.off_mono (Nat.succ_le_of_lt hvn) (le_refl n_r)
        have hOff0 : s.mem (s.arrEnv 0) v ≤ 2 * m_r :=
          hEnd ▸ hCSR.off_mono (le_of_lt hvn) (le_refl n_r)
        have hP1 : s2.mem (s2.arrEnv 6) (s.mem (s.arrEnv 0) (v + 1)) ≤ 2 * m_r := by
          rw [hs2PrefU _ hOff1]
          exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hOff1)) hSumULe
        have hP0 : s2.mem (s2.arrEnv 6) (s.mem (s.arrEnv 0) v) ≤ 2 * m_r := by
          rw [hs2PrefU _ hOff0]
          exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hOff0)) hSumULe
        have hF4 : (WExpr.load 4 (.reg 15)).Fits w s2.mem s2.arrEnv (Function.update s2.env 15 v) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs2M 4 (by decide)]
                change s.mem (s.arrEnv 4) (⟨v, hvn⟩ : Fin n_r).1 < 2 ^ w
                rw [hInU]; split_ifs <;> omega)
        have hFSub : (WExpr.sub (.load 6 (.load 0 (.add (.reg 15) (.const 1))))
            (.load 6 (.load 0 (.reg 15)))).Fits w s2.mem s2.arrEnv (Function.update s2.env 15 v) :=
          WExpr.fits_sub
            (WExpr.fits_load (WExpr.fits_load
              (WExpr.fits_add (WExpr.fits_reg (by simp; omega))
                (WExpr.fits_const (c := 1) (by omega)) (by simp; omega))
              (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                  Function.update_self, hs2M 0 (by decide)]; omega))
              (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                  WordBinOp.eval_add, Function.update_self, hs2M 0 (by decide)]; omega))
            (WExpr.fits_load (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self, hs2M 0 (by decide)]; omega))
              (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                  hs2M 0 (by decide)]; omega))
        exact ⟨by omega, WExpr.fits_mul hF4
          (WExpr.fits_eq (by omega) hFSub (WExpr.fits_const (c := 0) (by omega)))
          (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
              WordBinOp.eval_eq, Function.update_self, hs2M 4 (by decide)]
              change s.mem (s.arrEnv 4) (⟨v, hvn⟩ : Fin n_r).1 * _ < 2 ^ w
              rw [hInU]
              refine lt_of_le_of_lt (Nat.mul_le_mul (n₂ := 1) (m₂ := 1) ?_ ?_) (by omega)
              · exact ite_one_zero_le_one _
              · exact ite_one_zero_le_one _)⟩) with
    ⟨s3, hE3, hs3Sc, hs3Nx, hs3A7, hs3AOth, hs3E, hs3W, hs3O, _, _⟩
  have hs3Pres0 : ∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid idx = s.mem aid idx :=
    fun aid idx hNA ↦
      (hs3O aid idx (AllocUnder.ne_of_not
        (fun hA ↦ hNA (by rw [hs1Sc] at hA; exact AllocUnder.mono (by omega) hA))
        (AllocUnder.self _ _))).trans (hs2Pres0 aid idx hNA)
  have hs3A : ∀ q ∈ [0, 1, 2, 3, 4], s3.arrEnv q = s.arrEnv q := fun q hq ↦ by
    have h7 : q ≠ 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    rw [hs3AOth q h7]; exact hs2A q hq
  have hs3M : ∀ q ∈ [0, 1, 2, 3, 4], ∀ idx, s3.mem (s3.arrEnv q) idx = s.mem (s.arrEnv q) idx :=
    fun q hq idx ↦ by rw [hs3A q hq]; exact hs3Pres0 _ idx (hFresh q hq)
  have hs3InI : ∀ v : Fin n_r, s3.mem (s3.arrEnv 7) v.1 = if v ∈ I' then 1 else 0 := fun v ↦ by
    rw [hs3A7, hs3W v.1 (by rw [WExpr.eval_reg, hs2E0]; exact v.isLt)]
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
        WordBinOp.eval_mul, WordBinOp.eval_eq, WordBinOp.eval_sub, WordBinOp.eval_add,
        Function.update_self, hs2M 4 (by decide), hs2M 0 (by decide), hInU v, hs2NbrU v, I',
        Finset.mem_filter]
    have hCard0 : (U_q.filter fun u ↦ H.Adj v u).card = 0 ↔ ∀ u ∈ U_q, ¬ H.Adj v u := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    by_cases hU : v ∈ U_q <;> by_cases hIso : ∀ u ∈ U_q, ¬ H.Adj v u <;> simp [hU, hIso, hCard0]
  -- Step 4: `parWrite` committing `solArr[origId[v]] := 1` for `v ∈ I'`
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (arrReg := 3)
      (countExpr := .reg 0) (condExpr := .load 7 (.reg 15))
      (idxExpr := .load 2 (.reg 15)) (valExpr := .const 1) (s := s3)
      (WExpr.fits_reg (by rw [hs3E, hs2E0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs3E, hs2E0] using hv
        refine ⟨by omega,
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self]
                change s3.mem (s3.arrEnv 7) (⟨v, hvn⟩ : Fin n_r).1 < 2 ^ w
                rw [hs3InI]; split_ifs <;> omega),
          fun _ ↦ ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs3M 2 (by decide)]
                change s.mem (s.arrEnv 2) (⟨v, hvn⟩ : Fin n_r).1 < 2 ^ w
                rw [hOrig]; have := (orig ⟨v, hvn⟩).isLt; omega),
            WExpr.fits_const (c := 1) (by omega)⟩⟩)
      (fun t₁ h1 t₂ h2 _ _ hEq ↦ by
        have ht1 : t₁ < n_r := by simpa [hs3E, hs2E0] using h1
        have ht2 : t₂ < n_r := by simpa [hs3E, hs2E0] using h2
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs3M 2 (by decide)] at hEq
        have hO1 := hOrig ⟨t₁, ht1⟩; have hO2 := hOrig ⟨t₂, ht2⟩
        have hFin : orig ⟨t₁, ht1⟩ = orig ⟨t₂, ht2⟩ := Fin.ext (hO1.symm.trans (hEq.trans hO2))
        exact congrArg Fin.val (hOrigInj hFin)) with
    ⟨mem4, hE4, hs4W, hs4O⟩
  set s4 : PRAMState := { s3 with mem := mem4 }
  have hs4A7Ne3 : s3.arrEnv 7 ≠ s.arrEnv 3 := by
    rw [hs3A7]; exact fun hEq ↦ hFresh 3 (by decide) (by
      rw [← hEq]; change AllocUnder s.scope s.nextArr ((s1.nextArr + 1) :: s1.scope)
      rw [hs1Sc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _))
  have hs4PresNe3 : ∀ aid idx, aid ≠ s.arrEnv 3 → s4.mem aid idx = s3.mem aid idx :=
    fun aid idx hNe ↦ hs4O aid idx (Or.inl (by rw [hs3A 3 (by decide)]; exact hNe))
  have hs4M012 : ∀ q ∈ [0, 1, 2], ∀ idx, s4.mem (s4.arrEnv q) idx = s.mem (s.arrEnv q) idx :=
    fun q hq idx ↦ by
      have hq' : q ∈ [0, 1, 2, 3, 4] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega
      have hNe : s3.arrEnv q ≠ s.arrEnv 3 := by
        rw [hs3A q hq']
        exact Ne.symm (hDisjSol q (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega))
      change s4.mem (s3.arrEnv q) idx = _
      rw [hs4PresNe3 _ idx hNe]
      exact hs3M q hq' idx
  have hs4InI : ∀ v : Fin n_r, s4.mem (s4.arrEnv 7) v.1 = if v ∈ I' then 1 else 0 := fun v ↦ by
    change s4.mem (s3.arrEnv 7) v.1 = _
    rw [hs4PresNe3 _ v.1 hs4A7Ne3]; exact hs3InI v
  have hs4SolUpd : ∀ u : Fin n', (∃ v ∈ I', orig v = u) → s4.mem (s.arrEnv 3) u.1 = 1 := by
    rintro u ⟨v, hvI, rfl⟩
    have hW := hs4W v.1 (by rw [WExpr.eval_reg, hs3E, hs2E0]; exact v.isLt)
      (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs3InI v, hvI,
          ↓reduceIte]; omega)
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, Function.update_self,
        hs3M 2 (by decide), hOrig v, hs3A 3 (by decide)] at hW
    exact hW
  have hs4SolPres : ∀ u : Fin n', (∀ v ∈ I', orig v ≠ u) →
      s4.mem (s.arrEnv 3) u.1 = s.mem (s.arrEnv 3) u.1 := fun u hNo ↦ by
    have hO := hs4O (s.arrEnv 3) u.1 (Or.inr fun t ht hCond ↦ by
      have htn : t < n_r := by simpa [hs3E, hs2E0] using ht
      simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self] at hCond ⊢
      have htI : (⟨t, htn⟩ : Fin n_r) ∈ I' := by
        by_contra hN; have := hs3InI ⟨t, htn⟩; simp only [hN, ↓reduceIte] at this; exact hCond this
      rw [hs3M 2 (by decide), hOrig ⟨t, htn⟩]
      exact fun hEq ↦ hNo ⟨t, htn⟩ htI (Fin.ext hEq))
    exact hO.trans (hs3Pres0 _ u.1 (hFresh 3 (by decide)))
  -- Step 5: `allocFill 8` (`iNbrFlag[j] = inI[adjData[j]]`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 8) (var := 15) (countExpr := .reg 1)
      (valExpr := .load 7 (.load 1 (.reg 15))) (s := s4)
      (WExpr.fits_reg (by change s3.env 1 < 2 ^ w; rw [hs3E, hs2E1]; omega))
      (fun j hj ↦ by
        have hjm : j < 2 * m_r := by simpa [s4, hs3E, hs2E1] using hj
        rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hjm)).exists with ⟨v, hv1, hv2⟩
        have huLt := (hCSR.adj_mem v j hv1 hv2).1
        have hF1 : (WExpr.load 1 (.reg 15)).Fits w s4.mem s4.arrEnv (Function.update s4.env 15 j) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs4M012 1 (by decide)]; omega)
        exact ⟨by omega, WExpr.fits_load hF1 (by
          simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs4M012 1 (by decide)]
          change s4.mem (s4.arrEnv 7) (⟨s.mem (s.arrEnv 1) j, huLt⟩ : Fin n_r).1 < 2 ^ w
          rw [hs4InI]; split_ifs <;> omega)⟩) with
    ⟨s5, hE5, hs5Sc, hs5Nx, hs5A8, hs5AOth, hs5E, hs5W, hs5O, _, _⟩
  have hs5Pres4 :
      ∀ aid idx, ¬ AllocUnder s4.scope s4.nextArr aid → s5.mem aid idx = s4.mem aid idx :=
    fun aid idx hNA ↦ hs5O aid idx (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  -- Step 6: `call prefixSumProg` on `iNbrFlag` → `arr 9 = prefI`
  let sc6 : PRAMState :=
    { mem := s5.mem
      env := fun q ↦ ([WExpr.reg 1].map (WExpr.eval w s5.mem s5.arrEnv s5.env)).getD q 0
      arrEnv := fun q ↦ s5.arrEnv ([8].getD q 0)
      scope := s5.nextArr :: s5.scope
      nextArr := 0 }
  have hsc6_0 : sc6.env 0 = 2 * m_r := by simp [sc6, hs5E, s4, hs3E, hs2E1]
  have hiFlagLe : ∀ j < 2 * m_r, sc6.mem (sc6.arrEnv 0) j ≤ 1 := fun j hj ↦ by
    change s5.mem (s5.arrEnv 8) j ≤ 1
    rw [hs5A8, hs5W j (by change j < s3.env 1; rw [hs3E, hs2E1]; exact hj)]
    rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hj)).exists with ⟨v, hv1, hv2⟩
    have huLt := (hCSR.adj_mem v j hv1 hv2).1
    simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs4M012 1 (by decide)]
    change s4.mem (s4.arrEnv 7) (⟨s.mem (s.arrEnv 1) j, huLt⟩ : Fin n_r).1 ≤ 1
    rw [hs4InI]; split_ifs <;> omega
  have hSumILe : ∑ j ∈ Finset.range (2 * m_r), sc6.mem (sc6.arrEnv 0) j ≤ 2 * m_r := by
    calc ∑ j ∈ Finset.range (2 * m_r), sc6.mem (sc6.arrEnv 0) j
        ≤ ∑ _j ∈ Finset.range (2 * m_r), 1 :=
          Finset.sum_le_sum fun j hj ↦ hiFlagLe j (Finset.mem_range.mp hj)
      _ = 2 * m_r := by simp
  rcases eval_prefixSumProg (w := w) (s := sc6) hw (by rw [hsc6_0]; omega)
      (by rw [hsc6_0]; omega) with
    ⟨sb6, W6, D6, _, _, hEb6, _, _, hsb6A0, hTb6, _, _, hsb6Mem, hW6, hD6⟩
  have hCall6 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [8])
    (retRegs := [3]) (retArrs := [9]) (body := prefixSumProg) (s := s5)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs5E]; change s3.env 1 < 2 ^ w; rw [hs3E, hs2E1]; omega)) hEb6
  set s6 : PRAMState :=
    { s5 with
      mem := sb6.mem
      env := writeRegs s5.env [3] ((List.range 1).map sb6.env)
      arrEnv := writeRegs s5.arrEnv [9] ((List.range 1).map sb6.arrEnv)
      nextArr := s5.nextArr + 1 }
  have hs6Nx : s6.nextArr = s5.nextArr + 1 := rfl
  have hs6Pres4 :
      ∀ aid idx, ¬ AllocUnder s4.scope s4.nextArr aid → s6.mem aid idx = s4.mem aid idx :=
    fun aid idx hNA ↦
      (Eval.mem_eq_of_not_writes hEb6 fun hT ↦
        hNA (AllocUnder.mono (by omega) (hs5Sc ▸ AllocUnder.of_child (hTb6 aid idx hT)))).trans
        (hs5Pres4 aid idx hNA)
  have hs6A : ∀ q ∈ [0, 1, 2, 3, 7], s6.arrEnv q = s4.arrEnv q := fun q hq ↦ by
    have h8 : q ≠ 8 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    have h9 : q ≠ 9 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    simp [s6, List.range_one, h9, hs5AOth q h8]
  have hs4NA :
      ∀ q ∈ [0, 1, 2, 3, 7], ¬ AllocUnder s4.scope s4.nextArr (s4.arrEnv q) := fun q hq ↦ by
    change ¬ AllocUnder s3.scope s3.nextArr (s3.arrEnv q)
    rw [hs3Sc, hs3Nx]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [hs3A 0 (by decide)]
      exact fun hA ↦ hFresh 0 (by decide) (hs1Sc ▸ AllocUnder.mono (by omega) hA)
    · rw [hs3A 1 (by decide)]
      exact fun hA ↦ hFresh 1 (by decide) (hs1Sc ▸ AllocUnder.mono (by omega) hA)
    · rw [hs3A 2 (by decide)]
      exact fun hA ↦ hFresh 2 (by decide) (hs1Sc ▸ AllocUnder.mono (by omega) hA)
    · rw [hs3A 3 (by decide)]
      exact fun hA ↦ hFresh 3 (by decide) (hs1Sc ▸ AllocUnder.mono (by omega) hA)
    · rw [hs3A7]; exact not_allocUnder_cons_of_lt (by omega)
  have hs6M4 : ∀ q ∈ [0, 1, 2, 3, 7], ∀ idx, s6.mem (s6.arrEnv q) idx = s4.mem (s4.arrEnv q) idx :=
    fun q hq idx ↦ by rw [hs6A q hq]; exact hs6Pres4 _ idx (hs4NA q hq)
  have hs6PrefI : ∀ i ≤ 2 * m_r, s6.mem (s6.arrEnv 9) i =
      ∑ j ∈ Finset.range i, sc6.mem (sc6.arrEnv 0) j := fun i hi ↦ by
    have hA9 : s6.arrEnv 9 = sb6.arrEnv 0 := by simp [s6, List.range_one]
    rw [hA9]; change sb6.mem (sb6.arrEnv 0) i = _; exact hsb6Mem i (by rw [hsc6_0]; exact hi)
  have hs6NbrI : ∀ w : Fin n_r,
      s6.mem (s6.arrEnv 9) (s.mem (s.arrEnv 0) (w.1 + 1)) -
        s6.mem (s6.arrEnv 9) (s.mem (s.arrEnv 0) w.1) =
      (I'.filter fun v ↦ H.Adj w v).card := fun w ↦ by
    have h1 : s.mem (s.arrEnv 0) w.1 ≤ s.mem (s.arrEnv 0) (w.1 + 1) := by
      have := hCSR.off_succ w; omega
    have h2 : s.mem (s.arrEnv 0) (w.1 + 1) ≤ 2 * m_r :=
      hEnd ▸ hCSR.off_mono (Nat.succ_le_of_lt w.isLt) (le_refl n_r)
    rw [hs6PrefI _ h2, hs6PrefI _ (le_trans h1 h2), sum_range_sub_eq_sum_Ico _ h1]
    have hEq : ∑ j ∈ Finset.Ico (s.mem (s.arrEnv 0) w.1) (s.mem (s.arrEnv 0) (w.1 + 1)),
        sc6.mem (sc6.arrEnv 0) j =
        ∑ j ∈ Finset.Ico (s.mem (s.arrEnv 0) w.1) (s.mem (s.arrEnv 0) (w.1 + 1)),
          (if h : s.mem (s.arrEnv 1) j < n_r then
            (if (⟨s.mem (s.arrEnv 1) j, h⟩ : Fin n_r) ∈ I' then 1 else 0) else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Ico.mp hj with ⟨ha, hb⟩
      have huLt := (hCSR.adj_mem w j ha hb).1
      change s5.mem (s5.arrEnv 8) j = _
      rw [hs5A8, hs5W j (by change j < s3.env 1; rw [hs3E, hs2E1]; exact lt_of_lt_of_le hb h2)]
      simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs4M012 1 (by decide), huLt,
          ↓reduceDIte]
      change s4.mem (s4.arrEnv 7) (⟨s.mem (s.arrEnv 1) j, huLt⟩ : Fin n_r).1 = _
      exact hs4InI ⟨s.mem (s.arrEnv 1) j, huLt⟩
    rw [hEq, hCSR.sum_slice_eq_neighborFinset w (g := fun v ↦ if v ∈ I' then 1 else 0)]
    rw [← Finset.card_filter]
    congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, and_comm]
  -- Step 7: `allocFill 10` (`keep[w] = 1 ↔ w ∉ Elim`)
  have hs6E0 : s6.env 0 = n_r := by simp [s6, List.range_one, hs5E, s4, hs3E, hs2E0]
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 10) (var := 15) (countExpr := .reg 0)
      (valExpr := .mul (.eq (.load 7 (.reg 15)) (.const 0))
        (.eq (.sub (.load 9 (.load 0 (.add (.reg 15) (.const 1))))
          (.load 9 (.load 0 (.reg 15)))) (.const 0)))
      (s := s6) (WExpr.fits_reg (by rw [hs6E0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs6E0] using hv
        have hOff1 : s.mem (s.arrEnv 0) (v + 1) ≤ 2 * m_r :=
          hEnd ▸ hCSR.off_mono (Nat.succ_le_of_lt hvn) (le_refl n_r)
        have hOff0 : s.mem (s.arrEnv 0) v ≤ 2 * m_r :=
          hEnd ▸ hCSR.off_mono (le_of_lt hvn) (le_refl n_r)
        have hP1 : s6.mem (s6.arrEnv 9) (s.mem (s.arrEnv 0) (v + 1)) ≤ 2 * m_r := by
          rw [hs6PrefI _ hOff1]
          exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hOff1)) hSumILe
        have hP0 : s6.mem (s6.arrEnv 9) (s.mem (s.arrEnv 0) v) ≤ 2 * m_r := by
          rw [hs6PrefI _ hOff0]
          exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hOff0)) hSumILe
        have hF7 : (WExpr.load 7 (.reg 15)).Fits w s6.mem s6.arrEnv (Function.update s6.env 15 v) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs6M4 7 (by decide)]
                change s4.mem (s4.arrEnv 7) (⟨v, hvn⟩ : Fin n_r).1 < 2 ^ w
                rw [hs4InI]; split_ifs <;> omega)
        have hFSub : (WExpr.sub (.load 9 (.load 0 (.add (.reg 15) (.const 1))))
            (.load 9 (.load 0 (.reg 15)))).Fits w s6.mem s6.arrEnv (Function.update s6.env 15 v) :=
          WExpr.fits_sub
            (WExpr.fits_load (WExpr.fits_load
              (WExpr.fits_add (WExpr.fits_reg (by simp; omega))
                (WExpr.fits_const (c := 1) (by omega)) (by simp; omega))
              (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                  Function.update_self, hs6M4 0 (by decide), hs4M012 0 (by decide)]; omega))
              (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                  WordBinOp.eval_add, Function.update_self, hs6M4 0 (by decide),
                  hs4M012 0 (by decide)]; omega))
            (WExpr.fits_load (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self, hs6M4 0 (by decide),
                  hs4M012 0 (by decide)]; omega))
              (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                  hs6M4 0 (by decide), hs4M012 0 (by decide)]; omega))
        exact ⟨by omega, WExpr.fits_mul
          (WExpr.fits_eq (by omega) hF7 (WExpr.fits_const (c := 0) (by omega)))
          (WExpr.fits_eq (by omega) hFSub (WExpr.fits_const (c := 0) (by omega)))
          (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
              WordBinOp.eval_eq]
              refine lt_of_le_of_lt (Nat.mul_le_mul (n₂ := 1) (m₂ := 1) ?_ ?_) (by omega)
              · exact ite_one_zero_le_one _
              · exact ite_one_zero_le_one _)⟩) with
    ⟨s7, hE7, hs7Sc, hs7Nx, hs7A10, hs7AOth, hs7E, hs7W, hs7O, _, _⟩
  have hs7Pres6 :
      ∀ aid idx, ¬ AllocUnder s6.scope s6.nextArr aid → s7.mem aid idx = s6.mem aid idx :=
    fun aid idx hNA ↦ hs7O aid idx (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs7Pres4 :
      ∀ aid idx, ¬ AllocUnder s4.scope s4.nextArr aid → s7.mem aid idx = s4.mem aid idx :=
    fun aid idx hNA ↦
      (hs7Pres6 aid idx fun hA ↦ hNA (by
        change AllocUnder s5.scope (s5.nextArr + 1) aid at hA
        rw [hs5Sc, hs5Nx] at hA; exact AllocUnder.mono (by omega) hA)).trans (hs6Pres4 aid idx hNA)
  have hs7Keep : ∀ w : Fin n_r, s7.mem (s7.arrEnv 10) w.1 = if w ∉ Elim then 1 else 0 := fun w ↦ by
    rw [hs7A10, hs7W w.1 (by rw [WExpr.eval_reg, hs6E0]; exact w.isLt)]
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
        WordBinOp.eval_mul, WordBinOp.eval_eq, WordBinOp.eval_sub, WordBinOp.eval_add,
        Function.update_self, hs6M4 7 (by decide), hs6M4 0 (by decide), hs4M012 0 (by decide),
        hs4InI w, hs6NbrI w, Elim, Finset.mem_filter, Finset.mem_univ, true_and]
    have hCard0 : (I'.filter fun v ↦ H.Adj w v).card = 0 ↔ ¬ ∃ v ∈ I', H.Adj w v := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; push Not; rfl
    by_cases hwI : w ∈ I' <;> by_cases hNbr : ∃ v ∈ I', H.Adj w v <;> simp [hwI, hNbr, hCard0]
  -- Step 8: `call lubyCompactGraphProg`
  let sc8 : PRAMState :=
    { mem := s7.mem
      env := fun q ↦ ([WExpr.reg 0].map (WExpr.eval w s7.mem s7.arrEnv s7.env)).getD q 0
      arrEnv := fun q ↦ s7.arrEnv ([0, 1, 10, 2].getD q 0)
      scope := s7.nextArr :: s7.scope
      nextArr := 0 }
  have hs7A0123 : ∀ q ∈ [0, 1, 2, 3], s7.arrEnv q = s.arrEnv q := fun q hq ↦ by
    have h10 : q ≠ 10 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    rw [hs7AOth q h10, hs6A q
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega)]
    exact hs3A q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega)
  have hs7M012 : ∀ q ∈ [0, 1, 2], ∀ idx, s7.mem (s7.arrEnv q) idx = s.mem (s.arrEnv q) idx :=
    fun q hq idx ↦ by
      have hNA : ¬ AllocUnder s4.scope s4.nextArr (s4.arrEnv q) :=
        hs4NA q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega)
      have hA : s7.arrEnv q = s4.arrEnv q := by
        rw [hs7A0123 q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega)]
        exact (hs3A q
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega)).symm
      rw [hA, hs7Pres4 _ idx hNA]; exact hs4M012 q hq idx
  have hs7CSR : CSRGraph H w s7.mem (s7.arrEnv 0) (s7.arrEnv 1) :=
    ⟨by rw [hs7M012 0 (by decide)]; exact hCSR.off_zero,
     fun v ↦ by rw [hs7M012 0 (by decide), hs7M012 0 (by decide)]; exact hCSR.off_succ v,
     by rw [hs7M012 0 (by decide)]; exact hCSR.total_lt, hCSR.n_lt,
     fun v j a b ↦ by
       rw [hs7M012 0 (by decide)] at a b; rw [hs7M012 1 (by decide)]; exact hCSR.adj_mem v j a b,
     fun v j₁ j₂ a b c d e ↦ by
       rw [hs7M012 0 (by decide)] at a b c d
       rw [hs7M012 1 (by decide), hs7M012 1 (by decide)] at e
       exact hCSR.adj_nodup v j₁ j₂ a b c d e⟩
  have hs7NA :
      ∀ q ∈ [0, 1, 2, 3, 10], ¬ AllocUnder s7.scope s7.nextArr (s7.arrEnv q) := fun q hq ↦ by
    rw [hs7Sc, hs7Nx]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [hs7A0123 0 (by decide)]; exact fun hA ↦ hFresh 0 (by decide) (by
        change AllocUnder s5.scope (s5.nextArr + 1 + 1) _ at hA
        rw [hs5Sc, hs5Nx] at hA; change AllocUnder s3.scope (s3.nextArr + 1 + 1 + 1) _ at hA
        rw [hs3Sc, hs3Nx, hs2Nx, hs1Sc, hs1Nx] at hA; exact AllocUnder.mono (by omega) hA)
    · rw [hs7A0123 1 (by decide)]; exact fun hA ↦ hFresh 1 (by decide) (by
        change AllocUnder s5.scope (s5.nextArr + 1 + 1) _ at hA
        rw [hs5Sc, hs5Nx] at hA; change AllocUnder s3.scope (s3.nextArr + 1 + 1 + 1) _ at hA
        rw [hs3Sc, hs3Nx, hs2Nx, hs1Sc, hs1Nx] at hA; exact AllocUnder.mono (by omega) hA)
    · rw [hs7A0123 2 (by decide)]; exact fun hA ↦ hFresh 2 (by decide) (by
        change AllocUnder s5.scope (s5.nextArr + 1 + 1) _ at hA
        rw [hs5Sc, hs5Nx] at hA; change AllocUnder s3.scope (s3.nextArr + 1 + 1 + 1) _ at hA
        rw [hs3Sc, hs3Nx, hs2Nx, hs1Sc, hs1Nx] at hA; exact AllocUnder.mono (by omega) hA)
    · rw [hs7A0123 3 (by decide)]; exact fun hA ↦ hFresh 3 (by decide) (by
        change AllocUnder s5.scope (s5.nextArr + 1 + 1) _ at hA
        rw [hs5Sc, hs5Nx] at hA; change AllocUnder s3.scope (s3.nextArr + 1 + 1 + 1) _ at hA
        rw [hs3Sc, hs3Nx, hs2Nx, hs1Sc, hs1Nx] at hA; exact AllocUnder.mono (by omega) hA)
    · rw [hs7A10]; exact not_allocUnder_cons_of_lt (by omega)
  let Pv : ℕ → Bool := fun v ↦ decide (sc8.mem (sc8.arrEnv 2) v = 1)
  have hPv : ∀ w : Fin n_r, Pv w.1 = true ↔ w ∉ Elim := fun w ↦ by
    change decide (s7.mem (s7.arrEnv 10) w.1 = 1) = true ↔ _
    rw [hs7Keep w]; by_cases h : w ∉ Elim <;> simp [h]
  rcases eval_lubyCompactGraphProg (s := sc8) hw (by omega)
      (by simp [sc8, hs7E, hs6E0])
      (fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact fun hA ↦ hs7NA 0 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs7NA 1 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs7NA 10 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs7NA 2 (by decide) (AllocUnder.of_child hA))
      hs7CSR
      (fun v hv ↦ by
        change s7.mem (s7.arrEnv 10) (⟨v, hv⟩ : Fin n_r).1 ≤ 1; rw [hs7Keep]; split_ifs <;> omega)
      (fun v hv ↦ by
        change s7.mem (s7.arrEnv 2) v < 2 ^ w
        rw [hs7M012 2 (by decide)]; change s.mem (s.arrEnv 2) (⟨v, hv⟩ : Fin n_r).1 < 2 ^ w
        rw [hOrig]; have := (orig ⟨v, hv⟩).isLt; omega) with
    ⟨sb8, W8, D8, _, _, hEb8, _, _, hsb8E0, hsb8Al, hsb8Pres, hCSRNew, hOrigNew, _, _, _, hW8, hD8⟩
  have hCall8 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0])
    (arrArgs := [0, 1, 10, 2]) (retRegs := [4]) (retArrs := [11, 12, 13, 14, 15, 16])
    (body := lubyCompactGraphProg) (s := s7)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs7E, hs6E0]; omega)) hEb8
  set s8 : PRAMState :=
    { s7 with
      mem := sb8.mem
      env := writeRegs s7.env [4] ((List.range 1).map sb8.env)
      arrEnv := writeRegs s7.arrEnv [11, 12, 13, 14, 15, 16] ((List.range 6).map sb8.arrEnv)
      nextArr := s7.nextArr + 1 }
  set n_next := filterCount Pv n_r
  set emb := dropEmb Pv n_r
  have hNnextLe : n_next ≤ n_r := filterCount_le Pv n_r
  have hEdgeEq : (H.comap emb).edgeFinset.card =
      (H.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∉ Elim).card :=
    card_edgeFinset_comap_dropEmb H Elim Pv hPv
  have hMnextLe : (H.comap emb).edgeFinset.card ≤ m_r := by
    rw [hEdgeEq]; exact Finset.card_le_card (Finset.filter_subset _ _)
  -- Step 9: `reg 5 := adjOffNew[n_next] / 2`
  have hs8E4 : s8.env 4 = n_next := by
    simp only [s8, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons, List.map_nil,
        Function.update_self]
    exact hsb8E0
  have hs8A11 : s8.arrEnv 11 = sb8.arrEnv 0 := by simp [s8, List.range_succ]
  have hs8A12 : s8.arrEnv 12 = sb8.arrEnv 1 := by simp [s8, List.range_succ]
  have hs8A13 : s8.arrEnv 13 = sb8.arrEnv 2 := by simp [s8, List.range_succ]
  have hs8A3 : s8.arrEnv 3 = s.arrEnv 3 := by
    simp only [s8, writeRegs_cons, writeRegs_nil_left, List.range_succ, List.range_zero,
        List.nil_append, List.cons_append, List.map_cons, List.map_nil,
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 16),
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 15),
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 14),
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 13),
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 12),
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 11)]
    exact hs7A0123 3 (by decide)
  have hEndNew : sb8.mem (sb8.arrEnv 0) n_next = 2 * (H.comap emb).edgeFinset.card :=
    hCSRNew.off_end_eq_two_mul_edges
  let s9 := s8.setReg 5 (H.comap emb).edgeFinset.card
  have hE9 : Eval .crew w (.setReg 5 (.div (.load 11 (.reg 4)) (.const 2))) s8 s9 4 4 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_div
        (WExpr.fits_load (WExpr.fits_reg (by rw [hs8E4]; omega))
          (by simp only [WExpr.eval_reg, hs8E4,
              hs8A11]; change sb8.mem (sb8.arrEnv 0) n_next < 2 ^ w
              rw [hEndNew]; omega))
        (WExpr.fits_const (c := 2) (by omega)) (by simp))
      (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WordBinOp.eval_div, hs8E4, hs8A11]
          change sb8.mem (sb8.arrEnv 0) n_next / 2 = _; rw [hEndNew]; omega)
      (by funext q; rfl)
  -- Steps 10–14: copy outputs using opaque `hCopyArr`
  have hCopyArr : ∀ (dst src : ℕ) (st : PRAMState),
      ∃ st', Eval .crew w (.copyArrReg dst src) st st' 1 1 (fun _ ↦ False) (fun _ ↦ False) ∧
        st'.mem = st.mem ∧ st'.env = st.env ∧ st'.scope = st.scope ∧ st'.nextArr = st.nextArr ∧
        st'.arrEnv dst = st.arrEnv src ∧ ∀ r, r ≠ dst → st'.arrEnv r = st.arrEnv r :=
    fun dst src st ↦ ⟨st.setArr dst (st.arrEnv src), Eval.copyArrReg dst src st,
      rfl, rfl, rfl, rfl, by simp, fun r hr ↦ by simp [hr]⟩
  rcases hCopyArr 0 11 s9 with ⟨p1, hC1, hp1M, hp1E, hp1Sc, hp1Nx, hp1A, hp1AO⟩
  rcases hCopyArr 1 12 p1 with ⟨p2, hC2, hp2M, hp2E, hp2Sc, hp2Nx, hp2A, hp2AO⟩
  rcases hCopyArr 2 13 p2 with ⟨p3, hC3, hp3M, hp3E, hp3Sc, hp3Nx, hp3A, hp3AO⟩
  have hp3M' : p3.mem = sb8.mem := by rw [hp3M, hp2M, hp1M]; rfl
  have hp3E' : p3.env = s9.env := by rw [hp3E, hp2E, hp1E]
  have hp3Sc' : p3.scope = s7.scope := by rw [hp3Sc, hp2Sc, hp1Sc]; rfl
  have hp3Nx' : p3.nextArr = s7.nextArr + 1 := by rw [hp3Nx, hp2Nx, hp1Nx]; rfl
  have hp3A : p3.arrEnv 0 = sb8.arrEnv 0 ∧ p3.arrEnv 1 = sb8.arrEnv 1 ∧
      p3.arrEnv 2 = sb8.arrEnv 2 ∧ p3.arrEnv 3 = s.arrEnv 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hp3AO 0 (by omega), hp2AO 0 (by omega), hp1A]; exact hs8A11
    · rw [hp3AO 1 (by omega), hp2A, hp1AO 12 (by omega)]; exact hs8A12
    · rw [hp3A, hp2AO 13 (by omega), hp1AO 13 (by omega)]; exact hs8A13
    · rw [hp3AO 3 (by omega), hp2AO 3 (by omega), hp1AO 3 (by omega)]; exact hs8A3
  let p4 := p3.setReg 0 n_next
  have hC4 : Eval .crew w (.setReg 0 (.reg 4)) p3 p4 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by rw [hp3E']; simp [s9, hs8E4]; omega))
      (by rw [WExpr.eval_reg, hp3E']; simp [s9, hs8E4]) (by funext q; rfl)
  let p5 := p4.setReg 1 (H.comap emb).edgeFinset.card
  have hC5 : Eval .crew w (.setReg 1 (.reg 5)) p4 p5 1 1 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_reg (by simp [p4, hp3E', s9]; omega))
      (by simp [p4, hp3E', s9]) (by funext q; rfl)
  have hs8Pres7 :
      ∀ aid idx, ¬ AllocUnder s7.scope s7.nextArr aid → sb8.mem aid idx = s7.mem aid idx :=
    fun aid idx hNA ↦ hsb8Pres aid idx fun hA ↦ hNA (AllocUnder.of_child hA)
  have hs7Sc0 : s7.scope = s.scope := by
    rw [hs7Sc]; change s5.scope = s.scope; rw [hs5Sc]
    change s3.scope = s.scope; rw [hs3Sc]; exact hs1Sc
  have hs7Nx0 : s.nextArr < s7.nextArr := by
    rw [hs7Nx]; change s.nextArr < s5.nextArr + 1 + 1; rw [hs5Nx]
    change s.nextArr < s3.nextArr + 1 + 1 + 1; rw [hs3Nx]
    change s.nextArr < s1.nextArr + 1 + 1 + 1 + 1 + 1; omega
  have hsb8Pres4 : ∀ aid idx, ¬ AllocUnder s4.scope s4.nextArr aid →
      sb8.mem aid idx = s4.mem aid idx := fun aid idx hNA ↦
    (hs8Pres7 aid idx fun hA ↦ hNA (by
      rw [hs7Sc, hs7Nx] at hA; change AllocUnder s5.scope (s5.nextArr + 1 + 1) aid at hA
      rw [hs5Sc, hs5Nx] at hA; exact AllocUnder.mono (by omega) hA)).trans (hs7Pres4 aid idx hNA)
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyMISPhaseCommitProg s p5 _ _ R T :=
    ⟨_, _, Eval.seq hE1 (Eval.seq hCall2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hE5
      (Eval.seq hCall6 (Eval.seq hE7 (Eval.seq hCall8 (Eval.seq hE9
        (Eval.seq hC1 (Eval.seq hC2 (Eval.seq hC3 (Eval.seq hC4 hC5))))))))))))⟩
  refine ⟨p5, _, _, Rall, Tall, n_next, emb, hAll,
    by change p3.scope = s.scope; rw [hp3Sc']; exact hs7Sc0,
    by change s.nextArr < p3.nextArr; rw [hp3Nx']; omega,
    hNnextLe,
    by simp [p5, p4],
    by simp [p5],
    fun q hq ↦ by
      have hAl : ∀ j ∈ [0, 1, 2], AllocUnder s.scope s.nextArr (sb8.arrEnv j) := fun j hj ↦ by
        have h1 := AllocUnder.of_child (hsb8Al j (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega))
        rw [hs7Sc0] at h1; exact AllocUnder.mono (by omega) h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · change AllocUnder s.scope s.nextArr (p3.arrEnv 0); exact hp3A.1 ▸ hAl 0 (by decide)
      · change AllocUnder s.scope s.nextArr (p3.arrEnv 1); exact hp3A.2.1 ▸ hAl 1 (by decide)
      · change AllocUnder s.scope s.nextArr (p3.arrEnv 2); exact hp3A.2.2.1 ▸ hAl 2 (by decide),
    by change p3.arrEnv 3 = _; exact hp3A.2.2.2,
    fun aid idx hNe hNA ↦ by
      change p3.mem aid idx = _; rw [hp3M']
      have hNA4 : ¬ AllocUnder s4.scope s4.nextArr aid := fun hA ↦ hNA (by
        change AllocUnder s3.scope s3.nextArr aid at hA
        rw [hs3Sc, hs3Nx, hs2Nx, hs1Sc, hs1Nx] at hA; exact AllocUnder.mono (by omega) hA)
      rw [hsb8Pres4 aid idx hNA4, hs4PresNe3 aid idx hNe]; exact hs3Pres0 aid idx hNA,
    fun u hu ↦ by
      change p3.mem (s.arrEnv 3) u.1 = _
      rw [hp3M', hsb8Pres4 _ u.1 (by rw [← hs3A 3 (by decide)]; exact hs4NA 3 (by decide))]
      exact hs4SolUpd u hu,
    fun u hu ↦ by
      change p3.mem (s.arrEnv 3) u.1 = _
      rw [hp3M', hsb8Pres4 _ u.1 (by rw [← hs3A 3 (by decide)]; exact hs4NA 3 (by decide))]
      exact hs4SolPres u hu,
    dropEmb_injective Pv n_r,
    fun w ↦ by
      constructor
      · rintro ⟨k, rfl⟩; exact (hPv _).mp (dropEmb_pred Pv n_r k)
      · intro hNot
        have hP : Pv w.1 = true := (hPv w).mpr hNot
        exact ⟨⟨filterCount Pv w.1, filterCount_lt_of_true w.isLt hP⟩,
          Fin.ext (dropEmb_filterCount Pv w.isLt hP)⟩,
    hEdgeEq,
    by change CSRGraph (H.comap emb) w p3.mem (p3.arrEnv 0) (p3.arrEnv 1)
       rw [hp3M', hp3A.1, hp3A.2.1]; exact hCSRNew,
    fun k ↦ by
      change p3.mem (p3.arrEnv 2) k.1 = _
      rw [hp3M', hp3A.2.2.1, hOrigNew k]
      change s7.mem (s7.arrEnv 2) (emb k).1 = _
      rw [hs7M012 2 (by decide)]; exact hOrig (emb k),
    ?_, ?_⟩
  · rw [hsc2_0] at hW2; rw [hsc6_0] at hW6
    have hL1 : (WExpr.reg 1).eval w s.mem s.arrEnv s.env = 2 * m_r := he1
    have hL2 : (WExpr.reg 0).eval w s2.mem s2.arrEnv s2.env = n_r := hs2E0
    have hL3 : (WExpr.reg 0).eval w s3.mem s3.arrEnv s3.env = n_r := by
      rw [WExpr.eval_reg, hs3E, hs2E0]
    have hL4 : (WExpr.reg 1).eval w s4.mem s4.arrEnv s4.env = 2 * m_r := by
      change s3.env 1 = 2 * m_r; rw [hs3E, hs2E1]
    have hL6 : (WExpr.reg 0).eval w s6.mem s6.arrEnv s6.env = n_r := hs6E0
    rw [hL1, hL2, hL3, hL4, hL6]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
    have hMn : max 1 n_r ≤ n_r + 1 := max_le (by omega) (by omega)
    have hMm : max 1 (2 * m_r) ≤ 2 * m_r + 1 := max_le (by omega) (by omega)
    omega
  · rw [hsc2_0] at hD2; rw [hsc6_0] at hD6
    change D8 ≤ 1800 * (Nat.clog 2 (n_r + 2 * m_r + 2) + 1) + 300 at hD8
    have hC : Nat.clog 2 (2 * m_r) ≤ Nat.clog 2 (n_r + 2 * m_r + 2) :=
      Nat.clog_mono_right 2 (by omega)
    simp
    omega

/-! ### Complete Contracting Phase (`lubyMISPhaseProg`) -/

/-- Complete strict-CREW contracting MIS phase: samples `U_q` via `lubyMISPhaseSampleProg`,
commits `I' = isolated(H[U_q])` into `solArr`, removes `I' ∪ N_H(I')`, and compacts `(H, origId)`.
Inputs: `env 0 = n_r`, `env 1 = m_r` (`≥ 1`),
`arr 0 = adjOff`, `arr 1 = adjData`, `arr 2 = origId`, `arr 3 = solArr`.
Outputs: `env 0 = n_next`, `env 1 = m_next`,
`arr 0 = adjOffNew`, `arr 1 = adjDataNew`, `arr 2 = origIdNew`, `arr 3 = solArr` (updated). -/
def lubyMISPhaseProg : PRAMProg :=
  .seq (.call [.reg 0] [0, 1] [] [4] lubyMISPhaseSampleProg) <|
  .seq (.setReg 1 (.mul (.const 2) (.reg 1))) <|
  lubyMISPhaseCommitProg

/-- Exact strict-CREW specification of `lubyMISPhaseProg`: preserves `MISPhaseInv`, contracts
edges by `m_r ≤ 64 * K^2 * (m_r - m_next)`, and runs in `O((n_r + m_r + 1) * K^2)` work and
`O(K^3)` depth. -/
theorem eval_lubyMISPhaseProg {w n' n_r : ℕ} {H0 : SimpleGraph (Fin n')} [DecidableRel H0.Adj]
    {orig : Fin n_r → Fin n'} {s : PRAMState}
    (hw : 4 ≤ w) (hmPos : 1 ≤ (H0.comap orig).edgeFinset.card)
    (hBound : 1000 * (n' + n_r + 2) ^ 6 < 2 ^ w)
    (he0 : s.env 0 = n_r) (he1 : s.env 1 = (H0.comap orig).edgeFinset.card)
    (hFresh : ∀ q ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv q))
    (hDisjSol : ∀ q ∈ [0, 1, 2], s.arrEnv 3 ≠ s.arrEnv q)
    (hCSR : CSRGraph (H0.comap orig) w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hOrig : ∀ v : Fin n_r, s.mem (s.arrEnv 2) v.1 = (orig v).1)
    (hInv : MISPhaseInv H0 orig s.mem (s.arrEnv 3)) :
    let H := H0.comap orig
    let m_r := H.edgeFinset.card
    let K := Nat.clog 2 (n_r + 2)
    ∃ s' W D R T_set, ∃ (n_next : ℕ) (orig' : Fin n_next → Fin n'),
      Eval .crew w lubyMISPhaseProg s s' W D R T_set ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      n_next ≤ n_r ∧
      s'.env 0 = n_next ∧ s'.env 1 = (H0.comap orig').edgeFinset.card ∧
      (∀ q ∈ [0, 1, 2], AllocUnder s.scope s.nextArr (s'.arrEnv q)) ∧
      s'.arrEnv 3 = s.arrEnv 3 ∧
      (∀ aid idx, aid ≠ s.arrEnv 3 → ¬ AllocUnder s.scope s.nextArr aid →
        s'.mem aid idx = s.mem aid idx) ∧
      CSRGraph (H0.comap orig') w s'.mem (s'.arrEnv 0) (s'.arrEnv 1) ∧
      (∀ k : Fin n_next, s'.mem (s'.arrEnv 2) k.1 = (orig' k).1) ∧
      MISPhaseInv H0 orig' s'.mem (s'.arrEnv 3) ∧
      (H0.comap orig').edgeFinset.card ≤ m_r ∧
      m_r ≤ 64 * K ^ 2 * (m_r - (H0.comap orig').edgeFinset.card) ∧
      W ≤ 620000 * (n_r + 2 * m_r + 2) * (K + 1) ^ 2 ∧
      D ≤ 80000 * (K + 1) ^ 3 := by
  intro H m_r K
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hKpos : 1 ≤ K := Nat.clog_pos (by omega) (by omega)
  have h2mLe : 2 * m_r ≤ n_r * n_r := by
    change 2 * H.edgeFinset.card ≤ n_r * n_r
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H]
    calc ∑ v : Fin n_r, H.degree v ≤ ∑ _v : Fin n_r, n_r :=
          Finset.sum_le_sum fun v _ ↦ le_of_lt (by simpa using H.degree_lt_card_verts v)
      _ = n_r * n_r := by simp
  have hPow6Mono : (n_r + 2) ^ 6 ≤ (n' + n_r + 2) ^ 6 :=
    Nat.pow_le_pow_left (by omega) 6
  have hCommitBnd : 16 * (n' + n_r + 2 * m_r + 2) < 2 ^ w := by
    have h2 : (n' + n_r + 2) ^ 2 ≤ (n' + n_r + 2) ^ 6 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : n' + n_r + 2 ≤ (n' + n_r + 2) ^ 2 := by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hm : 2 * m_r ≤ (n' + n_r + 2) ^ 2 := by
      rw [sq]; exact le_trans h2mLe (Nat.mul_le_mul (by omega) (by omega))
    omega
  -- Step 1: `call lubyMISPhaseSampleProg`
  let sc1 : PRAMState :=
    { mem := s.mem
      env := fun q ↦ ([WExpr.reg 0].map (WExpr.eval w s.mem s.arrEnv s.env)).getD q 0
      arrEnv := fun q ↦ s.arrEnv ([0, 1].getD q 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  rcases eval_lubyMISPhaseSampleProg (H := H) (s := sc1) hw hmPos (by omega)
      (by simp [sc1, he0])
      (fun hA ↦ hFresh 0 (by decide) (AllocUnder.of_child hA))
      (fun hA ↦ hFresh 1 (by decide) (AllocUnder.of_child hA)) hCSR with
    ⟨sb1, W1, D1, _, _, U_q, kStar, rStar, q, hEb1, _, _, hsb1A0, hsb1Pres, hsb1InU,
      _, _, hTdeg, hBucket, hq1, hq2, hPhi, hW1, hD1⟩
  have hCall1 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [0, 1])
    (retRegs := []) (retArrs := [4]) (body := lubyMISPhaseSampleProg) (s := s)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [he0]; omega)) hEb1
  set s1 : PRAMState :=
    { s with
      mem := sb1.mem
      env := writeRegs s.env [] ((List.range 0).map sb1.env)
      arrEnv := writeRegs s.arrEnv [4] ((List.range 1).map sb1.arrEnv)
      nextArr := s.nextArr + 1 }
  have hs1Nx : s1.nextArr = s.nextArr + 1 := rfl
  have hs1E1 : s1.env 1 = m_r := he1
  have hs1Pres0 : ∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid idx = s.mem aid idx :=
    fun aid idx hNA ↦ hsb1Pres aid idx fun hA ↦ hNA (AllocUnder.of_child hA)
  -- Step 2: `reg 1 := 2 * reg 1`
  let s2 := s1.setReg 1 (2 * m_r)
  have hs2Nx : s2.nextArr = s.nextArr + 1 := rfl
  have hE2 : Eval .crew w (.setReg 1 (.mul (.const 2) (.reg 1))) s1 s2 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_mul (WExpr.fits_const (c := 2) (by omega))
        (WExpr.fits_reg (by rw [hs1E1]; omega))
        (by simp only [WExpr.eval_const, WExpr.eval_reg, hs1E1]; omega))
      (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_mul, hs1E1])
      (by funext r; rfl)
  -- Step 3: `lubyMISPhaseCommitProg`
  have hs2A : ∀ q ∈ [0, 1, 2, 3], s2.arrEnv q = s.arrEnv q := fun q hq ↦ by
    have h4 : q ≠ 4 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    simp [s2, s1, List.range_one, h4]
  have hs2A4 : s2.arrEnv 4 = sb1.arrEnv 0 := by
    simp [s2, s1, List.range_one]
  have hs2M : ∀ q ∈ [0, 1, 2, 3], ∀ idx, s2.mem (s2.arrEnv q) idx = s.mem (s.arrEnv q) idx :=
    fun q hq idx ↦ by
      rw [hs2A q hq]; exact hs1Pres0 _ idx (hFresh q hq)
  have hs2CSR : CSRGraph H w s2.mem (s2.arrEnv 0) (s2.arrEnv 1) :=
    ⟨by rw [hs2M 0 (by decide)]; exact hCSR.off_zero,
     fun v ↦ by rw [hs2M 0 (by decide), hs2M 0 (by decide)]; exact hCSR.off_succ v,
     by rw [hs2M 0 (by decide)]; exact hCSR.total_lt, hCSR.n_lt,
     fun v j a b ↦ by
       rw [hs2M 0 (by decide)] at a b; rw [hs2M 1 (by decide)]; exact hCSR.adj_mem v j a b,
     fun v j₁ j₂ a b c d e ↦ by
       rw [hs2M 0 (by decide)] at a b c d
       rw [hs2M 1 (by decide), hs2M 1 (by decide)] at e
       exact hCSR.adj_nodup v j₁ j₂ a b c d e⟩
  rcases eval_lubyMISPhaseCommitProg (H := H) (orig := orig) (U_q := U_q) (s := s2)
      hw hCommitBnd
      (by simp [s2, s1, he0])
      (by simp [s2, m_r])
      (fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · rw [hs2A 0 (by decide)]
          exact fun hA ↦ hFresh 0 (by decide) (AllocUnder.mono (by omega) hA)
        · rw [hs2A 1 (by decide)]
          exact fun hA ↦ hFresh 1 (by decide) (AllocUnder.mono (by omega) hA)
        · rw [hs2A 2 (by decide)]
          exact fun hA ↦ hFresh 2 (by decide) (AllocUnder.mono (by omega) hA)
        · rw [hs2A 3 (by decide)]
          exact fun hA ↦ hFresh 3 (by decide) (AllocUnder.mono (by omega) hA)
        · rw [hs2A4]; exact not_allocUnder_succ_of_child hsb1A0)
      (fun q hq ↦ by
        rw [hs2A 3 (by decide)]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · rw [hs2A 0 (by decide)]; exact hDisjSol 0 (by decide)
        · rw [hs2A 1 (by decide)]; exact hDisjSol 1 (by decide)
        · rw [hs2A 2 (by decide)]; exact hDisjSol 2 (by decide)
        · rw [hs2A4]; exact fun hEq ↦ hFresh 3 (by decide) (hEq ▸ AllocUnder.of_child hsb1A0))
      hs2CSR
      (fun v ↦ by rw [hs2M 2 (by decide)]; exact hOrig v)
      hInv.1
      (fun v ↦ by rw [hs2A4]; exact hsb1InU v) with
    ⟨s3, W3, D3, _, _, n_next, emb, hE3, hs3Sc, hs3Nx, hNnextLe, hs3E0, hs3E1,
      hs3Al, hs3A3, hs3Pres, hs3Upd, hs3SolPres, hEmbInj, hEmbImg, hEdgeEq, hCSRNew, hOrigNew,
      hW3, hD3⟩
  -- Edge contraction via `mis_edges_removed_ge`
  have hPhi' : (4 * (max (2 ^ kStar) (2 ^ rStar) : ℕ) : ℤ) *
      (misA H (misBucketT H kStar rStar) (misBucketS H kStar) : ℤ) ≤
      (2 ^ q : ℤ) * misPhi H (misBucketT H kStar rStar) (max (2 ^ kStar) (2 ^ rStar)) q U_q := by
    simpa only [Nat.cast_max, Nat.cast_pow, Nat.cast_ofNat] using hPhi
  have hRem := mis_edges_removed_ge (K := K) H hTdeg hBucket hq1 hq2 hPhi'
  have hComapEq : H0.comap (orig ∘ emb) = H.comap emb := by
    ext a b; rfl
  have hCardEq : (H0.comap (orig ∘ emb)).edgeFinset.card = (H.comap emb).edgeFinset.card := by
    congr 1
  have hMnextLe : (H0.comap (orig ∘ emb)).edgeFinset.card ≤ m_r := by
    rw [hCardEq, hEdgeEq]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hContract : m_r ≤ 64 * K ^ 2 * (m_r - (H0.comap (orig ∘ emb)).edgeFinset.card) := by
    rw [hCardEq, hEdgeEq]; exact hRem.2
  have hInvNext : MISPhaseInv H0 (orig ∘ emb) s3.mem (s3.arrEnv 3) := by
    rw [hs3A3, hs2A 3 (by decide)]
    exact misPhaseInv_step hInv hRem.1 hEmbInj
      (fun w ↦ by
        rw [hEmbImg w]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or,
          not_exists, not_and]; rfl)
      (fun u hu ↦ by rw [← hs2A 3 (by decide)]; exact hs3Upd u hu)
      (fun u hu ↦ by
        have hP := hs3SolPres u hu
        rw [hs2A 3 (by decide)] at hP
        change s3.mem (s.arrEnv 3) u.1 = s1.mem (s.arrEnv 3) u.1 at hP
        rw [hs1Pres0 _ u.1 (hFresh 3 (by decide))] at hP
        exact hP)
  have hCSRNew' : CSRGraph (H0.comap (orig ∘ emb)) w s3.mem (s3.arrEnv 0) (s3.arrEnv 1) := by
    simpa only [hComapEq] using hCSRNew
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyMISPhaseProg s s3 _ _ R T :=
    ⟨_, _, Eval.seq hCall1 (Eval.seq hE2 hE3)⟩
  refine ⟨s3, _, _, Rall, Tall, n_next, orig ∘ emb, hAll, hs3Sc,
    by change s.nextArr + 1 < s3.nextArr at hs3Nx; omega,
    hNnextLe, hs3E0, hCardEq.symm ▸ hs3E1,
    fun q hq ↦ AllocUnder.mono (by omega) (hs3Al q hq),
    hs3A3.trans (hs2A 3 (by decide)),
    fun aid idx hNe hNA ↦
      (hs3Pres aid idx (by rw [hs2A 3 (by decide)]; exact hNe)
        (fun hA ↦ hNA (AllocUnder.mono (by omega) hA))).trans (hs1Pres0 aid idx hNA),
    hCSRNew', hOrigNew, hInvNext, hMnextLe, hContract, ?_, ?_⟩
  · change W1 ≤ 600000 * (n_r + 2 * m_r + 2) * (K + 1) ^ 2 at hW1
    change W3 ≤ 6500 * (n_r + 2 * m_r + 2) at hW3
    have hBase : n_r + 2 * m_r + 2 ≤ (n_r + 2 * m_r + 2) * (K + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ (by rw [sq]; exact Nat.mul_pos (by omega) (by omega))
    have hPos : 1 ≤ (n_r + 2 * m_r + 2) * (K + 1) ^ 2 := le_trans (by omega) hBase
    simp only [WExpr.cost_reg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hEq1 : 600000 * (n_r + 2 * m_r + 2) * (K + 1) ^ 2 =
        600000 * ((n_r + 2 * m_r + 2) * (K + 1) ^ 2) := by ring
    have hEq2 : 620000 * (n_r + 2 * m_r + 2) * (K + 1) ^ 2 =
        620000 * ((n_r + 2 * m_r + 2) * (K + 1) ^ 2) := by ring
    linarith only [hW1, hW3, hBase, hPos, hEq1, hEq2]
  · change D1 ≤ 70000 * (K + 1) ^ 3 at hD1
    change D3 ≤ 2500 * (Nat.clog 2 (n_r + 2 * m_r + 2) + 1) + 2500 at hD3
    have hClog : Nat.clog 2 (n_r + 2 * m_r + 2) ≤ 2 * K + 1 := by
      refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
      have h1 : n_r + 2 * m_r + 2 ≤ 2 * (n_r + 2) ^ 2 := by
        have : n_r * n_r ≤ (n_r + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        have : n_r + 2 ≤ (n_r + 2) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
      have h2 : n_r + 2 ≤ 2 ^ K := Nat.le_pow_clog (by omega) (n_r + 2)
      calc n_r + 2 * m_r + 2 ≤ 2 * (n_r + 2) ^ 2 := h1
        _ ≤ 2 * (2 ^ K) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h2 2)
        _ = 2 ^ (2 * K + 1) := by rw [← pow_mul, pow_succ', mul_comm K 2]
    have hK1Le3 : K + 1 ≤ (K + 1) ^ 3 := by
      calc K + 1 ≤ (K + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ (K + 1) ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
    have h8 : 8 ≤ (K + 1) ^ 3 := by
      have : 2 ^ 3 ≤ (K + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    simp only [WExpr.cost_reg, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    have hM0 : max 1 0 = 1 := rfl
    rw [hM0]
    linarith only [hD1, hD3, hClog, hK1Le3, h8]

end

end Papers.arxiv_2608_08296
