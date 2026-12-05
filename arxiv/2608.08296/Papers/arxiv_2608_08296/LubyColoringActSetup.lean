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

public import Papers.arxiv_2608_08296.LubyColoringExt
import Papers.arxiv_2608_08296.LubyColoringStep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Setup Phases of COMMON CRCW Active-Subgraph Extension for `(deg + 1)`-Coloring

This module provides induced-subgraph degree/edge accounting for `OrderedCutAccess` together with
the setup phases (`coloringExtendActSetup1Prog`, `coloringExtendActSetup2Prog`) that build the
local vertex table, CSR offsets, and palette offsets for `H = G[W_act]`.

## Main definitions

- `coloringExtendActSetup1Prog`: computes `origId`, `posArr`, internal degrees, and CSR offsets.
- `coloringExtendActSetup2Prog`: allocates palette offsets, `hData`, and `palData`.

## Main results

- `orderedCutAccess_emb_degree`: internal degree equals `rightDel[v] - leftDel[v]`.
- `orderedCutAccess_emb_edges_eq`: vertex and edge counts of `G.comap emb`.
- `eval_coloringExtendActSetup1Prog`: exact specification of `coloringExtendActSetup1Prog`.
- `eval_coloringExtendActSetup2Prog`: exact specification of `coloringExtendActSetup2Prog`.
-/

public section

namespace Papers.arxiv_2608_08296


/-! ### Pure Induced-Subgraph Accounting for `OrderedCutAccess` -/

/-- Internal degree of `emb i` in `G.comap emb` equals `rightDel - leftDel`. -/
theorem orderedCutAccess_emb_degree {n w lo hi : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U W_act : Finset (Fin n)} {mem : Mem}
    {adjOff adjData leftDel rightDel actData : ArrId}
    (hCut : OrderedCutAccess G w U W_act mem adjOff adjData leftDel rightDel actData lo hi)
    (i : Fin (hi - lo)) :
    let emb : Fin (hi - lo) → Fin n := fun q ↦
      ⟨mem actData (lo + q.1), hCut.list_lt (lo + q.1) (by omega) (by have := q.isLt; omega)⟩
    (G.comap emb).degree i = mem rightDel (emb i).1 - mem leftDel (emb i).1 := by
  intro emb
  have hSl := hCut.slice_le
  have hdb := hCut.del_bounds (emb i)
  have hvW : emb i ∈ W_act := (hCut.list_mem (emb i)).mpr ⟨lo + i.1, by omega, by omega, rfl⟩
  rw [← (G.comap emb).card_neighborFinset_eq_degree, ← Nat.card_Ico (mem leftDel (emb i).1)
    (mem rightDel (emb i).1)]
  symm
  refine Finset.card_bij
    (fun j hj ↦ by
      have hjI := Finset.mem_Ico.mp hj
      have hInt := (hCut.internal_mem (emb i) hvW j (by omega) (by omega)).mp hjI
      have hEx := (hCut.list_mem ⟨mem adjData j, hInt.1⟩).mp hInt.2
      exact (⟨hEx.choose - lo, by have := hEx.choose_spec.2.1; have := hEx.choose_spec.1; omega⟩ :
        Fin (hi - lo)))
    ?_ ?_ ?_
  · intro j hj
    have hjI := Finset.mem_Ico.mp hj
    have hInt := (hCut.internal_mem (emb i) hvW j (by omega) (by omega)).mp hjI
    have hEx := (hCut.list_mem ⟨mem adjData j, hInt.1⟩).mp hInt.2
    rw [SimpleGraph.mem_neighborFinset]
    change G.Adj (emb i) ⟨mem actData (lo + (hEx.choose - lo)), _⟩
    have hEqV : (⟨mem actData (lo + (hEx.choose - lo)),
        hCut.list_lt _ (by omega)
          (by have := hEx.choose_spec.2.1; have := hEx.choose_spec.1; omega)⟩
        : Fin n) = ⟨mem adjData j, hInt.1⟩ :=
      Fin.ext (show mem actData (lo + (hEx.choose - lo)) = mem adjData j by
        rw [show lo + (hEx.choose - lo) = hEx.choose by have := hEx.choose_spec.1; omega]
        exact hEx.choose_spec.2.2)
    rw [hEqV]
    exact (hCut.csr.adj_mem (emb i) j (by omega) (by omega)).2
  · intro j₁ h1 j₂ h2 hEq
    have hj1 := Finset.mem_Ico.mp h1; have hj2 := Finset.mem_Ico.mp h2
    have hI1 := (hCut.internal_mem (emb i) hvW j₁ (by omega) (by omega)).mp hj1
    have hI2 := (hCut.internal_mem (emb i) hvW j₂ (by omega) (by omega)).mp hj2
    have hE1 := (hCut.list_mem ⟨mem adjData j₁, hI1.1⟩).mp hI1.2
    have hE2 := (hCut.list_mem ⟨mem adjData j₂, hI2.1⟩).mp hI2.2
    have hChEq : hE1.choose = hE2.choose := by
      have hv := congrArg Fin.val hEq
      have a1 := hE1.choose_spec.1; have a2 := hE2.choose_spec.1
      dsimp only at hv; omega
    have h1e : mem actData hE1.choose = mem adjData j₁ := hE1.choose_spec.2.2
    have h2e : mem actData hE2.choose = mem adjData j₂ := hE2.choose_spec.2.2
    have hAdjEq : mem adjData j₁ = mem adjData j₂ := by rw [← h1e, ← h2e, hChEq]
    exact hCut.csr.adj_nodup (emb i) j₁ j₂ (by omega) (by omega) (by omega) (by omega) hAdjEq
  · intro q hq
    rw [SimpleGraph.mem_neighborFinset] at hq
    have hqW : emb q ∈ W_act := (hCut.list_mem (emb q)).mpr ⟨lo + q.1, by omega, by omega, rfl⟩
    rcases hCut.csr.exists_pos_of_adj hq with ⟨j, hj1, hj2, hjd⟩
    have hInt := (hCut.internal_mem (emb i) hvW j hj1 hj2).mpr ⟨hjd.symm ▸ (emb q).isLt, by
      simpa [hjd] using hqW⟩
    refine ⟨j, Finset.mem_Ico.mpr hInt, ?_⟩
    have hI1 := (hCut.internal_mem (emb i) hvW j (by omega) (by omega)).mp hInt
    have hEx := (hCut.list_mem ⟨mem adjData j, hI1.1⟩).mp hI1.2
    have hCh := hCut.list_nodup hEx.choose (lo + q.1) hEx.choose_spec.1 hEx.choose_spec.2.1
      (by omega) (by omega) (hEx.choose_spec.2.2.trans hjd)
    apply Fin.ext; dsimp only; omega

/-- Vertex and edge counts of `G.comap emb` match `W_act`. -/
theorem orderedCutAccess_emb_edges_eq {n w lo hi : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U W_act : Finset (Fin n)} {mem : Mem}
    {adjOff adjData leftDel rightDel actData : ArrId}
    (hCut : OrderedCutAccess G w U W_act mem adjOff adjData leftDel rightDel actData lo hi) :
    let emb : Fin (hi - lo) → Fin n := fun q ↦
      ⟨mem actData (lo + q.1), hCut.list_lt (lo + q.1) (by omega) (by have := q.isLt; omega)⟩
    (hi - lo) = W_act.card ∧ (G.comap emb).edgeFinset.card = inducedEdgeCount G W_act := by
  intro emb
  have hSl := hCut.slice_le
  have hEmbInj : Function.Injective emb := fun a b hEq ↦ by
    have hv := congrArg Fin.val hEq; dsimp only [emb] at hv
    have := hCut.list_nodup (lo + a.1) (lo + b.1) (by omega) (by omega) (by omega) (by omega) hv
    exact Fin.ext (by omega)
  have hCard : hi - lo = W_act.card := by
    rw [← Fintype.card_fin (hi - lo)]
    refine Finset.card_bij (fun i _ ↦ emb i) ?_ ?_ ?_
    · intro i _; exact (hCut.list_mem (emb i)).mpr ⟨lo + i.1, by omega, by omega, rfl⟩
    · intro a _ b _ h; exact hEmbInj h
    · intro v hvW
      rcases (hCut.list_mem v).mp hvW with ⟨idx, h1, h2, hEq⟩
      exact ⟨⟨idx - lo, by omega⟩, Finset.mem_univ _,
        Fin.ext (show mem actData (lo + (idx - lo)) = v.1 by
          rw [show lo + (idx - lo) = idx by omega]; exact hEq)⟩
  have hTwo : 2 * (G.comap emb).edgeFinset.card = 2 * inducedEdgeCount G W_act := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, two_mul_inducedEdgeCount G W_act]
    refine Finset.sum_bij (fun i _ ↦ emb i) ?_ ?_ ?_ ?_
    · intro i _; exact (hCut.list_mem (emb i)).mpr ⟨lo + i.1, by omega, by omega, rfl⟩
    · intro a _ b _ h; exact hEmbInj h
    · intro v hvW
      rcases (hCut.list_mem v).mp hvW with ⟨idx, h1, h2, hEq⟩
      exact ⟨⟨idx - lo, by omega⟩, Finset.mem_univ _,
        Fin.ext (show mem actData (lo + (idx - lo)) = v.1 by
          rw [show lo + (idx - lo) = idx by omega]; exact hEq)⟩
    · intro i _
      rw [← (G.comap emb).card_neighborFinset_eq_degree, inducedDeg_eq_card_filter]
      refine Finset.card_bij (fun q _ ↦ emb q) ?_ ?_ ?_
      · intro q hq
        rw [SimpleGraph.mem_neighborFinset] at hq
        exact Finset.mem_filter.mpr
          ⟨(hCut.list_mem (emb q)).mpr ⟨lo + q.1, by omega, by omega, rfl⟩, hq⟩
      · intro a _ b _ h; exact hEmbInj h
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huW, hadj⟩
        rcases (hCut.list_mem u).mp huW with ⟨idx, h1, h2, hEq⟩
        let q : Fin (hi - lo) := ⟨idx - lo, by omega⟩
        have hqEq : emb q = u := Fin.ext (show mem actData (lo + (idx - lo)) = u.1 by
          rw [show lo + (idx - lo) = idx by omega]; exact hEq)
        refine ⟨q, ?_, hqEq⟩
        rw [SimpleGraph.mem_neighborFinset]
        change G.Adj (emb i) (emb q); rw [hqEq]; exact hadj
  exact ⟨hCard, by omega⟩

/-! ### `coloringExtendActProg`: Setup and Parallel Fill -/

/-- Phase 1 of `coloringExtendActProg`: builds `origId`, `posArr`, degrees, and `hOff`. -/
def coloringExtendActSetup1Prog : PRAMProg :=
  .seq (.setReg 3 (.sub (.reg 2) (.reg 1))) <|
  .seq (.allocFill 6 15 (.reg 3) (.load 4 (.add (.reg 1) (.reg 15)))) <|
  .seq (.allocFill 7 15 (.const 0) (.const 0)) <|
  .seq (.parWrite 15 (.reg 3) (.const 1) 7 (.load 6 (.reg 15)) (.reg 15)) <|
  .seq (.allocFill 8 15 (.reg 3)
    (.sub (.load 3 (.load 6 (.reg 15))) (.load 2 (.load 6 (.reg 15))))) <|
  .call [.reg 3] [8] [4] [9] prefixSumProg

/-- Phase 2 of `coloringExtendActProg`: allocates `palOff`, `hData`, and `palData`. -/
def coloringExtendActSetup2Prog : PRAMProg :=
  .seq (.setReg 5 (.div (.reg 4) (.const 2))) <|
  .seq (.setReg 6 (.add (.reg 4) (.reg 3))) <|
  .seq (.allocFill 10 15 (.add (.reg 3) (.const 1)) (.add (.load 9 (.reg 15)) (.reg 15))) <|
  .seq (.allocFill 11 15 (.reg 4) (.const 0)) <|
  .allocFill 12 15 (.reg 6) (.const 0)



/-- Exact COMMON CRCW specification of `coloringExtendActSetup1Prog`. -/
theorem eval_coloringExtendActSetup1Prog {w n lo hi : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U W_act : Finset (Fin n)} {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 64 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (he1 : s.env 1 = lo) (he2 : s.env 2 = hi)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCut : OrderedCutAccess G w U W_act s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      (s.arrEnv 3) (s.arrEnv 4) lo hi) :
    let k := hi - lo
    let emb : Fin k → Fin n := fun q ↦
      ⟨s.mem (s.arrEnv 4) (lo + q.1), hCut.list_lt (lo + q.1) (by omega) (by have := q.isLt; omega)⟩
    let H := G.comap emb
    ∃ s6 W D R T,
      Eval .commonCRCW w coloringExtendActSetup1Prog s s6 W D R T ∧
      s6.scope = s.scope ∧ s6.nextArr = s.nextArr + 4 ∧
      s6.env 3 = k ∧ s6.env 4 = 2 * H.edgeFinset.card ∧
      (∀ r ∈ [0, 1, 2, 3, 4, 5], s6.arrEnv r = s.arrEnv r) ∧
      (∀ r ∈ [6, 7, 8, 9], AllocUnder s.scope s.nextArr (s6.arrEnv r) ∧
        ¬ AllocUnder s6.scope s6.nextArr (s6.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s6.mem aid j = s.mem aid j) ∧
      (∀ i : Fin k, s6.mem (s6.arrEnv 6) i.1 = (emb i).1) ∧
      (∀ i : Fin k, s6.mem (s6.arrEnv 7) (emb i).1 = i.1) ∧
      (∀ i : Fin k, s6.mem (s6.arrEnv 8) i.1 = H.degree i) ∧
      (∀ i ≤ k, s6.mem (s6.arrEnv 9) i =
        ∑ q ∈ Finset.range i, if hq : q < k then H.degree ⟨q, hq⟩ else 0) ∧
      W ≤ 450 * (k + 1) ∧ D ≤ 200 * (Nat.clog 2 (n + 2) + 1) := by
  intro k emb H
  have hSl := hCut.slice_le
  have hEnd := hCut.csr.off_end_eq_two_mul_edges
  have hF2 := hFresh 2 (by decide); have hF3 := hFresh 3 (by decide)
  have hF4 := hFresh 4 (by decide)
  have hDegEq : ∀ i : Fin k, H.degree i =
      s.mem (s.arrEnv 3) (emb i).1 - s.mem (s.arrEnv 2) (emb i).1 :=
    fun i ↦ orderedCutAccess_emb_degree hCut i
  have hEdgesEq := (orderedCutAccess_emb_edges_eq hCut).2
  have h2mLe : 2 * H.edgeFinset.card ≤ 2 * G.edgeFinset.card := by
    rw [hEdgesEq]
    have h1 := inducedEdgeCount_mono G (Finset.subset_univ W_act)
    have h2 : 2 * inducedEdgeCount G Finset.univ = 2 * G.edgeFinset.card := by
      rw [two_mul_inducedEdgeCount G Finset.univ, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
      refine Finset.sum_congr rfl fun v _ ↦ by
        rw [inducedDeg_eq_card_filter, ← G.card_neighborFinset_eq_degree]
        congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
    omega
  -- Step 1: `reg 3 := hi - lo = k`
  let s1 := s.setReg 3 k
  have hs1E1 : s1.env 1 = lo := by simp [s1, he1]
  have hE1 : Eval .commonCRCW w (.setReg 3 (.sub (.reg 2) (.reg 1))) s s1 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_sub (WExpr.fits_reg (by rw [he2]; omega)) (WExpr.fits_reg (by rw [he1]; omega)))
      (by simp [he1, he2, k]) (by funext q; rfl)
  -- Step 2: `allocFill 6` (`origId[i] = actData[lo + i]`)
  rcases allocFill_step (mode := .commonCRCW) (w := w) (arrReg := 6) (var := 15)
      (countExpr := .reg 3) (valExpr := .load 4 (.add (.reg 1) (.reg 15))) (s := s1)
      (WExpr.fits_reg (by simp [s1]; omega))
      (fun i hi' ↦ by
        have hik : i < k := by simpa [s1] using hi'
        have hvLt := hCut.list_lt (lo + i) (by omega) (by omega)
        exact ⟨by omega, WExpr.fits_load
          (WExpr.fits_add
            (WExpr.fits_reg (by simp [hs1E1]; omega))
            (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self,
                Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hs1E1]; omega))
          (by simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
              Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hs1E1]
              change s.mem (s.arrEnv 4) (lo + i) < 2 ^ w; omega)⟩) with
    ⟨s2, hE2, hs2Sc, hs2Nx, hs2A6, hs2AOth, hs2E, hs2W, hs2O, _, _⟩
  simp only [s1, PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv,
      PRAMState.setReg_scope, PRAMState.setReg_nextArr] at hs2Sc hs2Nx hs2A6 hs2AOth hs2W hs2O
  have hs2E3 : s2.env 3 = k := by rw [hs2E]; simp [s1]
  have hs2Orig : ∀ i : Fin k, s2.mem (s2.arrEnv 6) i.1 = (emb i).1 := fun i ↦ by
    rw [hs2A6, hs2W i.1 (by simp)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
        Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 15),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 3), he1, emb]
  -- Step 3: `allocFill 7` (`posArr`, length 0)
  rcases allocFill_step (mode := .commonCRCW) (w := w) (arrReg := 7) (var := 15)
      (countExpr := .const 0) (valExpr := .const 0) (s := s2)
      (WExpr.fits_const (c := 0) (by omega)) (fun _ hi' ↦ by simp at hi') with
    ⟨s3, hE3, hs3Sc, hs3Nx, hs3A7, hs3AOth, hs3E, _, hs3O, _, _⟩
  have hs3Pres2 : ∀ aid j, ¬ AllocUnder s2.scope s2.nextArr aid → s3.mem aid j = s2.mem aid j :=
    fun aid j hNA ↦ hs3O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs3A6 : s3.arrEnv 6 = s.nextArr :: s.scope := (hs3AOth 6 (by omega)).trans hs2A6
  have hs3Orig : ∀ i : Fin k, s3.mem (s3.arrEnv 6) i.1 = (emb i).1 := fun i ↦ by
    rw [hs3A6, hs3Pres2 _ i.1 (by rw [hs2Sc, hs2Nx]; exact not_allocUnder_cons_of_lt (by omega)),
      ← hs2A6]
    exact hs2Orig i
  -- Step 4: `parWrite` `posArr[origId[i]] := i`
  rcases Eval.parWrite_exists (mode := .commonCRCW) (w := w) (var := 15) (countExpr := .reg 3)
      (condExpr := .const 1) (arrReg := 7) (idxExpr := .load 6 (.reg 15)) (valExpr := .reg 15)
      (s := s3) (WExpr.fits_reg (by rw [hs3E, hs2E3]; omega))
      (fun i hi' ↦ by
        have hik : i < k := by simpa [hs3E, hs2E3] using hi'
        exact ⟨by omega, WExpr.fits_const (c := 1) (by omega), fun _ ↦
          ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs3Orig ⟨i, hik⟩]
                have := (emb ⟨i, hik⟩).isLt; omega),
           WExpr.fits_reg (by simp; omega)⟩⟩)
      (fun i₁ h1 i₂ h2 _ _ hEq ↦ by
        have h1k : i₁ < k := by simpa [hs3E, hs2E3] using h1
        have h2k : i₂ < k := by simpa [hs3E, hs2E3] using h2
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs3Orig ⟨i₁, h1k⟩,
            hs3Orig ⟨i₂, h2k⟩] at hEq
        have := hCut.list_nodup (lo + i₁) (lo + i₂) (by omega) (by omega) (by omega) (by omega) hEq
        simp only [WExpr.eval_reg, Function.update_self]; omega) with
    ⟨mem4, hE4, hWr4, hOth4⟩
  set s4 : PRAMState := { s3 with mem := mem4 }
  have hs4Sc : s4.scope = s.scope := hs3Sc.trans hs2Sc
  have hs4Nx : s4.nextArr = s.nextArr + 2 := by change s3.nextArr = _; omega
  have hs4Pres2 : ∀ aid j, ¬ AllocUnder s2.scope s2.nextArr aid → s4.mem aid j = s2.mem aid j :=
    fun aid j hNA ↦ by
      have hne7 : aid ≠ s3.arrEnv 7 := by
        rw [hs3A7]; exact AllocUnder.ne_of_not hNA (AllocUnder.self _ _)
      exact (hOth4 aid j (Or.inl hne7)).trans (hs3Pres2 aid j hNA)
  have hs4Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs4Pres2 aid j fun hA ↦ hNA (AllocUnder.mono (by omega) (hs2Sc ▸ hA))).trans
        (hs2O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _)))
  have hs4A05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], s4.arrEnv r = s.arrEnv r := fun r hr ↦ by
    have h67 : r ≠ 6 ∧ r ≠ 7 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hs3AOth r h67.2).trans (hs2AOth r h67.1)
  have hs4Orig : ∀ i : Fin k, s4.mem (s4.arrEnv 6) i.1 = (emb i).1 := fun i ↦ by
    change s4.mem (s3.arrEnv 6) i.1 = _
    rw [hs3A6, hs4Pres2 _ i.1 (by rw [hs2Sc, hs2Nx]; exact not_allocUnder_cons_of_lt (by omega)),
      ← hs2A6]
    exact hs2Orig i
  have hs4Pos : ∀ i : Fin k, s4.mem (s4.arrEnv 7) (emb i).1 = i.1 := fun i ↦ by
    have hw4 := hWr4 i.1 (by rw [WExpr.eval_reg, hs3E, hs2E3]; exact i.isLt) (by simp)
    simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs3Orig i] at hw4
    exact hw4
  -- Step 5: `allocFill 8` (`intDeg[i] = rightDel[origId[i]] - leftDel[origId[i]]`)
  rcases allocFill_step (mode := .commonCRCW) (w := w) (arrReg := 8) (var := 15)
      (countExpr := .reg 3)
      (valExpr := .sub (.load 3 (.load 6 (.reg 15))) (.load 2 (.load 6 (.reg 15)))) (s := s4)
      (WExpr.fits_reg (by change s3.env 3 < 2 ^ w; rw [hs3E, hs2E3]; omega))
      (fun i hi' ↦ by
        have hik : i < k := by
          change i < s3.env 3 at hi'; rw [hs3E, hs2E3] at hi'; exact hi'
        have hdb := hCut.del_bounds (emb ⟨i, hik⟩)
        have hOff1 : s.mem (s.arrEnv 0) ((emb ⟨i, hik⟩).1 + 1) ≤ 2 * G.edgeFinset.card :=
          hEnd ▸ hCut.csr.off_mono (Nat.succ_le_of_lt (emb ⟨i, hik⟩).isLt) (le_refl n)
        have hL6 : (WExpr.load 6 (.reg 15)).Fits w s4.mem s4.arrEnv (Function.update s4.env 15 i) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs4Orig ⟨i, hik⟩]
                have := (emb ⟨i, hik⟩).isLt; omega)
        exact ⟨by omega, WExpr.fits_sub
          (WExpr.fits_load hL6 (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs4Orig ⟨i, hik⟩,
                hs4A05 3 (by decide), hs4Pres0 _ _ hF3]; omega))
          (WExpr.fits_load hL6 (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs4Orig ⟨i, hik⟩,
                hs4A05 2 (by decide), hs4Pres0 _ _ hF2]; omega))⟩) with
    ⟨s5, hE5, hs5Sc, hs5Nx, hs5A8, hs5AOth, hs5E, hs5W, hs5O, _, _⟩
  have hs5Pres4 : ∀ aid j, ¬ AllocUnder s4.scope s4.nextArr aid → s5.mem aid j = s4.mem aid j :=
    fun aid j hNA ↦ hs5O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs5IntDeg : ∀ i : Fin k, s5.mem (s5.arrEnv 8) i.1 = H.degree i := fun i ↦ by
    rw [hs5A8, hs5W i.1 (by change i.1 < s3.env 3; rw [hs3E, hs2E3]; exact i.isLt)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_sub,
        Function.update_self, hs4Orig i, hs4A05 3 (by decide), hs4A05 2 (by decide),
        hs4Pres0 _ _ hF3, hs4Pres0 _ _ hF2]
    exact (hDegEq i).symm
  -- Step 6: `call prefixSumProg` on `intDeg` → `arr 9 = hOff`, `reg 4 = 2 * m'`
  let sc6 : PRAMState :=
    { mem := s5.mem
      env := fun q ↦ ([WExpr.reg 3].map (WExpr.eval w s5.mem s5.arrEnv s5.env)).getD q 0
      arrEnv := fun q ↦ s5.arrEnv ([8].getD q 0)
      scope := s5.nextArr :: s5.scope
      nextArr := 0 }
  have hsc6_0 : sc6.env 0 = k := by
    simp only [sc6, List.map_cons, List.map_nil, List.getD_cons_zero, WExpr.eval_reg, hs5E]
    change s3.env 3 = k; rw [hs3E, hs2E3]
  have hSumDeg : ∀ i ≤ k,
      ∑ q ∈ Finset.range i, sc6.mem (sc6.arrEnv 0) q =
        ∑ q ∈ Finset.range i, if hq : q < k then H.degree ⟨q, hq⟩ else 0 := fun i hi ↦
    Finset.sum_congr rfl fun q hq ↦ by
      have hqk : q < k := lt_of_lt_of_le (Finset.mem_range.mp hq) hi
      simp only [hqk, ↓reduceDIte]
      exact hs5IntDeg ⟨q, hqk⟩
  have hSumEnd : ∑ q ∈ Finset.range k, sc6.mem (sc6.arrEnv 0) q = 2 * H.edgeFinset.card := by
    rw [hSumDeg k (le_refl k), ← Fin.sum_univ_eq_sum_range]
    have hEq : (∑ q : Fin k, if hq : q.1 < k then H.degree ⟨q.1, hq⟩ else 0) =
        ∑ q : Fin k, H.degree q :=
      Finset.sum_congr rfl fun q _ ↦ by simp [q.isLt]
    rw [hEq, SimpleGraph.sum_degrees_eq_twice_card_edges H]
  rcases eval_prefixSumProg (w := w) (s := sc6) hw (by rw [hsc6_0]; omega)
      (by rw [hsc6_0, hSumEnd]; omega) with
    ⟨sb6, W6, D6, _, _, hEb6, _, _, hsb6A0, hTb6, _, hsb6E0, hsb6Pref, hW6, hD6⟩
  have hCall6 := Eval.call (mode := .commonCRCW) (w := w) (argExprs := [.reg 3]) (arrArgs := [8])
    (retRegs := [4]) (retArrs := [9]) (body := prefixSumProg) (s := s5)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs5E]; change s3.env 3 < 2 ^ w; rw [hs3E, hs2E3]; omega))
    hEb6.toCommonCRCW
  set s6 : PRAMState :=
    { s5 with
      mem := sb6.mem
      env := writeRegs s5.env [4] ((List.range 1).map sb6.env)
      arrEnv := writeRegs s5.arrEnv [9] ((List.range 1).map sb6.arrEnv)
      nextArr := s5.nextArr + 1 }
  have hs6Sc : s6.scope = s.scope := hs5Sc.trans hs4Sc
  have hs6Nx : s6.nextArr = s.nextArr + 4 := by change s5.nextArr + 1 = _; omega
  have hs6Pres5 : ∀ aid j, ¬ AllocUnder s5.scope s5.nextArr aid → s6.mem aid j = s5.mem aid j :=
    fun aid j hNA ↦ Eval.mem_eq_of_not_writes hEb6 fun hT ↦
      hNA (AllocUnder.of_child (hTb6 aid j hT))
  have hs6Pres4 : ∀ aid j, ¬ AllocUnder s4.scope s4.nextArr aid → s6.mem aid j = s4.mem aid j :=
    fun aid j hNA ↦
      (hs6Pres5 aid j fun hA ↦ hNA (AllocUnder.mono (by omega) (hs5Sc ▸ hA))).trans
        (hs5Pres4 aid j hNA)
  have hs6A69 : s6.arrEnv 6 = s.nextArr :: s.scope ∧ s6.arrEnv 7 = (s.nextArr + 1) :: s.scope ∧
      s6.arrEnv 8 = (s.nextArr + 2) :: s.scope ∧ s6.arrEnv 9 = sb6.arrEnv 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Function.update s5.arrEnv 9 (sb6.arrEnv 0) 6 = _
      rw [Function.update_of_ne (by decide), hs5AOth 6 (by omega)]; exact hs3A6
    · change Function.update s5.arrEnv 9 (sb6.arrEnv 0) 7 = _
      rw [Function.update_of_ne (by decide), hs5AOth 7 (by omega)]; rw [hs3A7, hs2Sc, hs2Nx]
    · change Function.update s5.arrEnv 9 (sb6.arrEnv 0) 8 = _
      rw [Function.update_of_ne (by decide), hs5A8, hs4Sc, hs4Nx]
    · simp [s6, List.range_one]
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .commonCRCW w coloringExtendActSetup1Prog s s6 _ _ R T :=
    ⟨_, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hE5 hCall6))))⟩
  refine ⟨s6, _, _, Rall, Tall, hAll, hs6Sc, hs6Nx,
    by change Function.update s5.env 4 (sb6.env 0) 3 = k
       rw [Function.update_of_ne (by decide), hs5E]; exact hs3E.symm ▸ hs2E3,
    by change Function.update s5.env 4 (sb6.env 0) 4 = _
       rw [Function.update_self, hsb6E0, hsc6_0, hSumEnd],
    fun r hr ↦ by
      have h89 : r ≠ 8 ∧ r ≠ 9 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      change Function.update s5.arrEnv 9 (sb6.arrEnv 0) r = s.arrEnv r
      rw [Function.update_of_ne h89.2, hs5AOth r h89.1]; exact hs4A05 r hr,
    fun r hr ↦ by
      rw [hs6Sc, hs6Nx]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [hs6A69.1]; exact ⟨AllocUnder.self _ _, not_allocUnder_cons_of_lt (by omega)⟩
      · rw [hs6A69.2.1]; exact ⟨AllocUnder.mono (by omega) (AllocUnder.self _ _),
          not_allocUnder_cons_of_lt (by omega)⟩
      · rw [hs6A69.2.2.1]; exact ⟨AllocUnder.mono (by omega) (AllocUnder.self _ _),
          not_allocUnder_cons_of_lt (by omega)⟩
      · rw [hs6A69.2.2.2]
        have hCh : AllocUnder s.scope (s.nextArr + 3) (sb6.arrEnv 0) := by
          have h := AllocUnder.of_child hsb6A0; rwa [hs5Sc, hs4Sc, hs5Nx, hs4Nx] at h
        have hNot : ¬ AllocUnder s.scope (s.nextArr + 4) (sb6.arrEnv 0) := by
          have h := not_allocUnder_succ_of_child hsb6A0; rwa [hs5Sc, hs4Sc, hs5Nx, hs4Nx] at h
        exact ⟨AllocUnder.mono (by omega) hCh, hNot⟩,
    fun aid j hNA ↦
      (hs6Pres4 aid j fun hA ↦ hNA (AllocUnder.mono (by omega) (hs4Sc ▸ hA))).trans
        (hs4Pres0 aid j hNA),
    fun i ↦ by
      rw [hs6A69.1,
        hs6Pres4 _ i.1 (by rw [hs4Sc, hs4Nx]; exact not_allocUnder_cons_of_lt (by omega)),
        ← hs3A6]
      exact hs4Orig i,
    fun i ↦ by
      rw [hs6A69.2.1,
        hs6Pres4 _ _ (by rw [hs4Sc, hs4Nx]; exact not_allocUnder_cons_of_lt (by omega))]
      have hId : (s.nextArr + 1) :: s.scope = s4.arrEnv 7 := by
        change _ = s3.arrEnv 7; rw [hs3A7, hs2Sc, hs2Nx]
      rw [hId]; exact hs4Pos i,
    fun i ↦ by
      rw [hs6A69.2.2.1,
        hs6Pres5 _ i.1 (by
          rw [hs5Sc, hs4Sc, hs5Nx, hs4Nx]; exact not_allocUnder_cons_of_lt (by omega))]
      have hId : (s.nextArr + 2) :: s.scope = s5.arrEnv 8 := by rw [hs5A8, hs4Sc, hs4Nx]
      rw [hId]; exact hs5IntDeg i,
    fun i hi ↦ by
      rw [hs6A69.2.2.2]; change sb6.mem (sb6.arrEnv 0) i = _
      rw [hsb6Pref i (by rw [hsc6_0]; exact hi)]
      exact hSumDeg i hi,
    ?_, ?_⟩
  · rw [hsc6_0] at hW6
    have hL1 : (WExpr.reg 3).eval w s1.mem s1.arrEnv s1.env = k := by simp [s1]
    have hL3 : (WExpr.reg 3).eval w s3.mem s3.arrEnv s3.env = k := hs3E.symm ▸ hs2E3
    have hL4 : (WExpr.reg 3).eval w s4.mem s4.arrEnv s4.env = k := hs3E.symm ▸ hs2E3
    rw [hL1, hL3, hL4]
    simp only [WExpr.eval_const, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load,
        WExpr.cost_binop, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hMk : max 1 k ≤ k + 1 := max_le (by omega) (by omega)
    have hW6' : W6 ≤ 360 * (k + 1) := hW6
    omega
  · rw [hsc6_0] at hD6
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons,
        List.map_nil, List.foldr_cons, List.foldr_nil]
    have hC : Nat.clog 2 k ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
    have hD6' : D6 ≤ 160 * (Nat.clog 2 k + 1) := hD6
    omega

/-- Exact COMMON CRCW specification of `coloringExtendActSetup2Prog`. -/
theorem eval_coloringExtendActSetup2Prog {w n lo hi : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U W_act : Finset (Fin n)} {s s6 : PRAMState}
    (hBound : 64 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCut : OrderedCutAccess G w U W_act s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      (s.arrEnv 3) (s.arrEnv 4) lo hi)
    (hs6Sc : s6.scope = s.scope) (hs6Nx : s6.nextArr = s.nextArr + 4)
    (hs6E3 : s6.env 3 = hi - lo)
    (hs6E4 : s6.env 4 = 2 * (G.comap (fun q : Fin (hi - lo) ↦
      ⟨s.mem (s.arrEnv 4) (lo + q.1),
        hCut.list_lt (lo + q.1) (by omega) (by have := q.isLt; omega)⟩)).edgeFinset.card)
    (hs6A05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], s6.arrEnv r = s.arrEnv r)
    (hs6A69 : ∀ r ∈ [6, 7, 8, 9], AllocUnder s.scope s.nextArr (s6.arrEnv r) ∧
      ¬ AllocUnder s6.scope s6.nextArr (s6.arrEnv r))
    (hs6Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s6.mem aid j = s.mem aid j)
    (hs6Off : ∀ i ≤ hi - lo, s6.mem (s6.arrEnv 9) i =
      ∑ q ∈ Finset.range i, if hq : q < hi - lo then
        (G.comap (fun p : Fin (hi - lo) ↦
          ⟨s.mem (s.arrEnv 4) (lo + p.1),
            hCut.list_lt (lo + p.1) (by omega) (by have := p.isLt; omega)⟩)).degree ⟨q, hq⟩
      else 0) :
    let k := hi - lo
    let emb : Fin k → Fin n := fun q ↦
      ⟨s.mem (s.arrEnv 4) (lo + q.1), hCut.list_lt (lo + q.1) (by omega) (by have := q.isLt; omega)⟩
    let H := G.comap emb
    ∃ s11 W D R T,
      Eval .commonCRCW w coloringExtendActSetup2Prog s6 s11 W D R T ∧
      s11.scope = s.scope ∧ s11.nextArr = s.nextArr + 7 ∧
      s11.env 3 = k ∧ s11.env 5 = H.edgeFinset.card ∧
      (∀ r ∈ [0, 1, 2, 3, 4, 5], s11.arrEnv r = s.arrEnv r) ∧
      (∀ r ∈ [6, 7, 8, 9], s11.arrEnv r = s6.arrEnv r) ∧
      (∀ r ∈ [6, 7, 8, 9, 10, 11, 12], AllocUnder s.scope s.nextArr (s11.arrEnv r) ∧
        ¬ AllocUnder s11.scope s11.nextArr (s11.arrEnv r)) ∧
      s11.arrEnv 11 ≠ s11.arrEnv 12 ∧
      (∀ r ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10],
        s11.arrEnv r ≠ s11.arrEnv 11 ∧ s11.arrEnv r ≠ s11.arrEnv 12) ∧
      (∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → s11.mem aid j = s6.mem aid j) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s11.mem aid j = s.mem aid j) ∧
      (∀ i ≤ k, s11.mem (s11.arrEnv 10) i = s6.mem (s6.arrEnv 9) i + i) ∧
      W ≤ 40 * (k + 2 * H.edgeFinset.card + 1) ∧ D ≤ 40 := by
  intro k emb H
  have hSl := hCut.slice_le
  have hEdgesEq := (orderedCutAccess_emb_edges_eq hCut).2
  have hs6E3' : s6.env 3 = k := hs6E3
  have hs6E4' : s6.env 4 = 2 * H.edgeFinset.card := hs6E4
  have h2mLe : 2 * H.edgeFinset.card ≤ 2 * G.edgeFinset.card := by
    rw [hEdgesEq]
    have h1 := inducedEdgeCount_mono G (Finset.subset_univ W_act)
    have h2 : 2 * inducedEdgeCount G Finset.univ = 2 * G.edgeFinset.card := by
      rw [two_mul_inducedEdgeCount G Finset.univ, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
      refine Finset.sum_congr rfl fun v _ ↦ by
        rw [inducedDeg_eq_card_filter, ← G.card_neighborFinset_eq_degree]
        congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
    omega
  have hOffLe : ∀ i ≤ k, s6.mem (s6.arrEnv 9) i ≤ 2 * H.edgeFinset.card := fun i hi' ↦ by
    rw [hs6Off i hi']
    calc ∑ q ∈ Finset.range i, (if hq : q < k then H.degree ⟨q, hq⟩ else 0)
        ≤ ∑ q ∈ Finset.range k, (if hq : q < k then H.degree ⟨q, hq⟩ else 0) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hi')
      _ = ∑ q : Fin k, (if hq : q.1 < k then H.degree ⟨q.1, hq⟩ else 0) :=
          (Fin.sum_univ_eq_sum_range (fun q ↦ if hq : q < k then H.degree ⟨q, hq⟩ else 0) k).symm
      _ = ∑ q : Fin k, H.degree q := Finset.sum_congr rfl fun q _ ↦ by simp [q.isLt]
      _ = 2 * H.edgeFinset.card := SimpleGraph.sum_degrees_eq_twice_card_edges H
  let s7 := s6.setReg 5 H.edgeFinset.card
  have hE7 : Eval .commonCRCW w (.setReg 5 (.div (.reg 4) (.const 2))) s6 s7 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_div (WExpr.fits_reg (by rw [hs6E4']; omega))
        (WExpr.fits_const (c := 2) (by omega)) (by simp))
      (by simp [hs6E4']) (by funext q; rfl)
  let s8 := s7.setReg 6 (2 * H.edgeFinset.card + k)
  have hE8 : Eval .commonCRCW w (.setReg 6 (.add (.reg 4) (.reg 3))) s7 s8 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_add
        (WExpr.fits_reg (by simp [s7, hs6E4']; omega))
        (WExpr.fits_reg (by simp [s7, hs6E3']; omega))
        (by simp [s7, hs6E3', hs6E4']; omega))
      (by simp [s7, hs6E3', hs6E4'])
      (by funext q; rfl)
  have hs8E3 : s8.env 3 = k := by simp [s8, s7, hs6E3']
  have hs8E4 : s8.env 4 = 2 * H.edgeFinset.card := by simp [s8, s7, hs6E4']
  rcases allocFill_step (mode := .commonCRCW) (w := w) (arrReg := 10) (var := 15)
      (countExpr := .add (.reg 3) (.const 1)) (valExpr := .add (.load 9 (.reg 15)) (.reg 15))
      (s := s8)
      (WExpr.fits_add (WExpr.fits_reg (by rw [hs8E3]; omega))
        (WExpr.fits_const (c := 1) (by omega))
        (by simp only [WExpr.eval_const, WExpr.eval_reg, hs8E3]; omega))
      (fun i hi' ↦ by
        have hik : i ≤ k := by
          simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
              hs8E3] at hi'; omega
        have hLe := hOffLe i hik
        exact ⟨by omega, WExpr.fits_add
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, s8, s7, PRAMState.setReg_mem,
                PRAMState.setReg_env, PRAMState.setReg_arrEnv]; omega))
          (WExpr.fits_reg (by simp; omega))
          (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, s8, s7,
              PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv]; omega)⟩) with
    ⟨s9, hE9, hs9Sc, hs9Nx, hs9A10, hs9AOth, hs9E, hs9W, hs9O, _, _⟩
  simp only [s8, s7, PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv,
      PRAMState.setReg_scope, PRAMState.setReg_nextArr] at hs9Sc hs9Nx hs9A10 hs9AOth hs9W hs9O
  rcases allocFill_step (mode := .commonCRCW) (w := w) (arrReg := 11) (var := 15)
      (countExpr := .reg 4) (valExpr := .const 0) (s := s9)
      (WExpr.fits_reg (by rw [hs9E, hs8E4]; omega))
      (fun i hi' ↦ by
        have hm : i < 2 * H.edgeFinset.card := by simpa [hs9E, hs8E4] using hi'
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with
    ⟨s10, hE10, hs10Sc, hs10Nx, hs10A11, hs10AOth, hs10E, _, hs10O, _, _⟩
  rcases allocFill_step (mode := .commonCRCW) (w := w) (arrReg := 12) (var := 15)
      (countExpr := .reg 6) (valExpr := .const 0) (s := s10)
      (WExpr.fits_reg (by rw [hs10E, hs9E]; simp [s8, s7]; omega))
      (fun i hi' ↦ by
        have hp : i < 2 * H.edgeFinset.card + k := by
          simpa [hs10E, hs9E, s8, s7] using hi'
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with
    ⟨s11, hE11, hs11Sc, hs11Nx, hs11A12, hs11AOth, hs11E, _, hs11O, _, _⟩
  have hs11Sc' : s11.scope = s.scope := hs11Sc.trans (hs10Sc.trans (hs9Sc.trans hs6Sc))
  have hs11Nx' : s11.nextArr = s.nextArr + 7 := by omega
  have hs11Pres6 : ∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → s11.mem aid j = s6.mem aid j :=
    fun aid j hNA ↦ by
      rw [hs11O aid j (AllocUnder.ne_of_not hNA (by
            rw [hs10Sc, hs9Sc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _))),
          hs10O aid j (AllocUnder.ne_of_not hNA (by
            rw [hs9Sc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _))),
          hs9O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))]
  have hs11A09 : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], s11.arrEnv r = s6.arrEnv r := fun r hr ↦ by
    have hNe : r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs11AOth r hNe.2.2, hs10AOth r hNe.2.1, hs9AOth r hNe.1]
  have hs11A10 : s11.arrEnv 10 = (s.nextArr + 4) :: s.scope := by
    rw [hs11AOth 10 (by omega), hs10AOth 10 (by omega), hs9A10, hs6Sc, hs6Nx]
  have hs11A11 : s11.arrEnv 11 = (s.nextArr + 5) :: s.scope := by
    rw [hs11AOth 11 (by omega), hs10A11, hs9Sc, hs6Sc, hs9Nx, hs6Nx]
  have hs11A12 : s11.arrEnv 12 = (s.nextArr + 6) :: s.scope := by
    rw [hs11A12, hs10Sc, hs9Sc, hs6Sc, hs10Nx, hs9Nx, hs6Nx]
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T,
      Eval .commonCRCW w coloringExtendActSetup2Prog s6 s11 _ _ R T :=
    ⟨_, _, Eval.seq hE7 (Eval.seq hE8 (Eval.seq hE9 (Eval.seq hE10 hE11)))⟩
  refine ⟨s11, _, _, Rall, Tall, hAll, hs11Sc', hs11Nx',
    by rw [hs11E, hs10E, hs9E, hs8E3],
    by rw [hs11E, hs10E, hs9E]; simp [s8, s7],
    fun r hr ↦ (hs11A09 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)).trans (hs6A05 r hr),
    fun r hr ↦ hs11A09 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl <;> simp),
    fun r hr ↦ by
      rw [hs11Sc', hs11Nx']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hs11A09 6 (by decide)]
        have hA := hs6A69 6 (by decide)
        exact ⟨hA.1, fun h ↦ hA.2 (by rw [hs6Sc, hs6Nx]; exact AllocUnder.mono (by omega) h)⟩
      · rw [hs11A09 7 (by decide)]
        have hA := hs6A69 7 (by decide)
        exact ⟨hA.1, fun h ↦ hA.2 (by rw [hs6Sc, hs6Nx]; exact AllocUnder.mono (by omega) h)⟩
      · rw [hs11A09 8 (by decide)]
        have hA := hs6A69 8 (by decide)
        exact ⟨hA.1, fun h ↦ hA.2 (by rw [hs6Sc, hs6Nx]; exact AllocUnder.mono (by omega) h)⟩
      · rw [hs11A09 9 (by decide)]
        have hA := hs6A69 9 (by decide)
        exact ⟨hA.1, fun h ↦ hA.2 (by rw [hs6Sc, hs6Nx]; exact AllocUnder.mono (by omega) h)⟩
      · rw [hs11A10]; exact ⟨AllocUnder.mono (by omega) (AllocUnder.self _ _),
          not_allocUnder_cons_of_lt (by omega)⟩
      · rw [hs11A11]; exact ⟨AllocUnder.mono (by omega) (AllocUnder.self _ _),
          not_allocUnder_cons_of_lt (by omega)⟩
      · rw [hs11A12]; exact ⟨AllocUnder.mono (by omega) (AllocUnder.self _ _),
          not_allocUnder_cons_of_lt (by omega)⟩,
    by rw [hs11A11, hs11A12]; intro h; have := List.cons.inj h; omega,
    fun r hr ↦ by
      have hA11 : AllocUnder s6.scope s6.nextArr (s11.arrEnv 11) := by
        rw [hs11A11, hs6Sc, hs6Nx]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)
      have hA12 : AllocUnder s6.scope s6.nextArr (s11.arrEnv 12) := by
        rw [hs11A12, hs6Sc, hs6Nx]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)
      have hA11_0 : AllocUnder s.scope s.nextArr (s11.arrEnv 11) := by
        rw [hs11A11]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)
      have hA12_0 : AllocUnder s.scope s.nextArr (s11.arrEnv 12) := by
        rw [hs11A12]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hs11A09 0 (by decide), hs6A05 0 (by decide)]
        exact ⟨AllocUnder.ne_of_not (hFresh 0 (by decide)) hA11_0,
          AllocUnder.ne_of_not (hFresh 0 (by decide)) hA12_0⟩
      · rw [hs11A09 1 (by decide), hs6A05 1 (by decide)]
        exact ⟨AllocUnder.ne_of_not (hFresh 1 (by decide)) hA11_0,
          AllocUnder.ne_of_not (hFresh 1 (by decide)) hA12_0⟩
      · rw [hs11A09 2 (by decide), hs6A05 2 (by decide)]
        exact ⟨AllocUnder.ne_of_not (hFresh 2 (by decide)) hA11_0,
          AllocUnder.ne_of_not (hFresh 2 (by decide)) hA12_0⟩
      · rw [hs11A09 5 (by decide), hs6A05 5 (by decide)]
        exact ⟨AllocUnder.ne_of_not (hFresh 5 (by decide)) hA11_0,
          AllocUnder.ne_of_not (hFresh 5 (by decide)) hA12_0⟩
      · rw [hs11A09 6 (by decide)]
        exact ⟨AllocUnder.ne_of_not (hs6A69 6 (by decide)).2 hA11,
          AllocUnder.ne_of_not (hs6A69 6 (by decide)).2 hA12⟩
      · rw [hs11A09 7 (by decide)]
        exact ⟨AllocUnder.ne_of_not (hs6A69 7 (by decide)).2 hA11,
          AllocUnder.ne_of_not (hs6A69 7 (by decide)).2 hA12⟩
      · rw [hs11A09 8 (by decide)]
        exact ⟨AllocUnder.ne_of_not (hs6A69 8 (by decide)).2 hA11,
          AllocUnder.ne_of_not (hs6A69 8 (by decide)).2 hA12⟩
      · rw [hs11A09 9 (by decide)]
        exact ⟨AllocUnder.ne_of_not (hs6A69 9 (by decide)).2 hA11,
          AllocUnder.ne_of_not (hs6A69 9 (by decide)).2 hA12⟩
      · rw [hs11A10, hs11A11, hs11A12]
        exact ⟨fun h ↦ by have := List.cons.inj h; omega,
          fun h ↦ by have := List.cons.inj h; omega⟩,
    hs11Pres6,
    fun aid j hNA ↦
      (hs11Pres6 aid j fun hA ↦ hNA (AllocUnder.mono (by omega) (hs6Sc ▸ hA))).trans
        (hs6Pres0 aid j hNA),
    fun i hi' ↦ by
      rw [hs11A10,
        hs11O _ i (AllocUnder.ne_of_not (by
          rw [hs10Sc, hs9Sc, hs6Sc, hs10Nx, hs9Nx, hs6Nx]
          exact not_allocUnder_cons_of_lt (by omega)) (AllocUnder.self _ _)),
        hs10O _ i (AllocUnder.ne_of_not (by
          rw [hs9Sc, hs6Sc, hs9Nx, hs6Nx]
          exact not_allocUnder_cons_of_lt (by omega)) (AllocUnder.self _ _)),
        ← hs6Sc, ← hs6Nx, hs9W i (by
          simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
              Function.update_of_ne (by decide : (3 : ℕ) ≠ 6),
              Function.update_of_ne (by decide : (3 : ℕ) ≠ 5), hs6E3']; omega)]
      simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
          Function.update_self],
    ?_, ?_⟩
  · have hL8 : (WExpr.add (.reg 3) (.const 1)).eval w s8.mem s8.arrEnv s8.env = k + 1 := by
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, hs8E3]
    have hL9 : (WExpr.reg 4).eval w s9.mem s9.arrEnv s9.env = 2 * H.edgeFinset.card := by
      rw [WExpr.eval_reg, hs9E, hs8E4]
    have hL10 : (WExpr.reg 6).eval w s10.mem s10.arrEnv s10.env = 2 * H.edgeFinset.card + k := by
      rw [WExpr.eval_reg, hs10E, hs9E]; simp [s8, s7]
    rw [hL8, hL9, hL10]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop]
    have hM1 : max 1 (k + 1) = k + 1 := max_eq_right (Nat.succ_pos k)
    have hM2 : max 1 (2 * H.edgeFinset.card) ≤ 2 * H.edgeFinset.card + 1 :=
      max_le (by omega) (by omega)
    have hM3 : max 1 (2 * H.edgeFinset.card + k) ≤ k + 2 * H.edgeFinset.card + 1 :=
      max_le (by omega) (by omega)
    linarith
  · simp


end Papers.arxiv_2608_08296
