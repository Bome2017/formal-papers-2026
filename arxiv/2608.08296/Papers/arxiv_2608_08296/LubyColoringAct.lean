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

public import Papers.arxiv_2608_08296.LubyColoringActSetup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# COMMON CRCW Property (A2) Active-Subgraph Extension for `(deg + 1)`-Coloring

This module implements and verifies `coloringExtendActProg`, which constructs a reduced sorted
`(deg_H + 1)`-list coloring instance on the induced active subgraph `H = G[W_act]` in
`O(∑_{v ∈ W_act} (1 + deg_G v) + 1)` work and `O(log (n + 2))` depth on a COMMON CRCW PRAM
(Section 5, `main.tex` L479–488).

## Main definitions

- `coloringExtendActProg`: COMMON CRCW Property (A2) active-subgraph reduction program.

## Main results

- `eval_coloringExtendActProg`: exact specification matching
  `ExtendableGraphProblem.extendAct_spec`.
-/

public section

namespace Papers.arxiv_2608_08296

private def coloringExtendActFillProg : PRAMProg :=
  .seq (.parFor 10 (.reg 3)
    (.seq (.setReg 11 (.load 6 (.reg 10))) <|
     .seq (.setReg 12 (.load 2 (.reg 11))) <|
     .seq (.setReg 13 (.load 8 (.reg 10))) <|
     .seq (.setReg 14 (.load 9 (.reg 10))) <|
     .seq (.parWrite 15 (.reg 13) (.const 1) 11 (.add (.reg 14) (.reg 15))
       (.load 7 (.load 1 (.add (.reg 12) (.reg 15))))) <|
     .seq (.call [.reg 11] [0, 1, 2, 5] [7] [13] coloringVertexAvailProg) <|
     .seq (.setReg 8 (.load 10 (.reg 10))) <|
     .seq (.setReg 9 (.add (.reg 13) (.const 1))) <|
     .parWrite 15 (.reg 9) (.const 1) 12 (.add (.reg 8) (.reg 15)) (.load 13 (.reg 15)))) <|
  .seq (.copyArrReg 0 9) <|
  .seq (.copyArrReg 1 11) <|
  .seq (.copyArrReg 2 6) <|
  .seq (.copyArrReg 3 10) <|
  .seq (.copyArrReg 4 12) <|
  .seq (.setReg 0 (.reg 3)) <|
  .setReg 1 (.reg 5)

/-- COMMON CRCW Property (A2) active-subgraph reduction program for `(deg + 1)`-coloring.
Inputs: `env 0..2 = [n, lo, hi]`,
`arr 0..5 = [adjOff, adjData, leftDel, rightDel, actData, solArr]`.
Outputs: `env 0 = n' = |W_act|`, `env 1 = m' = |E(G[W_act])|`,
fresh `arr 0..4 = [hOff, hData, origId, palOff, palData]`. -/
def coloringExtendActProg : PRAMProg :=
  .seq coloringExtendActSetup1Prog (.seq coloringExtendActSetup2Prog coloringExtendActFillProg)

private theorem eval_coloringExtendActThreadPart2 {w n lo hi : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U W_act : Finset (Fin n)} {s s11 st5 : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 64 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCut : OrderedCutAccess G w U W_act s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      (s.arrEnv 3) (s.arrEnv 4) lo hi)
    (hSolFit : ∀ v < n, s.mem (s.arrEnv 5) v < 2 ^ w)
    (hs11Sc : s11.scope = s.scope) (hs11Nx : s11.nextArr = s.nextArr + 7)
    (hs11A05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], s11.arrEnv r = s.arrEnv r)
    (hs11Alloc : ∀ r ∈ [6, 7, 8, 9, 10, 11, 12], AllocUnder s.scope s.nextArr (s11.arrEnv r) ∧
      ¬ AllocUnder s11.scope s11.nextArr (s11.arrEnv r))
    (hs11Ne11_12 : s11.arrEnv 11 ≠ s11.arrEnv 12)
    (hs11Ne1112 : ∀ r ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10],
      s11.arrEnv r ≠ s11.arrEnv 11 ∧ s11.arrEnv r ≠ s11.arrEnv 12)
    {i : ℕ} (hik : i < hi - lo)
    (hPalStep : s11.mem (s11.arrEnv 10) (i + 1) = s11.mem (s11.arrEnv 10) i +
      ((G.comap (fun q : Fin (hi - lo) ↦
        ⟨s.mem (s.arrEnv 4) (lo + q.1),
          hCut.list_lt (lo + q.1) (by omega) (by have := q.isLt; omega)⟩)).degree ⟨i, hik⟩ + 1))
    (hPalI1Le : s11.mem (s11.arrEnv 10) (i + 1) ≤ 2 * G.edgeFinset.card + (hi - lo))
    (hst5Sc : st5.scope = i :: s11.nextArr :: s11.scope) (hst5Nx : st5.nextArr = 0)
    (hst5E10 : st5.env 10 = i)
    (hst5E11 : st5.env 11 = s.mem (s.arrEnv 4) (lo + i))
    (hst5E13 : st5.env 13 =
      (G.comap (fun q : Fin (hi - lo) ↦
        ⟨s.mem (s.arrEnv 4) (lo + q.1),
          hCut.list_lt (lo + q.1) (by omega) (by have := q.isLt; omega)⟩)).degree ⟨i, hik⟩)
    (hst5A : ∀ r, st5.arrEnv r = s11.arrEnv r)
    (hst5PresNe11 : ∀ aid j, aid ≠ s11.arrEnv 11 → st5.mem aid j = s11.mem aid j)
    (hst5M05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], ∀ j, st5.mem (s.arrEnv r) j = s.mem (s.arrEnv r) j) :
    let k := hi - lo
    let emb : Fin k → Fin n := fun q ↦
      ⟨s.mem (s.arrEnv 4) (lo + q.1), hCut.list_lt (lo + q.1) (by omega) (by have := q.isLt; omega)⟩
    let H := G.comap emb
    let iv : Fin k := ⟨i, hik⟩
    let body2 := PRAMProg.seq (.call [.reg 11] [0, 1, 2, 5] [7] [13] coloringVertexAvailProg)
      (.seq (.setReg 8 (.load 10 (.reg 10)))
        (.seq (.setReg 9 (.add (.reg 13) (.const 1)))
          (.parWrite 15 (.reg 9) (.const 1) 12 (.add (.reg 8) (.reg 15))
            (.load 13 (.reg 15)))))
    ∃ st9 W D R T,
      Eval .commonCRCW w body2 st5 st9 W D R T ∧
      (∀ j, st9.mem (s11.arrEnv 11) j = st5.mem (s11.arrEnv 11) j) ∧
      (∀ t < H.degree iv + 1,
        st9.mem (s11.arrEnv 12) (s11.mem (s11.arrEnv 10) i + t) < G.degree (emb iv) + 1 ∧
        ∀ u ∈ U, G.Adj (emb iv) u →
          st9.mem (s11.arrEnv 12) (s11.mem (s11.arrEnv 10) i + t) ≠ s.mem (s.arrEnv 5) u.1) ∧
      (∀ t₁ t₂, t₁ < t₂ → t₂ < H.degree iv + 1 →
        st9.mem (s11.arrEnv 12) (s11.mem (s11.arrEnv 10) i + t₁) <
          st9.mem (s11.arrEnv 12) (s11.mem (s11.arrEnv 10) i + t₂)) ∧
      W ≤ 940 * (1 + G.degree (emb iv)) ∧
      D ≤ 280 * (Nat.clog 2 (n + 2) + 1) + 25 ∧
      (∀ p, R p → p.1 ∈ [s11.arrEnv 0, s11.arrEnv 1, s11.arrEnv 2, s11.arrEnv 5,
        s11.arrEnv 6, s11.arrEnv 7, s11.arrEnv 8, s11.arrEnv 9, s11.arrEnv 10] ∨
        AllocUnder (i :: s11.nextArr :: s11.scope) 0 p.1) ∧
      (∀ p, T p → (p.1 = s11.arrEnv 12 ∧
        s11.mem (s11.arrEnv 10) i ≤ p.2 ∧ p.2 < s11.mem (s11.arrEnv 10) (i + 1)) ∨
        AllocUnder (i :: s11.nextArr :: s11.scope) 0 p.1) := by
  intro k emb H iv body2
  have hSl := hCut.slice_le
  have hvW : emb iv ∈ W_act := (hCut.list_mem (emb iv)).mpr ⟨lo + i, by omega, by omega, rfl⟩
  have hDegEq : H.degree iv = s.mem (s.arrEnv 3) (emb iv).1 - s.mem (s.arrEnv 2) (emb iv).1 :=
    orderedCutAccess_emb_degree hCut iv
  have hdb := hCut.del_bounds (emb iv)
  have hStepG := hCut.csr.off_succ (emb iv)
  have hDegHLeG : H.degree iv ≤ G.degree (emb iv) := by omega
  have hDegGLt : G.degree (emb iv) < n := by simpa using G.degree_lt_card_verts (emb iv)
  have hCut5 : OrderedCutAccess G w U W_act st5.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      (s.arrEnv 3) (s.arrEnv 4) lo hi := by
    have h0 := hst5M05 0 (by decide); have h1 := hst5M05 1 (by decide)
    have h2 := hst5M05 2 (by decide); have h3 := hst5M05 3 (by decide)
    have h4 := hst5M05 4 (by decide)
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
  let sc6 : PRAMState :=
    { mem := st5.mem
      env := fun q ↦ ([WExpr.reg 11].map (WExpr.eval w st5.mem st5.arrEnv st5.env)).getD q 0
      arrEnv := fun q ↦ st5.arrEnv ([0, 1, 2, 5].getD q 0)
      scope := st5.nextArr :: st5.scope
      nextArr := 0 }
  have hsc6_0 : sc6.env 0 = (emb iv).1 := hst5E11
  have hsc6A : sc6.arrEnv 0 = s.arrEnv 0 ∧ sc6.arrEnv 1 = s.arrEnv 1 ∧
      sc6.arrEnv 2 = s.arrEnv 2 ∧ sc6.arrEnv 3 = s.arrEnv 5 :=
    ⟨(hst5A 0).trans (hs11A05 0 (by decide)), (hst5A 1).trans (hs11A05 1 (by decide)),
     (hst5A 2).trans (hs11A05 2 (by decide)), (hst5A 5).trans (hs11A05 5 (by decide))⟩
  rcases eval_coloringVertexAvailProg (w := w) (G := G) (U := U) (Wset := W_act)
      (rightDel := s.arrEnv 3) (listArr := s.arrEnv 4) (s := sc6) (v := emb iv)
      hw (by omega) hsc6_0
      (fun r hr hA ↦ by
        have hL : AllocUnder s.scope s.nextArr (sc6.arrEnv r) := by
          have h1 := AllocUnder.of_child hA; rw [hst5Sc, hst5Nx] at h1
          exact AllocUnder.mono (by omega) (hs11Sc ▸ AllocUnder.of_parChild h1)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · rw [hsc6A.1] at hL; exact hFresh 0 (by decide) hL
        · rw [hsc6A.2.1] at hL; exact hFresh 1 (by decide) hL
        · rw [hsc6A.2.2.1] at hL; exact hFresh 2 (by decide) hL
        · rw [hsc6A.2.2.2] at hL; exact hFresh 5 (by decide) hL)
      (by rw [hsc6A.1, hsc6A.2.1, hsc6A.2.2.1]; exact hCut5)
      hvW (fun u hu ↦ by
        rw [hsc6A.2.2.2]; change st5.mem (s.arrEnv 5) u < 2 ^ w
        rw [hst5M05 5 (by decide)]; exact hSolFit u hu) with
    ⟨sb6, W6, D6, R6, T6, hEb6, _, _, hsb6A0, hTb6, hRb6, hAvGe, _, hAvLt, hAvInc, hAvNe,
      hW6, hD6⟩
  have hCall6 := Eval.call (mode := .commonCRCW) (w := w) (argExprs := [.reg 11])
    (arrArgs := [0, 1, 2, 5]) (retRegs := [7]) (retArrs := [13])
    (body := coloringVertexAvailProg) (s := st5)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by
        rw [hst5E11]; have hLt := (emb iv).isLt; dsimp only [emb, iv] at hLt; omega)) hEb6
  set st6 : PRAMState :=
    { st5 with
      mem := sb6.mem
      env := writeRegs st5.env [7] ((List.range 1).map sb6.env)
      arrEnv := writeRegs st5.arrEnv [13] ((List.range 1).map sb6.arrEnv)
      nextArr := st5.nextArr + 1 }
  have hst6Pres5 : ∀ aid j, ¬ AllocUnder st5.scope st5.nextArr aid →
      st6.mem aid j = st5.mem aid j :=
    fun aid j hNA ↦ Eval.mem_eq_of_not_writes hEb6 fun hT ↦
      hNA (AllocUnder.of_child (hTb6 aid j hT))
  have hAvGeDeg : H.degree iv + 1 ≤ sb6.env 0 := by
    have hAvGe' : G.degree (emb iv) + 1 -
        (st5.mem (sc6.arrEnv 2) (emb iv).1 - st5.mem (sc6.arrEnv 0) (emb iv).1) ≤ sb6.env 0 := hAvGe
    rw [hsc6A.1, hsc6A.2.2.1, hst5M05 0 (by decide), hst5M05 2 (by decide)] at hAvGe'
    omega
  have hst6E10 : st6.env 10 = i := by simp [st6, List.range_one, hst5E10]
  have hst6E13 : st6.env 13 = H.degree iv := by
    simp only [st6, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons, List.map_nil,
        Function.update_of_ne (by decide : (13 : ℕ) ≠ 7), hst5E13]; rfl
  have hst6A10 : st6.arrEnv 10 = s11.arrEnv 10 := by simp [st6, List.range_one, hst5A]
  have hst6A12 : st6.arrEnv 12 = s11.arrEnv 12 := by simp [st6, List.range_one, hst5A]
  have hst6A13 : st6.arrEnv 13 = sb6.arrEnv 0 := by simp [st6, List.range_one]
  have hst6M10 : st6.mem (st6.arrEnv 10) i = s11.mem (s11.arrEnv 10) i := by
    rw [hst6A10, hst6Pres5 _ i (by
          rw [hst5Sc, hst5Nx]
          exact fun hA ↦ (hs11Alloc 10 (by decide)).2 (AllocUnder.of_parChild hA)),
      hst5PresNe11 _ i (hs11Ne1112 10 (by decide)).1]
  let st7 := st6.setReg 8 (s11.mem (s11.arrEnv 10) i)
  have hE7 : Eval .commonCRCW w (.setReg 8 (.load 10 (.reg 10))) st6 st7 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [hst6E10]; omega))
        (by simp only [WExpr.eval_reg, hst6E10, hst6M10]; omega))
      (by simp only [WExpr.eval_reg, WExpr.eval_load, hst6E10, hst6M10]) (by funext q; rfl)
  let st8 := st7.setReg 9 (H.degree iv + 1)
  have hst7E8 : st7.env 8 = s11.mem (s11.arrEnv 10) i := by simp [st7]
  have hst7E13 : st7.env 13 = H.degree iv := by simp [st7, hst6E13]
  have hE8 : Eval .commonCRCW w (.setReg 9 (.add (.reg 13) (.const 1))) st7 st8 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_add (WExpr.fits_reg (by rw [hst7E13]; omega))
        (WExpr.fits_const (c := 1) (by omega)) (by
          simp only [WExpr.eval_const, WExpr.eval_reg, hst7E13]; omega))
      (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
          hst7E13]) (by funext q; rfl)
  have hst8E8 : st8.env 8 = s11.mem (s11.arrEnv 10) i := by simp [st8, hst7E8]
  have hst8E9 : st8.env 9 = H.degree iv + 1 := by simp [st8]
  rcases Eval.parWrite_exists (mode := .commonCRCW) (w := w) (var := 15) (countExpr := .reg 9)
      (condExpr := .const 1) (arrReg := 12) (idxExpr := .add (.reg 8) (.reg 15))
      (valExpr := .load 13 (.reg 15)) (s := st8)
      (WExpr.fits_reg (by rw [hst8E9]; omega))
      (fun t ht ↦ by
        have htd : t < H.degree iv + 1 := by simpa [hst8E9] using ht
        exact ⟨by omega, WExpr.fits_const (c := 1) (by omega), fun _ ↦
          ⟨WExpr.fits_add (WExpr.fits_reg (by simp [hst8E8]; omega))
            (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self,
                Function.update_of_ne (by decide : (8 : ℕ) ≠ 15), hst8E8]; omega),
           WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self]
                change sb6.mem (st6.arrEnv 13) t < 2 ^ w
                rw [hst6A13]; have := hAvLt t (lt_of_lt_of_le htd hAvGeDeg); omega)⟩⟩)
      (fun t₁ _ t₂ _ _ _ hIdx ↦ by
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
            Function.update_of_ne (by decide : (8 : ℕ) ≠ 15), hst8E8] at hIdx
        have hEqT : t₁ = t₂ := by omega
        subst hEqT; rfl) with
    ⟨mem9, hE9, hWr9, hOth9⟩
  set st9 : PRAMState := { st8 with mem := mem9 }
  have hst9M12 : ∀ t < H.degree iv + 1,
      st9.mem (s11.arrEnv 12) (s11.mem (s11.arrEnv 10) i + t) = sb6.mem (sb6.arrEnv 0) t :=
    fun t ht ↦ by
      have hw9 := hWr9 t (by simpa [hst8E9] using ht) (by simp)
      simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
          Function.update_self, Function.update_of_ne (by decide : (8 : ℕ) ≠ 15), hst8E8] at hw9
      change mem9 (st6.arrEnv 12) (s11.mem (s11.arrEnv 10) i + t) =
        sb6.mem (st6.arrEnv 13) t at hw9
      rw [hst6A12, hst6A13] at hw9; exact hw9
  refine ⟨st9, _, _, _, _, Eval.seq hCall6 (Eval.seq hE7 (Eval.seq hE8 hE9)),
    fun j ↦ by
      change mem9 (s11.arrEnv 11) j = _
      rw [hOth9 _ j (Or.inl (by
        change s11.arrEnv 11 ≠ st6.arrEnv 12; rw [hst6A12]; exact hs11Ne11_12))]
      exact hst6Pres5 _ j (by
        rw [hst5Sc, hst5Nx]
        exact fun hA ↦ (hs11Alloc 11 (by decide)).2 (AllocUnder.of_parChild hA)),
    fun t ht ↦ by
      rw [hst9M12 t ht]
      exact ⟨hAvLt t (lt_of_lt_of_le ht hAvGeDeg),
        fun u huU hadj ↦ by
          have hne := hAvNe t (lt_of_lt_of_le ht hAvGeDeg) u huU hadj
          change sb6.mem (sb6.arrEnv 0) t ≠ st5.mem (sc6.arrEnv 3) u.1 at hne
          rw [hsc6A.2.2.2, hst5M05 5 (by decide)] at hne; exact hne⟩,
    fun t₁ t₂ h12 h2 ↦ by
      rw [hst9M12 t₁ (lt_trans h12 h2), hst9M12 t₂ h2]
      exact hAvInc t₁ t₂ h12 (lt_of_lt_of_le h2 hAvGeDeg),
    ?_, ?_,
    fun p hp ↦ by
      rcases hp with (⟨e, he, h6a⟩ | h6b) | h7 | h8 | h9
      · simp only [List.mem_singleton] at he; subst he; simp at h6a
      · rcases hRb6 p.1 p.2 h6b with h | h | h | ⟨h, _⟩ | hCh
        · left; rw [hsc6A.1, ← hs11A05 0 (by decide)] at h; simp [h]
        · left; rw [hsc6A.2.1, ← hs11A05 1 (by decide)] at h; simp [h]
        · left; rw [hsc6A.2.2.1, ← hs11A05 2 (by decide)] at h; simp [h]
        · left; rw [hsc6A.2.2.2, ← hs11A05 5 (by decide)] at h; simp [h]
        · right; rw [← hst5Sc, ← hst5Nx]; exact AllocUnder.of_child hCh
      · simp only [WExpr.reads_reg, WExpr.reads_load, hst6A10, false_or] at h7
        left; have ha : p.1 = s11.arrEnv 10 := congrArg Prod.fst h7; simp [ha]
      · simp at h8
      · rcases h9 with h9a | ⟨_, _, h9b | ⟨_, h9c | h9d⟩⟩
        · simp at h9a
        · simp at h9b
        · simp at h9c
        · simp only [WExpr.reads_reg, WExpr.reads_load, false_or] at h9d
          have ha : p.1 = sb6.arrEnv 0 := (congrArg Prod.fst h9d).trans hst6A13
          have hCh := AllocUnder.of_child hsb6A0; rw [hst5Sc, hst5Nx] at hCh
          right; rw [ha]; exact hCh,
    fun p hp ↦ by
      simp only [false_or] at hp
      rcases hp with hT6 | ⟨hA, t, ht, _, hIdx⟩
      · right; have hCh := AllocUnder.of_child (hTb6 p.1 p.2 hT6)
        rw [hst5Sc, hst5Nx] at hCh; exact hCh
      · have htd : t < H.degree iv + 1 := by simpa [hst8E9] using ht
        have hPS : s11.mem (s11.arrEnv 10) (i + 1) =
            s11.mem (s11.arrEnv 10) i + (H.degree iv + 1) := hPalStep
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
            Function.update_of_ne (by decide : (8 : ℕ) ≠ 15), hst8E8] at hIdx
        left; exact ⟨hA.trans hst6A12, by omega, by omega⟩⟩
  · have hL8 : (WExpr.reg 9).eval w st8.mem st8.arrEnv st8.env = H.degree iv + 1 := hst8E9
    rw [hL8]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
    have hM : max 1 (H.degree iv + 1) ≤ G.degree (emb iv) + 1 := max_le (by omega) (by omega)
    have hW6' : W6 ≤ 900 * (G.degree (emb iv) + 1) := hW6
    omega
  · simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons,
      List.map_nil, List.foldr_cons, List.foldr_nil]
    have hD6' : D6 ≤ 280 * (Nat.clog 2 (n + 2) + 1) := hD6
    omega

private theorem eval_coloringExtendActThread {w n lo hi : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U W_act : Finset (Fin n)} {s s11 : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 64 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCut : OrderedCutAccess G w U W_act s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      (s.arrEnv 3) (s.arrEnv 4) lo hi)
    (hSolFit : ∀ v < n, s.mem (s.arrEnv 5) v < 2 ^ w)
    (hs11Sc : s11.scope = s.scope) (hs11Nx : s11.nextArr = s.nextArr + 7)
    (hs11A05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], s11.arrEnv r = s.arrEnv r)
    (hs11Alloc : ∀ r ∈ [6, 7, 8, 9, 10, 11, 12], AllocUnder s.scope s.nextArr (s11.arrEnv r) ∧
      ¬ AllocUnder s11.scope s11.nextArr (s11.arrEnv r))
    (hs11Ne11_12 : s11.arrEnv 11 ≠ s11.arrEnv 12)
    (hs11Ne1112 : ∀ r ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10],
      s11.arrEnv r ≠ s11.arrEnv 11 ∧ s11.arrEnv r ≠ s11.arrEnv 12)
    (hs11Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s11.mem aid j = s.mem aid j)
    (hs11Orig : ∀ i : Fin (hi - lo), s11.mem (s11.arrEnv 6) i.1 = s.mem (s.arrEnv 4) (lo + i.1))
    (hs11Pos : ∀ i : Fin (hi - lo), s11.mem (s11.arrEnv 7) (s.mem (s.arrEnv 4) (lo + i.1)) = i.1)
    (hs11IntDeg : ∀ i : Fin (hi - lo), s11.mem (s11.arrEnv 8) i.1 =
      (G.comap (fun q : Fin (hi - lo) ↦
        ⟨s.mem (s.arrEnv 4) (lo + q.1),
          hCut.list_lt (lo + q.1) (by omega) (by have := q.isLt; omega)⟩)).degree i)
    (hs11Off : ∀ i ≤ hi - lo, s11.mem (s11.arrEnv 9) i =
      ∑ q ∈ Finset.range i, if hq : q < hi - lo then
        (G.comap (fun p : Fin (hi - lo) ↦
          ⟨s.mem (s.arrEnv 4) (lo + p.1),
            hCut.list_lt (lo + p.1) (by omega) (by have := p.isLt; omega)⟩)).degree ⟨q, hq⟩
      else 0)
    (hs11PalOff : ∀ i ≤ hi - lo, s11.mem (s11.arrEnv 10) i = s11.mem (s11.arrEnv 9) i + i)
    {i : ℕ} (hik : i < hi - lo) :
    let k := hi - lo
    let emb : Fin k → Fin n := fun q ↦
      ⟨s.mem (s.arrEnv 4) (lo + q.1), hCut.list_lt (lo + q.1) (by omega) (by have := q.isLt; omega)⟩
    let H := G.comap emb
    let iv : Fin k := ⟨i, hik⟩
    let st0 : PRAMState :=
      { s11 with
        env := Function.update s11.env 10 i
        scope := i :: s11.nextArr :: s11.scope
        nextArr := 0 }
    let body := PRAMProg.seq (.setReg 11 (.load 6 (.reg 10)))
      (.seq (.setReg 12 (.load 2 (.reg 11)))
        (.seq (.setReg 13 (.load 8 (.reg 10)))
          (.seq (.setReg 14 (.load 9 (.reg 10)))
            (.seq (.parWrite 15 (.reg 13) (.const 1) 11 (.add (.reg 14) (.reg 15))
                (.load 7 (.load 1 (.add (.reg 12) (.reg 15)))))
              (.seq (.call [.reg 11] [0, 1, 2, 5] [7] [13] coloringVertexAvailProg)
                (.seq (.setReg 8 (.load 10 (.reg 10)))
                  (.seq (.setReg 9 (.add (.reg 13) (.const 1)))
                    (.parWrite 15 (.reg 9) (.const 1) 12 (.add (.reg 8) (.reg 15))
                      (.load 13 (.reg 15))))))))))
    ∃ stF W D R T,
      Eval .commonCRCW w body st0 stF W D R T ∧
      (∀ t < H.degree iv,
        stF.mem (s11.arrEnv 11) (s11.mem (s11.arrEnv 9) i + t) =
          s11.mem (s11.arrEnv 7) (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb iv).1 + t))) ∧
      (∀ t < H.degree iv + 1,
        stF.mem (s11.arrEnv 12) (s11.mem (s11.arrEnv 10) i + t) < G.degree (emb iv) + 1 ∧
        ∀ u ∈ U, G.Adj (emb iv) u →
          stF.mem (s11.arrEnv 12) (s11.mem (s11.arrEnv 10) i + t) ≠ s.mem (s.arrEnv 5) u.1) ∧
      (∀ t₁ t₂, t₁ < t₂ → t₂ < H.degree iv + 1 →
        stF.mem (s11.arrEnv 12) (s11.mem (s11.arrEnv 10) i + t₁) <
          stF.mem (s11.arrEnv 12) (s11.mem (s11.arrEnv 10) i + t₂)) ∧
      W ≤ 1000 * (1 + G.degree (emb iv)) ∧
      D ≤ 280 * (Nat.clog 2 (n + 2) + 1) + 50 ∧
      (∀ p, R p →
        p.1 ∈ [s11.arrEnv 0, s11.arrEnv 1, s11.arrEnv 2, s11.arrEnv 5,
          s11.arrEnv 6, s11.arrEnv 7, s11.arrEnv 8, s11.arrEnv 9, s11.arrEnv 10] ∨
        AllocUnder (i :: s11.nextArr :: s11.scope) 0 p.1) ∧
      (∀ p, T p →
        (p.1 = s11.arrEnv 11 ∧
          s11.mem (s11.arrEnv 9) i ≤ p.2 ∧ p.2 < s11.mem (s11.arrEnv 9) (i + 1)) ∨
        (p.1 = s11.arrEnv 12 ∧
          s11.mem (s11.arrEnv 10) i ≤ p.2 ∧ p.2 < s11.mem (s11.arrEnv 10) (i + 1)) ∨
        AllocUnder (i :: s11.nextArr :: s11.scope) 0 p.1) := by
  intro k emb H iv st0 body
  have hSl := hCut.slice_le
  have hEnd := hCut.csr.off_end_eq_two_mul_edges
  have hDegEq : H.degree iv =
      s.mem (s.arrEnv 3) (emb iv).1 - s.mem (s.arrEnv 2) (emb iv).1 :=
    orderedCutAccess_emb_degree hCut iv
  have hdb := hCut.del_bounds (emb iv)
  have hStepG := hCut.csr.off_succ (emb iv)
  have hOffG1 : s.mem (s.arrEnv 0) ((emb iv).1 + 1) ≤ 2 * G.edgeFinset.card :=
    hEnd ▸ hCut.csr.off_mono (Nat.succ_le_of_lt (emb iv).isLt) (le_refl n)
  have hDegHLeG : H.degree iv ≤ G.degree (emb iv) := by omega
  have hDegGLt : G.degree (emb iv) < n := by
    have := G.degree_lt_card_verts (emb iv); simpa using this
  have hOffStep : s11.mem (s11.arrEnv 9) (i + 1) = s11.mem (s11.arrEnv 9) i + H.degree iv := by
    rw [hs11Off (i + 1) hik, hs11Off i (le_of_lt hik), Finset.sum_range_succ]
    simp only [hik, ↓reduceDIte]; rfl
  have hPalStep : s11.mem (s11.arrEnv 10) (i + 1) =
      s11.mem (s11.arrEnv 10) i + (H.degree iv + 1) := by
    rw [hs11PalOff (i + 1) hik, hs11PalOff i (le_of_lt hik), hOffStep]; omega
  have h2mLe : 2 * H.edgeFinset.card ≤ 2 * G.edgeFinset.card := by
    rw [(orderedCutAccess_emb_edges_eq hCut).2]
    have h1 := inducedEdgeCount_mono G (Finset.subset_univ W_act)
    have h2 : 2 * inducedEdgeCount G Finset.univ = 2 * G.edgeFinset.card := by
      rw [two_mul_inducedEdgeCount G Finset.univ, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
      refine Finset.sum_congr rfl fun v _ ↦ by
        rw [inducedDeg_eq_card_filter, ← G.card_neighborFinset_eq_degree]
        congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
    omega
  have hOffI1Le : s11.mem (s11.arrEnv 9) (i + 1) ≤ 2 * H.edgeFinset.card := by
    rw [hs11Off (i + 1) hik]
    have h1 : ∑ q ∈ Finset.range (i + 1), (if hq : q < k then H.degree ⟨q, hq⟩ else 0) ≤
        ∑ q ∈ Finset.range k, (if hq : q < k then H.degree ⟨q, hq⟩ else 0) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hik)
    have hSumK : ∑ q ∈ Finset.range k, (if hq : q < k then H.degree ⟨q, hq⟩ else 0) =
        2 * H.edgeFinset.card := by
      rw [← Fin.sum_univ_eq_sum_range]
      have h2 : (∑ q : Fin k, if hq : q.1 < k then H.degree ⟨q.1, hq⟩ else 0) =
          ∑ q : Fin k, H.degree q :=
        Finset.sum_congr rfl fun q _ ↦ by simp only [q.isLt, ↓reduceDIte, Fin.eta]
      rw [h2, SimpleGraph.sum_degrees_eq_twice_card_edges H]
    exact h1.trans_eq hSumK
  have hPalI1Le : s11.mem (s11.arrEnv 10) (i + 1) ≤ 2 * H.edgeFinset.card + k := by
    rw [hs11PalOff (i + 1) hik]; omega
  have hM11_05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], ∀ j, s11.mem (s11.arrEnv r) j = s.mem (s.arrEnv r) j :=
    fun r hr j ↦ by rw [hs11A05 r hr]; exact hs11Pres0 _ j (hFresh r hr)
  have hvW : emb iv ∈ W_act := (hCut.list_mem (emb iv)).mpr ⟨lo + i, by omega, by omega, rfl⟩
  -- Steps 1–4: load `(v, leftDel[v], deg_H(i), hOff[i])` into `reg 11..14`
  let st1 := st0.setReg 11 (emb iv).1
  have hE1 : Eval .commonCRCW w (.setReg 11 (.load 6 (.reg 10))) st0 st1 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by simp [st0]; omega))
        (by simp only [WExpr.eval_reg, st0, Function.update_self]
            have hO : s11.mem (s11.arrEnv 6) i = (emb iv).1 := hs11Orig iv
            rw [hO]; have := (emb iv).isLt; omega))
      (by simp only [WExpr.eval_reg, WExpr.eval_load, st0,
          Function.update_self]; exact hs11Orig iv) (by funext q; rfl)
  let st2 := st1.setReg 12 (s.mem (s.arrEnv 2) (emb iv).1)
  have hst1E10 : st1.env 10 = i := by simp [st1, st0]
  have hst1E11 : st1.env 11 = (emb iv).1 := by simp [st1]
  have hE2 : Eval .commonCRCW w (.setReg 12 (.load 2 (.reg 11))) st1 st2 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [hst1E11]; have := (emb iv).isLt; omega))
        (by simp only [WExpr.eval_reg, hst1E11]
            change s11.mem (s11.arrEnv 2) (emb iv).1 < 2 ^ w
            rw [hM11_05 2 (by decide)]; omega))
      (by simp only [WExpr.eval_reg, WExpr.eval_load, hst1E11]
          change s11.mem (s11.arrEnv 2) (emb iv).1 = _; exact hM11_05 2 (by decide) _)
      (by funext q; rfl)
  let st3 := st2.setReg 13 (H.degree iv)
  have hst2E10 : st2.env 10 = i := by simp [st2, hst1E10]
  have hE3 : Eval .commonCRCW w (.setReg 13 (.load 8 (.reg 10))) st2 st3 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [hst2E10]; omega))
        (by simp only [WExpr.eval_reg, hst2E10]
            have hD : s11.mem (s11.arrEnv 8) i = H.degree iv := hs11IntDeg iv
            change s11.mem (s11.arrEnv 8) i < 2 ^ w; rw [hD]; omega))
      (by simp only [WExpr.eval_reg, WExpr.eval_load, hst2E10]
          change s11.mem (s11.arrEnv 8) i = _; exact hs11IntDeg iv) (by funext q; rfl)
  let st4 := st3.setReg 14 (s11.mem (s11.arrEnv 9) i)
  have hst3E10 : st3.env 10 = i := by simp [st3, hst2E10]
  have hE4 : Eval .commonCRCW w (.setReg 14 (.load 9 (.reg 10))) st3 st4 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [hst3E10]; omega))
        (by simp only [WExpr.eval_reg, hst3E10]; change s11.mem (s11.arrEnv 9) i < 2 ^ w; omega))
      (by simp only [WExpr.eval_reg, WExpr.eval_load, hst3E10]; rfl) (by funext q; rfl)
  have hst4E : st4.env 10 = i ∧ st4.env 11 = (emb iv).1 ∧
      st4.env 12 = s.mem (s.arrEnv 2) (emb iv).1 ∧ st4.env 13 = H.degree iv ∧
      st4.env 14 = s11.mem (s11.arrEnv 9) i := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [st4, st3, st2, st1, st0]
  -- Step 5: `parWrite` filling `hData` (`arr 11`) slice for vertex `iv`
  rcases Eval.parWrite_exists (mode := .commonCRCW) (w := w) (var := 15) (countExpr := .reg 13)
      (condExpr := .const 1) (arrReg := 11) (idxExpr := .add (.reg 14) (.reg 15))
      (valExpr := .load 7 (.load 1 (.add (.reg 12) (.reg 15)))) (s := st4)
      (WExpr.fits_reg (by rw [hst4E.2.2.2.1]; omega))
      (fun t ht ↦ by
        have htd : t < H.degree iv := by simpa [hst4E.2.2.2.1] using ht
        have hjInt := (hCut.internal_mem (emb iv) hvW (s.mem (s.arrEnv 2) (emb iv).1 + t)
          (by omega) (by omega)).mp ⟨by omega, by omega⟩
        rcases (hCut.list_mem ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb iv).1 + t),
            hjInt.1⟩).mp hjInt.2 with ⟨idx, h1, h2, hEq⟩
        have hPosVal : s11.mem (s11.arrEnv 7)
            (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb iv).1 + t)) = idx - lo := by
          have hlo : lo + (idx - lo) = idx := by omega
          have hP := hs11Pos ⟨idx - lo, by omega⟩
          dsimp only at hP; rw [hlo, hEq] at hP; exact hP
        exact ⟨by omega, WExpr.fits_const (c := 1) (by omega), fun _ ↦
          ⟨WExpr.fits_add (WExpr.fits_reg (by simp [hst4E.2.2.2.2]; omega))
            (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self,
                Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), hst4E.2.2.2.2]; omega),
           WExpr.fits_load
            (WExpr.fits_load
              (WExpr.fits_add (WExpr.fits_reg (by simp [hst4E.2.2.1]; omega))
                (WExpr.fits_reg (by simp; omega))
                (by simp only [WExpr.eval_reg, Function.update_self,
                    Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), hst4E.2.2.1]; omega))
              (by simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                  Function.update_self, Function.update_of_ne (by decide : (12 : ℕ) ≠ 15),
                  hst4E.2.2.1]
                  change s11.mem (s11.arrEnv 1) (s.mem (s.arrEnv 2) (emb iv).1 + t) < 2 ^ w
                  rw [hM11_05 1 (by decide)]; have := hjInt.1; omega))
            (by simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
                Function.update_self, Function.update_of_ne (by decide : (12 : ℕ) ≠ 15),
                hst4E.2.2.1]
                change s11.mem (s11.arrEnv 7)
                  (s11.mem (s11.arrEnv 1) (s.mem (s.arrEnv 2) (emb iv).1 + t)) < 2 ^ w
                rw [hM11_05 1 (by decide), hPosVal]; omega)⟩⟩)
      (fun t₁ ht₁ t₂ ht₂ _ _ hIdx ↦ by
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
            Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), hst4E.2.2.2.2] at hIdx
        have hEqT : t₁ = t₂ := by omega
        subst hEqT; rfl) with
    ⟨mem5, hE5, hWr5, hOth5⟩
  set st5 : PRAMState := { st4 with mem := mem5 }
  have hst5PresNe11 : ∀ aid j, aid ≠ s11.arrEnv 11 → st5.mem aid j = s11.mem aid j :=
    fun aid j hne ↦ hOth5 aid j (Or.inl hne)
  have hst5M05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], ∀ j, st5.mem (s.arrEnv r) j = s.mem (s.arrEnv r) j :=
    fun r hr j ↦ by
      have hne : s.arrEnv r ≠ s11.arrEnv 11 :=
        AllocUnder.ne_of_not (hFresh r hr) (hs11Alloc 11 (by decide)).1
      exact (hst5PresNe11 _ j hne).trans (hs11Pres0 _ j (hFresh r hr))
  -- Steps 6–9 via `eval_coloringExtendActThreadPart2`
  rcases eval_coloringExtendActThreadPart2 (st5 := st5) hw hBound hFresh hCut hSolFit hs11Sc hs11Nx
      hs11A05 hs11Alloc hs11Ne11_12 hs11Ne1112 hik hPalStep (by omega) rfl rfl hst4E.1 hst4E.2.1
      hst4E.2.2.2.1 (fun _ ↦ rfl) hst5PresNe11 hst5M05 with
    ⟨st9, W69, D69, R69, T69, hE69, hst9Pres11, hst9M12, hst9Inc, hW69, hD69, hR69, hT69⟩
  have hst9M11 : ∀ t < H.degree iv,
      st9.mem (s11.arrEnv 11) (s11.mem (s11.arrEnv 9) i + t) =
        s11.mem (s11.arrEnv 7) (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb iv).1 + t)) :=
    fun t ht ↦ by
      rw [hst9Pres11]
      have hw5 := hWr5 t (by simpa [hst4E.2.2.2.1] using ht) (by simp)
      simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
          Function.update_self, Function.update_of_ne (by decide : (14 : ℕ) ≠ 15),
          Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), hst4E.2.2.2.2, hst4E.2.2.1] at hw5
      change mem5 (s11.arrEnv 11) (s11.mem (s11.arrEnv 9) i + t) =
        s11.mem (s11.arrEnv 7) (s11.mem (s11.arrEnv 1) (s.mem (s.arrEnv 2) (emb iv).1 + t)) at hw5
      rw [hM11_05 1 (by decide)] at hw5; exact hw5
  refine ⟨st9, _, _, _, _,
    Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hE5 hE69)))),
    hst9M11, hst9M12, hst9Inc, ?_, ?_,
    fun p hp ↦ by
      rcases hp with h1 | h2 | h3 | h4 | h5 | h6
      · simp only [WExpr.reads_reg, WExpr.reads_load, false_or] at h1
        left; have ha : p.1 = s11.arrEnv 6 := congrArg Prod.fst h1; simp [ha]
      · simp only [WExpr.reads_reg, WExpr.reads_load, false_or] at h2
        left; have ha : p.1 = s11.arrEnv 2 := congrArg Prod.fst h2; simp [ha]
      · simp only [WExpr.reads_reg, WExpr.reads_load, false_or] at h3
        left; have ha : p.1 = s11.arrEnv 8 := congrArg Prod.fst h3; simp [ha]
      · simp only [WExpr.reads_reg, WExpr.reads_load, false_or] at h4
        left; have ha : p.1 = s11.arrEnv 9 := congrArg Prod.fst h4; simp [ha]
      · rcases h5 with h5a | ⟨t, _, h5b | ⟨_, h5c | h5d⟩⟩
        · simp at h5a
        · simp at h5b
        · simp at h5c
        · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, false_or,
            or_false] at h5d
          rcases h5d with hEq | hEq
          · left; have ha : p.1 = s11.arrEnv 1 := congrArg Prod.fst hEq; simp [ha]
          · left; have ha : p.1 = s11.arrEnv 7 := congrArg Prod.fst hEq; simp [ha]
      · exact hR69 p h6,
    fun p hp ↦ by
      simp only [false_or] at hp
      rcases hp with ⟨hA, t, ht, _, hIdx⟩ | h6
      · have htd : t < H.degree iv := by simpa [hst4E.2.2.2.1] using ht
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
            Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), hst4E.2.2.2.2] at hIdx
        exact Or.inl ⟨hA, by omega, by omega⟩
      · rcases hT69 p h6 with h6a | h6b
        · exact Or.inr (Or.inl h6a)
        · exact Or.inr (Or.inr h6b)⟩
  · have hL4 : (WExpr.reg 13).eval w st4.mem st4.arrEnv st4.env = H.degree iv := hst4E.2.2.2.1
    rw [hL4]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop]
    change W69 ≤ 940 * (1 + G.degree (emb iv)) at hW69
    have hM1 : max 1 (H.degree iv) ≤ G.degree (emb iv) + 1 := max_le (by omega) (by omega)
    omega
  · simp
    omega

private theorem eval_coloringExtendActFillProg {w n lo hi : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U W_act : Finset (Fin n)} {s s11 : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 64 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCut : OrderedCutAccess G w U W_act s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      (s.arrEnv 3) (s.arrEnv 4) lo hi)
    (hSolFit : ∀ v < n, s.mem (s.arrEnv 5) v < 2 ^ w)
    (hs11Sc : s11.scope = s.scope) (hs11Nx : s11.nextArr = s.nextArr + 7)
    (hs11E3 : s11.env 3 = hi - lo)
    (hs11E5 : s11.env 5 = (G.comap (fun q : Fin (hi - lo) ↦
      ⟨s.mem (s.arrEnv 4) (lo + q.1),
        hCut.list_lt (lo + q.1) (by omega) (by have := q.isLt; omega)⟩)).edgeFinset.card)
    (hs11A05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], s11.arrEnv r = s.arrEnv r)
    (hs11Alloc : ∀ r ∈ [6, 7, 8, 9, 10, 11, 12], AllocUnder s.scope s.nextArr (s11.arrEnv r) ∧
      ¬ AllocUnder s11.scope s11.nextArr (s11.arrEnv r))
    (hs11Ne11_12 : s11.arrEnv 11 ≠ s11.arrEnv 12)
    (hs11Ne1112 : ∀ r ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10],
      s11.arrEnv r ≠ s11.arrEnv 11 ∧ s11.arrEnv r ≠ s11.arrEnv 12)
    (hs11Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s11.mem aid j = s.mem aid j)
    (hs11Orig : ∀ i : Fin (hi - lo), s11.mem (s11.arrEnv 6) i.1 = s.mem (s.arrEnv 4) (lo + i.1))
    (hs11Pos : ∀ i : Fin (hi - lo), s11.mem (s11.arrEnv 7) (s.mem (s.arrEnv 4) (lo + i.1)) = i.1)
    (hs11IntDeg : ∀ i : Fin (hi - lo), s11.mem (s11.arrEnv 8) i.1 =
      (G.comap (fun q : Fin (hi - lo) ↦
        ⟨s.mem (s.arrEnv 4) (lo + q.1),
          hCut.list_lt (lo + q.1) (by omega) (by have := q.isLt; omega)⟩)).degree i)
    (hs11Off : ∀ i ≤ hi - lo, s11.mem (s11.arrEnv 9) i =
      ∑ q ∈ Finset.range i, if hq : q < hi - lo then
        (G.comap (fun p : Fin (hi - lo) ↦
          ⟨s.mem (s.arrEnv 4) (lo + p.1),
            hCut.list_lt (lo + p.1) (by omega) (by have := p.isLt; omega)⟩)).degree ⟨q, hq⟩
      else 0)
    (hs11PalOff : ∀ i ≤ hi - lo, s11.mem (s11.arrEnv 10) i = s11.mem (s11.arrEnv 9) i + i) :
    let k := hi - lo
    let emb : Fin k → Fin n := fun q ↦
      ⟨s.mem (s.arrEnv 4) (lo + q.1), hCut.list_lt (lo + q.1) (by omega) (by have := q.isLt; omega)⟩
    let H := G.comap emb
    ∃ s' W D R T,
      Eval .commonCRCW w coloringExtendActFillProg s11 s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr ≤ s'.nextArr ∧
      s'.env 0 = k ∧ s'.env 1 = H.edgeFinset.card ∧
      (∀ r ∈ [0, 1, 2, 3, 4], AllocUnder s.scope s.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      ColoringIsInstance w H s'.mem (s'.arrEnv 0) (s'.arrEnv 1) (s'.arrEnv 3) (s'.arrEnv 4) ∧
      (∀ i : Fin k, s'.mem (s'.arrEnv 2) i.1 = (emb i).1) ∧
      (∀ i : Fin k, ∀ p, s'.mem (s'.arrEnv 3) i.1 ≤ p → p < s'.mem (s'.arrEnv 3) (i.1 + 1) →
        s'.mem (s'.arrEnv 4) p < G.degree (emb i) + 1 ∧
        ∀ u ∈ U, G.Adj (emb i) u → s'.mem (s'.arrEnv 4) p ≠ s.mem (s.arrEnv 5) u.1) ∧
      W ≤ 1050 * (∑ v ∈ W_act, (1 + G.degree v) + 1) ∧
      D ≤ 350 * Nat.clog 2 (n + 2) + 350 + 1 := by
  intro k emb H
  have hSl := hCut.slice_le
  have hDegEq : ∀ i : Fin k, H.degree i =
      s.mem (s.arrEnv 3) (emb i).1 - s.mem (s.arrEnv 2) (emb i).1 :=
    fun i ↦ orderedCutAccess_emb_degree hCut i
  have hOffMono : ∀ a b, a ≤ b → b ≤ k → s11.mem (s11.arrEnv 9) a ≤ s11.mem (s11.arrEnv 9) b :=
    fun a b hab hb ↦ by
      rw [hs11Off a (le_trans hab hb), hs11Off b hb]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  have hOffStep : ∀ i : Fin k, s11.mem (s11.arrEnv 9) (i.1 + 1) =
      s11.mem (s11.arrEnv 9) i.1 + H.degree i := fun i ↦ by
    rw [hs11Off (i.1 + 1) i.isLt, hs11Off i.1 (le_of_lt i.isLt), Finset.sum_range_succ]
    have hiLt : i.1 < hi - lo := i.isLt
    simp only [hiLt, ↓reduceDIte]; rfl
  have hOffEnd : s11.mem (s11.arrEnv 9) k = 2 * H.edgeFinset.card := by
    rw [hs11Off k (le_refl k), ← Fin.sum_univ_eq_sum_range]
    have hEq : (∑ q : Fin k, if hq : q.1 < k then H.degree ⟨q.1, hq⟩ else 0) =
        ∑ q : Fin k, H.degree q := Finset.sum_congr rfl fun q _ ↦ by simp [q.isLt]
    rw [hEq, SimpleGraph.sum_degrees_eq_twice_card_edges H]
  have h2mLe : 2 * H.edgeFinset.card ≤ 2 * G.edgeFinset.card := by
    rw [(orderedCutAccess_emb_edges_eq hCut).2]
    have h1 := inducedEdgeCount_mono G (Finset.subset_univ W_act)
    have h2 : 2 * inducedEdgeCount G Finset.univ = 2 * G.edgeFinset.card := by
      rw [two_mul_inducedEdgeCount G Finset.univ, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
      refine Finset.sum_congr rfl fun v _ ↦ by
        rw [inducedDeg_eq_card_filter, ← G.card_neighborFinset_eq_degree]
        congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
    omega
  let body := PRAMProg.seq (.setReg 11 (.load 6 (.reg 10)))
    (.seq (.setReg 12 (.load 2 (.reg 11)))
      (.seq (.setReg 13 (.load 8 (.reg 10)))
        (.seq (.setReg 14 (.load 9 (.reg 10)))
          (.seq (.parWrite 15 (.reg 13) (.const 1) 11 (.add (.reg 14) (.reg 15))
              (.load 7 (.load 1 (.add (.reg 12) (.reg 15)))))
            (.seq (.call [.reg 11] [0, 1, 2, 5] [7] [13] coloringVertexAvailProg)
              (.seq (.setReg 8 (.load 10 (.reg 10)))
                (.seq (.setReg 9 (.add (.reg 13) (.const 1)))
                  (.parWrite 15 (.reg 9) (.const 1) 12 (.add (.reg 8) (.reg 15))
                    (.load 13 (.reg 15))))))))))
  let Post : ℕ → PRAMState → Prop := fun i stI ↦
    ∀ hi' : i < k,
      let iv : Fin k := ⟨i, hi'⟩
      (∀ t < H.degree iv,
        stI.mem (s11.arrEnv 11) (s11.mem (s11.arrEnv 9) i + t) =
          s11.mem (s11.arrEnv 7) (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb iv).1 + t))) ∧
      (∀ t < H.degree iv + 1,
        stI.mem (s11.arrEnv 12) (s11.mem (s11.arrEnv 10) i + t) < G.degree (emb iv) + 1 ∧
        ∀ u ∈ U, G.Adj (emb iv) u →
          stI.mem (s11.arrEnv 12) (s11.mem (s11.arrEnv 10) i + t) ≠ s.mem (s.arrEnv 5) u.1) ∧
      (∀ t₁ t₂, t₁ < t₂ → t₂ < H.degree iv + 1 →
        stI.mem (s11.arrEnv 12) (s11.mem (s11.arrEnv 10) i + t₁) <
          stI.mem (s11.arrEnv 12) (s11.mem (s11.arrEnv 10) i + t₂))
  let Wb : ℕ → ℕ := fun i ↦ if hi' : i < k then 1000 * (1 + G.degree (emb ⟨i, hi'⟩)) else 0
  let Db : ℕ → ℕ := fun _ ↦ 280 * (Nat.clog 2 (n + 2) + 1) + 50
  let Rb : ℕ → ArrId × ℕ → Prop := fun i p ↦
    p.1 ∈ [s11.arrEnv 0, s11.arrEnv 1, s11.arrEnv 2, s11.arrEnv 5,
      s11.arrEnv 6, s11.arrEnv 7, s11.arrEnv 8, s11.arrEnv 9, s11.arrEnv 10] ∨
    AllocUnder (i :: s11.nextArr :: s11.scope) 0 p.1
  let Tb : ℕ → ArrId × ℕ → Prop := fun i p ↦
    (p.1 = s11.arrEnv 11 ∧
      s11.mem (s11.arrEnv 9) i ≤ p.2 ∧ p.2 < s11.mem (s11.arrEnv 9) (i + 1)) ∨
    (p.1 = s11.arrEnv 12 ∧
      s11.mem (s11.arrEnv 10) i ≤ p.2 ∧ p.2 < s11.mem (s11.arrEnv 10) (i + 1)) ∨
    AllocUnder (i :: s11.nextArr :: s11.scope) 0 p.1
  have hNotUnder11 : ∀ aid, aid ∈ [s11.arrEnv 0, s11.arrEnv 1, s11.arrEnv 2, s11.arrEnv 5,
      s11.arrEnv 6, s11.arrEnv 7, s11.arrEnv 8, s11.arrEnv 9, s11.arrEnv 10] →
      ¬ AllocUnder s11.scope s11.nextArr aid := fun aid haid hA ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at haid
    rcases haid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hFresh 0 (by decide) <| by
        rw [hs11A05 0 (by decide), hs11Sc, hs11Nx] at hA; exact AllocUnder.mono (by omega) hA
    · exact hFresh 1 (by decide) <| by
        rw [hs11A05 1 (by decide), hs11Sc, hs11Nx] at hA; exact AllocUnder.mono (by omega) hA
    · exact hFresh 2 (by decide) <| by
        rw [hs11A05 2 (by decide), hs11Sc, hs11Nx] at hA; exact AllocUnder.mono (by omega) hA
    · exact hFresh 5 (by decide) <| by
        rw [hs11A05 5 (by decide), hs11Sc, hs11Nx] at hA; exact AllocUnder.mono (by omega) hA
    · exact (hs11Alloc 6 (by decide)).2 hA
    · exact (hs11Alloc 7 (by decide)).2 hA
    · exact (hs11Alloc 8 (by decide)).2 hA
    · exact (hs11Alloc 9 (by decide)).2 hA
    · exact (hs11Alloc 10 (by decide)).2 hA
  have hNeList1112 : ∀ aid, aid ∈ [s11.arrEnv 0, s11.arrEnv 1, s11.arrEnv 2, s11.arrEnv 5,
      s11.arrEnv 6, s11.arrEnv 7, s11.arrEnv 8, s11.arrEnv 9, s11.arrEnv 10] →
      aid ≠ s11.arrEnv 11 ∧ aid ≠ s11.arrEnv 12 := fun aid haid ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at haid
    rcases haid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs11Ne1112 0 (by decide)
    · exact hs11Ne1112 1 (by decide)
    · exact hs11Ne1112 2 (by decide)
    · exact hs11Ne1112 5 (by decide)
    · exact hs11Ne1112 6 (by decide)
    · exact hs11Ne1112 7 (by decide)
    · exact hs11Ne1112 8 (by decide)
    · exact hs11Ne1112 9 (by decide)
    · exact hs11Ne1112 10 (by decide)
  rcases Eval.parFor_of_spec (mode := .commonCRCW) (w := w) (var := 10) (countExpr := .reg 3)
      (body := body) (s := s11) (WExpr.fits_reg (by rw [hs11E3]; omega))
      Post Wb Db Rb Tb
      (fun i hi' ↦ by
        have hik : i < k := by simpa [hs11E3] using hi'
        refine ⟨by omega, ?_⟩
        rcases eval_coloringExtendActThread hw hBound hFresh hCut hSolFit hs11Sc hs11Nx hs11A05
            hs11Alloc hs11Ne11_12 hs11Ne1112 hs11Pres0 hs11Orig hs11Pos hs11IntDeg hs11Off
            hs11PalOff hik with
          ⟨stF, Wi, Di, Ri, Ti, hEi, hM11, hM12, hInc, hWi, hDi, hRi, hTi⟩
        refine ⟨stF, Wi, Di, Ri, Ti, hEi, fun _ ↦ ⟨hM11, hM12, hInc⟩,
          by simp only [Wb, hik, ↓reduceDIte]; exact hWi, hDi, hRi, hTi⟩)
      (fun t₁ ht₁ t₂ ht₂ hne p ⟨h1, h2⟩ ↦ by
        have h1k : t₁ < k := by simpa [hs11E3] using ht₁
        have h2k : t₂ < k := by simpa [hs11E3] using ht₂
        rcases h1 with ⟨ha1, a1, b1⟩ | ⟨ha1, a1, b1⟩ | hAl1 <;>
          rcases h2 with ⟨ha2, a2, b2⟩ | ⟨ha2, a2, b2⟩ | hAl2
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hOffMono (t₁ + 1) t₂ (by omega) (le_of_lt h2k); omega
          · have := hOffMono (t₂ + 1) t₁ (by omega) (le_of_lt h1k); omega
        · exact hs11Ne11_12 (ha1.symm.trans ha2)
        · exact (hs11Alloc 11 (by decide)).2 (ha1 ▸ AllocUnder.of_parChild hAl2)
        · exact hs11Ne11_12 (ha2.symm.trans ha1)
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hM := hOffMono (t₁ + 1) t₂ (by omega) (le_of_lt h2k)
            rw [hs11PalOff (t₁ + 1) h1k] at b1; rw [hs11PalOff t₂ (le_of_lt h2k)] at a2; omega
          · have hM := hOffMono (t₂ + 1) t₁ (by omega) (le_of_lt h1k)
            rw [hs11PalOff (t₂ + 1) h2k] at b2; rw [hs11PalOff t₁ (le_of_lt h1k)] at a1; omega
        · exact (hs11Alloc 12 (by decide)).2 (ha1 ▸ AllocUnder.of_parChild hAl2)
        · exact (hs11Alloc 11 (by decide)).2 (ha2 ▸ AllocUnder.of_parChild hAl1)
        · exact (hs11Alloc 12 (by decide)).2 (ha2 ▸ AllocUnder.of_parChild hAl1)
        · exact not_allocUnder_both_of_ne hne ⟨hAl1, hAl2⟩)
      (fun t₁ _ t₂ _ hne p ⟨hR, hT⟩ ↦ by
        rcases hR with hIn | hAl1 <;> rcases hT with ⟨hA, _⟩ | ⟨hA, _⟩ | hAl2
        · exact (hNeList1112 p.1 hIn).1 hA
        · exact (hNeList1112 p.1 hIn).2 hA
        · exact hNotUnder11 p.1 hIn (AllocUnder.of_parChild hAl2)
        · exact (hs11Alloc 11 (by decide)).2 (hA ▸ AllocUnder.of_parChild hAl1)
        · exact (hs11Alloc 12 (by decide)).2 (hA ▸ AllocUnder.of_parChild hAl1)
        · exact not_allocUnder_both_of_ne hne ⟨hAl1, hAl2⟩) with
    ⟨mem12, stF, Wp, Dp, _, _, hEp, hPost, hWr, hOth, hWp, hDp, _, _⟩
  set s12 : PRAMState := { s11 with mem := mem12, nextArr := s11.nextArr + 1 }
  -- 5 `copyArrReg` + 2 `setReg` to place outputs in `arr 0..4` and `env 0..1`
  let s13 := s12.setArr 0 (s12.arrEnv 9)
  let s14 := s13.setArr 1 (s13.arrEnv 11)
  let s15 := s14.setArr 2 (s14.arrEnv 6)
  let s16 := s15.setArr 3 (s15.arrEnv 10)
  let s17 := s16.setArr 4 (s16.arrEnv 12)
  let s18 := s17.setReg 0 k
  let s19 := s18.setReg 1 H.edgeFinset.card
  have hE13 : Eval .commonCRCW w (.copyArrReg 0 9) s12 s13 1 1 _ _ := Eval.copyArrReg 0 9 s12
  have hE14 : Eval .commonCRCW w (.copyArrReg 1 11) s13 s14 1 1 _ _ := Eval.copyArrReg 1 11 s13
  have hE15 : Eval .commonCRCW w (.copyArrReg 2 6) s14 s15 1 1 _ _ := Eval.copyArrReg 2 6 s14
  have hE16 : Eval .commonCRCW w (.copyArrReg 3 10) s15 s16 1 1 _ _ := Eval.copyArrReg 3 10 s15
  have hE17 : Eval .commonCRCW w (.copyArrReg 4 12) s16 s17 1 1 _ _ := Eval.copyArrReg 4 12 s16
  have hE18 : Eval .commonCRCW w (.setReg 0 (.reg 3)) s17 s18 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by change s11.env 3 < 2 ^ w; rw [hs11E3]; omega)) hs11E3
      (by funext q; rfl)
  have hs18E5 : s18.env 5 = H.edgeFinset.card := by
    change s11.env 5 = _; exact hs11E5
  have hE19 : Eval .commonCRCW w (.setReg 1 (.reg 5)) s18 s19 1 1 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_reg (by rw [hs18E5]; omega))
      (by rw [WExpr.eval_reg, hs18E5])
      (by funext q; rfl)
  have hs19A : s19.arrEnv 0 = s11.arrEnv 9 ∧ s19.arrEnv 1 = s11.arrEnv 11 ∧
      s19.arrEnv 2 = s11.arrEnv 6 ∧ s19.arrEnv 3 = s11.arrEnv 10 ∧
      s19.arrEnv 4 = s11.arrEnv 12 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [s19, s18, s17, s16, s15, s14, s13, s12]
  have hs19Pres11 : ∀ aid j, aid ≠ s11.arrEnv 11 → aid ≠ s11.arrEnv 12 →
      ¬ AllocUnder s11.scope s11.nextArr aid → s19.mem aid j = s11.mem aid j :=
    fun aid j h11 h12 hNA ↦ hOth aid j fun t _ hT ↦ by
      rcases hT with ⟨hA, _⟩ | ⟨hA, _⟩ | hAl
      · exact h11 hA
      · exact h12 hA
      · exact hNA (AllocUnder.of_parChild hAl)
  have hs19Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s19.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs19Pres11 aid j (AllocUnder.ne_of_not hNA (hs11Alloc 11 (by decide)).1)
        (AllocUnder.ne_of_not hNA (hs11Alloc 12 (by decide)).1)
        fun hA ↦ hNA (by rw [hs11Sc, hs11Nx] at hA; exact AllocUnder.mono (by omega) hA)).trans
        (hs11Pres0 aid j hNA)
  have hs19Off : ∀ i ≤ k, s19.mem (s19.arrEnv 0) i = s11.mem (s11.arrEnv 9) i := fun i _ ↦ by
    rw [hs19A.1]; exact hs19Pres11 _ i (hs11Ne1112 9 (by decide)).1 (hs11Ne1112 9 (by decide)).2
      (hs11Alloc 9 (by decide)).2
  have hs19PalOff : ∀ i ≤ k, s19.mem (s19.arrEnv 3) i = s11.mem (s11.arrEnv 10) i := fun i _ ↦ by
    rw [hs19A.2.2.2.1]
    exact hs19Pres11 _ i (hs11Ne1112 10 (by decide)).1 (hs11Ne1112 10 (by decide)).2
      (hs11Alloc 10 (by decide)).2
  have hs19Orig : ∀ i : Fin k, s19.mem (s19.arrEnv 2) i.1 = (emb i).1 := fun i ↦ by
    rw [hs19A.2.2.1, hs19Pres11 _ i.1 (hs11Ne1112 6 (by decide)).1 (hs11Ne1112 6 (by decide)).2
      (hs11Alloc 6 (by decide)).2]
    exact hs11Orig i
  have hs19Data : ∀ i : Fin k, ∀ t < H.degree i,
      s19.mem (s19.arrEnv 1) (s11.mem (s11.arrEnv 9) i.1 + t) =
        s11.mem (s11.arrEnv 7) (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb i).1 + t)) :=
    fun i t ht ↦ by
      have hi' : i.1 < (WExpr.reg 3).eval w s11.mem s11.arrEnv s11.env := by
        rw [WExpr.eval_reg, hs11E3]; exact i.isLt
      have hStep := hOffStep i
      have hW := hWr i.1 hi' (s11.arrEnv 11) (s11.mem (s11.arrEnv 9) i.1 + t)
        (Or.inl ⟨rfl, by omega, by omega⟩)
      rw [hs19A.2.1]; exact hW.trans ((hPost i.1 hi' i.isLt).1 t ht)
  have hs19PalData : ∀ i : Fin k, ∀ t < H.degree i + 1,
      (s19.mem (s19.arrEnv 4) (s11.mem (s11.arrEnv 10) i.1 + t) < G.degree (emb i) + 1 ∧
        ∀ u ∈ U, G.Adj (emb i) u →
          s19.mem (s19.arrEnv 4) (s11.mem (s11.arrEnv 10) i.1 + t) ≠ s.mem (s.arrEnv 5) u.1) ∧
      (∀ t₂, t < t₂ → t₂ < H.degree i + 1 →
        s19.mem (s19.arrEnv 4) (s11.mem (s11.arrEnv 10) i.1 + t) <
          s19.mem (s19.arrEnv 4) (s11.mem (s11.arrEnv 10) i.1 + t₂)) := fun i t ht ↦ by
    have hi' : i.1 < (WExpr.reg 3).eval w s11.mem s11.arrEnv s11.env := by
      rw [WExpr.eval_reg, hs11E3]; exact i.isLt
    have hStep := hOffStep i
    have hPS : s11.mem (s11.arrEnv 10) (i.1 + 1) =
        s11.mem (s11.arrEnv 10) i.1 + (H.degree i + 1) := by
      rw [hs11PalOff (i.1 + 1) i.isLt, hs11PalOff i.1 (le_of_lt i.isLt), hStep]; omega
    have hW1 := hWr i.1 hi' (s11.arrEnv 12) (s11.mem (s11.arrEnv 10) i.1 + t)
      (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
    have hMem19 : s19.mem = mem12 := rfl
    rw [hs19A.2.2.2.2, hMem19]
    refine ⟨by rw [hW1]; exact (hPost i.1 hi' i.isLt).2.1 t ht, fun t₂ h12 h2 ↦ by
      have hW2 := hWr i.1 hi' (s11.arrEnv 12) (s11.mem (s11.arrEnv 10) i.1 + t₂)
        (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
      rw [hW1, hW2]; exact (hPost i.1 hi' i.isLt).2.2 t t₂ h12 h2⟩
  have hCSRH : CSRGraph H w s19.mem (s19.arrEnv 0) (s19.arrEnv 1) :=
    { off_zero := by rw [hs19Off 0 (Nat.zero_le k), hs11Off 0 (Nat.zero_le k)]; simp
      off_succ := fun i ↦ by
        rw [hs19Off (i.1 + 1) i.isLt, hs19Off i.1 (le_of_lt i.isLt)]; exact hOffStep i
      total_lt := by rw [hs19Off k (le_refl k), hOffEnd]; omega
      n_lt := by omega
      adj_mem := fun i p hp1 hp2 ↦ by
        rw [hs19Off i.1 (le_of_lt i.isLt)] at hp1
        rw [hs19Off (i.1 + 1) i.isLt, hOffStep i] at hp2
        set t := p - s11.mem (s11.arrEnv 9) i.1
        have hpEq : p = s11.mem (s11.arrEnv 9) i.1 + t := by omega
        have htd : t < H.degree i := by omega
        rw [hpEq, hs19Data i t htd]
        have hiW : emb i ∈ W_act := (hCut.list_mem (emb i)).mpr ⟨lo + i.1, by omega, by omega, rfl⟩
        have hdb := hCut.del_bounds (emb i)
        have hInt := (hCut.internal_mem (emb i) hiW (s.mem (s.arrEnv 2) (emb i).1 + t)
          (by omega) (by have := hDegEq i; omega)).mp ⟨by omega, by have := hDegEq i; omega⟩
        rcases (hCut.list_mem ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb i).1 + t),
            hInt.1⟩).mp hInt.2 with ⟨idx, h1, h2, hEq⟩
        have hPosV : s11.mem (s11.arrEnv 7)
            (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb i).1 + t)) = idx - lo := by
          have hP := hs11Pos ⟨idx - lo, by omega⟩
          dsimp only at hP; rw [show lo + (idx - lo) = idx by omega, hEq] at hP; exact hP
        refine ⟨by rw [hPosV]; omega, ?_⟩
        change G.Adj (emb i) ⟨s.mem (s.arrEnv 4) (lo + _), _⟩
        have hTarget : (⟨s.mem (s.arrEnv 4) (lo +
            s11.mem (s11.arrEnv 7) (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb i).1 + t))),
            hCut.list_lt _ (by omega) (by rw [hPosV]; omega)⟩ : Fin n) =
            ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb i).1 + t), hInt.1⟩ :=
          Fin.ext (show s.mem (s.arrEnv 4) (lo + _) = _ by
            rw [hPosV, show lo + (idx - lo) = idx by omega]; exact hEq)
        rw [hTarget]
        exact (hCut.csr.adj_mem (emb i) _ (by omega) (by have := hDegEq i; omega)).2
      adj_nodup := fun i p₁ p₂ a₁ b₁ a₂ b₂ hEqD ↦ by
        rw [hs19Off i.1 (le_of_lt i.isLt)] at a₁ a₂
        rw [hs19Off (i.1 + 1) i.isLt, hOffStep i] at b₁ b₂
        set t₁ := p₁ - s11.mem (s11.arrEnv 9) i.1
        set t₂ := p₂ - s11.mem (s11.arrEnv 9) i.1
        have hp1 : p₁ = s11.mem (s11.arrEnv 9) i.1 + t₁ := by omega
        have hp2 : p₂ = s11.mem (s11.arrEnv 9) i.1 + t₂ := by omega
        rw [hp1, hp2, hs19Data i t₁ (by omega), hs19Data i t₂ (by omega)] at hEqD
        have hiW : emb i ∈ W_act := (hCut.list_mem (emb i)).mpr ⟨lo + i.1, by omega, by omega, rfl⟩
        have hdb := hCut.del_bounds (emb i)
        have hDeg := hDegEq i
        have hI1 := (hCut.internal_mem (emb i) hiW (s.mem (s.arrEnv 2) (emb i).1 + t₁)
          (by omega) (by omega)).mp ⟨by omega, by omega⟩
        have hI2 := (hCut.internal_mem (emb i) hiW (s.mem (s.arrEnv 2) (emb i).1 + t₂)
          (by omega) (by omega)).mp ⟨by omega, by omega⟩
        rcases (hCut.list_mem ⟨_, hI1.1⟩).mp hI1.2 with ⟨idx₁, h1a, h1b, h1e⟩
        rcases (hCut.list_mem ⟨_, hI2.1⟩).mp hI2.2 with ⟨idx₂, h2a, h2b, h2e⟩
        have hP1 : s11.mem (s11.arrEnv 7)
            (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb i).1 + t₁)) = idx₁ - lo := by
          have hP := hs11Pos ⟨idx₁ - lo, by omega⟩
          dsimp only at hP; rw [show lo + (idx₁ - lo) = idx₁ by omega, h1e] at hP; exact hP
        have hP2 : s11.mem (s11.arrEnv 7)
            (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb i).1 + t₂)) = idx₂ - lo := by
          have hP := hs11Pos ⟨idx₂ - lo, by omega⟩
          dsimp only at hP; rw [show lo + (idx₂ - lo) = idx₂ by omega, h2e] at hP; exact hP
        have hIdxEq : idx₁ = idx₂ := by omega
        have hAdjEq : s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb i).1 + t₁) =
            s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb i).1 + t₂) := by
          dsimp only at h1e h2e; rw [← h1e, ← h2e, hIdxEq]
        have := hCut.csr.adj_nodup (emb i) _ _ (by omega) (by omega) (by omega) (by omega) hAdjEq
        omega }
  have hPalH : SortedPalette H w (2 ^ w) s19.mem (s19.arrEnv 3) (s19.arrEnv 4) :=
    { off_zero := by
        rw [hs19PalOff 0 (Nat.zero_le k), hs11PalOff 0 (Nat.zero_le k), hs11Off 0 (Nat.zero_le k)]
        simp
      off_succ := fun i ↦ by
        rw [hs19PalOff (i.1 + 1) i.isLt, hs19PalOff i.1 (le_of_lt i.isLt),
          hs11PalOff (i.1 + 1) i.isLt, hs11PalOff i.1 (le_of_lt i.isLt), hOffStep i]
        omega
      total_lt := by rw [hs19PalOff k (le_refl k), hs11PalOff k (le_refl k), hOffEnd]; omega
      color_lt := fun i p hp1 hp2 ↦ by
        rw [hs19PalOff i.1 (le_of_lt i.isLt)] at hp1
        rw [hs19PalOff (i.1 + 1) i.isLt, hs11PalOff (i.1 + 1) i.isLt, hOffStep i] at hp2
        have hPi := hs11PalOff i.1 (le_of_lt i.isLt)
        set t := p - s11.mem (s11.arrEnv 10) i.1
        have hpEq : p = s11.mem (s11.arrEnv 10) i.1 + t := by omega
        have h1 := (hs19PalData i t (by omega)).1.1
        have h2 := G.degree_lt_card_verts (emb i); simp only [Fintype.card_fin] at h2
        rw [hpEq]; omega
      strict_inc := fun i p₁ p₂ hp1 hp12 hp2 ↦ by
        rw [hs19PalOff i.1 (le_of_lt i.isLt)] at hp1
        rw [hs19PalOff (i.1 + 1) i.isLt, hs11PalOff (i.1 + 1) i.isLt, hOffStep i] at hp2
        have hPi := hs11PalOff i.1 (le_of_lt i.isLt)
        set t₁ := p₁ - s11.mem (s11.arrEnv 10) i.1
        set t₂ := p₂ - s11.mem (s11.arrEnv 10) i.1
        have hEq1 : p₁ = s11.mem (s11.arrEnv 10) i.1 + t₁ := by omega
        have hEq2 : p₂ = s11.mem (s11.arrEnv 10) i.1 + t₂ := by omega
        rw [hEq1, hEq2]
        exact (hs19PalData i t₁ (by omega)).2 t₂ (by omega) (by omega) }
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .commonCRCW w coloringExtendActFillProg s11 s19 _ _ R T :=
    ⟨_, _, Eval.seq hEp (Eval.seq hE13 (Eval.seq hE14 (Eval.seq hE15
      (Eval.seq hE16 (Eval.seq hE17 (Eval.seq hE18 hE19))))))⟩
  refine ⟨s19, _, _, Rall, Tall, hAll, hs11Sc, by change s.nextArr ≤ s11.nextArr + 1; omega,
    by simp [s19, s18], by simp [s19],
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [hs19A.1]; exact (hs11Alloc 9 (by decide)).1
      · rw [hs19A.2.1]; exact (hs11Alloc 11 (by decide)).1
      · rw [hs19A.2.2.1]; exact (hs11Alloc 6 (by decide)).1
      · rw [hs19A.2.2.2.1]; exact (hs11Alloc 10 (by decide)).1
      · rw [hs19A.2.2.2.2]; exact (hs11Alloc 12 (by decide)).1,
    hs19Pres0, ⟨hCSRH, hPalH⟩, hs19Orig,
    fun i p hp1 hp2 ↦ by
      rw [hs19PalOff i.1 (le_of_lt i.isLt)] at hp1
      rw [hs19PalOff (i.1 + 1) i.isLt, hs11PalOff (i.1 + 1) i.isLt, hOffStep i] at hp2
      have hPi := hs11PalOff i.1 (le_of_lt i.isLt)
      set t := p - s11.mem (s11.arrEnv 10) i.1
      have hpEq : p = s11.mem (s11.arrEnv 10) i.1 + t := by omega
      rw [hpEq]; exact (hs19PalData i t (by omega)).1,
    ?_, ?_⟩
  · have hSumEq : ∑ i ∈ Finset.range k, Wb i = 1000 * ∑ v ∈ W_act, (1 + G.degree v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij
        (fun i hi ↦ emb ⟨i, Finset.mem_range.mp hi⟩) ?_ ?_ ?_ ?_
      · intro i hi
        have hik := Finset.mem_range.mp hi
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
      · intro i hi
        have hik := Finset.mem_range.mp hi
        simp only [Wb, hik, ↓reduceDIte]
    rw [show (WExpr.reg 3).eval w s11.mem s11.arrEnv s11.env = k from hs11E3, hSumEq] at hWp
    simp at hWp ⊢
    omega
  · have hSup : (Finset.range ((WExpr.reg 3).eval w s11.mem s11.arrEnv s11.env)).sup Db ≤
        280 * (Nat.clog 2 (n + 2) + 1) + 50 := Finset.sup_le fun _ _ ↦ le_refl _
    simp only [WExpr.cost_reg] at hDp ⊢
    omega

/-- Exact COMMON CRCW specification of `coloringExtendActProg`, matching
`ExtendableGraphProblem.extendAct_spec`. -/
theorem eval_coloringExtendActProg {w n lo hi : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U W_act : Finset (Fin n)) {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 64 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (_he0 : s.env 0 = n) (he1 : s.env 1 = lo) (he2 : s.env 2 = hi)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCut : OrderedCutAccess G w U W_act s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      (s.arrEnv 3) (s.arrEnv 4) lo hi)
    (hSolU : ColoringSolValid G U s.mem (s.arrEnv 5))
    (hSolFit : ∀ v < n, s.mem (s.arrEnv 5) v < 2 ^ w) :
    ∃ s' W D R T, ∃ (n' : ℕ) (H : SimpleGraph (Fin n')) (_ : DecidableRel H.Adj),
      Eval .commonCRCW w coloringExtendActProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr ≤ s'.nextArr ∧
      s'.env 0 = n' ∧ s'.env 1 = H.edgeFinset.card ∧
      n' ≤ W_act.card ∧ H.edgeFinset.card ≤ inducedEdgeCount G W_act ∧
      (∀ r ∈ [0, 1, 2, 3, 4], AllocUnder s.scope s.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      ColoringIsInstance w H s'.mem (s'.arrEnv 0) (s'.arrEnv 1) (s'.arrEnv 3) (s'.arrEnv 4) ∧
      (∀ i < n', s'.mem (s'.arrEnv 2) i < n) ∧
      (∀ i₁ < n', ∀ i₂ < n', s'.mem (s'.arrEnv 2) i₁ = s'.mem (s'.arrEnv 2) i₂ → i₁ = i₂) ∧
      (∀ (memSub : Mem) (subSol : ArrId),
        (∀ r ∈ [0, 1, 2, 3, 4], ∀ j, memSub (s'.arrEnv r) j = s'.mem (s'.arrEnv r) j) →
        (∀ j, memSub (s.arrEnv 5) j = s'.mem (s.arrEnv 5) j) →
        ColoringInstSolValid w H memSub (s'.arrEnv 0) (s'.arrEnv 1) (s'.arrEnv 3) (s'.arrEnv 4)
          subSol →
        ∀ (memComb : Mem),
          (∀ i < n', memComb (s.arrEnv 5) (s'.mem (s'.arrEnv 2) i) = memSub subSol i) →
          (∀ v < n, (∀ i < n', s'.mem (s'.arrEnv 2) i ≠ v) →
            memComb (s.arrEnv 5) v = s'.mem (s.arrEnv 5) v) →
          ColoringSolValid G (U ∪ W_act) memComb (s.arrEnv 5)) ∧
      W ≤ 1600 * (∑ v ∈ W_act, (1 + G.degree v) + 1) ∧
      D ≤ 600 * Nat.clog 2 (n + 2) + 600 + 1 := by
  have hSl := hCut.slice_le
  set k := hi - lo
  let emb : Fin k → Fin n := fun q ↦
    ⟨s.mem (s.arrEnv 4) (lo + q.1), hCut.list_lt (lo + q.1) (by omega) (by have := q.isLt; omega)⟩
  let H := G.comap emb
  have hCardEdges := orderedCutAccess_emb_edges_eq hCut
  rcases eval_coloringExtendActSetup1Prog hw hBound he1 he2 hFresh hCut with
    ⟨s6, W1, D1, _, _, hE1, hs6Sc, hs6Nx, hs6E3, hs6E4, hs6A05, hs6A69, hs6Pres0, hs6Orig,
      hs6Pos, hs6IntDeg, hs6Off, hW1, hD1⟩
  rcases eval_coloringExtendActSetup2Prog hBound hFresh hCut hs6Sc hs6Nx hs6E3 hs6E4 hs6A05
      hs6A69 hs6Pres0 hs6Off with
    ⟨s11, W2, D2, _, _, hE2, hs11Sc, hs11Nx, hs11E3, hs11E5, hs11A05, hs11A69, hs11Alloc,
      hs11Ne11_12, hs11Ne1112, hs11Pres6, hs11Pres0, hs11PalOff, hW2, hD2⟩
  have hs11Orig : ∀ i : Fin k, s11.mem (s11.arrEnv 6) i.1 = s.mem (s.arrEnv 4) (lo + i.1) :=
    fun i ↦ by
      rw [hs11A69 6 (by decide), hs11Pres6 _ i.1 (hs6A69 6 (by decide)).2]; exact hs6Orig i
  have hs11Pos : ∀ i : Fin k, s11.mem (s11.arrEnv 7) (s.mem (s.arrEnv 4) (lo + i.1)) = i.1 :=
    fun i ↦ by
      rw [hs11A69 7 (by decide), hs11Pres6 _ _ (hs6A69 7 (by decide)).2]; exact hs6Pos i
  have hs11IntDeg : ∀ i : Fin k, s11.mem (s11.arrEnv 8) i.1 = H.degree i := fun i ↦ by
    rw [hs11A69 8 (by decide), hs11Pres6 _ i.1 (hs6A69 8 (by decide)).2]; exact hs6IntDeg i
  have hs11Off : ∀ i ≤ k, s11.mem (s11.arrEnv 9) i =
      ∑ q ∈ Finset.range i, if hq : q < k then H.degree ⟨q, hq⟩ else 0 := fun i hi' ↦ by
    rw [hs11A69 9 (by decide), hs11Pres6 _ i (hs6A69 9 (by decide)).2]; exact hs6Off i hi'
  have hs11PalOff' : ∀ i ≤ k, s11.mem (s11.arrEnv 10) i = s11.mem (s11.arrEnv 9) i + i :=
    fun i hi' ↦ by
      rw [hs11PalOff i hi', hs11A69 9 (by decide), hs11Pres6 _ i (hs6A69 9 (by decide)).2]
  rcases eval_coloringExtendActFillProg hw hBound hFresh hCut hSolFit hs11Sc hs11Nx hs11E3 hs11E5
      hs11A05 hs11Alloc hs11Ne11_12 hs11Ne1112 hs11Pres0 hs11Orig hs11Pos hs11IntDeg hs11Off
      hs11PalOff' with
    ⟨s', W3, D3, _, _, hE3, hs'Sc, hs'Nx, hs'E0, hs'E1, hs'Alloc, hs'Pres0, hInst, hs'Orig,
      hs'PalSpec, hW3, hD3⟩
  have hSumGe : k + 2 * H.edgeFinset.card ≤ ∑ v ∈ W_act, (1 + G.degree v) := by
    have hK : k = ∑ _v ∈ W_act, (1 : ℕ) := by dsimp only [k]; rw [hCardEdges.1]; simp
    have h2m : 2 * H.edgeFinset.card ≤ ∑ v ∈ W_act, G.degree v := by
      rw [hCardEdges.2, two_mul_inducedEdgeCount G W_act]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [inducedDeg_eq_card_filter, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun u hu ↦
        (SimpleGraph.mem_neighborFinset G v u).mpr (Finset.mem_filter.mp hu).2
    rw [Finset.sum_add_distrib]; omega
  refine ⟨s', _, _, _, _, k, H, inferInstance, Eval.seq hE1 (Eval.seq hE2 hE3),
    hs'Sc, hs'Nx, hs'E0, hs'E1, le_of_eq hCardEdges.1, le_of_eq hCardEdges.2, hs'Alloc, hs'Pres0,
    hInst, fun i hi' ↦ by rw [hs'Orig ⟨i, hi'⟩]; exact (emb ⟨i, hi'⟩).isLt,
    fun i₁ h1 i₂ h2 hEq ↦ by
      rw [hs'Orig ⟨i₁, h1⟩, hs'Orig ⟨i₂, h2⟩] at hEq
      have := hCut.list_nodup (lo + i₁) (lo + i₂) (by omega) (by omega) (by omega) (by omega) hEq
      omega,
    fun memSub subSol hSubEq _ hSubSol memComb hCombIn hCombOut ↦ ?_, ?_, ?_⟩
  · have hCombU : ∀ u ∈ U, memComb (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) u.1 := fun u huU ↦ by
      have hNotIn : ∀ i < k, s'.mem (s'.arrEnv 2) i ≠ u.1 := fun i hi' hEq ↦ by
        rw [hs'Orig ⟨i, hi'⟩] at hEq
        have huW : u ∈ W_act := (hCut.list_mem u).mpr ⟨lo + i, by omega, by omega, hEq⟩
        exact Finset.disjoint_left.mp hCut.disj huU huW
      exact (hCombOut u.1 u.isLt hNotIn).trans (hs'Pres0 _ u.1 (hFresh 5 (by decide)))
    have hCombW : ∀ v ∈ W_act, ∃ i : Fin k, emb i = v ∧
        memComb (s.arrEnv 5) v.1 = memSub subSol i.1 := fun v hvW ↦ by
      rcases (hCut.list_mem v).mp hvW with ⟨idx, h1, h2, hEq⟩
      let i : Fin k := ⟨idx - lo, by omega⟩
      have hiEq : emb i = v := Fin.ext (show s.mem (s.arrEnv 4) (lo + (idx - lo)) = v.1 by
        rw [show lo + (idx - lo) = idx by omega]; exact hEq)
      refine ⟨i, hiEq, ?_⟩
      have hOrigI : s'.mem (s'.arrEnv 2) i.1 = v.1 :=
        (hs'Orig i).trans (congrArg Fin.val hiEq)
      rw [← hOrigI]; exact hCombIn i.1 i.isLt
    have hSubProp : ∀ i : Fin k, memSub subSol i.1 < G.degree (emb i) + 1 ∧
        ∀ u ∈ U, G.Adj (emb i) u → memSub subSol i.1 ≠ s.mem (s.arrEnv 5) u.1 := fun i ↦ by
      rcases hSubSol.1 i with ⟨p, hp1, hp2, hEq⟩
      rw [hSubEq 3 (by decide)] at hp1 hp2
      rw [hSubEq 4 (by decide)] at hEq
      rw [hEq]; exact hs'PalSpec i p hp1 hp2
    refine ⟨fun v hv ↦ ?_, fun u hu v hv hadj ↦ ?_⟩
    · rcases Finset.mem_union.mp hv with hvU | hvW
      · rw [hCombU v hvU]; exact hSolU.1 v hvU
      · rcases hCombW v hvW with ⟨i, hiEq, hC⟩
        rw [hC, ← hiEq]; exact (hSubProp i).1
    · rcases Finset.mem_union.mp hu with huU | huW <;>
        rcases Finset.mem_union.mp hv with hvU | hvW
      · rw [hCombU u huU, hCombU v hvU]; exact hSolU.2 u huU v hvU hadj
      · rcases hCombW v hvW with ⟨i, hiEq, hC⟩
        rw [hCombU u huU, hC]
        exact ((hSubProp i).2 u huU (hiEq.symm ▸ hadj.symm)).symm
      · rcases hCombW u huW with ⟨i, hiEq, hC⟩
        rw [hCombU v hvU, hC]
        exact (hSubProp i).2 v hvU (hiEq.symm ▸ hadj)
      · rcases hCombW u huW with ⟨iu, hiu, hCu⟩
        rcases hCombW v hvW with ⟨iv, hiv, hCv⟩
        rw [hCu, hCv]
        exact hSubSol.2 iu iv (by change G.Adj (emb iu) (emb iv); rw [hiu, hiv]; exact hadj)
  · have hW1' : W1 ≤ 450 * (k + 1) := hW1
    have hW2' : W2 ≤ 40 * (k + 2 * H.edgeFinset.card + 1) := hW2
    omega
  · omega

end Papers.arxiv_2608_08296
