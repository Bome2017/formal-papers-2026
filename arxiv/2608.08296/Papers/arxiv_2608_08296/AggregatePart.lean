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

public import Papers.arxiv_2608_08296.AggregateVertex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2608_08296.ColeLayout

/-!
# Aggregate Sparsification Per-Part CREW Bisection (`aggBisectPartProg`)

This module implements and verifies `aggBisectPartProg`, which bisects a single active part `p`
via `twoGraphSparsificationSubgraphProg`, writes `sideArr[v]`, and partitions every `v ∈ A_p`'s
internal adjacency slice in parallel via `aggSplitVertexAdjProg` with strict per-part CREW
isolation.

## Main definitions

- `aggBisectPartProg`: per-part CREW bisection and ordered adjacency-partition subroutine.

## Main results

- `eval_aggBisectPartProg`: proves `5 m_p / 12` edge balance, exact adjacency ordering update,
  strict per-part CREW read/write disjointness, `O(m_p + 1)` work, and `O(log n * log m)` depth.
-/

public section

namespace Papers.arxiv_2608_08296

private theorem allocUnder_ne_child {sc : List ℕ} {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) {a : ArrId}
    (h1 : AllocUnder (i₁ :: sc) 0 a) (h2 : AllocUnder (i₂ :: sc) 0 a) : False := by
  rcases allocUnder_iff.mp h1 with ⟨pre₁, k₁, _, hEq1⟩
  rcases allocUnder_iff.mp h2 with ⟨pre₂, k₂, _, hEq2⟩
  have hEq : (pre₁ ++ [k₁, i₁]) ++ sc = (pre₂ ++ [k₂, i₂]) ++ sc := by
    simpa [List.append_assoc] using hEq1.symm.trans hEq2
  have hPre := List.append_cancel_right hEq
  have hLast : i₁ = i₂ := by
    have hl := congrArg List.getLast? hPre
    simpa using hl
  exact hne hLast

/-! ### Per-Part CREW Bisection and Adjacency Update (`aggBisectPartProg`) -/

/-- Per-part CREW bisection subroutine executed inside `parFor 13 (.reg 2) aggBisectPartProg` at
level `j`. Reads `actStart = actOff[p]` and `len_p = actOff[p+1] - actStart`; if `len_p > 0`, calls
`twoGraphSparsificationSubgraphProg` on `G[A_p]`, writes `sideArr[v]` for `v ∈ A_p`, and partitions
every `v ∈ A_p`'s internal adjacency slice in parallel via `aggSplitVertexAdjProg`.
Arrays: `arr 0 = actData`, `arr 1 = adjData`, `arr 2 = leftDel`, `arr 3 = rightDel`,
`arr 4 = pairOf`, `arr 5 = inSigma`, `arr 6 = sideArr`, `arr 7 = actOff`. -/
def aggBisectPartProg : PRAMProg :=
  .seq (.setReg 0 (.load 7 (.reg 13))) <|
  .seq (.setReg 1 (.sub (.load 7 (.add (.reg 13) (.const 1))) (.reg 0))) <|
  .ifNz (.reg 1)
    (.seq (.call [.reg 1, .reg 0] [0, 1, 2, 3, 4, 5] [] [8] twoGraphSparsificationSubgraphProg) <|
     .seq (.parWrite 15 (.reg 1) (.const 1) 6
        (.load 0 (.add (.reg 0) (.reg 15))) (.load 8 (.reg 15))) <|
     .parFor 12 (.reg 1)
        (.seq (.setReg 14 (.load 0 (.add (.reg 0) (.reg 12)))) aggSplitVertexAdjProg))
    .skip

/-- Full specification of `aggBisectPartProg` on part `p` of a `LevelPartitionInv`:
computes a `5 m_p / 12` edge-balanced split `side_p : Fin n → Bool` of `A_p`, stores `sideArr[v]`,
stably partitions every `v ∈ A_p`'s internal adjacency slice and updates `leftDel[v]`/`rightDel[v]`,
while touching ONLY part `p`'s vertices and internal adjacency slots (pure CREW isolation). -/
theorem eval_aggBisectPartProg {w n P : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {partOf : Fin n → Fin P} {p : Fin P} {s : PRAMState}
    (hw : 4 ≤ w) (he13 : s.env 13 = p.1)
    (hBound : 32 * (n + 2 * G.edgeFinset.card + P + 2) < 2 ^ w)
    (hDisj : ∀ a ∈ [1, 2, 3, 4, 5, 6], ∀ b ∈ [0, 1, 2, 3, 4, 5, 6, 7], a ≠ b →
      s.arrEnv a ≠ s.arrEnv b)
    (hFresh : ∀ reg ≤ 7, ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hInv : LevelPartitionInv G w s.mem (s.arrEnv 10) (s.arrEnv 1) (s.arrEnv 2) (s.arrEnv 3)
      (s.arrEnv 7) (s.arrEnv 0) P partOf) :
    let Ap := activeSet s.mem (s.arrEnv 2) (s.arrEnv 3) partOf p
    let mp := inducedEdgeCount G Ap
    ∃ s' W D R T, ∃ sideP : Fin n → Bool, ∃ midOf : Fin n → ℕ,
      Eval .crew w aggBisectPartProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr ≤ s'.nextArr ∧
      (∀ v ∈ Ap, s'.mem (s.arrEnv 6) v.1 = (sideP v).toNat) ∧
      12 * inducedEdgeCount G (Ap.filter (fun v ↦ sideP v = false)) ≤ 5 * mp ∧
      12 * inducedEdgeCount G (Ap.filter (fun v ↦ sideP v = true)) ≤ 5 * mp ∧
      (∀ v ∈ Ap,
        let ld := s.mem (s.arrEnv 2) v.1
        let rd := s.mem (s.arrEnv 3) v.1
        ld ≤ midOf v ∧ midOf v ≤ rd ∧
        (∀ j, ld ≤ j → j < midOf v →
          ∃ j', ld ≤ j' ∧ j' < rd ∧
            s'.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j' ∧
            ∃ hu : s'.mem (s.arrEnv 1) j < n, sideP ⟨s'.mem (s.arrEnv 1) j, hu⟩ = false) ∧
        (∀ j, midOf v ≤ j → j < rd →
          ∃ j', ld ≤ j' ∧ j' < rd ∧
            s'.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j' ∧
            ∃ hu : s'.mem (s.arrEnv 1) j < n, sideP ⟨s'.mem (s.arrEnv 1) j, hu⟩ = true) ∧
        (∀ j', ld ≤ j' → j' < rd →
          ∃ j, ld ≤ j ∧ j < rd ∧ s'.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j') ∧
        (∀ j₁ j₂, ld ≤ j₁ → j₁ < rd → ld ≤ j₂ → j₂ < rd →
          s'.mem (s.arrEnv 1) j₁ = s'.mem (s.arrEnv 1) j₂ → j₁ = j₂) ∧
        (sideP v = false → s'.mem (s.arrEnv 2) v.1 = ld ∧ s'.mem (s.arrEnv 3) v.1 = midOf v) ∧
        (sideP v = true → s'.mem (s.arrEnv 2) v.1 = midOf v ∧ s'.mem (s.arrEnv 3) v.1 = rd)) ∧
      (∀ q, T q →
        (q.1 = s.arrEnv 1 ∧ ∃ v ∈ Ap, s.mem (s.arrEnv 2) v.1 ≤ q.2 ∧ q.2 < s.mem (s.arrEnv 3) v.1) ∨
        (q.1 = s.arrEnv 2 ∧ ∃ v ∈ Ap, q.2 = v.1) ∨
        (q.1 = s.arrEnv 3 ∧ ∃ v ∈ Ap, q.2 = v.1) ∨
        (q.1 = s.arrEnv 4 ∧ ∃ v ∈ Ap, q.2 = v.1) ∨
        (q.1 = s.arrEnv 5 ∧ ∃ v ∈ Ap, q.2 = v.1) ∨
        (q.1 = s.arrEnv 6 ∧ ∃ v ∈ Ap, q.2 = v.1) ∨
        AllocUnder s.scope s.nextArr q.1) ∧
      (∀ q, R q →
        (q.1 = s.arrEnv 0 ∧ s.mem (s.arrEnv 7) p.1 ≤ q.2 ∧ q.2 < s.mem (s.arrEnv 7) (p.1 + 1)) ∨
        (q.1 = s.arrEnv 1 ∧ ∃ v ∈ Ap, s.mem (s.arrEnv 2) v.1 ≤ q.2 ∧ q.2 < s.mem (s.arrEnv 3) v.1) ∨
        (q.1 = s.arrEnv 2 ∧ ∃ v ∈ Ap, q.2 = v.1) ∨
        (q.1 = s.arrEnv 3 ∧ ∃ v ∈ Ap, q.2 = v.1) ∨
        (q.1 = s.arrEnv 4 ∧ ∃ v ∈ Ap, q.2 = v.1) ∨
        (q.1 = s.arrEnv 5 ∧ ∃ v ∈ Ap, q.2 = v.1) ∨
        (q.1 = s.arrEnv 6 ∧ ∃ v ∈ Ap, q.2 = v.1) ∨
        (q.1 = s.arrEnv 7 ∧ (q.2 = p.1 ∨ q.2 = p.1 + 1)) ∨
        AllocUnder s.scope s.nextArr q.1) ∧
      W ≤ 1150000 * (mp + 1) ∧
      D ≤ 14000 * (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * G.edgeFinset.card + 1) + 1) := by
  intro Ap mp
  set m := G.edgeFinset.card
  set actStart := s.mem (s.arrEnv 7) p.1
  set actEnd := s.mem (s.arrEnv 7) (p.1 + 1)
  set lenP := actEnd - actStart
  have hMono := hInv.act_off_mono p.1 p.isLt
  have hEndLe : actEnd ≤ n :=
    le_trans (hInv.act_off_mono_le (by omega) (le_refl P)) hInv.act_off_end
  have hStartLe : actStart ≤ n := le_trans hMono hEndLe
  have hSlice := hInv.partSlice p
  have hLenLe2m : lenP ≤ 2 * mp := hInv.act_card_le_two_mul_edges p
  have hMpLeM : mp ≤ m := by
    have h1 := sum_inducedEdgeCount_partSet_le G partOf
    have h2 : inducedEdgeCount G (partSet partOf p) ≤
        ∑ q : Fin P, inducedEdgeCount G (partSet partOf q) :=
      Finset.single_le_sum (f := fun q ↦ inducedEdgeCount G (partSet partOf q))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
    rw [hInv.inducedEdgeCount_eq_active p] at h2
    exact le_trans h2 h1
  -- Steps 1 & 2: load `actStart` into `reg 0` and `lenP` into `reg 1`
  let s1 := s.setReg 0 actStart
  have hE1 : Eval .crew w (.setReg 0 (.load 7 (.reg 13))) s s1 2 2
      (fun q ↦ q = (s.arrEnv 7, p.1)) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [he13]; have := p.isLt; omega))
        (by simpa [he13] using (show actStart < 2 ^ w by omega)))
      (by simp [he13, actStart])
      (by funext q; simp [he13])
  let s2 := s1.setReg 1 lenP
  have hE2 : Eval .crew w (.setReg 1 (.sub (.load 7 (.add (.reg 13) (.const 1))) (.reg 0)))
      s1 s2 6 6 (fun q ↦ q = (s.arrEnv 7, p.1 + 1)) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_sub
        (WExpr.fits_load
          (WExpr.fits_add
            (WExpr.fits_reg (by simp [s1, he13]; have := p.isLt; omega))
            (WExpr.fits_const (by omega))
            (by simp [s1, he13]; have := p.isLt; omega))
          (by
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, s1,
                PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv,
                Function.update_of_ne (by decide : (13 : ℕ) ≠ 0), he13]
            exact show actEnd < 2 ^ w by omega))
        (WExpr.fits_reg (by simp [s1]; omega)))
      (by simp [s1, he13, lenP, actEnd, actStart])
      (by funext q; simp [s1, he13])
  have hs2_e0 : s2.env 0 = actStart := by simp [s2, s1]
  have hs2_e1 : s2.env 1 = lenP := by simp [s2]
  have hDPos : 1 ≤ (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  by_cases hLen0 : lenP = 0
  · have hApEmpty : Ap = ∅ := Finset.card_eq_zero.mp (by rw [hSlice.card_eq]; exact hLen0)
    have hSkip := Eval.ifNz_false (mode := .crew) (w := w)
      (pThen := .seq (.call [.reg 1, .reg 0] [0, 1, 2, 3, 4, 5] [] [8]
          twoGraphSparsificationSubgraphProg) <|
        .seq (.parWrite 15 (.reg 1) (.const 1) 6
          (.load 0 (.add (.reg 0) (.reg 15))) (.load 8 (.reg 15))) <|
        .parFor 12 (.reg 1)
          (.seq (.setReg 14 (.load 0 (.add (.reg 0) (.reg 12)))) aggSplitVertexAdjProg))
      (WExpr.fits_reg (by rw [hs2_e1]; omega)) (by rw [WExpr.eval_reg, hs2_e1]; exact hLen0)
      (Eval.skip (mode := .crew) (w := w) (s := s2))
    refine ⟨s2, _, _, _, _, fun _ ↦ false, fun _ ↦ 0,
      Eval.seq hE1 (Eval.seq hE2 hSkip), rfl, le_refl _,
      fun v hv ↦ by rw [hApEmpty] at hv; exact False.elim (Finset.notMem_empty v hv),
      by
        have h0 : inducedEdgeCount G ∅ = 0 := by
          have := two_mul_inducedEdgeCount G ∅; simp at this; omega
        rw [hApEmpty, Finset.filter_empty, h0]; simp,
      by
        have h0 : inducedEdgeCount G ∅ = 0 := by
          have := two_mul_inducedEdgeCount G ∅; simp at this; omega
        rw [hApEmpty, Finset.filter_empty, h0]; simp,
      fun v hv ↦ by rw [hApEmpty] at hv; exact False.elim (Finset.notMem_empty v hv),
      fun q hq ↦ by rcases hq with h | h | h <;> exact False.elim h,
      fun q hq ↦ by
        rcases hq with h1 | h2 | (h3 | h4)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨congrArg Prod.fst h1, Or.inl (congrArg Prod.snd h1)⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨congrArg Prod.fst h2, Or.inr (congrArg Prod.snd h2)⟩)))))))
        · exact False.elim h3
        · exact False.elim h4,
      by simp; omega,
      by simp only [WExpr.cost_reg]; rw [Nat.mul_assoc]; omega⟩
  · -- Active branch: `lenP > 0`
    -- Step 3: call `twoGraphSparsificationSubgraphProg` on `(lenP, actStart, arr 0..5)` → `arr 8`
    let sc3 : PRAMState :=
      { mem := s2.mem
        env := fun i ↦
          ([WExpr.reg 1, WExpr.reg 0].map (WExpr.eval w s2.mem s2.arrEnv s2.env)).getD i 0
        arrEnv := fun i ↦ s2.arrEnv ([0, 1, 2, 3, 4, 5].getD i 0)
        scope := s2.nextArr :: s2.scope
        nextArr := 0 }
    have hsc3_0 : sc3.env 0 = lenP := hs2_e1
    have hsc3_1 : sc3.env 1 = actStart := hs2_e0
    have hsc3_a : ∀ reg ≤ 5, sc3.arrEnv reg = s.arrEnv reg := fun reg hreg ↦ by
      interval_cases reg <;> rfl
    rcases eval_twoGraphSparsificationSubgraphProg (w := w) (n := n) (n' := lenP)
        (actStart := actStart) (G := G) (A := Ap) (s := sc3) (sc := sc3.scope) (baseNext := 0)
        hw (by omega) rfl (le_refl _) hsc3_0 hsc3_1
        (by
          rw [hsc3_a 4 (by omega), hsc3_a 5 (by omega)]
          exact hDisj 4 (by decide) 5 (by decide) (by omega))
        (fun reg hreg ↦ by
          rw [hsc3_a 4 (by omega), hsc3_a 5 (by omega)]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
          rcases hreg with rfl | rfl | rfl | rfl <;>
            rw [hsc3_a _ (by omega)] <;>
            exact ⟨(hDisj 4 (by decide) _ (by decide) (by omega)).symm,
              (hDisj 5 (by decide) _ (by decide) (by omega)).symm⟩)
        (fun reg hreg hA ↦ by
          have hAu := AllocUnder.of_child hA
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
          rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;>
            rw [hsc3_a _ (by omega)] at hAu <;>
            exact hFresh _ (by omega) hAu)
        hSlice with
      ⟨sb3, W3, D3, R3, T3, hEb3, _, _, hsb3A0, hsb3_pres, hsb3_pres45, hsb3_01, hsb3_bal,
        hTb3, hRb3, hW3, hD3⟩
    have hCall3 : Eval .crew w
        (.call [.reg 1, .reg 0] [0, 1, 2, 3, 4, 5] [] [8] twoGraphSparsificationSubgraphProg)
        s2 _ _ _ _ _ :=
      Eval.call (fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact WExpr.fits_reg (by rw [hs2_e1]; omega)
        · exact WExpr.fits_reg (by rw [hs2_e0]; omega)) hEb3
    set s3 : PRAMState :=
      { s2 with
        mem := sb3.mem
        env := writeRegs s2.env [] ((List.range 0).map sb3.env)
        arrEnv := writeRegs s2.arrEnv [8] ((List.range 1).map sb3.arrEnv)
        nextArr := s2.nextArr + 1 }
    let sideOutArr : ArrId := sb3.arrEnv 0
    have hSideOutAlloc : AllocUnder s.scope s.nextArr sideOutArr := AllocUnder.of_child hsb3A0
    have hs3_a : ∀ reg ≤ 7, s3.arrEnv reg = s.arrEnv reg := fun reg hreg ↦ by
      simp [s3, s2, s1, Function.update_of_ne (by omega : reg ≠ 8)]
    have hs3_a8 : s3.arrEnv 8 = sideOutArr := by simp [s3, sideOutArr]
    have hs3_e0 : s3.env 0 = actStart := hs2_e0
    have hs3_e1 : s3.env 1 = lenP := hs2_e1
    have hs3_mPres : ∀ reg ∈ [0, 1, 2, 3, 6, 7], ∀ j,
        s3.mem (s.arrEnv reg) j = s.mem (s.arrEnv reg) j :=
      fun reg hreg j ↦ hsb3_pres _ j
        (fun hA ↦ hFresh reg (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
          rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;> omega) (AllocUnder.of_child hA))
        (by
          rw [hsc3_a 4 (by omega)]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
          rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact (hDisj 4 (by decide) _ (by decide) (by omega)).symm)
        (by
          rw [hsc3_a 5 (by omega)]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
          rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact (hDisj 5 (by decide) _ (by decide) (by omega)).symm)
    -- Step 4: `parWrite` `sideArr[actData[actStart + i]] := sideOutArr[i]` for `i < lenP`
    let idxE4 : WExpr := .load 0 (.add (.reg 0) (.reg 15))
    rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (countExpr := .reg 1)
        (condExpr := .const 1) (arrReg := 6) (idxExpr := idxE4) (valExpr := .load 8 (.reg 15))
        (s := s3) (WExpr.fits_reg (by rw [hs3_e1]; omega))
        (fun i hi ↦ by
          have hil : i < lenP := by simpa [hs3_e1] using hi
          refine ⟨by omega, WExpr.fits_const (by omega), fun _ ↦ ⟨
            WExpr.fits_load
              (WExpr.fits_add (WExpr.fits_reg (by simp [hs3_e0]; omega))
                (WExpr.fits_reg (by simp; omega)) (by simp [hs3_e0]; omega))
              (by
                simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                    Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 15), hs3_e0,
                    hs3_a 0 (by omega), hs3_mPres 0 (by decide)]
                have hLt := hSlice.act_lt i hil
                change s.mem (s.arrEnv 0) (s.mem (s.arrEnv 7) p.1 + i) < 2 ^ w
                omega),
            WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by
                simp only [WExpr.eval_reg, Function.update_self, hs3_a8]
                have h01 := hsb3_01 i hil
                change sb3.mem (sb3.arrEnv 0) i < 2 ^ w
                omega)⟩⟩)
        (fun i₁ h1 i₂ h2 _ _ hEq ↦ by
          have hi1 : i₁ < lenP := by simpa [hs3_e1] using h1
          have hi2 : i₂ < lenP := by simpa [hs3_e1] using h2
          simp only [idxE4, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
              Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 15), hs3_e0,
              hs3_a 0 (by omega), hs3_mPres 0 (by decide)] at hEq
          exact hSlice.act_inj i₁ hi1 i₂ hi2 hEq) with ⟨mem4, hE4, hw4, ho4⟩
    let s4 : PRAMState := { s3 with mem := mem4 }
    have hs4Nx : s4.nextArr = s.nextArr + 1 := rfl
    have hs4Sc : s4.scope = s.scope := rfl
    have hs4_mPres : ∀ reg ∈ [0, 1, 2, 3], ∀ j, s4.mem (s.arrEnv reg) j = s.mem (s.arrEnv reg) j :=
      fun reg hreg j ↦
        (ho4 _ j (Or.inl (by
          rw [hs3_a 6 (by omega)]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
          rcases hreg with rfl | rfl | rfl | rfl <;>
            exact (hDisj 6 (by decide) _ (by decide) (by omega)).symm))).trans
          (hs3_mPres reg (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg ⊢
            rcases hreg with rfl | rfl | rfl | rfl <;> simp) j)
    let sideP : Fin n → Bool := fun v ↦ decide (mem4 (s.arrEnv 6) v.1 = 1)
    have hs4_side : ∀ (i : ℕ) (hi : i < lenP),
        mem4 (s.arrEnv 6) (s.mem (s.arrEnv 0) (actStart + i)) = sb3.mem sideOutArr i :=
      fun i hi ↦ by
      have hw := hw4 i (by simpa [hs3_e1] using hi) (by simp)
      simpa [idxE4, hs3_e0, hs3_a 0 (by omega), hs3_a 6 (by omega), hs3_a8,
          hs3_mPres 0 (by decide)] using hw
    have hs4_sideA : ∀ v ∈ Ap, mem4 (s.arrEnv 6) v.1 = (sideP v).toNat := fun v hv ↦ by
      rcases (hSlice.act_mem v).mp hv with ⟨i, hi, hvi⟩
      have h1 := hs4_side i hi; rw [hvi] at h1
      have h01 := hsb3_01 i hi
      have hToNat : ∀ b : ℕ, b ≤ 1 → b = (decide (b = 1)).toNat := fun b hb ↦ by
        interval_cases b <;> decide
      exact hToNat _ (h1 ▸ h01)
    have hBalP := hsb3_bal sideP fun i hi ↦ by
      change decide (mem4 (s.arrEnv 6) (sc3.mem (sc3.arrEnv 0) (actStart + i)) = 1) = _
      rw [hsc3_a 0 (by omega)]
      change decide (mem4 (s.arrEnv 6) (s.mem (s.arrEnv 0) (actStart + i)) = 1) = _
      rw [hs4_side i hi]
    -- Step 5: `parFor 12 (.reg 1)` running `aggSplitVertexAdjProg` on every `v_i ∈ Ap`
    let vAt : ℕ → Fin n := fun i ↦ if hi : i < lenP then
      ⟨s.mem (s.arrEnv 0) (actStart + i), hSlice.act_lt i hi⟩ else ⟨0, by
        have := hSlice.act_lt 0 (Nat.pos_of_ne_zero hLen0); omega⟩
    have hvAtVal : ∀ i < lenP, (vAt i).1 = s.mem (s.arrEnv 0) (s.mem (s.arrEnv 7) p.1 + i) :=
      fun i hi ↦ by simp [vAt, hi, actStart]
    have hvAtMem : ∀ i < lenP, vAt i ∈ Ap := fun i hi ↦
      (hSlice.act_mem (vAt i)).mpr ⟨i, hi, (hvAtVal i hi).symm⟩
    let degAt : ℕ → ℕ := fun i ↦ if hi : i < lenP then
      s.mem (s.arrEnv 3) (vAt i).1 - s.mem (s.arrEnv 2) (vAt i).1 else 0
    let Post5 : ℕ → PRAMState → Prop := fun i st ↦
      ∀ (hi : i < lenP),
        let v := vAt i
        let ld := s.mem (s.arrEnv 2) v.1
        let rd := s.mem (s.arrEnv 3) v.1
        ∃ mid, ld ≤ mid ∧ mid ≤ rd ∧
          (∀ j, ld ≤ j → j < mid →
            ∃ j', ld ≤ j' ∧ j' < rd ∧
              st.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j' ∧
              mem4 (s.arrEnv 6) (st.mem (s.arrEnv 1) j) = 0) ∧
          (∀ j, mid ≤ j → j < rd →
            ∃ j', ld ≤ j' ∧ j' < rd ∧
              st.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j' ∧
              mem4 (s.arrEnv 6) (st.mem (s.arrEnv 1) j) = 1) ∧
          (∀ j', ld ≤ j' → j' < rd →
            ∃ j, ld ≤ j ∧ j < rd ∧ st.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j') ∧
          (∀ j₁ j₂, ld ≤ j₁ → j₁ < rd → ld ≤ j₂ → j₂ < rd →
            st.mem (s.arrEnv 1) j₁ = st.mem (s.arrEnv 1) j₂ → j₁ = j₂) ∧
          (mem4 (s.arrEnv 6) v.1 = 0 →
            st.mem (s.arrEnv 2) v.1 = ld ∧ st.mem (s.arrEnv 3) v.1 = mid) ∧
          (mem4 (s.arrEnv 6) v.1 ≠ 0 →
            st.mem (s.arrEnv 2) v.1 = mid ∧ st.mem (s.arrEnv 3) v.1 = rd)
    let Tb5 : ℕ → ArrId × ℕ → Prop := fun i q ↦
      (q.1 = s.arrEnv 1 ∧ s.mem (s.arrEnv 2) (vAt i).1 ≤ q.2 ∧ q.2 < s.mem (s.arrEnv 3) (vAt i).1) ∨
      q = (s.arrEnv 2, (vAt i).1) ∨
      q = (s.arrEnv 3, (vAt i).1) ∨
      AllocUnder (i :: s4.nextArr :: s4.scope) 0 q.1
    let Rb5 : ℕ → ArrId × ℕ → Prop := fun i q ↦
      (q.1 = s.arrEnv 0 ∧ actStart ≤ q.2 ∧ q.2 < actEnd) ∨
      (q.1 = s.arrEnv 1 ∧ s.mem (s.arrEnv 2) (vAt i).1 ≤ q.2 ∧ q.2 < s.mem (s.arrEnv 3) (vAt i).1) ∨
      q = (s.arrEnv 2, (vAt i).1) ∨
      q = (s.arrEnv 3, (vAt i).1) ∨
      (q.1 = s.arrEnv 6 ∧ ∃ u ∈ Ap, q.2 = u.1) ∨
      AllocUnder (i :: s4.nextArr :: s4.scope) 0 q.1
    rcases Eval.parFor_of_spec (mode := .crew) (w := w) (var := 12) (countExpr := .reg 1)
        (body := .seq (.setReg 14 (.load 0 (.add (.reg 0) (.reg 12)))) aggSplitVertexAdjProg)
        (s := s4) (WExpr.fits_reg (by rw [show s4.env 1 = lenP from hs3_e1]; omega))
        Post5 (fun i ↦ 485 * (degAt i + 1)) (fun _ ↦ 265 * (Nat.clog 2 n + 1)) Rb5 Tb5
        (fun i hi ↦ by
          have hil : i < lenP := by simpa [s4, hs3_e1] using hi
          let st0 : PRAMState :=
            { s4 with
              env := Function.update s4.env 12 i
              scope := i :: s4.nextArr :: s4.scope
              nextArr := 0 }
          set v := vAt i
          have hvEq : s4.mem (s4.arrEnv 0) (actStart + i) = v.1 := by
            rw [show s4.arrEnv 0 = s.arrEnv 0 from hs3_a 0 (by omega), hs4_mPres 0 (by decide)]
            simp [v, vAt, hil]
          have hvA : v ∈ Ap := hvAtMem i hil
          let st1 := st0.setReg 14 v.1
          have hSet : Eval .crew w (.setReg 14 (.load 0 (.add (.reg 0) (.reg 12)))) st0 st1 4 4
              (fun q ↦ q = (s.arrEnv 0, actStart + i)) (fun _ ↦ False) :=
            Eval.setReg_eq
              (WExpr.fits_load
                (WExpr.fits_add (WExpr.fits_reg (by simp [st0, s4, hs3_e0]; omega))
                  (WExpr.fits_reg (by simp [st0]; omega))
                  (by simp [st0, s4, hs3_e0]; omega))
                (by
                  simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, st0,
                      Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 12),
                      show s4.env 0 = actStart from hs3_e0]
                  rw [hvEq]; have := v.isLt; omega))
              (by
                simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
                    st0, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 12),
                    show s4.env 0 = actStart from hs3_e0]
                exact hvEq)
              (by
                funext q
                simp [st0, show s4.env 0 = actStart from hs3_e0,
                    show s4.arrEnv 0 = s.arrEnv 0 from hs3_a 0 (by omega)])
          have hst1_m : ∀ reg ∈ [1, 2, 3], ∀ j,
              st1.mem (st1.arrEnv reg) j = s.mem (s.arrEnv reg) j :=
            fun reg hreg j ↦ by
              have hr7 : reg ≤ 7 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
                rcases hreg with rfl | rfl | rfl <;> omega
              rw [show st1.arrEnv reg = s.arrEnv reg from hs3_a reg hr7]
              exact hs4_mPres reg (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg ⊢
                rcases hreg with rfl | rfl | rfl <;> simp) j
          have hst1_m6 : ∀ j, st1.mem (st1.arrEnv 6) j = mem4 (s.arrEnv 6) j := fun j ↦ by
            rw [show st1.arrEnv 6 = s.arrEnv 6 from hs3_a 6 (by omega)]; rfl
          have hst1_fresh : ∀ reg ∈ [1, 2, 3, 6],
              ¬ AllocUnder st1.scope st1.nextArr (st1.arrEnv reg) :=
            fun reg hreg hA ↦ by
              change AllocUnder (i :: (s.nextArr + 1) :: s.scope) 0 (st1.arrEnv reg) at hA
              have hAu : AllocUnder s.scope s.nextArr (st1.arrEnv reg) :=
                AllocUnder.mono (by omega : s.nextArr ≤ s.nextArr + 1)
                  (AllocUnder.of_parChild hA)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
              rcases hreg with rfl | rfl | rfl | rfl <;>
                rw [show st1.arrEnv _ = s.arrEnv _ from hs3_a _ (by omega)] at hAu <;>
                exact hFresh _ (by omega) hAu
          rcases eval_aggSplitVertexAdjProg (w := w) (n := n) (G := G) (A := Ap) (s := st1) (v := v)
              hw hvA (by simp [st1]) (by omega)
              (fun a ha b hb hab ↦ by
                have ha6 : a ∈ [1, 2, 3, 4, 5, 6] := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
                  rcases ha with rfl | rfl | rfl <;> simp
                have hb8 : b ∈ [0, 1, 2, 3, 4, 5, 6, 7] := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
                  rcases hb with rfl | rfl | rfl | rfl <;> simp
                have ha7 : a ≤ 7 := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                  rcases ha with rfl | rfl | rfl <;> omega
                have hb7 : b ≤ 7 := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                  rcases hb with rfl | rfl | rfl | rfl <;> omega
                rw [show st1.arrEnv a = s.arrEnv a from hs3_a a ha7,
                  show st1.arrEnv b = s.arrEnv b from hs3_a b hb7]
                exact hDisj a ha6 b hb8 hab)
              hst1_fresh
              (by
                rw [hst1_m 2 (by decide), hst1_m 3 (by decide)]
                have hdb := hInv.del_bounds v
                have hEnd := hInv.csr.off_mono (show v.1 + 1 ≤ n by omega) (le_refl n)
                rw [hInv.csr.off_end_eq_two_mul_edges] at hEnd
                exact ⟨hdb.2.1, le_trans hdb.2.2 hEnd⟩)
              (fun j h1 h2 ↦ by
                rw [hst1_m 2 (by decide)] at h1; rw [hst1_m 3 (by decide)] at h2
                rw [hst1_m 1 (by decide)]
                have hLt := hSlice.adj_lt v hvA j h1 h2
                exact ⟨hLt,
                  ((hSlice.adj_mem v hvA ⟨s.mem (s.arrEnv 1) j, hLt⟩).mpr ⟨j, h1, h2, rfl⟩).1⟩)
              (fun j₁ j₂ h1 h2 h3 h4 hEq ↦ by
                rw [hst1_m 2 (by decide)] at h1 h3; rw [hst1_m 3 (by decide)] at h2 h4
                rw [hst1_m 1 (by decide), hst1_m 1 (by decide)] at hEq
                exact hSlice.adj_nodup v hvA j₁ j₂ h1 h2 h3 h4 hEq)
              (fun u hu ↦ by
                rw [hst1_m6]; rw [hs4_sideA u hu]; cases sideP u <;> decide) with
            ⟨st2, Wv, Dv, Rv, Tv, mid, hEv, _, _, hMid1, hMid2, _, _, _, _,
              h0, h1, hSurj, hNod, hD0, hD1, hTv, hRv, hWv, hDv⟩
          have hDegEq : st1.mem (st1.arrEnv 3) v.1 - st1.mem (st1.arrEnv 2) v.1 = degAt i := by
            rw [hst1_m 3 (by decide), hst1_m 2 (by decide)]; simp [degAt, hil, v]
          have hDegLeN : degAt i ≤ n := by
            have h1 := hSlice.deg_eq hvA
            have h2 := inducedDeg_le_n G Ap v
            simp only [degAt, hil, dite_true]
            change s.mem (s.arrEnv 3) v.1 - s.mem (s.arrEnv 2) v.1 ≤ n
            rw [h1]; exact h2
          have hClogV : Nat.clog 2 (degAt i) ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hDegLeN
          rw [hst1_m 2 (by decide)] at hMid1
          rw [hst1_m 3 (by decide)] at hMid2
          rw [hst1_m 2 (by decide), hst1_m 3 (by decide),
            show st1.arrEnv 1 = s.arrEnv 1 from hs3_a 1 (by omega),
            show st1.arrEnv 6 = s.arrEnv 6 from hs3_a 6 (by omega)] at h0 h1
          rw [hst1_m 2 (by decide), hst1_m 3 (by decide),
            show st1.arrEnv 1 = s.arrEnv 1 from hs3_a 1 (by omega)] at hSurj hNod
          rw [hst1_m 2 (by decide),
            show st1.arrEnv 2 = s.arrEnv 2 from hs3_a 2 (by omega),
            show st1.arrEnv 3 = s.arrEnv 3 from hs3_a 3 (by omega),
            show st1.arrEnv 6 = s.arrEnv 6 from hs3_a 6 (by omega)] at hD0
          rw [hst1_m 3 (by decide),
            show st1.arrEnv 2 = s.arrEnv 2 from hs3_a 2 (by omega),
            show st1.arrEnv 3 = s.arrEnv 3 from hs3_a 3 (by omega),
            show st1.arrEnv 6 = s.arrEnv 6 from hs3_a 6 (by omega)] at hD1
          rw [hst1_m 2 (by decide), hst1_m 3 (by decide),
            show st1.arrEnv 1 = s.arrEnv 1 from hs3_a 1 (by omega),
            show st1.arrEnv 2 = s.arrEnv 2 from hs3_a 2 (by omega),
            show st1.arrEnv 3 = s.arrEnv 3 from hs3_a 3 (by omega)] at hTv
          rw [hst1_m 2 (by decide), hst1_m 3 (by decide),
            show st1.arrEnv 1 = s.arrEnv 1 from hs3_a 1 (by omega),
            show st1.arrEnv 2 = s.arrEnv 2 from hs3_a 2 (by omega),
            show st1.arrEnv 3 = s.arrEnv 3 from hs3_a 3 (by omega),
            show st1.arrEnv 6 = s.arrEnv 6 from hs3_a 6 (by omega)] at hRv
          rw [hDegEq] at hWv hDv
          refine ⟨by omega, st2, 4 + Wv, 4 + Dv, _, _, Eval.seq hSet hEv, ?_, by omega, by omega,
            ?_, ?_⟩
          · intro _
            refine ⟨mid, hMid1, hMid2,
              fun j j1 j2 ↦ by
                rcases h0 j j1 j2 with ⟨j', a1, a2, a3, a4⟩
                exact ⟨j', a1, a2, a3.trans (hs4_mPres 1 (by decide) j'), a4⟩,
              fun j j1 j2 ↦ by
                rcases h1 j j1 j2 with ⟨j', a1, a2, a3, a4⟩
                exact ⟨j', a1, a2, a3.trans (hs4_mPres 1 (by decide) j'), a4⟩,
              fun j' j1 j2 ↦ by
                rcases hSurj j' j1 j2 with ⟨j, a1, a2, a3⟩
                exact ⟨j, a1, a2, a3.trans (hs4_mPres 1 (by decide) j')⟩,
              hNod, hD0, hD1⟩
          · intro q hq
            rcases hq with h1' | h2'
            · left; rw [h1']; exact ⟨rfl, by omega, by omega⟩
            · rcases hRv q h2' with h | h | h | h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · intro q hq
            rcases hq with h1' | h2'
            · exact False.elim h1'
            · exact hTv q h2')
        (fun i₁ h1 i₂ h2 hne q ⟨hT1, hT2⟩ ↦ by
          have hi1 : i₁ < lenP := by simpa [s4, hs3_e1] using h1
          have hi2 : i₂ < lenP := by simpa [s4, hs3_e1] using h2
          have hvNe : vAt i₁ ≠ vAt i₂ := fun hEq ↦ hne (hSlice.act_inj i₁ hi1 i₂ hi2 (by
            have := congrArg Fin.val hEq; simpa [vAt, hi1, hi2] using this))
          have hAuDisj : ∀ a, AllocUnder (i₁ :: s4.nextArr :: s4.scope) 0 a →
              AllocUnder (i₂ :: s4.nextArr :: s4.scope) 0 a → False := fun _ ha1 ha2 ↦
            allocUnder_ne_child hne ha1 ha2
          have hNotAu : ∀ reg ∈ [1, 2, 3], ∀ i,
              ¬ AllocUnder (i :: s4.nextArr :: s4.scope) 0 (s.arrEnv reg) :=
            fun reg hreg i hA ↦ by
              have hAu : AllocUnder s.scope s.nextArr (s.arrEnv reg) :=
                AllocUnder.mono (by rw [hs4Nx]; omega) (hs4Sc ▸ AllocUnder.of_parChild hA)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
              rcases hreg with rfl | rfl | rfl <;> exact hFresh _ (by omega) hAu
          rcases hT1 with ⟨h1a, h1b, h1c⟩ | h12 | h13 | h1A <;>
            rcases hT2 with ⟨h2a, h2b, h2c⟩ | h22 | h23 | h2A
          · have hdb1 := hInv.del_bounds (vAt i₁); have hdb2 := hInv.del_bounds (vAt i₂)
            exact hInv.csr.slice_disjoint hvNe (le_trans hdb1.1 h1b) (lt_of_lt_of_le h1c hdb1.2.2)
              (le_trans hdb2.1 h2b) (lt_of_lt_of_le h2c hdb2.2.2)
          · exact hDisj 1 (by decide) 2 (by decide) (by omega)
              (h1a.symm.trans (congrArg Prod.fst h22))
          · exact hDisj 1 (by decide) 3 (by decide) (by omega)
              (h1a.symm.trans (congrArg Prod.fst h23))
          · exact hNotAu 1 (by decide) i₂ (h1a ▸ h2A)
          · exact hDisj 2 (by decide) 1 (by decide) (by omega)
              ((congrArg Prod.fst h12).symm.trans h2a)
          · exact hvNe (Fin.ext ((congrArg Prod.snd h12).symm.trans (congrArg Prod.snd h22)))
          · exact hDisj 2 (by decide) 3 (by decide) (by omega)
              ((congrArg Prod.fst h12).symm.trans (congrArg Prod.fst h23))
          · exact hNotAu 2 (by decide) i₂ (by rw [h12] at h2A; exact h2A)
          · exact hDisj 3 (by decide) 1 (by decide) (by omega)
              ((congrArg Prod.fst h13).symm.trans h2a)
          · exact hDisj 3 (by decide) 2 (by decide) (by omega)
              ((congrArg Prod.fst h13).symm.trans (congrArg Prod.fst h22))
          · exact hvNe (Fin.ext ((congrArg Prod.snd h13).symm.trans (congrArg Prod.snd h23)))
          · exact hNotAu 3 (by decide) i₂ (by rw [h13] at h2A; exact h2A)
          · exact hNotAu 1 (by decide) i₁ (h2a ▸ h1A)
          · exact hNotAu 2 (by decide) i₁ (by rw [h22] at h1A; exact h1A)
          · exact hNotAu 3 (by decide) i₁ (by rw [h23] at h1A; exact h1A)
          · exact hAuDisj q.1 h1A h2A)
        (fun i₁ h1 i₂ h2 hne q ⟨hR1, hT2⟩ ↦ by
          have hi1 : i₁ < lenP := by simpa [s4, hs3_e1] using h1
          have hi2 : i₂ < lenP := by simpa [s4, hs3_e1] using h2
          have hvNe : vAt i₁ ≠ vAt i₂ := fun hEq ↦ hne (hSlice.act_inj i₁ hi1 i₂ hi2 (by
            have := congrArg Fin.val hEq; simpa [vAt, hi1, hi2] using this))
          have hNotAu : ∀ reg ∈ [0, 1, 2, 3, 6], ∀ i,
              ¬ AllocUnder (i :: s4.nextArr :: s4.scope) 0 (s.arrEnv reg) :=
            fun reg hreg i hA ↦ by
              have hAu : AllocUnder s.scope s.nextArr (s.arrEnv reg) :=
                AllocUnder.mono (by rw [hs4Nx]; omega) (hs4Sc ▸ AllocUnder.of_parChild hA)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
              rcases hreg with rfl | rfl | rfl | rfl | rfl <;> exact hFresh _ (by omega) hAu
          rcases hT2 with ⟨h2a, h2b, h2c⟩ | h22 | h23 | h2A
          · rcases hR1 with ⟨h1a, _⟩ | ⟨h1a, h1b, h1c⟩ | h12 | h13 | ⟨h1a, _⟩ | h1A
            · exact (hDisj 1 (by decide) 0 (by decide) (by omega)).symm (h1a.symm.trans h2a)
            · have hdb1 := hInv.del_bounds (vAt i₁); have hdb2 := hInv.del_bounds (vAt i₂)
              exact hInv.csr.slice_disjoint hvNe (le_trans hdb1.1 h1b) (lt_of_lt_of_le h1c hdb1.2.2)
                (le_trans hdb2.1 h2b) (lt_of_lt_of_le h2c hdb2.2.2)
            · exact hDisj 2 (by decide) 1 (by decide) (by omega)
                ((congrArg Prod.fst h12).symm.trans h2a)
            · exact hDisj 3 (by decide) 1 (by decide) (by omega)
                ((congrArg Prod.fst h13).symm.trans h2a)
            · exact hDisj 6 (by decide) 1 (by decide) (by omega) (h1a.symm.trans h2a)
            · exact hNotAu 1 (by decide) i₁ (h2a ▸ h1A)
          · rcases hR1 with ⟨h1a, _⟩ | ⟨h1a, _⟩ | h12 | h13 | ⟨h1a, _⟩ | h1A
            · exact (hDisj 2 (by decide) 0 (by decide) (by omega)).symm
                (h1a.symm.trans (congrArg Prod.fst h22))
            · exact hDisj 1 (by decide) 2 (by decide) (by omega)
                (h1a.symm.trans (congrArg Prod.fst h22))
            · exact hvNe (Fin.ext ((congrArg Prod.snd h12).symm.trans (congrArg Prod.snd h22)))
            · exact hDisj 3 (by decide) 2 (by decide) (by omega)
                ((congrArg Prod.fst h13).symm.trans (congrArg Prod.fst h22))
            · exact hDisj 6 (by decide) 2 (by decide) (by omega)
                (h1a.symm.trans (congrArg Prod.fst h22))
            · exact hNotAu 2 (by decide) i₁ (by rw [h22] at h1A; exact h1A)
          · rcases hR1 with ⟨h1a, _⟩ | ⟨h1a, _⟩ | h12 | h13 | ⟨h1a, _⟩ | h1A
            · exact (hDisj 3 (by decide) 0 (by decide) (by omega)).symm
                (h1a.symm.trans (congrArg Prod.fst h23))
            · exact hDisj 1 (by decide) 3 (by decide) (by omega)
                (h1a.symm.trans (congrArg Prod.fst h23))
            · exact hDisj 2 (by decide) 3 (by decide) (by omega)
                ((congrArg Prod.fst h12).symm.trans (congrArg Prod.fst h23))
            · exact hvNe (Fin.ext ((congrArg Prod.snd h13).symm.trans (congrArg Prod.snd h23)))
            · exact hDisj 6 (by decide) 3 (by decide) (by omega)
                (h1a.symm.trans (congrArg Prod.fst h23))
            · exact hNotAu 3 (by decide) i₁ (by rw [h23] at h1A; exact h1A)
          · rcases hR1 with ⟨h1a, _⟩ | ⟨h1a, _⟩ | h12 | h13 | ⟨h1a, _⟩ | h1A
            · exact hNotAu 0 (by decide) i₂ (h1a ▸ h2A)
            · exact hNotAu 1 (by decide) i₂ (h1a ▸ h2A)
            · exact hNotAu 2 (by decide) i₂ (by rw [h12] at h2A; exact h2A)
            · exact hNotAu 3 (by decide) i₂ (by rw [h13] at h2A; exact h2A)
            · exact hNotAu 6 (by decide) i₂ (h1a ▸ h2A)
            · exact allocUnder_ne_child hne h1A h2A) with
      ⟨mem5, st5, W5, D5, R5, T5, hE5, hPost5, hw5, ho5, hW5, hD5, hR5, hT5⟩
    have hCnt5 : (WExpr.reg 1).eval w s4.mem s4.arrEnv s4.env = lenP := hs3_e1
    rw [hCnt5] at hPost5 hw5 ho5 hW5 hD5 hR5 hT5
    let s5 : PRAMState := { s4 with mem := mem5, nextArr := s4.nextArr + 1 }
    -- Extract `midOf : Fin n → ℕ` via `Classical.choose` on each `v ∈ Ap`
    have hMidEx : ∀ v : Fin n, ∃ mV : ℕ, v ∈ Ap →
        let ld := s.mem (s.arrEnv 2) v.1
        let rd := s.mem (s.arrEnv 3) v.1
        ld ≤ mV ∧ mV ≤ rd ∧
        (∀ j, ld ≤ j → j < mV →
          ∃ j', ld ≤ j' ∧ j' < rd ∧
            mem5 (s.arrEnv 1) j = s.mem (s.arrEnv 1) j' ∧
            ∃ hu : mem5 (s.arrEnv 1) j < n, sideP ⟨mem5 (s.arrEnv 1) j, hu⟩ = false) ∧
        (∀ j, mV ≤ j → j < rd →
          ∃ j', ld ≤ j' ∧ j' < rd ∧
            mem5 (s.arrEnv 1) j = s.mem (s.arrEnv 1) j' ∧
            ∃ hu : mem5 (s.arrEnv 1) j < n, sideP ⟨mem5 (s.arrEnv 1) j, hu⟩ = true) ∧
        (∀ j', ld ≤ j' → j' < rd →
          ∃ j, ld ≤ j ∧ j < rd ∧ mem5 (s.arrEnv 1) j = s.mem (s.arrEnv 1) j') ∧
        (∀ j₁ j₂, ld ≤ j₁ → j₁ < rd → ld ≤ j₂ → j₂ < rd →
          mem5 (s.arrEnv 1) j₁ = mem5 (s.arrEnv 1) j₂ → j₁ = j₂) ∧
        (sideP v = false → mem5 (s.arrEnv 2) v.1 = ld ∧ mem5 (s.arrEnv 3) v.1 = mV) ∧
        (sideP v = true → mem5 (s.arrEnv 2) v.1 = mV ∧ mem5 (s.arrEnv 3) v.1 = rd) := by
      intro v
      by_cases hv : v ∈ Ap
      · rcases (hSlice.act_mem v).mp hv with ⟨i, hi, hvi⟩
        have hvEq : vAt i = v := Fin.ext ((hvAtVal i hi).trans hvi)
        rcases hPost5 i hi hi with ⟨mV, hm1, hm2, h0, h1, hSu, hNo, hD0, hD1⟩
        rw [hvEq] at hm1 hm2 h0 h1 hSu hNo hD0 hD1
        have hw1Eq : ∀ j, s.mem (s.arrEnv 2) v.1 ≤ j → j < s.mem (s.arrEnv 3) v.1 →
            mem5 (s.arrEnv 1) j = (st5 i).mem (s.arrEnv 1) j := fun j j1 j2 ↦
          hw5 i hi (s.arrEnv 1) j (Or.inl ⟨rfl, hvEq ▸ j1, hvEq ▸ j2⟩)
        have hw2Eq : mem5 (s.arrEnv 2) v.1 = (st5 i).mem (s.arrEnv 2) v.1 :=
          hw5 i hi (s.arrEnv 2) v.1 (Or.inr (Or.inl (hvEq ▸ rfl)))
        have hw3Eq : mem5 (s.arrEnv 3) v.1 = (st5 i).mem (s.arrEnv 3) v.1 :=
          hw5 i hi (s.arrEnv 3) v.1 (Or.inr (Or.inr (Or.inl (hvEq ▸ rfl))))
        refine ⟨mV, fun _ ↦ ⟨hm1, hm2,
          fun j j1 j2 ↦ by
            rw [hw1Eq j j1 (by omega)]
            rcases h0 j j1 j2 with ⟨j', a1, a2, a3, a4⟩
            have huLt := hSlice.adj_lt v hv j' a1 a2
            refine ⟨j', a1, a2, a3, a3 ▸ huLt, ?_⟩
            simp [sideP, a4],
          fun j j1 j2 ↦ by
            rw [hw1Eq j (by omega) j2]
            rcases h1 j j1 j2 with ⟨j', a1, a2, a3, a4⟩
            have huLt := hSlice.adj_lt v hv j' a1 a2
            refine ⟨j', a1, a2, a3, a3 ▸ huLt, ?_⟩
            simp [sideP, a4],
          fun j' j1 j2 ↦ by
            rcases hSu j' j1 j2 with ⟨j, a1, a2, a3⟩
            exact ⟨j, a1, a2, (hw1Eq j a1 a2).trans a3⟩,
          fun j₁ j₂ a1 a2 a3 a4 hEq ↦ by
            rw [hw1Eq j₁ a1 a2, hw1Eq j₂ a3 a4] at hEq
            exact hNo j₁ j₂ a1 a2 a3 a4 hEq,
          fun hSf ↦ by
            rw [hw2Eq, hw3Eq]
            exact hD0 (by rw [hs4_sideA v hv, hSf]; rfl),
          fun hSt ↦ by
            rw [hw2Eq, hw3Eq]
            exact hD1 (by rw [hs4_sideA v hv, hSt]; decide)⟩⟩
      · exact ⟨0, fun hv' ↦ absurd hv' hv⟩
    let midOf : Fin n → ℕ := fun v ↦ Classical.choose (hMidEx v)
    have hMidSpec := fun v hv ↦ Classical.choose_spec (hMidEx v) hv
    have hs5_sideA : ∀ v ∈ Ap, mem5 (s.arrEnv 6) v.1 = (sideP v).toNat := fun v hv ↦ by
      have hNone : ∀ i < lenP, ¬ Tb5 i (s.arrEnv 6, v.1) := fun i _ ht ↦ by
        rcases ht with ⟨ha, _⟩ | h2 | h3 | hA
        · exact hDisj 6 (by decide) 1 (by decide) (by omega) ha
        · exact hDisj 6 (by decide) 2 (by decide) (by omega) (congrArg Prod.fst h2)
        · exact hDisj 6 (by decide) 3 (by decide) (by omega) (congrArg Prod.fst h3)
        · exact hFresh 6 (by omega)
            (AllocUnder.mono (by rw [hs4Nx]; omega) (hs4Sc ▸ AllocUnder.of_parChild hA))
      exact (ho5 _ _ hNone).trans (hs4_sideA v hv)
    -- Work and depth arithmetic
    have hSumW5 : ∑ i ∈ Finset.range lenP, 485 * (degAt i + 1) = 485 * (2 * mp + lenP) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one]
      have hDegSum : ∑ i ∈ Finset.range lenP, degAt i = 2 * mp := by
        rw [← hSlice.sum_deg_eq]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hil : i < lenP := Finset.mem_range.mp hi
        simp only [degAt, hil, dite_true, hvAtVal i hil]
      rw [hDegSum]
    have hSupD5 : (Finset.range lenP).sup (fun _ ↦ 265 * (Nat.clog 2 n + 1)) ≤
        265 * (Nat.clog 2 n + 1) := Finset.sup_le fun _ _ ↦ le_refl _
    have hL4 : (WExpr.reg 1).eval w s3.mem s3.arrEnv s3.env = lenP := hs3_e1
    have hC4i : idxE4.cost = 4 := by decide
    have hC4v : (WExpr.load 8 (.reg 15)).cost = 2 := by decide
    have hClogLen : Nat.clog 2 (lenP + 1) ≤ Nat.clog 2 (n + 1) := by
      have : lenP ≤ n := by omega
      exact Nat.clog_mono_right 2 (by omega)
    have hClogM : Nat.clog 2 (2 * inducedEdgeCount G Ap) ≤ Nat.clog 2 (2 * m + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have hClogN : Nat.clog 2 n ≤ Nat.clog 2 (n + 1) := Nat.clog_mono_right 2 (by omega)
    have hD3' : D3 ≤ 13500 * ((Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1)) := by
      rw [← Nat.mul_assoc]
      exact le_trans hD3 (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
    have hD5' : D5 ≤ 270 * ((Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 (2 * m + 1) + 1)) := by
      have h1 : D5 ≤ 270 * (Nat.clog 2 (n + 1) + 1) := by simp at hD5; omega
      have hPosM : 1 ≤ Nat.clog 2 (2 * m + 1) + 1 := Nat.succ_pos _
      rw [← Nat.mul_assoc]; exact le_trans h1 (Nat.le_mul_of_pos_right _ hPosM)
    have hIf := Eval.ifNz_true (pElse := .skip)
      (WExpr.fits_reg (by rw [hs2_e1]; omega)) (by rw [WExpr.eval_reg, hs2_e1]; exact hLen0)
      (Eval.seq hCall3 (Eval.seq hE4 hE5))
    refine ⟨s5, _, _, _, _, sideP, midOf,
      Eval.seq hE1 (Eval.seq hE2 hIf), rfl, by change s.nextArr ≤ s.nextArr + 2; omega,
      hs5_sideA, hBalP.1, hBalP.2, hMidSpec,
      fun q hq ↦ by
        rcases hq with h | h | h
        · exact False.elim h
        · exact False.elim h
        · rcases h with h3 | h4 | h5
          · rcases hTb3 q h3 with ⟨ha, v, hv, hp2⟩ | ⟨ha, v, hv, hp2⟩ | hA
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha.trans (hsc3_a 4 (by omega)), v, hv, hp2⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨ha.trans (hsc3_a 5 (by omega)), v, hv, hp2⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (AllocUnder.of_child hA))))))
          · rcases h4 with ⟨ha, i, hi, _, hIdx⟩
            have hil : i < lenP := by simpa [hs3_e1] using hi
            simp only [idxE4, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
                Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 15), hs3_e0,
                hs3_a 0 (by omega), hs3_mPres 0 (by decide)] at hIdx
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨ha.trans (hs3_a 6 (by omega)), vAt i, hvAtMem i hil,
                by rw [← hIdx, hvAtVal i hil]⟩)))))
          · rcases hT5 q h5 with ⟨i, hi, ht⟩
            have hvA : vAt i ∈ Ap := hvAtMem i hi
            rcases ht with ⟨ha, hb, hc⟩ | h2 | h3 | hA
            · exact Or.inl ⟨ha, vAt i, hvA, hb, hc⟩
            · exact Or.inr (Or.inl ⟨congrArg Prod.fst h2, vAt i, hvA, congrArg Prod.snd h2⟩)
            · exact Or.inr (Or.inr (Or.inl
                ⟨congrArg Prod.fst h3, vAt i, hvA, congrArg Prod.snd h3⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (AllocUnder.mono (by rw [hs4Nx]; omega) (hs4Sc ▸ AllocUnder.of_parChild hA))))))),
      fun q hq ↦ by
        rcases hq with h1 | h2 | (h3 | (h4 | h5 | h6))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨congrArg Prod.fst h1, Or.inl (congrArg Prod.snd h1)⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨congrArg Prod.fst h2, Or.inr (congrArg Prod.snd h2)⟩)))))))
        · exact False.elim h3
        · rcases h4 with ⟨e, he, hr⟩ | hrc
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl <;> exact False.elim hr
          · rcases hRb3 q hrc with ⟨ha, a, b⟩ | ⟨ha, v, hv, a, b⟩ | ⟨ha, v, hv, a⟩ |
              ⟨ha, v, hv, a⟩ | ⟨ha, v, hv, a⟩ | ⟨ha, v, hv, a⟩ | hA
            · exact Or.inl ⟨ha.trans (hsc3_a 0 (by omega)), a, by omega⟩
            · exact Or.inr (Or.inl ⟨ha.trans (hsc3_a 1 (by omega)), v, hv, a, b⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨ha.trans (hsc3_a 2 (by omega)), v, hv, a⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha.trans (hsc3_a 3 (by omega)), v, hv, a⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨ha.trans (hsc3_a 4 (by omega)), v, hv, a⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨ha.trans (hsc3_a 5 (by omega)), v, hv, a⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (AllocUnder.of_child hA))))))))
        · rcases h5 with hr | ⟨i, hi, hc | ⟨_, hri | hrv⟩⟩
          · exact False.elim hr
          · exact False.elim hc
          · have hil : i < lenP := by simpa [hs3_e1] using hi
            simp only [idxE4, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, WExpr.eval_reg,
                WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
                Function.update_of_ne (by decide : (0 : ℕ) ≠ 15), hs3_e0, hs3_a 0 (by omega),
                false_or] at hri
            left; rw [hri]; exact ⟨rfl, by omega, by omega⟩
          · simp only [WExpr.reads_reg, WExpr.reads_load, hs3_a8, false_or] at hrv
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (by rw [hrv]; exact hSideOutAlloc))))))))
        · rcases hR5 q h6 with hr | ⟨i, hi, hrb⟩
          · exact False.elim hr
          · have hvA : vAt i ∈ Ap := hvAtMem i hi
            rcases hrb with h0 | ⟨ha, a, b⟩ | h2' | h3' | h6' | hA
            · exact Or.inl h0
            · exact Or.inr (Or.inl ⟨ha, vAt i, hvA, a, b⟩)
            · exact Or.inr (Or.inr (Or.inl
                ⟨congrArg Prod.fst h2', vAt i, hvA, congrArg Prod.snd h2'⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl
                ⟨congrArg Prod.fst h3', vAt i, hvA, congrArg Prod.snd h3'⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6'))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (AllocUnder.mono (by rw [hs4Nx]; omega) (hs4Sc ▸ AllocUnder.of_parChild hA))))))))),
      by
        rw [hL4, hC4i, hC4v]
        rw [hSumW5] at hW5
        simp at hW5 ⊢
        omega,
      by
        rw [hC4i, hC4v, Nat.mul_assoc]
        simp
        omega⟩

end Papers.arxiv_2608_08296
