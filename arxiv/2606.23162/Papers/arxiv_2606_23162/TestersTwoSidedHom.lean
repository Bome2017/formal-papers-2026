module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23162.TestersTwoSidedCollision
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sublinear Homomorphism Testing Loop (`Algorithm 2`, Step 6)

Implements and verifies the sublinear homomorphism-testing loop `homLoopSublinearProg n R` used
in Algorithm 2 (`main.tex:354-355`): each trial draws `(u, v) ~ Unif(Fin n × Fin n)`, computes
`w = u * v` in `Γ(K, L)` via `monomialMulProg`, evaluates `Ψ(u), Ψ(v), Ψ(w)` on the fly via
`evalPsiProg` (`O((log n)²)` queries & steps per trial), queries `op (Ψ u) (Ψ v)`, and sets
`regTestAcc := 0` on mismatch.

## Main definitions

* `homTrialSublinearProg`, `homLoopSublinearProg`.
* `homTrialSublinearStepBound`, `homTrialSublinearQueryBound`.

## Main results

* `homLoopSublinearProg_support_bounds`: worst-case `O(R * (log n)²)` step and query bounds.
* `homLoopSublinearProg_acc0_support`: preserves `regTestAcc = 0` on every support path.
* `homLoopSublinearProg_prob`: exact acceptance probability `pGood ^ R` for `evalPsiFn op sBase`.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib

/-! ### Sublinear Homomorphism Trial & Loop Programs -/

/-- One uniform sublinear homomorphism trial (`Algorithm 2`, step 6, `main.tex:354-355`): when
`regTestAcc ≠ 0`, draws `(u, v) ~ Unif(Fin n × Fin n)`, multiplies `w = u * v` in `Γ(K, L)`,
evaluates `Ψ u`, `Ψ v`, `Ψ w` via `evalPsiProg`, queries `op (Ψ u) (Ψ v)`, and rejects on mismatch.
-/
def homTrialSublinearProg (n : ℕ) : RAMStmt :=
  .ite (.reg regTestAcc)
    (ramSeq
      [ .rand regU (.const (n - 1)),
        .rand regV (.const (n - 1)),
        decodeCodeProg arrX regU,
        decodeCodeProg arrY regV,
        monomialMulProg,
        encodeCodeProg arrZ regW,
        evalPsiProg n regU regPsiU,
        evalPsiProg n regV regPsiV,
        evalPsiProg n regW regPsiW,
        .oracleMul regProd (.reg regPsiU) (.reg regPsiV),
        .ite (.eq (.reg regPsiW) (.reg regProd))
          .skip (.assign regTestAcc (.const 0)) ])
    .skip

/-- `R` independent sublinear homomorphism trials (`Algorithm 2`, step 6). -/
def homLoopSublinearProg (n R : ℕ) : RAMStmt :=
  forUpProg regTrialI regTrialLim (.const R) (homTrialSublinearProg n)

/-- Per-trial RAM step bound (`O((log n)²)` steps). -/
@[expose]
def homTrialSublinearStepBound (n : ℕ) : ℕ :=
  let L := Nat.log 2 n + 1
  25 * L ^ 2 + 75 * Nat.log 2 n + 3 * (Nat.log 2 n * (35 * L + 50) + 25) + 100

/-- Per-trial Cayley-table query bound (`6 * log n * (log n + 1) + 1 = O((log n)²)` queries). -/
@[expose]
def homTrialSublinearQueryBound (n : ℕ) : ℕ :=
  3 * (Nat.log 2 n * (2 * (Nat.log 2 n + 1))) + 1

/-- Formula for `homTrialSublinearQueryBound`. -/
theorem homTrialSublinearQueryBound_eq (n : ℕ) :
    homTrialSublinearQueryBound n = 3 * (Nat.log 2 n * (2 * (Nat.log 2 n + 1))) + 1 := rfl

/-! ### Pure `MonomialGroup` Multiplication Block -/

private def homPureMulProg : RAMStmt :=
  ramSeq
    [ decodeCodeProg arrX regU,
      decodeCodeProg arrY regV,
      monomialMulProg,
      encodeCodeProg arrZ regW ]

private theorem homPureMulProg_spec {n : ℕ} (s : RAMState) (hOS : OSValid n s) :
    let res := homPureMulProg.execPure s
    res.1.regs regT = s.regs regT ∧
    res.1.regs regTestId = s.regs regTestId ∧
    res.1.regs regTestAcc = s.regs regTestAcc ∧
    res.1.regs regTrialI = s.regs regTrialI ∧
    res.1.regs regTrialLim = s.regs regTrialLim ∧
    res.1.regs regU = s.regs regU ∧
    res.1.regs regV = s.regs regV ∧
    res.1.arrs arrK = s.arrs arrK ∧
    res.1.arrs arrL = s.arrs arrL ∧
    res.1.arrs arrGen = s.arrs arrGen ∧
    res.2 ≤ 25 * (Nat.log 2 n + 1) ^ 2 + 75 * Nat.log 2 n + 50 := by
  set t := s.regs regT
  have htLe : t ≤ Nat.log 2 n := hOS.1
  have hd1 := decodeCodeProg_spec (arrDst := arrX) (regCode := regU) (by decide) s
  set r1 := (decodeCodeProg arrX regU).execPure s
  have hr1T : r1.1.regs regT = t := hd1.2.2.1 regT (by decide) (by decide) (by decide)
  have hd2 := decodeCodeProg_spec (arrDst := arrY) (regCode := regV) (by decide) r1.1
  set r2 := (decodeCodeProg arrY regV).execPure r1.1
  have hr2T : r2.1.regs regT = t :=
    (hd2.2.2.1 regT (by decide) (by decide) (by decide)).trans hr1T
  let K : Fin t → ℕ := fun i => s.arrs arrK i.val
  let L : Fin t → Fin t → ℕ := fun i j => s.arrs arrL (i.val * t + j.val)
  have hK : ∀ i : Fin t, 0 < K i := fun i =>
    Nat.lt_of_lt_of_le (by decide : 0 < 2) (hOS.2.1 i.val i.isLt)
  have hr2K : r2.1.arrs arrK = s.arrs arrK :=
    (hd2.2.1 arrK (by decide)).trans (hd1.2.1 arrK (by decide))
  have hr2L : r2.1.arrs arrL = s.arrs arrL :=
    (hd2.2.1 arrL (by decide)).trans (hd1.2.1 arrL (by decide))
  have hKL2 : RAMHasKL K L r2.1 :=
    ⟨hr2T, fun i => congrFun hr2K i.val, fun i j => congrFun hr2L (i.val * t + j.val)⟩
  let x : MonomialGroup K L hK :=
    ⟨fun i => ⟨r2.1.arrs arrX i.val, by
      rw [hd2.2.1 arrX (by decide), hd1.1 i.val i.isLt]
      exact mixedRadixDigit_lt (hK i)⟩⟩
  let y : MonomialGroup K L hK :=
    ⟨fun i => ⟨r2.1.arrs arrY i.val, by
      rw [hd2.1 i.val (by rw [hr1T]; exact i.isLt), hd1.2.1 arrK (by decide)]
      exact mixedRadixDigit_lt (hK i)⟩⟩
  have hM := monomialMulProg_spec K L hK x y r2.1 hKL2 (fun _ => rfl) (fun _ => rfl)
  set r3 := monomialMulProg.execPure r2.1
  have hr3T : r3.1.regs regT = t := (hM.2.1 regT (Or.inl (by decide))).trans hr2T
  have he4 := encodeCodeProg_spec arrZ regW r3.1
  set r4 := (encodeCodeProg arrZ regW).execPure r3.1
  have hseq : homPureMulProg.execPure s = (r4.1, r1.2 + (r2.2 + (r3.2 + r4.2))) := rfl
  dsimp only
  rw [hseq]; dsimp only
  have hreg : ∀ r, r ≠ regW → (r < 10 ∨ 15 ≤ r) → (r < 162 ∨ 167 ≤ r) → r4.1.regs r = s.regs r := by
    intro r hW h10 h162
    rw [he4.2.2.1 r hW (by have : regCodeI = 163 := rfl; omega)
      (by have : regCodeILim = 164 := rfl; omega)
        (by have : regCodeStride = 165 := rfl; omega) (by have : regCodeAcc = 166 := rfl; omega),
      hM.2.1 r h10,
      hd2.2.2.1 r (by have : regCodeRem = 162 := rfl; omega)
        (by have : regCodeI = 163 := rfl; omega)
        (by have : regCodeILim = 164 := rfl; omega),
      hd1.2.2.1 r (by have : regCodeRem = 162 := rfl; omega)
        (by have : regCodeI = 163 := rfl; omega)
        (by have : regCodeILim = 164 := rfl; omega)]
  have harr : ∀ a, a ≠ arrX → a ≠ arrY → a ≠ arrZ → r4.1.arrs a = s.arrs a := fun a hX hY hZ => by
    rw [he4.2.1, hM.2.2.1 a hZ, hd2.2.1 a hY, hd1.2.1 a hX]
  have hsq : (t + 1) ^ 2 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  rw [hr1T] at hd2; rw [hr3T] at he4
  refine ⟨hreg regT (by decide) (Or.inl (by decide)) (Or.inl (by decide)),
    hreg regTestId (by decide) (Or.inr (by decide)) (Or.inl (by decide)),
    hreg regTestAcc (by decide) (Or.inr (by decide)) (Or.inl (by decide)),
    hreg regTrialI (by decide) (Or.inr (by decide)) (Or.inr (by decide)),
    hreg regTrialLim (by decide) (Or.inr (by decide)) (Or.inr (by decide)),
    hreg regU (by decide) (Or.inr (by decide)) (Or.inr (by decide)),
    hreg regV (by decide) (Or.inr (by decide)) (Or.inr (by decide)),
    harr arrK (by decide) (by decide) (by decide),
    harr arrL (by decide) (by decide) (by decide),
    harr arrGen (by decide) (by decide) (by decide),
    by have := hM.2.2.2; have := hd1.2.2.2; have := hd2.2.2.2; have := he4.2.2.2; omega⟩

private theorem homPureMulProg_w {n : ℕ} (s : RAMState) (hOS : OSValid n s)
    (u v : Fin n) (hu : s.regs regU = u.val) (hv : s.regs regV = v.val) :
    let t := s.regs regT
    let K : Fin t → ℕ := fun i => s.arrs arrK i.val
    let L : Fin t → Fin t → ℕ := fun i j => s.arrs arrL (i.val * t + j.val)
    let hK : ∀ i, 0 < K i := fun i =>
      Nat.lt_of_lt_of_le (by decide : 0 < 2) (hOS.2.1 i.val i.isLt)
    let hprod : ∏ i : Fin t, K i = n := hOS.toData.2.2.1
    let x := (monomialCodeEquiv K L hK).symm (u.cast hprod.symm)
    let y := (monomialCodeEquiv K L hK).symm (v.cast hprod.symm)
    (homPureMulProg.execPure s).1.regs regW = (monomialCodeEquiv K L hK (x * y)).val := by
  set t := s.regs regT
  let K : Fin t → ℕ := fun i => s.arrs arrK i.val
  let L : Fin t → Fin t → ℕ := fun i j => s.arrs arrL (i.val * t + j.val)
  let hK : ∀ i : Fin t, 0 < K i := fun i =>
    Nat.lt_of_lt_of_le (by decide : 0 < 2) (hOS.2.1 i.val i.isLt)
  have hprod : ∏ i : Fin t, K i = n := hOS.toData.2.2.1
  let rad : ℕ → ℕ := fun j => if h : j < t then K ⟨j, h⟩ else 1
  have hdig : ∀ c (i : Fin t), mixedRadixDigit (s.arrs arrK) c i.val =
      mixedRadixDigit rad c i.val := fun c i =>
    mixedRadixDigit_congr (fun j hj => by
      have hjt : j < t := lt_of_le_of_lt hj i.isLt
      simp [rad, hjt, K])
  let x := (monomialCodeEquiv K L hK).symm (u.cast hprod.symm)
  let y := (monomialCodeEquiv K L hK).symm (v.cast hprod.symm)
  have hd1 := decodeCodeProg_spec (arrDst := arrX) (regCode := regU) (by decide) s
  set r1 := (decodeCodeProg arrX regU).execPure s
  have hr1T : r1.1.regs regT = t := hd1.2.2.1 regT (by decide) (by decide) (by decide)
  have hr1V : r1.1.regs regV = v.val :=
    (hd1.2.2.1 regV (by decide) (by decide) (by decide)).trans hv
  have hd2 := decodeCodeProg_spec (arrDst := arrY) (regCode := regV) (by decide) r1.1
  set r2 := (decodeCodeProg arrY regV).execPure r1.1
  have hr2T : r2.1.regs regT = t :=
    (hd2.2.2.1 regT (by decide) (by decide) (by decide)).trans hr1T
  have hr2K : r2.1.arrs arrK = s.arrs arrK :=
    (hd2.2.1 arrK (by decide)).trans (hd1.2.1 arrK (by decide))
  have hr2L : r2.1.arrs arrL = s.arrs arrL :=
    (hd2.2.1 arrL (by decide)).trans (hd1.2.1 arrL (by decide))
  have hKL2 : RAMHasKL K L r2.1 :=
    ⟨hr2T, fun i => congrFun hr2K i.val, fun i j => congrFun hr2L (i.val * t + j.val)⟩
  have hx2 : RAMHasElem arrX x r2.1 := fun i => by
    rw [hd2.2.1 arrX (by decide), hd1.1 i.val i.isLt, hu, hdig u.val i, monomialCodeEquiv_symm_exp]
    rfl
  have hy2 : RAMHasElem arrY y r2.1 := fun i => by
    rw [hd2.1 i.val (by rw [hr1T]; exact i.isLt), hr1V, hd1.2.1 arrK (by decide), hdig v.val i,
      monomialCodeEquiv_symm_exp]
    rfl
  have hM := monomialMulProg_spec K L hK x y r2.1 hKL2 hx2 hy2
  set r3 := monomialMulProg.execPure r2.1
  have hr3T : r3.1.regs regT = t := (hM.2.1 regT (Or.inl (by decide))).trans hr2T
  have he4 := encodeCodeProg_spec arrZ regW r3.1
  have hseq : homPureMulProg.execPure s =
      ((encodeCodeProg arrZ regW).execPure r3.1 |>.1,
        r1.2 + (r2.2 + (r3.2 + ((encodeCodeProg arrZ regW).execPure r3.1).2))) := rfl
  dsimp only
  rw [hseq]; dsimp only
  rw [he4.1, hr3T, monomialCodeEquiv_val]
  exact mixedRadixEncode_congr
    (fun i hi => by
      have hi' : i < s.regs regT := hi
      rw [hM.2.2.1 arrK (by decide), hr2K]; simp only [hi', ↓reduceDIte])
    (fun i hi => by
      have hi' : i < s.regs regT := hi
      have hhi := hM.1 ⟨i, hi⟩
      simp only [hi', ↓reduceDIte]
      exact hhi)

/-! ### Worst-Case Support Bounds (`homLoopSublinearProg_support_bounds`) -/

/-- Worst-case `O(R * (log n)²)` RAM step and Cayley-table query bounds for
`homLoopSublinearProg n R` on every execution path in support. -/
theorem homLoopSublinearProg_support_bounds {n : ℕ} [NeZero n] (R : ℕ) (s₀ : RAMState)
    (hAcc0 : s₀.regs regTestAcc = 0 ∨ (s₀.regs regTestAcc = 1 ∧ OSValid n s₀)) :
    ∀ res ∈ ((homLoopSublinearProg n R).compileFS n s₀).support,
      (res.1.regs regTestAcc = 0 ∨ (res.1.regs regTestAcc = 1 ∧ OSValid n res.1)) ∧
      res.2.1 ≤ 9 + R * (homTrialSublinearStepBound n + 7) ∧
      res.2.2 ≤ R * homTrialSublinearQueryBound n := by
  let Inv (_ : ℕ) (u : RAMState) : Prop :=
    u.regs regTestAcc = 0 ∨ (u.regs regTestAcc = 1 ∧ OSValid n u)
  intro res hres
  have hL := (fsSupportModel n).of_forUp (by decide : regTrialI ≠ regTrialLim) (.const R)
    (homTrialSublinearProg n) s₀ Inv (homTrialSublinearStepBound n) (homTrialSublinearQueryBound n)
    (by
      rcases hAcc0 with h0 | ⟨h1, hOS⟩
      · exact Or.inl (by simp [h0])
      · refine Or.inr ⟨by simp [h1], ?_⟩
        exact sublinearTrialState_osValid hOS
          ⟨by simp, by simp,
           by simp, by simp, by simp⟩)
    (fun i u r _ hI hLim hInv hr => by
      simp only [fsSupportModel_mem, homTrialSublinearProg] at hr
      rcases (fsSupportModel n).of_ite _ _ _ _ _ hr with
        ⟨hc, stB, cB, qB, hB, rfl⟩ | ⟨hc, stB, cB, qB, hB, rfl⟩
      · have h1OS : u.regs regTestAcc = 1 ∧ OSValid n u := by
          rcases hInv with h0 | h1
          · simp [h0] at hc
          · exact h1
        obtain ⟨hAcc1, hOS⟩ := h1OS
        simp only [ramSeq_cons_cons, ramSeq_singleton] at hB
        obtain ⟨s1, c1, q1, st1, c1', q1', hR1, hRest1, hEq1⟩ :=
          (fsSupportModel n).of_seq _ _ _ _ hB
        simp only [Prod.mk.injEq] at hEq1; obtain ⟨rfl, rfl, rfl⟩ := hEq1
        simp only [fsSupportModel_mem] at hR1
        rw [RAMStmt.compileFS_rand] at hR1
        simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
          OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hR1
        rcases hR1 with ⟨xU, _, rfl, rfl, rfl⟩
        obtain ⟨s2, c2, q2, st2, c2', q2', hR2, hRest2, hEq2⟩ :=
          (fsSupportModel n).of_seq _ _ _ _ hRest1
        simp only [Prod.mk.injEq] at hEq2; obtain ⟨rfl, rfl, rfl⟩ := hEq2
        simp only [fsSupportModel_mem] at hR2
        rw [RAMStmt.compileFS_rand] at hR2
        simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
          OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hR2
        rcases hR2 with ⟨xV, _, rfl, rfl, rfl⟩
        set uUV := (u.setReg regU xU.val).setReg regV xV.val
        have hOSuv : OSValid n uUV := sublinearTrialState_osValid hOS
          ⟨by simp [uUV], by simp [uUV],
           by simp [uUV], by simp [uUV], by simp [uUV]⟩
        obtain ⟨sp1, cp1, qp1, sr1, cr1, qr1, hP1, hT1, hE1⟩ :=
          (fsSupportModel n).of_seq _ _ _ _ hRest2
        simp only [Prod.mk.injEq] at hE1; obtain ⟨rfl, rfl, rfl⟩ := hE1
        simp only [fsSupportModel_mem] at hP1
        rw [RAMStmt.compileFS_pure (decodeCodeProg_isPure _ _)] at hP1
        simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hP1; obtain ⟨hsp1, hcp1, hqp1⟩ := hP1
        obtain ⟨sp2, cp2, qp2, sr2, cr2, qr2, hP2, hT2, hE2⟩ :=
          (fsSupportModel n).of_seq _ _ _ _ hT1
        simp only [Prod.mk.injEq] at hE2; obtain ⟨rfl, rfl, rfl⟩ := hE2
        simp only [fsSupportModel_mem] at hP2
        rw [RAMStmt.compileFS_pure (decodeCodeProg_isPure _ _)] at hP2
        simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hP2; obtain ⟨hsp2, hcp2, hqp2⟩ := hP2
        obtain ⟨sp3, cp3, qp3, sr3, cr3, qr3, hP3, hT3, hE3⟩ :=
          (fsSupportModel n).of_seq _ _ _ _ hT2
        simp only [Prod.mk.injEq] at hE3; obtain ⟨rfl, rfl, rfl⟩ := hE3
        simp only [fsSupportModel_mem] at hP3
        rw [RAMStmt.compileFS_pure monomialMulProg_isPure] at hP3
        simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hP3; obtain ⟨hsp3, hcp3, hqp3⟩ := hP3
        obtain ⟨sp4, cp4, qp4, sr4, cr4, qr4, hP4, hT4, hE4⟩ :=
          (fsSupportModel n).of_seq _ _ _ _ hT3
        simp only [Prod.mk.injEq] at hE4; obtain ⟨rfl, rfl, rfl⟩ := hE4
        simp only [fsSupportModel_mem] at hP4
        rw [RAMStmt.compileFS_pure (encodeCodeProg_isPure _ _)] at hP4
        simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hP4; obtain ⟨hsp4, hcp4, hqp4⟩ := hP4
        have hPureSpec := homPureMulProg_spec uUV hOSuv
        have hPureEq : (sp4, cp1 + (cp2 + (cp3 + cp4))) = homPureMulProg.execPure uUV := by
          simp only [hsp4, hsp3, hsp2, hsp1, hcp4, hcp3, hcp2, hcp1, homPureMulProg,
            ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_seq, uUV]
        have hsp4_T : sp4.regs regT = u.regs regT := by
          rw [congrArg (fun x => x.1.regs regT) hPureEq, hPureSpec.1]
          simp [uUV]
        have hsp4_Id : sp4.regs regTestId = u.regs regTestId := by
          rw [congrArg (fun x => x.1.regs regTestId) hPureEq, hPureSpec.2.1]
          simp [uUV]
        have hsp4_Acc : sp4.regs regTestAcc = 1 := by
          rw [congrArg (fun x => x.1.regs regTestAcc) hPureEq, hPureSpec.2.2.1]
          simp [uUV, hAcc1]
        have hsp4_I : sp4.regs regTrialI = i := by
          rw [congrArg (fun x => x.1.regs regTrialI) hPureEq, hPureSpec.2.2.2.1]
          simp [uUV, hI]
        have hsp4_L : sp4.regs regTrialLim = RAMExpr.eval s₀ (.const R) := by
          rw [congrArg (fun x => x.1.regs regTrialLim) hPureEq, hPureSpec.2.2.2.2.1]
          simp [uUV, hLim]
        have hsp4_K : sp4.arrs arrK = u.arrs arrK := by
          rw [congrArg (fun x => x.1.arrs arrK) hPureEq, hPureSpec.2.2.2.2.2.2.2.1]; simp [uUV]
        have hsp4_L' : sp4.arrs arrL = u.arrs arrL := by
          rw [congrArg (fun x => x.1.arrs arrL) hPureEq, hPureSpec.2.2.2.2.2.2.2.2.1]; simp [uUV]
        have hsp4_G : sp4.arrs arrGen = u.arrs arrGen := by
          rw [congrArg (fun x => x.1.arrs arrGen) hPureEq, hPureSpec.2.2.2.2.2.2.2.2.2.1]
          simp [uUV]
        have hPureC : cp1 + (cp2 + (cp3 + cp4)) ≤
            25 * (Nat.log 2 n + 1) ^ 2 + 75 * Nat.log 2 n + 50 := by
          have h2 := congrArg Prod.snd hPureEq; dsimp only at h2
          rw [h2]; exact hPureSpec.2.2.2.2.2.2.2.2.2.2
        obtain ⟨su, cu, qu, sru, cru, qru, hEU, hTU, hEUq⟩ :=
          (fsSupportModel n).of_seq _ _ _ _ hT4
        simp only [Prod.mk.injEq] at hEUq; obtain ⟨rfl, rfl, rfl⟩ := hEUq
        obtain ⟨tapeU, htU⟩ := (fsSupportModel n).of_detFS (evalPsiProg_isDetFS n regU regPsiU)
          _ _ hEU
        have hBU := evalPsiProg_detH_bounds tapeHandleOracle (n := n) (regDst := regPsiU)
          (by decide : regU ≠ regPsiAcc) sp4 tapeU
        rw [htU] at hBU; dsimp only at hBU
        obtain ⟨sv, cv, qv, srv, crv, qrv, hEV, hTV, hEVq⟩ :=
          (fsSupportModel n).of_seq _ _ _ _ hTU
        simp only [Prod.mk.injEq] at hEVq; obtain ⟨rfl, rfl, rfl⟩ := hEVq
        obtain ⟨tapeV, htV⟩ := (fsSupportModel n).of_detFS (evalPsiProg_isDetFS n regV regPsiV)
          _ _ hEV
        have hBV := evalPsiProg_detH_bounds tapeHandleOracle (n := n) (regDst := regPsiV)
          (by decide : regV ≠ regPsiAcc) su tapeV
        rw [htV] at hBV; dsimp only at hBV
        obtain ⟨sw, cw, qw, srw, crw, qrw, hEW, hTW, hEWq⟩ :=
          (fsSupportModel n).of_seq _ _ _ _ hTV
        simp only [Prod.mk.injEq] at hEWq; obtain ⟨rfl, rfl, rfl⟩ := hEWq
        obtain ⟨tapeW, htW⟩ := (fsSupportModel n).of_detFS (evalPsiProg_isDetFS n regW regPsiW)
          _ _ hEW
        have hBW := evalPsiProg_detH_bounds tapeHandleOracle (n := n) (regDst := regPsiW)
          (by decide : regW ≠ regPsiAcc) sv tapeW
        rw [htW] at hBW; dsimp only at hBW
        obtain ⟨sm, cm, qm, srm, crm, qrm, hMul, hEnd, hEMq⟩ :=
          (fsSupportModel n).of_seq _ _ _ _ hTW
        simp only [Prod.mk.injEq] at hEMq; obtain ⟨rfl, rfl, rfl⟩ := hEMq
        simp only [fsSupportModel_mem] at hMul hEnd
        rw [RAMStmt.compileFS_oracleMul] at hMul
        simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
          OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hMul
        rcases hMul with ⟨ans, _, rfl, rfl, rfl⟩
        have hEndPure : (RAMStmt.ite (.eq (.reg regPsiW) (.reg regProd)) .skip
            (.assign regTestAcc (.const 0))).IsPure := ⟨trivial, trivial⟩
        rw [RAMStmt.compileFS_pure hEndPure] at hEnd
        simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hEnd
        obtain ⟨rfl, rfl, rfl⟩ := hEnd
        have hsuT : su.regs regT = u.regs regT :=
          (hBU.2.2.1 regT (by decide) (Or.inl (by decide))).trans hsp4_T
        have hsvT : sv.regs regT = u.regs regT :=
          (hBV.2.2.1 regT (by decide) (Or.inl (by decide))).trans hsuT
        have hswReg : ∀ reg, reg ≠ regPsiU → reg ≠ regPsiV → reg ≠ regPsiW →
            (reg < 167 ∨ 179 ≤ reg) → sw.regs reg = sp4.regs reg := fun reg h1 h2 h3 hb =>
          (hBW.2.2.1 reg h3 hb).trans ((hBV.2.2.1 reg h2 hb).trans (hBU.2.2.1 reg h1 hb))
        have hswA : sw.arrs = sp4.arrs := hBW.2.1.trans (hBV.2.1.trans hBU.2.1)
        have hsw_T : sw.regs regT = u.regs regT :=
          (hswReg regT (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hsp4_T
        have hsw_Id : sw.regs regTestId = u.regs regTestId :=
          (hswReg regTestId (by decide) (by decide) (by decide)
            (Or.inl (by decide))).trans hsp4_Id
        have hsw_Acc : sw.regs regTestAcc = 1 :=
          (hswReg regTestAcc (by decide) (by decide) (by decide)
            (Or.inl (by decide))).trans hsp4_Acc
        have hsw_I : sw.regs regTrialI = i :=
          (hswReg regTrialI (by decide) (by decide) (by decide) (Or.inr (by decide))).trans hsp4_I
        have hsw_L : sw.regs regTrialLim = RAMExpr.eval s₀ (.const R) :=
          (hswReg regTrialLim (by decide) (by decide) (by decide) (Or.inr (by decide))).trans hsp4_L
        have hEndEval :
            let stF := (RAMStmt.ite (.eq (.reg regPsiW) (.reg regProd)) .skip
              (.assign regTestAcc (.const 0))).execPure (sw.setReg regProd ans.val)
            stF.1.regs regTrialI = i ∧ stF.1.regs regTrialLim = RAMExpr.eval s₀ (.const R) ∧
            Inv (i + 1) (stF.1.setReg regTrialI (i + 1)) ∧ stF.2 ≤ 10 := by
          simp only [RAMStmt.execPure_skip, RAMStmt.execPure_assign, RAMStmt.execPure_ite,
            RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_eq]
          split_ifs
          · refine ⟨by simp [hsw_I], by simp [hsw_L],
              Or.inr ⟨by simp [hsw_Acc], ?_⟩, by dsimp only; omega⟩
            exact sublinearTrialState_osValid hOS
              ⟨by simp [hsw_T],
               by simp [hsw_Id],
               by simp [hswA, hsp4_K], by simp [hswA, hsp4_L'], by simp [hswA, hsp4_G]⟩
          · refine ⟨by simp [hsw_I],
              by simp [hsw_L],
              Or.inl (by simp), by dsimp only; omega⟩
        dsimp only at hEndEval ⊢
        have htLe : u.regs regT ≤ Nat.log 2 n := hOS.1
        have hmulC :
            u.regs regT * (35 * (Nat.log 2 n + 1) + 50) ≤
              Nat.log 2 n * (35 * (Nat.log 2 n + 1) + 50) :=
          Nat.mul_le_mul_right _ htLe
        have hmulQ :
            u.regs regT * (2 * (Nat.log 2 n + 1)) ≤
              Nat.log 2 n * (2 * (Nat.log 2 n + 1)) :=
          Nat.mul_le_mul_right _ htLe
        rw [hsp4_T] at hBU; rw [hsuT] at hBV; rw [hsvT] at hBW
        refine ⟨hEndEval.1, hEndEval.2.1, hEndEval.2.2.1, ?_, ?_⟩
        · simp only [RAMExpr.cost_const, RAMExpr.cost_reg, homTrialSublinearStepBound]; omega
        · simp only [homTrialSublinearQueryBound, hqp1, hqp2, hqp3, hqp4]; omega
      · simp only [fsSupportModel_mem] at hB
        rw [RAMStmt.compileFS_skip] at hB
        simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hB
        obtain ⟨hStB, hCB, hQB⟩ := hB
        have h0 : u.regs regTestAcc = 0 := by simpa using hc
        refine ⟨by rw [hStB]; exact hI, by rw [hStB]; exact hLim,
          Or.inl (by rw [hStB]; simp [h0]),
          by rw [hCB]; simp only [RAMExpr.cost_reg, homTrialSublinearStepBound]; omega,
          by rw [hQB]; dsimp only; omega⟩)
    hres
  simp only [RAMExpr.eval_const, RAMExpr.cost_const] at hL
  exact ⟨hL.2.2.1, by omega, by omega⟩

/-! ### Exact Probabilistic Semantics -/

private theorem homTrialSublinearProg_eval_acc0 {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (s : RAMState) (h0 : s.regs regTestAcc = 0) :
    fsEval ((homTrialSublinearProg n).compileFS n s) op = PMF.pure (s, 2, 0) := by
  have hc : ¬ (RAMExpr.reg regTestAcc).eval s ≠ 0 := by simp [h0]
  rw [homTrialSublinearProg, RAMStmt.compileFS_ite]
  split_ifs
  rw [RAMStmt.compileFS_skip, fsEval_bind, fsEval_pure, PMF.pure_bind, fsEval_pure]
  rfl

private theorem unifFin_pred_map_finCongr'' (n : ℕ) [NeZero n] :
    (ProbComp.eval (ProbComp.unifFin (n - 1))).map (finCongr (Nat.sub_add_cancel (NeZero.pos n))) =
      Probability.PMF.uniformOfFintype (Fin n) := by
  rw [ProbComp.eval_unifFin]
  exact Probability.PMF.uniformOfFintype_map_equiv (finCongr (Nat.sub_add_cancel (NeZero.pos n)))

private theorem homTrialSublinearProg_eval_acc1 {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (sBase s : RAMState) (hOS : OSValid n sBase)
    (hSt : SublinearTrialState n sBase s) (h1 : s.regs regTestAcc = 1) :
    let t := sBase.regs regT
    let K : Fin t → ℕ := fun i => sBase.arrs arrK i.val
    let L : Fin t → Fin t → ℕ := fun i j => sBase.arrs arrL (i.val * t + j.val)
    let hK : ∀ i, 0 < K i := fun i =>
      Nat.lt_of_lt_of_le (by decide : 0 < 2) (hOS.2.1 i.val i.isLt)
    let hprod : ∏ i : Fin t, K i = n := hOS.toData.2.2.1
    let Ψ : MonomialGroup K L hK → Fin n := fun x =>
      evalPsiFn op sBase ((monomialCodeEquiv K L hK x).cast hprod)
    ∃ f : Fin n → Fin n → RAMState × ℕ × ℕ,
      fsEval ((homTrialSublinearProg n).compileFS n s) op =
        (Probability.PMF.uniformOfFintype (Fin n)).bind (fun u =>
          (Probability.PMF.uniformOfFintype (Fin n)).map (fun v => f u v)) ∧
      ∀ u v : Fin n,
        let st := (f u v).1
        let x := (monomialCodeEquiv K L hK).symm (u.cast hprod.symm)
        let y := (monomialCodeEquiv K L hK).symm (v.cast hprod.symm)
        SublinearTrialState n sBase st ∧
        st.regs regTrialI = s.regs regTrialI ∧
        st.regs regTrialLim = s.regs regTrialLim ∧
        (st.regs regTestAcc = 0 ∨ st.regs regTestAcc = 1) ∧
        (st.regs regTestAcc = 1 ↔ Ψ (x * y) = op (Ψ x) (Ψ y)) := by
  intro t K L hK hprod Ψ
  have hc : (RAMExpr.reg regTestAcc).eval s ≠ 0 := by simp [h1]
  let pEnd : RAMStmt :=
    .ite (.eq (.reg regPsiW) (.reg regProd)) .skip (.assign regTestAcc (.const 0))
  have hpEnd : pEnd.IsPure := ⟨trivial, trivial⟩
  let stepUV : Fin n → Fin n → RAMState × ℕ × ℕ := fun u v =>
    let uUV := (s.setReg regU u.val).setReg regV v.val
    let rP := homPureMulProg.execPure uUV
    let rU := (evalPsiProg n regU regPsiU).execDetFS op rP.1
    let rV := (evalPsiProg n regV regPsiV).execDetFS op rU.1
    let rW := (evalPsiProg n regW regPsiW).execDetFS op rV.1
    let ans := op ⟨rW.1.regs regPsiU % n, Nat.mod_lt _ (NeZero.pos n)⟩
                  ⟨rW.1.regs regPsiV % n, Nat.mod_lt _ (NeZero.pos n)⟩
    let rE := pEnd.execPure (rW.1.setReg regProd ans.val)
    (rE.1,
      1 + (2 + (2 + (rP.2 + (rU.2.1 + (rV.2.1 + (rW.2.1 + (3 + rE.2))))))),
      rU.2.2 + (rV.2.2 + (rW.2.2 + 1)))
  refine ⟨stepUV, ?_, ?_⟩
  · have hRest : ∀ u1 : RAMState,
        fsEval ((RAMStmt.seq (decodeCodeProg arrX regU)
          (RAMStmt.seq (decodeCodeProg arrY regV)
            (RAMStmt.seq monomialMulProg
              (RAMStmt.seq (encodeCodeProg arrZ regW)
                (RAMStmt.seq (evalPsiProg n regU regPsiU)
                  (RAMStmt.seq (evalPsiProg n regV regPsiV)
                    (RAMStmt.seq (evalPsiProg n regW regPsiW)
                      (RAMStmt.seq (.oracleMul regProd (.reg regPsiU) (.reg regPsiV))
                        pEnd)))))))).compileFS n u1) op =
        let rP := homPureMulProg.execPure u1
        let rU := (evalPsiProg n regU regPsiU).execDetFS op rP.1
        let rV := (evalPsiProg n regV regPsiV).execDetFS op rU.1
        let rW := (evalPsiProg n regW regPsiW).execDetFS op rV.1
        let ans := op ⟨rW.1.regs regPsiU % n, Nat.mod_lt _ (NeZero.pos n)⟩
                      ⟨rW.1.regs regPsiV % n, Nat.mod_lt _ (NeZero.pos n)⟩
        let rE := pEnd.execPure (rW.1.setReg regProd ans.val)
        PMF.pure (rE.1, rP.2 + (rU.2.1 + (rV.2.1 + (rW.2.1 + (3 + rE.2)))),
          rU.2.2 + (rV.2.2 + (rW.2.2 + 1))) := by
      intro u1
      rw [RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_pure (decodeCodeProg_isPure _ _),
        fsEval_pure, PMF.pure_bind, fsEval_bind,
        RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_pure (decodeCodeProg_isPure _ _),
        fsEval_pure, PMF.pure_bind, fsEval_bind,
        RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_pure monomialMulProg_isPure,
        fsEval_pure, PMF.pure_bind, fsEval_bind,
        RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_pure (encodeCodeProg_isPure _ _),
        fsEval_pure, PMF.pure_bind, fsEval_bind,
        RAMStmt.compileFS_seq, fsEval_bind,
        RAMStmt.fsEval_compileFS_of_isDetFS op (evalPsiProg_isDetFS n regU regPsiU),
        PMF.pure_bind, fsEval_bind,
        RAMStmt.compileFS_seq, fsEval_bind,
        RAMStmt.fsEval_compileFS_of_isDetFS op (evalPsiProg_isDetFS n regV regPsiV),
        PMF.pure_bind, fsEval_bind,
        RAMStmt.compileFS_seq, fsEval_bind,
        RAMStmt.fsEval_compileFS_of_isDetFS op (evalPsiProg_isDetFS n regW regPsiW),
        PMF.pure_bind, fsEval_bind,
        RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_oracleMul, fsEval_bind,
        fsEval_query, PMF.pure_bind, fsEval_pure, PMF.pure_bind, fsEval_bind,
        RAMStmt.compileFS_pure hpEnd, fsEval_pure, PMF.pure_bind,
        fsEval_pure, PMF.pure_bind, fsEval_pure, PMF.pure_bind, fsEval_pure,
        PMF.pure_bind, fsEval_pure, PMF.pure_bind, fsEval_pure, PMF.pure_bind, fsEval_pure,
        PMF.pure_bind, fsEval_pure, PMF.pure_bind, fsEval_pure]
      simp only [homPureMulProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_seq,
        RAMExpr.eval_reg, RAMExpr.cost_reg, add_zero, zero_add, add_assoc]
      have h3 : ∀ x : ℕ, 1 + (1 + (1 + x)) = 3 + x := fun x => by omega
      rw [h3]
    have hbind : fsEval ((homTrialSublinearProg n).compileFS n s) op =
        (ProbComp.eval (ProbComp.unifFin (n - 1))).bind fun u0 =>
          (ProbComp.eval (ProbComp.unifFin (n - 1))).map fun v0 =>
            stepUV (finCongr (Nat.sub_add_cancel (NeZero.pos n)) u0)
                   (finCongr (Nat.sub_add_cancel (NeZero.pos n)) v0) := by
      rw [homTrialSublinearProg, RAMStmt.compileFS_ite]
      split_ifs
      rw [fsEval_bind]
      simp only [ramSeq_cons_cons, ramSeq_singleton]
      rw [RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_rand, fsEval_bind, fsEval_sample,
        PMF.bind_bind, PMF.bind_bind]
      simp only [RAMExpr.eval_const]
      congr 1; funext u0
      rw [fsEval_pure, PMF.pure_bind, fsEval_bind, RAMStmt.compileFS_seq, fsEval_bind,
        RAMStmt.compileFS_rand, fsEval_bind, fsEval_sample, PMF.bind_bind, PMF.bind_bind,
        PMF.bind_bind, PMF.map]
      simp only [RAMExpr.eval_const]
      congr 1; funext v0
      rw [fsEval_pure, PMF.pure_bind, fsEval_bind, hRest]
      simp only [RAMExpr.cost_const, RAMExpr.cost_reg]
      rw [PMF.pure_bind, fsEval_pure, PMF.pure_bind, fsEval_pure, PMF.pure_bind, fsEval_pure]
      congr 1; dsimp only [stepUV]
      simp only [finCongr_apply, Fin.val_cast]
      exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    rw [hbind, ← unifFin_pred_map_finCongr'' n, PMF.bind_map]
    congr 1; funext u0
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp]; rfl
  · intro u v
    set uUV := (s.setReg regU u.val).setReg regV v.val
    have hStUV : SublinearTrialState n sBase uUV :=
      ⟨by simp [uUV, hSt.regT_eq],
       by simp [uUV, hSt.regTestId_eq],
       by simp [uUV, hSt.arrK_eq], by simp [uUV, hSt.arrL_eq], by simp [uUV, hSt.arrGen_eq]⟩
    have hOSuv : OSValid n uUV := sublinearTrialState_osValid hOS hStUV
    have hPC := homPureMulProg_spec uUV hOSuv
    have hPW := homPureMulProg_w uUV hOSuv u v
      (by simp [uUV]) (by simp [uUV])
    set rP := homPureMulProg.execPure uUV
    have hrPU : rP.1.regs regU = u.val := by rw [hPC.2.2.2.2.2.1]; simp [uUV]
    have hrPV : rP.1.regs regV = v.val := by rw [hPC.2.2.2.2.2.2.1]; simp [uUV]
    have hrPT : rP.1.regs regT = t := by rw [hPC.1]; exact hStUV.regT_eq
    have hrPId : rP.1.regs regTestId = sBase.regs regTestId := by
      rw [hPC.2.1]; exact hStUV.regTestId_eq
    have hrPK : rP.1.arrs arrK = sBase.arrs arrK := by rw [hPC.2.2.2.2.2.2.2.1]; exact hStUV.arrK_eq
    have hrPL : rP.1.arrs arrL = sBase.arrs arrL := by
      rw [hPC.2.2.2.2.2.2.2.2.1]; exact hStUV.arrL_eq
    have hrPG : rP.1.arrs arrGen = sBase.arrs arrGen := by
      rw [hPC.2.2.2.2.2.2.2.2.2.1]; exact hStUV.arrGen_eq
    have hrPAcc : rP.1.regs regTestAcc = 1 := by
      rw [hPC.2.2.1]; simp [uUV, h1]
    have hrPI : rP.1.regs regTrialI = s.regs regTrialI := by
      rw [hPC.2.2.2.1]; simp [uUV]
    have hrPLim : rP.1.regs regTrialLim = s.regs regTrialLim := by
      rw [hPC.2.2.2.2.1]; simp [uUV]
    set x := (monomialCodeEquiv K L hK).symm (u.cast hprod.symm)
    set y := (monomialCodeEquiv K L hK).symm (v.cast hprod.symm)
    let wFin : Fin n := (monomialCodeEquiv K L hK (x * y)).cast hprod
    have hrPW_eq : rP.1.regs regW = wFin.val := by
      have heq_w : ∀ (t1 t2 : ℕ) (ht : t1 = t2) (K1 : Fin t1 → ℕ) (K2 : Fin t2 → ℕ)
          (L1 : Fin t1 → Fin t1 → ℕ) (L2 : Fin t2 → Fin t2 → ℕ)
          (hK1 : ∀ i, 0 < K1 i) (hK2 : ∀ i, 0 < K2 i)
          (hp1 : ∏ i, K1 i = n) (hp2 : ∏ i, K2 i = n),
          (∀ (i : Fin t1), K1 i = K2 (i.cast ht)) →
          (∀ (i j : Fin t1), L1 i j = L2 (i.cast ht) (j.cast ht)) →
          (monomialCodeEquiv K1 L1 hK1
            ((monomialCodeEquiv K1 L1 hK1).symm (u.cast hp1.symm) *
             (monomialCodeEquiv K1 L1 hK1).symm (v.cast hp1.symm))).val =
          (monomialCodeEquiv K2 L2 hK2
            ((monomialCodeEquiv K2 L2 hK2).symm (u.cast hp2.symm) *
             (monomialCodeEquiv K2 L2 hK2).symm (v.cast hp2.symm))).val := by
        intro t1 t2 ht; subst ht; intro K1 K2 L1 L2 hK1 hK2 hp1 hp2 hKe hLe
        have hKf : K1 = K2 := funext hKe
        have hLf : L1 = L2 := funext fun i => funext fun j => hLe i j
        subst hKf hLf; rfl
      refine hPW.trans (heq_w _ t hStUV.regT_eq _ K _ L _ hK hOSuv.toData.2.2.1 hprod
        (fun i => congrFun hStUV.arrK_eq i.val)
        (fun i j => by
          have hidx : i.val * uUV.regs regT + j.val =
              (i.cast hStUV.regT_eq).val * t + (j.cast hStUV.regT_eq).val := by
            simp only [Fin.val_cast]
            exact congrArg (· + j.val) (congrArg (i.val * ·) hStUV.regT_eq)
          dsimp only [L]; rw [hidx, hStUV.arrL_eq]))
    set rU := (evalPsiProg n regU regPsiU).execDetFS op rP.1
    have hBU := evalPsiProg_bounds (regDst := regPsiU) op (by decide : regU ≠ regPsiAcc) rP.1
    have hEqU := evalPsiProg_eq_evalPsiFn (regDst := regPsiU) op (by decide : regU ≠ regPsiAcc)
      sBase rP.1 u hrPT hrPId hrPK hrPG hrPU
    set rV := (evalPsiProg n regV regPsiV).execDetFS op rU.1
    have hBV := evalPsiProg_bounds (regDst := regPsiV) op (by decide : regV ≠ regPsiAcc) rU.1
    have hEqV := evalPsiProg_eq_evalPsiFn (regDst := regPsiV) op (by decide : regV ≠ regPsiAcc)
      sBase rU.1 v
      ((hBU.2.2.1 regT (by decide) (Or.inl (by decide))).trans hrPT)
      ((hBU.2.2.1 regTestId (by decide) (Or.inl (by decide))).trans hrPId)
      (by rw [hBU.2.1]; exact hrPK) (by rw [hBU.2.1]; exact hrPG)
      ((hBU.2.2.1 regV (by decide) (Or.inr (by decide))).trans hrPV)
    set rW := (evalPsiProg n regW regPsiW).execDetFS op rV.1
    have hBW := evalPsiProg_bounds (regDst := regPsiW) op (by decide : regW ≠ regPsiAcc) rV.1
    have hEqW := evalPsiProg_eq_evalPsiFn (regDst := regPsiW) op (by decide : regW ≠ regPsiAcc)
      sBase rV.1 wFin
      ((hBV.2.2.1 regT (by decide) (Or.inl (by decide))).trans
        ((hBU.2.2.1 regT (by decide) (Or.inl (by decide))).trans hrPT))
      ((hBV.2.2.1 regTestId (by decide) (Or.inl (by decide))).trans
        ((hBU.2.2.1 regTestId (by decide) (Or.inl (by decide))).trans hrPId))
      (by rw [hBV.2.1, hBU.2.1]; exact hrPK) (by rw [hBV.2.1, hBU.2.1]; exact hrPG)
      ((hBV.2.2.1 regW (by decide) (Or.inr (by decide))).trans
        ((hBU.2.2.1 regW (by decide) (Or.inr (by decide))).trans hrPW_eq))
    have hrWReg : ∀ reg, reg ≠ regPsiU → reg ≠ regPsiV → reg ≠ regPsiW →
        (reg < 167 ∨ 179 ≤ reg) → rW.1.regs reg = rP.1.regs reg := fun reg h1 h2 h3 hb =>
      (hBW.2.2.1 reg h3 hb).trans ((hBV.2.2.1 reg h2 hb).trans (hBU.2.2.1 reg h1 hb))
    have hrWA : rW.1.arrs = rP.1.arrs := hBW.2.1.trans (hBV.2.1.trans hBU.2.1)
    have hPsiU_val : rW.1.regs regPsiU = (Ψ x).val := by
      rw [hBW.2.2.1 regPsiU (by decide) (Or.inr (by decide)),
        hBV.2.2.1 regPsiU (by decide) (Or.inr (by decide)), hEqU]
      have hcx : (monomialCodeEquiv K L hK x).cast hprod = u := by
        apply Fin.ext; simp [x]
      dsimp only [Ψ]; rw [hcx]
    have hPsiV_val : rW.1.regs regPsiV = (Ψ y).val := by
      rw [hBW.2.2.1 regPsiV (by decide) (Or.inr (by decide)), hEqV]
      have hcy : (monomialCodeEquiv K L hK y).cast hprod = v := by
        apply Fin.ext; simp [y]
      dsimp only [Ψ]; rw [hcy]
    have hPsiW_val : rW.1.regs regPsiW = (Ψ (x * y)).val := hEqW
    have hAnsU : (⟨rW.1.regs regPsiU % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = Ψ x := by
      apply Fin.ext; dsimp only; rw [hPsiU_val, Nat.mod_eq_of_lt (Ψ x).isLt]
    have hAnsV : (⟨rW.1.regs regPsiV % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = Ψ y := by
      apply Fin.ext; dsimp only; rw [hPsiV_val, Nat.mod_eq_of_lt (Ψ y).isLt]
    have hcondEq : (RAMExpr.eq (.reg regPsiW) (.reg regProd)).eval
        (rW.1.setReg regProd (op (Ψ x) (Ψ y)).val) =
        if (Ψ (x * y)).val = (op (Ψ x) (Ψ y)).val then 1 else 0 := by
      simp only [RAMExpr.eval_reg, RAMExpr.eval_eq,
        RAMState.setReg_regs_ne _ (by decide : regPsiW ≠ regProd), RAMState.setReg_regs_same,
        hPsiW_val]
    have hstepEq : stepUV u v =
        let rE := pEnd.execPure (rW.1.setReg regProd (op (Ψ x) (Ψ y)).val)
        (rE.1, 1 + (2 + (2 + (rP.2 + (rU.2.1 + (rV.2.1 + (rW.2.1 + (3 + rE.2))))))),
          rU.2.2 + (rV.2.2 + (rW.2.2 + 1))) := by
      dsimp only [stepUV]; rw [hAnsU, hAnsV]
    have hrWT : rW.1.regs regT = t :=
      (hrWReg regT (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hrPT
    have hrWId : rW.1.regs regTestId = sBase.regs regTestId :=
      (hrWReg regTestId (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hrPId
    have hrWAcc : rW.1.regs regTestAcc = 1 :=
      (hrWReg regTestAcc (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hrPAcc
    have hrWI : rW.1.regs regTrialI = s.regs regTrialI :=
      (hrWReg regTrialI (by decide) (by decide) (by decide) (Or.inr (by decide))).trans hrPI
    have hrWLim : rW.1.regs regTrialLim = s.regs regTrialLim :=
      (hrWReg regTrialLim (by decide) (by decide) (by decide) (Or.inr (by decide))).trans hrPLim
    rw [hstepEq]; simp only [pEnd, RAMStmt.execPure_skip, RAMStmt.execPure_assign,
                    RAMStmt.execPure_ite]
    rw [hcondEq]
    by_cases hEq : (Ψ (x * y)).val = (op (Ψ x) (Ψ y)).val
    · simp only [hEq, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
      refine ⟨⟨by simp [hrWT, t], by simp [hrWId],
        by simp [hrWA, hrPK], by simp [hrWA, hrPL], by simp [hrWA, hrPG]⟩,
        by simp [hrWI], by simp [hrWLim],
        Or.inr (by simp [hrWAcc]),
        by simp [hrWAcc, Fin.ext hEq]⟩
    · simp only [hEq, ↓reduceIte, ne_eq, not_true_eq_false]
      have hne : Ψ (x * y) ≠ op (Ψ x) (Ψ y) := fun h => hEq (congrArg Fin.val h)
      refine ⟨⟨by simp [hrWT, t],
        by simp [hrWId],
        by simp [hrWA, hrPK], by simp [hrWA, hrPL], by simp [hrWA, hrPG]⟩,
        by simp [hrWI],
        by simp [hrWLim],
        Or.inl (by simp), by simp [hne]⟩

/-- When `regTestAcc = 0`, every state in support of `homLoopSublinearProg n R` keeps
`regTestAcc = 0`. -/
theorem homLoopSublinearProg_acc0_support {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (R : ℕ) (s₀ : RAMState) (h0 : s₀.regs regTestAcc = 0) :
    ∀ r ∈ (fsEval ((homLoopSublinearProg n R).compileFS n s₀) op).support,
      r.1.regs regTestAcc = 0 := by
  let stepStmt : RAMStmt :=
    .seq (homTrialSublinearProg n) (.assign regTrialI (.add (.reg regTrialI) (.const 1)))
  have hAccZero : ∀ (rem i : ℕ) (u : RAMState), u.regs regTestAcc = 0 →
      u.regs regTrialI = i → u.regs regTrialLim = R →
      ∀ x ∈ (fsEval (RAMStmt.compileLoop (fun st => stepStmt.compileFS n st)
        (.lt (.reg regTrialI) (.reg regTrialLim)) rem u) op).support,
        x.1.regs regTestAcc = 0 := by
    intro rem; induction rem with
    | zero =>
      intro i u hu0 _ _ x hx
      rw [RAMStmt.compileLoop_zero, fsEval_pure, PMF.mem_support_pure_iff] at hx
      subst hx; exact hu0
    | succ rem ih =>
      intro i u hu0 hI hL x hx
      rw [RAMStmt.compileLoop_succ] at hx
      split_ifs at hx
      · have hst0 : fsEval (stepStmt.compileFS n u) op =
            PMF.pure (u.setReg regTrialI (i + 1), 6, 0) := by
          dsimp only [stepStmt]
          rw [RAMStmt.compileFS_seq, fsEval_bind, homTrialSublinearProg_eval_acc0 op u hu0,
            PMF.pure_bind, fsEval_bind, RAMStmt.compileFS_assign, fsEval_pure, PMF.pure_bind,
            fsEval_pure]
          simp [hI]
        rw [fsEval_bind, hst0, PMF.pure_bind, fsEval_bind] at hx
        obtain ⟨⟨s2, c2, q2⟩, h2, hfin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
        rw [fsEval_pure, PMF.mem_support_pure_iff] at hfin; subst hfin
        exact ih (i + 1) (u.setReg regTrialI (i + 1)) (by simp [hu0])
          (by simp) (by simp [hL]) (s2, c2, q2) h2
      · rw [fsEval_pure, PMF.mem_support_pure_iff] at hx; subst hx; exact hu0
  intro r hr
  simp only [homLoopSublinearProg, forUpProg_eq] at hr
  rw [RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_assign, fsEval_pure, PMF.pure_bind,
    fsEval_bind, RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_assign, fsEval_pure,
    PMF.pure_bind, fsEval_bind, RAMStmt.compileFS_whileBound, fsEval_bind,
    PMF.bind_bind, PMF.bind_bind] at hr
  obtain ⟨⟨s2, c2, q2⟩, h2, hfin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
  rw [fsEval_pure, PMF.pure_bind, fsEval_pure, PMF.pure_bind, fsEval_pure,
    PMF.mem_support_pure_iff] at hfin
  subst hfin
  set sInit := (s₀.setReg regTrialLim R).setReg regTrialI 0
  have hLim : (RAMExpr.reg regTrialLim).eval sInit = R := by
    simp [sInit]
  simp only [RAMExpr.eval_const, RAMExpr.eval_reg] at hLim h2
  rw [hLim] at h2
  exact hAccZero R 0 sInit (by simp [sInit, h0])
    (by simp [sInit]) (by simp [sInit]) (s2, c2, q2) h2

/-- Exact probability law of `homLoopSublinearProg n R` starting from any state `s` satisfying
`SublinearTrialState n sBase s` and `OSValid n sBase`: accepts with probability `pGood ^ R` when
`regTestAcc = 1` (and `0` otherwise), preserving `SublinearTrialState`. -/
theorem homLoopSublinearProg_prob {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (R : ℕ) (sBase s : RAMState) (hOS : OSValid n sBase)
    (hSt0 : SublinearTrialState n sBase s)
    (hAcc0 : s.regs regTestAcc = 0 ∨ s.regs regTestAcc = 1) :
    let t := sBase.regs regT
    let K : Fin t → ℕ := fun i => sBase.arrs arrK i.val
    let L : Fin t → Fin t → ℕ := fun i j => sBase.arrs arrL (i.val * t + j.val)
    let hK : ∀ i, 0 < K i := fun i =>
      Nat.lt_of_lt_of_le (by decide : 0 < 2) (hOS.2.1 i.val i.isLt)
    let hprod : ∏ i : Fin t, K i = n := hOS.toData.2.2.1
    let Ψ : MonomialGroup K L hK → Fin n := fun x =>
      evalPsiFn op sBase ((monomialCodeEquiv K L hK x).cast hprod)
    let goodCnt : ℕ :=
      (Finset.univ.filter fun p : MonomialGroup K L hK × MonomialGroup K L hK =>
        Ψ (p.1 * p.2) = op (Ψ p.1) (Ψ p.2)).card
    let pGood : ENNReal := (goodCnt : ENNReal) / ((n : ENNReal) ^ 2)
    (fsEval ((homLoopSublinearProg n R).compileFS n s) op).toOuterMeasure
      {r | r.1.regs regTestAcc = 1 ∧ SublinearTrialState n sBase r.1} =
      (if s.regs regTestAcc = 1 then pGood ^ R else 0) ∧
    (fsEval ((homLoopSublinearProg n R).compileFS n s) op).toOuterMeasure
      {r | r.1.regs regTestAcc ≠ 0 ∧
        ¬ (r.1.regs regTestAcc = 1 ∧ SublinearTrialState n sBase r.1)} =
      0 := by
  intro t K L hK hprod Ψ goodCnt pGood
  let stepStmt : RAMStmt :=
    .seq (homTrialSublinearProg n) (.assign regTrialI (.add (.reg regTrialI) (.const 1)))
  let SGood : Set (RAMState × ℕ × ℕ) :=
    {r | r.1.regs regTestAcc = 1 ∧ SublinearTrialState n sBase r.1}
  let SBad : Set (RAMState × ℕ × ℕ) :=
    {r | r.1.regs regTestAcc ≠ 0 ∧ ¬ (r.1.regs regTestAcc = 1 ∧ SublinearTrialState n sBase r.1)}
  have hGoodCard : (Finset.univ.filter fun uv : Fin n × Fin n =>
      Ψ ((monomialCodeEquiv K L hK).symm (uv.1.cast hprod.symm) *
         (monomialCodeEquiv K L hK).symm (uv.2.cast hprod.symm)) =
      op (Ψ ((monomialCodeEquiv K L hK).symm (uv.1.cast hprod.symm)))
         (Ψ ((monomialCodeEquiv K L hK).symm (uv.2.cast hprod.symm)))).card = goodCnt := by
    let e : Fin n ≃ MonomialGroup K L hK :=
      (finCongr hprod.symm).trans (monomialCodeEquiv K L hK).symm
    refine Finset.card_bij (fun uv _ => (e uv.1, e uv.2)) ?_ ?_ ?_
    · intro uv huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      exact huv
    · intro uv₁ _ uv₂ _ heq
      exact Prod.ext (e.injective (congrArg Prod.fst heq)) (e.injective (congrArg Prod.snd heq))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(e.symm p.1, e.symm p.2), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (e.symm p.1).cast hprod.symm = monomialCodeEquiv K L hK p.1 := by
        apply Fin.ext; simp [e]
      have h2 : (e.symm p.2).cast hprod.symm = monomialCodeEquiv K L hK p.2 := by
        apply Fin.ext; simp [e]
      simpa only [h1, h2, Equiv.symm_apply_apply] using hp
  have hloop : ∀ (rem i : ℕ) (u : RAMState),
      i + rem = R → u.regs regTrialI = i → u.regs regTrialLim = R →
      SublinearTrialState n sBase u → (u.regs regTestAcc = 0 ∨ u.regs regTestAcc = 1) →
      let μ := (fsEval (RAMStmt.compileLoop (fun st => stepStmt.compileFS n st)
        (.lt (.reg regTrialI) (.reg regTrialLim)) rem u) op).toOuterMeasure
      μ SGood = (if u.regs regTestAcc = 1 then pGood ^ rem else 0) ∧
      μ SBad = 0 := by
    intro rem
    induction rem with
    | zero =>
      intro i u _ _ _ hSt h01
      dsimp only
      rw [RAMStmt.compileLoop_zero, fsEval_pure, PMF.toOuterMeasure_pure_apply,
        PMF.toOuterMeasure_pure_apply]
      refine ⟨?_, ?_⟩
      · by_cases h1 : u.regs regTestAcc = 1
        · simp [SGood, h1, hSt]
        · simp [SGood, h1]
      · have hnot : (u, 1, 0) ∉ SBad := by
          rintro ⟨hne, hng⟩
          rcases h01 with h0 | h1
          · exact hne h0
          · exact hng ⟨h1, hSt⟩
        simp [hnot]
    | succ rem ih =>
      intro i u hsum hI hL hSt h01
      dsimp only
      have hilt : i < R := by omega
      have hcond : (RAMExpr.lt (.reg regTrialI) (.reg regTrialLim)).eval u ≠ 0 := by
        simp [hI, hL, hilt]
      have hstepBind : ∀ (r1 : RAMState × ℕ × ℕ),
          (fsEval (RAMStmt.compileLoop (fun st => stepStmt.compileFS n st)
              (.lt (.reg regTrialI) (.reg regTrialLim)) rem r1.1 >>=
            fun (s2, c2, q2) => pure (s2, 3 + r1.2.1 + c2, r1.2.2 + q2)) op).toOuterMeasure =
          ((fsEval (RAMStmt.compileLoop (fun st => stepStmt.compileFS n st)
              (.lt (.reg regTrialI) (.reg regTrialLim)) rem r1.1) op).map
            fun (s2, c2, q2) => (s2, 3 + r1.2.1 + c2, r1.2.2 + q2)).toOuterMeasure := by
        intro r1; congr 1
        rw [fsEval_bind, PMF.map]
        congr 1; funext r2; rcases r2 with ⟨s2, c2, q2⟩; rw [fsEval_pure]; rfl
      have hcost3 : (RAMExpr.lt (.reg regTrialI) (.reg regTrialLim)).cost = 3 := rfl
      have hsucc : RAMStmt.compileLoop (fun st => stepStmt.compileFS n st)
          (.lt (.reg regTrialI) (.reg regTrialLim)) (rem + 1) u =
          (stepStmt.compileFS n u >>= fun (s₁, c₁, q₁) =>
            RAMStmt.compileLoop (fun st => stepStmt.compileFS n st)
              (.lt (.reg regTrialI) (.reg regTrialLim)) rem s₁ >>= fun (s₂, c₂, q₂) =>
              pure (s₂, 3 + c₁ + c₂, q₁ + q₂)) := by
        rw [RAMStmt.compileLoop_succ, hcost3]; split_ifs; rfl
      rw [hsucc, fsEval_bind]
      rcases h01 with h0 | h1
      · have hst0 : fsEval (stepStmt.compileFS n u) op =
            PMF.pure (u.setReg regTrialI (i + 1), 6, 0) := by
          dsimp only [stepStmt]
          rw [RAMStmt.compileFS_seq, fsEval_bind, homTrialSublinearProg_eval_acc0 op u h0,
            PMF.pure_bind, fsEval_bind, RAMStmt.compileFS_assign, fsEval_pure, PMF.pure_bind,
            fsEval_pure]
          simp [hI]
        rw [hst0, PMF.pure_bind, hstepBind (u.setReg regTrialI (i + 1), 6, 0),
          PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
        have hRec := ih (i + 1) (u.setReg regTrialI (i + 1)) (by omega)
          (by simp) (by simp [hL])
          ⟨by simp [hSt.regT_eq], by simp [hSt.regTestId_eq],
            by simp [hSt.arrK_eq], by simp [hSt.arrL_eq], by simp [hSt.arrGen_eq]⟩
          (Or.inl (by simp [h0]))
        have hne1 : (u.setReg regTrialI (i + 1)).regs regTestAcc ≠ 1 := by
          simp [h0]
        simp only [hne1, ↓reduceIte] at hRec
        simp only [h0, zero_ne_one, ↓reduceIte]
        exact ⟨by simpa [SGood] using hRec.1, by simpa [SBad] using hRec.2⟩
      · obtain ⟨f, hfEq, hfSpec⟩ := homTrialSublinearProg_eval_acc1 op sBase u hOS hSt h1
        have hst1 : fsEval (stepStmt.compileFS n u) op =
            (Probability.PMF.uniformOfFintype (Fin n)).bind (fun xU =>
              (Probability.PMF.uniformOfFintype (Fin n)).map fun xV =>
                let r := f xU xV
                (r.1.setReg regTrialI (i + 1), r.2.1 + 4, r.2.2)) := by
          dsimp only [stepStmt]
          rw [RAMStmt.compileFS_seq, fsEval_bind, hfEq, PMF.bind_bind]
          congr 1; funext xU
          rw [PMF.bind_map, PMF.map]
          congr 1; funext xV
          dsimp only [Function.comp_apply]
          rw [fsEval_bind, RAMStmt.compileFS_assign, fsEval_pure, PMF.pure_bind, fsEval_pure]
          simp only [RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.cost_const,
            RAMExpr.cost_reg, RAMExpr.cost_add, (hfSpec xU xV).2.1, hI, add_zero]
        rw [hst1, PMF.bind_bind]
        have hRecUV : ∀ xU xV : Fin n,
            let r := f xU xV
            let u' := r.1.setReg regTrialI (i + 1)
            let μ' := (fsEval (RAMStmt.compileLoop (fun st => stepStmt.compileFS n st)
              (.lt (.reg regTrialI) (.reg regTrialLim)) rem u' >>=
              fun (s2, c2, q2) => pure (s2, 3 + (r.2.1 + 4) + c2, r.2.2 + q2)) op).toOuterMeasure
            μ' SGood = (if Ψ ((monomialCodeEquiv K L hK).symm (xU.cast hprod.symm) *
                (monomialCodeEquiv K L hK).symm (xV.cast hprod.symm)) =
              op (Ψ ((monomialCodeEquiv K L hK).symm (xU.cast hprod.symm)))
                 (Ψ ((monomialCodeEquiv K L hK).symm (xV.cast hprod.symm)))
              then pGood ^ rem else 0) ∧
            μ' SBad = 0 := by
          intro xU xV
          have hs := hfSpec xU xV
          dsimp only
          rw [hstepBind ((f xU xV).1.setReg regTrialI (i + 1), (f xU xV).2.1 + 4, (f xU xV).2.2),
            PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
          have hR := ih (i + 1) ((f xU xV).1.setReg regTrialI (i + 1)) (by omega)
            (by simp) (by simp [hs.2.2.1, hL])
            ⟨by simp [hs.1.regT_eq],
              by simp [hs.1.regTestId_eq],
              by simp [hs.1.arrK_eq], by simp [hs.1.arrL_eq], by simp [hs.1.arrGen_eq]⟩
            (by simpa using hs.2.2.2.1)
          have hAccEq : ((f xU xV).1.setReg regTrialI (i + 1)).regs regTestAcc = 1 ↔
              Ψ ((monomialCodeEquiv K L hK).symm (xU.cast hprod.symm) *
                (monomialCodeEquiv K L hK).symm (xV.cast hprod.symm)) =
              op (Ψ ((monomialCodeEquiv K L hK).symm (xU.cast hprod.symm)))
                 (Ψ ((monomialCodeEquiv K L hK).symm (xV.cast hprod.symm))) := by
            rw [RAMState.setReg_regs_ne _ (by decide : regTestAcc ≠ regTrialI)]
            exact hs.2.2.2.2
          refine ⟨?_, by simpa [SBad] using hR.2⟩
          have h1' : (fsEval (RAMStmt.compileLoop (fun st => stepStmt.compileFS n st)
              (.lt (.reg regTrialI) (.reg regTrialLim)) rem
              ((f xU xV).1.setReg regTrialI (i + 1))) op).toOuterMeasure
              ((fun x : RAMState × ℕ × ℕ =>
                (x.1, 3 + ((f xU xV).2.1 + 4) + x.2.1, (f xU xV).2.2 + x.2.2)) ⁻¹' SGood) =
              (if ((f xU xV).1.setReg regTrialI (i + 1)).regs regTestAcc = 1
                then pGood ^ rem else 0) := by simpa [SGood] using hR.1
          rw [h1']
          by_cases hg : Ψ ((monomialCodeEquiv K L hK).symm (xU.cast hprod.symm) *
              (monomialCodeEquiv K L hK).symm (xV.cast hprod.symm)) =
            op (Ψ ((monomialCodeEquiv K L hK).symm (xU.cast hprod.symm)))
               (Ψ ((monomialCodeEquiv K L hK).symm (xV.cast hprod.symm)))
          · simp only [hAccEq.mpr hg, hg, ↓reduceIte]
          · simp only [show ¬ ((f xU xV).1.setReg regTrialI (i + 1)).regs regTestAcc = 1 from
              fun h => hg (hAccEq.mp h), hg, ↓reduceIte]
        simp only [h1, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
          have hInner : ∀ xU : Fin n,
              (Probability.PMF.uniformOfFintype (Fin n) xU) *
                (((Probability.PMF.uniformOfFintype (Fin n)).map fun xV =>
                    let r := f xU xV; (r.1.setReg regTrialI (i + 1), r.2.1 + 4, r.2.2)).bind
                  fun r1 => fsEval (RAMStmt.compileLoop (fun st => stepStmt.compileFS n st)
                    (.lt (.reg regTrialI) (.reg regTrialLim)) rem r1.1 >>=
                    fun (s2, c2, q2) => pure (s2, 3 + r1.2.1 + c2, r1.2.2 + q2)) op).toOuterMeasure
                  SGood =
              ((n : ENNReal) ^ 2)⁻¹ *
                ∑ xV : Fin n,
                  if Ψ ((monomialCodeEquiv K L hK).symm (xU.cast hprod.symm) *
                      (monomialCodeEquiv K L hK).symm (xV.cast hprod.symm)) =
                    op (Ψ ((monomialCodeEquiv K L hK).symm (xU.cast hprod.symm)))
                       (Ψ ((monomialCodeEquiv K L hK).symm (xV.cast hprod.symm)))
                  then pGood ^ rem else 0 := by
            intro xU
            rw [PMF.bind_map, PMF.toOuterMeasure_bind_apply, tsum_fintype]
            simp_rw [Function.comp_apply, (hRecUV xU _).1, Probability.PMF.uniformOfFintype_apply,
              Fintype.card_fin, ← Finset.mul_sum, ← mul_assoc, sq,
              ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne n)))
                (Or.inl (ENNReal.natCast_ne_top n))]
          simp_rw [hInner]
          rw [← Finset.mul_sum, ← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero,
            add_zero, Finset.sum_const, nsmul_eq_mul, hGoodCard, pow_succ']
          dsimp only [pGood]
          rw [div_eq_mul_inv, pow_one, ← sq, ← mul_assoc, mul_comm ((n : ENNReal) ^ 2)⁻¹]
          exact (pow_succ' _ rem).symm
        · rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun xU _ => ?_
          rw [PMF.bind_map, PMF.toOuterMeasure_bind_apply, tsum_fintype]
          simp_rw [Function.comp_apply, (hRecUV xU _).2, mul_zero, Finset.sum_const_zero, mul_zero]
  set sInit := (s.setReg regTrialLim R).setReg regTrialI 0
  have hRun : fsEval ((homLoopSublinearProg n R).compileFS n s) op =
      (fsEval (RAMStmt.compileLoop (fun st => stepStmt.compileFS n st)
        (.lt (.reg regTrialI) (.reg regTrialLim)) R sInit) op).map
        fun (s2, c2, q2) => (s2, 2 + (2 + (1 + c2)), q2) := by
    simp only [homLoopSublinearProg, forUpProg_eq]
    rw [RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_assign, fsEval_pure, PMF.pure_bind,
      fsEval_bind, RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_assign, fsEval_pure,
      PMF.pure_bind, fsEval_bind, RAMStmt.compileFS_whileBound, fsEval_bind]
    have hLim : (RAMExpr.reg regTrialLim).eval sInit = R := by
      simp [sInit]
    simp only [RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.cost_const, RAMExpr.cost_reg] at hLim ⊢
    rw [hLim, PMF.bind_bind, PMF.bind_bind, PMF.map]
    congr 1; funext r2; rcases r2 with ⟨s2, c2, q2⟩
    rw [fsEval_pure, PMF.pure_bind, fsEval_pure, PMF.pure_bind, fsEval_pure]
    dsimp only; simp only [zero_add]; rfl
  rw [hRun, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  have hMain := hloop R 0 sInit (Nat.zero_add R) (by simp [sInit])
    (by simp [sInit])
    ⟨by simp [sInit, hSt0.regT_eq],
      by simp [sInit, hSt0.regTestId_eq],
      by simp [sInit, hSt0.arrK_eq], by simp [sInit, hSt0.arrL_eq], by simp [sInit, hSt0.arrGen_eq]⟩
    (by simpa [sInit] using hAcc0)
  have hAccInit : sInit.regs regTestAcc = s.regs regTestAcc := by
    simp [sInit]
  rw [hAccInit] at hMain
  exact ⟨by simpa [SGood] using hMain.1, by simpa [SBad] using hMain.2⟩

end Papers.arxiv_2606_23162
