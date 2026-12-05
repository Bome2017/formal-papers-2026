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

public import Papers.arxiv_2606_23162.TestersOneSidedPrefix
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Sided FS-Model Testers for Abelian Groups and Subclasses (`Algorithm 1`, Section 4)

Implements Bshouty's one-sided FS-model testers (`Algorithm 1`, `Theorem \ref{kkdd}`, and the
repaired FS-model `Theorem \ref{kkdd2}`, `main.tex:222-325`) on top of `TestersOneSidedPrefix`:

1. `homTrialTableProg` and `homLoopTableProg`: `R = ⌈2 / ε⌉` independent uniform homomorphism
   trials checking `Ψ(x * y) = op (Ψ x) (Ψ y)` in `O((log n)²)` RAM steps and `1` query per trial.
2. `oneSidedTesterProg` and `oneSidedTester`: complete cost-enforced Oracle RAM Algorithm 1
   compiled into `FSTester n`.
3. `oneSidedAbelianTester_spec` (`Theorem \ref{kkdd}`), `oneSidedSubclassTester_spec` (repaired
   FS-model `Theorem \ref{kkdd2}`), and certified corollaries for `rankAtMostClass`, `cyclicClass`,
   `pGroupClass`, and `vectorSpaceClass`.

## Main definitions

* `homTrialTableProg`, `homLoopTableProg`, `homTrialTableStepBound`.
* `oneSidedTesterProg`, `oneSidedTester`, `oneSidedStepBound`, `oneSidedQueryBound`.

## Main results

* `oneSidedAbelianTester_spec` (`Theorem \ref{kkdd}`).
* `oneSidedSubclassTester_spec` (repaired FS-model `Theorem \ref{kkdd2}`).
* `oneSidedTester_rankAtMost`, `oneSidedTester_cyclic`, `oneSidedTester_pGroup`,
  `oneSidedTester_vectorSpace`.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib

/-! ### Randomized Table-Lookup Homomorphism Check (`homTrialTableProg`, `homLoopTableProg`) -/

/-- One uniform homomorphism trial in Algorithm 1 (`main.tex:284-285`): when `regTestAcc ≠ 0`,
draws `(u, v) ~ Unif(Fin n × Fin n)`, computes `w = u * v` in `Γ(K, L)` via `monomialMulProg`,
queries `op (Ψ u) (Ψ v)` (1 Cayley-table query), and sets `regTestAcc := 0` on mismatch. -/
def homTrialTableProg (n : ℕ) : RAMStmt :=
  .ite (.reg regTestAcc)
    (ramSeq
      [ .rand regU (.const (n - 1)),
        .rand regV (.const (n - 1)),
        decodeCodeProg arrX regU,
        decodeCodeProg arrY regV,
        monomialMulProg,
        encodeCodeProg arrZ regW,
        .oracleMul regProd (.load arrPsi (.reg regU)) (.load arrPsi (.reg regV)),
        .ite (.eq (.load arrPsi (.reg regW)) (.reg regProd))
          .skip (.assign regTestAcc (.const 0)) ])
    .skip

/-- `R` independent homomorphism trials in Algorithm 1 (`main.tex:284-285`). -/
def homLoopTableProg (n R : ℕ) : RAMStmt :=
  forUpProg regTrialI regTrialLim (.const R) (homTrialTableProg n)

/-- Step bound per table-lookup homomorphism trial (`O((log n)²)` steps). -/
@[expose]
def homTrialTableStepBound (n : ℕ) : ℕ :=
  25 * (Nat.log 2 n + 1) ^ 2 + 75 * Nat.log 2 n + 100

private theorem homTrialTableBody_pure_cost {n : ℕ} (s : RAMState) (hOS : OSValid n s) :
    let pPure := ramSeq
      [ decodeCodeProg arrX regU,
        decodeCodeProg arrY regV,
        monomialMulProg,
        encodeCodeProg arrZ regW ]
    let res := pPure.execPure s
    res.1.regs regT = s.regs regT ∧
    res.1.regs regTestAcc = s.regs regTestAcc ∧
    res.1.regs regTrialI = s.regs regTrialI ∧
    res.1.regs regTrialLim = s.regs regTrialLim ∧
    res.1.regs regU = s.regs regU ∧
    res.1.regs regV = s.regs regV ∧
    res.1.arrs arrK = s.arrs arrK ∧
    res.1.arrs arrL = s.arrs arrL ∧
    res.1.arrs arrGen = s.arrs arrGen ∧
    res.1.arrs arrPsi = s.arrs arrPsi ∧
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
  have hseq : (ramSeq
      [ decodeCodeProg arrX regU,
        decodeCodeProg arrY regV,
        monomialMulProg,
        encodeCodeProg arrZ regW ]).execPure s =
      (r4.1, r1.2 + (r2.2 + (r3.2 + r4.2))) := rfl
  dsimp only
  rw [hseq]; dsimp only
  have hreg : ∀ r, r ≠ regW → (r < 10 ∨ 15 ≤ r) → (r < 162 ∨ 167 ≤ r) → r4.1.regs r = s.regs r := by
    intro r hW h10 h162
    have : regCodeRem = 162 := rfl; have : regCodeI = 163 := rfl; have : regCodeILim = 164 := rfl
    have : regCodeStride = 165 := rfl; have : regCodeAcc = 166 := rfl
    rw [he4.2.2.1 r hW (by omega) (by omega) (by omega) (by omega), hM.2.1 r h10,
      hd2.2.2.1 r (by omega) (by omega) (by omega), hd1.2.2.1 r (by omega) (by omega) (by omega)]
  have harr : ∀ a, a ≠ arrX → a ≠ arrY → a ≠ arrZ → r4.1.arrs a = s.arrs a := by
    intro a hX hY hZ
    rw [he4.2.1, hM.2.2.1 a hZ, hd2.2.1 a hY, hd1.2.1 a hX]
  have hsq : (t + 1) ^ 2 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  rw [hr1T] at hd2; rw [hr3T] at he4
  refine ⟨hreg regT (by decide) (Or.inl (by decide)) (Or.inl (by decide)),
    hreg regTestAcc (by decide) (Or.inr (by decide)) (Or.inl (by decide)),
    hreg regTrialI (by decide) (Or.inr (by decide)) (Or.inr (by decide)),
    hreg regTrialLim (by decide) (Or.inr (by decide)) (Or.inr (by decide)),
    hreg regU (by decide) (Or.inr (by decide)) (Or.inr (by decide)),
    hreg regV (by decide) (Or.inr (by decide)) (Or.inr (by decide)),
    harr arrK (by decide) (by decide) (by decide),
    harr arrL (by decide) (by decide) (by decide),
    harr arrGen (by decide) (by decide) (by decide),
    harr arrPsi (by decide) (by decide) (by decide),
    by have := hM.2.2.2; have := hd1.2.2.2; have := hd2.2.2.2; have := he4.2.2.2; omega⟩

private theorem homTrialTableBody_pure_w {n : ℕ} (s : RAMState) (hOS : OSValid n s)
    (u v : Fin n) (hu : s.regs regU = u.val) (hv : s.regs regV = v.val) :
    let pPure := ramSeq
      [ decodeCodeProg arrX regU,
        decodeCodeProg arrY regV,
        monomialMulProg,
        encodeCodeProg arrZ regW ]
    let t := s.regs regT
    let K : Fin t → ℕ := fun i => s.arrs arrK i.val
    let L : Fin t → Fin t → ℕ := fun i j => s.arrs arrL (i.val * t + j.val)
    let hK : ∀ i, 0 < K i := fun i =>
      Nat.lt_of_lt_of_le (by decide : 0 < 2) (hOS.2.1 i.val i.isLt)
    let hprod : ∏ i : Fin t, K i = n := hOS.toData.2.2.1
    let x := (monomialCodeEquiv K L hK).symm (u.cast hprod.symm)
    let y := (monomialCodeEquiv K L hK).symm (v.cast hprod.symm)
    (pPure.execPure s).1.regs regW = (monomialCodeEquiv K L hK (x * y)).val := by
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
  have hseq : (ramSeq
      [ decodeCodeProg arrX regU,
        decodeCodeProg arrY regV,
        monomialMulProg,
        encodeCodeProg arrZ regW ]).execPure s =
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

private theorem homLoopTableProg_support_bounds {n : ℕ} [NeZero n] (R : ℕ) (s₀ : RAMState)
    (hAcc0 : s₀.regs regTestAcc = 0 ∨ (s₀.regs regTestAcc = 1 ∧ OSValid n s₀)) :
    ∀ res ∈ ((homLoopTableProg n R).compileFS n s₀).support,
      (res.1.regs regTestAcc = 0 ∨ (res.1.regs regTestAcc = 1 ∧ OSValid n res.1)) ∧
      res.2.1 ≤ 9 + R * (homTrialTableStepBound n + 7) ∧
      res.2.2 ≤ R := by
  let Inv (_ : ℕ) (u : RAMState) : Prop :=
    u.regs regTestAcc = 0 ∨ (u.regs regTestAcc = 1 ∧ OSValid n u)
  intro res hres
  have hL := (fsSupportModel n).of_forUp (by decide : regTrialI ≠ regTrialLim) (.const R)
    (homTrialTableProg n) s₀ Inv (homTrialTableStepBound n) 1
    (by
      rcases hAcc0 with h0 | ⟨h1, hOS⟩
      · exact Or.inl (by simp [h0])
      · refine Or.inr ⟨by simp [h1], ?_⟩
        have hT : ((s₀.setReg regTrialLim (RAMExpr.eval s₀ (.const R))).setReg regTrialI 0).regs
            regT = s₀.regs regT := by simp
        refine ⟨by rw [hT]; exact hOS.1, fun i hi => by rw [hT] at hi; simpa using hOS.2.1 i hi,
          by rw [hT]; simpa using hOS.2.2.1,
          fun i hi j hji => by rw [hT] at hi ⊢; simpa using hOS.2.2.2.1 i hi j hji,
          fun i hi j hj hij => by rw [hT] at hi hj ⊢; simpa using hOS.2.2.2.2.1 i hi j hj hij,
          fun i hi => by rw [hT] at hi; simpa using hOS.2.2.2.2.2 i hi⟩)
    (fun i u r _ hI hL hInv hr => by
      simp only [fsSupportModel_mem, homTrialTableProg] at hr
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
        have hOSuv : OSValid n uUV := by
          have hT : uUV.regs regT = u.regs regT := by simp [uUV]
          refine ⟨by rw [hT]; exact hOS.1,
            fun j hj => by rw [hT] at hj; simpa [uUV] using hOS.2.1 j hj,
            by rw [hT]; simpa [uUV] using hOS.2.2.1,
            fun j hj k hkj => by rw [hT] at hj ⊢; simpa [uUV] using hOS.2.2.2.1 j hj k hkj,
            fun j hj k hk hjk => by
              rw [hT] at hj hk ⊢; simpa [uUV] using hOS.2.2.2.2.1 j hj k hk hjk,
            fun j hj => by rw [hT] at hj; simpa [uUV] using hOS.2.2.2.2.2 j hj⟩
        let pPure := ramSeq
          [ decodeCodeProg arrX regU, decodeCodeProg arrY regV,
            monomialMulProg, encodeCodeProg arrZ regW ]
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
        have hPureSpec := homTrialTableBody_pure_cost uUV hOSuv
        have hPureEq : (sp4, cp1 + (cp2 + (cp3 + cp4))) = pPure.execPure uUV := by
          simp only [hsp4, hsp3, hsp2, hsp1, hcp4, hcp3, hcp2, hcp1, pPure, ramSeq_cons_cons,
            ramSeq_singleton, RAMStmt.execPure_seq, uUV]
        obtain ⟨sp5, cp5, qp5, sr5, cr5, qr5, hMul, hEnd, hE5⟩ :=
          (fsSupportModel n).of_seq _ _ _ _ hT4
        simp only [Prod.mk.injEq] at hE5; obtain ⟨rfl, rfl, rfl⟩ := hE5
        simp only [fsSupportModel_mem] at hMul hEnd
        rw [RAMStmt.compileFS_oracleMul] at hMul
        simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
          OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hMul
        rcases hMul with ⟨ans, _, rfl, rfl, rfl⟩
        have hEndPure : (RAMStmt.ite (.eq (.load arrPsi (.reg regW)) (.reg regProd)) .skip
            (.assign regTestAcc (.const 0))).IsPure := ⟨trivial, trivial⟩
        rw [RAMStmt.compileFS_pure hEndPure] at hEnd
        simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hEnd
        obtain ⟨rfl, rfl, rfl⟩ := hEnd
        have hsp4_T : sp4.regs regT = u.regs regT := by
          rw [congrArg (fun x => x.1.regs regT) hPureEq, hPureSpec.1]
          simp [uUV]
        have hsp4_Acc : sp4.regs regTestAcc = 1 := by
          rw [congrArg (fun x => x.1.regs regTestAcc) hPureEq, hPureSpec.2.1]
          simp [uUV, hAcc1]
        have hsp4_I : sp4.regs regTrialI = i := by
          rw [congrArg (fun x => x.1.regs regTrialI) hPureEq, hPureSpec.2.2.1]
          simp [uUV, hI]
        have hsp4_L : sp4.regs regTrialLim = RAMExpr.eval s₀ (.const R) := by
          rw [congrArg (fun x => x.1.regs regTrialLim) hPureEq, hPureSpec.2.2.2.1]
          simp [uUV, hL]
        have hsp4_K : sp4.arrs arrK = u.arrs arrK := by
          rw [congrArg (fun x => x.1.arrs arrK) hPureEq, hPureSpec.2.2.2.2.2.2.1]
          simp [uUV]
        have hsp4_L' : sp4.arrs arrL = u.arrs arrL := by
          rw [congrArg (fun x => x.1.arrs arrL) hPureEq, hPureSpec.2.2.2.2.2.2.2.1]
          simp [uUV]
        have hsp4_G : sp4.arrs arrGen = u.arrs arrGen := by
          rw [congrArg (fun x => x.1.arrs arrGen) hPureEq, hPureSpec.2.2.2.2.2.2.2.2.1]
          simp [uUV]
        have hPureC : cp1 + (cp2 + (cp3 + cp4)) ≤
            25 * (Nat.log 2 n + 1) ^ 2 + 75 * Nat.log 2 n + 50 := by
          have h2 := congrArg Prod.snd hPureEq
          dsimp only at h2
          rw [h2]; exact hPureSpec.2.2.2.2.2.2.2.2.2.2
        have hEndEval :
            let stF := ((RAMStmt.ite (.eq (.load arrPsi (.reg regW)) (.reg regProd)) .skip
              (.assign regTestAcc (.const 0))).execPure (sp4.setReg regProd ans.val))
            stF.1.regs regTrialI = i ∧ stF.1.regs regTrialLim = RAMExpr.eval s₀ (.const R) ∧
            Inv (i + 1) (stF.1.setReg regTrialI (i + 1)) ∧ stF.2 ≤ 10 := by
          simp only [RAMStmt.execPure_skip, RAMStmt.execPure_assign, RAMStmt.execPure_ite,
            RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_eq]
          split_ifs
          · refine ⟨by simp [hsp4_I], by simp [hsp4_L],
              Or.inr ⟨by simp [hsp4_Acc], ?_⟩, by dsimp only; omega⟩
            have hTf : ((sp4.setReg regProd ans.val).setReg regTrialI (i + 1)).regs regT =
                u.regs regT := by simp [hsp4_T]
            refine ⟨by rw [hTf]; exact hOS.1,
              fun j hj => by rw [hTf] at hj; simp [hsp4_K, hOS.2.1 j hj],
              by rw [hTf]; simp [hsp4_K, hOS.2.2.1],
              fun j hj k hkj => by
                rw [hTf] at hj ⊢; simp [hsp4_L', hsp4_K, hOS.2.2.2.1 j hj k hkj],
              fun j hj k hk hjk => by
                rw [hTf] at hj hk ⊢; simp [hsp4_L', hOS.2.2.2.2.1 j hj k hk hjk],
              fun j hj => by rw [hTf] at hj; simp [hsp4_G, hOS.2.2.2.2.2 j hj]⟩
          · refine ⟨by simp [hsp4_I],
              by simp [hsp4_L],
              Or.inl (by simp), by dsimp only; omega⟩
        dsimp only at hEndEval ⊢
        refine ⟨hEndEval.1, hEndEval.2.1, hEndEval.2.2.1, ?_, by omega⟩
        simp only [RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load,
          homTrialTableStepBound]
        omega
      · simp only [fsSupportModel_mem] at hB
        rw [RAMStmt.compileFS_skip] at hB
        simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hB
        obtain ⟨hStB, hCB, hQB⟩ := hB
        have h0 : u.regs regTestAcc = 0 := by simpa using hc
        refine ⟨by rw [hStB]; exact hI, by rw [hStB]; exact hL,
          Or.inl (by rw [hStB]; simp [h0]),
          by rw [hCB]; simp only [RAMExpr.cost_reg, homTrialTableStepBound]; omega,
          by rw [hQB]; dsimp only; omega⟩)
    hres
  simp only [RAMExpr.eval_const, RAMExpr.cost_const] at hL
  exact ⟨hL.2.2.1, by omega, by omega⟩

private structure TableTrialState (n : ℕ) (sBase s : RAMState) : Prop where
  regT_eq : s.regs regT = sBase.regs regT
  arrK_eq : s.arrs arrK = sBase.arrs arrK
  arrL_eq : s.arrs arrL = sBase.arrs arrL
  arrGen_eq : s.arrs arrGen = sBase.arrs arrGen
  arrPsi_eq : s.arrs arrPsi = sBase.arrs arrPsi

private theorem tableTrialState_osValid {n : ℕ} {sBase s : RAMState}
    (hOS : OSValid n sBase) (hSt : TableTrialState n sBase s) : OSValid n s := by
  refine ⟨by rw [hSt.regT_eq]; exact hOS.1,
    fun i hi => by rw [hSt.regT_eq] at hi; rw [hSt.arrK_eq]; exact hOS.2.1 i hi,
    by rw [hSt.regT_eq, hSt.arrK_eq]; exact hOS.2.2.1,
    fun i hi j hji => by
      rw [hSt.regT_eq] at hi ⊢; rw [hSt.arrL_eq, hSt.arrK_eq]; exact hOS.2.2.2.1 i hi j hji,
    fun i hi j hj hij => by
      rw [hSt.regT_eq] at hi hj ⊢; rw [hSt.arrL_eq]; exact hOS.2.2.2.2.1 i hi j hj hij,
    fun i hi => by rw [hSt.regT_eq] at hi; rw [hSt.arrGen_eq]; exact hOS.2.2.2.2.2 i hi⟩

private theorem homTrialTableProg_eval_acc0 {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (s : RAMState) (h0 : s.regs regTestAcc = 0) :
    fsEval ((homTrialTableProg n).compileFS n s) op = PMF.pure (s, 2, 0) := by
  have hc : ¬ (RAMExpr.reg regTestAcc).eval s ≠ 0 := by simp [h0]
  rw [homTrialTableProg, RAMStmt.compileFS_ite]
  split_ifs
  rw [RAMStmt.compileFS_skip, fsEval_bind, fsEval_pure, PMF.pure_bind, fsEval_pure]
  rfl

private theorem unifFin_pred_map_finCongr (n : ℕ) [NeZero n] :
    (ProbComp.eval (ProbComp.unifFin (n - 1))).map (finCongr (Nat.sub_add_cancel (NeZero.pos n))) =
      Probability.PMF.uniformOfFintype (Fin n) := by
  rw [ProbComp.eval_unifFin]
  exact Probability.PMF.uniformOfFintype_map_equiv (finCongr (Nat.sub_add_cancel (NeZero.pos n)))

private theorem homTrialTableProg_eval_acc1 {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (sBase s : RAMState) (hOS : OSValid n sBase)
    (hPsiLt : ∀ c < n, sBase.arrs arrPsi c < n)
    (hSt : TableTrialState n sBase s) (h1 : s.regs regTestAcc = 1) :
    let t := sBase.regs regT
    let K : Fin t → ℕ := fun i => sBase.arrs arrK i.val
    let L : Fin t → Fin t → ℕ := fun i j => sBase.arrs arrL (i.val * t + j.val)
    let hK : ∀ i, 0 < K i := fun i =>
      Nat.lt_of_lt_of_le (by decide : 0 < 2) (hOS.2.1 i.val i.isLt)
    let hprod : ∏ i : Fin t, K i = n := hOS.toData.2.2.1
    let Ψ : MonomialGroup K L hK → Fin n := fun x =>
      ⟨sBase.arrs arrPsi (monomialCodeEquiv K L hK x).val,
        hPsiLt _ (hprod ▸ (monomialCodeEquiv K L hK x).isLt)⟩
    ∃ f : Fin n → Fin n → RAMState × ℕ × ℕ,
      fsEval ((homTrialTableProg n).compileFS n s) op =
        (Probability.PMF.uniformOfFintype (Fin n)).bind (fun u =>
          (Probability.PMF.uniformOfFintype (Fin n)).map (fun v => f u v)) ∧
      ∀ u v : Fin n,
        let st := (f u v).1
        let x := (monomialCodeEquiv K L hK).symm (u.cast hprod.symm)
        let y := (monomialCodeEquiv K L hK).symm (v.cast hprod.symm)
        TableTrialState n sBase st ∧
        st.regs regTrialI = s.regs regTrialI ∧
        st.regs regTrialLim = s.regs regTrialLim ∧
        (st.regs regTestAcc = 0 ∨ st.regs regTestAcc = 1) ∧
        (st.regs regTestAcc = 1 ↔ Ψ (x * y) = op (Ψ x) (Ψ y)) := by
  intro t K L hK hprod Ψ
  have hc : (RAMExpr.reg regTestAcc).eval s ≠ 0 := by simp [h1]
  let pPure := ramSeq
    [ decodeCodeProg arrX regU, decodeCodeProg arrY regV,
      monomialMulProg, encodeCodeProg arrZ regW ]
  let pEnd : RAMStmt :=
    .ite (.eq (.load arrPsi (.reg regW)) (.reg regProd)) .skip (.assign regTestAcc (.const 0))
  have hpEnd : pEnd.IsPure := ⟨trivial, trivial⟩
  let stepUV : Fin n → Fin n → RAMState × ℕ × ℕ := fun u v =>
    let uUV := (s.setReg regU u.val).setReg regV v.val
    let rP := pPure.execPure uUV
    let ans := op ⟨rP.1.arrs arrPsi (rP.1.regs regU) % n, Nat.mod_lt _ (NeZero.pos n)⟩
                  ⟨rP.1.arrs arrPsi (rP.1.regs regV) % n, Nat.mod_lt _ (NeZero.pos n)⟩
    let rE := pEnd.execPure (rP.1.setReg regProd ans.val)
    (rE.1, 1 + (2 + (2 + (rP.2 + (5 + rE.2)))), 1)
  refine ⟨stepUV, ?_, ?_⟩
  · have hPureSeq : ∀ u1 : RAMState,
        fsEval ((RAMStmt.seq (decodeCodeProg arrX regU)
          (RAMStmt.seq (decodeCodeProg arrY regV)
            (RAMStmt.seq monomialMulProg
              (RAMStmt.seq (encodeCodeProg arrZ regW)
                (RAMStmt.seq (.oracleMul regProd (.load arrPsi (.reg regU))
                    (.load arrPsi (.reg regV)))
                  pEnd))))).compileFS n u1) op =
        let rP := pPure.execPure u1
        let ans := op ⟨rP.1.arrs arrPsi (rP.1.regs regU) % n, Nat.mod_lt _ (NeZero.pos n)⟩
                      ⟨rP.1.arrs arrPsi (rP.1.regs regV) % n, Nat.mod_lt _ (NeZero.pos n)⟩
        let rE := pEnd.execPure (rP.1.setReg regProd ans.val)
        PMF.pure (rE.1, rP.2 + (5 + rE.2), 1) := by
      intro u1
      rw [RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_pure (decodeCodeProg_isPure _ _),
        fsEval_pure, PMF.pure_bind, fsEval_bind,
        RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_pure (decodeCodeProg_isPure _ _),
        fsEval_pure, PMF.pure_bind, fsEval_bind,
        RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_pure monomialMulProg_isPure,
        fsEval_pure, PMF.pure_bind, fsEval_bind,
        RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_pure (encodeCodeProg_isPure _ _),
        fsEval_pure, PMF.pure_bind, fsEval_bind,
        RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_oracleMul, fsEval_bind,
        fsEval_query, PMF.pure_bind, fsEval_pure, PMF.pure_bind, fsEval_bind,
        RAMStmt.compileFS_pure hpEnd, fsEval_pure, PMF.pure_bind,
        fsEval_pure, PMF.pure_bind, fsEval_pure, PMF.pure_bind, fsEval_pure,
        PMF.pure_bind, fsEval_pure, PMF.pure_bind, fsEval_pure]
      simp only [pPure, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_seq,
        RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.cost_reg, RAMExpr.cost_load]
      congr 1; exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
    have hbind : fsEval ((homTrialTableProg n).compileFS n s) op =
        (ProbComp.eval (ProbComp.unifFin (n - 1))).bind fun u0 =>
          (ProbComp.eval (ProbComp.unifFin (n - 1))).map fun v0 =>
            stepUV (finCongr (Nat.sub_add_cancel (NeZero.pos n)) u0)
                   (finCongr (Nat.sub_add_cancel (NeZero.pos n)) v0) := by
      rw [homTrialTableProg, RAMStmt.compileFS_ite]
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
      rw [fsEval_pure, PMF.pure_bind, fsEval_bind, hPureSeq]
      simp only [RAMExpr.cost_const, RAMExpr.cost_reg]
      rw [PMF.pure_bind, fsEval_pure, PMF.pure_bind, fsEval_pure, PMF.pure_bind, fsEval_pure]
      rfl
    rw [hbind, ← unifFin_pred_map_finCongr n, PMF.bind_map]
    congr 1; funext u0
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp]; rfl
  · intro u v
    set uUV := (s.setReg regU u.val).setReg regV v.val
    have hOSuv : OSValid n uUV := by
      have hStUV : TableTrialState n sBase uUV :=
        ⟨by simp [uUV, hSt.regT_eq], by simp [uUV, hSt.arrK_eq],
          by simp [uUV, hSt.arrL_eq], by simp [uUV, hSt.arrGen_eq], by simp [uUV, hSt.arrPsi_eq]⟩
      exact tableTrialState_osValid hOS hStUV
    have hPC := homTrialTableBody_pure_cost uUV hOSuv
    have hPW := homTrialTableBody_pure_w uUV hOSuv u v
      (by simp [uUV]) (by simp [uUV])
    set rP := pPure.execPure uUV
    have hrPU : rP.1.regs regU = u.val := by
      rw [hPC.2.2.2.2.1]; simp [uUV]
    have hrPV : rP.1.regs regV = v.val := by
      rw [hPC.2.2.2.2.2.1]; simp [uUV]
    have hrPPsi : rP.1.arrs arrPsi = sBase.arrs arrPsi := by
      rw [hPC.2.2.2.2.2.2.2.2.2.1]; simp [uUV, hSt.arrPsi_eq]
    have hrPT : rP.1.regs regT = t := by
      rw [hPC.1]; simp [uUV, hSt.regT_eq, t]
    have hrPK : rP.1.arrs arrK = sBase.arrs arrK := by
      rw [hPC.2.2.2.2.2.2.1]; simp [uUV, hSt.arrK_eq]
    have hrPL : rP.1.arrs arrL = sBase.arrs arrL := by
      rw [hPC.2.2.2.2.2.2.2.1]; simp [uUV, hSt.arrL_eq]
    have hrPG : rP.1.arrs arrGen = sBase.arrs arrGen := by
      rw [hPC.2.2.2.2.2.2.2.2.1]; simp [uUV, hSt.arrGen_eq]
    have hrPAcc : rP.1.regs regTestAcc = 1 := by
      rw [hPC.2.1]; simp [uUV, h1]
    have hrPI : rP.1.regs regTrialI = s.regs regTrialI := by
      rw [hPC.2.2.1]; simp [uUV]
    have hrPLim : rP.1.regs regTrialLim = s.regs regTrialLim := by
      rw [hPC.2.2.2.1]; simp [uUV]
    have hrPW_eq : rP.1.regs regW =
        (monomialCodeEquiv K L hK
          ((monomialCodeEquiv K L hK).symm (u.cast hprod.symm) *
           (monomialCodeEquiv K L hK).symm (v.cast hprod.symm))).val := by
      have hStUV_T : uUV.regs regT = t := by simp [uUV, hSt.regT_eq, t]
      have hStUV_K : uUV.arrs arrK = sBase.arrs arrK := by simp [uUV, hSt.arrK_eq]
      have hStUV_L : uUV.arrs arrL = sBase.arrs arrL := by simp [uUV, hSt.arrL_eq]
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
      refine hPW.trans (heq_w _ t hStUV_T _ K _ L _ hK hOSuv.toData.2.2.1 hprod
        (fun i => congrFun hStUV_K i.val)
        (fun i j => by
          have hidx : i.val * uUV.regs regT + j.val =
              (i.cast hStUV_T).val * t + (j.cast hStUV_T).val := by simp [hStUV_T]
          dsimp only [L]; rw [hidx, hStUV_L]))
    set x := (monomialCodeEquiv K L hK).symm (u.cast hprod.symm)
    set y := (monomialCodeEquiv K L hK).symm (v.cast hprod.symm)
    have hΨx : (⟨rP.1.arrs arrPsi (rP.1.regs regU) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) =
        Ψ x := by
      apply Fin.ext; dsimp only [Ψ]
      have hcodeX : (monomialCodeEquiv K L hK x).val = u.val := by simp [x]
      rw [hrPPsi, hrPU, hcodeX, Nat.mod_eq_of_lt (hPsiLt u.val u.isLt)]
    have hΨy : (⟨rP.1.arrs arrPsi (rP.1.regs regV) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) =
        Ψ y := by
      apply Fin.ext; dsimp only [Ψ]
      have hcodeY : (monomialCodeEquiv K L hK y).val = v.val := by simp [y]
      rw [hrPPsi, hrPV, hcodeY, Nat.mod_eq_of_lt (hPsiLt v.val v.isLt)]
    have hΨxy_val : rP.1.arrs arrPsi (rP.1.regs regW) = (Ψ (x * y)).val := by
      rw [hrPPsi, hrPW_eq]
    have hcondEq : (RAMExpr.eq (.load arrPsi (.reg regW)) (.reg regProd)).eval
        (rP.1.setReg regProd (op (Ψ x) (Ψ y)).val) =
        if (Ψ (x * y)).val = (op (Ψ x) (Ψ y)).val then 1 else 0 := by
      simp only [RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_eq, RAMState.setReg_arrs,
        RAMState.setReg_regs_ne _ (by decide : regW ≠ regProd), RAMState.setReg_regs_same,
        hΨxy_val]
    have hstepEq : stepUV u v =
        let rE := pEnd.execPure (rP.1.setReg regProd (op (Ψ x) (Ψ y)).val)
        (rE.1, 1 + (2 + (2 + (rP.2 + (5 + rE.2)))), 1) := by
      dsimp only [stepUV]; rw [hΨx, hΨy]
    rw [hstepEq]; simp only [pEnd, RAMStmt.execPure_skip, RAMStmt.execPure_assign,
                    RAMStmt.execPure_ite]
    rw [hcondEq]
    by_cases hEq : (Ψ (x * y)).val = (op (Ψ x) (Ψ y)).val
    · simp only [hEq, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
      refine ⟨⟨by simp [hrPT, t], by simp [hrPK], by simp [hrPL], by simp [hrPG],
        by simp [hrPPsi]⟩, by simp [hrPI],
        by simp [hrPLim], Or.inr (by simp [hrPAcc]),
        by simp [hrPAcc, Fin.ext hEq]⟩
    · simp only [hEq, ↓reduceIte, ne_eq, not_true_eq_false]
      have hne : Ψ (x * y) ≠ op (Ψ x) (Ψ y) := fun h => hEq (congrArg Fin.val h)
      refine ⟨⟨by simp [hrPT, t], by simp [hrPK], by simp [hrPL],
        by simp [hrPG], by simp [hrPPsi]⟩,
        by simp [hrPI],
        by simp [hrPLim], Or.inl (by simp),
        by simp [hne]⟩

private theorem homLoopTableProg_prob {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (R : ℕ) (sBase : RAMState) (hOS : OSValid n sBase)
    (hPsiLt : ∀ c < n, sBase.arrs arrPsi c < n)
    (hAcc0 : sBase.regs regTestAcc = 0 ∨ sBase.regs regTestAcc = 1) :
    let t := sBase.regs regT
    let K : Fin t → ℕ := fun i => sBase.arrs arrK i.val
    let L : Fin t → Fin t → ℕ := fun i j => sBase.arrs arrL (i.val * t + j.val)
    let hK : ∀ i, 0 < K i := fun i =>
      Nat.lt_of_lt_of_le (by decide : 0 < 2) (hOS.2.1 i.val i.isLt)
    let hprod : ∏ i : Fin t, K i = n := hOS.toData.2.2.1
    let Ψ : MonomialGroup K L hK → Fin n := fun x =>
      ⟨sBase.arrs arrPsi (monomialCodeEquiv K L hK x).val,
        hPsiLt _ (hprod ▸ (monomialCodeEquiv K L hK x).isLt)⟩
    let goodCnt : ℕ :=
      (Finset.univ.filter fun p : MonomialGroup K L hK × MonomialGroup K L hK =>
        Ψ (p.1 * p.2) = op (Ψ p.1) (Ψ p.2)).card
    let pGood : ENNReal := (goodCnt : ENNReal) / ((n : ENNReal) ^ 2)
    (fsEval ((homLoopTableProg n R).compileFS n sBase) op).toOuterMeasure
      {r | r.1.regs regTestAcc = 1 ∧ TableTrialState n sBase r.1} =
      (if sBase.regs regTestAcc = 1 then pGood ^ R else 0) ∧
    (fsEval ((homLoopTableProg n R).compileFS n sBase) op).toOuterMeasure
      {r | r.1.regs regTestAcc ≠ 0 ∧ ¬ (r.1.regs regTestAcc = 1 ∧ TableTrialState n sBase r.1)} =
      0 := by
  intro t K L hK hprod Ψ goodCnt pGood
  let stepStmt : RAMStmt :=
    .seq (homTrialTableProg n) (.assign regTrialI (.add (.reg regTrialI) (.const 1)))
  let SGood : Set (RAMState × ℕ × ℕ) := {r | r.1.regs regTestAcc = 1 ∧ TableTrialState n sBase r.1}
  let SBad : Set (RAMState × ℕ × ℕ) :=
    {r | r.1.regs regTestAcc ≠ 0 ∧ ¬ (r.1.regs regTestAcc = 1 ∧ TableTrialState n sBase r.1)}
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
      TableTrialState n sBase u → (u.regs regTestAcc = 0 ∨ u.regs regTestAcc = 1) →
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
        rw [RAMStmt.compileLoop_succ, hcost3]
        split_ifs; rfl
      rw [hsucc, fsEval_bind]
      rcases h01 with h0 | h1
      · have hst0 : fsEval (stepStmt.compileFS n u) op =
            PMF.pure (u.setReg regTrialI (i + 1), 6, 0) := by
          dsimp only [stepStmt]
          rw [RAMStmt.compileFS_seq, fsEval_bind, homTrialTableProg_eval_acc0 op u h0,
            PMF.pure_bind, fsEval_bind, RAMStmt.compileFS_assign, fsEval_pure, PMF.pure_bind,
            fsEval_pure]
          simp [hI]
        rw [hst0, PMF.pure_bind, hstepBind (u.setReg regTrialI (i + 1), 6, 0),
          PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
        have hRec := ih (i + 1) (u.setReg regTrialI (i + 1)) (by omega)
          (by simp) (by simp [hL])
          ⟨by simp [hSt.regT_eq], by simp [hSt.arrK_eq], by simp [hSt.arrL_eq],
            by simp [hSt.arrGen_eq], by simp [hSt.arrPsi_eq]⟩
          (Or.inl (by simp [h0]))
        have hne1 : (u.setReg regTrialI (i + 1)).regs regTestAcc ≠ 1 := by
          simp [h0]
        simp only [hne1, ↓reduceIte] at hRec
        simp only [h0, zero_ne_one, ↓reduceIte]
        exact ⟨by simpa [SGood] using hRec.1, by simpa [SBad] using hRec.2⟩
      · obtain ⟨f, hfEq, hfSpec⟩ := homTrialTableProg_eval_acc1 op sBase u hOS hPsiLt hSt h1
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
            ⟨by simp [hs.1.regT_eq], by simp [hs.1.arrK_eq],
              by simp [hs.1.arrL_eq], by simp [hs.1.arrGen_eq], by simp [hs.1.arrPsi_eq]⟩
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
  set sInit := (sBase.setReg regTrialLim R).setReg regTrialI 0
  have hRun : fsEval ((homLoopTableProg n R).compileFS n sBase) op =
      (fsEval (RAMStmt.compileLoop (fun st => stepStmt.compileFS n st)
        (.lt (.reg regTrialI) (.reg regTrialLim)) R sInit) op).map
        fun (s2, c2, q2) => (s2, 2 + (2 + (1 + c2)), q2) := by
    simp only [homLoopTableProg, forUpProg_eq]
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
    ⟨by simp [sInit], by simp [sInit], by simp [sInit],
      by simp [sInit], by simp [sInit]⟩
    (by simpa [sInit] using hAcc0)
  have hAccInit : sInit.regs regTestAcc = sBase.regs regTestAcc := by
    simp [sInit]
  rw [hAccInit] at hMain
  exact ⟨by simpa [SGood] using hMain.1, by simpa [SBad] using hMain.2⟩

/-! ### Complete One-Sided Tester (`Algorithm 1`, `Theorem \ref{kkdd}`, FS `Theorem \ref{kkdd2}`) -/

/-- Complete cost-enforced Oracle RAM program for Algorithm 1 (`main.tex:266-288`, `321-324`):
runs `oneSidedPrefixProg n`, then `R` homomorphism trials `homLoopTableProg n R`, then
`finalOutProg runSub`. -/
def oneSidedTesterProg (n R : ℕ) (runSub : Option RAMStmt) : RAMStmt :=
  ramSeq [oneSidedPrefixProg n, homLoopTableProg n R, finalOutProg runSub]

/-- Compiled FS-model one-sided tester (`Algorithm 1`) with `R = ⌈2 / ε⌉` trials. -/
noncomputable def oneSidedTester (n : ℕ) [NeZero n] (ε : ℝ) (runSub : Option RAMStmt) :
    FSTester n :=
  (oneSidedTesterProg n (Nat.ceil (2 / ε)) runSub).compileFS n RAMState.empty >>= fun res =>
    pure (decide (res.1.regs regOut ≠ 0))

/-- Worst-case RAM step bound for Algorithm 1 (`T n + Õ(n + R)`). -/
@[expose]
def oneSidedStepBound (n R : ℕ) (T : ℕ → ℕ) : ℕ :=
  oneSidedPrefixStepBound n + (9 + R * (homTrialTableStepBound n + 7)) +
    (conBasisStepBound n + T n)

/-- Worst-case Cayley-table query bound for Algorithm 1 (`4 * n + 2 * (log n + 1) + R`). -/
@[expose]
def oneSidedQueryBound (n R : ℕ) : ℕ :=
  oneSidedPrefixQueryBound n + R

private theorem oneSidedTesterProg_support_bounds {n : ℕ} [NeZero n] (R : ℕ)
    (runSub : Option RAMStmt) (T : ℕ → ℕ)
    (hp : ∀ dec, runSub = some dec → dec.IsPure)
    (hstep : ∀ s, (s.regs regTestAcc ≠ 0 → OSValid n s) →
      ((finalOutProg runSub).execPure s).2 ≤ conBasisStepBound n + T n) :
    ∀ res ∈ ((oneSidedTesterProg n R runSub).compileFS n RAMState.empty).support,
      res.2.1 ≤ oneSidedStepBound n R T ∧ res.2.2 ≤ oneSidedQueryBound n R := by
  intro res hres
  simp only [oneSidedTesterProg, ramSeq_cons_cons, ramSeq_singleton] at hres
  obtain ⟨s1, c1, q1, st2, c2, q2, h1, h2, rfl⟩ := (fsSupportModel n).of_seq _ _ _ _ hres
  have hPre := oneSidedPrefixProg_support_bounds (s1, c1, q1) h1
  dsimp only at hPre
  obtain ⟨s2, c2a, q2a, s3, c3, q3, h2a, h3, hEq2⟩ := (fsSupportModel n).of_seq _ _ _ _ h2
  simp only [Prod.mk.injEq] at hEq2; obtain ⟨rfl, rfl, rfl⟩ := hEq2
  have hAcc1 : s1.regs regTestAcc = 0 ∨ (s1.regs regTestAcc = 1 ∧ OSValid n s1) := by
    rcases hPre.1 with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr ⟨h1', (hPre.2.1 h1').1⟩
  have hLoop := homLoopTableProg_support_bounds R s1 hAcc1 (s2, c2a, q2a) h2a
  dsimp only at hLoop
  simp only [fsSupportModel_mem] at h3
  rw [RAMStmt.compileFS_pure (finalOutProg_isPure runSub hp)] at h3
  simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl, rfl⟩ := h3
  have hFin := hstep s2 (fun hne => by
    rcases hLoop.1 with h0 | ⟨_, hOS⟩
    · exact absurd h0 hne
    · exact hOS)
  dsimp only
  exact ⟨by unfold oneSidedStepBound; omega, by unfold oneSidedQueryBound; omega⟩

private theorem oneSidedTester_evalForm {n : ℕ} [NeZero n] (ε : ℝ) (runSub : Option RAMStmt)
    (hp : ∀ dec, runSub = some dec → dec.IsPure) (op : Fin n → Fin n → Fin n) :
    let R := Nat.ceil (2 / ε)
    let rPre := (oneSidedPrefixProg n).execDetFS op RAMState.empty
    fsEval (oneSidedTester n ε runSub) op true =
      (fsEval ((homLoopTableProg n R).compileFS n rPre.1) op).toOuterMeasure
        {r | ((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0} := by
  set R := Nat.ceil (2 / ε)
  unfold oneSidedTester
  rw [fsEval_bind]
  have hMapOut :
      (fsEval ((oneSidedTesterProg n R runSub).compileFS n RAMState.empty) op).bind
        (fun res => fsEval (pure (decide (res.1.regs regOut ≠ 0))) op) =
      (fsEval ((oneSidedTesterProg n R runSub).compileFS n RAMState.empty) op).map
        (fun res => decide (res.1.regs regOut ≠ 0)) := by
    rw [PMF.map]; congr 1; funext res; rw [fsEval_pure]; rfl
  rw [hMapOut, oneSidedTesterProg]
  simp only [ramSeq_cons_cons, ramSeq_singleton]
  rw [RAMStmt.compileFS_seq, fsEval_bind,
    RAMStmt.fsEval_compileFS_of_isDetFS op (oneSidedPrefixProg_isDetFS n) RAMState.empty,
    PMF.pure_bind]
  rcases hrPre : (oneSidedPrefixProg n).execDetFS op RAMState.empty with ⟨stPre, cPre, qPre⟩
  dsimp only
  rw [fsEval_bind, RAMStmt.compileFS_seq, fsEval_bind]
  have hMapPure :
      ((fsEval ((homLoopTableProg n R).compileFS n stPre) op).bind fun a =>
        fsEval (match a with
          | (st₁, c₁, q₁) =>
            (finalOutProg runSub).compileFS n st₁ >>= fun x =>
              match x with | (st₂, c₂, q₂) => pure (st₂, c₁ + c₂, q₁ + q₂)) op).bind (fun a =>
        fsEval (pure (a.1, cPre + a.2.1, qPre + a.2.2)) op) =
      (fsEval ((homLoopTableProg n R).compileFS n stPre) op).map fun r2 =>
        let r3 := (finalOutProg runSub).execPure r2.1
        (r3.1, cPre + (r2.2.1 + r3.2), qPre + r2.2.2) := by
    rw [PMF.bind_bind, PMF.map]
    congr 1; funext ⟨s2, c2, q2⟩
    dsimp only
    rw [fsEval_bind, RAMStmt.compileFS_pure (finalOutProg_isPure runSub hp), fsEval_pure,
      PMF.pure_bind, fsEval_pure, PMF.pure_bind, fsEval_pure]
    simp [add_zero]
  rw [hMapPure, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1; ext r; simp [Function.comp_apply]

private theorem homLoopTableProg_acc0_support {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (R : ℕ) (s₀ : RAMState) (h0 : s₀.regs regTestAcc = 0) :
    ∀ r ∈ (fsEval ((homLoopTableProg n R).compileFS n s₀) op).support,
      r.1.regs regTestAcc = 0 := by
  let stepStmt : RAMStmt :=
    .seq (homTrialTableProg n) (.assign regTrialI (.add (.reg regTrialI) (.const 1)))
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
          rw [RAMStmt.compileFS_seq, fsEval_bind, homTrialTableProg_eval_acc0 op u hu0,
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
  simp only [homLoopTableProg, forUpProg_eq] at hr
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

private theorem inClassGroup_monomialGroup_cast {𝒞 : AbelianClass}
    {t1 t2 : ℕ} (ht : t1 = t2) {K1 : Fin t1 → ℕ} {K2 : Fin t2 → ℕ}
    {L1 : Fin t1 → Fin t1 → ℕ} {L2 : Fin t2 → Fin t2 → ℕ}
    {hK1 : ∀ i, 0 < K1 i} {hK2 : ∀ i, 0 < K2 i}
    (hKe : ∀ i : Fin t1, K1 i = K2 (i.cast ht))
    (hLe : ∀ i j : Fin t1, L1 i j = L2 (i.cast ht) (j.cast ht)) :
    InClassGroup 𝒞 (MonomialGroup K1 L1 hK1) ↔ InClassGroup 𝒞 (MonomialGroup K2 L2 hK2) := by
  subst ht
  have hKf : K1 = K2 := funext hKe
  have hLf : L1 = L2 := funext fun i => funext fun j => hLe i j
  subst hKf hLf; rfl

private theorem oneSidedTester_complete {n : ℕ} [NeZero n] {𝒞 : AbelianClass}
    (h𝒞 : IsIsoClosed 𝒞) (ε : ℝ) (runSub : Option RAMStmt) (T : ℕ → ℕ)
    (hp : ∀ dec, runSub = some dec → dec.IsPure)
    (hfinSpec : ∀ (s : RAMState) (hOS : s.regs regTestAcc ≠ 0 → OSValid n s),
      ((finalOutProg runSub).execPure s).2 ≤ conBasisStepBound n + T n ∧
      (s.regs regTestAcc = 0 → ((finalOutProg runSub).execPure s).1.regs regOut = 0) ∧
      (∀ hacc : s.regs regTestAcc ≠ 0,
        let hV := hOS hacc
        let t := s.regs regT
        let K : Fin t → ℕ := fun i => s.arrs arrK i.val
        let L : Fin t → Fin t → ℕ := fun i j => s.arrs arrL (i.val * t + j.val)
        let hK : ∀ i, 0 < K i := fun i =>
          Nat.lt_of_lt_of_le (by decide : 0 < 2) (hV.2.1 i.val i.isLt)
        (((finalOutProg runSub).execPure s).1.regs regOut ≠ 0 ↔
          InClassGroup 𝒞 (MonomialGroup K L hK))))
    (op : Fin n → Fin n → Fin n) (hIn : InClass 𝒞 op) :
    fsAcceptProb (oneSidedTester n ε runSub) op = 1 := by
  set R := Nat.ceil (2 / ε)
  obtain ⟨g, hgop, hInG⟩ := inClass_iff.mp hIn
  have hop : op = g.mul := funext fun x => funext fun y => (hgop x y).symm
  subst hop
  rw [fsAcceptProb_eq, oneSidedTester_evalForm ε runSub hp g.mul]
  have hComp := oneSidedPrefixProg_group_complete g
  set sPre := ((oneSidedPrefixProg n).execDetFS g.mul RAMState.empty).1
  obtain ⟨hAcc1, hOSPre, t, K, L, a, hK2, hrel, hprod, hKLPre, hbij, hPsiVal⟩ := hComp
  have hAcc1' : sPre.regs regTestAcc = 1 := hAcc1
  have hPsiLt : ∀ c < n, sPre.arrs arrPsi c < n := fun c hc => by
    rw [hPsiVal ⟨c, hc⟩]; exact (onGroupEquiv g _).isLt
  have hProb := homLoopTableProg_prob g.mul R sPre hOSPre hPsiLt (Or.inr hAcc1')
  dsimp only at hProb
  simp only [hAcc1', ↓reduceIte] at hProb
  let t' := sPre.regs regT
  let K' : Fin t' → ℕ := fun i => sPre.arrs arrK i.val
  let L' : Fin t' → Fin t' → ℕ := fun i j => sPre.arrs arrL (i.val * t' + j.val)
  let hK' : ∀ i, 0 < K' i := fun i =>
    Nat.lt_of_lt_of_le (by decide : 0 < 2) (hOSPre.2.1 i.val i.isLt)
  have hprod' : ∏ i : Fin t', K' i = n := hOSPre.toData.2.2.1
  have hAllGood : ∀ p : MonomialGroup K' L' hK' × MonomialGroup K' L' hK',
      (⟨sPre.arrs arrPsi (monomialCodeEquiv K' L' hK' (p.1 * p.2)).val,
          hPsiLt _ (hprod' ▸ (monomialCodeEquiv K' L' hK' (p.1 * p.2)).isLt)⟩ : Fin n) =
      g.mul ⟨sPre.arrs arrPsi (monomialCodeEquiv K' L' hK' p.1).val,
          hPsiLt _ (hprod' ▸ (monomialCodeEquiv K' L' hK' p.1).isLt)⟩
        ⟨sPre.arrs arrPsi (monomialCodeEquiv K' L' hK' p.2).val,
          hPsiLt _ (hprod' ▸ (monomialCodeEquiv K' L' hK' p.2).isLt)⟩ := by
    suffices ∀ (t1 : ℕ) (ht : t1 = t) (K1 : Fin t1 → ℕ) (L1 : Fin t1 → Fin t1 → ℕ)
        (hK1 : ∀ i, 0 < K1 i) (hp1 : ∏ i, K1 i = n)
        (hKe : ∀ i : Fin t1, K1 i = K (i.cast ht))
        (hLe : ∀ i j : Fin t1, L1 i j = L (i.cast ht) (j.cast ht))
        (p : MonomialGroup K1 L1 hK1 × MonomialGroup K1 L1 hK1),
        (⟨sPre.arrs arrPsi (monomialCodeEquiv K1 L1 hK1 (p.1 * p.2)).val,
            hPsiLt _ (hp1 ▸ (monomialCodeEquiv K1 L1 hK1 (p.1 * p.2)).isLt)⟩ : Fin n) =
        g.mul ⟨sPre.arrs arrPsi (monomialCodeEquiv K1 L1 hK1 p.1).val,
            hPsiLt _ (hp1 ▸ (monomialCodeEquiv K1 L1 hK1 p.1).isLt)⟩
          ⟨sPre.arrs arrPsi (monomialCodeEquiv K1 L1 hK1 p.2).val,
            hPsiLt _ (hp1 ▸ (monomialCodeEquiv K1 L1 hK1 p.2).isLt)⟩ by
      exact this t' hKLPre.1 K' L' hK' hprod'
        (fun i => hKLPre.2.1 (i.cast hKLPre.1))
        (fun i j => by
          have hidx : i.val * t' + j.val =
              (i.cast hKLPre.1).val * t + (j.cast hKLPre.1).val := by
            simp only [Fin.val_cast]; exact congrArg (· + j.val) (congrArg (i.val * ·) hKLPre.1)
          dsimp only [L']; rw [hidx]; exact hKLPre.2.2 (i.cast hKLPre.1) (j.cast hKLPre.1))
    intro t1 ht; subst ht; intro K1 L1 hK1 hp1 hKe hLe ⟨x, y⟩
    have hKf : K1 = K := funext hKe
    have hLf : L1 = L := funext fun i => funext fun j => hLe i j
    subst hKf hLf
    let φ := evalHom K1 L1 hK1 (fun i => (onGroupEquiv g).symm (a i)) hrel
    have hval : ∀ z : MonomialGroup K1 L1 hK1,
        (⟨sPre.arrs arrPsi (monomialCodeEquiv K1 L1 hK1 z).val,
          hPsiLt _ (hp1 ▸ (monomialCodeEquiv K1 L1 hK1 z).isLt)⟩ : Fin n) =
          onGroupEquiv g (φ z) := fun z => by
      apply Fin.ext
      dsimp only
      have hz := hPsiVal ⟨(monomialCodeEquiv K1 L1 hK1 z).val,
        hp1 ▸ (monomialCodeEquiv K1 L1 hK1 z).isLt⟩
      dsimp only at hz; rw [hz]
      have hc : (⟨(monomialCodeEquiv K1 L1 hK1 z).val,
          hp1 ▸ (monomialCodeEquiv K1 L1 hK1 z).isLt⟩ : Fin n).cast hprod.symm =
          monomialCodeEquiv K1 L1 hK1 z := Fin.ext rfl
      rw [hc, Equiv.symm_apply_apply]
    rw [hval (x * y), hval x, hval y, map_mul, onGroupEquiv_apply, onGroupEquiv_apply,
      onGroupEquiv_apply, onGroup_mul_val]
  have hPGood1 : ((Finset.univ.filter fun p : MonomialGroup K' L' hK' × MonomialGroup K' L' hK' =>
        (⟨sPre.arrs arrPsi (monomialCodeEquiv K' L' hK' (p.1 * p.2)).val,
            hPsiLt _ (hprod' ▸ (monomialCodeEquiv K' L' hK' (p.1 * p.2)).isLt)⟩ : Fin n) =
        g.mul ⟨sPre.arrs arrPsi (monomialCodeEquiv K' L' hK' p.1).val,
            hPsiLt _ (hprod' ▸ (monomialCodeEquiv K' L' hK' p.1).isLt)⟩
          ⟨sPre.arrs arrPsi (monomialCodeEquiv K' L' hK' p.2).val,
            hPsiLt _ (hprod' ▸ (monomialCodeEquiv K' L' hK' p.2).isLt)⟩).card :
        ENNReal) / ((n : ENNReal) ^ 2) = 1 := by
    rw [Finset.filter_true_of_mem fun p _ => hAllGood p, Finset.card_univ, Fintype.card_prod,
      card_monomialGroup, hprod', ← sq]
    push_cast
    have hn0 : (n : ENNReal) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))
    exact ENNReal.div_self hn0 (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))
  rw [hPGood1, one_pow] at hProb
  have hInMon : InClassGroup 𝒞 (MonomialGroup K' L' hK') := by
    have hInOnG : InClassGroup 𝒞 (OnGroup g) := by
      rw [inClassGroup_iff]
      have hc : Fintype.card (OnGroup g) = n := by
        rw [Fintype.card_congr (onGroupEquiv g), Fintype.card_fin]
      let eCard : OnGroup g ≃ Fin (Fintype.card (OnGroup g)) :=
        (onGroupEquiv g).trans (Fin.castOrderIso hc.symm).toEquiv
      refine ⟨transportCommGroup eCard, ⟨transportCommMulEquiv eCard⟩, ?_⟩
      exact h𝒞.of_mulEquiv g (transportCommGroup eCard) (transportCommMulEquiv eCard) hInG
    have hIsoK : InClassGroup 𝒞 (MonomialGroup K L
        (fun i => Nat.lt_of_lt_of_le (by decide : 0 < 2) (hK2 i))) :=
      (inClassGroup_congr h𝒞
        (MulEquiv.ofBijective (evalHom K L _ (fun i => (onGroupEquiv g).symm (a i)) hrel)
          hbij)).mpr hInOnG
    exact (inClassGroup_monomialGroup_cast hKLPre.1 (fun i => hKLPre.2.1 (i.cast hKLPre.1))
      fun i j => by
        have hidx : i.val * t' + j.val =
            (i.cast hKLPre.1).val * t + (j.cast hKLPre.1).val := by
          simp only [Fin.val_cast]; exact congrArg (· + j.val) (congrArg (i.val * ·) hKLPre.1)
        dsimp only [L']; rw [hidx]; exact hKLPre.2.2 (i.cast hKLPre.1) (j.cast hKLPre.1)).mpr hIsoK
  have hSub : {r : RAMState × ℕ × ℕ | r.1.regs regTestAcc = 1 ∧ TableTrialState n sPre r.1} ⊆
      {r : RAMState × ℕ × ℕ | ((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0} := by
    intro r ⟨hr1, hrSt⟩
    have hOSr : OSValid n r.1 := tableTrialState_osValid hOSPre hrSt
    have hfs := (hfinSpec r.1 (fun _ => hOSr)).2.2 (by rw [hr1]; exact one_ne_zero)
    dsimp only at hfs
    change ((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0
    rw [hfs]
    exact (inClassGroup_monomialGroup_cast hrSt.regT_eq (fun i => congrFun hrSt.arrK_eq i.val)
      fun i j => by
        have hidx : i.val * r.1.regs regT + j.val =
            (i.cast hrSt.regT_eq).val * t' + (j.cast hrSt.regT_eq).val := by
          simp only [Fin.val_cast]
          exact congrArg (· + j.val) (congrArg (i.val * ·) hrSt.regT_eq)
        dsimp only [L']; rw [hidx]; exact congrFun hrSt.arrL_eq _).mpr hInMon
  have hge : (1 : ENNReal) ≤
      (fsEval ((homLoopTableProg n R).compileFS n sPre) g.mul).toOuterMeasure
        {r | ((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0} :=
    hProb.1.symm.le.trans (MeasureTheory.measure_mono hSub)
  have hle : (fsEval ((homLoopTableProg n R).compileFS n sPre) g.mul).toOuterMeasure
      {r | ((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0} ≤ 1 := by
    rw [PMF.toOuterMeasure_apply]
    calc _ ≤ ∑' r, (fsEval ((homLoopTableProg n R).compileFS n sPre) g.mul) r :=
          tsum_le_tsum (fun r => Set.indicator_le_self _ _ r)
      _ = 1 := PMF.tsum_coe _
  rw [le_antisymm hle hge, ENNReal.toReal_one]

private theorem oneSidedTester_sound {n : ℕ} [NeZero n] {𝒞 : AbelianClass}
    (h𝒞 : IsIsoClosed 𝒞) {ε : ℝ} (hε : 0 < ε) (runSub : Option RAMStmt) (T : ℕ → ℕ)
    (hp : ∀ dec, runSub = some dec → dec.IsPure)
    (hfinSpec : ∀ (s : RAMState) (hOS : s.regs regTestAcc ≠ 0 → OSValid n s),
      ((finalOutProg runSub).execPure s).2 ≤ conBasisStepBound n + T n ∧
      (s.regs regTestAcc = 0 → ((finalOutProg runSub).execPure s).1.regs regOut = 0) ∧
      (∀ hacc : s.regs regTestAcc ≠ 0,
        let hV := hOS hacc
        let t := s.regs regT
        let K : Fin t → ℕ := fun i => s.arrs arrK i.val
        let L : Fin t → Fin t → ℕ := fun i j => s.arrs arrL (i.val * t + j.val)
        let hK : ∀ i, 0 < K i := fun i =>
          Nat.lt_of_lt_of_le (by decide : 0 < 2) (hV.2.1 i.val i.isLt)
        (((finalOutProg runSub).execPure s).1.regs regOut ≠ 0 ↔
          InClassGroup 𝒞 (MonomialGroup K L hK))))
    (op : Fin n → Fin n → Fin n) (hFar : IsFarFromClass 𝒞 op ε) :
    fsAcceptProb (oneSidedTester n ε runSub) op ≤ 1 / 3 := by
  set R := Nat.ceil (2 / ε)
  rw [fsAcceptProb_eq, oneSidedTester_evalForm ε runSub hp op]
  set rPre := (oneSidedPrefixProg n).execDetFS op RAMState.empty
  have hPreMem : rPre ∈ ((oneSidedPrefixProg n).compileFS n RAMState.empty).support := by
    refine mem_support_of_mem_support_fsEval (op := op) ?_
    rw [RAMStmt.fsEval_compileFS_of_isDetFS op (oneSidedPrefixProg_isDetFS n), PMF.support_pure]
    exact Set.mem_singleton _
  have hPreSup := oneSidedPrefixProg_support_bounds rPre hPreMem
  rcases hPreSup.1 with h0 | h1
  · have hLoop0 := homLoopTableProg_acc0_support op R rPre.1 h0
    have hZero : (fsEval ((homLoopTableProg n R).compileFS n rPre.1) op).toOuterMeasure
        {r | ((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0} = 0 := by
      have hfn : ∀ r, Set.indicator
          {x : RAMState × ℕ × ℕ | ((finalOutProg runSub).execPure x.1).1.regs regOut ≠ 0}
          (fsEval ((homLoopTableProg n R).compileFS n rPre.1) op) r = 0 := by
        intro r
        by_cases hmem : r ∈ (fsEval ((homLoopTableProg n R).compileFS n rPre.1) op).support
        · have hr0 := hLoop0 r hmem
          have hout0 : ((finalOutProg runSub).execPure r.1).1.regs regOut = 0 :=
            (hfinSpec r.1 (fun h => absurd hr0 h)).2.1 hr0
          have hnot : r ∉ {x : RAMState × ℕ × ℕ |
              ((finalOutProg runSub).execPure x.1).1.regs regOut ≠ 0} := fun h => h hout0
          exact Set.indicator_of_notMem hnot _
        · rw [PMF.mem_support_iff, not_not] at hmem
          simp [Set.indicator_apply, hmem]
      rw [PMF.toOuterMeasure_apply]
      simp only [hfn, tsum_zero]
    rw [hZero, ENNReal.toReal_zero]; norm_num
  · obtain ⟨hOSPre, hPsiLt, hPsiInj⟩ := hPreSup.2.1 h1
    set t := rPre.1.regs regT
    let K : Fin t → ℕ := fun i => rPre.1.arrs arrK i.val
    let L : Fin t → Fin t → ℕ := fun i j => rPre.1.arrs arrL (i.val * t + j.val)
    let hK : ∀ i, 0 < K i := fun i =>
      Nat.lt_of_lt_of_le (by decide : 0 < 2) (hOSPre.2.1 i.val i.isLt)
    have hprod : ∏ i : Fin t, K i = n := hOSPre.toData.2.2.1
    let Ψ : MonomialGroup K L hK → Fin n := fun x =>
      ⟨rPre.1.arrs arrPsi (monomialCodeEquiv K L hK x).val,
        hPsiLt _ (hprod ▸ (monomialCodeEquiv K L hK x).isLt)⟩
    have hΨbij : Function.Bijective Ψ := by
      have hcard : Fintype.card (MonomialGroup K L hK) = Fintype.card (Fin n) := by
        rw [card_monomialGroup, hprod, Fintype.card_fin]
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun x y hxy => ?_, hcard⟩
      have hval := congrArg Fin.val hxy
      have hcode := hPsiInj (monomialCodeEquiv K L hK x).val
        (hprod ▸ (monomialCodeEquiv K L hK x).isLt)
        (monomialCodeEquiv K L hK y).val
        (hprod ▸ (monomialCodeEquiv K L hK y).isLt) hval
      exact (monomialCodeEquiv K L hK).injective (Fin.ext hcode)
    have hProb := homLoopTableProg_prob op R rPre.1 hOSPre hPsiLt (Or.inr h1)
    dsimp only at hProb
    have h1' : rPre.1.regs regTestAcc = 1 := h1
    simp only [h1', ↓reduceIte] at hProb
    by_cases hInC : InClassGroup 𝒞 (MonomialGroup K L hK)
    · let eΨ : MonomialGroup K L hK ≃ Fin n := Equiv.ofBijective Ψ hΨbij
      have hBulletFar : IsFarFromOp op (transportOp (· * ·) eΨ) ε :=
        (bulletOp_far_from_op h𝒞 op eΨ hInC hFar).2
      set badSet := Finset.univ.filter fun p : MonomialGroup K L hK × MonomialGroup K L hK =>
        Ψ (p.1 * p.2) ≠ op (Ψ p.1) (Ψ p.2)
      have hDisEq : badSet.card = hammingDist op (transportOp (· * ·) eΨ) := by
        rw [hammingDist_comm, hammingDist_eq_card_filter]
        refine Finset.card_bij (fun p _ => (eΨ p.1, eΨ p.2)) ?_ ?_ ?_
        · intro p hp
          simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rw [transportOp_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact hp
        · intro p₁ _ p₂ _ heq
          exact Prod.ext (eΨ.injective (congrArg Prod.fst heq))
            (eΨ.injective (congrArg Prod.snd heq))
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(eΨ.symm q.1, eΨ.symm q.2), ?_, by simp⟩
          simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [transportOp_apply] at hq
          have he1 : Ψ (eΨ.symm q.1) = q.1 := eΨ.apply_symm_apply q.1
          have he2 : Ψ (eΨ.symm q.2) = q.2 := eΨ.apply_symm_apply q.2
          rw [he1, he2]; exact hq
      set goodSet := Finset.univ.filter fun p : MonomialGroup K L hK × MonomialGroup K L hK =>
        Ψ (p.1 * p.2) = op (Ψ p.1) (Ψ p.2)
      have hSumCard : goodSet.card + badSet.card = n ^ 2 := by
        have hdisj : Disjoint goodSet badSet := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
        have hunion : goodSet ∪ badSet = Finset.univ := by
          ext p; simp only [goodSet, badSet, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          exact em _
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
          card_monomialGroup, hprod, sq]
      have hDisGe : ε * ((n : ℝ) ^ 2) ≤ (badSet.card : ℝ) := by
        rw [hDisEq]
        have hf := isFarFromOp_iff.mp hBulletFar
        simpa only [Fintype.card_fin] using hf
      have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hnPos
      have hGoodLe : (goodSet.card : ℝ) / ((n : ℝ) ^ 2) ≤ 1 - ε := by
        rw [div_le_iff₀ hn2]
        have hSumR : (goodSet.card : ℝ) + (badSet.card : ℝ) = (n : ℝ) ^ 2 := by
          exact_mod_cast hSumCard
        linarith
      have hGoodNN : (0 : ℝ) ≤ (goodSet.card : ℝ) / ((n : ℝ) ^ 2) :=
        div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      have hε1 : ε ≤ 1 := by linarith
      have hSub : {r : RAMState × ℕ × ℕ |
          ((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0} ⊆
          {r | r.1.regs regTestAcc = 1 ∧ TableTrialState n rPre.1 r.1} ∪
          {r | r.1.regs regTestAcc ≠ 0 ∧
            ¬ (r.1.regs regTestAcc = 1 ∧ TableTrialState n rPre.1 r.1)} := by
        intro r hr
        by_cases hacc0 : r.1.regs regTestAcc = 0
        · exfalso; exact hr ((hfinSpec r.1 (fun h => absurd hacc0 h)).2.1 hacc0)
        · by_cases hg : r.1.regs regTestAcc = 1 ∧ TableTrialState n rPre.1 r.1
          · exact Or.inl hg
          · exact Or.inr ⟨hacc0, hg⟩
      have hMeasLe : (fsEval ((homLoopTableProg n R).compileFS n rPre.1) op).toOuterMeasure
          {r | ((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0} ≤
          ((goodSet.card : ENNReal) / ((n : ENNReal) ^ 2)) ^ R := by
        calc _ ≤ (fsEval ((homLoopTableProg n R).compileFS n rPre.1) op).toOuterMeasure
              ({r | r.1.regs regTestAcc = 1 ∧ TableTrialState n rPre.1 r.1} ∪
               {r | r.1.regs regTestAcc ≠ 0 ∧
                 ¬ (r.1.regs regTestAcc = 1 ∧ TableTrialState n rPre.1 r.1)}) :=
              MeasureTheory.measure_mono hSub
          _ ≤ _ + _ := MeasureTheory.measure_union_le _ _
          _ = ((goodSet.card : ENNReal) / ((n : ENNReal) ^ 2)) ^ R := by
              rw [hProb.1, hProb.2, add_zero]
      have hn2Ne0 : ((n : ENNReal) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))
      have hTop : ((goodSet.card : ENNReal) / ((n : ENNReal) ^ 2)) ^ R ≠ ⊤ :=
        ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hn2Ne0)
      have hRealLe : ((fsEval ((homLoopTableProg n R).compileFS n rPre.1) op).toOuterMeasure
          {r | ((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0}).toReal ≤
          ((goodSet.card : ℝ) / ((n : ℝ) ^ 2)) ^ R := by
        have h1' := ENNReal.toReal_mono hTop hMeasLe
        rw [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_natCast,
          ENNReal.toReal_pow, ENNReal.toReal_natCast] at h1'
        exact h1'
      refine hRealLe.trans ?_
      have hPowLe : ((goodSet.card : ℝ) / ((n : ℝ) ^ 2)) ^ R ≤ (1 - ε) ^ R :=
        pow_le_pow_left₀ hGoodNN hGoodLe R
      refine hPowLe.trans (one_sub_pow_le_one_third (le_of_lt hε) hε1 ?_)
      have hCeil : (2 / ε : ℝ) ≤ (R : ℝ) := Nat.le_ceil (2 / ε)
      have hmul := mul_le_mul_of_nonneg_right hCeil (le_of_lt hε)
      rwa [div_mul_cancel₀ _ (ne_of_gt hε)] at hmul
    · have hSub : {r : RAMState × ℕ × ℕ |
          ((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0} ⊆
          {r | r.1.regs regTestAcc ≠ 0 ∧
            ¬ (r.1.regs regTestAcc = 1 ∧ TableTrialState n rPre.1 r.1)} := by
        intro r hr
        by_cases hacc0 : r.1.regs regTestAcc = 0
        · exact absurd ((hfinSpec r.1 (fun h => absurd hacc0 h)).2.1 hacc0) hr
        · refine ⟨hacc0, fun ⟨_, hrSt⟩ => ?_⟩
          have hOSr : OSValid n r.1 := tableTrialState_osValid hOSPre hrSt
          have hInR := ((hfinSpec r.1 (fun _ => hOSr)).2.2 hacc0).mp hr
          have hInPre : InClassGroup 𝒞 (MonomialGroup K L hK) :=
            (inClassGroup_monomialGroup_cast hrSt.regT_eq (fun i => congrFun hrSt.arrK_eq i.val)
              fun i j => by
                have hidx : i.val * r.1.regs regT + j.val =
                    (i.cast hrSt.regT_eq).val * t + (j.cast hrSt.regT_eq).val := by
                  simp only [Fin.val_cast]
                  exact congrArg (· + j.val) (congrArg (i.val * ·) hrSt.regT_eq)
                dsimp only [L]; rw [hidx]; exact congrFun hrSt.arrL_eq _).mp hInR
          exact hInC hInPre
      have hZero : (fsEval ((homLoopTableProg n R).compileFS n rPre.1) op).toOuterMeasure
          {r | ((finalOutProg runSub).execPure r.1).1.regs regOut ≠ 0} = 0 :=
        le_antisymm ((MeasureTheory.measure_mono hSub).trans hProb.2.le) bot_le
      rw [hZero, ENNReal.toReal_zero]; norm_num

private theorem oneSidedTester_sound_and_complete {n : ℕ} [NeZero n] {𝒞 : AbelianClass}
    (h𝒞 : IsIsoClosed 𝒞) {ε : ℝ} (hε : 0 < ε)
    (runSub : Option RAMStmt) (T : ℕ → ℕ)
    (hp : ∀ dec, runSub = some dec → dec.IsPure)
    (hfinSpec : ∀ (s : RAMState) (hOS : s.regs regTestAcc ≠ 0 → OSValid n s),
      ((finalOutProg runSub).execPure s).2 ≤ conBasisStepBound n + T n ∧
      (s.regs regTestAcc = 0 → ((finalOutProg runSub).execPure s).1.regs regOut = 0) ∧
      (∀ hacc : s.regs regTestAcc ≠ 0,
        let hV := hOS hacc
        let t := s.regs regT
        let K : Fin t → ℕ := fun i => s.arrs arrK i.val
        let L : Fin t → Fin t → ℕ := fun i j => s.arrs arrL (i.val * t + j.val)
        let hK : ∀ i, 0 < K i := fun i =>
          Nat.lt_of_lt_of_le (by decide : 0 < 2) (hV.2.1 i.val i.isLt)
        (((finalOutProg runSub).execPure s).1.regs regOut ≠ 0 ↔
          InClassGroup 𝒞 (MonomialGroup K L hK)))) :
    let R := Nat.ceil (2 / ε)
    IsFSOneSidedTester (oneSidedTester n ε runSub) 𝒞 ε (oneSidedQueryBound n R) ∧
    ∀ res ∈ ((oneSidedTesterProg n R runSub).compileFS n RAMState.empty).support,
      res.2.1 ≤ oneSidedStepBound n R T ∧ res.2.2 ≤ oneSidedQueryBound n R := by
  set R := Nat.ceil (2 / ε)
  have hSup := oneSidedTesterProg_support_bounds (n := n) R runSub T hp
    (fun s hs => (hfinSpec s hs).1)
  have hQB : ProbOracleComp.IsQueryBounded (oneSidedTester n ε runSub)
      (oneSidedQueryBound n R) := by
    unfold oneSidedTester
    have hq := RAMStmt.compileFS_isQueryBounded_of_support (oneSidedTesterProg n R runSub)
      RAMState.empty (fun res hres => (hSup res hres).2)
    have hbind := hq.bind (m := 0)
      (fun res => OracleComp.IsCostBounded.pure (decide (res.1.regs regOut ≠ 0)) 0)
    simpa only [add_zero] using hbind
  exact ⟨⟨hQB,
    fun op hIn => oneSidedTester_complete h𝒞 ε runSub T hp hfinSpec op hIn,
    fun op hFar => oneSidedTester_sound h𝒞 hε runSub T hp hfinSpec op hFar⟩, hSup⟩

/-- **Theorem `kkdd`** (`main.tex:229-231`): There exists a one-sided FS-model tester for abelian
groups (`allAbelianClass`) running in `Õ(n + 1/ε)` RAM steps and making `Õ(n + 1/ε)` Cayley-table
queries on every execution path. -/
theorem oneSidedAbelianTester_spec (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    let R := Nat.ceil (2 / ε)
    IsFSOneSidedTester (oneSidedTester n ε none) allAbelianClass ε (oneSidedQueryBound n R) ∧
    ∀ res ∈ ((oneSidedTesterProg n R none).compileFS n RAMState.empty).support,
      res.2.1 ≤ oneSidedStepBound n R (fun _ => 0) ∧
      res.2.2 ≤ oneSidedQueryBound n R := by
  refine oneSidedTester_sound_and_complete isIsoClosed_allAbelianClass hε none (fun _ => 0)
    (fun _ h => nomatch h) (fun s _ => ?_)
  have hf := finalOutProg_spec_none s
  refine ⟨by rw [conBasisStepBound_eq]; omega, fun h0 => by rw [hf.1, h0], fun hacc => ?_⟩
  rw [hf.1]
  exact ⟨fun _ => inClassGroup_allAbelianClass _, fun _ => hacc⟩

/-- **Repaired FS-model Theorem `kkdd2`** (`main.tex:233-237`): For every isomorphism-closed
subclass `𝒞` of finite abelian groups admitting a deterministic pure `RAMStmt` invariant-factor
decider `dec` in time `T`, `oneSidedTester n ε (some dec)` is a one-sided FS-model tester for `𝒞`
making `Õ(n + 1/ε)` queries and running in `T n + Õ(n + 1/ε)` RAM steps. (The literal PS-model
wording in `main.tex:234` is refuted in `LowerBoundsPSRefute.lean`, consistent with
`main.tex:226-227`.) -/
theorem oneSidedSubclassTester_spec {𝒞 : AbelianClass} (h𝒞 : IsIsoClosed 𝒞)
    {dec : RAMStmt} {T : ℕ → ℕ} (hdec : IsRAMSubclassDecider 𝒞 dec T)
    (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    let R := Nat.ceil (2 / ε)
    IsFSOneSidedTester (oneSidedTester n ε (some dec)) 𝒞 ε (oneSidedQueryBound n R) ∧
    ∀ res ∈ ((oneSidedTesterProg n R (some dec)).compileFS n RAMState.empty).support,
      res.2.1 ≤ oneSidedStepBound n R T ∧
      res.2.2 ≤ oneSidedQueryBound n R :=
  oneSidedTester_sound_and_complete h𝒞 hε (some dec) T
    (fun d hd => by cases hd; exact hdec.pure)
    (fun s hs => finalOutProg_spec_some h𝒞 hdec n s hs)

/-! ### Four Concrete One-Sided Subclass Corollaries (`Theorem \ref{kkdd2}`, `main.tex:236`) -/

/-- One-sided FS-model tester for abelian groups of rank at most `k` in `Õ(n + 1/ε)` time. -/
theorem oneSidedTester_rankAtMost (k n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    let R := Nat.ceil (2 / ε)
    IsFSOneSidedTester (oneSidedTester n ε (some (decideRankAtMostProg k)))
      (rankAtMostClass k) ε (oneSidedQueryBound n R) ∧
    ∀ res ∈ ((oneSidedTesterProg n R (some (decideRankAtMostProg k))).compileFS n
        RAMState.empty).support,
      res.2.1 ≤ oneSidedStepBound n R (fun _ => 5) ∧
      res.2.2 ≤ oneSidedQueryBound n R :=
  oneSidedSubclassTester_spec (isIsoClosed_rankAtMostClass k) (rankAtMost_ramDecider k) n hε

/-- One-sided FS-model tester for cyclic groups in `Õ(n + 1/ε)` time. -/
theorem oneSidedTester_cyclic (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    let R := Nat.ceil (2 / ε)
    IsFSOneSidedTester (oneSidedTester n ε (some decideCyclicProg))
      cyclicClass ε (oneSidedQueryBound n R) ∧
    ∀ res ∈ ((oneSidedTesterProg n R (some decideCyclicProg)).compileFS n
        RAMState.empty).support,
      res.2.1 ≤ oneSidedStepBound n R (fun _ => 5) ∧
      res.2.2 ≤ oneSidedQueryBound n R :=
  oneSidedSubclassTester_spec isIsoClosed_cyclicClass cyclic_ramDecider n hε

/-- One-sided FS-model tester for abelian `p`-groups (`p` prime) in `Õ(n + 1/ε)` time. -/
theorem oneSidedTester_pGroup {p : ℕ} (hp : p.Prime) (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    let R := Nat.ceil (2 / ε)
    IsFSOneSidedTester (oneSidedTester n ε (some (decidePGroupProg p)))
      (pGroupClass p) ε (oneSidedQueryBound n R) ∧
    ∀ res ∈ ((oneSidedTesterProg n R (some (decidePGroupProg p))).compileFS n
        RAMState.empty).support,
      res.2.1 ≤ oneSidedStepBound n R (fun m => 15 * (Nat.log 2 m + 2)) ∧
      res.2.2 ≤ oneSidedQueryBound n R :=
  oneSidedSubclassTester_spec (isIsoClosed_pGroupClass p) (pGroup_ramDecider hp) n hε

/-- One-sided FS-model tester for vector spaces over `ℤ_p` (`p` prime) in `Õ(n + 1/ε)` time. -/
theorem oneSidedTester_vectorSpace {p : ℕ} (hp : p.Prime) (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    let R := Nat.ceil (2 / ε)
    IsFSOneSidedTester (oneSidedTester n ε (some (decideVectorSpaceProg p)))
      (vectorSpaceClass p) ε (oneSidedQueryBound n R) ∧
    ∀ res ∈ ((oneSidedTesterProg n R (some (decideVectorSpaceProg p))).compileFS n
        RAMState.empty).support,
      res.2.1 ≤ oneSidedStepBound n R (fun m => 15 * (Nat.log 2 m + 1)) ∧
      res.2.2 ≤ oneSidedQueryBound n R :=
  oneSidedSubclassTester_spec (isIsoClosed_vectorSpaceClass p) (vectorSpace_ramDecider hp) n hε

end Papers.arxiv_2606_23162
