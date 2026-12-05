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

public import Papers.arxiv_2608_08296.BenefitBucket
public import Papers.arxiv_2608_08296.PrefixSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_08296.ColeLayout

/-!
# Linear-Work CREW PRAM XOR Benefit Solver (Section 3, `Theorem~\ref{thm:monomial-linear}`)

This module completes the formalization of Han's (1995) linear-work deterministic CREW PRAM solver
for XOR bit-pair benefit functions (`Theorem~\ref{thm:monomial-linear}`, `main.tex` L254–257).
The general bit-pair solver `bitPairLinearProg` is built on top of `monomialLinearProg` in
`BitPair.lean`.

## Main definitions

- `hanDecideProg`: CREW PRAM loop fixing the `d = ⌈log₂(n + 1)⌉` seed bits bucket-by-bucket.
- `hanEvalOutputProg`: CREW PRAM phase evaluating `hanAssign aFinal` into fresh `arr 0`.
- `monomialLinearProg`: full Han (1995) CREW PRAM XOR bit-pair benefit solver.

## Main results

- `eval_monomialLinearProg` / `monomial_linear`: `Theorem~\ref{thm:monomial-linear}` — finds a
  good point for `xorEval cs` in `O(n + m)` work and `O(log (n + 2) * log (m + 2))` depth on a
  CREW PRAM.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Helper arithmetic and partial-seed lemmas -/

private theorem hanPartialSeed_congr {bits₁ bits₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, bits₁ j = bits₂ j) :
    hanPartialSeed bits₁ k = hanPartialSeed bits₂ k := by
  induction k with
  | zero => rw [hanPartialSeed_zero, hanPartialSeed_zero]
  | succ k ih =>
    rw [hanPartialSeed_succ, hanPartialSeed_succ, ih (fun j hj ↦ h j (by omega)), h k (by omega)]

private theorem sum_xorBucket_weight_le {n : ℕ} (cs : List (XorConstraint n)) (r : ℕ) :
    ((xorBucket cs r).map (fun c ↦ c.wEq + c.wNe)).sum ≤
      ∑ e ∈ Finset.range cs.length,
        (if h : e < cs.length then (cs[e]'h).wEq + (cs[e]'h).wNe else 0) := by
  rw [sum_map_xorBucket]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ ↦ Nat.zero_le _)

private theorem hanBucketGain_le_sum {n : ℕ} (cs : List (XorConstraint n)) (r a : ℕ)
    (bit : Bool) :
    hanBucketGain (xorBucket cs r) a bit ≤
      ∑ e ∈ Finset.range cs.length,
        (if h : e < cs.length then (cs[e]'h).wEq + (cs[e]'h).wNe else 0) := by
  have h1 : hanBucketGain (xorBucket cs r) a bit ≤
      hanBucketGain (xorBucket cs r) a false + hanBucketGain (xorBucket cs r) a true := by
    cases bit <;> omega
  rw [hanBucketGain_add] at h1
  exact le_trans h1 (sum_xorBucket_weight_le cs r)

private theorem weight_at_le_sum {n m : ℕ} {cs : List (XorConstraint n)} (hLen : cs.length = m)
    {e : ℕ} (he : e < m) :
    (cs[e]'(hLen ▸ he)).wEq + (cs[e]'(hLen ▸ he)).wNe ≤
      ∑ j ∈ Finset.range m,
        (if h : j < m then (cs[j]'(hLen ▸ h)).wEq + (cs[j]'(hLen ▸ h)).wNe else 0) := by
  have hMem : e ∈ Finset.range m := Finset.mem_range.mpr he
  have hLe := Finset.single_le_sum (f := fun j ↦
    if h : j < m then (cs[j]'(hLen ▸ h)).wEq + (cs[j]'(hLen ▸ h)).wNe else 0)
    (fun _ _ ↦ Nat.zero_le _) hMem
  simpa [he] using hLe

/-! ### Phase 3: Sequential greedy bit-fixing across the `d` MSB buckets -/

private def hanStepElemExpr : WExpr :=
  .load 9 (.add (.reg 8) (.reg 15))

private def hanStepParExpr : WExpr :=
  parity2ChunkExpr (.land (.load 6 hanStepElemExpr) (.reg 3))

private def hanStepG0Expr : WExpr :=
  .ite hanStepParExpr (.load 3 hanStepElemExpr) (.load 2 hanStepElemExpr)

private def hanStepG1Expr : WExpr :=
  .ite hanStepParExpr (.load 2 hanStepElemExpr) (.load 3 hanStepElemExpr)

/-- Sub-phase 3a: compute `start`, `end`, `len = end - start`, and fill temporary arrays
`arr 14` (`gain0` terms) and `arr 15` (`gain1` terms) for bucket `r = reg 7`. -/
private def hanDecideGainsProg : PRAMProg :=
  .seq (.setReg 8 (.load 12 (.reg 7))) <|
  .seq (.setReg 9 (.load 13 (.reg 7))) <|
  .seq (.setReg 10 (.sub (.reg 9) (.reg 8))) <|
  .seq (.allocFill 14 15 (.reg 10) hanStepG0Expr) <|
  .allocFill 15 15 (.reg 10) hanStepG1Expr

/-- Sub-phase 3b: sum `arr 14` and `arr 15` via `prefixSumProg`, update seed `reg 3` and
power-of-two `reg 6`. -/
private def hanDecideUpdateProg : PRAMProg :=
  .seq (.call [.reg 10] [14] [11] [] prefixSumProg) <|
  .seq (.call [.reg 10] [15] [12] [] prefixSumProg) <|
  .seq (.setReg 3 (.ite (.lt (.reg 11) (.reg 12)) (.add (.reg 3) (.reg 6)) (.reg 3))) <|
  .setReg 6 (.add (.reg 6) (.reg 6))

/-- One iteration (`r = reg 7`) of Han's greedy bucket bit-fixing loop. -/
private def hanDecideStepProg : PRAMProg :=
  .seq hanDecideGainsProg hanDecideUpdateProg

/-- Phase 3 program: initialize `reg 3 := 0` (`a`), `reg 6 := 1` (`2^0`) and loop `r = 0..d-1`. -/
def hanDecideProg : PRAMProg :=
  .seq (.setReg 3 (.const 0)) <|
  .seq (.setReg 6 (.const 1)) <|
  .forLoop 7 (.reg 2) hanDecideStepProg

/-- Phase 4 program: evaluate `hanAssign aFinal i` for all `i < n` into fresh `arr 0`. -/
def hanEvalOutputProg : PRAMProg :=
  .allocFill 0 15 (.reg 0)
    (parity2ChunkExpr (.land (.add (.reg 15) (.const 1)) (.reg 3)))

private theorem eval_hanDecideGainsProg {w n m r a : ℕ} {cs : List (XorConstraint n)}
    {s : PRAMState} {sc : List ℕ} {baseNext : ℕ}
    (hw : 4 ≤ w) (hBound : 16 * (n + m + 2) < 2 ^ w)
    (hLen : cs.length = m)
    (hWSum : ∑ e ∈ Finset.range m,
      (if h : e < m then (cs[e]'(hLen ▸ h)).wEq + (cs[e]'(hLen ▸ h)).wNe else 0) < 2 ^ w)
    (hsc : s.scope = sc) (hnx : baseNext ≤ s.nextArr)
    (he0 : s.env 0 = n) (he1 : s.env 1 = m)
    (he2 : s.env 2 = Nat.clog 2 (n + 1)) (he3 : s.env 3 = a)
    (he4 : s.env 4 = (Nat.clog 2 (n + 1) + 1) / 2)
    (he5 : s.env 5 = 2 ^ ((Nat.clog 2 (n + 1) + 1) / 2))
    (he6 : s.env 6 = 2 ^ r) (he7 : s.env 7 = r)
    (hr : r < Nat.clog 2 (n + 1)) (ha : a < 2 ^ r)
    (hAlloc : ∀ reg ∈ [4, 6, 9, 12, 13], AllocUnder sc baseNext (s.arrEnv reg))
    (hFresh : ∀ reg ∈ [2, 3, 4, 6, 9, 12, 13], ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hW : ∀ (e : ℕ) (he : e < m),
      s.mem (s.arrEnv 2) e = (cs[e]'(hLen ▸ he)).wEq ∧
      s.mem (s.arrEnv 3) e = (cs[e]'(hLen ▸ he)).wNe)
    (hPar : ∀ t < 2 ^ ((Nat.clog 2 (n + 1) + 1) / 2), s.mem (s.arrEnv 4) t = (natParity t).toNat)
    (hDiff : ∀ (e : ℕ) (he : e < m), s.mem (s.arrEnv 6) e = xorDiff (cs[e]'(hLen ▸ he)))
    (hIdx : ∀ p < m, s.mem (s.arrEnv 9) p < m)
    (hLo : s.mem (s.arrEnv 12) r ≤ s.mem (s.arrEnv 13) r)
    (hHi : s.mem (s.arrEnv 13) r ≤ m) :
    let len := s.mem (s.arrEnv 13) r - s.mem (s.arrEnv 12) r
    ∃ s' W D R T,
      Eval .crew w hanDecideGainsProg s s' W D R T ∧
      s'.scope = sc ∧ s'.nextArr = s.nextArr + 2 ∧
      s'.env 0 = n ∧ s'.env 1 = m ∧ s'.env 2 = Nat.clog 2 (n + 1) ∧
      s'.env 3 = a ∧ s'.env 4 = (Nat.clog 2 (n + 1) + 1) / 2 ∧
      s'.env 5 = 2 ^ ((Nat.clog 2 (n + 1) + 1) / 2) ∧
      s'.env 6 = 2 ^ r ∧ s'.env 7 = r ∧ s'.env 10 = len ∧
      (∀ reg ≤ 13, s'.arrEnv reg = s.arrEnv reg) ∧
      AllocUnder sc baseNext (s'.arrEnv 14) ∧
      AllocUnder sc baseNext (s'.arrEnv 15) ∧
      ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv 14) ∧
      ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv 15) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ q < len,
        let e := s.mem (s.arrEnv 9) (s.mem (s.arrEnv 12) r + q)
        s'.mem (s'.arrEnv 14) q =
          (if he : e < m then
            if natParity (xorDiff (cs[e]'(hLen ▸ he)) &&& a) = false
            then (cs[e]'(hLen ▸ he)).wEq else (cs[e]'(hLen ▸ he)).wNe
          else 0) ∧
        s'.mem (s'.arrEnv 15) q =
          (if he : e < m then
            if natParity (xorDiff (cs[e]'(hLen ▸ he)) &&& a) = true
            then (cs[e]'(hLen ▸ he)).wEq else (cs[e]'(hLen ▸ he)).wNe
          else 0)) ∧
      (∀ p, T p → AllocUnder sc baseNext p.1) ∧
      (∀ p, R p → (p.1 = s.arrEnv 2 ∧ p.2 < m) ∨ (p.1 = s.arrEnv 3 ∧ p.2 < m) ∨
        AllocUnder sc baseNext p.1) ∧
      W ≤ 100 * (len + 1) ∧ D ≤ 100 := by
  intro len
  set d := Nat.clog 2 (n + 1)
  set b := (d + 1) / 2
  set B := 2 ^ b
  set lo := s.mem (s.arrEnv 12) r
  set hi := s.mem (s.arrEnv 13) r
  have hPowD : 2 ^ d < 2 * (n + 1) := pow_clog_lt_two_mul (by omega)
  have hdLe2b : d ≤ 2 * b := by omega
  have hBLe : B ≤ 2 * (n + 1) := by
    have h1 : B ≤ 2 ^ d := by
      by_cases hd0 : d = 0
      · simp [B, b, hd0]
      · exact two_pow_le_of_le (by omega)
    omega
  have hPowR : 2 ^ r < 2 ^ d := Nat.pow_lt_pow_right (by omega) hr
  have hdLt : d < 2 ^ d := Nat.lt_pow_self (by omega : 1 < 2)
  let s1 := s.setReg 8 lo
  have hE1 : Eval .crew w (.setReg 8 (.load 12 (.reg 7))) s s1 2 2
      (fun p ↦ p = (s.arrEnv 12, r)) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [he7]; omega)) (by simp [he7]; omega))
      (by simp [he7, lo])
      (by funext p; simp [he7])
  let s2 := s1.setReg 9 hi
  have hE2 : Eval .crew w (.setReg 9 (.load 13 (.reg 7))) s1 s2 2 2
      (fun p ↦ p = (s.arrEnv 13, r)) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by simp [s1, he7]; omega))
        (by simp [s1, he7]; omega))
      (by simp [s1, he7, hi])
      (by funext p; simp [s1, he7])
  let s3 := s2.setReg 10 len
  have hE3 : Eval .crew w (.setReg 10 (.sub (.reg 9) (.reg 8))) s2 s3 3 3
      (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_sub (WExpr.fits_reg (by simp [s2]; omega))
        (WExpr.fits_reg (by simp [s2, s1]; omega)))
      (by simp [s2, s1, len, hi, lo])
      (by funext p; simp)
  have hs3_arr : s3.arrEnv = s.arrEnv := rfl
  have hs3_e3 : s3.env 3 = a := by simp [s3, s2, s1, he3]
  have hs3_e5 : s3.env 5 = B := by simp [s3, s2, s1, he5]
  have hs3_e8 : s3.env 8 = lo := by simp [s3, s2, s1]
  have hs3_e10 : s3.env 10 = len := by simp [s3, s2, s1]
  let g0Arr : ArrId := s.nextArr :: s.scope
  let g1Arr : ArrId := (s.nextArr + 1) :: s.scope
  have hAlloc14 : AllocUnder sc baseNext g0Arr :=
    hsc ▸ AllocUnder.mono hnx (AllocUnder.self s.scope s.nextArr)
  have hAlloc15 : AllocUnder sc baseNext g1Arr :=
    hsc ▸ AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1))
  have hFreshMem : ∀ reg ∈ [2, 3, 4, 6, 9, 12, 13], s.arrEnv reg ≠ g0Arr := fun reg hreg ↦
    AllocUnder.ne_of_not (hFresh reg hreg) (AllocUnder.self s.scope s.nextArr)
  have hStepHelper : ∀ (st : PRAMState) (q : ℕ), q < len →
      st.env 3 = a → st.env 5 = B → st.env 8 = lo →
      (∀ reg ≤ 13, st.arrEnv reg = s.arrEnv reg) →
      (∀ reg ∈ [2, 3, 4, 6, 9], ∀ j, st.mem (s.arrEnv reg) j = s.mem (s.arrEnv reg) j) →
      let env' := Function.update st.env 15 q
      let e := s.mem (s.arrEnv 9) (lo + q)
      hanStepElemExpr.Fits w st.mem st.arrEnv env' ∧
      hanStepElemExpr.eval w st.mem st.arrEnv env' = e ∧
      hanStepParExpr.Fits w st.mem st.arrEnv env' ∧
      (∀ he : e < m,
        hanStepParExpr.eval w st.mem st.arrEnv env' =
          (natParity (xorDiff (cs[e]'(hLen ▸ he)) &&& a)).toNat) ∧
      hanStepG0Expr.Fits w st.mem st.arrEnv env' ∧
      hanStepG1Expr.Fits w st.mem st.arrEnv env' := by
    intro st q hq h3 h5 h8 hArr hMem
    dsimp only
    set env' := Function.update st.env 15 q
    set e := s.mem (s.arrEnv 9) (lo + q)
    have hqM : lo + q < m := by omega
    have heM : e < m := hIdx (lo + q) hqM
    have hAddFit : (WExpr.add (.reg 8) (.reg 15)).Fits w st.mem st.arrEnv env' :=
      WExpr.fits_add
        (WExpr.fits_reg (by simp [env', h8]; omega))
        (WExpr.fits_reg (by simp [env']; omega))
        (by simp [env', h8]; omega)
    have hAddEv : (WExpr.add (.reg 8) (.reg 15)).eval w st.mem st.arrEnv env' = lo + q := by
      simp [env', h8]
    have hElemEv : hanStepElemExpr.eval w st.mem st.arrEnv env' = e := by
      simp only [hanStepElemExpr, WExpr.eval_load, hArr 9 (by omega), hAddEv, hMem 9 (by decide), e]
    have hElemFit : hanStepElemExpr.Fits w st.mem st.arrEnv env' :=
      WExpr.fits_load hAddFit (by
        rw [hArr 9 (by omega), hAddEv, hMem 9 (by decide)]; omega)
    have hDiffEv : (WExpr.load 6 hanStepElemExpr).eval w st.mem st.arrEnv env' =
        xorDiff (cs[e]'(hLen ▸ heM)) := by
      simp only [WExpr.eval_load, hArr 6 (by omega), hElemEv, hMem 6 (by decide), hDiff e heM]
    have hDiffLt : xorDiff (cs[e]'(hLen ▸ heM)) < 2 ^ d := xorDiff_lt_two_pow _
    have hDiffFit : (WExpr.load 6 hanStepElemExpr).Fits w st.mem st.arrEnv env' :=
      WExpr.fits_load hElemFit (by
        rw [hArr 6 (by omega), hElemEv, hMem 6 (by decide), hDiff e heM]; omega)
    have hAndFit : (WExpr.land (.load 6 hanStepElemExpr) (.reg 3)).Fits w st.mem st.arrEnv env' :=
      WExpr.fits_land hDiffFit (WExpr.fits_reg (by simp [env', h3]; omega))
    have hAndEv : (WExpr.land (.load 6 hanStepElemExpr) (.reg 3)).eval w st.mem st.arrEnv env' =
        xorDiff (cs[e]'(hLen ▸ heM)) &&& a := by
      change (WExpr.load 6 hanStepElemExpr).eval w st.mem st.arrEnv env' &&&
          (WExpr.reg 3).eval w st.mem st.arrEnv env' = _
      rw [hDiffEv]
      simp [env', h3]
    have hAndLt : (WExpr.land (.load 6 hanStepElemExpr) (.reg 3)).eval w st.mem st.arrEnv env' <
        2 ^ (2 * b) := by
      rw [hAndEv]
      exact lt_of_le_of_lt Nat.and_le_left
        (lt_of_lt_of_le hDiffLt (two_pow_le_of_le hdLe2b))
    have hParTbl : ∀ t < 2 ^ b, st.mem (st.arrEnv 4) t = (natParity t).toNat := fun t ht ↦ by
      rw [hArr 4 (by omega), hMem 4 (by decide)]; exact hPar t ht
    have hParFit : hanStepParExpr.Fits w st.mem st.arrEnv env' :=
      parity2ChunkExpr_fits (by omega) (by simp [env', h5, B]) (by omega) hParTbl hAndFit hAndLt
    have hParEv : ∀ he : e < m, hanStepParExpr.eval w st.mem st.arrEnv env' =
        (natParity (xorDiff (cs[e]'(hLen ▸ he)) &&& a)).toNat := fun he ↦ by
      rw [hanStepParExpr, parity2ChunkExpr_eval (by simp [env', h5, B]) hParTbl hAndLt, hAndEv]
    have hWLe := weight_at_le_sum hLen heM
    have hL2Fit : (WExpr.load 2 hanStepElemExpr).Fits w st.mem st.arrEnv env' :=
      WExpr.fits_load hElemFit (by
        rw [hArr 2 (by omega), hElemEv, hMem 2 (by decide), (hW e heM).1]; omega)
    have hL3Fit : (WExpr.load 3 hanStepElemExpr).Fits w st.mem st.arrEnv env' :=
      WExpr.fits_load hElemFit (by
        rw [hArr 3 (by omega), hElemEv, hMem 3 (by decide), (hW e heM).2]; omega)
    exact ⟨hElemFit, hElemEv, hParFit, hParEv,
      WExpr.fits_ite hParFit (fun _ ↦ hL3Fit) (fun _ ↦ hL2Fit),
      WExpr.fits_ite hParFit (fun _ ↦ hL2Fit) (fun _ ↦ hL3Fit)⟩
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 14) (var := 15)
      (lenExpr := .reg 10) (initExpr := hanStepG0Expr) (s := s3)
      (WExpr.fits_reg (by rw [hs3_e10]; omega))
      (fun q hq ↦ by
        have hql : q < len := by simpa [hs3_e10] using hq
        have hH := hStepHelper s3 q hql hs3_e3 hs3_e5 hs3_e8 (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
        exact ⟨by omega, hH.2.2.2.2.1⟩) with ⟨mem4, hE4, hw4, ho4⟩
  let s4 : PRAMState :=
    { s3 with mem := mem4, arrEnv := Function.update s3.arrEnv 14 g0Arr, nextArr := s3.nextArr + 1 }
  have hs4_mem : ∀ reg ∈ [2, 3, 4, 6, 9], ∀ j, s4.mem (s.arrEnv reg) j = s.mem (s.arrEnv reg) j :=
    fun reg hreg j ↦ by
      have hne : s.arrEnv reg ≠ g0Arr := hFreshMem reg (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg ⊢
        rcases hreg with rfl | rfl | rfl | rfl | rfl <;> tauto)
      exact ho4 _ _ (Or.inl hne)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 15) (var := 15)
      (lenExpr := .reg 10) (initExpr := hanStepG1Expr) (s := s4)
      (WExpr.fits_reg (by simp [s4, hs3_e10]; omega))
      (fun q hq ↦ by
        have hql : q < len := by simpa [s4, hs3_e10] using hq
        have hH := hStepHelper s4 q hql hs3_e3 hs3_e5 hs3_e8
          (fun reg hreg ↦ by simp [s4, hs3_arr, Function.update_of_ne (by omega : reg ≠ 14)])
          hs4_mem
        exact ⟨by omega, hH.2.2.2.2.2⟩) with ⟨mem5, hE5, hw5, ho5⟩
  let s5 : PRAMState :=
    { s4 with mem := mem5, arrEnv := Function.update s4.arrEnv 15 g1Arr, nextArr := s4.nextArr + 1 }
  have hNe01 : g0Arr ≠ g1Arr := by
    intro h; injection h with h0; omega
  have hReadsStep : ∀ (st : PRAMState) (q : ℕ) (p : ArrId × ℕ), q < len →
      st.env 8 = lo →
      (∀ reg ≤ 13, st.arrEnv reg = s.arrEnv reg) →
      (∀ reg ∈ [2, 3, 4, 6, 9], ∀ j, st.mem (s.arrEnv reg) j = s.mem (s.arrEnv reg) j) →
      (hanStepG0Expr.Reads w st.mem st.arrEnv (Function.update st.env 15 q) p ∨
       hanStepG1Expr.Reads w st.mem st.arrEnv (Function.update st.env 15 q) p) →
      (p.1 = s.arrEnv 2 ∧ p.2 < m) ∨ (p.1 = s.arrEnv 3 ∧ p.2 < m) ∨
        AllocUnder sc baseNext p.1 := by
    intro st q p hql h8 hArr hMem hr
    have hqM : lo + q < m := by omega
    have heM : s.mem (s.arrEnv 9) (lo + q) < m := hIdx (lo + q) hqM
    have hElemR : ∀ q', hanStepElemExpr.Reads w st.mem st.arrEnv (Function.update st.env 15 q) q' →
        AllocUnder sc baseNext q'.1 := fun q' hq' ↦ by
      simp only [hanStepElemExpr, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, false_or,
          or_false] at hq'
      rw [congrArg Prod.fst hq', hArr 9 (by omega)]; exact hAlloc 9 (by decide)
    have hElemEv : hanStepElemExpr.eval w st.mem st.arrEnv (Function.update st.env 15 q) =
        s.mem (s.arrEnv 9) (lo + q) := by
      simp only [hanStepElemExpr, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WordBinOp.eval_add, hArr 9 (by omega), Function.update_self,
          Function.update_of_ne (by decide : (8 : ℕ) ≠ 15), h8, hMem 9 (by decide)]
    have hParR : hanStepParExpr.Reads w st.mem st.arrEnv (Function.update st.env 15 q) p →
        AllocUnder sc baseNext p.1 := fun hp ↦ by
      dsimp only [hanStepParExpr] at hp
      rcases parity2ChunkExpr_reads_imp hp with h | h
      · simp only [WExpr.reads_binop, WExpr.reads_load, WExpr.reads_reg, or_false] at h
        rcases h with h | h
        · exact hElemR p h
        · rw [congrArg Prod.fst h, hArr 6 (by omega)]; exact hAlloc 6 (by decide)
      · rw [h, hArr 4 (by omega)]; exact hAlloc 4 (by decide)
    have hLoad2 : (WExpr.load 2 hanStepElemExpr).Reads w st.mem st.arrEnv
        (Function.update st.env 15 q) p →
        (p.1 = s.arrEnv 2 ∧ p.2 < m) ∨ AllocUnder sc baseNext p.1 := fun hp ↦ by
      simp only [WExpr.reads_load] at hp
      rcases hp with h | h
      · exact Or.inr (hElemR p h)
      · left; rw [h, hArr 2 (by omega), hElemEv]; exact ⟨rfl, heM⟩
    have hLoad3 : (WExpr.load 3 hanStepElemExpr).Reads w st.mem st.arrEnv
        (Function.update st.env 15 q) p →
        (p.1 = s.arrEnv 3 ∧ p.2 < m) ∨ AllocUnder sc baseNext p.1 := fun hp ↦ by
      simp only [WExpr.reads_load] at hp
      rcases hp with h | h
      · exact Or.inr (hElemR p h)
      · left; rw [h, hArr 3 (by omega), hElemEv]; exact ⟨rfl, heM⟩
    rcases hr with hr0 | hr1
    · rcases hr0 with hp | hbr
      · exact Or.inr (Or.inr (hParR hp))
      · split_ifs at hbr
        · rcases hLoad3 hbr with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rcases hLoad2 hbr with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
    · rcases hr1 with hp | hbr
      · exact Or.inr (Or.inr (hParR hp))
      · split_ifs at hbr
        · rcases hLoad2 hbr with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rcases hLoad3 hbr with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
  have hCost0 : hanStepG0Expr.cost = 32 := by decide
  have hCost1 : hanStepG1Expr.cost = 32 := by decide
  have hL4 : (WExpr.reg 10).eval w s3.mem s3.arrEnv s3.env = len := hs3_e10
  have hL5 : (WExpr.reg 10).eval w s4.mem s4.arrEnv s4.env = len := hs3_e10
  refine ⟨s5, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 hE5))),
    hsc, rfl,
    by simp [s5, s4, s3, s2, s1, he0],
    by simp [s5, s4, s3, s2, s1, he1],
    by simp [s5, s4, s3, s2, s1, he2],
    by simp [s5, s4, s3, s2, s1, he3],
    by simp [s5, s4, s3, s2, s1, he4],
    by simp [s5, s4, s3, s2, s1, he5],
    by simp [s5, s4, s3, s2, s1, he6],
    by simp [s5, s4, s3, s2, s1, he7],
    by simp [s5, s4, s3, s2, s1, len],
    fun reg hreg ↦ by
      simp [s5, s4, hs3_arr, Function.update_of_ne (by omega : reg ≠ 15),
        Function.update_of_ne (by omega : reg ≠ 14)],
    by simpa [s5, s4] using hAlloc14,
    by simpa [s5] using hAlloc15,
    by
      change ¬ AllocUnder s.scope (s.nextArr + 2) g0Arr
      exact not_allocUnder_cons_of_lt (by omega),
    by
      change ¬ AllocUnder s.scope (s.nextArr + 2) g1Arr
      exact not_allocUnder_cons_of_lt (by omega),
    fun aid j hAu ↦ by
      have hne1 : aid ≠ g1Arr := AllocUnder.ne_of_not hAu
        (AllocUnder.mono (by omega) (AllocUnder.self s.scope (s.nextArr + 1)))
      have hne0 : aid ≠ g0Arr := AllocUnder.ne_of_not hAu (AllocUnder.self s.scope s.nextArr)
      exact (ho5 aid j (Or.inl hne1)).trans (ho4 aid j (Or.inl hne0)),
    ?_,
    fun p hp ↦ by
      rcases hp with h | h | h | h | h
      · exact False.elim h
      · exact False.elim h
      · exact False.elim h
      · rw [h.1]; exact hAlloc14
      · rw [h.1]; exact hAlloc15,
    fun p hp ↦ by
      rcases hp with h | h | h | h | h
      · rw [h]; exact Or.inr (Or.inr (hAlloc 12 (by decide)))
      · rw [h]; exact Or.inr (Or.inr (hAlloc 13 (by decide)))
      · exact False.elim h
      · rcases h with hr | ⟨q, hq, hri⟩
        · exact False.elim hr
        · have hql : q < len := by simpa [hs3_e10] using hq
          exact hReadsStep s3 q p hql hs3_e8 (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (Or.inl hri)
      · rcases h with hr | ⟨q, hq, hri⟩
        · exact False.elim hr
        · have hql : q < len := by simpa [s4, hs3_e10] using hq
          exact hReadsStep s4 q p hql hs3_e8
            (fun reg hreg ↦ by simp [s4, hs3_arr, Function.update_of_ne (by omega : reg ≠ 14)])
            hs4_mem (Or.inr hri),
    by rw [hL4, hL5, hCost0, hCost1]; simp; omega,
    by rw [hCost0, hCost1]; simp⟩
  intro q hq
  set e := s.mem (s.arrEnv 9) (lo + q)
  have hqM : lo + q < m := by omega
  have heM : e < m := hIdx (lo + q) hqM
  have hH3 := hStepHelper s3 q hq hs3_e3 hs3_e5 hs3_e8 (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hH4 := hStepHelper s4 q hq hs3_e3 hs3_e5 hs3_e8
    (fun reg hreg ↦ by simp [s4, hs3_arr, Function.update_of_ne (by omega : reg ≠ 14)]) hs4_mem
  have hg0 : s5.mem (s5.arrEnv 14) q =
      hanStepG0Expr.eval w s3.mem s3.arrEnv (Function.update s3.env 15 q) := by
    have hArr14 : s5.arrEnv 14 = g0Arr := by simp [s5, s4]
    rw [hArr14]
    change mem5 g0Arr q = _
    rw [ho5 g0Arr q (Or.inl hNe01)]
    exact hw4 q (by simpa [hs3_e10] using hq)
  have hg1 : s5.mem (s5.arrEnv 15) q =
      hanStepG1Expr.eval w s4.mem s4.arrEnv (Function.update s4.env 15 q) := by
    have hArr15 : s5.arrEnv 15 = g1Arr := by simp [s5]
    rw [hArr15]
    exact hw5 q (by simpa [s4, hs3_e10] using hq)
  have hPar3 : hanStepParExpr.eval w s3.mem s3.arrEnv (Function.update s3.env 15 q) =
      (natParity (xorDiff (cs[e]'(hLen ▸ heM)) &&& a)).toNat := hH3.2.2.2.1 heM
  have hPar4 : hanStepParExpr.eval w s4.mem s4.arrEnv (Function.update s4.env 15 q) =
      (natParity (xorDiff (cs[e]'(hLen ▸ heM)) &&& a)).toNat := hH4.2.2.2.1 heM
  have hE3v := hH3.2.1
  have hE4v := hH4.2.1
  constructor
  · rw [hg0]
    change (if hanStepParExpr.eval w s3.mem s3.arrEnv (Function.update s3.env 15 q) ≠ 0
      then s3.mem (s3.arrEnv 3)
        (hanStepElemExpr.eval w s3.mem s3.arrEnv (Function.update s3.env 15 q))
      else s3.mem (s3.arrEnv 2)
        (hanStepElemExpr.eval w s3.mem s3.arrEnv (Function.update s3.env 15 q))) = _
    rw [hPar3, hE3v, hs3_arr]
    change (if (natParity (xorDiff (cs[e]'(hLen ▸ heM)) &&& a)).toNat ≠ 0
      then s.mem (s.arrEnv 3) e else s.mem (s.arrEnv 2) e) =
      if he : e < m then
        if natParity (xorDiff (cs[e]'(hLen ▸ he)) &&& a) = false
        then (cs[e]'(hLen ▸ he)).wEq else (cs[e]'(hLen ▸ he)).wNe
      else 0
    simp only [heM, dite_true, (hW e heM).1, (hW e heM).2]
    cases natParity (xorDiff (cs[e]'(hLen ▸ heM)) &&& a) <;> simp
  · rw [hg1]
    have ha2 : s4.arrEnv 2 = s.arrEnv 2 := by simp [s4, hs3_arr]
    have ha3 : s4.arrEnv 3 = s.arrEnv 3 := by simp [s4, hs3_arr]
    change (if hanStepParExpr.eval w s4.mem s4.arrEnv (Function.update s4.env 15 q) ≠ 0
      then s4.mem (s4.arrEnv 2)
        (hanStepElemExpr.eval w s4.mem s4.arrEnv (Function.update s4.env 15 q))
      else s4.mem (s4.arrEnv 3)
        (hanStepElemExpr.eval w s4.mem s4.arrEnv (Function.update s4.env 15 q))) = _
    rw [hPar4, hE4v, ha2, ha3, hs4_mem 2 (by decide), hs4_mem 3 (by decide)]
    change (if (natParity (xorDiff (cs[e]'(hLen ▸ heM)) &&& a)).toNat ≠ 0
      then s.mem (s.arrEnv 2) e else s.mem (s.arrEnv 3) e) =
      if he : e < m then
        if natParity (xorDiff (cs[e]'(hLen ▸ he)) &&& a) = true
        then (cs[e]'(hLen ▸ he)).wEq else (cs[e]'(hLen ▸ he)).wNe
      else 0
    simp only [heM, dite_true, (hW e heM).1, (hW e heM).2]
    cases natParity (xorDiff (cs[e]'(hLen ▸ heM)) &&& a) <;> simp

private theorem eval_hanDecideUpdateProg {w n m r a len gain0 gain1 : ℕ}
    {s : PRAMState} {sc : List ℕ} {baseNext : ℕ}
    (hw : 4 ≤ w) (hBound : 16 * (n + m + 2) < 2 ^ w)
    (hsc : s.scope = sc) (hnx : baseNext ≤ s.nextArr)
    (he0 : s.env 0 = n) (he1 : s.env 1 = m)
    (he2 : s.env 2 = Nat.clog 2 (n + 1)) (he3 : s.env 3 = a)
    (he4 : s.env 4 = (Nat.clog 2 (n + 1) + 1) / 2)
    (he5 : s.env 5 = 2 ^ ((Nat.clog 2 (n + 1) + 1) / 2))
    (he6 : s.env 6 = 2 ^ r) (he10 : s.env 10 = len)
    (hr : r < Nat.clog 2 (n + 1)) (ha : a < 2 ^ r) (hlen : len ≤ m)
    (hAlloc14 : AllocUnder sc baseNext (s.arrEnv 14))
    (hAlloc15 : AllocUnder sc baseNext (s.arrEnv 15))
    (hFresh15 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 15))
    (hSum0 : ∑ q ∈ Finset.range len, s.mem (s.arrEnv 14) q = gain0)
    (hSum1 : ∑ q ∈ Finset.range len, s.mem (s.arrEnv 15) q = gain1)
    (hg0Lt : gain0 < 2 ^ w) (hg1Lt : gain1 < 2 ^ w) :
    ∃ s' W D R T,
      Eval .crew w hanDecideUpdateProg s s' W D R T ∧
      s'.scope = sc ∧ s'.nextArr = s.nextArr + 2 ∧
      s'.env 0 = n ∧ s'.env 1 = m ∧ s'.env 2 = Nat.clog 2 (n + 1) ∧
      s'.env 3 = (if gain0 < gain1 then a + 2 ^ r else a) ∧
      s'.env 4 = (Nat.clog 2 (n + 1) + 1) / 2 ∧
      s'.env 5 = 2 ^ ((Nat.clog 2 (n + 1) + 1) / 2) ∧
      s'.env 6 = 2 ^ (r + 1) ∧
      (∀ reg ≤ 13, s'.arrEnv reg = s.arrEnv reg) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ p, T p → AllocUnder sc baseNext p.1) ∧
      (∀ p, R p → AllocUnder sc baseNext p.1) ∧
      W ≤ 760 * (len + 1) ∧
      D ≤ 360 * (Nat.clog 2 m + 1) := by
  set d := Nat.clog 2 (n + 1)
  have hPowD : 2 ^ d < 2 * (n + 1) := pow_clog_lt_two_mul (by omega)
  have hPowR1 : 2 ^ (r + 1) ≤ 2 ^ d := two_pow_le_of_le (by omega)
  have hClogLe : Nat.clog 2 len ≤ Nat.clog 2 m := Nat.clog_mono_right 2 hlen
  let sc1 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ ([WExpr.reg 10].map (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv ([14].getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  have hsc1_0 : sc1.env 0 = len := he10
  have hsc1_a0 : sc1.arrEnv 0 = s.arrEnv 14 := rfl
  rcases eval_prefixSumProg (w := w) (s := sc1) hw (by rw [hsc1_0]; omega)
      (by rw [hsc1_0, hsc1_a0, hSum0]; exact hg0Lt) with
    ⟨sb1, W1, D1, R1, T1, hEb1, _, _, _, hTb1, hRb1, hsb1_0, _, hW1, hD1⟩
  rw [hsc1_0, hsc1_a0, hSum0] at hsb1_0
  rw [hsc1_0] at hW1 hD1
  have hCall1 : Eval .crew w (.call [.reg 10] [14] [11] [] prefixSumProg) s _ _ _ _ _ :=
    Eval.call (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [he10]; omega)) hEb1
  set s1 : PRAMState :=
    { s with
      mem := sb1.mem
      env := writeRegs s.env [11] ((List.range 1).map sb1.env)
      arrEnv := writeRegs s.arrEnv [] ((List.range 0).map sb1.arrEnv)
      nextArr := s.nextArr + 1 }
  have hs1_pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid j = s.mem aid j :=
    fun aid j hAu ↦ Eval.mem_eq_of_not_writes hEb1 fun hT ↦
      hAu (AllocUnder.of_child (hTb1 aid j hT))
  have hs1_arr : s1.arrEnv = s.arrEnv := rfl
  have hs1_e10 : s1.env 10 = len := by simp [s1, he10]
  have hs1_e11 : s1.env 11 = gain0 := by simp [s1, hsb1_0]
  have hs1_e3 : s1.env 3 = a := by simp [s1, he3]
  have hs1_e6 : s1.env 6 = 2 ^ r := by simp [s1, he6]
  have hs1_sum1 : ∑ q ∈ Finset.range len, s1.mem (s1.arrEnv 15) q = gain1 := by
    rw [hs1_arr, ← hSum1]
    exact Finset.sum_congr rfl fun q _ ↦ hs1_pres _ _ hFresh15
  let sc2 : PRAMState :=
    { mem := s1.mem
      env := fun i ↦ ([WExpr.reg 10].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD i 0
      arrEnv := fun i ↦ s1.arrEnv ([15].getD i 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hsc2_0 : sc2.env 0 = len := hs1_e10
  have hsc2_a0 : sc2.arrEnv 0 = s1.arrEnv 15 := rfl
  rcases eval_prefixSumProg (w := w) (s := sc2) hw (by rw [hsc2_0]; omega)
      (by rw [hsc2_0, hsc2_a0, hs1_sum1]; exact hg1Lt) with
    ⟨sb2, W2, D2, R2, T2, hEb2, _, _, _, hTb2, hRb2, hsb2_0, _, hW2, hD2⟩
  rw [hsc2_0, hsc2_a0, hs1_sum1] at hsb2_0
  rw [hsc2_0] at hW2 hD2
  have hCall2 : Eval .crew w (.call [.reg 10] [15] [12] [] prefixSumProg) s1 _ _ _ _ _ :=
    Eval.call (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs1_e10]; omega)) hEb2
  set s2 : PRAMState :=
    { s1 with
      mem := sb2.mem
      env := writeRegs s1.env [12] ((List.range 1).map sb2.env)
      arrEnv := writeRegs s1.arrEnv [] ((List.range 0).map sb2.arrEnv)
      nextArr := s1.nextArr + 1 }
  have hs2_e11 : s2.env 11 = gain0 := by simp [s2, hs1_e11]
  have hs2_e12 : s2.env 12 = gain1 := by simp [s2, hsb2_0]
  have hs2_e3 : s2.env 3 = a := by simp [s2, hs1_e3]
  have hs2_e6 : s2.env 6 = 2 ^ r := by simp [s2, hs1_e6]
  have hLtFit : (WExpr.lt (.reg 11) (.reg 12)).Fits w s2.mem s2.arrEnv s2.env :=
    WExpr.fits_lt (by omega) (WExpr.fits_reg (by rw [hs2_e11]; exact hg0Lt))
      (WExpr.fits_reg (by rw [hs2_e12]; exact hg1Lt))
  have hAdd3Fit : (WExpr.add (.reg 3) (.reg 6)).Fits w s2.mem s2.arrEnv s2.env :=
    WExpr.fits_add (WExpr.fits_reg (by rw [hs2_e3]; omega))
      (WExpr.fits_reg (by rw [hs2_e6]; omega))
      (by simp only [WExpr.eval_reg, hs2_e3, hs2_e6]; rw [pow_succ] at hPowR1; omega)
  let s3 := s2.setReg 3 (if gain0 < gain1 then a + 2 ^ r else a)
  have hE3 : Eval .crew w
      (.setReg 3 (.ite (.lt (.reg 11) (.reg 12)) (.add (.reg 3) (.reg 6)) (.reg 3)))
      s2 s3 8 8 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_ite hLtFit (fun _ ↦ hAdd3Fit) (fun _ ↦ WExpr.fits_reg (by rw [hs2_e3]; omega)))
      (by
        simp only [WExpr.eval_reg, WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_lt,
            WordBinOp.eval_add, hs2_e11, hs2_e12, hs2_e3, hs2_e6]
        split_ifs <;> simp_all)
      (by
        funext p
        simp only [WExpr.reads_reg, WExpr.reads_binop, WExpr.reads_ite, false_or, or_false]
        split_ifs <;> rfl)
  let s4 := s3.setReg 6 (2 ^ (r + 1))
  have hs3_e6 : s3.env 6 = 2 ^ r := by simp [s3, hs2_e6]
  have hs1Nx : s1.nextArr = s.nextArr + 1 := rfl
  have hE4 : Eval .crew w (.setReg 6 (.add (.reg 6) (.reg 6))) s3 s4 3 3
      (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_add (WExpr.fits_reg (by rw [hs3_e6]; omega))
        (WExpr.fits_reg (by rw [hs3_e6]; omega))
        (by simp only [WExpr.eval_reg, hs3_e6]; rw [pow_succ] at hPowR1; omega))
      (by simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, hs3_e6, pow_succ]; omega)
      (by funext p; simp)
  refine ⟨s4, _, _, _, _, Eval.seq hCall1 (Eval.seq hCall2 (Eval.seq hE3 hE4)),
    hsc, rfl,
    by simp [s4, s3, s2, s1, he0],
    by simp [s4, s3, s2, s1, he1],
    by simp [s4, s3, s2, s1, he2],
    by simp [s4, s3],
    by simp [s4, s3, s2, s1, he4],
    by simp [s4, s3, s2, s1, he5],
    by simp [s4],
    fun _ _ ↦ rfl,
    fun aid j hAu ↦ by
      have h2 : s2.mem aid j = s1.mem aid j :=
        Eval.mem_eq_of_not_writes hEb2 fun hT ↦
          hAu (AllocUnder.mono (Nat.le_succ _) (AllocUnder.of_child (hTb2 aid j hT)))
      exact h2.trans (hs1_pres aid j hAu),
    fun p hp ↦ by
      rcases hp with h | h | h | h
      · exact hsc ▸ AllocUnder.mono hnx (AllocUnder.of_child (hTb1 p.1 p.2 h))
      · exact hsc ▸ AllocUnder.mono (by omega) (AllocUnder.of_child (hTb2 p.1 p.2 h))
      · exact False.elim h
      · exact False.elim h,
    fun p hp ↦ by
      rcases hp with h | h | h | h
      · rcases h with ⟨e, he, hr'⟩ | hrc
        · simp only [List.mem_singleton] at he; subst he; exact False.elim hr'
        · rcases hRb1 p.1 p.2 hrc with ⟨ha0, _⟩ | hAu
          · rw [ha0, hsc1_a0]; exact hAlloc14
          · exact hsc ▸ AllocUnder.mono hnx (AllocUnder.of_child hAu)
      · rcases h with ⟨e, he, hr'⟩ | hrc
        · simp only [List.mem_singleton] at he; subst he; exact False.elim hr'
        · rcases hRb2 p.1 p.2 hrc with ⟨ha0, _⟩ | hAu
          · rw [ha0, hsc2_a0, hs1_arr]; exact hAlloc15
          · exact hsc ▸ AllocUnder.mono (by omega) (AllocUnder.of_child hAu)
      · exact False.elim h
      · exact False.elim h,
    by simp; omega,
    by simp; omega⟩

private theorem eval_hanDecideProg {w n m : ℕ} {cs : List (XorConstraint n)}
    {s : PRAMState} {sc : List ℕ} {baseNext : ℕ}
    (hw : 4 ≤ w) (hBound : 16 * (n + m + 2) < 2 ^ w)
    (hLen : cs.length = m)
    (hWSum : ∑ e ∈ Finset.range m,
      (if h : e < m then (cs[e]'(hLen ▸ h)).wEq + (cs[e]'(hLen ▸ h)).wNe else 0) < 2 ^ w)
    (hsc : s.scope = sc) (hnx : baseNext ≤ s.nextArr)
    (he0 : s.env 0 = n) (he1 : s.env 1 = m)
    (he2 : s.env 2 = Nat.clog 2 (n + 1))
    (he4 : s.env 4 = (Nat.clog 2 (n + 1) + 1) / 2)
    (he5 : s.env 5 = 2 ^ ((Nat.clog 2 (n + 1) + 1) / 2))
    (hAlloc : ∀ reg ∈ [4, 6, 9, 12, 13], AllocUnder sc baseNext (s.arrEnv reg))
    (hFresh : ∀ reg ∈ [2, 3, 4, 6, 9, 12, 13], ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hW : ∀ (e : ℕ) (he : e < m),
      s.mem (s.arrEnv 2) e = (cs[e]'(hLen ▸ he)).wEq ∧
      s.mem (s.arrEnv 3) e = (cs[e]'(hLen ▸ he)).wNe)
    (hPar : ∀ t < 2 ^ ((Nat.clog 2 (n + 1) + 1) / 2), s.mem (s.arrEnv 4) t = (natParity t).toNat)
    (hDiff : ∀ (e : ℕ) (he : e < m), s.mem (s.arrEnv 6) e = xorDiff (cs[e]'(hLen ▸ he)))
    (hIdx : ∀ p < m, s.mem (s.arrEnv 9) p < m)
    (hBkt : ∀ r < Nat.clog 2 (n + 1),
      s.mem (s.arrEnv 12) r ≤ s.mem (s.arrEnv 13) r ∧
      s.mem (s.arrEnv 13) r ≤ m ∧
      ∀ (f : XorConstraint n → ℕ),
        ∑ q ∈ Finset.range (s.mem (s.arrEnv 13) r - s.mem (s.arrEnv 12) r),
          (if h : s.mem (s.arrEnv 9) (s.mem (s.arrEnv 12) r + q) < m then
            f (cs[s.mem (s.arrEnv 9) (s.mem (s.arrEnv 12) r + q)]'(hLen ▸ h))
          else 0) =
        ((xorBucket cs r).map f).sum)
    (hSumLen : ∑ r ∈ Finset.range (Nat.clog 2 (n + 1)),
      (s.mem (s.arrEnv 13) r - s.mem (s.arrEnv 12) r) ≤ m) :
    ∃ s' W D R T bits,
      Eval .crew w hanDecideProg s s' W D R T ∧
      s'.scope = sc ∧ s.nextArr ≤ s'.nextArr ∧
      s'.env 0 = n ∧ s'.env 3 = hanPartialSeed bits (Nat.clog 2 (n + 1)) ∧
      s'.env 5 = 2 ^ ((Nat.clog 2 (n + 1) + 1) / 2) ∧
      s'.arrEnv 4 = s.arrEnv 4 ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ r < Nat.clog 2 (n + 1),
        hanBucketGain (xorBucket cs r) (hanPartialSeed bits r) (!bits r) ≤
          hanBucketGain (xorBucket cs r) (hanPartialSeed bits r) (bits r)) ∧
      (∀ p, T p → AllocUnder sc baseNext p.1) ∧
      (∀ p, R p → (p.1 = s.arrEnv 2 ∧ p.2 < m) ∨ (p.1 = s.arrEnv 3 ∧ p.2 < m) ∨
        AllocUnder sc baseNext p.1) ∧
      W ≤ 900 * (n + m + 2) ∧
      D ≤ 470 * Nat.clog 2 (n + 1) * (Nat.clog 2 m + 1) + 10 := by
  set d := Nat.clog 2 (n + 1)
  have hPowD : 2 ^ d < 2 * (n + 1) := pow_clog_lt_two_mul (by omega)
  have hdLeN : d ≤ n + 1 := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr
    (Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 2)))
  have hdLt : d < 2 ^ d := Nat.lt_pow_self (by omega : 1 < 2)
  let s1 := s.setReg 3 0
  have hE1 : Eval .crew w (.setReg 3 (.const 0)) s s1 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq (WExpr.fits_const (by omega)) rfl (by funext p; rfl)
  let s2 := s1.setReg 6 1
  have hE2 : Eval .crew w (.setReg 6 (.const 1)) s1 s2 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq (WExpr.fits_const (by omega)) rfl (by funext p; rfl)
  let Inv (k : ℕ) (st : PRAMState) : Prop :=
    k ≤ d ∧ st.scope = sc ∧ s.nextArr ≤ st.nextArr ∧
    st.env 0 = n ∧ st.env 1 = m ∧ st.env 2 = d ∧
    st.env 4 = (d + 1) / 2 ∧ st.env 5 = 2 ^ ((d + 1) / 2) ∧ st.env 6 = 2 ^ k ∧
    (∀ reg ≤ 13, st.arrEnv reg = s.arrEnv reg) ∧
    (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → st.mem aid j = s.mem aid j) ∧
    ∃ bits : ℕ → Bool,
      st.env 3 = hanPartialSeed bits k ∧
      ∀ r < k,
        hanBucketGain (xorBucket cs r) (hanPartialSeed bits r) (!bits r) ≤
          hanBucketGain (xorBucket cs r) (hanPartialSeed bits r) (bits r)
  have hInv0 : Inv 0 s2 :=
    ⟨Nat.zero_le d, hsc, le_refl _,
      by simp [s2, s1, he0],
      by simp [s2, s1, he1],
      by simp [s2, s1, he2],
      by simp [s2, s1, he4],
      by simp [s2, s1, he5],
      by simp [s2, s1],
      fun _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      ⟨fun _ ↦ false, by simp [s2, s1, hanPartialSeed_zero],
        fun _ hr ↦ by omega⟩⟩
  let lenAt : ℕ → ℕ := fun r ↦ s.mem (s.arrEnv 13) r - s.mem (s.arrEnv 12) r
  have hLoop := Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 7)
    (countExpr := .reg 2) (body := hanDecideStepProg) (s := s2)
    (WExpr.fits_reg (by simp [s2, s1, he2]; omega))
    Inv
    (fun r ↦ 860 * (lenAt r + 1))
    (fun _ ↦ 460 * (Nat.clog 2 m + 1))
    (fun _ p ↦ (p.1 = s.arrEnv 2 ∧ p.2 < m) ∨ (p.1 = s.arrEnv 3 ∧ p.2 < m) ∨
      AllocUnder sc baseNext p.1)
    (fun _ p ↦ AllocUnder sc baseNext p.1)
    hInv0
    (fun r hr st hInv ↦ by
      have hrd : r < d := by simpa [s2, s1, he2] using hr
      rcases hInv with ⟨_, hstSc, hstNx, hst0, hst1, hst2, hst4, hst5, hst6,
        hstArr, hstPres, bits, hst3, hBitsOpt⟩
      let st0 : PRAMState := st.setReg 7 r
      have hMemEq : ∀ reg ∈ [2, 3, 4, 6, 9, 12, 13], ∀ j,
          st0.mem (st0.arrEnv reg) j = s.mem (s.arrEnv reg) j := fun reg hreg j ↦ by
        have hle : reg ≤ 13 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
          rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        rw [show st0.arrEnv reg = s.arrEnv reg from hstArr reg hle]
        exact hstPres _ _ (hFresh reg hreg)
      have hFreshSt : ∀ reg ∈ [2, 3, 4, 6, 9, 12, 13],
          ¬ AllocUnder st0.scope st0.nextArr (st0.arrEnv reg) := fun reg hreg hA ↦ by
        have hle : reg ≤ 13 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
          rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        rw [show st0.arrEnv reg = s.arrEnv reg from hstArr reg hle] at hA
        exact hFresh reg hreg (AllocUnder.mono hstNx (hsc ▸ hstSc ▸ hA))
      have hAllocSt : ∀ reg ∈ [4, 6, 9, 12, 13], AllocUnder sc baseNext (st0.arrEnv reg) :=
        fun reg hreg ↦ by
          have hle : reg ≤ 13 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
            rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [show st0.arrEnv reg = s.arrEnv reg from hstArr reg hle]
          exact hAlloc reg hreg
      have hLoEq : st0.mem (st0.arrEnv 12) r = s.mem (s.arrEnv 12) r := hMemEq 12 (by decide) r
      have hHiEq : st0.mem (st0.arrEnv 13) r = s.mem (s.arrEnv 13) r := hMemEq 13 (by decide) r
      have hst0Nx : st0.nextArr = st.nextArr := rfl
      rcases hBkt r hrd with ⟨hLo, hHi, hSumF⟩
      rcases eval_hanDecideGainsProg (w := w) (n := n) (m := m) (r := r)
          (a := hanPartialSeed bits r) (cs := cs) (s := st0) (sc := sc) (baseNext := baseNext)
          hw hBound hLen hWSum hstSc (by omega)
          (by simp [st0, hst0])
          (by simp [st0, hst1])
          (by simpa [st0] using hst2)
          (by simp [st0, hst3])
          (by simpa [st0] using hst4)
          (by simpa [st0] using hst5)
          (by simp [st0, hst6])
          (by simp [st0])
          hrd (hanPartialSeed_lt bits r) hAllocSt hFreshSt
          (fun e he ↦ ⟨by rw [hMemEq 2 (by decide)]; exact (hW e he).1,
            by rw [hMemEq 3 (by decide)]; exact (hW e he).2⟩)
          (fun t ht ↦ by rw [hMemEq 4 (by decide)]; exact hPar t ht)
          (fun e he ↦ by rw [hMemEq 6 (by decide)]; exact hDiff e he)
          (fun p hp ↦ by rw [hMemEq 9 (by decide)]; exact hIdx p hp)
          (by rw [hLoEq, hHiEq]; exact hLo)
          (by rw [hHiEq]; exact hHi) with
        ⟨st1, Wg, Dg, Rg, Tg, hEg, hst1Sc, hst1Nx, hst1_0, hst1_1, hst1_2, hst1_3,
          hst1_4, hst1_5, hst1_6, _, hst1_10, hst1Arr, hst1A14, hst1A15, _, hst1F15,
          hst1Pres, hst1Vals, hTg, hRg, hWg, hDg⟩
      have hLenEq : st0.mem (st0.arrEnv 13) r - st0.mem (st0.arrEnv 12) r = lenAt r := by
        rw [hHiEq, hLoEq]
      rw [hLenEq] at hst1_10 hst1Vals hWg
      have hSum0Eq : ∑ q ∈ Finset.range (lenAt r), st1.mem (st1.arrEnv 14) q =
          hanBucketGain (xorBucket cs r) (hanPartialSeed bits r) false := by
        rw [hanBucketGain_eq_sum]
        rw [← hSumF (fun c ↦
          if natParity (xorDiff c &&& hanPartialSeed bits r) = false then c.wEq else c.wNe)]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hql := Finset.mem_range.mp hq
        have hv := (hst1Vals q hql).1
        rw [hLoEq, hMemEq 9 (by decide)] at hv
        exact hv
      have hSum1Eq : ∑ q ∈ Finset.range (lenAt r), st1.mem (st1.arrEnv 15) q =
          hanBucketGain (xorBucket cs r) (hanPartialSeed bits r) true := by
        rw [hanBucketGain_eq_sum]
        rw [← hSumF (fun c ↦
          if natParity (xorDiff c &&& hanPartialSeed bits r) = true then c.wEq else c.wNe)]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hql := Finset.mem_range.mp hq
        have hv := (hst1Vals q hql).2
        rw [hLoEq, hMemEq 9 (by decide)] at hv
        exact hv
      have hSumBound : ∑ e ∈ Finset.range cs.length,
          (if h : e < cs.length then (cs[e]'h).wEq + (cs[e]'h).wNe else 0) < 2 ^ w := by
        simpa [hLen] using hWSum
      have hg0Lt := lt_of_le_of_lt (hanBucketGain_le_sum cs r (hanPartialSeed bits r) false)
        hSumBound
      have hg1Lt := lt_of_le_of_lt (hanBucketGain_le_sum cs r (hanPartialSeed bits r) true)
        hSumBound
      rcases eval_hanDecideUpdateProg (w := w) (n := n) (m := m) (r := r)
          (a := hanPartialSeed bits r) (len := lenAt r)
          (gain0 := hanBucketGain (xorBucket cs r) (hanPartialSeed bits r) false)
          (gain1 := hanBucketGain (xorBucket cs r) (hanPartialSeed bits r) true)
          (s := st1) (sc := sc) (baseNext := baseNext)
          hw hBound hst1Sc (by omega) hst1_0 hst1_1 hst1_2 hst1_3 hst1_4 hst1_5 hst1_6 hst1_10
          hrd (hanPartialSeed_lt bits r) (by omega) hst1A14 hst1A15 hst1F15
          hSum0Eq hSum1Eq hg0Lt hg1Lt with
        ⟨st2, Wu, Du, Ru, Tu, hEu, hst2Sc, hst2Nx, hst2_0, hst2_1, hst2_2, hst2_3,
          hst2_4, hst2_5, hst2_6, hst2Arr, hst2Pres, hTu, hRu, hWu, hDu⟩
      let bitR : Bool := decide
        (hanBucketGain (xorBucket cs r) (hanPartialSeed bits r) false <
          hanBucketGain (xorBucket cs r) (hanPartialSeed bits r) true)
      let bits' : ℕ → Bool := Function.update bits r bitR
      have hSeedCon : ∀ j ≤ r, hanPartialSeed bits' j = hanPartialSeed bits j := fun j hj ↦
        hanPartialSeed_congr fun i hi ↦ by simp [bits', Function.update_of_ne (by omega : i ≠ r)]
      have hSeedSucc : st2.env 3 = hanPartialSeed bits' (r + 1) := by
        rw [hst2_3, hanPartialSeed_succ, hSeedCon r (le_refl r)]
        simp only [bits', Function.update_self, bitR]
        split_ifs with hlt <;> simp [hlt]
      have hOpt' : ∀ j < r + 1,
          hanBucketGain (xorBucket cs j) (hanPartialSeed bits' j) (!bits' j) ≤
            hanBucketGain (xorBucket cs j) (hanPartialSeed bits' j) (bits' j) := fun j hj ↦ by
        by_cases hEq : j = r
        · rw [hEq, hSeedCon r (le_refl r)]
          simp only [bits', Function.update_self, bitR]
          by_cases hlt : hanBucketGain (xorBucket cs r) (hanPartialSeed bits r) false <
              hanBucketGain (xorBucket cs r) (hanPartialSeed bits r) true
          · simp only [hlt, decide_true, Bool.not_true]; omega
          · simp only [hlt, decide_false, Bool.not_false]; omega
        · have hjlt : j < r := by omega
          rw [hSeedCon j (by omega)]
          have hbj : bits' j = bits j := Function.update_of_ne (by omega) _ _
          rw [hbj]
          exact hBitsOpt j hjlt
      have hClogPos : 1 ≤ Nat.clog 2 m + 1 := Nat.succ_le_succ (Nat.zero_le _)
      refine ⟨by omega, st2, Wg + Wu, Dg + Du, _, _, Eval.seq hEg hEu, ?_, by omega, by omega,
        fun p hp ↦ ?_, fun p hp ↦ ?_⟩
      · refine ⟨by omega, hst2Sc, by omega, hst2_0, hst2_1, hst2_2, hst2_4, hst2_5, hst2_6,
          fun reg hreg ↦ by rw [hst2Arr reg hreg, hst1Arr reg hreg]; exact hstArr reg hreg,
          fun aid j hAu ↦ by
            have h2 := hst2Pres aid j fun hA ↦
              hAu (AllocUnder.mono (by omega) (hsc ▸ hst1Sc ▸ hA))
            have h1 := hst1Pres aid j fun hA ↦
              hAu (AllocUnder.mono hstNx (hsc ▸ hstSc ▸ hA))
            exact h2.trans (h1.trans (hstPres aid j hAu)),
          ⟨bits', hSeedSucc, hOpt'⟩⟩
      · rcases hp with h | h
        · have hRg' := hRg p h
          rw [show st0.arrEnv 2 = s.arrEnv 2 from hstArr 2 (by omega),
            show st0.arrEnv 3 = s.arrEnv 3 from hstArr 3 (by omega)] at hRg'
          exact hRg'
        · exact Or.inr (Or.inr (hRu p h))
      · rcases hp with h | h
        · exact hTg p h
        · exact hTu p h)
  rcases hLoop with ⟨s3, Wl, Dl, Rl, Tl, hEl, hInvEnd, hWl, hDl, hRl, hTl⟩
  have hCnt : (WExpr.reg 2).eval w s2.mem s2.arrEnv s2.env = d := by
    simp [s2, s1, he2]
  rw [hCnt] at hInvEnd hWl hDl hRl hTl
  rcases hInvEnd with ⟨_, hs3Sc, hs3Nx, hs3_0, _, _, _, hs3_5, _, hs3Arr, hs3Pres, bits,
    hs3_3, hOpt⟩
  refine ⟨s3, _, _, _, _, bits, Eval.seq hE1 (Eval.seq hE2 hEl), hs3Sc, hs3Nx,
    hs3_0, hs3_3, hs3_5, hs3Arr 4 (by omega), hs3Pres, hOpt,
    fun p hp ↦ by
      rcases hp with h | h | h
      · exact False.elim h
      · exact False.elim h
      · rcases hTl p h with ⟨_, _, hA⟩; exact hA,
    fun p hp ↦ by
      rcases hp with h | h | h
      · exact False.elim h
      · exact False.elim h
      · rcases hRl p h with hr | ⟨_, _, hA⟩
        · exact False.elim hr
        · exact hA,
    ?_, ?_⟩
  · have hSumW : ∑ r ∈ Finset.range d, 860 * (lenAt r + 1) ≤ 860 * (m + d) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one]
      have : ∑ r ∈ Finset.range d, lenAt r ≤ m := hSumLen
      omega
    simp at hWl
    omega
  · have hSumD : ∑ _ ∈ Finset.range d, 460 * (Nat.clog 2 m + 1) =
        d * (460 * (Nat.clog 2 m + 1)) := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hSumD] at hDl
    simp only [WExpr.cost_reg] at hDl
    have hMul : d * (460 * (Nat.clog 2 m + 1)) = 460 * d * (Nat.clog 2 m + 1) := by ring
    have hGe : 460 * d * (Nat.clog 2 m + 1) ≤ 470 * d * (Nat.clog 2 m + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-! ### Phase 4: Evaluating `hanAssign aFinal` into fresh output array `arr 0` -/

private theorem eval_hanEvalOutputProg {w n aFinal : ℕ} {s : PRAMState}
    {sc : List ℕ} {baseNext : ℕ}
    (hw : 4 ≤ w) (hBound : 16 * (n + 2) < 2 ^ w)
    (hsc : s.scope = sc) (hnx : baseNext ≤ s.nextArr)
    (he0 : s.env 0 = n) (he3 : s.env 3 = aFinal)
    (he5 : s.env 5 = 2 ^ ((Nat.clog 2 (n + 1) + 1) / 2))
    (haLt : aFinal < 2 ^ Nat.clog 2 (n + 1))
    (hAlloc4 : AllocUnder sc baseNext (s.arrEnv 4))
    (hPar : ∀ t < 2 ^ ((Nat.clog 2 (n + 1) + 1) / 2), s.mem (s.arrEnv 4) t = (natParity t).toNat) :
    ∃ s' W D R T,
      Eval .crew w hanEvalOutputProg s s' W D R T ∧
      s'.scope = sc ∧ s'.nextArr = s.nextArr + 1 ∧
      AllocUnder sc baseNext (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ (i : ℕ) (hi : i < n),
        s'.mem (s'.arrEnv 0) i = (hanAssign aFinal ⟨i, hi⟩).toNat) ∧
      (∀ p, T p → AllocUnder sc baseNext p.1) ∧
      (∀ p, R p → AllocUnder sc baseNext p.1) ∧
      W ≤ 30 * (n + 1) ∧ D ≤ 30 := by
  set d := Nat.clog 2 (n + 1)
  set b := (d + 1) / 2
  set B := 2 ^ b
  have hPowD : 2 ^ d < 2 * (n + 1) := pow_clog_lt_two_mul (by omega)
  have hdLe2b : d ≤ 2 * b := by omega
  have hBLe : B ≤ 2 * (n + 1) := by
    have h1 : B ≤ 2 ^ d := by
      by_cases hd0 : d = 0
      · simp [B, b, hd0]
      · exact two_pow_le_of_le (by omega)
    omega
  let outArr : ArrId := s.nextArr :: s.scope
  have hOutAlloc : AllocUnder sc baseNext outArr :=
    hsc ▸ AllocUnder.mono hnx (AllocUnder.self s.scope s.nextArr)
  let initE : WExpr := parity2ChunkExpr (.land (.add (.reg 15) (.const 1)) (.reg 3))
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 0) (var := 15)
      (lenExpr := .reg 0) (initExpr := initE) (s := s)
      (WExpr.fits_reg (by rw [he0]; omega))
      (fun i hi ↦ by
        have hin : i < n := by simpa [he0] using hi
        have hAddFit : (WExpr.add (.reg 15) (.const 1)).Fits w s.mem s.arrEnv
            (Function.update s.env 15 i) :=
          WExpr.fits_add (WExpr.fits_reg (by simp; omega)) (WExpr.fits_const (by omega))
            (by simp; omega)
        have hAndFit : (WExpr.land (.add (.reg 15) (.const 1)) (.reg 3)).Fits w s.mem s.arrEnv
            (Function.update s.env 15 i) :=
          WExpr.fits_land hAddFit (WExpr.fits_reg (by simp [he3]; omega))
        have hAndLt : (WExpr.land (.add (.reg 15) (.const 1)) (.reg 3)).eval w s.mem s.arrEnv
            (Function.update s.env 15 i) < 2 ^ (2 * b) := by
          simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_land,
              WordBinOp.eval_add, Function.update_self,
              Function.update_of_ne (by decide : (3 : ℕ) ≠ 15), he3]
          exact lt_of_le_of_lt Nat.and_le_right
            (lt_of_lt_of_le haLt (two_pow_le_of_le hdLe2b))
        exact ⟨by omega, parity2ChunkExpr_fits (by omega)
          (by simp [he5, B]) (by omega) hPar hAndFit hAndLt⟩) with ⟨mem1, hE1, hw1, ho1⟩
  let s1 : PRAMState :=
    { s with mem := mem1, arrEnv := Function.update s.arrEnv 0 outArr, nextArr := s.nextArr + 1 }
  have hCostInit : initE.cost = 17 := by decide
  have hLen0 : (WExpr.reg 0).eval w s.mem s.arrEnv s.env = n := he0
  refine ⟨s1, _, _, _, _, hE1, hsc, rfl, by simpa [s1] using hOutAlloc,
    fun aid j hAu ↦
      ho1 aid j (Or.inl (AllocUnder.ne_of_not hAu (AllocUnder.self s.scope s.nextArr))),
    fun i hi ↦ by
      have hw := hw1 i (by simpa [he0] using hi)
      have hAndLt : (WExpr.land (.add (.reg 15) (.const 1)) (.reg 3)).eval w s.mem s.arrEnv
          (Function.update s.env 15 i) < 2 ^ (2 * b) := by
        simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_land,
            WordBinOp.eval_add, Function.update_self,
            Function.update_of_ne (by decide : (3 : ℕ) ≠ 15), he3]
        exact lt_of_le_of_lt Nat.and_le_right
          (lt_of_lt_of_le haLt (two_pow_le_of_le hdLe2b))
      have hEv := parity2ChunkExpr_eval (w := w) (b := b) (mem := s.mem) (arrEnv := s.arrEnv)
        (env := Function.update s.env 15 i) (z := .land (.add (.reg 15) (.const 1)) (.reg 3))
        (by simp [he5, B]) hPar hAndLt
      change mem1 outArr i = _
      rw [hw, hEv, hanAssign_apply]
      simp [he3],
    fun p hp ↦ by rw [hp.1]; exact hOutAlloc,
    fun p hp ↦ by
      rcases hp with hr | ⟨i, _, hri⟩
      · exact False.elim hr
      · dsimp only [initE] at hri
        rcases parity2ChunkExpr_reads_imp hri with h | h
        · simp at h
        · rw [h]; exact hAlloc4,
    by rw [hLen0, hCostInit]; simp; omega,
    by rw [hCostInit]; simp⟩

/-! ### Complete XOR solver: `monomialLinearProg` and `monomial_linear` -/

/-- Han's (1995) linear-work deterministic CREW PRAM solver for XOR bit-pair benefit functions
(`Theorem~\ref{thm:monomial-linear}`, `main.tex` L254–257).
Input: `env 0 = n`, `env 1 = m`, `arrEnv 0 = u`, `arrEnv 1 = v`, `arrEnv 2 = wEq`,
`arrEnv 3 = wNe`.
Output: fresh array `arrEnv 0 = outX` with `outX[i] ∈ {0, 1}` representing a good point
`x : Fin n → Bool` with `xorTwiceExp cs ≤ 2 * xorEval cs x`. -/
def monomialLinearProg : PRAMProg :=
  .seq hanTablesProg <|
  .seq hanBucketProg <|
  .seq hanDecideProg hanEvalOutputProg

/-- Full operational specification of `monomialLinearProg` on a CREW PRAM. -/
theorem eval_monomialLinearProg {w n m : ℕ} {cs : List (XorConstraint n)} {s : PRAMState}
    (hw : 4 ≤ w) (hBound : 16 * (n + m + 2) < 2 ^ w)
    (hLen : cs.length = m)
    (hWSum : ∑ e ∈ Finset.range m,
      (if h : e < m then (cs[e]'(hLen ▸ h)).wEq + (cs[e]'(hLen ▸ h)).wNe else 0) < 2 ^ w)
    (he0 : s.env 0 = n) (he1 : s.env 1 = m)
    (hFresh : ∀ reg ≤ 3, ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hIn : ∀ (e : ℕ) (he : e < m),
      s.mem (s.arrEnv 0) e = (cs[e]'(hLen ▸ he)).u.1 ∧
      s.mem (s.arrEnv 1) e = (cs[e]'(hLen ▸ he)).v.1 ∧
      s.mem (s.arrEnv 2) e = (cs[e]'(hLen ▸ he)).wEq ∧
      s.mem (s.arrEnv 3) e = (cs[e]'(hLen ▸ he)).wNe) :
    ∃ s' W D R T,
      Eval .crew w monomialLinearProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ i < n, s'.mem (s'.arrEnv 0) i ≤ 1) ∧
      (let x : Fin n → Bool := fun i ↦ decide (s'.mem (s'.arrEnv 0) i.1 = 1)
       xorTwiceExp cs ≤ 2 * xorEval cs x ∧
       IsGoodPoint (fun y ↦ (xorEval cs y : ℝ)) x) ∧
      (∀ p, T p → AllocUnder s.scope s.nextArr p.1) ∧
      (∀ p, R p → (∃ reg ≤ 3, p.1 = s.arrEnv reg ∧ p.2 < m) ∨
        AllocUnder s.scope s.nextArr p.1) ∧
      W ≤ 1850 * (n + m + 2) ∧
      D ≤ 1700 * (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 m + 1) := by
  set d := Nat.clog 2 (n + 1)
  rcases eval_hanTablesProg (w := w) (s := s) hw (by rw [he0]; omega) with
    ⟨s1, W1, D1, R1, T1, hE1, hs1Sc, hs1Nx, hs1_0, hs1_1, hs1_2, hs1_4, hs1_5,
      hs1_a3, hs1_A4, hs1_A5, hs1_F4, hs1_F5, hs1_pres, hs1_par, hs1_msb,
      hT1, hR1, hW1, hD1⟩
  rw [he0] at hs1_0 hs1_2 hs1_4 hs1_5 hs1_par hs1_msb hW1 hD1
  rw [he1] at hs1_1
  have hUV1 : ∀ (e : ℕ) (he : e < m),
      s1.mem (s1.arrEnv 0) e = (cs[e]'(hLen ▸ he)).u.1 ∧
      s1.mem (s1.arrEnv 1) e = (cs[e]'(hLen ▸ he)).v.1 := fun e he ↦ by
    rw [hs1_a3 0 (by omega), hs1_a3 1 (by omega),
      hs1_pres _ _ (hFresh 0 (by omega)), hs1_pres _ _ (hFresh 1 (by omega))]
    exact ⟨(hIn e he).1, (hIn e he).2.1⟩
  rcases eval_hanBucketProg (w := w) (n := n) (m := m) (cs := cs) (s := s1)
      (sc := s.scope) (baseNext := s.nextArr) hw hBound hs1Sc (by omega) hLen
      hs1_0 hs1_1 hs1_2 hs1_4 hs1_5 hs1_F5 hs1_A5 hUV1 hs1_msb with
    ⟨s2, W2, D2, R2, T2, hE2, hs2Sc, hs2Nx, hs2_0, hs2_1, hs2_2, hs2_4, hs2_5,
      hs2_a5, hs2_alloc, hs2_fresh, hs2_pres, hs2_diff, hs2_idx, hs2_bkt, hs2_sumLen,
      hT2, hR2, hW2, hD2⟩
  have hs2_liftPres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid j = s.mem aid j :=
    fun aid j hAu ↦
      (hs2_pres aid j fun hA ↦ hAu (AllocUnder.mono (by omega) (hs1Sc ▸ hA))).trans
        (hs1_pres aid j hAu)
  have hs2_allocAll : ∀ reg ∈ [4, 6, 9, 12, 13], AllocUnder s.scope s.nextArr (s2.arrEnv reg) :=
    fun reg hreg ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl | rfl | rfl | rfl | rfl
      · rw [hs2_a5 4 (by omega)]; exact hs1_A4
      · exact hs2_alloc 6 (by decide)
      · exact hs2_alloc 9 (by decide)
      · exact hs2_alloc 12 (by decide)
      · exact hs2_alloc 13 (by decide)
  have hs2_freshAll : ∀ reg ∈ [2, 3, 4, 6, 9, 12, 13],
      ¬ AllocUnder s2.scope s2.nextArr (s2.arrEnv reg) := fun reg hreg ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hs2_a5 2 (by omega), hs1_a3 2 (by omega)]
      exact fun hA ↦ hFresh 2 (by omega) (AllocUnder.mono (by omega) (hs2Sc ▸ hA))
    · rw [hs2_a5 3 (by omega), hs1_a3 3 (by omega)]
      exact fun hA ↦ hFresh 3 (by omega) (AllocUnder.mono (by omega) (hs2Sc ▸ hA))
    · rw [hs2_a5 4 (by omega)]
      exact fun hA ↦ hs1_F4 (AllocUnder.mono (by omega) (hs1Sc ▸ hs2Sc ▸ hA))
    · exact hs2_fresh 6 (by decide)
    · exact hs2_fresh 9 (by decide)
    · exact hs2_fresh 12 (by decide)
    · exact hs2_fresh 13 (by decide)
  have hW2In : ∀ (e : ℕ) (he : e < m),
      s2.mem (s2.arrEnv 2) e = (cs[e]'(hLen ▸ he)).wEq ∧
      s2.mem (s2.arrEnv 3) e = (cs[e]'(hLen ▸ he)).wNe := fun e he ↦ by
    rw [hs2_a5 2 (by omega), hs1_a3 2 (by omega), hs2_a5 3 (by omega), hs1_a3 3 (by omega),
      hs2_liftPres _ _ (hFresh 2 (by omega)), hs2_liftPres _ _ (hFresh 3 (by omega))]
    exact ⟨(hIn e he).2.2.1, (hIn e he).2.2.2⟩
  have hPar2 : ∀ t < 2 ^ ((d + 1) / 2), s2.mem (s2.arrEnv 4) t = (natParity t).toNat :=
    fun t ht ↦ by
      rw [hs2_a5 4 (by omega), hs2_pres _ _ hs1_F4]; exact hs1_par t ht
  rcases eval_hanDecideProg (w := w) (n := n) (m := m) (cs := cs) (s := s2)
      (sc := s.scope) (baseNext := s.nextArr) hw hBound hLen hWSum hs2Sc (by omega)
      hs2_0 hs2_1 hs2_2 hs2_4 hs2_5 hs2_allocAll hs2_freshAll hW2In hPar2
      hs2_diff hs2_idx hs2_bkt hs2_sumLen with
    ⟨s3, W3, D3, R3, T3, bits, hE3, hs3Sc, hs3Nx, hs3_0, hs3_3, hs3_5, hs3_a4,
      hs3_pres, hOpt, hT3, hR3, hW3, hD3⟩
  have hPar3 : ∀ t < 2 ^ ((d + 1) / 2), s3.mem (s3.arrEnv 4) t = (natParity t).toNat :=
    fun t ht ↦ by
      rw [hs3_a4, hs3_pres _ _ (hs2_freshAll 4 (by decide))]; exact hPar2 t ht
  rcases eval_hanEvalOutputProg (w := w) (n := n) (aFinal := hanPartialSeed bits d)
      (s := s3) (sc := s.scope) (baseNext := s.nextArr) hw (by omega) hs3Sc (by omega)
      hs3_0 hs3_3 hs3_5 (hanPartialSeed_lt bits d)
      (by rw [hs3_a4]; exact hs2_allocAll 4 (by decide)) hPar3 with
    ⟨s4, W4, D4, R4, T4, hE4, hs4Sc, hs4Nx, hs4A0, hs4_pres, hs4_out, hT4, hR4, hW4, hD4⟩
  have hs4_liftPres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j :=
    fun aid j hAu ↦
      (hs4_pres aid j fun hA ↦ hAu (AllocUnder.mono (by omega) (hs3Sc ▸ hA))).trans
        ((hs3_pres aid j fun hA ↦ hAu (AllocUnder.mono (by omega) (hs2Sc ▸ hA))).trans
          (hs2_liftPres aid j hAu))
  have hXEq : (fun i : Fin n ↦ decide (s4.mem (s4.arrEnv 0) i.1 = 1)) =
      hanAssign (hanPartialSeed bits d) := by
    funext i
    rw [hs4_out i.1 i.2]
    cases hanAssign (hanPartialSeed bits d) i <;> decide
  have hDTotal : D1 + (D2 + (D3 + D4)) ≤ 1700 * (d + 1) * (Nat.clog 2 m + 1) := by
    set lm := Nat.clog 2 m
    change D1 ≤ 60 * (d + 1) at hD1
    change D2 ≤ 1100 * (d + lm + 1) at hD2
    change D3 ≤ 470 * d * (lm + 1) + 10 at hD3
    have hMul : 470 * d * (lm + 1) = 470 * (d * lm) + 470 * d := by ring
    have hRhs : 1700 * (d + 1) * (lm + 1) =
        1700 * (d * lm) + 1700 * d + 1700 * lm + 1700 := by ring
    omega
  refine ⟨s4, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 hE4)),
    hs4Sc, by omega, hs4A0, hs4_liftPres,
    fun i hi ↦ by
      rw [hs4_out i hi]; cases hanAssign (hanPartialSeed bits d) ⟨i, hi⟩ <;> decide,
    by
      dsimp only
      rw [hXEq]
      exact ⟨xorEval_hanAssign_of_bucket_choices cs bits hOpt,
        isGoodPoint_hanAssign_of_bucket_choices cs bits hOpt⟩,
    fun p hp ↦ by
      rcases hp with h | h | h | h
      · exact hT1 p h
      · exact hT2 p h
      · exact hT3 p h
      · exact hT4 p h,
    fun p hp ↦ by
      rcases hp with h | h | h | h
      · exact False.elim (hR1 p h)
      · rcases hR2 p h with h0 | h1 | hA
        · rw [hs1_a3 0 (by omega)] at h0; exact Or.inl ⟨0, by omega, h0⟩
        · rw [hs1_a3 1 (by omega)] at h1; exact Or.inl ⟨1, by omega, h1⟩
        · exact Or.inr hA
      · rcases hR3 p h with h2 | h3 | hA
        · rw [hs2_a5 2 (by omega), hs1_a3 2 (by omega)] at h2; exact Or.inl ⟨2, by omega, h2⟩
        · rw [hs2_a5 3 (by omega), hs1_a3 3 (by omega)] at h3; exact Or.inl ⟨3, by omega, h3⟩
        · exact Or.inr hA
      · exact Or.inr (hR4 p h),
    by omega, hDTotal⟩

/-- **Theorem (`Theorem~\ref{thm:monomial-linear}`, `main.tex` L254–257; Han 1995)**:
Given an XOR bit-pair benefit function on `n` boolean variables with `m` constraints stored in
PRAM arrays, `monomialLinearProg` deterministically computes a good point `x : Fin n → Bool`
(`uniformExpectation (fun y ↦ (xorEval cs y : ℝ)) ≤ xorEval cs x`) in `O(n + m)` work and
`O(log (n + 2) * log (m + 2))` depth on a CREW PRAM. -/
theorem monomial_linear {w n m : ℕ} {cs : List (XorConstraint n)} {s : PRAMState}
    (hw : 4 ≤ w) (hBound : 16 * (n + m + 2) < 2 ^ w)
    (hLen : cs.length = m)
    (hWSum : ∑ e ∈ Finset.range m,
      (if h : e < m then (cs[e]'(hLen ▸ h)).wEq + (cs[e]'(hLen ▸ h)).wNe else 0) < 2 ^ w)
    (he0 : s.env 0 = n) (he1 : s.env 1 = m)
    (hFresh : ∀ reg ≤ 3, ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg))
    (hIn : ∀ (e : ℕ) (he : e < m),
      s.mem (s.arrEnv 0) e = (cs[e]'(hLen ▸ he)).u.1 ∧
      s.mem (s.arrEnv 1) e = (cs[e]'(hLen ▸ he)).v.1 ∧
      s.mem (s.arrEnv 2) e = (cs[e]'(hLen ▸ he)).wEq ∧
      s.mem (s.arrEnv 3) e = (cs[e]'(hLen ▸ he)).wNe) :
    ∃ s' W D R T,
      Eval .crew w monomialLinearProg s s' W D R T ∧
      (∀ i < n, s'.mem (s'.arrEnv 0) i ≤ 1) ∧
      IsGoodPoint (fun y ↦ (xorEval cs y : ℝ))
        (fun i ↦ decide (s'.mem (s'.arrEnv 0) i.1 = 1)) ∧
      W ≤ 1850 * (n + m + 2) ∧
      D ≤ 1700 * (Nat.clog 2 (n + 1) + 1) * (Nat.clog 2 m + 1) := by
  rcases eval_monomialLinearProg hw hBound hLen hWSum he0 he1 hFresh hIn with
    ⟨s', W, D, R, T, hE, _, _, _, _, h01, ⟨_, hGood⟩, _, _, hW, hD⟩
  exact ⟨s', W, D, R, T, hE, h01, hGood, hW, hD⟩

end Papers.arxiv_2608_08296
