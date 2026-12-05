module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shimon Kogan, Merav Parter, "Multi-Source
   Reachability in Near-Optimal Time", arXiv:2606.25612, https://arxiv.org/abs/2606.25612.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25612.WordRAMWitnessBuckets
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full Deterministic Word-RAM Witness Algorithm

This module completes the deterministic Word-RAM rectangular Boolean matrix multiplication witness
subroutine `detWitnessCode mm` on top of `WordRAMWitnessHalving.lean` and proves its exact
correctness and polylogarithmic runtime bound under standard Lean axioms:

* `detWitnessCode mm`: computes the exact witness matrix `detWitnessMul A B` in
  `O(⌈a / chunk⌉ * T(n) * (log₂ n + 1)^16)` Word-RAM instructions.
* `detWitnessTime_le_polylog`: explicit polylogarithmic overhead bound using
  `sq_le_time_of_rectMatMul` (`n^2 ≤ T(n)`).

The standalone flat Word-RAM program (`detWitnessProgram`) and **Theorem 1.2** (`thm_witness_det`)
are wrapped in `WordRAMWitnessProgram.lean`.

## Main definitions

* `Papers.arxiv_2606_25612.detWitnessCode`, `Papers.arxiv_2606_25612.detWitnessTime`

## Main results

* `Papers.arxiv_2606_25612.detWitnessCode_spec`
* `Papers.arxiv_2606_25612.detWitnessTime_le_polylog`
-/

public section

namespace Papers.arxiv_2606_25612

open Cslib.WordRAM
open scoped BigOperators

/-! ### Setup and parameter computation (`detWitnessSetupCode`, `detWitnessParamsCode`) -/

section DetWitnessCode

variable {σ : ℝ} {T : ℕ → ℕ} {r : ℕ}

private def detWitnessSetupCode (r : ℕ) : Code .standard (r + 64) :=
  let rA := wReg r 0; let rN := wReg r 1; let rScr := wReg r 5
  let rSz := wReg r 7; let rBU := wReg r 8; let rBU2 := wReg r 9; let rBAM := wReg r 10
  let rBC0 := wReg r 11; let rBC := wReg r 12; let rBC2 := wReg r 13
  let rBSum := wReg r 14; let rBAct := wReg r 15; let rBMM := wReg r 16
  let rOne := wReg r 17; let rZero := wReg r 18
  ram[
    rSz ← rA * rN;
    rBU ← rScr;
    rBU2 ← rBU + rN;
    rBAM ← rBU2 + rN;
    rBC0 ← rBAM + rSz;
    rBC ← rBC0 + rSz;
    rBC2 ← rBC + rSz;
    rBSum ← rBC2 + rSz;
    rBAct ← rBSum + rSz;
    rBMM ← rBAct + rSz;
    rOne ← #1;
    rZero ← #0
  ]

private def detWitnessParamsCode (r : ℕ) : Code .standard (r + 64) :=
  let c0 : Fin (r + 64) := ⟨0, by omega⟩; let c1 : Fin (r + 64) := ⟨1, by omega⟩
  let c2 : Fin (r + 64) := ⟨2, by omega⟩; let c3 : Fin (r + 64) := ⟨3, by omega⟩
  let c4 : Fin (r + 64) := ⟨4, by omega⟩; let c5 : Fin (r + 64) := ⟨5, by omega⟩
  let c8 : Fin (r + 64) := ⟨8, by omega⟩; let c9 : Fin (r + 64) := ⟨9, by omega⟩
  let rN := wReg r 1; let rSz := wReg r 7; let rOne := wReg r 17
  let rK := wReg r 19; let rP := wReg r 20; let rQ := wReg r 21
  let rT0 := wReg r 22; let rRds := wReg r 23
  .seq (ram[ c0 ← rN ])
    (.seq (log2Code.rename (embedCallee r 6 (by omega)))
      (.seq (ram[ rK ← c1 + rOne; c2 ← rK * rK; c3 ← c2 * rK; c5 ← #8192; c0 ← c5 * c3 ])
        (.seq (log2Code.rename (embedCallee r 6 (by omega)))
          (.seq (ram[ rT0 ← c1; c2 ← rK * rK; c4 ← c2 * c2; c5 ← #2048; c8 ← c5 * c4 ])
            (.seq (findPrimeCode.rename (embedCallee r 16 (by omega)))
              (.seq (ram[ rP ← c9; c2 ← rK * rK; c4 ← c2 * c2; c5 ← #49152; c8 ← c5 * c4 ])
                (.seq (findPrimeCode.rename (embedCallee r 16 (by omega)))
                  (.seq (ram[ rQ ← c9; c0 ← rSz ])
                    (.seq (log2Code.rename (embedCallee r 6 (by omega)))
                      (ram[ rRds ← c1 + rOne ]))))))))))

private def detWitnessBucketBody (mm : RectMatMulSubroutine σ T r) : Code .standard (r + 64) :=
  let rOne := wReg r 17; let rZero := wReg r 18; let rT0 := wReg r 22
  let rT := wReg r 24; let rLo := wReg r 25; let rHi := wReg r 26; let rLim := wReg r 29
  ram[
    if rT < rT0 then [ rZero ← #0 ] else [
      rLim ← rT - rT0;
      ⟪bucketRoundsCode mm⟫
    ];
    rLo ← rHi;
    rHi ← rHi + rHi;
    rT ← rT + rOne
  ]

private def detWitnessMainCode (mm : RectMatMulSubroutine σ T r) : Code .standard (r + 64) :=
  let rK := wReg r 19; let rT := wReg r 24; let rLo := wReg r 25; let rHi := wReg r 26
  .seq (detWitnessParamsCode r)
    (.seq (prepFillBlock r 4 7 1)
      (.seq (fillBlockCode.rename (embedCallee r 8 (by omega)))
        (.seq (prepSplitMM r 2 11)
          (.seq ((splitMatMulCode mm).rename (embedCallee r (r + 12) (by omega)))
            (.seq (prepFillBlock r 8 1 17)
              (.seq (fillBlockCode.rename (embedCallee r 8 (by omega)))
                (.seq (isolateCode mm)
                  (ram[
                    rT ← #0;
                    rLo ← #1;
                    rHi ← #2;
                    while rT < rK do [ ⟪detWitnessBucketBody mm⟫ ]
                  ]))))))))

/-- Complete deterministic Word-RAM witness multiplication subroutine in `Fin (r + 64)`.
Expects inputs `wReg r 0..6 = a, n, baseA, baseB, baseW, baseScr, chunk` and writes
`detWitnessMul A B` to `baseW`. -/
def detWitnessCode (mm : RectMatMulSubroutine σ T r) : Code .standard (r + 64) :=
  let rA := wReg r 0; let rN := wReg r 1; let rZero := wReg r 18
  .seq (detWitnessSetupCode r)
    (ram[
      if rA = rZero then [ rZero ← #0 ] else [
        if rN = rZero then [ rZero ← #0 ] else [ ⟪detWitnessMainCode mm⟫ ]
      ]
    ])

/-- Instruction budget for parameter precomputation in `detWitnessCode`. -/
@[expose] def detWitnessParamsTime (a n : ℕ) : ℕ :=
  let K := Nat.log 2 n + 1
  (Nat.log 2 n * 4 + 6) + (Nat.log 2 (8192 * K ^ 3) * 4 + 6) +
  (2048 * K ^ 4 * (14 * (2048 * K ^ 4) + 20) + 7) +
  (49152 * K ^ 4 * (14 * (49152 * K ^ 4) + 20) + 7) +
  (Nat.log 2 (a * n) * 4 + 6) + 25

/-- Complete Word-RAM instruction budget for `detWitnessCode mm`. -/
@[expose] def detWitnessTime (T : ℕ → ℕ) (a n chunk : ℕ) : ℕ :=
  let K := Nat.log 2 n + 1
  let p := findPrime (2048 * K ^ 4)
  let q := findPrime (49152 * K ^ 4)
  let rounds := Nat.log 2 (a * n) + 1
  detWitnessParamsTime a n + (a * n * 5 + 4) + (((a + chunk - 1) / chunk) * (T n + 14) + 3) +
  (n * 5 + 4) + isoTime T a n chunk q K +
  K * (bucketRoundsTime T a n chunk p q K K rounds + 10) + 40

theorem isRandFree_detWitnessCode (mm : RectMatMulSubroutine σ T r) :
    (detWitnessCode mm).IsRandFree := by
  have h1 := isRandFree_rename (embedCallee r 6 (by omega)) isRandFree_log2Code
  have h2 := isRandFree_rename (embedCallee r 16 (by omega)) isRandFree_findPrimeCode
  have h3 := isRandFree_rename (embedCallee r 8 (by omega)) isRandFree_fillBlockCode
  have h4 := isRandFree_rename (embedCallee r (r + 12) (by omega))
    (isRandFree_splitMatMulCode mm)
  simp [detWitnessCode, detWitnessSetupCode, detWitnessMainCode, detWitnessParamsCode,
    detWitnessBucketBody, isRandFree_prepFillBlock, isRandFree_prepSplitMM,
    isRandFree_isolateCode, isRandFree_bucketRoundsCode, Code.IsRandFree, h1, h2, h3, h4]

theorem not_readsWidth_detWitnessCode (mm : RectMatMulSubroutine σ T r) :
    ¬ (detWitnessCode mm).ReadsWidth := by
  have h1 := not_readsWidth_rename (embedCallee r 6 (by omega)) not_readsWidth_log2Code
  have h2 := not_readsWidth_rename (embedCallee r 16 (by omega)) not_readsWidth_findPrimeCode
  have h3 := not_readsWidth_rename (embedCallee r 8 (by omega)) not_readsWidth_fillBlockCode
  have h4 := not_readsWidth_rename (embedCallee r (r + 12) (by omega))
    (not_readsWidth_splitMatMulCode mm)
  have h5 := not_readsWidth_isolateCode mm
  have h6 := not_readsWidth_bucketRoundsCode mm
  simp [detWitnessCode, detWitnessSetupCode, detWitnessMainCode, detWitnessParamsCode,
    detWitnessBucketBody, not_readsWidth_prepFillBlock, not_readsWidth_prepSplitMM,
    Code.ReadsWidth, Op.ReadsWidth, Op.bin, h1, h2, h3, h4, h5, h6]

private theorem exec_detWitnessSetup {mm : RectMatMulSubroutine σ T r}
    {a n baseA baseB baseW baseScr chunk w : ℕ}
    (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr))
    {x : Data (r + 64)}
    (h0 : x.regs (wReg r 0) = a) (h1 : x.regs (wReg r 1) = n)
    (h2 : x.regs (wReg r 2) = baseA) (h3 : x.regs (wReg r 3) = baseB)
    (h4 : x.regs (wReg r 4) = baseW) (h5 : x.regs (wReg r 5) = baseScr)
    (h6 : x.regs (wReg r 6) = chunk) :
    ∃ y : Data (r + 64),
      ExecWithin w (detWitnessSetupCode r) x y 12 ∧
      WitnessFrame a n baseA baseB baseW baseScr chunk y ∧
      y.mem = x.mem ∧
      ∀ l : Fin 42, 19 ≤ l.val → y.regs (wReg r l) = x.regs (wReg r l) := by
  have hscr : witnessScratch mm a n = 2 * n + 6 * (a * n) + mm.scratch n :=
    witnessScratch_eq_add mm a n
  have hbS : baseScr + witnessScratch mm a n ≤
      witnessWordBound mm a n baseA baseB baseW baseScr := witnessWordBound_ge_baseScr
  let s1 := x.set (wReg r 7) (a * n)
  let s2 := s1.set (wReg r 8) baseScr
  let s3 := s2.set (wReg r 9) (baseScr + n)
  let s4 := s3.set (wReg r 10) (baseScr + 2 * n)
  let s5 := s4.set (wReg r 11) (baseScr + 2 * n + a * n)
  let s6 := s5.set (wReg r 12) (baseScr + 2 * n + 2 * (a * n))
  let s7 := s6.set (wReg r 13) (baseScr + 2 * n + 3 * (a * n))
  let s8 := s7.set (wReg r 14) (baseScr + 2 * n + 4 * (a * n))
  let s9 := s8.set (wReg r 15) (baseScr + 2 * n + 5 * (a * n))
  let s10 := s9.set (wReg r 16) (baseScr + 2 * n + 6 * (a * n))
  let s11 := s10.set (wReg r 17) 1
  let s12 := s11.set (wReg r 18) 0
  have e1 : ExecWithin (B := .standard) w (.op (.bin .mul (wReg r 7) (wReg r 0) (wReg r 1)))
      x s1 1 := execBin (by simp [BinOp.eval, h0, h1]) (hfit.of_le (by omega))
  have e2 : ExecWithin (B := .standard) w (.op (.copy (wReg r 8) (wReg r 5))) s1 s2 1 :=
    execCopy (by simp [s1, wReg_eq_iff, h5])
  have e3 : ExecWithin (B := .standard) w (.op (.bin .add (wReg r 9) (wReg r 8) (wReg r 1)))
      s2 s3 1 := execBin (by simp [BinOp.eval, s2, s1, wReg_eq_iff, h1]) (hfit.of_le (by omega))
  have e4 : ExecWithin (B := .standard) w (.op (.bin .add (wReg r 10) (wReg r 9) (wReg r 1)))
      s3 s4 1 :=
    execBin (by simp [BinOp.eval, s3, s2, s1, wReg_eq_iff, h1]; omega) (hfit.of_le (by omega))
  have e5 : ExecWithin (B := .standard) w (.op (.bin .add (wReg r 11) (wReg r 10) (wReg r 7)))
      s4 s5 1 :=
    execBin (by simp [BinOp.eval, s4, s3, s2, s1, wReg_eq_iff]) (hfit.of_le (by omega))
  have e6 : ExecWithin (B := .standard) w (.op (.bin .add (wReg r 12) (wReg r 11) (wReg r 7)))
      s5 s6 1 :=
    execBin (by simp [BinOp.eval, s5, s4, s3, s2, s1, wReg_eq_iff]; omega) (hfit.of_le (by omega))
  have e7 : ExecWithin (B := .standard) w (.op (.bin .add (wReg r 13) (wReg r 12) (wReg r 7)))
      s6 s7 1 :=
    execBin (by simp [BinOp.eval, s6, s5, s4, s3, s2, s1, wReg_eq_iff]; omega)
      (hfit.of_le (by omega))
  have e8 : ExecWithin (B := .standard) w (.op (.bin .add (wReg r 14) (wReg r 13) (wReg r 7)))
      s7 s8 1 :=
    execBin (by simp [BinOp.eval, s7, s6, s5, s4, s3, s2, s1, wReg_eq_iff]; omega)
      (hfit.of_le (by omega))
  have e9 : ExecWithin (B := .standard) w (.op (.bin .add (wReg r 15) (wReg r 14) (wReg r 7)))
      s8 s9 1 :=
    execBin (by simp [BinOp.eval, s8, s7, s6, s5, s4, s3, s2, s1, wReg_eq_iff]; omega)
      (hfit.of_le (by omega))
  have e10 : ExecWithin (B := .standard) w (.op (.bin .add (wReg r 16) (wReg r 15) (wReg r 7)))
      s9 s10 1 :=
    execBin (by simp [BinOp.eval, s9, s8, s7, s6, s5, s4, s3, s2, s1, wReg_eq_iff]; omega)
      (hfit.of_le (by omega))
  have e11 : ExecWithin (B := .standard) w (.op (.const (wReg r 17) 1)) s10 s11 1 :=
    execConst (fits_witness_linear hfit (by omega))
  have e12 : ExecWithin (B := .standard) w (.op (.const (wReg r 18) 0)) s11 s12 1 :=
    execConst (hfit.of_le (Nat.zero_le _))
  refine ⟨s12,
    (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq
      (e10.seq (e11.seq e12))))))))))).mono (by omega),
    ⟨by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, wReg_eq_iff, h0],
      by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, wReg_eq_iff, h1],
      by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, wReg_eq_iff, h2],
      by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, wReg_eq_iff, h3],
      by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, wReg_eq_iff, h4],
      by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, wReg_eq_iff, h5],
      by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, wReg_eq_iff, h6],
      by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, wReg_eq_iff],
      by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, wReg_eq_iff],
      by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, wReg_eq_iff],
      by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, wReg_eq_iff],
      by simp [s12, s11, s10, s9, s8, s7, s6, s5, wReg_eq_iff],
      by simp [s12, s11, s10, s9, s8, s7, s6, wReg_eq_iff],
      by simp [s12, s11, s10, s9, s8, s7, wReg_eq_iff],
      by simp [s12, s11, s10, s9, s8, wReg_eq_iff],
      by simp [s12, s11, s10, s9, wReg_eq_iff],
      by simp [s12, s11, s10, wReg_eq_iff],
      by simp [s12, s11, wReg_eq_iff], by simp [s12]⟩,
    by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1], fun l hl ↦ by
      have hne : ∀ k : Fin 42, k.val < 19 → wReg r l ≠ wReg r k := fun k hk h ↦ by
        have := congrArg Fin.val (wReg_eq_iff.mp h); omega
      simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set_regs,
        Function.update_of_ne (hne 18 (by decide)), Function.update_of_ne (hne 17 (by decide)),
        Function.update_of_ne (hne 16 (by decide)), Function.update_of_ne (hne 15 (by decide)),
        Function.update_of_ne (hne 14 (by decide)), Function.update_of_ne (hne 13 (by decide)),
        Function.update_of_ne (hne 12 (by decide)), Function.update_of_ne (hne 11 (by decide)),
        Function.update_of_ne (hne 10 (by decide)), Function.update_of_ne (hne 9 (by decide)),
        Function.update_of_ne (hne 8 (by decide)), Function.update_of_ne (hne 7 (by decide))]⟩

private theorem exec_detWitnessParams {mm : RectMatMulSubroutine σ T r}
    {a n baseA baseB baseW baseScr chunk w : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n)
    (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr))
    {x : Data (r + 64)} (hf : WitnessFrame a n baseA baseB baseW baseScr chunk x) :
    let K := Nat.log 2 n + 1
    ∃ y : Data (r + 64),
      ExecWithin w (detWitnessParamsCode r) x y (detWitnessParamsTime a n) ∧
      WitnessFrame a n baseA baseB baseW baseScr chunk y ∧
      y.regs (wReg r 19) = K ∧
      y.regs (wReg r 20) = findPrime (2048 * K ^ 4) ∧
      y.regs (wReg r 21) = findPrime (49152 * K ^ 4) ∧
      y.regs (wReg r 22) = Nat.log 2 (8192 * K ^ 3) ∧
      y.regs (wReg r 23) = Nat.log 2 (a * n) + 1 ∧
      y.mem = x.mem ∧
      ∀ l : Fin 42, 24 ≤ l.val → y.regs (wReg r l) = x.regs (wReg r l) := by
  set K := Nat.log 2 n + 1
  have hK1 : 1 ≤ K := by omega
  have hK_le4 : K ≤ K ^ 4 := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ 4 := Nat.pow_le_pow_right hK1 (by omega)
  have hK2_le4 : K * K ≤ K ^ 4 := by
    rw [show K * K = K ^ 2 by ring]; exact Nat.pow_le_pow_right hK1 (by omega)
  have hK3_le4 : K * K * K ≤ K ^ 4 := by
    rw [show K * K * K = K ^ 3 by ring]; exact Nat.pow_le_pow_right hK1 (by omega)
  have hK3_eq : K * K * K = K ^ 3 := by ring
  have hK4_eq : K * K * (K * K) = K ^ 4 := by ring
  have h1_8192 : 1 ≤ 8192 * K ^ 3 := by have := one_le_pow₀ hK1 (n := 3); omega
  have h1_2048 : 1 ≤ 2048 * K ^ 4 := by have := one_le_pow₀ hK1 (n := 4); omega
  have h1_49152 : 1 ≤ 49152 * K ^ 4 := by have := one_le_pow₀ hK1 (n := 4); omega
  have han1 : 1 ≤ a * n := Nat.mul_pos ha hn
  have hfit_2n : Fits w (2 * n + 2) := fits_witness_linear hfit (by omega)
  have hfit_K : Fits w K := fits_witness_small hfit (by dsimp only [K] at hK_le4 ⊢; omega)
  have hfit_K2 : Fits w (K * K) := fits_witness_small hfit (by dsimp only [K] at hK2_le4 ⊢; omega)
  have hfit_K3 : Fits w (K * K * K) :=
    fits_witness_small hfit (by dsimp only [K] at hK3_le4 ⊢; omega)
  have hfit_K4 : Fits w (K ^ 4) := fits_witness_small hfit (by dsimp only [K]; omega)
  have hfit_8192 : Fits w (2 * (8192 * K ^ 3) + 2) :=
    fits_witness_small hfit (by dsimp only [K] at hK3_le4 hK3_eq ⊢; omega)
  have hfit_2048 : Fits w (2 * (2048 * K ^ 4) + 4) :=
    fits_witness_small hfit (by dsimp only [K]; omega)
  have hfit_49152 : Fits w (2 * (49152 * K ^ 4) + 4) :=
    fits_witness_small hfit (by dsimp only [K]; omega)
  have hfit_an : Fits w (2 * (a * n) + 2) := fits_witness_linear hfit (by omega)
  have hfit_rds : Fits w (Nat.log 2 (a * n) + 1) := by
    have : Nat.log 2 (a * n) < a * n := Nat.log_lt_self 2 (by omega)
    exact fits_witness_linear hfit (by omega)
  have htime : 1 + ((Nat.log 2 n * 4 + 6) + (5 + ((Nat.log 2 (8192 * K ^ 3) * 4 + 6) +
      (5 + ((2048 * K ^ 4 * (14 * (2048 * K ^ 4) + 20) + 7) +
      (5 + ((49152 * K ^ 4 * (14 * (49152 * K ^ 4) + 20) + 7) +
      (2 + ((Nat.log 2 (a * n) * 4 + 6) + 1))))))))) ≤ detWitnessParamsTime a n := by
    unfold detWitnessParamsTime; dsimp only [K]; omega
  -- 1. log2 n -> K
  let s1 := x.set ⟨0, by omega⟩ n
  have e1 : ExecWithin (B := .standard) w (.op (.copy ⟨0, by omega⟩ (wReg r 1))) x s1 1 :=
    execCopy hf.hN
  obtain ⟨s2, e2, ⟨hs2_1, hs2_mem⟩, hs2_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r 6 (by omega))
    (log2Code_spec hn hfit_2n (x := s1.comap (embedCallee r 6 (by omega)))
      (by simp [s1, Data.comap, embedCallee_eq_mk]))
  simp only [Data.comap, Function.comp_apply, embedCallee_eq_mk, Fin.val_one] at hs2_1 hs2_mem
  have hs2_w : ∀ l : Fin 42, s2.regs (wReg r l) = x.regs (wReg r l) := fun l ↦
    (hs2_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)).trans (set_low_wReg x 0 (by omega) n l)
  -- 2. K, K^2, K^3, 8192*K^3
  let s3a := s2.set (wReg r 19) K
  let s3b := s3a.set ⟨2, by omega⟩ (K * K)
  let s3c := s3b.set ⟨3, by omega⟩ (K * K * K)
  let s3d := s3c.set ⟨5, by omega⟩ 8192
  let s3e := s3d.set ⟨0, by omega⟩ (8192 * K ^ 3)
  have e3a : ExecWithin (B := .standard) w
      (.op (.bin .add (wReg r 19) ⟨1, by omega⟩ (wReg r 17))) s2 s3a 1 :=
    execBin (by rw [BinOp.eval, hs2_1, hs2_w 17, hf.hOne]) hfit_K
  have e3b : ExecWithin (B := .standard) w
      (.op (.bin .mul ⟨2, by omega⟩ (wReg r 19) (wReg r 19))) s3a s3b 1 :=
    execBin (by simp [BinOp.eval, s3a]) hfit_K2
  have e3c : ExecWithin (B := .standard) w
      (.op (.bin .mul ⟨3, by omega⟩ ⟨2, by omega⟩ (wReg r 19))) s3b s3c 1 :=
    execBin (by rw [BinOp.eval, set_low_wReg _ 2 (by omega)]; simp [s3b, s3a]) hfit_K3
  have e3d : ExecWithin (B := .standard) w (.op (.const ⟨5, by omega⟩ 8192)) s3c s3d 1 :=
    execConst (hfit_8192.of_le (by omega))
  have e3e : ExecWithin (B := .standard) w
      (.op (.bin .mul ⟨0, by omega⟩ ⟨5, by omega⟩ ⟨3, by omega⟩)) s3d s3e 1 :=
    execBin (by simp [BinOp.eval, s3d, s3c, Fin.ext_iff, hK3_eq]) (hfit_8192.of_le (by omega))
  have e3 : ExecWithin w _ s2 s3e 5 :=
    (e3a.seq (e3b.seq (e3c.seq (e3d.seq e3e)))).mono (by omega)
  -- 3. log2 (8192*K^3) -> t0
  obtain ⟨s4, e4, ⟨hs4_1, hs4_mem⟩, hs4_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r 6 (by omega))
    (log2Code_spec h1_8192 hfit_8192 (x := s3e.comap (embedCallee r 6 (by omega)))
      (by simp [s3e, Data.comap, embedCallee_eq_mk]))
  simp only [Data.comap, Function.comp_apply, embedCallee_eq_mk, Fin.val_one] at hs4_1 hs4_mem
  have hs4_w : ∀ l : Fin 42, l ≠ 19 → s4.regs (wReg r l) = x.regs (wReg r l) := fun l hl ↦ by
    rw [hs4_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)]
    simp only [s3e, s3d, s3c, s3b]
    rw [set_low_wReg _ 0 (by omega), set_low_wReg _ 5 (by omega), set_low_wReg _ 3 (by omega),
      set_low_wReg _ 2 (by omega)]
    have hne : wReg r l ≠ wReg r 19 := fun h ↦ hl (wReg_eq_iff.mp h)
    simp only [s3a, Data.set_regs, Function.update_of_ne hne, hs2_w l]
  have hs4_K : s4.regs (wReg r 19) = K := by
    rw [hs4_reg _ (fun j ↦ (wReg_ne_embedCallee _ 19 j).symm)]
    simp only [s3e, s3d, s3c, s3b]
    rw [set_low_wReg _ 0 (by omega), set_low_wReg _ 5 (by omega), set_low_wReg _ 3 (by omega),
      set_low_wReg _ 2 (by omega)]
    simp [s3a]
  -- 4. t0, K^2, K^4, 2048*K^4 -> findPrime -> p
  let s5a := s4.set (wReg r 22) (Nat.log 2 (8192 * K ^ 3))
  let s5b := s5a.set ⟨2, by omega⟩ (K * K)
  let s5c := s5b.set ⟨4, by omega⟩ (K ^ 4)
  let s5d := s5c.set ⟨5, by omega⟩ 2048
  let s5e := s5d.set ⟨8, by omega⟩ (2048 * K ^ 4)
  have e5a : ExecWithin (B := .standard) w (.op (.copy (wReg r 22) ⟨1, by omega⟩)) s4 s5a 1 :=
    execCopy hs4_1
  have e5b : ExecWithin (B := .standard) w
      (.op (.bin .mul ⟨2, by omega⟩ (wReg r 19) (wReg r 19))) s5a s5b 1 :=
    execBin (by simp [BinOp.eval, s5a, wReg_eq_iff, hs4_K]) hfit_K2
  have e5c : ExecWithin (B := .standard) w
      (.op (.bin .mul ⟨4, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩)) s5b s5c 1 :=
    execBin (by simp [BinOp.eval, s5b, hK4_eq]) hfit_K4
  have e5d : ExecWithin (B := .standard) w (.op (.const ⟨5, by omega⟩ 2048)) s5c s5d 1 :=
    execConst (hfit_2048.of_le (by omega))
  have e5e : ExecWithin (B := .standard) w
      (.op (.bin .mul ⟨8, by omega⟩ ⟨5, by omega⟩ ⟨4, by omega⟩)) s5d s5e 1 :=
    execBin (by simp [BinOp.eval, s5d, s5c, Fin.ext_iff]) (hfit_2048.of_le (by omega))
  have e5 : ExecWithin w _ s4 s5e 5 :=
    (e5a.seq (e5b.seq (e5c.seq (e5d.seq e5e)))).mono (by omega)
  obtain ⟨s6, e6, ⟨hs6_9, hs6_mem⟩, hs6_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r 16 (by omega))
    (findPrimeCode_spec h1_2048 hfit_2048 (x := s5e.comap (embedCallee r 16 (by omega)))
      (by simp [s5e, Data.comap, embedCallee_eq_mk]))
  simp only [Data.comap, Function.comp_apply, embedCallee_eq_mk] at hs6_9 hs6_mem
  have hs6_w : ∀ l : Fin 42, l ≠ 19 → l ≠ 22 → s6.regs (wReg r l) = x.regs (wReg r l) :=
    fun l h1 h2 ↦ by
      rw [hs6_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)]
      simp only [s5e, s5d, s5c, s5b]
      rw [set_low_wReg _ 8 (by omega), set_low_wReg _ 5 (by omega), set_low_wReg _ 4 (by omega),
        set_low_wReg _ 2 (by omega)]
      have hne : wReg r l ≠ wReg r 22 := fun h ↦ h2 (wReg_eq_iff.mp h)
      simp only [s5a, Data.set_regs, Function.update_of_ne hne, hs4_w l h1]
  have hs6_K : s6.regs (wReg r 19) = K := by
    rw [hs6_reg _ (fun j ↦ (wReg_ne_embedCallee _ 19 j).symm)]
    simp only [s5e, s5d, s5c, s5b]
    rw [set_low_wReg _ 8 (by omega), set_low_wReg _ 5 (by omega), set_low_wReg _ 4 (by omega),
      set_low_wReg _ 2 (by omega)]
    simp [s5a, wReg_eq_iff, hs4_K]
  have hs6_T0 : s6.regs (wReg r 22) = Nat.log 2 (8192 * K ^ 3) := by
    rw [hs6_reg _ (fun j ↦ (wReg_ne_embedCallee _ 22 j).symm)]
    simp only [s5e, s5d, s5c, s5b]
    rw [set_low_wReg _ 8 (by omega), set_low_wReg _ 5 (by omega), set_low_wReg _ 4 (by omega),
      set_low_wReg _ 2 (by omega)]
    simp [s5a]
  -- 5. p, K^2, K^4, 49152*K^4 -> findPrime -> q
  let s7a := s6.set (wReg r 20) (findPrime (2048 * K ^ 4))
  let s7b := s7a.set ⟨2, by omega⟩ (K * K)
  let s7c := s7b.set ⟨4, by omega⟩ (K ^ 4)
  let s7d := s7c.set ⟨5, by omega⟩ 49152
  let s7e := s7d.set ⟨8, by omega⟩ (49152 * K ^ 4)
  have e7a : ExecWithin (B := .standard) w (.op (.copy (wReg r 20) ⟨9, by omega⟩)) s6 s7a 1 :=
    execCopy hs6_9
  have e7b : ExecWithin (B := .standard) w
      (.op (.bin .mul ⟨2, by omega⟩ (wReg r 19) (wReg r 19))) s7a s7b 1 :=
    execBin (by simp [BinOp.eval, s7a, wReg_eq_iff, hs6_K]) hfit_K2
  have e7c : ExecWithin (B := .standard) w
      (.op (.bin .mul ⟨4, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩)) s7b s7c 1 :=
    execBin (by simp [BinOp.eval, s7b, hK4_eq]) hfit_K4
  have e7d : ExecWithin (B := .standard) w (.op (.const ⟨5, by omega⟩ 49152)) s7c s7d 1 :=
    execConst (hfit_49152.of_le (by omega))
  have e7e : ExecWithin (B := .standard) w
      (.op (.bin .mul ⟨8, by omega⟩ ⟨5, by omega⟩ ⟨4, by omega⟩)) s7d s7e 1 :=
    execBin (by simp [BinOp.eval, s7d, s7c, Fin.ext_iff]) (hfit_49152.of_le (by omega))
  have e7 : ExecWithin w _ s6 s7e 5 :=
    (e7a.seq (e7b.seq (e7c.seq (e7d.seq e7e)))).mono (by omega)
  obtain ⟨s8, e8, ⟨hs8_9, hs8_mem⟩, hs8_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r 16 (by omega))
    (findPrimeCode_spec h1_49152 hfit_49152 (x := s7e.comap (embedCallee r 16 (by omega)))
      (by simp [s7e, Data.comap, embedCallee_eq_mk]))
  simp only [Data.comap, Function.comp_apply, embedCallee_eq_mk] at hs8_9 hs8_mem
  have hs8_w : ∀ l : Fin 42, l ≠ 19 → l ≠ 20 → l ≠ 22 → s8.regs (wReg r l) = x.regs (wReg r l) :=
    fun l h1 h2 h3 ↦ by
      rw [hs8_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)]
      simp only [s7e, s7d, s7c, s7b]
      rw [set_low_wReg _ 8 (by omega), set_low_wReg _ 5 (by omega), set_low_wReg _ 4 (by omega),
        set_low_wReg _ 2 (by omega)]
      have hne : wReg r l ≠ wReg r 20 := fun h ↦ h2 (wReg_eq_iff.mp h)
      simp only [s7a, Data.set_regs, Function.update_of_ne hne, hs6_w l h1 h3]
  have hs8_K : s8.regs (wReg r 19) = K := by
    rw [hs8_reg _ (fun j ↦ (wReg_ne_embedCallee _ 19 j).symm)]
    simp only [s7e, s7d, s7c, s7b]
    rw [set_low_wReg _ 8 (by omega), set_low_wReg _ 5 (by omega), set_low_wReg _ 4 (by omega),
      set_low_wReg _ 2 (by omega)]
    simp [s7a, wReg_eq_iff, hs6_K]
  have hs8_P : s8.regs (wReg r 20) = findPrime (2048 * K ^ 4) := by
    rw [hs8_reg _ (fun j ↦ (wReg_ne_embedCallee _ 20 j).symm)]
    simp only [s7e, s7d, s7c, s7b]
    rw [set_low_wReg _ 8 (by omega), set_low_wReg _ 5 (by omega), set_low_wReg _ 4 (by omega),
      set_low_wReg _ 2 (by omega)]
    simp [s7a]
  have hs8_T0 : s8.regs (wReg r 22) = Nat.log 2 (8192 * K ^ 3) := by
    rw [hs8_reg _ (fun j ↦ (wReg_ne_embedCallee _ 22 j).symm)]
    simp only [s7e, s7d, s7c, s7b]
    rw [set_low_wReg _ 8 (by omega), set_low_wReg _ 5 (by omega), set_low_wReg _ 4 (by omega),
      set_low_wReg _ 2 (by omega)]
    simp [s7a, wReg_eq_iff, hs6_T0]
  -- 6. q, log2 (a * n) -> rounds
  let s9a := s8.set (wReg r 21) (findPrime (49152 * K ^ 4))
  let s9b := s9a.set ⟨0, by omega⟩ (a * n)
  have e9a : ExecWithin (B := .standard) w (.op (.copy (wReg r 21) ⟨9, by omega⟩)) s8 s9a 1 :=
    execCopy hs8_9
  have e9b : ExecWithin (B := .standard) w (.op (.copy ⟨0, by omega⟩ (wReg r 7))) s9a s9b 1 :=
    execCopy (by
      simp [s9a, wReg_eq_iff, hs8_w 7 (by decide) (by decide) (by decide), hf.hSz])
  have e9 : ExecWithin w _ s8 s9b 2 := (e9a.seq e9b).mono (by omega)
  obtain ⟨s10, e10, ⟨hs10_1, hs10_mem⟩, hs10_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r 6 (by omega))
    (log2Code_spec han1 hfit_an (x := s9b.comap (embedCallee r 6 (by omega)))
      (by simp [s9b, Data.comap, embedCallee_eq_mk]))
  simp only [Data.comap, Function.comp_apply, embedCallee_eq_mk, Fin.val_one] at hs10_1 hs10_mem
  have hs10_w : ∀ l : Fin 42, l ≠ 19 → l ≠ 20 → l ≠ 21 → l ≠ 22 →
      s10.regs (wReg r l) = x.regs (wReg r l) := fun l h1 h2 h3 h4 ↦ by
    rw [hs10_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)]
    simp only [s9b]; rw [set_low_wReg _ 0 (by omega)]
    have hne : wReg r l ≠ wReg r 21 := fun h ↦ h3 (wReg_eq_iff.mp h)
    simp only [s9a, Data.set_regs, Function.update_of_ne hne, hs8_w l h1 h2 h4]
  let s11 := s10.set (wReg r 23) (Nat.log 2 (a * n) + 1)
  have e11 : ExecWithin (B := .standard) w
      (.op (.bin .add (wReg r 23) ⟨1, by omega⟩ (wReg r 17))) s10 s11 1 :=
    execBin (by
      rw [BinOp.eval, hs10_1, hs10_w 17 (by decide) (by decide) (by decide) (by decide), hf.hOne])
      hfit_rds
  have hs11_eq : ∀ l : Fin 42, l.val < 19 → s11.regs (wReg r l) = x.regs (wReg r l) := fun l hl ↦ by
    have hne : wReg r l ≠ wReg r 23 := fun h ↦ by
      have := congrArg Fin.val (wReg_eq_iff.mp h); omega
    simp only [s11, Data.set_regs, Function.update_of_ne hne]
    exact hs10_w l (by intro h; subst h; omega) (by intro h; subst h; omega)
      (by intro h; subst h; omega) (by intro h; subst h; omega)
  have hmem_all : s11.mem = x.mem := by
    change s10.mem = x.mem
    rw [hs10_mem]; change s8.mem = x.mem
    rw [hs8_mem]; change s6.mem = x.mem
    rw [hs6_mem]; change s4.mem = x.mem
    rw [hs4_mem]; change s2.mem = x.mem
    rw [hs2_mem]; rfl
  refine ⟨s11,
    (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq
      (e10.seq e11)))))))))).mono htime,
    hf.of_agree hs11_eq,
    by
      have hne : wReg r 19 ≠ wReg r 23 := by rw [ne_eq, wReg_eq_iff]; decide
      rw [show s11.regs (wReg r 19) = s10.regs (wReg r 19) by
        simp [s11, Function.update_of_ne hne]]
      rw [hs10_reg _ (fun j ↦ (wReg_ne_embedCallee _ 19 j).symm)]
      simp only [s9b]; rw [set_low_wReg _ 0 (by omega)]; simp [s9a, wReg_eq_iff, hs8_K],
    by
      have hne : wReg r 20 ≠ wReg r 23 := by rw [ne_eq, wReg_eq_iff]; decide
      rw [show s11.regs (wReg r 20) = s10.regs (wReg r 20) by
        simp [s11, Function.update_of_ne hne]]
      rw [hs10_reg _ (fun j ↦ (wReg_ne_embedCallee _ 20 j).symm)]
      simp only [s9b]; rw [set_low_wReg _ 0 (by omega)]; simp [s9a, wReg_eq_iff, hs8_P],
    by
      have hne : wReg r 21 ≠ wReg r 23 := by rw [ne_eq, wReg_eq_iff]; decide
      rw [show s11.regs (wReg r 21) = s10.regs (wReg r 21) by
        simp [s11, Function.update_of_ne hne]]
      rw [hs10_reg _ (fun j ↦ (wReg_ne_embedCallee _ 21 j).symm)]
      simp only [s9b]; rw [set_low_wReg _ 0 (by omega)]; simp [s9a],
    by
      have hne : wReg r 22 ≠ wReg r 23 := by rw [ne_eq, wReg_eq_iff]; decide
      rw [show s11.regs (wReg r 22) = s10.regs (wReg r 22) by
        simp [s11, Function.update_of_ne hne]]
      rw [hs10_reg _ (fun j ↦ (wReg_ne_embedCallee _ 22 j).symm)]
      simp only [s9b]; rw [set_low_wReg _ 0 (by omega)]; simp [s9a, wReg_eq_iff, hs8_T0],
    by simp [s11], hmem_all, fun l hl ↦ by
      have hne : wReg r l ≠ wReg r 23 := fun h ↦ by
        have := congrArg Fin.val (wReg_eq_iff.mp h); omega
      simp only [s11, Data.set_regs, Function.update_of_ne hne]
      exact hs10_w l (by intro h; subst h; omega) (by intro h; subst h; omega)
        (by intro h; subst h; omega) (by intro h; subst h; omega)⟩

/-- Correctness of `detWitnessCode mm`: computes the exact witness matrix `detWitnessMul A B`
into `baseW` in `detWitnessTime T a n chunk` instructions for all dimensions `a, n` (`1 ≤ n`
whenever `1 ≤ a`), preserving memory outside `[baseW, baseW + a * n) ∪ scratch`. -/
theorem detWitnessCode_spec (mm : RectMatMulSubroutine σ T r)
    {a n chunk w : ℕ} (hn : 1 ≤ n)
    (hchunk1 : 1 ≤ chunk) (hchunk_le : chunk ≤ Nat.ceil ((n : ℝ) ^ σ))
    (A : Matrix (Fin a) (Fin n) Bool) (B : Matrix (Fin n) (Fin n) Bool)
    (baseA baseB baseW baseScr : ℕ)
    (hd : WitnessDisjoint a n baseA baseB baseW baseScr (witnessScratch mm a n))
    (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr))
    {x : Data (r + 64)}
    (h0 : x.regs (wReg r 0) = a) (h1 : x.regs (wReg r 1) = n)
    (h2 : x.regs (wReg r 2) = baseA) (h3 : x.regs (wReg r 3) = baseB)
    (h4 : x.regs (wReg r 4) = baseW) (h5 : x.regs (wReg r 5) = baseScr)
    (h6 : x.regs (wReg r 6) = chunk)
    (hA : BoolMatAt A baseA x.mem) (hB : BoolMatAt B baseB x.mem) :
    ∃ y : Data (r + 64),
      ExecWithin w (detWitnessCode mm) x y (detWitnessTime T a n chunk) ∧
      WitnessMatAt (detWitnessMul A B) baseW y.mem ∧
      (∀ l : Fin 42, (l.val < 7 ∨ l = 40) → y.regs (wReg r l) = x.regs (wReg r l)) ∧
      (∀ addr, ¬ (baseW ≤ addr ∧ addr < baseW + a * n) →
        ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) →
        y.mem addr = x.mem addr) := by
  obtain ⟨s0, hs0_ex, hf0, hs0_mem, hs0_hi⟩ :=
    exec_detWitnessSetup (mm := mm) hfit h0 h1 h2 h3 h4 h5 h6
  by_cases ha0 : a = 0
  · subst ha0
    let y := s0.set (wReg r 18) 0
    have ebr : ExecWithin (B := .standard) w
        (.branch (.eq (wReg r 0) (wReg r 18)) (.op (.const (wReg r 18) 0))
          (.branch (.eq (wReg r 1) (wReg r 18)) (.op (.const (wReg r 18) 0))
            (detWitnessMainCode mm))) s0 y 2 :=
      ExecWithin.branch_pos (T := 1) (by rw [Cond.holds_eq, hf0.hA, hf0.hZero])
        (execConst (hfit.of_le (Nat.zero_le _)))
    refine ⟨y, (hs0_ex.seq ebr).mono (by
        unfold detWitnessTime detWitnessParamsTime; dsimp only; omega),
      fun i ↦ Fin.elim0 i,
      fun l hl ↦ by
        have hne : wReg r l ≠ wReg r 18 := fun h ↦ by
          have := congrArg Fin.val (wReg_eq_iff.mp h)
          rcases hl with hl | rfl <;> omega
        simp only [y, Data.set_regs, Function.update_of_ne hne]
        rcases hl with hl | rfl
        · match l, hl with
          | ⟨0, _⟩, _ => exact hf0.hA.trans h0.symm
          | ⟨1, _⟩, _ => exact hf0.hN.trans h1.symm
          | ⟨2, _⟩, _ => exact hf0.hBaseA.trans h2.symm
          | ⟨3, _⟩, _ => exact hf0.hBaseB.trans h3.symm
          | ⟨4, _⟩, _ => exact hf0.hBaseW.trans h4.symm
          | ⟨5, _⟩, _ => exact hf0.hBaseScr.trans h5.symm
          | ⟨6, _⟩, _ => exact hf0.hChunk.trans h6.symm
          | ⟨_ + 7, _⟩, hk => exact absurd hk (by simp)
        · exact hs0_hi 40 (by decide),
      fun addr _ _ ↦ by rw [show y.mem addr = s0.mem addr from rfl, hs0_mem]⟩
  · have ha1 : 1 ≤ a := by omega
    have hn_ne : n ≠ 0 := by omega
    set K := Nat.log 2 n + 1
    set p := findPrime (2048 * K ^ 4)
    set q := findPrime (49152 * K ^ 4)
    set t₀ := Nat.log 2 (8192 * K ^ 3)
    set rounds := Nat.log 2 (a * n) + 1
    have hK1 : 1 ≤ K := by omega
    have hK4 : 2048 * K ^ 4 ≠ 0 := by have := one_le_pow₀ hK1 (n := 4); omega
    obtain ⟨hp_prime, _, _⟩ := findPrime_spec hK4
    have hp_pos : 0 < p := hp_prime.pos
    have hscr_def : witnessScratch mm a n = 2 * n + 6 * (a * n) + mm.scratch n := rfl
    have hK_le4 : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ 4 := by
      calc Nat.log 2 n + 1 = (Nat.log 2 n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (Nat.log 2 n + 1) ^ 4 := Nat.pow_le_pow_right hK1 (by omega)
    have hrds_le : rounds ≤ 4 * (a * n) + 10 := by
      have : Nat.log 2 (a * n) < a * n := Nat.log_lt_self 2 (Nat.ne_of_gt (Nat.mul_pos ha1 hn))
      dsimp only [rounds]; omega
    set bC0 := baseScr + 2 * n + a * n
    set bMM := baseScr + 2 * n + 6 * (a * n)
    have hdC0_A : DisjointRange bC0 (a * n) baseA (a * n) :=
      disjoint_sub hd.hSA (by omega) (by omega)
    have hdC0_B : DisjointRange bC0 (a * n) baseB (n * n) :=
      disjoint_sub hd.hSB (by omega) (by omega)
    have hdMM_A : DisjointRange bMM (mm.scratch n) baseA (a * n) :=
      disjoint_sub hd.hSA (by omega) (by omega)
    have hdMM_B : DisjointRange bMM (mm.scratch n) baseB (n * n) :=
      disjoint_sub hd.hSB (by omega) (by omega)
    have hdMM_C0 : DisjointRange bMM (mm.scratch n) bC0 (a * n) := Or.inr (by omega)
    have hfit_fbW : Fits w (baseW + a * n + 2) := fits_witness_baseW hfit
    have hfit_fbU : Fits w (baseScr + n + 2) :=
      (fits_witness_scrBlock hfit (b1 := baseScr) (l1 := n) (b2 := baseScr) (l2 := n)
        (by omega) (by omega)).of_le (by omega)
    have hfit_mm0 := fits_witness_mm hfit (bA := baseA) (bOut := bC0) (le_max_left _ _) (by omega)
    have h2pow_le : ∀ t < K, 2 ^ (t + 2) ≤ 4 * n := fun t ht ↦ by
      have hle : 2 ^ t ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by omega) (by omega)
      have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn_ne
      have h4 : 2 ^ (t + 2) = 4 * 2 ^ t := by rw [pow_add]; ring
      omega
    -- Step 1: params
    obtain ⟨s1, hs1_ex, hf1, hs1_K, hs1_P, hs1_Q, hs1_T0, hs1_Rds, hs1_mem, hs1_hi⟩ :=
      exec_detWitnessParams ha1 hn hfit hf0
    have hs1_mem0 : s1.mem = x.mem := hs1_mem.trans hs0_mem
    -- Step 2: fill baseW with n -> W₀
    let W₀ : Matrix (Fin a) (Fin n) (Option (Fin n)) := Matrix.of fun _ _ ↦ none
    obtain ⟨s2, hs2_ex, hs2_0, hs2_1, hs2_2, hs2_mem, hs2_reg⟩ :=
      exec_prepFillBlock hf1.hBaseW hf1.hSz hf1.hN
    obtain ⟨s3, hs3_ex, ⟨hs3_fill, hs3_fr⟩, hs3_reg⟩ := ExecWithin.rename_post
      (embedCallee_injective r 8 (by omega))
      (fillBlockCode_spec (dst := baseW) (len := a * n) (val := n) (w := w) hfit_fbW
        (x := s2.comap (embedCallee r 8 (by omega))) hs2_0 hs2_1 hs2_2)
    dsimp only [Data.comap] at hs3_fill hs3_fr
    have hs3_w : ∀ l : Fin 42, s3.regs (wReg r l) = s1.regs (wReg r l) := fun l ↦
      (hs3_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)).trans (hs2_reg l)
    have hs3_f : WitnessFrame a n baseA baseB baseW baseScr chunk s3 :=
      hf1.of_agree (fun l _ ↦ hs3_w l)
    have hs3_W : WitnessMatAt W₀ baseW s3.mem := fun i j ↦ by
      have hin := fin_mat_addr_in (base := 0) i j
      simpa [W₀, Nat.add_assoc] using hs3_fill (i.val * n + j.val) (by omega)
    -- Step 3: C₀ := A * B at bC0
    obtain ⟨s4, hs4_ex, hs4_0, hs4_1, hs4_2, hs4_3, hs4_4, hs4_5, hs4_6, hs4_mem, hs4_reg⟩ :=
      exec_prepSplitMM hs3_f hs3_f.hBaseA hs3_f.hBaseC0
    have hs4_A : MatAt (boolMatrixToNat A) baseA
        (s4.comap (embedCallee r (r + 12) (by omega))).mem := fun i k ↦ by
      dsimp only [Data.comap]
      rw [hs4_mem, hs3_fr _ (fun h ↦ hd.hWA.not_mem_of_mem h (fin_mat_addr_in i k)), hs2_mem,
        hs1_mem0]
      exact (boolMatAt_iff_matAt A baseA x.mem).mp hA i k
    have hs4_B : MatAt (boolMatrixToNat B) baseB
        (s4.comap (embedCallee r (r + 12) (by omega))).mem := fun k j ↦ by
      dsimp only [Data.comap]
      rw [hs4_mem, hs3_fr _ (fun h ↦ hd.hWB.not_mem_of_mem h (fin_mat_addr_in k j)), hs2_mem,
        hs1_mem0]
      exact (boolMatAt_iff_matAt B baseB x.mem).mp hB k j
    set C₀ := boolMatrixToNat A * boolMatrixToNat B
    obtain ⟨s5, hs5_ex, ⟨hs5_C0, _, hs5_fr⟩, hs5_reg⟩ := ExecWithin.rename_post
      (embedCallee_injective r (r + 12) (by omega))
      (splitMatMulCode_spec mm hn hchunk1 hchunk_le (boolMatrixToNat A) (boolMatrixToNat B)
        (fun i k ↦ by simp only [boolMatrixToNat_apply]; split_ifs <;> omega)
        (fun k j ↦ by simp only [boolMatrixToNat_apply]; split_ifs <;> omega)
        baseA baseB bC0 bMM hdC0_A hdC0_B hdMM_A hdMM_B hdMM_C0 hfit_mm0
        (x := s4.comap (embedCallee r (r + 12) (by omega)))
        hs4_0 hs4_1 hs4_2 hs4_3 hs4_4 hs4_5 hs4_6 hs4_A hs4_B)
    dsimp only [Data.comap] at hs5_C0 hs5_fr
    have hs5_w : ∀ l : Fin 42, s5.regs (wReg r l) = s1.regs (wReg r l) := fun l ↦
      (hs5_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)).trans ((hs4_reg l).trans (hs3_w l))
    have hs5_f : WitnessFrame a n baseA baseB baseW baseScr chunk s5 :=
      hf1.of_agree (fun l _ ↦ hs5_w l)
    -- Step 4: fill baseU with 1 -> MaskAt (fun _ ↦ true)
    obtain ⟨s6, hs6_ex, hs6_0, hs6_1, hs6_2, hs6_mem, hs6_reg⟩ :=
      exec_prepFillBlock hs5_f.hBaseU hs5_f.hN hs5_f.hOne
    obtain ⟨s7, hs7_ex, ⟨hs7_fill, hs7_fr⟩, hs7_reg⟩ := ExecWithin.rename_post
      (embedCallee_injective r 8 (by omega))
      (fillBlockCode_spec (dst := baseScr) (len := n) (val := 1) (w := w) hfit_fbU
        (x := s6.comap (embedCallee r 8 (by omega))) hs6_0 hs6_1 hs6_2)
    dsimp only [Data.comap] at hs7_fill hs7_fr
    have hs7_w : ∀ l : Fin 42, s7.regs (wReg r l) = s1.regs (wReg r l) := fun l ↦
      (hs7_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)).trans ((hs6_reg l).trans (hs5_w l))
    have hs7_f : WitnessFrame a n baseA baseB baseW baseScr chunk s7 :=
      hf1.of_agree (fun l _ ↦ hs7_w l)
    have hs7_U : MaskAt (fun _ : Fin n ↦ true) baseScr s7.mem := fun k ↦ by
      simpa using hs7_fill k.val k.isLt
    have hs7_out : ∀ addr, ¬ (baseW ≤ addr ∧ addr < baseW + a * n) →
        ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) →
        s7.mem addr = x.mem addr := fun addr hw hsc ↦ by
      rw [hs7_fr addr (by omega), hs6_mem, hs5_fr addr (by omega) (by omega), hs4_mem,
        hs3_fr addr hw, hs2_mem, hs1_mem0]
    have hs7_A : BoolMatAt A baseA s7.mem := fun i k ↦ by
      have hin := fin_mat_addr_in (base := baseA) i k
      rw [hs7_out _ (fun h ↦ hd.hWA.not_mem_of_mem h hin) (fun h ↦ hd.hSA.not_mem_of_mem h hin)]
      exact hA i k
    have hs7_B : BoolMatAt B baseB s7.mem := fun k j ↦ by
      have hin := fin_mat_addr_in (base := baseB) k j
      rw [hs7_out _ (fun h ↦ hd.hWB.not_mem_of_mem h hin) (fun h ↦ hd.hSB.not_mem_of_mem h hin)]
      exact hB k j
    have hs7_W : WitnessMatAt W₀ baseW s7.mem := fun i j ↦ by
      have hin := fin_mat_addr_in (base := baseW) i j
      rw [hs7_fr _ (fun h ↦ hd.hSW.not_mem_of_mem ⟨by omega, by omega⟩ hin), hs6_mem,
        hs5_fr _ (fun h ↦ hd.hSW.not_mem_of_mem ⟨by omega, by omega⟩ hin)
          (fun h ↦ hd.hSW.not_mem_of_mem ⟨by omega, by omega⟩ hin), hs4_mem]
      exact hs3_W i j
    have hs7_C0 : MatAt C₀ bC0 s7.mem := fun i j ↦ by
      have hin := fin_mat_addr_in (base := bC0) i j
      rw [hs7_fr _ (by omega), hs6_mem]; exact hs5_C0 i j
    -- Step 5: initial isolateCode mm -> W₁
    set W₁ := isolateAndUpdate A B q K (fun _ ↦ true) W₀
    obtain ⟨s8, hs8_ex, hs8_W, hs8_reg, _, hs8_c0, _, hs8_out⟩ :=
      isolateCode_spec mm hn hchunk1 hchunk_le A B (fun _ ↦ true) W₀ baseA baseB baseW baseScr
        hd hfit hs7_f ((hs7_w 19).trans hs1_K) ((hs7_w 21).trans hs1_Q) hs7_A hs7_B hs7_U hs7_W
    have hs8_w : ∀ l : Fin 42, l ≠ 37 → l ≠ 38 → s8.regs (wReg r l) = s1.regs (wReg r l) :=
      fun l h1 h2 ↦ (hs8_reg l h1 h2).trans (hs7_w l)
    have hs8_C0 : MatAt C₀ bC0 s8.mem := fun i j ↦ by
      have hin := fin_mat_addr_in (base := bC0) i j
      rw [hs8_c0 _ (by omega) (by omega)]; exact hs7_C0 i j
    have hs8_out0 : ∀ addr, ¬ (baseW ≤ addr ∧ addr < baseW + a * n) →
        ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) →
        s8.mem addr = x.mem addr := fun addr hw hsc ↦
      (hs8_out addr hw hsc).trans (hs7_out addr hw hsc)
    -- Step 6: bucket loop t = 0 .. K - 1
    let bucketW (k : ℕ) : Matrix (Fin a) (Fin n) (Option (Fin n)) :=
      ((List.finRange K).take k).foldl (fun Wcur (t : Fin K) ↦
        if t₀ ≤ t.val then bucketRounds A B p q K (t.val - t₀) t.val hp_pos C₀ rounds Wcur
        else Wcur) W₁
    let b0a := s8.set (wReg r 24) 0
    let b0b := b0a.set (wReg r 25) 1
    let b0c := b0b.set (wReg r 26) 2
    have eb0a : ExecWithin (B := .standard) w (.op (.const (wReg r 24) 0)) s8 b0a 1 :=
      execConst (hfit.of_le (Nat.zero_le _))
    have eb0b : ExecWithin (B := .standard) w (.op (.const (wReg r 25) 1)) b0a b0b 1 :=
      execConst (fits_witness_linear hfit (by omega))
    have eb0c : ExecWithin (B := .standard) w (.op (.const (wReg r 26) 2)) b0b b0c 1 :=
      execConst (fits_witness_linear hfit (by omega))
    let TbrMax := bucketRoundsTime T a n chunk p q K K rounds
    have hbr_mono : ∀ s ≤ K, bucketRoundsTime T a n chunk p q K s rounds ≤ TbrMax :=
      fun _ hs ↦ bucketRoundsTime_mono_steps hs
    let BInv : ℕ → Data (r + 64) → Prop := fun t s ↦
      (∀ l : Fin 42, (l.val < 24 ∨ l = 40) → s.regs (wReg r l) = s1.regs (wReg r l)) ∧
      s.regs (wReg r 25) = 2 ^ t ∧ s.regs (wReg r 26) = 2 ^ (t + 1) ∧
      WitnessMatAt (bucketW t) baseW s.mem ∧
      (∀ addr, bC0 ≤ addr → addr < bC0 + a * n → s.mem addr = s8.mem addr) ∧
      (∀ addr, ¬ (baseW ≤ addr ∧ addr < baseW + a * n) →
        ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) → s.mem addr = x.mem addr)
    obtain ⟨z, hz_ex, hzP, _⟩ := ExecWithin.loop_count (w := w) (N := K) (T := TbrMax + 8)
      (index := wReg r 24) (limit := wReg r 19) (body := detWitnessBucketBody mm) (x := b0c) BInv
      (fun s hs ↦ (hs.1 19 (Or.inl (by decide))).trans hs1_K)
      (fun s hs ht_lt ↦ by
        set t := s.regs (wReg r 24) with ht_eq
        have htake : (List.finRange K).take (t + 1) = (List.finRange K).take t ++ [⟨t, ht_lt⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp [ht_lt])]; simp
        have hW_succ : bucketW (t + 1) =
            if t₀ ≤ t then bucketRounds A B p q K (t - t₀) t hp_pos C₀ rounds (bucketW t)
            else bucketW t := by
          simp only [bucketW, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hs_T0 : s.regs (wReg r 22) = t₀ := (hs.1 22 (Or.inl (by decide))).trans hs1_T0
        have hbr_step : ∃ u : Data (r + 64),
            ExecWithin w
              (.branch (.lt (wReg r 24) (wReg r 22)) (.op (.const (wReg r 18) 0))
                (.seq (.op (.bin .sub (wReg r 29) (wReg r 24) (wReg r 22)))
                  (bucketRoundsCode mm))) s u (TbrMax + 4) ∧
            (∀ l : Fin 42, (l.val < 24 ∨ l = 40) → u.regs (wReg r l) = s1.regs (wReg r l)) ∧
            u.regs (wReg r 24) = t ∧ u.regs (wReg r 25) = 2 ^ t ∧
            u.regs (wReg r 26) = 2 ^ (t + 1) ∧
            WitnessMatAt (bucketW (t + 1)) baseW u.mem ∧
            (∀ addr, bC0 ≤ addr → addr < bC0 + a * n → u.mem addr = s8.mem addr) ∧
            (∀ addr, ¬ (baseW ≤ addr ∧ addr < baseW + a * n) →
              ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) →
              u.mem addr = x.mem addr) := by
          by_cases hlt0 : t < t₀
          · have hnotge : ¬ t₀ ≤ t := by omega
            let u := s.set (wReg r 18) 0
            refine ⟨u, (ExecWithin.branch_pos (T := 1)
              (by rw [Cond.holds_lt, ← ht_eq, hs_T0]; exact hlt0)
              (execConst (hfit.of_le (Nat.zero_le _)))).mono (by omega),
              fun l hl ↦ by
                by_cases h18 : l = 18
                · subst h18; simp [u, hf1.hZero]
                · have hne : wReg r l ≠ wReg r 18 := fun h ↦ h18 (wReg_eq_iff.mp h)
                  simp only [u, Data.set_regs, Function.update_of_ne hne, hs.1 l hl],
              by simp [u, wReg_eq_iff, ht_eq.symm], by simp [u, wReg_eq_iff, hs.2.1],
              by simp [u, wReg_eq_iff, hs.2.2.1],
              by simp only [hW_succ, hnotge, ite_false]; exact hs.2.2.2.1, hs.2.2.2.2.1,
                hs.2.2.2.2.2⟩
          · have hge : t₀ ≤ t := by omega
            let u0 := s.set (wReg r 29) (t - t₀)
            have eu0 : ExecWithin (B := .standard) w
                (.op (.bin .sub (wReg r 29) (wReg r 24) (wReg r 22))) s u0 1 :=
              execBin (by rw [BinOp.eval, ← ht_eq, hs_T0])
                (fits_witness_small hfit (by dsimp only [K] at ht_lt ⊢; omega))
            have hu0_w : ∀ l : Fin 42, (l.val < 24 ∨ l = 40) →
                u0.regs (wReg r l) = s1.regs (wReg r l) :=
              fun l hl ↦ by
                have hne : wReg r l ≠ wReg r 29 := fun h ↦ by
                  have := congrArg Fin.val (wReg_eq_iff.mp h)
                  rcases hl with hl | rfl <;> omega
                simp only [u0, Data.set_regs, Function.update_of_ne hne, hs.1 l hl]
            have hu0_f : WitnessFrame a n baseA baseB baseW baseScr chunk u0 :=
              hf1.of_agree (fun l hl ↦ hu0_w l (Or.inl (by omega)))
            have hu0_A : BoolMatAt A baseA u0.mem := fun i k ↦ by
              have hin := fin_mat_addr_in (base := baseA) i k
              rw [show u0.mem _ = s.mem _ from rfl,
                hs.2.2.2.2.2 _ (fun h ↦ hd.hWA.not_mem_of_mem h hin)
                  (fun h ↦ hd.hSA.not_mem_of_mem h hin)]
              exact hA i k
            have hu0_B : BoolMatAt B baseB u0.mem := fun k j ↦ by
              have hin := fin_mat_addr_in (base := baseB) k j
              rw [show u0.mem _ = s.mem _ from rfl,
                hs.2.2.2.2.2 _ (fun h ↦ hd.hWB.not_mem_of_mem h hin)
                  (fun h ↦ hd.hSB.not_mem_of_mem h hin)]
              exact hB k j
            have hu0_C0 : MatAt C₀ bC0 u0.mem := fun i j ↦ by
              have hin := fin_mat_addr_in (base := bC0) i j
              rw [show u0.mem _ = s.mem _ from rfl, hs.2.2.2.2.1 _ (by omega) (by omega)]
              exact hs8_C0 i j
            obtain ⟨u, hu_ex, hu_W, hu_reg, hu_c0, hu_out⟩ :=
              bucketRoundsCode_spec mm hn (steps := t - t₀) (t := t) (rounds := rounds)
                (by dsimp only [K] at ht_lt ⊢; omega) hrds_le hchunk1 hchunk_le A B (bucketW t)
                baseA baseB baseW baseScr hd hfit hu0_f
                ((hu0_w 19 (Or.inl (by decide))).trans hs1_K)
                ((hu0_w 20 (Or.inl (by decide))).trans hs1_P)
                ((hu0_w 21 (Or.inl (by decide))).trans hs1_Q)
                ((hu0_w 23 (Or.inl (by decide))).trans hs1_Rds)
                (by simp [u0, wReg_eq_iff, hs.2.1]) (by simp [u0, wReg_eq_iff, hs.2.2.1])
                (by simp [u0]) hu0_A hu0_B hs.2.2.2.1 hu0_C0
            have htm := hbr_mono (t - t₀) (by omega)
            refine ⟨u, (ExecWithin.branch_neg (T := TbrMax + 1)
              (by rw [Cond.holds_lt, ← ht_eq, hs_T0]; exact hlt0)
              ((eu0.seq hu_ex).mono (by rw [Nat.add_comm]; exact Nat.add_le_add_right htm 1))).mono
              (by omega),
              fun l hl ↦ (hu_reg l
                (by intro h; subst h; exact absurd hl (by decide))
                (by intro h; subst h; exact absurd hl (by decide))
                (by rcases hl with hl | rfl <;> omega)).trans (hu0_w l hl),
              (hu_reg 24 (by decide) (by decide) (by omega)).trans
                (by simp [u0, wReg_eq_iff, ht_eq.symm]),
              (hu_reg 25 (by decide) (by decide) (by omega)).trans
                (by simp [u0, wReg_eq_iff, hs.2.1]),
              (hu_reg 26 (by decide) (by decide) (by omega)).trans
                (by simp [u0, wReg_eq_iff, hs.2.2.1]),
              by simp only [hW_succ, hge, ite_true]; exact hu_W,
              fun addr hlo hhi ↦
                (hu_c0 addr hlo (by dsimp only [bC0] at hhi; omega)).trans
                  (hs.2.2.2.2.1 addr hlo hhi),
              fun addr hw hsc ↦ (hu_out addr hw hsc).trans (hs.2.2.2.2.2 addr hw hsc)⟩
        obtain ⟨u, hu_ex, hu_w, hu_t, hu_lo, hu_hi, hu_W, hu_c0, hu_out⟩ := hbr_step
        let v1 := u.set (wReg r 25) (2 ^ (t + 1))
        let v2 := v1.set (wReg r 26) (2 ^ (t + 2))
        let v3 := v2.set (wReg r 24) (t + 1)
        have hpow2 : 2 ^ (t + 1) + 2 ^ (t + 1) = 2 ^ (t + 2) := by rw [pow_succ]; ring
        have h4n := h2pow_le t ht_lt
        have ev1 : ExecWithin (B := .standard) w (.op (.copy (wReg r 25) (wReg r 26))) u v1 1 :=
          execCopy hu_hi
        have ev2 : ExecWithin (B := .standard) w
            (.op (.bin .add (wReg r 26) (wReg r 26) (wReg r 26))) v1 v2 1 :=
          execBin (by simp [BinOp.eval, v1, wReg_eq_iff, hu_hi, hpow2])
            (fits_witness_linear hfit (by omega))
        have ev3 : ExecWithin (B := .standard) w
            (.op (.bin .add (wReg r 24) (wReg r 24) (wReg r 17))) v2 v3 1 :=
          execBin (by
            simp [BinOp.eval, v2, v1, wReg_eq_iff, hu_t, hu_w 17 (Or.inl (by decide)), hf1.hOne])
            (fits_witness_small hfit (by dsimp only [K] at ht_lt ⊢; omega))
        refine ⟨v3, (hu_ex.seq (ev1.seq (ev2.seq ev3))).mono (by omega),
          ⟨fun l hl ↦ by
              have h24 : wReg r l ≠ wReg r 24 := fun h ↦ by
                have := congrArg Fin.val (wReg_eq_iff.mp h)
                rcases hl with hl | rfl <;> omega
              have h26 : wReg r l ≠ wReg r 26 := fun h ↦ by
                have := congrArg Fin.val (wReg_eq_iff.mp h)
                rcases hl with hl | rfl <;> omega
              have h25 : wReg r l ≠ wReg r 25 := fun h ↦ by
                have := congrArg Fin.val (wReg_eq_iff.mp h)
                rcases hl with hl | rfl <;> omega
              simp only [v3, v2, v1, Data.set_regs, Function.update_of_ne h24,
                Function.update_of_ne h26, Function.update_of_ne h25, hu_w l hl],
            by simp [v3, v2, v1, wReg_eq_iff], by simp [v3, v2, wReg_eq_iff],
            hu_W, hu_c0, hu_out⟩, by simp [v3]⟩)
      (by simp [b0c, b0b, b0a, wReg_eq_iff])
      ⟨fun l hl ↦ by
          have h26 : wReg r l ≠ wReg r 26 := fun h ↦ by
            have := congrArg Fin.val (wReg_eq_iff.mp h)
            rcases hl with hl | rfl <;> omega
          have h25 : wReg r l ≠ wReg r 25 := fun h ↦ by
            have := congrArg Fin.val (wReg_eq_iff.mp h)
            rcases hl with hl | rfl <;> omega
          have h24 : wReg r l ≠ wReg r 24 := fun h ↦ by
            have := congrArg Fin.val (wReg_eq_iff.mp h)
            rcases hl with hl | rfl <;> omega
          simp only [b0c, b0b, b0a, Data.set_regs, Function.update_of_ne h26,
            Function.update_of_ne h25, Function.update_of_ne h24]
          exact hs8_w l
            (by intro h; subst h; exact absurd hl (by decide))
            (by intro h; subst h; exact absurd hl (by decide)),
        by simp [b0c, b0b, b0a, wReg_eq_iff], by simp [b0c, b0b, b0a, wReg_eq_iff],
        by simpa [bucketW, b0c, b0b, b0a, wReg_eq_iff] using hs8_W,
        fun _ _ _ ↦ rfl, hs8_out0⟩
    have hbucket_eq : bucketW K = detWitnessMul A B := by
      have htake : (List.finRange K).take K = List.finRange K := List.take_of_length_le (by simp)
      have h2MK : 2 * (6 * (4096 * K ^ 3)) * K = 49152 * K ^ 4 := by ring
      have h2M : 2 * (4096 * K ^ 3) = 8192 * K ^ 3 := by ring
      rw [detWitnessMul_of_ne_zero A B hn_ne hp_pos]
      simp only [bucketW, htake, W₁, W₀, C₀, h2MK, h2M, t₀, p, q, K, rounds]
    have hmain_ex : ExecWithin w (detWitnessMainCode mm) s0 z
        (detWitnessParamsTime a n + (a * n * 5 + 4) +
          (((a + chunk - 1) / chunk) * (T n + 14) + 3) + (n * 5 + 4) +
          isoTime T a n chunk q K + K * (TbrMax + 10) + 20) := by
      have h0_24 : b0c.regs (wReg r 24) = 0 := by simp [b0c, b0b, b0a, wReg_eq_iff]
      have hz_ex' : ExecWithin w (.loop (.lt (wReg r 24) (wReg r 19)) (detWitnessBucketBody mm))
          b0c z (K * (TbrMax + 10) + 2) :=
        hz_ex.mono (by rw [h0_24, Nat.sub_zero, Nat.add_assoc])
      change ExecWithin w (isolateCode mm) s7 s8 (isoTime T a n chunk q K) at hs8_ex
      exact (hs1_ex.seq (hs2_ex.seq (hs3_ex.seq (hs4_ex.seq (hs5_ex.seq (hs6_ex.seq
        (hs7_ex.seq (hs8_ex.seq (eb0a.seq (eb0b.seq (eb0c.seq hz_ex'))))))))))).mono (by omega)
    have hbr_inner : ExecWithin w
        (.branch (.eq (wReg r 1) (wReg r 18)) (.op (.const (wReg r 18) 0))
          (detWitnessMainCode mm)) s0 z
        (detWitnessParamsTime a n + (a * n * 5 + 4) +
          (((a + chunk - 1) / chunk) * (T n + 14) + 3) + (n * 5 + 4) +
          isoTime T a n chunk q K + K * (TbrMax + 10) + 22) :=
      (ExecWithin.branch_neg (by rw [Cond.holds_eq, hf0.hN, hf0.hZero]; exact hn_ne) hmain_ex).mono
        (by omega)
    have hbr_outer : ExecWithin w
        (.branch (.eq (wReg r 0) (wReg r 18)) (.op (.const (wReg r 18) 0))
          (.branch (.eq (wReg r 1) (wReg r 18)) (.op (.const (wReg r 18) 0))
            (detWitnessMainCode mm))) s0 z
        (detWitnessParamsTime a n + (a * n * 5 + 4) +
          (((a + chunk - 1) / chunk) * (T n + 14) + 3) + (n * 5 + 4) +
          isoTime T a n chunk q K + K * (TbrMax + 10) + 24) :=
      (ExecWithin.branch_neg (by rw [Cond.holds_eq, hf0.hA, hf0.hZero]; exact ha0) hbr_inner).mono
        (by omega)
    refine ⟨z, (hs0_ex.seq hbr_outer).mono ?_, hbucket_eq ▸ hzP.2.2.2.1, fun l hl ↦ ?_,
      hzP.2.2.2.2.2⟩
    · unfold detWitnessTime; dsimp only [TbrMax, K, p, q, rounds]; omega
    · rcases hl with hl | rfl
      · rw [hzP.1 l (Or.inl (by omega))]
        match l, hl with
        | ⟨0, _⟩, _ => exact hf1.hA.trans h0.symm
        | ⟨1, _⟩, _ => exact hf1.hN.trans h1.symm
        | ⟨2, _⟩, _ => exact hf1.hBaseA.trans h2.symm
        | ⟨3, _⟩, _ => exact hf1.hBaseB.trans h3.symm
        | ⟨4, _⟩, _ => exact hf1.hBaseW.trans h4.symm
        | ⟨5, _⟩, _ => exact hf1.hBaseScr.trans h5.symm
        | ⟨6, _⟩, _ => exact hf1.hChunk.trans h6.symm
        | ⟨_ + 7, _⟩, hk => exact absurd hk (by simp)
      · exact (hzP.1 40 (Or.inr rfl)).trans ((hs1_hi 40 (by decide)).trans (hs0_hi 40 (by decide)))

end DetWitnessCode

/-! ### Explicit polylogarithmic bound on `detWitnessTime` -/

/-- Explicit polylogarithmic bound on `detWitnessTime T a n chunk` whenever `1 ≤ a ≤ n`,
`1 ≤ chunk`, and `n * n ≤ T n` (which holds automatically for every `RectMatMulSubroutine` by
`sq_le_time_of_rectMatMul`). -/
private theorem detWitnessParamsTime_le {a n K : ℕ} (ha : 1 ≤ a) (han : a ≤ n) (hn : 1 ≤ n)
    (hK_eq : K = Nat.log 2 n + 1) :
    detWitnessParamsTime a n ≤ 2 ^ 40 * K ^ 16 := by
  have hK1 : 1 ≤ K := by omega
  have hK8 : K ^ 8 ≤ K ^ 16 := Nat.pow_le_pow_right hK1 (by decide)
  have hK4 : K ^ 4 ≤ K ^ 16 := Nat.pow_le_pow_right hK1 (by decide)
  have hK1_16 : K ≤ K ^ 16 := by simpa using Nat.pow_le_pow_right hK1 (show 1 ≤ 16 by decide)
  have hK16_1 : 1 ≤ K ^ 16 := one_le_pow₀ hK1
  have hrds_le : Nat.log 2 (a * n) + 1 ≤ 2 * K := by
    have hn2K : n < 2 ^ K := hK_eq ▸ Nat.lt_pow_succ_log_self (by omega) n
    have han2 : a * n < 2 ^ (2 * K) := by
      calc a * n ≤ n * n := Nat.mul_le_mul_right n han
        _ < 2 ^ K * 2 ^ K := Nat.mul_lt_mul'' hn2K hn2K
        _ = 2 ^ (2 * K) := by rw [← pow_add]; congr 1; omega
    have := Nat.log_lt_of_lt_pow (by positivity) han2
    omega
  have hlog8192 : Nat.log 2 (8192 * K ^ 3) ≤ 14 + 3 * K := by
    have hK2 : K < 2 ^ K := Nat.lt_two_pow_self
    have hlt : 8192 * K ^ 3 < 2 ^ (14 + 3 * K) := by
      calc 8192 * K ^ 3 ≤ 8192 * (2 ^ K) ^ 3 :=
            Nat.mul_le_mul_left 8192 (Nat.pow_le_pow_left (le_of_lt hK2) 3)
        _ < 2 ^ 14 * (2 ^ K) ^ 3 :=
            Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos (Nat.two_pow_pos K) 3)
        _ = 2 ^ (14 + 3 * K) := by rw [← pow_mul, ← pow_add, Nat.mul_comm]
    have := Nat.log_lt_of_lt_pow (by have := one_le_pow₀ hK1 (n := 3); omega) hlt
    omega
  have hlog_n : Nat.log 2 n ≤ K ^ 16 := by omega
  have hlog_an : Nat.log 2 (a * n) ≤ 2 * K ^ 16 := by omega
  have hlog_8 : Nat.log 2 (8192 * K ^ 3) ≤ 17 * K ^ 16 := by omega
  have hp_t : 2048 * K ^ 4 * (14 * (2048 * K ^ 4) + 20) ≤
      (14 * 2048 * 2048 + 20 * 2048) * K ^ 16 := by
    have : 2048 * K ^ 4 * (14 * (2048 * K ^ 4) + 20) =
        (14 * 2048 * 2048) * K ^ 8 + (20 * 2048) * K ^ 4 := by ring
    have h1 := Nat.mul_le_mul_left (14 * 2048 * 2048) hK8
    have h2 := Nat.mul_le_mul_left (20 * 2048) hK4
    have h3 : (14 * 2048 * 2048) * K ^ 16 + (20 * 2048) * K ^ 16 =
        (14 * 2048 * 2048 + 20 * 2048) * K ^ 16 := by ring
    omega
  have hq_t : 49152 * K ^ 4 * (14 * (49152 * K ^ 4) + 20) ≤
      (14 * 49152 * 49152 + 20 * 49152) * K ^ 16 := by
    have : 49152 * K ^ 4 * (14 * (49152 * K ^ 4) + 20) =
        (14 * 49152 * 49152) * K ^ 8 + (20 * 49152) * K ^ 4 := by ring
    have h1 := Nat.mul_le_mul_left (14 * 49152 * 49152) hK8
    have h2 := Nat.mul_le_mul_left (20 * 49152) hK4
    have h3 : (14 * 49152 * 49152) * K ^ 16 + (20 * 49152) * K ^ 16 =
        (14 * 49152 * 49152 + 20 * 49152) * K ^ 16 := by ring
    omega
  unfold detWitnessParamsTime; dsimp only; rw [← hK_eq]
  have hmul : (4 + 68 + (14 * 2048 * 2048 + 20 * 2048) +
      (14 * 49152 * 49152 + 20 * 49152) + 8 + 60) * K ^ 16 ≤ 2 ^ 40 * K ^ 16 :=
    Nat.mul_le_mul_right _ (by norm_num)
  have hdist : (4 + 68 + (14 * 2048 * 2048 + 20 * 2048) +
      (14 * 49152 * 49152 + 20 * 49152) + 8 + 60) * K ^ 16 =
      4 * K ^ 16 + 68 * K ^ 16 + (14 * 2048 * 2048 + 20 * 2048) * K ^ 16 +
      (14 * 49152 * 49152 + 20 * 49152) * K ^ 16 + 8 * K ^ 16 + 60 * K ^ 16 := by ring
  omega

private theorem detWitnessTime_aux_le_polylog {T : ℕ → ℕ} {a n chunk K p q rounds : ℕ}
    (ha : 1 ≤ a) (han : a ≤ n) (hn : 1 ≤ n) (hch : 1 ≤ chunk) (hsq : n * n ≤ T n)
    (hK_eq : K = Nat.log 2 n + 1) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hp_le : p ≤ 2 ^ 12 * K ^ 4) (hq_le : q ≤ 2 ^ 17 * K ^ 4)
    (hrds_eq : rounds = Nat.log 2 (a * n) + 1) :
    detWitnessParamsTime a n + (a * n * 5 + 4) + (((a + chunk - 1) / chunk) * (T n + 14) + 3) +
      (n * 5 + 4) + isoTime T a n chunk q K +
      K * (bucketRoundsTime T a n chunk p q K K rounds + 10) + 40 ≤
      2 ^ 56 * ((a + chunk - 1) / chunk) * T n * K ^ 16 := by
  set ch := (a + chunk - 1) / chunk with hch_def
  set M := ch * T n
  have hK1 : 1 ≤ K := by omega
  have hch1 : 1 ≤ ch := by rw [hch_def, Nat.le_div_iff_mul_le hch]; omega
  have hT1 : 1 ≤ T n := le_trans (Nat.mul_pos hn hn) hsq
  have hM1 : 1 ≤ M := Nat.mul_pos hch1 hT1
  have hT_le : T n ≤ M := Nat.le_mul_of_pos_left (T n) hch1
  have han_le : a * n ≤ M := le_trans (le_trans (Nat.mul_le_mul_right n han) hsq) hT_le
  have hn_le : n ≤ M := le_trans (le_trans (Nat.le_mul_of_pos_left n hn) hsq) hT_le
  have ha_le : a ≤ M := le_trans han hn_le
  have hch_le : ch ≤ M := Nat.le_mul_of_pos_right ch hT1
  have hchT14 : ch * (T n + 14) ≤ 15 * M := by
    have : ch * (T n + 14) = M + 14 * ch := by dsimp only [M]; ring
    omega
  have hrds_le : rounds ≤ 2 * K := by
    have hn2K : n < 2 ^ K := hK_eq ▸ Nat.lt_pow_succ_log_self (by omega) n
    have han2 : a * n < 2 ^ (2 * K) := by
      calc a * n ≤ n * n := Nat.mul_le_mul_right n han
        _ < 2 ^ K * 2 ^ K := Nat.mul_lt_mul'' hn2K hn2K
        _ = 2 ^ (2 * K) := by rw [← pow_add]; congr 1; omega
    have := Nat.log_lt_of_lt_pow (by positivity) han2
    omega
  -- 1. uwTime ≤ 150 * M
  have huw : uwTime T a n chunk ≤ 150 * M :=
    uwTime_le_mul hM1 han_le ha_le (hch_def ▸ hchT14)
  -- 2. isoTime ≤ 2^43 * (M * K^9)
  have hiso : isoTime T a n chunk q K ≤ 2 ^ 43 * (M * K ^ 9) :=
    isoTime_le_polylog hM1 hK1 hq1 hn_le hq_le huw
  -- 3-4. bestHalvingTime ≤ 2^45 * (M * K^13)
  have hbh : bestHalvingTime T a n chunk p K ≤ 2 ^ 45 * (M * K ^ 13) :=
    bestHalvingTime_le_polylog hM1 hK1 hp1 han_le ha_le hn_le (hch_def ▸ hchT14) hp_le
  -- 5. halvingLoopTime ≤ 2^46 * (M * K^14)
  have hhl : halvingLoopTime T a n chunk p K K ≤ 2 ^ 46 * (M * K ^ 14) :=
    halvingLoopTime_le_polylog hM1 hK1 han_le ha_le hn_le (hch_def ▸ hchT14) hbh
  -- 6. bucketRoundsTime + 10 ≤ 2^49 * (M * K^15)
  have hbr : bucketRoundsTime T a n chunk p q K K rounds + 10 ≤ 2 ^ 49 * (M * K ^ 15) :=
    bucketRoundsTime_add_ten_le_polylog hM1 hK1 han_le hn_le hrds_le hiso hhl
  -- 7. Combine all terms without huge numerals in omega
  have hpar : detWitnessParamsTime a n ≤ 2 ^ 40 * (M * K ^ 16) := by
    calc detWitnessParamsTime a n ≤ 2 ^ 40 * K ^ 16 := detWitnessParamsTime_le ha han hn hK_eq
      _ = 2 ^ 40 * (1 * K ^ 16) := by ring
      _ ≤ 2 ^ 40 * (M * K ^ 16) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hM1)
  have hM16 : M ≤ M * K ^ 16 := Nat.le_mul_of_pos_right M (one_le_pow₀ hK1)
  have h16 : 1 ≤ M * K ^ 16 := Nat.mul_pos hM1 (one_le_pow₀ hK1)
  have hiso16 : isoTime T a n chunk q K ≤ 2 ^ 43 * (M * K ^ 16) :=
    le_trans hiso (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left M
      (Nat.pow_le_pow_right hK1 (by decide))))
  have hloop16 : K * (bucketRoundsTime T a n chunk p q K K rounds + 10) ≤
      2 ^ 49 * (M * K ^ 16) := by
    calc K * (bucketRoundsTime T a n chunk p q K K rounds + 10)
        ≤ K * (2 ^ 49 * (M * K ^ 15)) := Nat.mul_le_mul_left K hbr
      _ = 2 ^ 49 * (M * K ^ 16) := by ring
  have hsmall16 : (a * n * 5 + 4) + (ch * (T n + 14) + 3) + (n * 5 + 4) + 40 ≤
      100 * (M * K ^ 16) := by omega
  calc detWitnessParamsTime a n + (a * n * 5 + 4) + (ch * (T n + 14) + 3) + (n * 5 + 4) +
        isoTime T a n chunk q K + K * (bucketRoundsTime T a n chunk p q K K rounds + 10) + 40
      = detWitnessParamsTime a n + isoTime T a n chunk q K +
          K * (bucketRoundsTime T a n chunk p q K K rounds + 10) +
          ((a * n * 5 + 4) + (ch * (T n + 14) + 3) + (n * 5 + 4) + 40) := by ring
    _ ≤ 2 ^ 40 * (M * K ^ 16) + 2 ^ 43 * (M * K ^ 16) + 2 ^ 49 * (M * K ^ 16) +
          100 * (M * K ^ 16) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hpar hiso16) hloop16) hsmall16
    _ = (2 ^ 40 + 2 ^ 43 + 2 ^ 49 + 100) * (M * K ^ 16) := by ring
    _ ≤ 2 ^ 56 * (M * K ^ 16) := Nat.mul_le_mul_right _ (by norm_num)
    _ = 2 ^ 56 * ch * T n * K ^ 16 := by dsimp only [M]; ring

/-- Explicit polylogarithmic bound on `detWitnessTime T a n chunk` whenever `1 ≤ a ≤ n`,
`1 ≤ chunk`, and `n * n ≤ T n` (which holds automatically for every `RectMatMulSubroutine` by
`sq_le_time_of_rectMatMul`). -/
theorem detWitnessTime_le_polylog {T : ℕ → ℕ} {a n chunk : ℕ} (ha : 1 ≤ a) (han : a ≤ n)
    (hn : 1 ≤ n) (hch : 1 ≤ chunk) (hsq : n * n ≤ T n) :
    detWitnessTime T a n chunk ≤
      2 ^ 56 * ((a + chunk - 1) / chunk) * T n * (Nat.log 2 n + 1) ^ 16 := by
  have hK1 : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
  have hK4 : 2048 * (Nat.log 2 n + 1) ^ 4 ≠ 0 := by have := one_le_pow₀ hK1 (n := 4); omega
  have hq4 : 49152 * (Nat.log 2 n + 1) ^ 4 ≠ 0 := by have := one_le_pow₀ hK1 (n := 4); omega
  have hp_spec := findPrime_spec hK4
  have hq_spec := findPrime_spec hq4
  exact detWitnessTime_aux_le_polylog ha han hn hch hsq rfl hp_spec.1.one_le hq_spec.1.one_le
    (by omega) (by omega) rfl


end Papers.arxiv_2606_25612
