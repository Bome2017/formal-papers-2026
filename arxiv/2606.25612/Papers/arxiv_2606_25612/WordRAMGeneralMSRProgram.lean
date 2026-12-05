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

public import Papers.arxiv_2606_25612.WordRAMGeneralMSR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standalone Deterministic Word-RAM Multi-Source Reachability Program and Theorem 1.1

This module wraps `msrCode mm` from `WordRAMGeneralMSR.lean` into a standalone flat deterministic,
width-blind Word-RAM program (`msrProgram mm : Program .standard (r + 64)`) using
`Cslib.WordRAM.Code.computesListInTime_program` and proves **Theorem 1.1** (`thm:multi-source`,
`main.tex:372-374`) unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2606_25612.msrEntryCode`, `Papers.arxiv_2606_25612.msrProgram`: standalone
  flat deterministic, width-blind Word-RAM program solving general-graph multi-source reachability.

## Main results

* `Papers.arxiv_2606_25612.thm_multi_source` (**Theorem 1.1**, `main.tex:372-374`): for every
  `0 ≤ σ ≤ 1` and `ε > 0`, a fixed deterministic, width-blind Word-RAM program solves multi-source
  reachability on all general `n`-vertex digraphs with `1 ≤ |S| ≤ ⌈n^σ⌉` in
  `O(n^(rectMatMulExponent σ + ε))` instructions at every fitting `O(log n)` word width.
-/

public section

namespace Papers.arxiv_2606_25612

open Cslib.WordRAM

private def msrEntryLoad (r : ℕ) : Code .standard (r + 64) :=
  let rA := mReg r 0; let rN := mReg r 1; let rBG := mReg r 2; let rBS := mReg r 3
  let rBR := mReg r 4; let rWB := mReg r 5; let rOut := mReg r 18; let rT := mReg r 19
  ram[
    rT ← #1;
    rA ← *rT;
    rT ← #2;
    rN ← *rT;
    rBG ← #3;
    rT ← rN * rN;
    rBS ← rBG + rT;
    rOut ← rBS + rA;
    rT ← rA * rN;
    *rOut ← rT;
    rWB ← #1;
    rBR ← rOut + rWB;
    rWB ← rBR + rT
  ]

/-- End-to-end structured general-graph multi-source reachability code reading `encodeMSRInput`
from `Data.init` and writing length-prefixed `encodeMSROutput` at `mReg r 18`. -/
def msrEntryCode {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r) :
    Code .standard (r + 64) :=
  .seq (msrEntryLoad r) (msrCode mm)

/-- Standalone flat deterministic Word-RAM program for general-graph multi-source reachability
via `Cslib.WordRAM.Code.program`. -/
def msrProgram {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r) :
    Program .standard (r + 64) :=
  (msrEntryCode mm).program (mReg r 18)

/-- `msrEntryCode mm` is deterministic (`IsRandFree`). -/
theorem isRandFree_msrEntryCode {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r) :
    (msrEntryCode mm).IsRandFree := by
  simp only [msrEntryCode, msrEntryLoad, Code.IsRandFree, true_and, and_true]
  exact isRandFree_msrCode mm

/-- `msrEntryCode mm` is width-blind (`¬ ReadsWidth`). -/
theorem not_readsWidth_msrEntryCode {σ : ℝ} {T : ℕ → ℕ} {r : ℕ}
    (mm : RectMatMulSubroutine σ T r) : ¬ (msrEntryCode mm).ReadsWidth := by
  have h := not_readsWidth_msrCode mm
  simp [msrEntryCode, msrEntryLoad, Code.ReadsWidth, Op.ReadsWidth, Op.bin, h]

/-- **Theorem 1.1** (`thm:multi-source`, `main.tex:372-374`): For every `0 ≤ σ ≤ 1` and `ε > 0`,
there exists a fixed deterministic, width-blind Word-RAM program `prog : Program .standard r`
(operating on standard `O(log n)`-bit words) that solves general-graph multi-source reachability
from any source set `S` of size `1 ≤ |S| ≤ ⌈n^σ⌉` in `O(n^(rectMatMulExponent σ + ε))` Word-RAM
instructions. -/
theorem thm_multi_source {σ ε : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hε : 0 < ε) :
    ∃ (r : ℕ) (prog : Program .standard r) (k : ℕ) (C : ℝ),
      0 < k ∧ 0 < C ∧
      prog.IsRandFree ∧ ¬ prog.ReadsWidth ∧
      prog.ComputesListInTime (fun _ (inst : MSRInstance σ) ↦ encodeMSRInput inst)
        (fun inst _ ↦ Nat.floor (C * (inst.n : ℝ) ^ (rectMatMulExponent σ + ε)))
        (fun inst w ↦ logWidth k inst.n ≤ w)
        (fun inst ↦ encodeMSROutput inst) ∧
      InputAdmissible (fun _ (inst : MSRInstance σ) ↦ encodeMSRInput inst)
        (fun inst w ↦ logWidth k inst.n ≤ w) := by
  obtain ⟨τ, r, T, mm, c, hτ2, hτ_lt, hc, hT_bd, hS_bd⟩ :=
    exists_subroutine_of_rectMatMulExponent_add hσ0 hε
  have hδ : 0 < rectMatMulExponent σ + ε - τ := by linarith
  obtain ⟨Clog, hClog_pos, hlog_bd⟩ := exists_polylog_le_const_mul_rpow 1 hδ
  let C : ℝ := (120 * c) * ((2 : ℝ) ^ τ) * Clog + 800
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  let dW : ℕ := max 4 (Nat.ceil τ + 1)
  let cNat : ℕ := Nat.ceil c + 1
  let CW : ℕ := 2 ^ dW * cNat + 120
  let k : ℕ := dW + Nat.log 2 (CW + 1) + 2
  have hk_pos : 0 < k := by dsimp only [k]; omega
  refine ⟨r + 64, msrProgram mm, k, C, hk_pos, hC_pos,
    Code.isRandFree_program.mpr (isRandFree_msrEntryCode mm),
    Code.not_readsWidth_program (not_readsWidth_msrEntryCode mm) _, ?_, ?_⟩
  · -- Prove Program.ComputesListInTime via Code.computesListInTime_program
    have hwb_le : ∀ inst : MSRInstance σ,
        let a := inst.a; let n := inst.n
        let wb := 3 + n * n + a + 1 + a * n
        msrWordBound mm a n wb ≤ CW * n ^ dW + 1 := by
      intro inst a n wb
      have ha1 : 1 ≤ a := inst.ha
      have hn1 : 1 ≤ n := inst.hn
      have han : a ≤ n := by
        have h1 : (n : ℝ) ^ σ ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hσ1
        rw [Real.rpow_one] at h1
        exact le_trans inst.ha_le (Nat.ceil_le.mpr h1)
      let N := 2 ^ Nat.clog 2 n
      have hN_lt : N < 2 * n := (pow_clog_two_bounds hn1).2
      have hN1 : 1 ≤ N := Nat.one_le_two_pow
      have hpow_mono : ∀ m ≤ 4, n ^ m ≤ n ^ dW := fun m hm ↦
        Nat.pow_le_pow_right hn1 (le_trans hm (le_max_left 4 _))
      have h1d : 1 ≤ n ^ dW := one_le_pow₀ hn1
      have hn_d : n ≤ n ^ dW := by simpa using hpow_mono 1 (by omega)
      have hn2_d : n * n ≤ n ^ dW := by rw [← sq]; exact hpow_mono 2 (by omega)
      have hn3_d : n ^ 3 ≤ n ^ dW := hpow_mono 3 (by omega)
      have han_d : a * n ≤ n ^ dW := le_trans (Nat.mul_le_mul_right n han) hn2_d
      have hNN_d : N * N ≤ 4 * n ^ dW := by
        calc N * N ≤ (2 * n) * (2 * n) := Nat.mul_le_mul (le_of_lt hN_lt) (le_of_lt hN_lt)
          _ = 4 * (n * n) := by ring
          _ ≤ 4 * n ^ dW := Nat.mul_le_mul_left 4 hn2_d
      have haN_d : a * N ≤ 2 * n ^ dW := by
        calc a * N ≤ n * (2 * n) := Nat.mul_le_mul han (le_of_lt hN_lt)
          _ = 2 * (n * n) := by ring
          _ ≤ 2 * n ^ dW := Nat.mul_le_mul_left 2 hn2_d
      have hN3_d : N ^ 3 ≤ 8 * n ^ dW := by
        calc N ^ 3 ≤ (2 * n) ^ 3 := Nat.pow_le_pow_left (le_of_lt hN_lt) 3
          _ = 8 * n ^ 3 := by ring
          _ ≤ 8 * n ^ dW := Nat.mul_le_mul_left 8 hn3_d
      have hSmax : mmScratchMax mm N ≤ 2 ^ dW * cNat * n ^ dW := by
        refine mmScratchMax_le_of_le mm fun b hb1 hbN ↦ ?_
        have h1 : (mm.scratch b : ℝ) ≤ c * (b : ℝ) ^ τ := hS_bd b hb1
        have h2 : c ≤ (cNat : ℝ) := by
          have := Nat.le_ceil c; dsimp only [cNat]; push_cast; linarith
        have h3 : (b : ℝ) ^ τ ≤ ((2 * n : ℕ) : ℝ) ^ (dW : ℝ) := by
          have hb2n : (b : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
            exact_mod_cast le_trans hbN (le_of_lt hN_lt)
          have hτd : τ ≤ (dW : ℝ) := by
            have := Nat.le_ceil τ
            have hd : Nat.ceil τ ≤ dW := le_trans (Nat.le_succ _) (le_max_right _ _)
            have hdR : (Nat.ceil τ : ℝ) ≤ (dW : ℝ) := by exact_mod_cast hd
            linarith
          calc (b : ℝ) ^ τ ≤ ((2 * n : ℕ) : ℝ) ^ τ :=
                Real.rpow_le_rpow (Nat.cast_nonneg b) hb2n (by linarith)
            _ ≤ ((2 * n : ℕ) : ℝ) ^ (dW : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * n)) hτd
        have h4 : (mm.scratch b : ℝ) ≤ (2 ^ dW * cNat * n ^ dW : ℕ) := by
          calc (mm.scratch b : ℝ) ≤ c * (b : ℝ) ^ τ := h1
            _ ≤ (cNat : ℝ) * ((2 * n : ℕ) : ℝ) ^ (dW : ℝ) :=
                mul_le_mul h2 h3 (by positivity) (by positivity)
            _ = (cNat : ℝ) * ((2 * n : ℕ) : ℝ) ^ dW := by rw [Real.rpow_natCast]
            _ = ((2 ^ dW * cNat * n ^ dW : ℕ) : ℝ) := by push_cast; ring
        exact_mod_cast h4
      have hcw : CW * n ^ dW = 2 ^ dW * cNat * n ^ dW + 120 * n ^ dW := by
        dsimp only [CW]; ring
      rw [msrWordBound_eq_sum, msrScratch_eq_add, direachScratch_eq_add]
      dsimp only [wb]
      dsimp only [N] at hN_lt hNN_d haN_d hN3_d hSmax
      omega
    have htime : ∀ (inst : MSRInstance σ),
        msrTime T inst.a inst.n + 13 + 1 ≤
          Nat.floor (C * (inst.n : ℝ) ^ (rectMatMulExponent σ + ε)) := by
      intro inst
      have ha1 : 1 ≤ inst.a := inst.ha
      have hn1 : 1 ≤ inst.n := inst.hn
      have han : inst.a ≤ inst.n := by
        have h1 : (inst.n : ℝ) ^ σ ≤ (inst.n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hσ1
        rw [Real.rpow_one] at h1
        exact le_trans inst.ha_le (Nat.ceil_le.mpr h1)
      let k' := Nat.clog 2 inst.n
      let N := 2 ^ k'
      have hnN : inst.n ≤ N := (pow_clog_two_bounds hn1).1
      have hN_lt : N < 2 * inst.n := (pow_clog_two_bounds hn1).2
      have hk'_le : k' ≤ Nat.log 2 inst.n + 1 := by
        have h2 : inst.n < 2 ^ (Nat.log 2 inst.n + 1) := Nat.lt_pow_succ_log_self (by omega) inst.n
        exact Nat.clog_le_of_le_pow (le_of_lt h2)
      have ha_le_N : inst.a ≤ Nat.ceil ((N : ℝ) ^ σ) := by
        have hpow : (inst.n : ℝ) ^ σ ≤ (N : ℝ) ^ σ :=
          Real.rpow_le_rpow (Nat.cast_nonneg inst.n) (by exact_mod_cast hnN) hσ0
        exact le_trans inst.ha_le (Nat.ceil_mono hpow)
      have hdr := lem_runtime_wordRAM mm hσ1 hτ2 hc hT_bd ha_le_N
      have hnR_pos : (0 : ℝ) < (inst.n : ℝ) := by exact_mod_cast hn1
      have hnR1 : (1 : ℝ) ≤ (inst.n : ℝ) := by exact_mod_cast hn1
      have hN_leR : (N : ℝ) ≤ 2 * (inst.n : ℝ) := by exact_mod_cast le_of_lt hN_lt
      have hNτ : (N : ℝ) ^ τ ≤ (2 : ℝ) ^ τ * (inst.n : ℝ) ^ τ := by
        calc (N : ℝ) ^ τ ≤ (2 * (inst.n : ℝ)) ^ τ :=
              Real.rpow_le_rpow (Nat.cast_nonneg N) hN_leR (by linarith)
          _ = (2 : ℝ) ^ τ * (inst.n : ℝ) ^ τ := Real.mul_rpow (by norm_num) (by positivity)
      have hlogR : (k' : ℝ) ≤ Clog * (inst.n : ℝ) ^ (rectMatMulExponent σ + ε - τ) := by
        have h1 : (k' : ℝ) ≤ ((Nat.log 2 inst.n + 1 : ℕ) : ℝ) ^ 1 := by
          rw [pow_one]; exact_mod_cast hk'_le
        exact le_trans h1 (hlog_bd inst.n hn1)
      have hpow_comb : (inst.n : ℝ) ^ τ * (inst.n : ℝ) ^ (rectMatMulExponent σ + ε - τ) =
          (inst.n : ℝ) ^ (rectMatMulExponent σ + ε) := by
        rw [← Real.rpow_add hnR_pos]; ring_nf
      have hsq_le : ((inst.n * inst.n : ℕ) : ℝ) ≤ (inst.n : ℝ) ^ (rectMatMulExponent σ + ε) := by
        have h2le : (2 : ℝ) ≤ rectMatMulExponent σ + ε := by
          have := two_le_rectMatMulExponent hσ0; linarith
        calc ((inst.n * inst.n : ℕ) : ℝ) = (inst.n : ℝ) ^ (2 : ℝ) := by
              rw [Real.rpow_two]; push_cast; ring
          _ ≤ (inst.n : ℝ) ^ (rectMatMulExponent σ + ε) :=
              Real.rpow_le_rpow_of_exponent_le hnR1 h2le
      have hlin_nat : (3 * k' + 5) + 17 + (6 + (inst.n * (inst.n * 11 + 10) + 8)) +
          (24 + (220 * inst.n + 92 * (inst.n * inst.n) + 42)) + (3 + (N * 5 + 4)) +
          (3 + (N * N * 5 + 4)) + (6 + (inst.n * (inst.n * 19 + 10) + 5)) +
          (4 + (inst.a * 9 + 4)) + 6 + (8 + (inst.a * (inst.n * 11 + 12) + 4)) + 14 +
          60 * (N * inst.a) + 20 ≤ 800 * (inst.n * inst.n) := by
        have h1 : inst.n ≤ inst.n * inst.n := Nat.le_mul_of_pos_left _ hn1
        have h2 : inst.a * inst.n ≤ inst.n * inst.n := Nat.mul_le_mul_right _ han
        have h3 : N * N ≤ 4 * (inst.n * inst.n) := by
          calc N * N ≤ (2 * inst.n) * (2 * inst.n) :=
                Nat.mul_le_mul (le_of_lt hN_lt) (le_of_lt hN_lt)
            _ = 4 * (inst.n * inst.n) := by ring
        have h4 : N * inst.a ≤ 2 * (inst.n * inst.n) := by
          calc N * inst.a ≤ (2 * inst.n) * inst.n := Nat.mul_le_mul (le_of_lt hN_lt) han
            _ = 2 * (inst.n * inst.n) := by ring
        have h5 : k' ≤ 2 * inst.n := by
          have : Nat.log 2 inst.n < inst.n := Nat.log_lt_self 2 (by omega)
          omega
        have h6 : inst.n * (inst.n * 11 + 10) = 11 * (inst.n * inst.n) + 10 * inst.n := by ring
        have h7 : inst.n * (inst.n * 19 + 10) = 19 * (inst.n * inst.n) + 10 * inst.n := by ring
        have h8 : inst.a * (inst.n * 11 + 12) = 11 * (inst.a * inst.n) + 12 * inst.a := by ring
        omega
      have hlinR : (((3 * k' + 5) + 17 + (6 + (inst.n * (inst.n * 11 + 10) + 8)) +
          (24 + (220 * inst.n + 92 * (inst.n * inst.n) + 42)) + (3 + (N * 5 + 4)) +
          (3 + (N * N * 5 + 4)) + (6 + (inst.n * (inst.n * 19 + 10) + 5)) +
          (4 + (inst.a * 9 + 4)) + 6 + (8 + (inst.a * (inst.n * 11 + 12) + 4)) + 14 +
          60 * (N * inst.a) + 20 : ℕ) : ℝ) ≤ 800 * (inst.n : ℝ) ^ (rectMatMulExponent σ + ε) := by
        calc (((3 * k' + 5) + 17 + (6 + (inst.n * (inst.n * 11 + 10) + 8)) +
              (24 + (220 * inst.n + 92 * (inst.n * inst.n) + 42)) + (3 + (N * 5 + 4)) +
              (3 + (N * N * 5 + 4)) + (6 + (inst.n * (inst.n * 19 + 10) + 5)) +
              (4 + (inst.a * 9 + 4)) + 6 + (8 + (inst.a * (inst.n * 11 + 12) + 4)) + 14 +
              60 * (N * inst.a) + 20 : ℕ) : ℝ)
            ≤ ((800 * (inst.n * inst.n) : ℕ) : ℝ) := by exact_mod_cast hlin_nat
          _ = 800 * ((inst.n * inst.n : ℕ) : ℝ) := by push_cast; ring
          _ ≤ 800 * (inst.n : ℝ) ^ (rectMatMulExponent σ + ε) :=
              mul_le_mul_of_nonneg_left hsq_le (by norm_num)
      have hdr_main : (120 * c) * (N : ℝ) ^ τ * (k' : ℝ) ≤
          (120 * c) * (2 : ℝ) ^ τ * Clog * (inst.n : ℝ) ^ (rectMatMulExponent σ + ε) := by
        calc (120 * c) * (N : ℝ) ^ τ * (k' : ℝ)
            ≤ (120 * c) * ((2 : ℝ) ^ τ * (inst.n : ℝ) ^ τ) *
                (Clog * (inst.n : ℝ) ^ (rectMatMulExponent σ + ε - τ)) := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left hNτ (by positivity)
              · exact hlogR
              · positivity
              · positivity
          _ = (120 * c) * (2 : ℝ) ^ τ * Clog *
                ((inst.n : ℝ) ^ τ * (inst.n : ℝ) ^ (rectMatMulExponent σ + ε - τ)) := by ring
          _ = (120 * c) * (2 : ℝ) ^ τ * Clog * (inst.n : ℝ) ^ (rectMatMulExponent σ + ε) := by
              rw [hpow_comb]
      apply Nat.le_floor
      rw [msrTime_eq_sum]
      dsimp only [k', N] at hdr hdr_main hlinR ⊢
      have h60 : 60 * ((2 ^ Nat.clog 2 inst.n : ℕ) : ℝ) * (inst.a : ℝ) =
          60 * ((2 : ℝ) ^ Nat.clog 2 inst.n * (inst.a : ℝ)) := by push_cast; ring
      rw [h60] at hdr
      push_cast at hlinR ⊢
      dsimp only [C]
      linarith
    refine (Code.computesListInTime_program (B := .standard)
      (encode := fun _ (inst : MSRInstance σ) ↦ encodeMSRInput inst)
      (time := fun inst _ ↦ msrTime T inst.a inst.n + 13)
      (allowed := fun inst w ↦ logWidth k inst.n ≤ w)
      (f := fun inst ↦ encodeMSROutput inst)
      (msrEntryCode mm) (mReg r 18) ?_).mono (fun inst _ ↦ htime inst) (fun _ _ h ↦ h)
    · -- Execute msrEntryCode mm on Data.init (encodeMSRInput inst)
      intro inst w hw _
      let a := inst.a; let n := inst.n
      let baseG := 3; let baseS := 3 + n * n; let outHdr := baseS + a
      let baseR := outHdr + 1; let wb := baseR + a * n
      have ha_eq : a = inst.a := rfl
      have hn_eq : n = inst.n := rfl
      have hnn_eq : n * n = inst.n * inst.n := rfl
      have han_eq : a * n = inst.a * inst.n := rfl
      have hbaseG_eq : baseG = 3 := rfl
      have hbaseS_eq : baseS = baseG + n * n := rfl
      have houtHdr_eq : outHdr = baseS + a := rfl
      have hbaseR_eq : baseR = outHdr + 1 := rfl
      have hwb_eq : wb = baseR + a * n := rfl
      have hfit : Fits w (msrWordBound mm a n wb) :=
        (fits_of_logWidth inst.hn le_rfl hw).of_le (hwb_le inst)
      have hwb_le_bd : wb + 64 ≤ msrWordBound mm a n wb := msrWordBound_ge_wb_add mm a n wb
      let x0 : Data (r + 64) := Data.init (encodeMSRInput inst)
      have hm1 : x0.mem 1 = a := rfl
      have hm2 : x0.mem 2 = n := rfl
      let l1 := x0.set (mReg r 19) 1
      let l2 := l1.set (mReg r 0) a
      let l3 := l2.set (mReg r 19) 2
      let l4 := l3.set (mReg r 1) n
      let l5 := l4.set (mReg r 2) baseG
      let l6 := l5.set (mReg r 19) (n * n)
      let l7 := l6.set (mReg r 3) baseS
      let l8 := l7.set (mReg r 18) outHdr
      let l9 := l8.set (mReg r 19) (a * n)
      let l10 := l9.write outHdr (a * n)
      let l11 := l10.set (mReg r 5) 1
      let l12 := l11.set (mReg r 4) baseR
      let l13 := l12.set (mReg r 5) wb
      have el1 : ExecWithin (B := .standard) w (.op (.const (mReg r 19) 1)) x0 l1 1 :=
        execConst (hfit.of_le (by omega))
      have el2 : ExecWithin (B := .standard) w (.op (.load (mReg r 0) (mReg r 19))) l1 l2 1 :=
        execLoad (addr := 1) (by simp [l1]) (by simpa [l1] using hm1)
      have el3 : ExecWithin (B := .standard) w (.op (.const (mReg r 19) 2)) l2 l3 1 :=
        execConst (hfit.of_le (by omega))
      have el4 : ExecWithin (B := .standard) w (.op (.load (mReg r 1) (mReg r 19))) l3 l4 1 :=
        execLoad (addr := 2) (by simp [l3]) (by simpa [l3, l2, l1] using hm2)
      have el5 : ExecWithin (B := .standard) w (.op (.const (mReg r 2) 3)) l4 l5 1 :=
        execConst (hfit.of_le (by omega))
      have el6 : ExecWithin (B := .standard) w
          (.op (.bin .mul (mReg r 19) (mReg r 1) (mReg r 1))) l5 l6 1 :=
        execBin (by simp [BinOp.eval, l5, l4, mReg_eq_iff]) (hfit.of_le (by omega))
      have el7 : ExecWithin (B := .standard) w
          (.op (.bin .add (mReg r 3) (mReg r 2) (mReg r 19))) l6 l7 1 :=
        execBin (by simp [BinOp.eval, l6, l5, mReg_eq_iff, baseG, baseS]) (hfit.of_le (by omega))
      have el8 : ExecWithin (B := .standard) w
          (.op (.bin .add (mReg r 18) (mReg r 3) (mReg r 0))) l7 l8 1 :=
        execBin (by simp [BinOp.eval, l7, l6, l5, l4, l3, l2, mReg_eq_iff, outHdr])
          (hfit.of_le (by omega))
      have el9 : ExecWithin (B := .standard) w
          (.op (.bin .mul (mReg r 19) (mReg r 0) (mReg r 1))) l8 l9 1 :=
        execBin (by simp [BinOp.eval, l8, l7, l6, l5, l4, l3, l2, mReg_eq_iff])
          (hfit.of_le (by omega))
      have el10 : ExecWithin (B := .standard) w (.op (.store (mReg r 18) (mReg r 19))) l9 l10 1 :=
        execStore (by simp [l9, l8, mReg_eq_iff]) (by simp [l9])
      have el11 : ExecWithin (B := .standard) w (.op (.const (mReg r 5) 1)) l10 l11 1 :=
        execConst (hfit.of_le (by omega))
      have el12 : ExecWithin (B := .standard) w
          (.op (.bin .add (mReg r 4) (mReg r 18) (mReg r 5))) l11 l12 1 :=
        execBin (by simp [BinOp.eval, l11, l10, l9, l8, mReg_eq_iff, baseR])
          (hfit.of_le (by omega))
      have el13 : ExecWithin (B := .standard) w
          (.op (.bin .add (mReg r 5) (mReg r 4) (mReg r 19))) l12 l13 1 :=
        execBin (by simp [BinOp.eval, l12, l11, l10, l9, mReg_eq_iff, wb])
          (hfit.of_le (by omega))
      have hel : ExecWithin w (msrEntryLoad r) x0 l13 13 :=
        (el1.seq (el2.seq (el3.seq (el4.seq (el5.seq (el6.seq (el7.seq (el8.seq (el9.seq
          (el10.seq (el11.seq (el12.seq el13)))))))))))).mono (by omega)
      have hl13_G : BoolMatAt (Matrix.of fun u v ↦ decide (inst.digraph.Adj u v)) baseG l13.mem :=
        fun u v ↦ by
          have hin : u.val * n + v.val < n * n := fin_addr_lt u v
          have hne : baseG + u.val * n + v.val ≠ outHdr := by omega
          rw [show l13.mem (baseG + u.val * n + v.val) =
              x0.mem (baseG + u.val * n + v.val) by
            simp [l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1,
              Function.update_of_ne hne]]
          have hadr : baseG + u.val * n + v.val = (u.val * n + v.val + 2) + 1 := by
            dsimp only [baseG]; omega
          rw [hadr, Data.init_mem_succ, List.getD_eq_getElem?_getD]
          simp only [encodeMSRInput_eq_cons, List.getElem?_cons_succ]
          rw [List.getElem?_append_left (by rw [length_flatBoolMat]; omega),
            List.getElem?_eq_getElem (by rw [length_flatBoolMat]; omega)]
          have hget := getElem_flatBoolMat inst.adjMat u v
          rw [hget]
          change (if inst.adjMat u v = true then 1 else 0) =
            if decide (inst.adjMat u v = true) then 1 else 0
          cases inst.adjMat u v <;> rfl
      have hl13_S : ∀ i : Fin a, l13.mem (baseS + i.val) = (inst.S i).val := fun i ↦ by
        have hi := i.isLt
        have hne : baseS + i.val ≠ outHdr := by omega
        rw [show l13.mem (baseS + i.val) = x0.mem (baseS + i.val) by
          simp [l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1, Function.update_of_ne hne]]
        have hadr : baseS + i.val = (n * n + i.val + 2) + 1 := by omega
        rw [hadr, Data.init_mem_succ, List.getD_eq_getElem?_getD]
        simp only [encodeMSRInput_eq_cons, List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by rw [length_flatBoolMat]; omega), length_flatBoolMat,
          Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem (by simp only [List.length_map, List.length_finRange]; exact hi)]
        simp
      obtain ⟨y, hy_ex, hy_R, hy_18, hy_lo⟩ := msrCode_spec mm hσ0 hσ1 inst.ha inst.hn inst.ha_le
        inst.digraph inst.S (baseG := baseG) (baseS := baseS) (baseR := baseR) (wb := wb)
        (by omega) (by omega) (by omega) hfit (x := l13)
        (by simp [l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, mReg_eq_iff]; rfl)
        (by simp [l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, mReg_eq_iff]; rfl)
        (by simp [l13, l12, l11, l10, l9, l8, l7, l6, l5, mReg_eq_iff])
        (by simp [l13, l12, l11, l10, l9, l8, l7, mReg_eq_iff])
        (by simp [l13, l12, mReg_eq_iff]) (by simp [l13]) hl13_G hl13_S
      have hy_outHdr : y.regs (mReg r 18) = outHdr := by
        rw [hy_18]; simp [l13, l12, l11, l10, l9, l8, mReg_eq_iff]
      refine ⟨y, (hel.seq hy_ex).mono (by omega), ?_, ?_⟩
      · rw [hy_outHdr, outputList_eq_iff, encodeMSROutput_eq_flatBoolMat, length_flatBoolMat]
        refine ⟨?_, fun idx ↦ ?_⟩
        · rw [hy_lo outHdr (by omega) (by omega)]
          simp [l13, l12, l11, l10]; rfl
        · have hidx_lt : idx.val < a * n := by
            rw [← length_flatBoolMat inst.reachMatrix]; exact idx.isLt
          let i : Fin a :=
            ⟨idx.val / n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n a]; exact hidx_lt)⟩
          let v : Fin n := ⟨idx.val % n, Nat.mod_lt idx.val inst.hn⟩
          have hdiv : i.val * n + v.val = idx.val := by
            dsimp only [i, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val n
          have hadr : outHdr + 1 + idx.val = baseR + i.val * n + v.val := by omega
          change y.mem (outHdr + 1 + idx.val) = _
          rw [hadr, hy_R i v]
          have hget : (flatBoolMat inst.reachMatrix)[i.val * n + v.val]'(by
              rw [length_flatBoolMat]; exact fin_addr_lt i v) =
              if decide (Reachable inst.digraph (inst.S i) v) = true then 1 else 0 := by
            simpa [MSRInstance.reachMatrix_apply] using
              getElem_flatBoolMat inst.reachMatrix i v
          have hidx_eq : (flatBoolMat inst.reachMatrix)[idx.val]'idx.isLt =
              (flatBoolMat inst.reachMatrix)[i.val * n + v.val]'(by
                rw [length_flatBoolMat]; exact fin_addr_lt i v) := by
            have h1 := List.getElem?_eq_getElem (l := flatBoolMat inst.reachMatrix)
              (i := idx.val) idx.isLt
            have h2 := List.getElem?_eq_getElem (l := flatBoolMat inst.reachMatrix)
              (i := i.val * n + v.val) (by rw [length_flatBoolMat]; exact fin_addr_lt i v)
            have h3 : (flatBoolMat inst.reachMatrix)[idx.val]? =
                (flatBoolMat inst.reachMatrix)[i.val * n + v.val]? := by
              rw [hdiv]
            rw [h1, h2] at h3; exact Option.some.inj h3
          change boolMatrixToNat (Matrix.of fun i v ↦ decide (Reachable inst.digraph (inst.S i) v))
            i v = (flatBoolMat inst.reachMatrix)[idx.val]'idx.isLt
          rw [hidx_eq, hget]
          simp [boolMatrixToNat_apply]
      · rw [hy_outHdr, encodeMSROutput_eq_flatBoolMat, length_flatBoolMat]
        exact hfit.of_le (by omega)
  · -- InputAdmissible
    intro inst
    refine ⟨logWidth k inst.n, le_rfl, ?_⟩
    have hfit := fits_of_logWidth (C := CW) (d := dW) inst.hn le_rfl le_rfl
    have hn1 : 1 ≤ inst.n := inst.hn
    have han : inst.a ≤ inst.n := by
      have h1 : (inst.n : ℝ) ^ σ ≤ (inst.n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hσ1
      rw [Real.rpow_one] at h1
      exact le_trans inst.ha_le (Nat.ceil_le.mpr h1)
    have h1d : 1 ≤ inst.n ^ dW := one_le_pow₀ hn1
    have hn_d : inst.n ≤ inst.n ^ dW := by
      calc inst.n = inst.n ^ 1 := (pow_one _).symm
        _ ≤ inst.n ^ dW := Nat.pow_le_pow_right hn1 (le_trans (by omega) (le_max_left 4 _))
    have hn2_d : inst.n * inst.n ≤ inst.n ^ dW := by
      rw [← sq]; exact Nat.pow_le_pow_right hn1 (le_trans (by omega) (le_max_left 4 _))
    have hcw_ge : 120 * inst.n ^ dW ≤ CW * inst.n ^ dW :=
      Nat.mul_le_mul_right _ (by dsimp only [CW]; exact Nat.le_add_left 120 _)
    refine ⟨hfit.of_le ?_, fun v hv ↦ hfit.of_le ?_⟩
    · simp only [encodeMSRInput_eq_cons, List.length_cons, List.length_append, length_flatBoolMat,
        List.length_map, List.length_finRange]
      omega
    · simp only [encodeMSRInput_eq_cons, List.mem_cons, List.mem_append, List.mem_map] at hv
      rcases hv with rfl | rfl | hmat | ⟨u, _, rfl⟩
      · omega
      · omega
      · have := mem_flatBoolMat_le_one inst.adjMat hmat; omega
      · have := (inst.S u).isLt; omega

end Papers.arxiv_2606_25612
