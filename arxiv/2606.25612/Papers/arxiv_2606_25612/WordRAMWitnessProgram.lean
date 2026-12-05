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

public import Papers.arxiv_2606_25612.WordRAMWitness
public import Papers.arxiv_2606_25612.RuntimeRecurrence
public import CslibFrontier.Computability.WordRAM.ListOutput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standalone Deterministic Word-RAM Witness Program and Theorem 1.2

This module wraps `detWitnessCode mm` from `WordRAMWitness.lean` into a standalone flat
deterministic, width-blind Word-RAM program (`detWitnessProgram mm : Program .standard (r + 64)`)
using `Cslib.WordRAM.Code.computesListInTime_program` and proves **Theorem 1.2**
(`thm:witness-det`, `main.tex:385-387`) unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2606_25612.WitnessInstance`: rectangular Boolean matrix multiplication witness
  instance with `1 ≤ a ≤ ⌈n^σ⌉`, `1 ≤ n`, and binary matrices `A : a × n`, `B : n × n`.
* `Papers.arxiv_2606_25612.flatBoolMat`, `Papers.arxiv_2606_25612.encodeWitnessInput`,
  `Papers.arxiv_2606_25612.encodeWitnessOutput`: flat row-major list encodings.
* `Papers.arxiv_2606_25612.detWitnessEntryCode`, `Papers.arxiv_2606_25612.detWitnessProgram`:
  standalone Word-RAM program implementing `detWitnessMul`.

## Main results

* `Papers.arxiv_2606_25612.fits_of_logWidth`: logarithmic word-width sufficiency for polynomial
  bounds `C * n ^ d + 1`.
* `Papers.arxiv_2606_25612.thm_witness_det` (**Theorem 1.2**, `main.tex:385-387`): for every
  `0 ≤ σ ≤ 1` and `ε > 0`, a fixed deterministic, width-blind Word-RAM program computes a valid
  witness matrix for every `a × n` (`1 ≤ a ≤ ⌈n^σ⌉`) by `n × n` Boolean product in
  `O(n^(rectMatMulExponent σ + ε))` Word-RAM instructions at every fitting `O(log n)` word width.
-/

public section

namespace Papers.arxiv_2606_25612

open Cslib.WordRAM

/-- An instance of rectangular Boolean matrix multiplication witness finding for exponent `σ`:
dimensions `1 ≤ a ≤ ⌈n^σ⌉`, `1 ≤ n`, and binary matrices `A : a × n`, `B : n × n`. -/
structure WitnessInstance (σ : ℝ) where
  /-- Row dimension of `A` (satisfying `1 ≤ a ≤ ⌈n^σ⌉`). -/
  a : ℕ
  /-- Inner and column dimension of `A` and `B`. -/
  n : ℕ
  ha : 1 ≤ a
  hn : 1 ≤ n
  ha_le : a ≤ Nat.ceil ((n : ℝ) ^ σ)
  /-- Left `a × n` binary input matrix. -/
  A : Matrix (Fin a) (Fin n) Bool
  /-- Right `n × n` binary input matrix. -/
  B : Matrix (Fin n) (Fin n) Bool

/-- Row-major `0/1` encoding of a Boolean matrix. -/
@[expose] def flatBoolMat {a n : ℕ} (M : Matrix (Fin a) (Fin n) Bool) : List ℕ :=
  (List.finRange a).flatMap fun i ↦ (List.finRange n).map fun j ↦ if M i j then 1 else 0

/-- Flat input encoding `[a, n] ++ flatBoolMat A ++ flatBoolMat B` for a `WitnessInstance`. -/
@[expose] def encodeWitnessInput {σ : ℝ} (inst : WitnessInstance σ) : List ℕ :=
  inst.a :: inst.n :: (flatBoolMat inst.A ++ flatBoolMat inst.B)

/-- Row-major encoding of a witness matrix (`none ↦ n`, `some k ↦ k.val`). -/
@[expose] def encodeWitnessOutput {a n : ℕ} (W : Matrix (Fin a) (Fin n) (Option (Fin n))) :
    List ℕ :=
  (List.finRange a).flatMap fun i ↦
    (List.finRange n).map fun j ↦ match W i j with | none => n | some k => k.val

/-- Length of `flatBoolMat M` is `a * n`. -/
theorem length_flatBoolMat {a n : ℕ} (M : Matrix (Fin a) (Fin n) Bool) :
    (flatBoolMat M).length = a * n := by
  simp [flatBoolMat, List.length_flatMap]

/-- Every element of `flatBoolMat M` is at most `1`. -/
theorem mem_flatBoolMat_le_one {a n : ℕ} (M : Matrix (Fin a) (Fin n) Bool) {x : ℕ}
    (hx : x ∈ flatBoolMat M) : x ≤ 1 := by
  simp only [flatBoolMat, List.mem_flatMap, List.mem_map] at hx
  rcases hx with ⟨_, _, _, _, rfl⟩
  split_ifs <;> omega

/-- Entry `(i, j)` of `flatBoolMat M` lies at index `i * n + j`. -/
theorem getElem_flatBoolMat {a n : ℕ} (M : Matrix (Fin a) (Fin n) Bool)
    (i : Fin a) (j : Fin n) :
    (flatBoolMat M)[i.val * n + j.val]'(by
      rw [length_flatBoolMat]; have := (fin_mat_addr_in (base := 0) i j).2; omega) =
      if M i j then 1 else 0 := by
  have hsplit : List.finRange a =
      (List.finRange a).take i.val ++ i :: (List.finRange a).drop (i.val + 1) := by
    conv_lhs => rw [← List.take_append_drop i.val (List.finRange a)]
    rw [List.drop_eq_getElem_cons (by simp)]; simp
  have hlen : (((List.finRange a).take i.val).flatMap fun r' ↦
      (List.finRange n).map fun c' ↦ if M r' c' then 1 else 0).length = i.val * n := by
    simp [List.length_flatMap]
  have hget : (flatBoolMat M)[i.val * n + j.val]? = some (if M i j then 1 else 0) := by
    unfold flatBoolMat
    rw [hsplit, List.flatMap_append, List.flatMap_cons,
      List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [j.isLt])]
    simp [j.isLt]
  exact Option.some.inj (by rw [← List.getElem?_eq_getElem, hget])

/-- Length of `encodeWitnessOutput W` is `a * n`. -/
theorem length_encodeWitnessOutput {a n : ℕ}
    (W : Matrix (Fin a) (Fin n) (Option (Fin n))) :
    (encodeWitnessOutput W).length = a * n := by
  simp [encodeWitnessOutput, List.length_flatMap]

/-- Entry `(i, j)` of `encodeWitnessOutput W` lies at index `i * n + j`. -/
theorem getElem_encodeWitnessOutput {a n : ℕ}
    (W : Matrix (Fin a) (Fin n) (Option (Fin n))) (i : Fin a) (j : Fin n) :
    (encodeWitnessOutput W)[i.val * n + j.val]'(by
      rw [length_encodeWitnessOutput]; have := (fin_mat_addr_in (base := 0) i j).2; omega) =
      match W i j with | none => n | some k => k.val := by
  have hsplit : List.finRange a =
      (List.finRange a).take i.val ++ i :: (List.finRange a).drop (i.val + 1) := by
    conv_lhs => rw [← List.take_append_drop i.val (List.finRange a)]
    rw [List.drop_eq_getElem_cons (by simp)]; simp
  have hlen : (((List.finRange a).take i.val).flatMap fun r' ↦
      (List.finRange n).map fun c' ↦ match W r' c' with | none => n | some k => k.val).length =
      i.val * n := by
    simp [List.length_flatMap]
  have hget : (encodeWitnessOutput W)[i.val * n + j.val]? =
      some (match W i j with | none => n | some k => k.val) := by
    unfold encodeWitnessOutput
    rw [hsplit, List.flatMap_append, List.flatMap_cons,
      List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [j.isLt])]
    simp [j.isLt]
  exact Option.some.inj (by rw [← List.getElem?_eq_getElem, hget])

private def detWitnessEntryLoad (r : ℕ) : Code .standard (r + 64) :=
  let rA := wReg r 0; let rN := wReg r 1; let rBA := wReg r 2; let rBB := wReg r 3
  let rBW := wReg r 4; let rScr := wReg r 5; let rCh := wReg r 6
  let rOut := wReg r 40; let rTmp := wReg r 41
  ram[
    rTmp ← #1;
    rA ← *rTmp;
    rTmp ← #2;
    rN ← *rTmp;
    rBA ← #3;
    rTmp ← rA * rN;
    rBB ← rBA + rTmp;
    rOut ← rN * rN;
    rOut ← rBB + rOut;
    *rOut ← rTmp;
    rCh ← #1;
    rBW ← rOut + rCh;
    rScr ← rBW + rTmp;
    rCh ← rA
  ]

/-- End-to-end structured deterministic witness-matrix code reading `encodeWitnessInput` from
`Data.init` and writing length-prefixed `encodeWitnessOutput (detWitnessMul A B)` at `wReg r 40`. -/
def detWitnessEntryCode {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r) :
    Code .standard (r + 64) :=
  .seq (detWitnessEntryLoad r) (detWitnessCode mm)

/-- Standalone flat deterministic Word-RAM program implementing `detWitnessMul` via
`Cslib.WordRAM.Code.program`. -/
def detWitnessProgram {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r) :
    Program .standard (r + 64) :=
  (detWitnessEntryCode mm).program (wReg r 40)

/-- `detWitnessEntryCode` is deterministic (`IsRandFree`). -/
theorem isRandFree_detWitnessEntryCode {σ : ℝ} {T : ℕ → ℕ} {r : ℕ}
    (mm : RectMatMulSubroutine σ T r) : (detWitnessEntryCode mm).IsRandFree := by
  simp only [detWitnessEntryCode, detWitnessEntryLoad, Code.IsRandFree, true_and, and_true]
  exact isRandFree_detWitnessCode mm

/-- `detWitnessEntryCode` is width-blind (`¬ ReadsWidth`). -/
theorem not_readsWidth_detWitnessEntryCode {σ : ℝ} {T : ℕ → ℕ} {r : ℕ}
    (mm : RectMatMulSubroutine σ T r) : ¬ (detWitnessEntryCode mm).ReadsWidth := by
  have h := not_readsWidth_detWitnessCode mm
  simp [detWitnessEntryCode, detWitnessEntryLoad, Code.ReadsWidth, Op.ReadsWidth, Op.bin, h]

/-- Any logarithmic word width `w ≥ logWidth k n` with `k ≥ d + Nat.log 2 (C + 1) + 2` fits
every address/value up to `C * n ^ d + 1` for all `n ≥ 1`. -/
theorem fits_of_logWidth {k n C d w : ℕ} (hn : 1 ≤ n)
    (hk : d + Nat.log 2 (C + 1) + 2 ≤ k) (hw : logWidth k n ≤ w) :
    Fits w (C * n ^ d + 1) := by
  have hlog : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have h2ge : 2 ≤ 2 ^ (Nat.log 2 n + 1) := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (Nat.log 2 n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hC : C + 1 < 2 ^ (Nat.log 2 (C + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) (C + 1)
  have hmul : C * n ^ d + 1 < 2 ^ (logWidth k n) := by
    have hpow_d : n ^ d ≤ (2 ^ (Nat.log 2 n + 1)) ^ d := Nat.pow_le_pow_left (le_of_lt hlog) d
    have hpow_c : C + 1 ≤ (2 ^ (Nat.log 2 n + 1)) ^ (Nat.log 2 (C + 1) + 1) := by
      calc C + 1 ≤ 2 ^ (Nat.log 2 (C + 1) + 1) := le_of_lt hC
        _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ (Nat.log 2 (C + 1) + 1) := Nat.pow_le_pow_left h2ge _
    have hpow_1 : 2 ≤ (2 ^ (Nat.log 2 n + 1)) ^ 1 := by simpa using h2ge
    have hcomb : (C + 1) * n ^ d * 2 ≤
        (2 ^ (Nat.log 2 n + 1)) ^ (d + Nat.log 2 (C + 1) + 2) := by
      have hexp : (2 ^ (Nat.log 2 n + 1)) ^ (d + Nat.log 2 (C + 1) + 2) =
          (2 ^ (Nat.log 2 n + 1)) ^ (Nat.log 2 (C + 1) + 1) *
            (2 ^ (Nat.log 2 n + 1)) ^ d * (2 ^ (Nat.log 2 n + 1)) ^ 1 := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hexp]
      exact Nat.mul_le_mul (Nat.mul_le_mul hpow_c hpow_d) hpow_1
    have hle_k : (2 ^ (Nat.log 2 n + 1)) ^ (d + Nat.log 2 (C + 1) + 2) ≤
        2 ^ (logWidth k n) := by
      unfold logWidth
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_right (by omega) hk
    have hnd1 : 1 ≤ n ^ d := one_le_pow₀ hn
    have hlt_left : C * n ^ d + 1 < (C + 1) * n ^ d * 2 := by
      have : (C + 1) * n ^ d * 2 = 2 * (C * n ^ d) + 2 * n ^ d := by ring
      omega
    omega
  exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by omega) hw)

/-- **Theorem 1.2** (`thm:witness-det`, `main.tex:385-387`): For every `0 ≤ σ ≤ 1` and `ε > 0`,
there exists a fixed deterministic, width-blind Word-RAM program `prog : Program .standard r`
(operating on standard `O(log n)`-bit words) that computes a valid witness matrix for every
`a × n` (`1 ≤ a ≤ ⌈n^σ⌉`) by `n × n` Boolean matrix product in `O(n^(rectMatMulExponent σ + ε))`
Word-RAM instructions. -/
theorem thm_witness_det {σ ε : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hε : 0 < ε) :
    ∃ (r : ℕ) (prog : Program .standard r) (k : ℕ) (C : ℝ),
      0 < k ∧ 0 < C ∧
      prog.IsRandFree ∧ ¬ prog.ReadsWidth ∧
      prog.ComputesListInTime (fun _ (inst : WitnessInstance σ) ↦ encodeWitnessInput inst)
        (fun inst _ ↦ Nat.floor (C * (inst.n : ℝ) ^ (rectMatMulExponent σ + ε)))
        (fun inst w ↦ logWidth k inst.n ≤ w)
        (fun inst ↦ encodeWitnessOutput (detWitnessMul inst.A inst.B)) ∧
      InputAdmissible (fun _ (inst : WitnessInstance σ) ↦ encodeWitnessInput inst)
        (fun inst w ↦ logWidth k inst.n ≤ w) ∧
      (∀ inst : WitnessInstance σ,
        IsWitnessMatrix inst.A inst.B (detWitnessMul inst.A inst.B)) := by
  obtain ⟨τ, r, T, mm, c, hτ2, hτ_lt, hc, hT_bd, hS_bd⟩ :=
    exists_subroutine_of_rectMatMulExponent_add hσ0 hε
  have hδ : 0 < rectMatMulExponent σ + ε - τ := by linarith
  obtain ⟨Clog, hClog_pos, hlog_bd⟩ := exists_polylog_le_const_mul_rpow 16 hδ
  let C : ℝ := (2 ^ 56 : ℝ) * c * Clog + 20
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  -- Choose logarithmic word-width multiplier k covering witnessWordBound and InputFits
  let dW : ℕ := max 12 (Nat.ceil τ + 1)
  let cNat : ℕ := Nat.ceil c + 1
  let CW : ℕ := 2 ^ 43 + 4 * cNat + 100
  let k : ℕ := dW + Nat.log 2 (CW + 1) + 2
  have hk_pos : 0 < k := by dsimp only [k]; omega
  refine ⟨r + 64, detWitnessProgram mm, k, C, hk_pos, hC_pos,
    Code.isRandFree_program.mpr (isRandFree_detWitnessEntryCode mm),
    Code.not_readsWidth_program (not_readsWidth_detWitnessEntryCode mm) _, ?_, ?_,
    fun inst ↦ detWitnessMul_isWitnessMatrix inst.A inst.B⟩
  · -- Prove Program.ComputesListInTime via Code.computesListInTime_program
    have hwb_le : ∀ inst : WitnessInstance σ,
        let a := inst.a; let n := inst.n
        let baseA := 3; let baseB := 3 + a * n
        let outHdr := baseB + n * n; let baseW := outHdr + 1; let baseScr := baseW + a * n
        witnessWordBound mm a n baseA baseB baseW baseScr ≤ CW * n ^ dW + 1 := by
      intro inst a n baseA baseB outHdr baseW baseScr
      have ha1 : 1 ≤ a := inst.ha
      have hn1 : 1 ≤ n := inst.hn
      have han : a ≤ n := by
        have h1 : (n : ℝ) ^ σ ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hσ1
        rw [Real.rpow_one] at h1
        have h2 : Nat.ceil ((n : ℝ) ^ σ) ≤ n := Nat.ceil_le.mpr h1
        exact le_trans inst.ha_le h2
      have hK_le_n : Nat.log 2 n + 1 ≤ 2 * n := by
        have : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
        omega
      have hK4_le : (Nat.log 2 n + 1) ^ 4 ≤ 16 * n ^ 4 := by
        calc (Nat.log 2 n + 1) ^ 4 ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left hK_le_n 4
          _ = 16 * n ^ 4 := by ring
      have hK1 : 1 ≤ Nat.log 2 n + 1 := by omega
      have hK4_pos : 0 < (Nat.log 2 n + 1) ^ 4 := one_le_pow₀ hK1
      have hp_le : findPrime (2048 * (Nat.log 2 n + 1) ^ 4) ≤ 4096 * (Nat.log 2 n + 1) ^ 4 := by
        have := (findPrime_spec (by omega : 2048 * (Nat.log 2 n + 1) ^ 4 ≠ 0)).2.2; omega
      have hq_le : findPrime (49152 * (Nat.log 2 n + 1) ^ 4) ≤ 98304 * (Nat.log 2 n + 1) ^ 4 := by
        have := (findPrime_spec (by omega : 49152 * (Nat.log 2 n + 1) ^ 4 ≠ 0)).2.2; omega
      have hS_le : mm.scratch n ≤ cNat * n ^ dW := by
        have h1 : (mm.scratch n : ℝ) ≤ c * (n : ℝ) ^ τ := hS_bd n hn1
        have h2 : c ≤ (cNat : ℝ) := by
          have := Nat.le_ceil c; dsimp only [cNat]; push_cast; linarith
        have h3 : (n : ℝ) ^ τ ≤ (n : ℝ) ^ (dW : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
          have : τ ≤ (Nat.ceil τ : ℝ) := Nat.le_ceil τ
          have hd : Nat.ceil τ ≤ dW := le_trans (Nat.le_succ _) (le_max_right _ _)
          have hdR : (Nat.ceil τ : ℝ) ≤ (dW : ℝ) := by exact_mod_cast hd
          linarith
        have h4 : (mm.scratch n : ℝ) ≤ (cNat : ℝ) * (n : ℝ) ^ dW := by
          calc (mm.scratch n : ℝ) ≤ c * (n : ℝ) ^ τ := h1
            _ ≤ (cNat : ℝ) * (n : ℝ) ^ (dW : ℝ) :=
                mul_le_mul h2 h3 (by positivity) (by positivity)
            _ = (cNat : ℝ) * (n : ℝ) ^ dW := by rw [Real.rpow_natCast]
        exact_mod_cast h4
      have hpow_mono : ∀ m ≤ 12, n ^ m ≤ n ^ dW := fun m hm ↦
        Nat.pow_le_pow_right hn1 (le_trans hm (le_max_left 12 _))
      have h1d : 1 ≤ n ^ dW := one_le_pow₀ hn1
      have hn_d : n ≤ n ^ dW := by simpa using hpow_mono 1 (by omega)
      have hn2_d : n * n ≤ n ^ dW := by rw [← sq]; exact hpow_mono 2 (by omega)
      have hn3_d : n ^ 3 ≤ n ^ dW := hpow_mono 3 (by omega)
      have hn4_d : n ^ 4 ≤ n ^ dW := hpow_mono 4 (by omega)
      have hn8_d : n ^ 8 ≤ n ^ dW := hpow_mono 8 (by omega)
      have han_d : a * n ≤ n ^ dW := le_trans (Nat.mul_le_mul_right n han) hn2_d
      have hKn_d : (Nat.log 2 n + 1) * n ≤ 2 * n ^ dW := by
        calc (Nat.log 2 n + 1) * n ≤ (2 * n) * n := Nat.mul_le_mul_right n hK_le_n
          _ = 2 * (n * n) := by ring
          _ ≤ 2 * n ^ dW := Nat.mul_le_mul_left 2 hn2_d
      have h8Kn_d : 8 * (Nat.log 2 n + 1) * n ≤ 16 * n ^ dW := by
        calc 8 * (Nat.log 2 n + 1) * n = 8 * ((Nat.log 2 n + 1) * n) := by ring
          _ ≤ 8 * (2 * n ^ dW) := Nat.mul_le_mul_left 8 hKn_d
          _ = 16 * n ^ dW := by ring
      have hpp32 : findPrime (2048 * (Nat.log 2 n + 1) ^ 4) *
          findPrime (2048 * (Nat.log 2 n + 1) ^ 4) ≤ 2 ^ 32 * n ^ dW := by
        have hp' : findPrime (2048 * (Nat.log 2 n + 1) ^ 4) ≤ 2 ^ 16 * n ^ 4 := by
          have h1 := Nat.mul_le_mul_left 4096 hK4_le
          have h2 : 4096 * (16 * n ^ 4) = 2 ^ 16 * n ^ 4 := by ring
          omega
        calc _ ≤ (2 ^ 16 * n ^ 4) * (2 ^ 16 * n ^ 4) := Nat.mul_le_mul hp' hp'
          _ = 2 ^ 32 * n ^ 8 := by ring
          _ ≤ 2 ^ 32 * n ^ dW := Nat.mul_le_mul_left _ hn8_d
      have hqq42 : findPrime (49152 * (Nat.log 2 n + 1) ^ 4) *
          findPrime (49152 * (Nat.log 2 n + 1) ^ 4) ≤ 2 ^ 42 * n ^ dW := by
        have hq' : findPrime (49152 * (Nat.log 2 n + 1) ^ 4) ≤ 2 ^ 21 * n ^ 4 := by
          have : 98304 * 16 ≤ 2 ^ 21 := by norm_num
          have h1 := Nat.mul_le_mul_left 98304 hK4_le
          have h2 : 98304 * (16 * n ^ 4) = (98304 * 16) * n ^ 4 := by ring
          have h3 := Nat.mul_le_mul_right (n ^ 4) this
          omega
        calc _ ≤ (2 ^ 21 * n ^ 4) * (2 ^ 21 * n ^ 4) := Nat.mul_le_mul hq' hq'
          _ = 2 ^ 42 * n ^ 8 := by ring
          _ ≤ 2 ^ 42 * n ^ dW := Nat.mul_le_mul_left _ hn8_d
      have hmax_le : max (max (baseA + a * n) (baseB + n * n))
          (max (baseW + a * n) (baseScr + witnessScratch mm a n)) ≤
          16 * n ^ dW + cNat * n ^ dW := by
        rw [witnessScratch_eq_add]
        dsimp only [baseA, baseB, outHdr, baseW, baseScr]
        omega
      have h100k : 100000 * (Nat.log 2 n + 1) ^ 4 ≤ 1600000 * n ^ dW := by
        calc 100000 * (Nat.log 2 n + 1) ^ 4 ≤ 100000 * (16 * n ^ 4) :=
              Nat.mul_le_mul_left _ hK4_le
          _ = 1600000 * n ^ 4 := by ring
          _ ≤ 1600000 * n ^ dW := Nat.mul_le_mul_left _ hn4_d
      have hrest : max (max (baseA + a * n) (baseB + n * n))
          (max (baseW + a * n) (baseScr + witnessScratch mm a n)) +
          n ^ 3 + 8 * (Nat.log 2 n + 1) * n + 4 * (a * n) + 10 * n + 10 * a +
          100000 * (Nat.log 2 n + 1) ^ 4 + 100 ≤ (1600157 + cNat) * n ^ dW := by
        have hsum : (1600157 + cNat) * n ^ dW = 1600157 * n ^ dW + cNat * n ^ dW := by ring
        omega
      rw [witnessWordBound_eq_sum]
      calc max (max (baseA + a * n) (baseB + n * n))
            (max (baseW + a * n) (baseScr + witnessScratch mm a n)) +
            n ^ 3 +
            findPrime (2048 * (Nat.log 2 n + 1) ^ 4) * findPrime (2048 * (Nat.log 2 n + 1) ^ 4) +
            findPrime (49152 * (Nat.log 2 n + 1) ^ 4) * findPrime (49152 * (Nat.log 2 n + 1) ^ 4) +
            8 * (Nat.log 2 n + 1) * n + 4 * (a * n) + 10 * n + 10 * a +
            100000 * (Nat.log 2 n + 1) ^ 4 + 100
          = (max (max (baseA + a * n) (baseB + n * n))
              (max (baseW + a * n) (baseScr + witnessScratch mm a n)) +
              n ^ 3 + 8 * (Nat.log 2 n + 1) * n + 4 * (a * n) + 10 * n + 10 * a +
              100000 * (Nat.log 2 n + 1) ^ 4 + 100) +
            findPrime (2048 * (Nat.log 2 n + 1) ^ 4) * findPrime (2048 * (Nat.log 2 n + 1) ^ 4) +
            findPrime (49152 * (Nat.log 2 n + 1) ^ 4) *
              findPrime (49152 * (Nat.log 2 n + 1) ^ 4) := by ring
        _ ≤ (1600157 + cNat) * n ^ dW + 2 ^ 32 * n ^ dW + 2 ^ 42 * n ^ dW :=
            Nat.add_le_add (Nat.add_le_add hrest hpp32) hqq42
        _ = (1600157 + 2 ^ 32 + 2 ^ 42 + cNat) * n ^ dW := by ring
        _ ≤ CW * n ^ dW := by
            have hconst : 1600157 + 2 ^ 32 + 2 ^ 42 ≤ 2 ^ 43 + 100 := by norm_num
            have hcw_le : 1600157 + 2 ^ 32 + 2 ^ 42 + cNat ≤ CW := by
              dsimp only [CW]
              exact le_trans (Nat.add_le_add_right hconst cNat)
                (by have : 2 ^ 43 + 100 + cNat = 2 ^ 43 + cNat + 100 := by ring
                    have : 2 ^ 43 + cNat + 100 ≤ 2 ^ 43 + 4 * cNat + 100 :=
                      Nat.add_le_add_right (Nat.add_le_add_left (by omega) _) _
                    omega)
            exact Nat.mul_le_mul_right _ hcw_le
        _ ≤ CW * n ^ dW + 1 := Nat.le_succ _
    have htime : ∀ (inst : WitnessInstance σ),
        detWitnessTime T inst.a inst.n inst.a + 14 + 1 ≤
          Nat.floor (C * (inst.n : ℝ) ^ (rectMatMulExponent σ + ε)) := by
      intro inst
      have ha1 : 1 ≤ inst.a := inst.ha
      have hn1 : 1 ≤ inst.n := inst.hn
      have han : inst.a ≤ inst.n := by
        have h1 : (inst.n : ℝ) ^ σ ≤ (inst.n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hσ1
        rw [Real.rpow_one] at h1
        exact le_trans inst.ha_le (Nat.ceil_le.mpr h1)
      have hch1 : (inst.a + inst.a - 1) / inst.a = 1 := by
        have h1 : inst.a + inst.a - 1 = inst.a + (inst.a - 1) := by omega
        rw [h1, Nat.add_div_left _ ha1, Nat.div_eq_of_lt (by omega)]
      have hdt := detWitnessTime_le_polylog ha1 han hn1 ha1 (sq_le_time_of_rectMatMul mm hn1)
      rw [hch1, mul_one] at hdt
      have hdtR : (detWitnessTime T inst.a inst.n inst.a : ℝ) ≤
          (2 ^ 56 : ℝ) * (T inst.n : ℝ) * ((Nat.log 2 inst.n + 1 : ℕ) : ℝ) ^ 16 := by
        exact_mod_cast hdt
      have hTR := hT_bd inst.n hn1
      have hlogR := hlog_bd inst.n hn1
      have hnR_pos : (0 : ℝ) < (inst.n : ℝ) := by exact_mod_cast hn1
      have hpow_comb : (inst.n : ℝ) ^ τ * (inst.n : ℝ) ^ (rectMatMulExponent σ + ε - τ) =
          (inst.n : ℝ) ^ (rectMatMulExponent σ + ε) := by
        rw [← Real.rpow_add hnR_pos]; ring_nf
      have h1_le_pow : (1 : ℝ) ≤ (inst.n : ℝ) ^ (rectMatMulExponent σ + ε) := by
        apply Real.one_le_rpow (by exact_mod_cast hn1)
        have := two_le_rectMatMulExponent hσ0; linarith
      have hboundR : ((detWitnessTime T inst.a inst.n inst.a + 14 + 1 : ℕ) : ℝ) ≤
          C * (inst.n : ℝ) ^ (rectMatMulExponent σ + ε) := by
        push_cast
        have hmul : (2 ^ 56 : ℝ) * (T inst.n : ℝ) * ((Nat.log 2 inst.n + 1 : ℕ) : ℝ) ^ 16 ≤
            (2 ^ 56 : ℝ) * c * Clog * (inst.n : ℝ) ^ (rectMatMulExponent σ + ε) := by
          calc (2 ^ 56 : ℝ) * (T inst.n : ℝ) * ((Nat.log 2 inst.n + 1 : ℕ) : ℝ) ^ 16
              ≤ (2 ^ 56 : ℝ) * (c * (inst.n : ℝ) ^ τ) *
                  (Clog * (inst.n : ℝ) ^ (rectMatMulExponent σ + ε - τ)) := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left hTR (by positivity)
                · exact hlogR
                · positivity
                · positivity
            _ = (2 ^ 56 : ℝ) * c * Clog *
                  ((inst.n : ℝ) ^ τ * (inst.n : ℝ) ^ (rectMatMulExponent σ + ε - τ)) := by ring
            _ = (2 ^ 56 : ℝ) * c * Clog * (inst.n : ℝ) ^ (rectMatMulExponent σ + ε) := by
                rw [hpow_comb]
        dsimp only [C]
        linarith
      exact Nat.le_floor hboundR
    refine (Code.computesListInTime_program (B := .standard)
      (encode := fun _ (inst : WitnessInstance σ) ↦ encodeWitnessInput inst)
      (time := fun inst _ ↦ detWitnessTime T inst.a inst.n inst.a + 14)
      (allowed := fun inst w ↦ logWidth k inst.n ≤ w)
      (f := fun inst ↦ encodeWitnessOutput (detWitnessMul inst.A inst.B))
      (detWitnessEntryCode mm) (wReg r 40) ?_).mono (fun inst _ ↦ htime inst) (fun _ _ h ↦ h)
    · -- Structured execution of detWitnessEntryCode mm
      intro inst w hw _
      set a := inst.a; set n := inst.n
      set baseA := 3; set baseB := 3 + a * n
      set outHdr := baseB + n * n; set baseW := outHdr + 1; set baseScr := baseW + a * n
      have hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr) :=
        (fits_of_logWidth inst.hn le_rfl hw).of_le (hwb_le inst)
      have hscr : witnessScratch mm a n = 2 * n + 6 * (a * n) + mm.scratch n :=
        witnessScratch_eq_add mm a n
      have hwb_base : baseScr + witnessScratch mm a n ≤
          witnessWordBound mm a n baseA baseB baseW baseScr := witnessWordBound_ge_baseScr
      let x0 : Data (r + 64) := Data.init (encodeWitnessInput inst)
      have hm1 : x0.mem 1 = a := rfl
      have hm2 : x0.mem 2 = n := rfl
      -- Execute detWitnessEntryLoad r (14 instructions)
      let l1 := x0.set (wReg r 41) 1
      let l2 := l1.set (wReg r 0) a
      let l3 := l2.set (wReg r 41) 2
      let l4 := l3.set (wReg r 1) n
      let l5 := l4.set (wReg r 2) baseA
      let l6 := l5.set (wReg r 41) (a * n)
      let l7 := l6.set (wReg r 3) baseB
      let l8 := l7.set (wReg r 40) (n * n)
      let l9 := l8.set (wReg r 40) outHdr
      let l10 := l9.write outHdr (a * n)
      let l11 := l10.set (wReg r 6) 1
      let l12 := l11.set (wReg r 4) baseW
      let l13 := l12.set (wReg r 5) baseScr
      let l14 := l13.set (wReg r 6) a
      have el1 : ExecWithin (B := .standard) w (.op (.const (wReg r 41) 1)) x0 l1 1 :=
        execConst (fits_witness_linear hfit (by omega))
      have el2 : ExecWithin (B := .standard) w (.op (.load (wReg r 0) (wReg r 41))) l1 l2 1 :=
        execLoad (addr := 1) (by simp [l1]) (by simpa [l1] using hm1)
      have el3 : ExecWithin (B := .standard) w (.op (.const (wReg r 41) 2)) l2 l3 1 :=
        execConst (fits_witness_linear hfit (by omega))
      have el4 : ExecWithin (B := .standard) w (.op (.load (wReg r 1) (wReg r 41))) l3 l4 1 :=
        execLoad (addr := 2) (by simp [l3]) (by simpa [l3, l2, l1] using hm2)
      have el5 : ExecWithin (B := .standard) w (.op (.const (wReg r 2) 3)) l4 l5 1 :=
        execConst (fits_witness_linear hfit (by omega))
      have el6 : ExecWithin (B := .standard) w
          (.op (.bin .mul (wReg r 41) (wReg r 0) (wReg r 1))) l5 l6 1 :=
        execBin (by simp [BinOp.eval, l5, l4, l3, l2, wReg_eq_iff]) (hfit.of_le (by omega))
      have el7 : ExecWithin (B := .standard) w
          (.op (.bin .add (wReg r 3) (wReg r 2) (wReg r 41))) l6 l7 1 :=
        execBin (by simp [BinOp.eval, l6, l5, wReg_eq_iff, baseA, baseB]) (hfit.of_le (by omega))
      have el8 : ExecWithin (B := .standard) w
          (.op (.bin .mul (wReg r 40) (wReg r 1) (wReg r 1))) l7 l8 1 :=
        execBin (by simp [BinOp.eval, l7, l6, l5, l4, wReg_eq_iff]) (hfit.of_le (by omega))
      have el9 : ExecWithin (B := .standard) w
          (.op (.bin .add (wReg r 40) (wReg r 3) (wReg r 40))) l8 l9 1 :=
        execBin (by simp [BinOp.eval, l8, l7, wReg_eq_iff, outHdr]) (hfit.of_le (by omega))
      have el10 : ExecWithin (B := .standard) w (.op (.store (wReg r 40) (wReg r 41))) l9 l10 1 :=
        execStore (by simp [l9]) (by simp [l9, l8, l7, l6, wReg_eq_iff])
      have el11 : ExecWithin (B := .standard) w (.op (.const (wReg r 6) 1)) l10 l11 1 :=
        execConst (fits_witness_linear hfit (by omega))
      have el12 : ExecWithin (B := .standard) w
          (.op (.bin .add (wReg r 4) (wReg r 40) (wReg r 6))) l11 l12 1 :=
        execBin (by simp [BinOp.eval, l11, l10, l9, wReg_eq_iff, baseW]) (hfit.of_le (by omega))
      have el13 : ExecWithin (B := .standard) w
          (.op (.bin .add (wReg r 5) (wReg r 4) (wReg r 41))) l12 l13 1 :=
        execBin (by simp [BinOp.eval, l12, l11, l10, l9, l8, l7, l6, wReg_eq_iff, baseScr])
          (hfit.of_le (by omega))
      have el14 : ExecWithin (B := .standard) w (.op (.copy (wReg r 6) (wReg r 0))) l13 l14 1 :=
        execCopy (by simp [l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, wReg_eq_iff])
      have hel : ExecWithin w (detWitnessEntryLoad r) x0 l14 14 :=
        (el1.seq (el2.seq (el3.seq (el4.seq (el5.seq (el6.seq (el7.seq (el8.seq (el9.seq
          (el10.seq (el11.seq (el12.seq (el13.seq el14))))))))))))).mono (by omega)
      -- Verify A at baseA = 3 and B at baseB = 3 + a * n in l14.mem
      have hl14_A : BoolMatAt inst.A baseA l14.mem := fun i k ↦ by
        have hin := (fin_mat_addr_in (base := 0) i k).2
        have hne : baseA + i.val * inst.n + k.val ≠ outHdr := by
          dsimp only [baseA, baseB, outHdr, a, n] at *; omega
        rw [show l14.mem (baseA + i.val * inst.n + k.val) = x0.mem (baseA + i.val * inst.n + k.val)
          by simp [l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1,
            Function.update_of_ne hne]]
        have hadr : baseA + i.val * inst.n + k.val = (i.val * inst.n + k.val + 2) + 1 := by
          dsimp only [baseA]; omega
        rw [hadr, Data.init_mem_succ, List.getD_eq_getElem?_getD]
        simp only [encodeWitnessInput, List.getElem?_cons_succ]
        rw [List.getElem?_append_left (by rw [length_flatBoolMat]; omega),
          List.getElem?_eq_getElem (by rw [length_flatBoolMat]; omega)]
        exact getElem_flatBoolMat inst.A i k
      have hl14_B : BoolMatAt inst.B baseB l14.mem := fun k j ↦ by
        have hin := (fin_mat_addr_in (base := 0) k j).2
        have hne : baseB + k.val * inst.n + j.val ≠ outHdr := by
          dsimp only [baseB, outHdr, a, n] at *; omega
        rw [show l14.mem (baseB + k.val * inst.n + j.val) = x0.mem (baseB + k.val * inst.n + j.val)
          by simp [l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1,
            Function.update_of_ne hne]]
        have hadr : baseB + k.val * inst.n + j.val =
            (inst.a * inst.n + (k.val * inst.n + j.val) + 2) + 1 := by
          dsimp only [baseA, baseB, a, n]; omega
        rw [hadr, Data.init_mem_succ, List.getD_eq_getElem?_getD]
        simp only [encodeWitnessInput, List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by rw [length_flatBoolMat]; omega), length_flatBoolMat,
          Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem (by rw [length_flatBoolMat]; omega)]
        exact getElem_flatBoolMat inst.B k j
      have hd : WitnessDisjoint a n baseA baseB baseW baseScr (witnessScratch mm a n) :=
        ⟨Or.inr (by dsimp only [baseA, baseB, outHdr, baseW]; omega),
         Or.inr (by dsimp only [baseB, outHdr, baseW]; omega),
         Or.inr (by dsimp only [baseA, baseB, outHdr, baseW, baseScr]; omega),
         Or.inr (by dsimp only [baseB, outHdr, baseW, baseScr]; omega),
         Or.inr (by dsimp only [baseW, baseScr]; omega)⟩
      -- Note: wReg r 40 = outHdr is preserved by detWitnessCode_spec
      obtain ⟨y, hy_ex, hy_W, hy_reg, hy_out⟩ := detWitnessCode_spec mm inst.hn inst.ha inst.ha_le
        inst.A inst.B baseA baseB baseW baseScr hd hfit
        (x := l14)
        (by simp [l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, wReg_eq_iff, a])
        (by simp [l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, wReg_eq_iff, n])
        (by simp [l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, wReg_eq_iff])
        (by simp [l14, l13, l12, l11, l10, l9, l8, l7, wReg_eq_iff])
        (by simp [l14, l13, l12, wReg_eq_iff])
        (by simp [l14, l13, wReg_eq_iff]) (by simp [l14, a]) hl14_A hl14_B
      have hy_40 : y.regs (wReg r 40) = outHdr := by
        rw [hy_reg 40 (Or.inr rfl)]
        simp [l14, l13, l12, l11, l10, l9, wReg_eq_iff]
      refine ⟨y, (hel.seq hy_ex).mono (by omega), ?_, ?_⟩
      · rw [hy_40, outputList_eq_iff, length_encodeWitnessOutput]
        refine ⟨?_, fun idx ↦ ?_⟩
        · rw [hy_out outHdr (by dsimp only [baseW]; omega) (by dsimp only [baseW, baseScr]; omega)]
          simp [l14, l13, l12, l11, l10, a, n]
        · have hidx_lt : idx.val < a * n := by
            rw [← length_encodeWitnessOutput (detWitnessMul inst.A inst.B)]; exact idx.isLt
          have hn_pos : 0 < n := inst.hn
          let i : Fin a :=
            ⟨idx.val / n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n a]; exact hidx_lt)⟩
          let j : Fin n := ⟨idx.val % n, Nat.mod_lt idx.val hn_pos⟩
          have hdiv : i.val * n + j.val = idx.val := by
            dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val n
          have hadr : outHdr + 1 + idx.val = baseW + i.val * n + j.val := by
            dsimp only [baseW]; omega
          change y.mem (outHdr + 1 + idx.val) = _
          rw [hadr, hy_W i j]
          have hget := getElem_encodeWitnessOutput (detWitnessMul inst.A inst.B) i j
          convert hget.symm using 1
          exact congrArg (fun t ↦ (encodeWitnessOutput (detWitnessMul inst.A inst.B))[t]?)
            hdiv.symm |> fun h ↦ by
              have h1 := List.getElem?_eq_getElem (l :=
                encodeWitnessOutput (detWitnessMul inst.A inst.B))
                (i := idx.val) idx.isLt
              have h2 := List.getElem?_eq_getElem (l :=
                encodeWitnessOutput (detWitnessMul inst.A inst.B))
                (i := i.val * inst.n + j.val) (by
                  rw [length_encodeWitnessOutput]
                  have := (fin_mat_addr_in (base := 0) i j).2
                  dsimp only [a, n] at *; omega)
              rw [h1, h2] at h; exact Option.some.inj h
      · rw [hy_40, length_encodeWitnessOutput]
        exact hfit.of_le (by dsimp only [baseW, baseScr, a, n] at hwb_base ⊢; omega)
  · -- InputAdmissible
    intro inst
    refine ⟨logWidth k inst.n, le_rfl, ?_⟩
    have hfit := fits_of_logWidth (C := CW) (d := dW) inst.hn le_rfl le_rfl
    have ha1 : 1 ≤ inst.a := inst.ha
    have hn1 : 1 ≤ inst.n := inst.hn
    have han : inst.a ≤ inst.n := by
      have h1 : (inst.n : ℝ) ^ σ ≤ (inst.n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hσ1
      rw [Real.rpow_one] at h1
      exact le_trans inst.ha_le (Nat.ceil_le.mpr h1)
    have h1d : 1 ≤ inst.n ^ dW := one_le_pow₀ hn1
    have hn_d : inst.n ≤ inst.n ^ dW := by
      calc inst.n = inst.n ^ 1 := (pow_one _).symm
        _ ≤ inst.n ^ dW := Nat.pow_le_pow_right hn1 (le_trans (by omega) (le_max_left 12 _))
    have hn2_d : inst.n * inst.n ≤ inst.n ^ dW := by
      rw [← sq]; exact Nat.pow_le_pow_right hn1 (le_trans (by omega) (le_max_left 12 _))
    have han_d : inst.a * inst.n ≤ inst.n ^ dW := le_trans (Nat.mul_le_mul_right inst.n han) hn2_d
    have hcw_ge : 100 * inst.n ^ dW ≤ CW * inst.n ^ dW :=
      Nat.mul_le_mul_right _ (by dsimp only [CW]; exact Nat.le_add_left 100 _)
    refine ⟨hfit.of_le ?_, fun v hv ↦ hfit.of_le ?_⟩
    · simp only [encodeWitnessInput, List.length_cons, List.length_append, length_flatBoolMat]
      omega
    · simp only [encodeWitnessInput, flatBoolMat, List.mem_cons, List.mem_append, List.mem_flatMap,
        List.mem_map] at hv
      rcases hv with rfl | rfl | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · omega
      · omega
      · split_ifs <;> omega
      · split_ifs <;> omega

end Papers.arxiv_2606_25612
