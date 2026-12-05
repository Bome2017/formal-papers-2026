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

public import Papers.arxiv_2606_25612.WordRAMWitnessHalving
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Ring

/-!
# Dyadic Bucket Resolution Rounds on the Word RAM

This module compiles the `rounds`-round dyadic bucket resolution loop `bucketRoundsCode mm` on
top of `WordRAMWitnessHalving.lean` inside the shared `Fin (r + 64)` witness frame.

## Main definitions

* `Papers.arxiv_2606_25612.brStepTime`, `Papers.arxiv_2606_25612.bucketRoundsTime`
* `Papers.arxiv_2606_25612.bucketRoundsCode`

## Main results

* `Papers.arxiv_2606_25612.isRandFree_bucketRoundsCode`,
  `Papers.arxiv_2606_25612.not_readsWidth_bucketRoundsCode`
* `Papers.arxiv_2606_25612.bucketRoundsCode_spec`
-/

public section

namespace Papers.arxiv_2606_25612

open Cslib.WordRAM
open scoped BigOperators

/-! ### Subroutine 4: `halvingLoopCode mm` -/

section HalvingLoop

variable {σ : ℝ} {T : ℕ → ℕ} {r : ℕ}

private def hlStepPart1 (mm : RectMatMulSubroutine σ T r) : Code .standard (r + 64) :=
  .seq (bestHalvingCode mm)
    (.seq (prepHalvingMask r 34 35 36)
      (.seq (halvingMaskCode.rename (embedCallee r 28 (by have := mm.hr; omega)))
        (.seq (prepCopyBlock r 9 8 1)
          (.seq (copyBlockCode.rename (embedCallee r 8 (by omega)))
            (.seq (prepMaskMat r 8 18)
              (.seq (buildMaskMatCode.rename (embedCallee r 14 (by omega)))
                (.seq (prepSplitMM r 10 13)
                  ((splitMatMulCode mm).rename (embedCallee r (r + 12) (by omega))))))))))

private def hlStepPart2 (r : ℕ) : Code .standard (r + 64) :=
  let rStep := wReg r 28; let rOne := wReg r 17
  .seq (prepBandScan r 17)
    (.seq (bandScanCode.rename (embedCallee r 18 (by omega)))
      (.seq (prepCopyBlock r 13 12 7)
        (.seq (copyBlockCode.rename (embedCallee r 8 (by omega)))
          (ram[ rStep ← rStep + rOne ]))))

private def hlStepBody (mm : RectMatMulSubroutine σ T r) : Code .standard (r + 64) :=
  .seq (hlStepPart1 mm) (hlStepPart2 r)

/-- Exact Word-RAM instruction budget for one step of `halvingLoopCode mm`. -/
@[expose] def hlStepTime (T : ℕ → ℕ) (a n chunk p K : ℕ) : ℕ :=
  bestHalvingTime T a n chunk p K +
  (n * (K * 11 + 33) + 4) + (n * 7 + 4) + (a * (n * 13 + 8) + 6) +
  (((a + chunk - 1) / chunk) * (T n + 14) + 3) + (a * n * 27 + 10) + (a * n * 7 + 4) + 40

/-- Exact Word-RAM instruction budget for `halvingLoopCode mm`. -/
@[expose] def halvingLoopTime (T : ℕ → ℕ) (a n chunk p K steps : ℕ) : ℕ :=
  steps * (hlStepTime T a n chunk p K + 2) + 3

/-- Run `steps = wReg r 29` deterministic halving steps in place on `(baseU, baseC, baseAct)`. -/
def halvingLoopCode (mm : RectMatMulSubroutine σ T r) : Code .standard (r + 64) :=
  let rStep := wReg r 28; let rLim := wReg r 29
  ram[
    rStep ← #0;
    while rStep < rLim do [ ⟪hlStepBody mm⟫ ]
  ]

theorem isRandFree_halvingLoopCode (mm : RectMatMulSubroutine σ T r) :
    (halvingLoopCode mm).IsRandFree := by
  simp only [halvingLoopCode, hlStepBody, hlStepPart1, hlStepPart2, isRandFree_bestHalvingCode,
    isRandFree_prepHalvingMask, isRandFree_prepCopyBlock, isRandFree_prepMaskMat,
    isRandFree_prepSplitMM, isRandFree_prepBandScan, Code.IsRandFree, true_and, and_true]
  exact ⟨⟨isRandFree_rename _ isRandFree_halvingMaskCode,
      isRandFree_rename _ isRandFree_copyBlockCode,
      isRandFree_rename _ isRandFree_buildMaskMatCode,
      isRandFree_rename _ (isRandFree_splitMatMulCode mm)⟩,
    isRandFree_rename _ isRandFree_bandScanCode,
    isRandFree_rename _ isRandFree_copyBlockCode⟩

theorem not_readsWidth_halvingLoopCode (mm : RectMatMulSubroutine σ T r) :
    ¬ (halvingLoopCode mm).ReadsWidth := by
  have h0 := not_readsWidth_bestHalvingCode mm
  have h1 := not_readsWidth_rename (embedCallee r 28 (by have := mm.hr; omega))
    not_readsWidth_halvingMaskCode
  have h2 := not_readsWidth_rename (embedCallee r 8 (by omega)) not_readsWidth_copyBlockCode
  have h3 := not_readsWidth_rename (embedCallee r 14 (by omega)) not_readsWidth_buildMaskMatCode
  have h4 := not_readsWidth_rename (embedCallee r (r + 12) (by omega))
    (not_readsWidth_splitMatMulCode mm)
  have h5 := not_readsWidth_rename (embedCallee r 18 (by omega)) not_readsWidth_bandScanCode
  simp [halvingLoopCode, hlStepBody, hlStepPart1, hlStepPart2, not_readsWidth_prepHalvingMask,
    not_readsWidth_prepCopyBlock, not_readsWidth_prepMaskMat, not_readsWidth_prepSplitMM,
    not_readsWidth_prepBandScan, Code.ReadsWidth, Op.ReadsWidth, Op.bin, h0, h1, h2, h3, h4, h5]

private def halvingStepFn {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (p K : ℕ) (hp : 0 < p)
    (st : (Fin n → Bool) × Matrix (Fin a) (Fin b) ℕ × Finset (Fin a × Fin b)) :
    (Fin n → Bool) × Matrix (Fin a) (Fin b) ℕ × Finset (Fin a × Fin b) :=
  let idx := bestHalvingIdx A B p K hp st.1 st.2.1 st.2.2
  let U' := fun t ↦ st.1 t && halvingBit p K idx.1.val idx.2.1.val idx.2.2.val t.val
  let C' := maskedNatMat A U' * boolMatrixToNat B
  let act' := st.2.2.filter fun ij ↦ halvingBand K (st.2.1 ij.1 ij.2) (C' ij.1 ij.2) = true
  (U', C', act')

private theorem halvingLoop_eq_iterate {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (p K : ℕ) (hp : 0 < p) :
    ∀ (k : ℕ) (U : Fin n → Bool) (C : Matrix (Fin a) (Fin b) ℕ) (active : Finset (Fin a × Fin b)),
      halvingLoop A B p K hp k U C active = (halvingStepFn A B p K hp)^[k] (U, C, active)
  | 0, _, _, _ => rfl
  | k + 1, U, C, active => by
    rw [Function.iterate_succ_apply]
    let st := halvingStepFn A B p K hp (U, C, active)
    exact halvingLoop_eq_iterate A B p K hp k st.1 st.2.1 st.2.2

private theorem halvingLoop_step_comm {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (p K : ℕ) (hp : 0 < p)
    (k : ℕ) (U : Fin n → Bool) (C : Matrix (Fin a) (Fin b) ℕ) (active : Finset (Fin a × Fin b)) :
    halvingLoop A B p K hp (k + 1) U C active =
      halvingStepFn A B p K hp (halvingLoop A B p K hp k U C active) := by
  rw [halvingLoop_eq_iterate, halvingLoop_eq_iterate, Function.iterate_succ_apply']

private def hlStepPart1Time (T : ℕ → ℕ) (a n chunk p K : ℕ) : ℕ :=
  bestHalvingTime T a n chunk p K + (n * (K * 11 + 33) + 4) + (n * 7 + 4) +
  (a * (n * 13 + 8) + 6) + (((a + chunk - 1) / chunk) * (T n + 14) + 3) + 25

private def hlStepPart2Time (a n : ℕ) : ℕ :=
  (a * n * 27 + 10) + (a * n * 7 + 4) + 15

/-- Part 1 of `hlStepBody`: find best halving triple, update mask `U'`, and compute `C'`. -/
private theorem hlStepPart1_spec (mm : RectMatMulSubroutine σ T r)
    {a n chunk w p K : ℕ} (hn : 1 ≤ n)
    (hK_eq : K = Nat.log 2 n + 1) (hp_eq : p = findPrime (2048 * K ^ 4)) (hp_pos : 0 < p)
    (hchunk1 : 1 ≤ chunk) (hchunk_le : chunk ≤ Nat.ceil ((n : ℝ) ^ σ))
    (A : Matrix (Fin a) (Fin n) Bool) (B : Matrix (Fin n) (Fin n) Bool)
    (U : Fin n → Bool) (C : Matrix (Fin a) (Fin n) ℕ)
    (hC_bd : ∀ i k, C i k ≤ n) (active : Finset (Fin a × Fin n))
    (baseA baseB baseW baseScr : ℕ)
    (hd : WitnessDisjoint a n baseA baseB baseW baseScr (witnessScratch mm a n))
    (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr))
    {s : Data (r + 64)} (hs_f : WitnessFrame a n baseA baseB baseW baseScr chunk s)
    (hs_K : s.regs (wReg r 19) = K) (hs_P : s.regs (wReg r 20) = p)
    (hs_A : BoolMatAt A baseA s.mem) (hs_B : BoolMatAt B baseB s.mem)
    (hs_U : MaskAt U baseScr s.mem)
    (hs_C : MatAt C (baseScr + 2 * n + 2 * (a * n)) s.mem)
    (hs_Act : ActiveAt active (baseScr + 2 * n + 5 * (a * n)) s.mem) :
    let best := bestHalvingIdx A B p K hp_pos U C active
    let U' : Fin n → Bool :=
      fun k ↦ U k && halvingBit p K best.1.val best.2.1.val best.2.2.val k.val
    let C' := maskedNatMat A U' * boolMatrixToNat B
    ∃ q9 : Data (r + 64),
      ExecWithin w (hlStepPart1 mm) s q9 (hlStepPart1Time T a n chunk p K) ∧
      (∀ l : Fin 42, ¬ (30 ≤ l.val ∧ l.val ≤ 36) → q9.regs (wReg r l) = s.regs (wReg r l)) ∧
      MaskAt U' baseScr q9.mem ∧
      MatAt C' (baseScr + 2 * n + 3 * (a * n)) q9.mem ∧
      MatAt C (baseScr + 2 * n + 2 * (a * n)) q9.mem ∧
      ActiveAt active (baseScr + 2 * n + 5 * (a * n)) q9.mem ∧
      (∀ addr, baseScr + 2 * n + a * n ≤ addr → addr < baseScr + 2 * n + 2 * (a * n) →
        q9.mem addr = s.mem addr) ∧
      (∀ addr, ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) →
        q9.mem addr = s.mem addr) := by
  intro best U' C'
  have hhr := mm.hr
  have hK1 : 1 ≤ K := by omega
  have hK4 : 2048 * K ^ 4 ≠ 0 := by have := one_le_pow₀ hK1 (n := 4); omega
  obtain ⟨hp_prime, _, _⟩ := findPrime_spec hK4
  have hp1 : 1 ≤ p := hp_eq ▸ hp_prime.one_le
  have hfit_hm : Fits w (max (baseScr + n) (baseScr + n + n) + p * p + n + K + 4) := by
    have h0 := fits_witness_halvingMask hfit
    dsimp only at h0; rw [← hK_eq, ← hp_eq] at h0; exact h0
  have hscr_def : witnessScratch mm a n = 2 * n + 6 * (a * n) + mm.scratch n := rfl
  set bU2 := baseScr + n
  set bAM := baseScr + 2 * n
  set bC := baseScr + 2 * n + 2 * (a * n)
  set bC2 := baseScr + 2 * n + 3 * (a * n)
  set bAct := baseScr + 2 * n + 5 * (a * n)
  set bMM := baseScr + 2 * n + 6 * (a * n)
  have hd_u2 : DisjointRange bU2 n baseScr n := Or.inr (by omega)
  have hd_cpU : DisjointRange baseScr n bU2 n := Or.inl (by omega)
  have hd_amA : DisjointRange bAM (a * n) baseA (a * n) :=
    disjoint_sub hd.hSA (by omega) (by omega)
  have hd_amU : DisjointRange bAM (a * n) baseScr n := Or.inr (by omega)
  have hd_c2AM : DisjointRange bC2 (a * n) bAM (a * n) := Or.inr (by omega)
  have hd_c2B : DisjointRange bC2 (a * n) baseB (n * n) :=
    disjoint_sub hd.hSB (by omega) (by omega)
  have hd_mmAM : DisjointRange bMM (mm.scratch n) bAM (a * n) := Or.inr (by omega)
  have hd_mmB : DisjointRange bMM (mm.scratch n) baseB (n * n) :=
    disjoint_sub hd.hSB (by omega) (by omega)
  have hd_mmC2 : DisjointRange bMM (mm.scratch n) bC2 (a * n) := Or.inr (by omega)
  have hfit_cpU := fits_witness_scrBlock hfit (b1 := bU2) (l1 := n) (b2 := baseScr) (l2 := n)
    (by omega) (by omega)
  have hfit_mm1 := fits_witness_maskMat hfit (bM := baseScr) (by omega)
  have hfit_mm2 := fits_witness_mm hfit (bA := bAM) (bOut := bC2)
    (le_trans (by omega) (le_max_right _ _)) (by omega)
  have hle8 : 8 ≤ r + 22 := by omega
  have hle14 : 14 ≤ r + 22 := by omega
  have hle28 : 28 ≤ r + 22 := by omega
  have hleR12 : r + 12 ≤ r + 22 := by omega
  have hnot_2nA : ∀ addr, baseA ≤ addr ∧ addr < baseA + a * n →
      ¬ (baseScr ≤ addr ∧ addr < baseScr + 2 * n) :=
    fun _ hin _ ↦ hd.hSA.not_mem_of_mem ⟨by omega, by omega⟩ hin
  have hnot_2nB : ∀ addr, baseB ≤ addr ∧ addr < baseB + n * n →
      ¬ (baseScr ≤ addr ∧ addr < baseScr + 2 * n) :=
    fun _ hin _ ↦ hd.hSB.not_mem_of_mem ⟨by omega, by omega⟩ hin
  have hnot_amB : ∀ addr, baseB ≤ addr ∧ addr < baseB + n * n →
      ¬ (bAM ≤ addr ∧ addr < bAM + a * n) :=
    fun _ hin _ ↦ hd.hSB.not_mem_of_mem ⟨by omega, by omega⟩ hin
  have hkeep_2n : ∀ addr, ¬ (baseScr ≤ addr ∧ addr < baseScr + 2 * n) →
      ¬ (baseScr ≤ addr ∧ addr < baseScr + n) ∧ ¬ (bU2 ≤ addr ∧ addr < bU2 + n) :=
    fun _ _ ↦ ⟨by omega, by omega⟩
  have hkeep_act : ∀ addr, bAct ≤ addr ∧ addr < bAct + a * n →
      ¬ (bAM ≤ addr ∧ addr < bAM + a * n) ∧ ¬ (bC2 ≤ addr ∧ addr < bC2 + a * n) ∧
      ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) ∧ ¬ (baseScr ≤ addr ∧ addr < baseScr + 2 * n) ∧
      (baseScr + 2 * n + 5 * (a * n) ≤ addr ∧ addr < baseScr + 2 * n + 6 * (a * n)) :=
    fun _ _ ↦ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hkeep_C : ∀ addr, bC ≤ addr ∧ addr < bC + a * n →
      ¬ (bAM ≤ addr ∧ addr < bAM + a * n) ∧ ¬ (bC2 ≤ addr ∧ addr < bC2 + a * n) ∧
      ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) ∧ ¬ (baseScr ≤ addr ∧ addr < baseScr + 2 * n) ∧
      (baseScr + 2 * n + a * n ≤ addr ∧ addr < baseScr + 2 * n + 3 * (a * n)) :=
    fun _ _ ↦ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hkeep_U : ∀ addr, baseScr ≤ addr ∧ addr < baseScr + n →
      ¬ (bAM ≤ addr ∧ addr < bAM + a * n) ∧ ¬ (bC2 ≤ addr ∧ addr < bC2 + a * n) ∧
      ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) :=
    fun _ _ ↦ ⟨by omega, by omega, by omega⟩
  have hkeep_C0 : ∀ addr, baseScr + 2 * n + a * n ≤ addr → addr < baseScr + 2 * n + 2 * (a * n) →
      ¬ (bAM ≤ addr ∧ addr < bAM + a * n) ∧ ¬ (bC2 ≤ addr ∧ addr < bC2 + a * n) ∧
      ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) ∧ ¬ (baseScr ≤ addr ∧ addr < baseScr + 2 * n) ∧
      (baseScr + 2 * n + a * n ≤ addr ∧ addr < baseScr + 2 * n + 3 * (a * n)) :=
    fun _ _ _ ↦ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hkeep_out : ∀ addr, ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) →
      ¬ (bAM ≤ addr ∧ addr < bAM + a * n) ∧ ¬ (bC2 ≤ addr ∧ addr < bC2 + a * n) ∧
      ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) ∧ ¬ (baseScr ≤ addr ∧ addr < baseScr + 2 * n) :=
    fun _ _ ↦ ⟨by omega, by omega, by omega, by omega⟩
  have htime_p1 : bestHalvingTime T a n chunk p K + (8 + ((n * (K * 11 + 33) + 4) +
      (3 + ((n * 7 + 4) + (6 + ((a * (n * 13 + 8) + 6) + (7 +
      (((a + chunk - 1) / chunk) * (T n + 14) + 3)))))))) ≤ hlStepPart1Time T a n chunk p K := by
    unfold hlStepPart1Time; omega
  -- Step 1: bestHalvingCode mm
  obtain ⟨q1, hq1_ex, hq1_34, hq1_35, hq1_36, hq1_reg, hq1_u, hq1_c, hq1_act, hq1_out⟩ :=
    bestHalvingCode_spec mm hn hK_eq hp_eq hp_pos hchunk1 hchunk_le A B U C hC_bd active
      baseA baseB baseW baseScr hd hfit hs_f hs_K hs_P hs_A hs_B hs_U hs_C hs_Act
  have hq1_f : WitnessFrame a n baseA baseB baseW baseScr chunk q1 :=
    hs_f.of_agree (fun l hl ↦ hq1_reg l (by omega))
  -- Step 2: halvingMaskCode -> bU2
  obtain ⟨q2, hq2_ex, hq2_18, hq2_19, hq2_20, hq2_21, hq2_22, hq2_23, hq2_24, hq2_25,
    hq2_mem, hq2_reg⟩ :=
    exec_prepHalvingMask hhr hq1_f ((hq1_reg 19 (by decide)).trans hs_K)
      ((hq1_reg 20 (by decide)).trans hs_P) hq1_34 hq1_35 hq1_36
  have hq2_U : MaskAt U baseScr (q2.comap (embedCallee r 28 hle28)).mem := fun k ↦ by
    dsimp only [Data.comap]
    rw [hq2_mem, hq1_u _ (Nat.le_add_right _ _) (Nat.add_lt_add_left k.isLt _)]; exact hs_U k
  obtain ⟨q3, hq3_ex, ⟨hq3_U2, hq3_fr⟩, hq3_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r 28 hle28)
    (halvingMaskCode_spec (n := n) (p := p) (K := K) (α := best.1.val) (a := best.2.1.val)
      (b := best.2.2.val) (w := w) hp1 best.1.isLt best.2.1.isLt best.2.2.isLt
      U baseScr bU2 hd_u2 hfit_hm (x := q2.comap (embedCallee r 28 hle28))
      hq2_18 hq2_19 hq2_20 hq2_21 hq2_22 hq2_23 hq2_24 hq2_25 hq2_U)
  dsimp only [Data.comap] at hq3_U2 hq3_fr
  have hq3_w : ∀ l : Fin 42, q3.regs (wReg r l) = q1.regs (wReg r l) := fun l ↦
    (hq3_reg _ (fun j' ↦ (wReg_ne_embedCallee _ l j').symm)).trans (hq2_reg l)
  have hq3_f : WitnessFrame a n baseA baseB baseW baseScr chunk q3 :=
    hq1_f.of_agree (fun l _ ↦ hq3_w l)
  -- Step 3: copyBlockCode bU2 -> baseScr (len n)
  obtain ⟨q4, hq4_ex, hq4_0, hq4_1, hq4_2, hq4_mem, hq4_reg⟩ :=
    exec_prepCopyBlock hq3_f.hBaseU2 hq3_f.hBaseU hq3_f.hN
  obtain ⟨q5, hq5_ex, ⟨hq5_cp, hq5_fr⟩, hq5_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r 8 hle8)
    (copyBlockCode_spec (src := bU2) (dst := baseScr) (len := n) (w := w)
      hd_cpU hfit_cpU (x := q4.comap (embedCallee r 8 hle8)) hq4_0 hq4_1 hq4_2)
  dsimp only [Data.comap] at hq5_cp hq5_fr
  have hq5_U : MaskAt U' baseScr q5.mem := fun k ↦ by
    rw [hq5_cp k.val k.isLt, hq4_mem]; exact hq3_U2 k
  have hq5_w : ∀ l : Fin 42, q5.regs (wReg r l) = q1.regs (wReg r l) := fun l ↦
    (hq5_reg _ (fun j' ↦ (wReg_ne_embedCallee _ l j').symm)).trans ((hq4_reg l).trans (hq3_w l))
  have hq5_f : WitnessFrame a n baseA baseB baseW baseScr chunk q5 :=
    hq1_f.of_agree (fun l _ ↦ hq5_w l)
  have hq5_keep : ∀ addr, ¬ (baseScr ≤ addr ∧ addr < baseScr + 2 * n) →
      q5.mem addr = q1.mem addr := fun addr h ↦ by
    obtain ⟨h1, h2⟩ := hkeep_2n addr h
    rw [hq5_fr addr h1, hq4_mem, hq3_fr addr h2, hq2_mem]
  -- Step 4: buildMaskMatCode (flag = 0) using mask at baseScr -> bAM
  obtain ⟨q6, hq6_ex, hq6_0, hq6_1, hq6_2, hq6_3, hq6_4, hq6_5, hq6_mem, hq6_reg⟩ :=
    exec_prepMaskMat hq5_f hq5_f.hBaseU hq5_f.hZero
  have hq6_A : BoolMatAt A baseA (q6.comap (embedCallee r 14 hle14)).mem := fun i k ↦ by
    dsimp only [Data.comap]
    have hin := fin_mat_addr_in (base := baseA) i k
    rw [hq6_mem, hq5_keep _ (hnot_2nA _ hin), hq1_out _ (fun h ↦ hd.hSA.not_mem_of_mem h hin)]
    exact hs_A i k
  obtain ⟨q7, hq7_ex, ⟨hq7_AM, hq7_fr⟩, hq7_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r 14 hle14)
    (buildMaskMatCode_spec (a := a) (n := n) (flag := 0) (w := w) A U' baseA baseScr bAM
      hd_amA hd_amU hfit_mm1 (x := q6.comap (embedCallee r 14 hle14))
      hq6_0 hq6_1 hq6_2 hq6_3 hq6_4 hq6_5 hq6_A (hq6_mem ▸ hq5_U))
  dsimp only [Data.comap, ite_false, show (0 : ℕ) ≠ 1 by decide] at hq7_AM hq7_fr
  have hq7_w : ∀ l : Fin 42, q7.regs (wReg r l) = q1.regs (wReg r l) := fun l ↦
    (hq7_reg _ (fun j' ↦ (wReg_ne_embedCallee _ l j').symm)).trans ((hq6_reg l).trans (hq5_w l))
  have hq7_f : WitnessFrame a n baseA baseB baseW baseScr chunk q7 :=
    hq1_f.of_agree (fun l _ ↦ hq7_w l)
  -- Step 5: splitMatMulCode mm -> bC2 = C'
  obtain ⟨q8, hq8_ex, hq8_0, hq8_1, hq8_2, hq8_3, hq8_4, hq8_5, hq8_6, hq8_mem, hq8_reg⟩ :=
    exec_prepSplitMM hq7_f hq7_f.hBaseAM hq7_f.hBaseC2
  have hq8_B : MatAt (boolMatrixToNat B) baseB
      (q8.comap (embedCallee r (r + 12) hleR12)).mem := fun k j' ↦ by
    dsimp only [Data.comap]
    have hin := fin_mat_addr_in (base := baseB) k j'
    rw [hq8_mem, hq7_fr _ (hnot_amB _ hin), hq6_mem, hq5_keep _ (hnot_2nB _ hin),
      hq1_out _ (fun h ↦ hd.hSB.not_mem_of_mem h hin)]
    exact (boolMatAt_iff_matAt B baseB s.mem).mp hs_B k j'
  obtain ⟨q9, hq9_ex, ⟨hq9_C2, _, hq9_fr⟩, hq9_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r (r + 12) hleR12)
    (splitMatMulCode_spec mm hn hchunk1 hchunk_le (maskedNatMat A U') (boolMatrixToNat B)
      (fun i k ↦ by simp only [maskedNatMat_apply]; split_ifs <;> omega)
      (fun k j' ↦ by simp only [boolMatrixToNat_apply]; split_ifs <;> omega)
      bAM baseB bC2 bMM hd_c2AM hd_c2B hd_mmAM hd_mmB hd_mmC2 hfit_mm2
      (x := q8.comap (embedCallee r (r + 12) hleR12))
      hq8_0 hq8_1 hq8_2 hq8_3 hq8_4 hq8_5 hq8_6 (hq8_mem ▸ hq7_AM) hq8_B)
  dsimp only [Data.comap] at hq9_C2 hq9_fr
  have hq9_w : ∀ l : Fin 42, q9.regs (wReg r l) = q1.regs (wReg r l) := fun l ↦
    (hq9_reg _ (fun j' ↦ (wReg_ne_embedCallee _ l j').symm)).trans ((hq8_reg l).trans (hq7_w l))
  have hq9_keep : ∀ addr, ¬ (bAM ≤ addr ∧ addr < bAM + a * n) →
      ¬ (bC2 ≤ addr ∧ addr < bC2 + a * n) → ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) →
      q9.mem addr = q5.mem addr := fun addr h1 h2 h3 ↦ by
    rw [hq9_fr addr h2 h3, hq8_mem, hq7_fr addr h1, hq6_mem]
  refine ⟨q9,
    (hq1_ex.seq (hq2_ex.seq (hq3_ex.seq (hq4_ex.seq (hq5_ex.seq (hq6_ex.seq (hq7_ex.seq
      (hq8_ex.seq hq9_ex)))))))).mono htime_p1,
    fun l hl ↦ (hq9_w l).trans (hq1_reg l hl),
    fun k ↦ by
      obtain ⟨h1, h2, h3⟩ := hkeep_U (baseScr + k.val)
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left k.isLt _⟩
      rw [hq9_keep _ h1 h2 h3]; exact hq5_U k,
    hq9_C2,
    fun i j' ↦ by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hkeep_C _ (fin_mat_addr_in i j')
      rw [hq9_keep _ h1 h2 h3, hq5_keep _ h4, hq1_c _ h5 h6]; exact hs_C i j',
    fun i j' ↦ by
      obtain ⟨h1, h2, h3, h4, h6, h7⟩ := hkeep_act _ (fin_mat_addr_in i j')
      rw [hq9_keep _ h1 h2 h3, hq5_keep _ h4, hq1_act _ h6 h7]; exact hs_Act i j',
    fun addr hlo hhi ↦ by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hkeep_C0 addr hlo hhi
      rw [hq9_keep addr h1 h2 h3, hq5_keep addr h4, hq1_c addr h5 h6],
    fun addr hsc ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hkeep_out addr hsc
      rw [hq9_keep addr h1 h2 h3, hq5_keep addr h4, hq1_out addr hsc]⟩

/-- Part 2 of `hlStepBody`: filter `active` in place, copy `C'` to `bC`, and step `wReg r 28`. -/
private theorem hlStepPart2_spec (mm : RectMatMulSubroutine σ T r)
    {a n chunk steps j w K : ℕ} (hn : 1 ≤ n)
    (hK_eq : K = Nat.log 2 n + 1) (hsteps_le : steps ≤ K) (hj_lt : j < steps)
    (C C' : Matrix (Fin a) (Fin n) ℕ)
    (hC_bd : ∀ i k, C i k ≤ n) (hC'_bd : ∀ i k, C' i k ≤ n)
    (active : Finset (Fin a × Fin n))
    (baseA baseB baseW baseScr : ℕ)
    (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr))
    {q9 : Data (r + 64)} (hq9_f : WitnessFrame a n baseA baseB baseW baseScr chunk q9)
    (hq9_K : q9.regs (wReg r 19) = K) (hq9_28 : q9.regs (wReg r 28) = j)
    (hq9_C : MatAt C (baseScr + 2 * n + 2 * (a * n)) q9.mem)
    (hq9_C2 : MatAt C' (baseScr + 2 * n + 3 * (a * n)) q9.mem)
    (hq9_Act : ActiveAt active (baseScr + 2 * n + 5 * (a * n)) q9.mem) :
    let act' := active.filter fun ij ↦ halvingBand K (C ij.1 ij.2) (C' ij.1 ij.2) = true
    ∃ q14 : Data (r + 64),
      ExecWithin w (hlStepPart2 r) q9 q14 (hlStepPart2Time a n) ∧
      q14.regs (wReg r 28) = j + 1 ∧
      (∀ l : Fin 42, l ≠ 28 → q14.regs (wReg r l) = q9.regs (wReg r l)) ∧
      MatAt C' (baseScr + 2 * n + 2 * (a * n)) q14.mem ∧
      ActiveAt act' (baseScr + 2 * n + 5 * (a * n)) q14.mem ∧
      (∀ addr, ¬ (baseScr + 2 * n + 2 * (a * n) ≤ addr ∧ addr < baseScr + 2 * n + 3 * (a * n)) →
        ¬ (baseScr + 2 * n + 5 * (a * n) ≤ addr ∧ addr < baseScr + 2 * n + 6 * (a * n)) →
        q14.mem addr = q9.mem addr) := by
  intro act'
  have hK1 : 1 ≤ K := by omega
  have hK_le4 : K ≤ (Nat.log 2 n + 1) ^ 4 := by
    rw [← hK_eq]
    calc K = K ^ 1 := (pow_one _).symm
      _ ≤ K ^ 4 := Nat.pow_le_pow_right hK1 (by decide)
  have hfit_bs : Fits w (max (max (baseScr + 2 * n + 5 * (a * n) + a * n)
      (baseScr + 2 * n + 2 * (a * n) + a * n)) (baseScr + 2 * n + 3 * (a * n) + a * n) +
      8 * K * n + a * n + 16) := by
    have h0 := fits_witness_bandScan hfit
    dsimp only at h0; rw [← hK_eq] at h0; exact h0
  set bC := baseScr + 2 * n + 2 * (a * n)
  set bC2 := baseScr + 2 * n + 3 * (a * n)
  set bAct := baseScr + 2 * n + 5 * (a * n)
  have hd_actC : DisjointRange bAct (a * n) bC (a * n) := Or.inr (by omega)
  have hd_actC2 : DisjointRange bAct (a * n) bC2 (a * n) := Or.inr (by omega)
  have hd_cpC : DisjointRange bC (a * n) bC2 (a * n) := Or.inl (by omega)
  have hscr_def : witnessScratch mm a n = 2 * n + 6 * (a * n) + mm.scratch n := rfl
  have hfit_cpC := fits_witness_scrBlock hfit (b1 := bC2) (l1 := a * n) (b2 := bC) (l2 := a * n)
    (by omega) (by omega)
  have hfit_j1 : Fits w (j + 1) :=
    fits_witness_small hfit (le_trans (le_trans hj_lt hsteps_le) (le_trans hK_le4 (by omega)))
  have hle8 : 8 ≤ r + 22 := by omega
  have hle18 : 18 ≤ r + 22 := by omega
  have hkeep_C2 : ∀ addr, bC2 ≤ addr ∧ addr < bC2 + a * n → ¬ (bAct ≤ addr ∧ addr < bAct + a * n) :=
    fun _ _ ↦ by omega
  have hkeep_actC : ∀ addr, bAct ≤ addr ∧ addr < bAct + a * n → ¬ (bC ≤ addr ∧ addr < bC + a * n) :=
    fun _ _ ↦ by omega
  have htime_p2 : 6 + ((a * n * 27 + 10) + (3 + ((a * n * 7 + 4) + 1))) ≤
      hlStepPart2Time a n := by unfold hlStepPart2Time; omega
  -- Step 6: bandScanCode (writeFlag = 1)
  obtain ⟨q10, hq10_ex, hq10_0, hq10_1, hq10_2, hq10_3, hq10_4, hq10_5, hq10_mem, hq10_reg⟩ :=
    exec_prepBandScan hq9_f hq9_K hq9_f.hOne
  obtain ⟨q11, hq11_ex, ⟨_, _, hq11_m1⟩, hq11_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r 18 hle18)
    (bandScanCode_spec (a := a) (n := n) (K := K) (writeFlag := 1) (w := w)
      hK1 hn active C C' hC_bd hC'_bd bAct bC bC2 hd_actC hd_actC2 hfit_bs
      (x := q10.comap (embedCallee r 18 hle18))
      hq10_0 hq10_1 hq10_2 hq10_3 hq10_4 hq10_5
      (hq10_mem ▸ hq9_Act) (hq10_mem ▸ hq9_C) (hq10_mem ▸ hq9_C2))
  dsimp only [Data.comap] at hq11_m1
  obtain ⟨hq11_Act, hq11_fr⟩ := hq11_m1 rfl
  have hq11_w : ∀ l : Fin 42, q11.regs (wReg r l) = q9.regs (wReg r l) := fun l ↦
    (hq11_reg _ (fun j' ↦ (wReg_ne_embedCallee _ l j').symm)).trans (hq10_reg l)
  have hq11_f : WitnessFrame a n baseA baseB baseW baseScr chunk q11 :=
    hq9_f.of_agree (fun l _ ↦ hq11_w l)
  -- Step 7: copyBlockCode bC2 -> bC (len a * n)
  obtain ⟨q12, hq12_ex, hq12_0, hq12_1, hq12_2, hq12_mem, hq12_reg⟩ :=
    exec_prepCopyBlock hq11_f.hBaseC2 hq11_f.hBaseC hq11_f.hSz
  obtain ⟨q13, hq13_ex, ⟨hq13_cp, hq13_fr⟩, hq13_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r 8 hle8)
    (copyBlockCode_spec (src := bC2) (dst := bC) (len := a * n) (w := w)
      hd_cpC hfit_cpC (x := q12.comap (embedCallee r 8 hle8)) hq12_0 hq12_1 hq12_2)
  dsimp only [Data.comap] at hq13_cp hq13_fr
  have hq13_w : ∀ l : Fin 42, q13.regs (wReg r l) = q9.regs (wReg r l) := fun l ↦
    (hq13_reg _ (fun j' ↦ (wReg_ne_embedCallee _ l j').symm)).trans ((hq12_reg l).trans (hq11_w l))
  -- Step 8: rStep ← rStep + rOne
  let q14 := q13.set (wReg r 28) (j + 1)
  have hq14_ex : ExecWithin (B := .standard) w
      (.op (.bin .add (wReg r 28) (wReg r 28) (wReg r 17))) q13 q14 1 :=
    execBin (by rw [BinOp.eval, hq13_w 28, hq9_28, hq13_w 17, hq9_f.hOne]) hfit_j1
  refine ⟨q14,
    (hq10_ex.seq (hq11_ex.seq (hq12_ex.seq (hq13_ex.seq hq14_ex)))).mono htime_p2,
    by simp [q14],
    fun l hl1 ↦ by
      have hn28 : wReg r l ≠ wReg r 28 := fun h ↦ hl1 (wReg_eq_iff.mp h)
      simp only [q14, Data.set_regs, Function.update_of_ne hn28, hq13_w l],
    fun i j' ↦ by
      have hin0 := fin_mat_addr_in (base := 0) i j'
      have hin2 := fin_mat_addr_in (base := bC2) i j'
      rw [show q14.mem (bC + i.val * n + j'.val) = q13.mem (bC + (i.val * n + j'.val)) by
          simp [q14, Nat.add_assoc],
        hq13_cp _ (by simpa using hin0.2), hq12_mem,
        hq11_fr _ (hkeep_C2 _ ⟨by omega, by omega⟩), hq10_mem, ← Nat.add_assoc]
      exact hq9_C2 i j',
    fun i j' ↦ by
      rw [show q14.mem (bAct + i.val * n + j'.val) = q13.mem (bAct + i.val * n + j'.val) from rfl,
        hq13_fr _ (hkeep_actC _ (fin_mat_addr_in (base := bAct) i j')), hq12_mem]
      exact hq11_Act i j',
    fun addr hnotC hnotAct ↦ by
      rw [show q14.mem addr = q13.mem addr from rfl, hq13_fr addr (by dsimp only [bC]; omega),
        hq12_mem, hq11_fr addr (by dsimp only [bAct]; omega), hq10_mem]⟩

/-- Single-iteration specification of `hlStepBody mm`: performs one deterministic halving step
on `(U, C, active)` and increments the step counter `wReg r 28`. -/
private theorem hlStepBody_spec (mm : RectMatMulSubroutine σ T r)
    {a n chunk steps j w p K : ℕ} (hn : 1 ≤ n)
    (hK_eq : K = Nat.log 2 n + 1) (hp_eq : p = findPrime (2048 * K ^ 4)) (hp_pos : 0 < p)
    (hsteps_le : steps ≤ K) (hj_lt : j < steps)
    (hchunk1 : 1 ≤ chunk) (hchunk_le : chunk ≤ Nat.ceil ((n : ℝ) ^ σ))
    (A : Matrix (Fin a) (Fin n) Bool) (B : Matrix (Fin n) (Fin n) Bool)
    (U : Fin n → Bool) (C : Matrix (Fin a) (Fin n) ℕ)
    (hC_bd : ∀ i k, C i k ≤ n) (active : Finset (Fin a × Fin n))
    (baseA baseB baseW baseScr : ℕ)
    (hd : WitnessDisjoint a n baseA baseB baseW baseScr (witnessScratch mm a n))
    (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr))
    {s : Data (r + 64)} (hs_f : WitnessFrame a n baseA baseB baseW baseScr chunk s)
    (hs_K : s.regs (wReg r 19) = K) (hs_P : s.regs (wReg r 20) = p)
    (hs_28 : s.regs (wReg r 28) = j)
    (hs_A : BoolMatAt A baseA s.mem) (hs_B : BoolMatAt B baseB s.mem)
    (hs_U : MaskAt U baseScr s.mem)
    (hs_C : MatAt C (baseScr + 2 * n + 2 * (a * n)) s.mem)
    (hs_Act : ActiveAt active (baseScr + 2 * n + 5 * (a * n)) s.mem) :
    let next := halvingStepFn A B p K hp_pos (U, C, active)
    ∃ q14 : Data (r + 64),
      ExecWithin w (hlStepBody mm) s q14 (hlStepTime T a n chunk p K) ∧
      q14.regs (wReg r 28) = j + 1 ∧
      (∀ l : Fin 42, l ≠ 28 → ¬ (30 ≤ l.val ∧ l.val ≤ 36) →
        q14.regs (wReg r l) = s.regs (wReg r l)) ∧
      MaskAt next.1 baseScr q14.mem ∧
      MatAt next.2.1 (baseScr + 2 * n + 2 * (a * n)) q14.mem ∧
      (∀ i k, next.2.1 i k ≤ n) ∧
      ActiveAt next.2.2 (baseScr + 2 * n + 5 * (a * n)) q14.mem ∧
      (∀ addr, baseScr + 2 * n + a * n ≤ addr → addr < baseScr + 2 * n + 2 * (a * n) →
        q14.mem addr = s.mem addr) ∧
      (∀ addr, ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) →
        q14.mem addr = s.mem addr) := by
  intro next
  obtain ⟨q9, hq9_ex, hq9_reg, hq9_U, hq9_C2, hq9_C, hq9_Act, hq9_c0, hq9_out⟩ :=
    hlStepPart1_spec mm hn hK_eq hp_eq hp_pos hchunk1 hchunk_le A B U C hC_bd active
      baseA baseB baseW baseScr hd hfit hs_f hs_K hs_P hs_A hs_B hs_U hs_C hs_Act
  have hC'_bd : ∀ i j', next.2.1 i j' ≤ n := fun i j' ↦ by
    rw [show next.2.1 i j' = (witnessSet A B next.1 i j').card from
      maskedNatMat_mul_eq_card A B next.1 i j']
    calc (witnessSet A B next.1 i j').card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  have hq9_f : WitnessFrame a n baseA baseB baseW baseScr chunk q9 :=
    hs_f.of_agree (fun l hl ↦ hq9_reg l (by omega))
  obtain ⟨q14, hq14_ex, hq14_28, hq14_reg, hq14_C, hq14_Act, hq14_fr⟩ :=
    hlStepPart2_spec mm hn hK_eq hsteps_le hj_lt C next.2.1 hC_bd hC'_bd active
      baseA baseB baseW baseScr hfit hq9_f ((hq9_reg 19 (by decide)).trans hs_K)
      ((hq9_reg 28 (by decide)).trans hs_28) hq9_C hq9_C2 hq9_Act
  have hscr_def : witnessScratch mm a n = 2 * n + 6 * (a * n) + mm.scratch n := rfl
  have htime : hlStepPart1Time T a n chunk p K + hlStepPart2Time a n ≤
      hlStepTime T a n chunk p K := by
    unfold hlStepPart1Time hlStepPart2Time hlStepTime; omega
  refine ⟨q14, (hq9_ex.seq hq14_ex).mono htime, hq14_28,
    fun l hl1 hl2 ↦ (hq14_reg l hl1).trans (hq9_reg l hl2),
    fun k ↦ by
      have hk := k.isLt
      rw [hq14_fr _ (by omega) (by omega)]; exact hq9_U k,
    hq14_C, hC'_bd, hq14_Act,
    fun addr hlo hhi ↦ by
      rw [hq14_fr addr (by omega) (by omega), hq9_c0 addr hlo hhi],
    fun addr hsc ↦ by
      rw [hq14_fr addr (by omega) (by omega), hq9_out addr hsc]⟩

/-- Correctness of `halvingLoopCode mm`: computes `(halvingLoop A B p K hp steps U C active)`
into `(baseU, baseC, baseAct)`, preserving `baseC0`, memory outside scratch, and `wReg r l` for
`l ∉ {28, 30..36}`. -/
theorem halvingLoopCode_spec (mm : RectMatMulSubroutine σ T r)
    {a n chunk steps w p K : ℕ} (hn : 1 ≤ n)
    (hK_eq : K = Nat.log 2 n + 1) (hp_eq : p = findPrime (2048 * K ^ 4)) (hp_pos : 0 < p)
    (hsteps_le : steps ≤ K)
    (hchunk1 : 1 ≤ chunk) (hchunk_le : chunk ≤ Nat.ceil ((n : ℝ) ^ σ))
    (A : Matrix (Fin a) (Fin n) Bool) (B : Matrix (Fin n) (Fin n) Bool)
    (U : Fin n → Bool) (C : Matrix (Fin a) (Fin n) ℕ)
    (hC_bd : ∀ i j, C i j ≤ n) (active : Finset (Fin a × Fin n))
    (baseA baseB baseW baseScr : ℕ)
    (hd : WitnessDisjoint a n baseA baseB baseW baseScr (witnessScratch mm a n))
    (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr))
    {x : Data (r + 64)} (hf : WitnessFrame a n baseA baseB baseW baseScr chunk x)
    (hK_reg : x.regs (wReg r 19) = K) (hP_reg : x.regs (wReg r 20) = p)
    (hLim_reg : x.regs (wReg r 29) = steps)
    (hA : BoolMatAt A baseA x.mem) (hB : BoolMatAt B baseB x.mem)
    (hU : MaskAt U baseScr x.mem)
    (hC : MatAt C (baseScr + 2 * n + 2 * (a * n)) x.mem)
    (hAct : ActiveAt active (baseScr + 2 * n + 5 * (a * n)) x.mem) :
    let res := halvingLoop A B p K hp_pos steps U C active
    ∃ y : Data (r + 64),
      ExecWithin w (halvingLoopCode mm) x y (halvingLoopTime T a n chunk p K steps) ∧
      MaskAt res.1 baseScr y.mem ∧
      MatAt res.2.1 (baseScr + 2 * n + 2 * (a * n)) y.mem ∧
      ActiveAt res.2.2 (baseScr + 2 * n + 5 * (a * n)) y.mem ∧
      (∀ l : Fin 42, l ≠ 28 → ¬ (30 ≤ l.val ∧ l.val ≤ 36) → y.regs (wReg r l) = x.regs (wReg r l)) ∧
      (∀ addr, baseScr + 2 * n + a * n ≤ addr → addr < baseScr + 2 * n + 2 * (a * n) →
        y.mem addr = x.mem addr) ∧
      (∀ addr, ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) →
        y.mem addr = x.mem addr) := by
  intro res_final
  let s0 := x.set (wReg r 28) 0
  have hs0_ex : ExecWithin (B := .standard) w (.op (.const (wReg r 28) 0)) x s0 1 :=
    execConst (hfit.of_le (Nat.zero_le _))
  let Inv : ℕ → Data (r + 64) → Prop := fun j s ↦
    let res := halvingLoop A B p K hp_pos j U C active
    (∀ l : Fin 42, l ≠ 28 → ¬ (30 ≤ l.val ∧ l.val ≤ 36) → s.regs (wReg r l) = x.regs (wReg r l)) ∧
    MaskAt res.1 baseScr s.mem ∧
    MatAt res.2.1 (baseScr + 2 * n + 2 * (a * n)) s.mem ∧
    (∀ i k, res.2.1 i k ≤ n) ∧
    ActiveAt res.2.2 (baseScr + 2 * n + 5 * (a * n)) s.mem ∧
    (∀ addr, baseScr + 2 * n + a * n ≤ addr → addr < baseScr + 2 * n + 2 * (a * n) →
      s.mem addr = x.mem addr) ∧
    (∀ addr, ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) → s.mem addr = x.mem addr)
  obtain ⟨z, hz_ex, hzP, _⟩ := ExecWithin.loop_count (w := w) (N := steps)
    (T := hlStepTime T a n chunk p K) (index := wReg r 28) (limit := wReg r 29)
    (body := hlStepBody mm) (x := s0) Inv
    (fun s hs ↦ (hs.1 29 (by decide) (by omega)).trans hLim_reg)
    (fun s hs hj_lt ↦ by
      set j := s.regs (wReg r 28) with hj_eq
      set res := halvingLoop A B p K hp_pos j U C active
      have hs_f : WitnessFrame a n baseA baseB baseW baseScr chunk s :=
        hf.of_agree (fun l hl ↦ hs.1 l (by intro h; subst h; omega) (by omega))
      have hs_A : BoolMatAt A baseA s.mem := fun i k ↦ by
        rw [hs.2.2.2.2.2.2 _ (fun h ↦ hd.hSA.not_mem_of_mem h (fin_mat_addr_in i k))]; exact hA i k
      have hs_B : BoolMatAt B baseB s.mem := fun k j' ↦ by
        rw [hs.2.2.2.2.2.2 _ (fun h ↦ hd.hSB.not_mem_of_mem h (fin_mat_addr_in k j'))]
        exact hB k j'
      obtain ⟨q14, hq14_ex, hq14_28, hq14_reg, hq14_U, hq14_C, hq14_Cbd, hq14_Act, hq14_c0,
        hq14_out⟩ :=
        hlStepBody_spec mm hn hK_eq hp_eq hp_pos hsteps_le hj_lt hchunk1 hchunk_le A B
          res.1 res.2.1 hs.2.2.2.1 res.2.2 baseA baseB baseW baseScr hd hfit hs_f
          ((hs.1 19 (by decide) (by omega)).trans hK_reg)
          ((hs.1 20 (by decide) (by omega)).trans hP_reg)
          hj_eq.symm hs_A hs_B hs.2.1 hs.2.2.1 hs.2.2.2.2.1
      have hsucc := halvingLoop_step_comm A B p K hp_pos j U C active
      exact ⟨q14, hq14_ex,
        ⟨fun l hl1 hl2 ↦ (hq14_reg l hl1 hl2).trans (hs.1 l hl1 hl2),
         hsucc ▸ hq14_U, hsucc ▸ hq14_C, hsucc ▸ hq14_Cbd, hsucc ▸ hq14_Act,
         fun addr hlo hhi ↦ (hq14_c0 addr hlo hhi).trans (hs.2.2.2.2.2.1 addr hlo hhi),
         fun addr hsc ↦ (hq14_out addr hsc).trans (hs.2.2.2.2.2.2 addr hsc)⟩, hq14_28⟩)
    (by simp [s0])
    ⟨fun l hl1 _ ↦ by
        have hn28 : wReg r l ≠ wReg r 28 := fun h ↦ hl1 (wReg_eq_iff.mp h)
        simp only [s0, Data.set_regs, Function.update_of_ne hn28],
      by simpa [s0, halvingLoop_zero] using hU, by simpa [s0, halvingLoop_zero] using hC,
      by simpa [s0, halvingLoop_zero] using hC_bd, by simpa [s0, halvingLoop_zero] using hAct,
      fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  refine ⟨z, (hs0_ex.seq hz_ex).mono ?_, hzP.2.1, hzP.2.2.1, hzP.2.2.2.2.1, hzP.1,
    hzP.2.2.2.2.2.1, hzP.2.2.2.2.2.2⟩
  have h0 : s0.regs (wReg r 28) = 0 := by simp [s0]
  rw [h0, Nat.sub_zero]; unfold halvingLoopTime; omega

end HalvingLoop

/-! ### Subroutine 5: `bucketRoundsCode mm` -/

section BucketRounds

variable {σ : ℝ} {T : ℕ → ℕ} {r : ℕ}

private def brStepBody (mm : RectMatMulSubroutine σ T r) : Code .standard (r + 64) :=
  let rRd := wReg r 27; let rOne := wReg r 17
  .seq (prepInitActive r)
    (.seq (initActiveCode.rename (embedCallee r 14 (by omega)))
      (.seq (prepFillBlock r 8 1 17)
        (.seq (fillBlockCode.rename (embedCallee r 8 (by omega)))
          (.seq (prepCopyBlock r 11 12 7)
            (.seq (copyBlockCode.rename (embedCallee r 8 (by omega)))
              (.seq (halvingLoopCode mm)
                (.seq (isolateCode mm)
                  (ram[ rRd ← rRd + rOne ]))))))))

/-- Exact Word-RAM instruction budget for one round of `bucketRoundsCode mm`. -/
@[expose] def brStepTime (T : ℕ → ℕ) (a n chunk p q K steps : ℕ) : ℕ :=
  (a * n * 17 + 4) + (n * 5 + 4) + (a * n * 7 + 4) +
  halvingLoopTime T a n chunk p K steps + isoTime T a n chunk q K + 20

/-- Exact Word-RAM instruction budget for `bucketRoundsCode mm`. -/
@[expose] def bucketRoundsTime (T : ℕ → ℕ) (a n chunk p q K steps rounds : ℕ) : ℕ :=
  rounds * (brStepTime T a n chunk p q K steps + 2) + 3

/-- Run `rounds = wReg r 23` dyadic-bucket resolution rounds for bucket `t` with
`lo = wReg r 25 = 2^t`, `hi = wReg r 26 = 2^(t+1)`, `steps = wReg r 29`. -/
def bucketRoundsCode (mm : RectMatMulSubroutine σ T r) : Code .standard (r + 64) :=
  let rRd := wReg r 27; let rRds := wReg r 23
  ram[
    rRd ← #0;
    while rRd < rRds do [ ⟪brStepBody mm⟫ ]
  ]

theorem isRandFree_bucketRoundsCode (mm : RectMatMulSubroutine σ T r) :
    (bucketRoundsCode mm).IsRandFree := by
  simp only [bucketRoundsCode, brStepBody, isRandFree_prepInitActive, isRandFree_prepFillBlock,
    isRandFree_prepCopyBlock, isRandFree_halvingLoopCode, isRandFree_isolateCode,
    Code.IsRandFree, true_and, and_true]
  exact ⟨isRandFree_rename _ isRandFree_initActiveCode,
    isRandFree_rename _ isRandFree_fillBlockCode,
    isRandFree_rename _ isRandFree_copyBlockCode⟩

theorem not_readsWidth_bucketRoundsCode (mm : RectMatMulSubroutine σ T r) :
    ¬ (bucketRoundsCode mm).ReadsWidth := by
  have h1 := not_readsWidth_rename (embedCallee r 14 (by omega)) not_readsWidth_initActiveCode
  have h2 := not_readsWidth_rename (embedCallee r 8 (by omega)) not_readsWidth_fillBlockCode
  have h3 := not_readsWidth_rename (embedCallee r 8 (by omega)) not_readsWidth_copyBlockCode
  have h4 := not_readsWidth_halvingLoopCode mm
  have h5 := not_readsWidth_isolateCode mm
  simp [bucketRoundsCode, brStepBody, not_readsWidth_prepInitActive, not_readsWidth_prepFillBlock,
    not_readsWidth_prepCopyBlock, Code.ReadsWidth, Op.ReadsWidth, Op.bin, h1, h2, h3, h4, h5]

private def bucketRoundStepFn {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (p q K s t : ℕ) (hp : 0 < p)
    (C₀ : Matrix (Fin a) (Fin b) ℕ) (W : Matrix (Fin a) (Fin b) (Option (Fin n))) :
    Matrix (Fin a) (Fin b) (Option (Fin n)) :=
  let active : Finset (Fin a × Fin b) := Finset.univ.filter fun ij ↦
    (W ij.1 ij.2).isNone && decide (2 ^ t ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t + 1))
  let res := halvingLoop A B p K hp s (fun _ ↦ true) C₀ active
  isolateAndUpdate A B q K res.1 W

private theorem bucketRounds_eq_iterate {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (p q K s t : ℕ) (hp : 0 < p)
    (C₀ : Matrix (Fin a) (Fin b) ℕ) :
    ∀ (rd : ℕ) (W : Matrix (Fin a) (Fin b) (Option (Fin n))),
      bucketRounds A B p q K s t hp C₀ rd W =
        (bucketRoundStepFn A B p q K s t hp C₀)^[rd] W
  | 0, _ => rfl
  | rd + 1, W => by
    rw [Function.iterate_succ_apply]
    exact bucketRounds_eq_iterate A B p q K s t hp C₀ rd (bucketRoundStepFn A B p q K s t hp C₀ W)

private theorem bucketRounds_step_comm {a n b : ℕ} (A : Matrix (Fin a) (Fin n) Bool)
    (B : Matrix (Fin n) (Fin b) Bool) (p q K s t : ℕ) (hp : 0 < p)
    (C₀ : Matrix (Fin a) (Fin b) ℕ) (rd : ℕ) (W : Matrix (Fin a) (Fin b) (Option (Fin n))) :
    bucketRounds A B p q K s t hp C₀ (rd + 1) W =
      bucketRoundStepFn A B p q K s t hp C₀ (bucketRounds A B p q K s t hp C₀ rd W) := by
  rw [bucketRounds_eq_iterate, bucketRounds_eq_iterate, Function.iterate_succ_apply']

/-- Correctness of `bucketRoundsCode mm`: updates `W` at `baseW` to
`bucketRounds A B p q K steps t hp C₀ rounds W`, preserving `baseC0`, outside memory, and
`wReg r l` for `l ∉ {27, 28, 30..38}`. -/
theorem bucketRoundsCode_spec (mm : RectMatMulSubroutine σ T r)
    {a n chunk steps t rounds w : ℕ} (hn : 1 ≤ n)
    (hsteps_le : steps ≤ Nat.log 2 n + 1) (hrounds_le : rounds ≤ 4 * (a * n) + 10)
    (hchunk1 : 1 ≤ chunk) (hchunk_le : chunk ≤ Nat.ceil ((n : ℝ) ^ σ))
    (A : Matrix (Fin a) (Fin n) Bool) (B : Matrix (Fin n) (Fin n) Bool)
    (W : Matrix (Fin a) (Fin n) (Option (Fin n)))
    (baseA baseB baseW baseScr : ℕ)
    (hd : WitnessDisjoint a n baseA baseB baseW baseScr (witnessScratch mm a n))
    (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr))
    {x : Data (r + 64)} (hf : WitnessFrame a n baseA baseB baseW baseScr chunk x)
    (hK_reg : x.regs (wReg r 19) = Nat.log 2 n + 1)
    (hP_reg : x.regs (wReg r 20) = findPrime (2048 * (Nat.log 2 n + 1) ^ 4))
    (hQ_reg : x.regs (wReg r 21) = findPrime (49152 * (Nat.log 2 n + 1) ^ 4))
    (hRds_reg : x.regs (wReg r 23) = rounds)
    (hLo_reg : x.regs (wReg r 25) = 2 ^ t) (hHi_reg : x.regs (wReg r 26) = 2 ^ (t + 1))
    (hLim_reg : x.regs (wReg r 29) = steps)
    (hA : BoolMatAt A baseA x.mem) (hB : BoolMatAt B baseB x.mem)
    (hW : WitnessMatAt W baseW x.mem)
    (hC0 : MatAt (boolMatrixToNat A * boolMatrixToNat B) (baseScr + 2 * n + a * n) x.mem) :
    let K := Nat.log 2 n + 1
    let p := findPrime (2048 * K ^ 4)
    let q := findPrime (49152 * K ^ 4)
    have hp : 0 < p :=
      (findPrime_spec (by have := one_le_pow₀ (show 1 ≤ K by omega) (n := 4); omega)).1.pos
    ∃ y : Data (r + 64),
      ExecWithin w (bucketRoundsCode mm) x y
        (bucketRoundsTime T a n chunk p q K steps rounds) ∧
      WitnessMatAt (bucketRounds A B p q K steps t hp (boolMatrixToNat A * boolMatrixToNat B)
        rounds W) baseW y.mem ∧
      (∀ l : Fin 42, l ≠ 27 → l ≠ 28 → ¬ (30 ≤ l.val ∧ l.val ≤ 38) →
        y.regs (wReg r l) = x.regs (wReg r l)) ∧
      (∀ addr, baseScr + 2 * n + a * n ≤ addr → addr < baseScr + 2 * n + 2 * (a * n) →
        y.mem addr = x.mem addr) ∧
      (∀ addr, ¬ (baseW ≤ addr ∧ addr < baseW + a * n) →
        ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) →
        y.mem addr = x.mem addr) := by
  intro K p q hp_pos
  have hscr_def : witnessScratch mm a n = 2 * n + 6 * (a * n) + mm.scratch n := rfl
  set C₀ := boolMatrixToNat A * boolMatrixToNat B
  have hC0_bd : ∀ i j, C₀ i j ≤ n := fun i j ↦ by
    have hm : maskedNatMat A (fun _ ↦ true) = boolMatrixToNat A := by
      ext r' c'; simp [maskedNatMat_apply, boolMatrixToNat_apply]
    have h1 : C₀ i j = (witnessSet A B (fun _ ↦ true) i j).card := by
      dsimp only [C₀]; rw [← hm, maskedNatMat_mul_eq_card]
    rw [h1]
    calc (witnessSet A B (fun _ ↦ true) i j).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  set bC0 := baseScr + 2 * n + a * n
  set bC := baseScr + 2 * n + 2 * (a * n)
  set bAct := baseScr + 2 * n + 5 * (a * n)
  -- Precompute Fits, DisjointRange, and time bounds BEFORE entering the loop
  have hfit_ia : Fits w (max (max (baseW + a * n) (bC0 + a * n)) (bAct + a * n) + 4) :=
    fits_witness_initActive hfit
  have hfit_fb : Fits w (baseScr + n + 2) :=
    (fits_witness_scrBlock hfit (b1 := baseScr) (l1 := n) (b2 := baseScr) (l2 := n)
      (by omega) (by omega)).of_le (by omega)
  have hfit_cp : Fits w (max (bC0 + a * n) (bC + a * n) + 2) :=
    fits_witness_scrBlock hfit (by omega) (by omega)
  have hd_actW : DisjointRange bAct (a * n) baseW (a * n) :=
    disjoint_sub hd.hSW (by omega) (by omega)
  have hd_actC0 : DisjointRange bAct (a * n) bC0 (a * n) := Or.inr (by omega)
  have hd_cC0 : DisjointRange bC (a * n) bC0 (a * n) := Or.inr (by omega)
  have htime_step : 7 + ((a * n * 17 + 4) + (3 + ((n * 5 + 4) + (3 + ((a * n * 7 + 4) +
      (halvingLoopTime T a n chunk p K steps + (isoTime T a n chunk q K + 1))))))) ≤
      brStepTime T a n chunk p q K steps := by
    unfold brStepTime; omega
  let s0 := x.set (wReg r 27) 0
  have hs0_ex : ExecWithin (B := .standard) w (.op (.const (wReg r 27) 0)) x s0 1 :=
    execConst (hfit.of_le (Nat.zero_le _))
  let Inv : ℕ → Data (r + 64) → Prop := fun rd s ↦
    (∀ l : Fin 42, l ≠ 27 → l ≠ 28 → ¬ (30 ≤ l.val ∧ l.val ≤ 38) →
      s.regs (wReg r l) = x.regs (wReg r l)) ∧
    WitnessMatAt (bucketRounds A B p q K steps t hp_pos C₀ rd W) baseW s.mem ∧
    (∀ addr, bC0 ≤ addr → addr < bC0 + a * n → s.mem addr = x.mem addr) ∧
    (∀ addr, ¬ (baseW ≤ addr ∧ addr < baseW + a * n) →
      ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) → s.mem addr = x.mem addr)
  obtain ⟨z, hz_ex, hzP, _⟩ := ExecWithin.loop_count (w := w) (N := rounds)
    (T := brStepTime T a n chunk p q K steps) (index := wReg r 27) (limit := wReg r 23)
    (body := brStepBody mm) (x := s0) Inv
    (fun s hs ↦ (hs.1 23 (by decide) (by decide) (by omega)).trans hRds_reg)
    (fun s hs hrd_lt ↦ by
      set rd := s.regs (wReg r 27) with hrd_eq
      set Wcur := bucketRounds A B p q K steps t hp_pos C₀ rd W
      have hs_f : WitnessFrame a n baseA baseB baseW baseScr chunk s :=
        hf.of_agree (fun l hl ↦ hs.1 l (by intro h; subst h; omega) (by intro h; subst h; omega)
          (by omega))
      have hs_Lo : s.regs (wReg r 25) = 2 ^ t :=
        (hs.1 25 (by decide) (by decide) (by omega)).trans hLo_reg
      have hs_Hi : s.regs (wReg r 26) = 2 ^ (t + 1) :=
        (hs.1 26 (by decide) (by decide) (by omega)).trans hHi_reg
      -- Step 1: initActiveCode -> bAct
      obtain ⟨q1, hq1_ex, hq1_0, hq1_1, hq1_2, hq1_3, hq1_4, hq1_5, hq1_6, hq1_mem, hq1_reg⟩ :=
        exec_prepInitActive hs_f hs_Lo hs_Hi
      have hq1_C0 : MatAt C₀ bC0 (q1.comap (embedCallee r 14 (by omega))).mem := fun i j ↦ by
        dsimp only [Data.comap]
        have hin := fin_mat_addr_in (base := bC0) i j
        rw [hq1_mem, hs.2.2.1 _ hin.1 hin.2]; exact hC0 i j
      obtain ⟨q2, hq2_ex, ⟨hq2_Act, hq2_fr⟩, hq2_reg⟩ := ExecWithin.rename_post
        (embedCallee_injective r 14 (by omega))
        (initActiveCode_spec (a := a) (n := n) (lo := 2 ^ t) (hi := 2 ^ (t + 1)) (w := w)
          Wcur C₀ baseW bC0 bAct hd_actW hd_actC0 hfit_ia
          (x := q1.comap (embedCallee r 14 (by omega)))
          hq1_0 hq1_1 hq1_2 hq1_3 hq1_4 hq1_5 hq1_6 (hq1_mem ▸ hs.2.1) hq1_C0)
      dsimp only [Data.comap] at hq2_Act hq2_fr
      have hq2_w : ∀ l : Fin 42, q2.regs (wReg r l) = s.regs (wReg r l) := fun l ↦
        (hq2_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)).trans (hq1_reg l)
      have hq2_f : WitnessFrame a n baseA baseB baseW baseScr chunk q2 :=
        hs_f.of_agree (fun l _ ↦ hq2_w l)
      -- Step 2: fillBlockCode (baseScr, n, 1) -> MaskAt (fun _ ↦ true)
      obtain ⟨q3, hq3_ex, hq3_0, hq3_1, hq3_2, hq3_mem, hq3_reg⟩ :=
        exec_prepFillBlock hq2_f.hBaseU hq2_f.hN hq2_f.hOne
      obtain ⟨q4, hq4_ex, ⟨hq4_fill, hq4_fr⟩, hq4_reg⟩ := ExecWithin.rename_post
        (embedCallee_injective r 8 (by omega))
        (fillBlockCode_spec (dst := baseScr) (len := n) (val := 1) (w := w) hfit_fb
          (x := q3.comap (embedCallee r 8 (by omega))) hq3_0 hq3_1 hq3_2)
      dsimp only [Data.comap] at hq4_fill hq4_fr
      have hq4_U : MaskAt (fun _ : Fin n ↦ true) baseScr q4.mem := fun k ↦ by
        simpa using hq4_fill k.val k.isLt
      have hq4_w : ∀ l : Fin 42, q4.regs (wReg r l) = s.regs (wReg r l) := fun l ↦
        (hq4_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)).trans ((hq3_reg l).trans (hq2_w l))
      have hq4_f : WitnessFrame a n baseA baseB baseW baseScr chunk q4 :=
        hs_f.of_agree (fun l _ ↦ hq4_w l)
      -- Step 3: copyBlockCode (bC0 -> bC, len a * n)
      obtain ⟨q5, hq5_ex, hq5_0, hq5_1, hq5_2, hq5_mem, hq5_reg⟩ :=
        exec_prepCopyBlock hq4_f.hBaseC0 hq4_f.hBaseC hq4_f.hSz
      obtain ⟨q6, hq6_ex, ⟨hq6_cp, hq6_fr⟩, hq6_reg⟩ := ExecWithin.rename_post
        (embedCallee_injective r 8 (by omega))
        (copyBlockCode_spec (src := bC0) (dst := bC) (len := a * n) (w := w)
          hd_cC0 hfit_cp (x := q5.comap (embedCallee r 8 (by omega))) hq5_0 hq5_1 hq5_2)
      dsimp only [Data.comap] at hq6_cp hq6_fr
      have hq6_w : ∀ l : Fin 42, q6.regs (wReg r l) = s.regs (wReg r l) := fun l ↦
        (hq6_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)).trans ((hq5_reg l).trans (hq4_w l))
      have hq6_f : WitnessFrame a n baseA baseB baseW baseScr chunk q6 :=
        hs_f.of_agree (fun l _ ↦ hq6_w l)
      have hq6_keep : ∀ addr, ¬ (baseScr ≤ addr ∧ addr < baseScr + n) →
          ¬ (bC ≤ addr ∧ addr < bC + a * n) → ¬ (bAct ≤ addr ∧ addr < bAct + a * n) →
          q6.mem addr = s.mem addr := fun addr h1 h2 h3 ↦ by
        rw [hq6_fr addr h2, hq5_mem, hq4_fr addr h1, hq3_mem, hq2_fr addr h3, hq1_mem]
      have hq6_C : MatAt C₀ bC q6.mem := fun i j ↦ by
        have hin := fin_mat_addr_in (base := 0) i j
        rw [Nat.add_assoc, hq6_cp _ (by omega), hq5_mem, hq4_fr _ (by omega), hq3_mem,
          hq2_fr _ (by omega), hq1_mem, hs.2.2.1 _ (by omega) (by omega), ← Nat.add_assoc]
        exact hC0 i j
      have hq6_U : MaskAt (fun _ : Fin n ↦ true) baseScr q6.mem := fun k ↦ by
        have hk := k.isLt
        rw [hq6_fr _ (by omega), hq5_mem]; exact hq4_U k
      have hq6_Act : ActiveAt ((Finset.univ : Finset (Fin a × Fin n)).filter fun ij ↦
          (Wcur ij.1 ij.2).isNone && decide (2 ^ t ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t + 1)))
          bAct q6.mem := fun i j ↦ by
        have hin := fin_mat_addr_in (base := bAct) i j
        rw [hq6_fr _ (by omega), hq5_mem, hq4_fr _ (by omega), hq3_mem]
        exact hq2_Act i j
      have hq6_A : BoolMatAt A baseA q6.mem := fun i k ↦ by
        have hin := fin_mat_addr_in (base := baseA) i k
        rw [hq6_keep _ (fun h ↦ hd.hSA.not_mem_of_mem ⟨by omega, by omega⟩ hin)
          (fun h ↦ hd.hSA.not_mem_of_mem ⟨by omega, by omega⟩ hin)
          (fun h ↦ hd.hSA.not_mem_of_mem ⟨by omega, by omega⟩ hin),
          hs.2.2.2 _ (fun h ↦ hd.hWA.not_mem_of_mem h hin) (fun h ↦ hd.hSA.not_mem_of_mem h hin)]
        exact hA i k
      have hq6_B : BoolMatAt B baseB q6.mem := fun k j ↦ by
        have hin := fin_mat_addr_in (base := baseB) k j
        rw [hq6_keep _ (fun h ↦ hd.hSB.not_mem_of_mem ⟨by omega, by omega⟩ hin)
          (fun h ↦ hd.hSB.not_mem_of_mem ⟨by omega, by omega⟩ hin)
          (fun h ↦ hd.hSB.not_mem_of_mem ⟨by omega, by omega⟩ hin),
          hs.2.2.2 _ (fun h ↦ hd.hWB.not_mem_of_mem h hin) (fun h ↦ hd.hSB.not_mem_of_mem h hin)]
        exact hB k j
      -- Step 4: halvingLoopCode mm
      let act := (Finset.univ : Finset (Fin a × Fin n)).filter fun ij ↦
        (Wcur ij.1 ij.2).isNone && decide (2 ^ t ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < 2 ^ (t + 1))
      obtain ⟨q7, hq7_ex, hq7_U, _, _, hq7_reg, hq7_c0, hq7_out⟩ :=
        halvingLoopCode_spec mm hn rfl rfl hp_pos hsteps_le hchunk1 hchunk_le A B (fun _ ↦ true) C₀
          hC0_bd act baseA baseB baseW baseScr hd hfit hq6_f
          ((hq6_w 19).trans ((hs.1 19 (by decide) (by decide) (by omega)).trans hK_reg))
          ((hq6_w 20).trans ((hs.1 20 (by decide) (by decide) (by omega)).trans hP_reg))
          ((hq6_w 29).trans ((hs.1 29 (by decide) (by decide) (by omega)).trans hLim_reg))
          hq6_A hq6_B hq6_U hq6_C hq6_Act
      have hq7_f : WitnessFrame a n baseA baseB baseW baseScr chunk q7 :=
        hq6_f.of_agree (fun l hl ↦ hq7_reg l (by intro h; subst h; omega) (by omega))
      have hq7_A : BoolMatAt A baseA q7.mem := fun i k ↦ by
        rw [hq7_out _ (fun h ↦ hd.hSA.not_mem_of_mem h (fin_mat_addr_in i k))]; exact hq6_A i k
      have hq7_B : BoolMatAt B baseB q7.mem := fun k j ↦ by
        rw [hq7_out _ (fun h ↦ hd.hSB.not_mem_of_mem h (fin_mat_addr_in k j))]; exact hq6_B k j
      have hq7_W : WitnessMatAt Wcur baseW q7.mem := fun i j ↦ by
        have hin := fin_mat_addr_in (base := baseW) i j
        rw [hq7_out _ (fun h ↦ hd.hSW.not_mem_of_mem h hin),
          hq6_keep _ (fun h ↦ hd.hSW.not_mem_of_mem ⟨by omega, by omega⟩ hin)
            (fun h ↦ hd.hSW.not_mem_of_mem ⟨by omega, by omega⟩ hin)
            (fun h ↦ hd.hSW.not_mem_of_mem ⟨by omega, by omega⟩ hin)]
        exact hs.2.1 i j
      -- Step 5: isolateCode mm
      obtain ⟨q8, hq8_ex, hq8_W, hq8_reg, _, hq8_c0, _, hq8_out⟩ :=
        isolateCode_spec mm hn hchunk1 hchunk_le A B
          (halvingLoop A B p K hp_pos steps (fun _ ↦ true) C₀ act).1 Wcur
          baseA baseB baseW baseScr hd hfit hq7_f
          ((hq7_reg 19 (by decide) (by omega)).trans
            ((hq6_w 19).trans ((hs.1 19 (by decide) (by decide) (by omega)).trans hK_reg)))
          ((hq7_reg 21 (by decide) (by omega)).trans
            ((hq6_w 21).trans ((hs.1 21 (by decide) (by decide) (by omega)).trans hQ_reg)))
          hq7_A hq7_B hq7_U hq7_W
      -- Step 6: rRd ← rRd + rOne
      let q9 := q8.set (wReg r 27) (rd + 1)
      have hq9_ex : ExecWithin (B := .standard) w
          (.op (.bin .add (wReg r 27) (wReg r 27) (wReg r 17))) q8 q9 1 :=
        execBin (by
          rw [BinOp.eval, hq8_reg 27 (by decide) (by decide), hq7_reg 27 (by decide) (by omega),
            hq6_w 27, hrd_eq.symm, hq8_reg 17 (by decide) (by decide),
            hq7_reg 17 (by decide) (by omega), hq6_w 17, hs_f.hOne])
          (fits_witness_linear hfit (by omega))
      have hbr_succ := bucketRounds_step_comm A B p q K steps t hp_pos C₀ rd W
      refine ⟨q9,
        (hq1_ex.seq (hq2_ex.seq (hq3_ex.seq (hq4_ex.seq (hq5_ex.seq (hq6_ex.seq (hq7_ex.seq
          (hq8_ex.seq hq9_ex)))))))).mono htime_step,
        ⟨fun l hl1 hl2 hl3 ↦ ?_, hbr_succ ▸ hq8_W, fun addr hlo hhi ↦ ?_,
          fun addr hw hsc ↦ ?_⟩, by simp [q9]⟩
      · have hn27 : wReg r l ≠ wReg r 27 := fun h ↦ hl1 (wReg_eq_iff.mp h)
        have hn37 : l ≠ 37 := fun h ↦ hl3 (by subst h; omega)
        have hn38 : l ≠ 38 := fun h ↦ hl3 (by subst h; omega)
        simp only [q9, Data.set_regs, Function.update_of_ne hn27,
          hq8_reg l hn37 hn38, hq7_reg l hl2 (by omega), hq6_w l]
        exact hs.1 l hl1 hl2 hl3
      · have hhi' : addr < baseScr + 2 * n + 2 * (a * n) := by dsimp only [bC0] at hhi; omega
        rw [show q9.mem addr = q8.mem addr from rfl, hq8_c0 addr hlo hhi', hq7_c0 addr hlo hhi',
          hq6_keep addr (by omega) (by omega) (by omega)]
        exact hs.2.2.1 addr hlo hhi
      · rw [show q9.mem addr = q8.mem addr from rfl, hq8_out addr hw hsc, hq7_out addr hsc,
          hq6_keep addr (by omega) (by omega) (by omega)]
        exact hs.2.2.2 addr hw hsc)
    (by simp [s0])
    ⟨fun l hl1 _ _ ↦ by
        have hn27 : wReg r l ≠ wReg r 27 := fun h ↦ hl1 (wReg_eq_iff.mp h)
        simp only [s0, Data.set_regs, Function.update_of_ne hn27],
      by simpa [s0, bucketRounds_zero] using hW, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  refine ⟨z, (hs0_ex.seq hz_ex).mono ?_, hzP.2.1, hzP.1,
    fun addr hlo hhi ↦ hzP.2.2.1 addr hlo (by dsimp only [bC0] at hhi ⊢; omega), hzP.2.2.2⟩
  have h0 : s0.regs (wReg r 27) = 0 := by simp [s0]
  rw [h0, Nat.sub_zero]; unfold bucketRoundsTime; omega

/-- Monotonicity of `bucketRoundsTime` in the number of halving steps. -/
theorem bucketRoundsTime_mono_steps {T : ℕ → ℕ} {a n chunk p q K s₁ s₂ rounds : ℕ}
    (hs : s₁ ≤ s₂) :
    bucketRoundsTime T a n chunk p q K s₁ rounds ≤
      bucketRoundsTime T a n chunk p q K s₂ rounds := by
  unfold bucketRoundsTime brStepTime halvingLoopTime
  have h1 : s₁ * (hlStepTime T a n chunk p K + 2) ≤ s₂ * (hlStepTime T a n chunk p K + 2) :=
    Nat.mul_le_mul_right _ hs
  have h2 := Nat.mul_le_mul_left rounds (show
    (a * n * 17 + 4) + (n * 5 + 4) + (a * n * 7 + 4) +
      (s₁ * (hlStepTime T a n chunk p K + 2) + 3) + isoTime T a n chunk q K + 20 + 2 ≤
    (a * n * 17 + 4) + (n * 5 + 4) + (a * n * 7 + 4) +
      (s₂ * (hlStepTime T a n chunk p K + 2) + 3) + isoTime T a n chunk q K + 20 + 2 by omega)
  omega

/-- Polylogarithmic bound on `halvingLoopTime` in terms of `M * K ^ 14`. -/
theorem halvingLoopTime_le_polylog {T : ℕ → ℕ} {a n chunk p K M : ℕ}
    (hM1 : 1 ≤ M) (hK1 : 1 ≤ K) (han : a * n ≤ M) (ha : a ≤ M) (hn_le : n ≤ M)
    (hchT : (a + chunk - 1) / chunk * (T n + 14) ≤ 15 * M)
    (hbh : bestHalvingTime T a n chunk p K ≤ 2 ^ 45 * (M * K ^ 13)) :
    halvingLoopTime T a n chunk p K K ≤ 2 ^ 46 * (M * K ^ 14) := by
  have hM_le_MK : M ≤ M * K := Nat.le_mul_of_pos_right M hK1
  have hnK_le : n * K ≤ M * K := Nat.mul_le_mul_right K hn_le
  have hMK1 : 1 ≤ M * K := Nat.mul_pos hM1 hK1
  have ha13 : a * (n * 13 + 8) ≤ 21 * M := by
    have : a * (n * 13 + 8) = 13 * (a * n) + 8 * a := by ring
    omega
  unfold halvingLoopTime hlStepTime
  have hK13 : M * K ≤ M * K ^ 13 :=
    Nat.mul_le_mul_left M (by simpa using Nat.pow_le_pow_right hK1 (show 1 ≤ 13 by decide))
  have hrem : (n * (K * 11 + 33) + 4) + (n * 7 + 4) + (a * (n * 13 + 8) + 6) +
      ((a + chunk - 1) / chunk * (T n + 14) + 3) + (a * n * 27 + 10) + (a * n * 7 + 4) + 40 + 2 ≤
      300 * (M * K) := by
    have h1 : n * (K * 11 + 33) ≤ 44 * (M * K) := by
      have : n * (K * 11 + 33) = 11 * (n * K) + 33 * n := by ring
      omega
    omega
  have hstep_le : bestHalvingTime T a n chunk p K + (n * (K * 11 + 33) + 4) + (n * 7 + 4) +
      (a * (n * 13 + 8) + 6) + ((a + chunk - 1) / chunk * (T n + 14) + 3) +
      (a * n * 27 + 10) + (a * n * 7 + 4) + 40 + 2 ≤ (2 ^ 45 + 300) * (M * K ^ 13) := by
    have hrem13 := le_trans hrem (Nat.mul_le_mul_left 300 hK13)
    calc _ = bestHalvingTime T a n chunk p K + ((n * (K * 11 + 33) + 4) + (n * 7 + 4) +
          (a * (n * 13 + 8) + 6) + ((a + chunk - 1) / chunk * (T n + 14) + 3) +
          (a * n * 27 + 10) + (a * n * 7 + 4) + 40 + 2) := by ring
      _ ≤ 2 ^ 45 * (M * K ^ 13) + 300 * (M * K ^ 13) := Nat.add_le_add hbh hrem13
      _ = (2 ^ 45 + 300) * (M * K ^ 13) := by ring
  have hK14 : 1 ≤ M * K ^ 14 := Nat.mul_pos hM1 (one_le_pow₀ hK1)
  calc K * (bestHalvingTime T a n chunk p K + (n * (K * 11 + 33) + 4) + (n * 7 + 4) +
          (a * (n * 13 + 8) + 6) + ((a + chunk - 1) / chunk * (T n + 14) + 3) +
          (a * n * 27 + 10) + (a * n * 7 + 4) + 40 + 2) + 3
      ≤ K * ((2 ^ 45 + 300) * (M * K ^ 13)) + 3 * (M * K ^ 14) :=
        Nat.add_le_add (Nat.mul_le_mul_left K hstep_le) (Nat.le_mul_of_pos_right 3 hK14)
    _ = (2 ^ 45 + 303) * (M * K ^ 14) := by ring
    _ ≤ 2 ^ 46 * (M * K ^ 14) := Nat.mul_le_mul_right _ (by norm_num)

/-- Polylogarithmic bound on `bucketRoundsTime + 10` in terms of `M * K ^ 15`. -/
theorem bucketRoundsTime_add_ten_le_polylog {T : ℕ → ℕ} {a n chunk p q K rounds M : ℕ}
    (hM1 : 1 ≤ M) (hK1 : 1 ≤ K) (han : a * n ≤ M) (hn_le : n ≤ M) (hrds_le : rounds ≤ 2 * K)
    (hiso : isoTime T a n chunk q K ≤ 2 ^ 43 * (M * K ^ 9))
    (hhl : halvingLoopTime T a n chunk p K K ≤ 2 ^ 46 * (M * K ^ 14)) :
    bucketRoundsTime T a n chunk p q K K rounds + 10 ≤ 2 ^ 49 * (M * K ^ 15) := by
  unfold bucketRoundsTime brStepTime
  have hiso14 : isoTime T a n chunk q K ≤ 2 ^ 43 * (M * K ^ 14) :=
    le_trans hiso (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left M
      (Nat.pow_le_pow_right hK1 (by decide))))
  have hM14 : M ≤ M * K ^ 14 := Nat.le_mul_of_pos_right M (one_le_pow₀ hK1)
  have h14 : 1 ≤ M * K ^ 14 := Nat.mul_pos hM1 (one_le_pow₀ hK1)
  have hsmall : (a * n * 17 + 4) + (n * 5 + 4) + (a * n * 7 + 4) + 20 + 2 ≤
      100 * (M * K ^ 14) := by omega
  have hstep_le : (a * n * 17 + 4) + (n * 5 + 4) + (a * n * 7 + 4) +
      halvingLoopTime T a n chunk p K K + isoTime T a n chunk q K + 20 + 2 ≤
      2 ^ 47 * (M * K ^ 14) := by
    calc _ = ((a * n * 17 + 4) + (n * 5 + 4) + (a * n * 7 + 4) + 20 + 2) +
          halvingLoopTime T a n chunk p K K + isoTime T a n chunk q K := by ring
      _ ≤ 100 * (M * K ^ 14) + 2 ^ 46 * (M * K ^ 14) + 2 ^ 43 * (M * K ^ 14) :=
          Nat.add_le_add (Nat.add_le_add hsmall hhl) hiso14
      _ = (100 + 2 ^ 46 + 2 ^ 43) * (M * K ^ 14) := by ring
      _ ≤ 2 ^ 47 * (M * K ^ 14) := Nat.mul_le_mul_right _ (by norm_num)
  have h15 : 1 ≤ M * K ^ 15 := Nat.mul_pos hM1 (one_le_pow₀ hK1)
  calc rounds * ((a * n * 17 + 4) + (n * 5 + 4) + (a * n * 7 + 4) +
          halvingLoopTime T a n chunk p K K + isoTime T a n chunk q K + 20 + 2) + 3 + 10
      = rounds * ((a * n * 17 + 4) + (n * 5 + 4) + (a * n * 7 + 4) +
          halvingLoopTime T a n chunk p K K + isoTime T a n chunk q K + 20 + 2) + 13 := by ring
    _ ≤ (2 * K) * (2 ^ 47 * (M * K ^ 14)) + 13 * (M * K ^ 15) :=
        Nat.add_le_add (Nat.mul_le_mul hrds_le hstep_le) (Nat.le_mul_of_pos_right 13 h15)
    _ = (2 ^ 48 + 13) * (M * K ^ 15) := by ring
    _ ≤ 2 ^ 49 * (M * K ^ 15) := Nat.mul_le_mul_right _ (by norm_num)

end BucketRounds

end Papers.arxiv_2606_25612
