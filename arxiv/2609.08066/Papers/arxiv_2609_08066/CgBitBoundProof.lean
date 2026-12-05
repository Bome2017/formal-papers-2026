module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_08066.CgBitBoundCircuit

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Precision Conjugate Gradient Forward Error, Stopping Margin, and Backward-Error Theorem

This module proves the finite-precision conjugate gradient trajectory error induction, the
independent true-residual stopping-test perturbation and acceptance margin bounds, and the main
sufficient-precision backward-error theorem (`\label{thm:cg-bit-bound}`) for Algorithm 2
(`testedCgRun`) in `arXiv:2609.08066` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2609.08066».cg_init_error`, `Papers.«arxiv-2609.08066».cg_step_error`,
  `Papers.«arxiv-2609.08066».cg_trajectory_error_before_good`.
- `Papers.«arxiv-2609.08066».cgSelectorCs_coeffs`,
  `Papers.«arxiv-2609.08066».abs_testedCgPhiHat_sub_testedCgPhi_le`.
- `Papers.«arxiv-2609.08066».exists_first_good_exactHscgIter`,
  `Papers.«arxiv-2609.08066».norm_exactHscgIter_good_D_floor`,
  `Papers.«arxiv-2609.08066».testedCgPhi_good_margin`.
- `Papers.«arxiv-2609.08066».cg_sufficient_precision_backward_error`.

## Source correspondence

- `main.tex` (`arXiv:2609.08066`), Section 5.2
  (`\label{thm:cg-bit-bound}`, `\label{eq:x-perturbation}`, `\label{eq:D-floor}`,
  `\label{eq:selector-certified-error}`, `\label{eq:selector-margin}`, `\label{eq:cg-eta-result}`):
  `cg_init_error`, `cg_step_error`, `cg_trajectory_error_before_good`,
  `abs_testedCgPhiHat_sub_testedCgPhi_le`, `norm_exactHscgIter_good_D_floor`,
  `testedCgPhi_good_margin`, `cg_sufficient_precision_backward_error`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08066

open FloatingPoint
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Forward error induction along stored Hestenes–Stiefel CG -/

section TrajectoryError

private lemma cgParamDelta_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {b : Fin n → ℝ} (hb : b ≠ 0) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    0 < cgParamDelta n A ε := by
  have hd_pos := (cgParamD_pos_and_le_one hA hb hε_pos hε_le).1
  have hε0_pos := cgDyadicTol_pos ε
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast one_le_n_of_ne_zero hb)
  rw [cgParamDelta_def]
  exact lt_min zero_lt_one (lt_min (by positivity) (by positivity))

private lemma cgParamDelta_le_min {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    cgParamDelta n A ε ≤ min 1 (cgParamD A ε / 2) := by
  rw [cgParamDelta_def]
  exact le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))

private lemma two_mul_sq_le_cgOpCount {n : ℕ} (hn : 1 ≤ n) : 2 * n ^ 2 ≤ cgOpCount n := by
  rw [cgOpCount_def]
  have h1 : 2 * n ^ 2 + n ≤ 2 * n ^ 3 + 13 * n ^ 2 := by nlinarith
  omega

private lemma init_depth_le_two_mul_sq {n : ℕ} (hn : 1 ≤ n) : n + 1 ≤ 2 * n ^ 2 := by nlinarith

private lemma step_depth_le {n : ℕ} (hn : 1 ≤ n) : 3 * n + 6 ≤ 2 * n ^ 2 + 11 * n - 1 := by
  have h1 : 3 * n + 7 ≤ 2 * n ^ 2 + 11 * n := by nlinarith
  omega

private lemma exactHscgIter_res_ne_zero_of_bad {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x0 : Fin n → ℝ} {ε : ℝ} (hb_lo : 1 / 2 ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) {i : ℕ}
    (hbad : (cgDyadicTol ε / 4) * ‖A‖ *
        ‖(WithLp.toLp 2 (exactHscgIter A b x0 i).1 : EuclideanSpace ℝ (Fin n))‖ <
      ‖(WithLp.toLp 2 (exactHscgIter A b x0 i).2.1 : EuclideanSpace ℝ (Fin n))‖) :
    (exactHscgIter A b x0 i).2.1 ≠ 0 := by
  intro h0
  have hq := cgParamQ_lt_norm_exactHscgIter_res hb_lo hε_pos hε_le hbad
  rw [h0] at hq
  simp [cgParamQ_def] at hq
  linarith [cgDyadicTol_pos ε]

private lemma norm_exactHscgIter_res_next_sum_sq_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {b x0 : Fin n → ℝ} (hb : b ≠ 0)
    (hb_hi : ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖ ≤ 1) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (i : ℕ) :
    (∑ k : Fin n, |(exactHscgIter A b x0 (i + 1)).2.1 k *
        (exactHscgIter A b x0 (i + 1)).2.1 k|) ≤ cgParamU A b x0 ε := by
  have hn : Nonempty (Fin n) := ⟨⟨0, one_le_n_of_ne_zero hb⟩⟩
  have hκ : 0 ≤ Matrix.l2CondNumber A := Matrix.l2CondNumber_nonneg A
  have hd_pos := (cgParamD_pos_and_le_one hA hb hε_pos hε_le).1
  have hχ : 0 ≤ cgChi A b x0 := le_trans zero_le_one (one_le_cgChi A b x0)
  have hP : 0 ≤ cgParamP A b x0 := by rw [cgParamP_def]; positivity
  have hG : 0 ≤ cgParamG A := by rw [cgParamG_def]; exact hκ
  have hrNext := norm_exactHscgIter_res_le_cgParamR hA hb hb_hi x0 (i + 1)
  rw [sum_abs_mul_self_eq_norm_sq]
  calc ‖(WithLp.toLp 2 (exactHscgIter A b x0 (i + 1)).2.1 : EuclideanSpace ℝ (Fin n))‖ ^ 2
      ≤ cgParamR A b x0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hrNext 2
    _ = Matrix.l2CondNumber A * cgChi A b x0 ^ 2 := by
        rw [cgParamR_def, mul_pow, Real.sq_sqrt hκ]
    _ ≤ cgParamU A b x0 ε := by
        rw [cgParamU_def]
        have : 0 ≤ 2 + (cgParamD A ε)⁻¹ := by positivity
        have : 0 ≤ 2 * Matrix.l2CondNumber A * (1 + cgChi A b x0) := by positivity
        have : 0 ≤ cgParamP A b x0 ^ 2 := sq_nonneg _
        have : 0 ≤ (2 * Matrix.l2CondNumber A + cgParamG A + 2) * cgParamP A b x0 := by positivity
        linarith

/-- Initialization error bound for `hscgInitRes` after `2 * n ^ 2` operations. -/
theorem cg_init_error {fl : ℝ → ℝ} {u ω : ℝ} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {b x0 : Fin n → ℝ} (hb : b ≠ 0) (hA_lo : 1 / 2 ≤ ‖A‖) (hA_hi : ‖A‖ ≤ 1)
    (hb_hi : ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖ ≤ 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hu : 0 ≤ u) (hω : 0 ≤ ω)
    (hRange : CgRangeAssumption fl u ω A b x0 ε)
    (hDelta : circuitErr (cgParamC A b x0 ε) (u + ω) (cgOpCount n) ≤ cgParamDelta n A ε) :
    let r0 := hscgInitRes fl (Equiv.refl (Fin n)) A b x0
    let C := cgParamC A b x0 ε
    (∀ k : Fin n, |x0 k - (exactHscgIter A b x0 0).1 k| ≤ circuitErr C (u + ω) (2 * n ^ 2)) ∧
    (∀ k : Fin n, |r0 k - (exactHscgIter A b x0 0).2.1 k| ≤ circuitErr C (u + ω) (2 * n ^ 2)) ∧
    (∀ k : Fin n, |r0 k - (exactHscgIter A b x0 0).2.2 k| ≤
      circuitErr C (u + ω) (2 * n ^ 2)) := by
  dsimp only
  set U := cgParamU A b x0 ε
  set C := cgParamC A b x0 ε
  set r0 := hscgInitRes fl (Equiv.refl (Fin n)) A b x0
  have hn : 1 ≤ n := one_le_n_of_ne_zero hb
  have hU : 0 ≤ U := le_trans (by norm_num) (two_le_cgParamU hA x0 hb hε_pos hε_le)
  have hρ : 0 ≤ u + ω := add_nonneg hu hω
  obtain ⟨hC2, hCmul, hH_add, hH_mul, _, hρ_add, hρ_mul⟩ :=
    cgParamC_coeffs hA x0 hb hε_pos hε_le hu hω
  have hfl := (cgRangeAssumption_iff _ _ _ _ _ _ _).mp hRange |>.2.2.2.2.2.2
  have hE_le : ∀ s : ℕ, s ≤ cgOpCount n → circuitErr C (u + ω) s ≤ 1 := fun s hs ↦
    (circuitErr_mono (by linarith) hρ hs).trans
      (hDelta.trans ((cgParamDelta_le_min A ε).trans (min_le_left _ _)))
  have hn_le_sq : 0 + n ≤ 2 * n ^ 2 := by nlinarith
  have hEn : circuitErr C (u + ω) (0 + n) ≤ 1 :=
    hE_le (0 + n) (hn_le_sq.trans (two_mul_sq_le_cgOpCount hn))
  obtain ⟨hsum, hA_U, hx0_U, hb_U, hAx0_U⟩ :=
    exactHscgIter_zero_mulVec_bounds hA hb hA_lo hA_hi hb_hi x0 hε_pos hε_le
  have hAx0 : ∀ k : Fin n, |flMulVecOp fl A x0 k - (A *ᵥ x0) k| ≤ circuitErr C (u + ω) n := by
    simpa only [zero_add] using
      flMulVecOp_circuit_err hu hρ hU hC2 hCmul hH_add hH_mul hρ_add hρ_mul hfl hn
        A x0 x0 0 hEn hsum hA_U hx0_U
        (fun r c ↦ by rw [sub_self, abs_zero]; exact circuitErr_nonneg (by linarith) hρ 0)
        (fun c ↦ by rw [sub_self, abs_zero]; exact circuitErr_nonneg (by linarith) hρ 0)
  have hr0_err : ∀ k : Fin n, |r0 k - (b - A *ᵥ x0) k| ≤ circuitErr C (u + ω) (n + 1) := by
    intro k
    have hr0k : r0 k = fl (b k - flMulVecOp fl A x0 k) := by
      simp [r0, hscgInitRes_def, flSubVecOp_apply]
    have hb0 : |b k - b k| ≤ circuitErr C (u + ω) n := by
      rw [sub_self, abs_zero]; exact circuitErr_nonneg (by linarith : 0 ≤ C) hρ n
    rw [hr0k, Pi.sub_apply, circuitErr_succ]
    exact (abs_fl_sub_circuit_step hu hC2 hH_add hρ_add hfl (hb_U k) (hAx0_U k) hb0 (hAx0 k)
      (by simpa only [zero_add] using hEn)).2
  have hmono : circuitErr C (u + ω) (n + 1) ≤ circuitErr C (u + ω) (2 * n ^ 2) :=
    circuitErr_mono (by linarith) hρ (init_depth_le_two_mul_sq hn)
  have hnn : 0 ≤ circuitErr C (u + ω) (2 * n ^ 2) := circuitErr_nonneg (by linarith) hρ _
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [exactHscgIter_zero, sub_self, abs_zero]; exact hnn
  · rw [exactHscgIter_zero]; exact (hr0_err k).trans hmono
  · rw [exactHscgIter_zero]; exact (hr0_err k).trans hmono

/-- One-step forward error propagation and positive stored denominators along `hscgStepRaw` before
the first accurate exact iterate (`\label{eq:circuit-step}`). -/
theorem cg_step_error {fl : ℝ → ℝ} {u ω : ℝ} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {b x0 : Fin n → ℝ} (hb : b ≠ 0) (hA_lo : 1 / 2 ≤ ‖A‖) (hA_hi : ‖A‖ ≤ 1)
    (hb_lo : 1 / 2 ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖)
    (hb_hi : ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖ ≤ 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hu : 0 ≤ u) (hω : 0 ≤ ω)
    (hRange : CgRangeAssumption fl u ω A b x0 ε)
    (hDelta : circuitErr (cgParamC A b x0 ε) (u + ω) (cgOpCount n) ≤ cgParamDelta n A ε)
    {i t : ℕ} (ht : t + (2 * n ^ 2 + 11 * n - 1) ≤ cgOpCount n)
    (hbad : ∀ m ≤ i,
      (cgDyadicTol ε / 4) * ‖A‖ *
        ‖(WithLp.toLp 2 (exactHscgIter A b x0 m).1 : EuclideanSpace ℝ (Fin n))‖ <
      ‖(WithLp.toLp 2 (exactHscgIter A b x0 m).2.1 : EuclideanSpace ℝ (Fin n))‖)
    {xHat rHat pHat : Fin n → ℝ}
    (hxHat : ∀ k : Fin n, |xHat k - (exactHscgIter A b x0 i).1 k| ≤
      circuitErr (cgParamC A b x0 ε) (u + ω) t)
    (hrHat : ∀ k : Fin n, |rHat k - (exactHscgIter A b x0 i).2.1 k| ≤
      circuitErr (cgParamC A b x0 ε) (u + ω) t)
    (hpHat : ∀ k : Fin n, |pHat k - (exactHscgIter A b x0 i).2.2 k| ≤
      circuitErr (cgParamC A b x0 ε) (u + ω) t) :
    let C := cgParamC A b x0 ε
    let sHat := hscgStepRaw fl (Equiv.refl (Fin n)) A xHat rHat pHat
    let sEx := exactHscgIter A b x0 (i + 1)
    let tNext := t + (2 * n ^ 2 + 11 * n - 1)
    cgParamD A ε / 2 ≤ flDotOp fl rHat rHat ∧
    cgParamD A ε / 2 ≤ flDotOp fl (flMulVecOp fl A pHat) pHat ∧
    (∀ k : Fin n, |sHat.1 k - sEx.1 k| ≤ circuitErr C (u + ω) tNext) ∧
    (∀ k : Fin n, |sHat.2.1 k - sEx.2.1 k| ≤ circuitErr C (u + ω) tNext) ∧
    (∀ k : Fin n, |sHat.2.2 k - sEx.2.2 k| ≤ circuitErr C (u + ω) tNext) := by
  dsimp only
  set U := cgParamU A b x0 ε
  set d := cgParamD A ε
  set C := cgParamC A b x0 ε
  set xi := (exactHscgIter A b x0 i).1
  set ri := (exactHscgIter A b x0 i).2.1
  set pi := (exactHscgIter A b x0 i).2.2
  set qi := A *ᵥ pi
  set ai := exactHscgAlpha A ri pi
  set bi := exactHscgBeta A ri pi
  set sEx := exactHscgIter A b x0 (i + 1)
  have hn : 1 ≤ n := one_le_n_of_ne_zero hb
  have hU1 : 1 ≤ U := le_trans one_le_two (two_le_cgParamU hA x0 hb hε_pos hε_le)
  have hU0 : 0 ≤ U := by linarith
  obtain ⟨hd_pos, hd1⟩ := cgParamD_pos_and_le_one hA hb hε_pos hε_le
  have hρ : 0 ≤ u + ω := add_nonneg hu hω
  obtain ⟨hC2, hCmul, hH_add, hH_mul, hH_div, hρ_add, hρ_mul⟩ :=
    cgParamC_coeffs hA x0 hb hε_pos hε_le hu hω
  have hfl := (cgRangeAssumption_iff _ _ _ _ _ _ _).mp hRange |>.2.2.2.2.2.2
  have hE_le : ∀ s : ℕ, s ≤ t + (2 * n ^ 2 + 11 * n - 1) →
      circuitErr C (u + ω) s ≤ min 1 (d / 2) := fun s hs ↦
    (circuitErr_mono (by linarith) hρ (hs.trans ht)).trans
      (hDelta.trans (cgParamDelta_le_min A ε))
  have hE1 : ∀ s : ℕ, s ≤ t + (2 * n ^ 2 + 11 * n - 1) → circuitErr C (u + ω) s ≤ 1 :=
    fun s hs ↦ (hE_le s hs).trans (min_le_left _ _)
  have hEd : ∀ s : ℕ, s ≤ t + (2 * n ^ 2 + 11 * n - 1) → circuitErr C (u + ω) s ≤ d / 2 :=
    fun s hs ↦ (hE_le s hs).trans (min_le_right _ _)
  have hstep_depth := step_depth_le hn
  have hmono : ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → circuitErr C (u + ω) s₁ ≤ circuitErr C (u + ω) s₂ :=
    fun h ↦ circuitErr_mono (by linarith) hρ h
  obtain ⟨hsum_Api, hsum_rr, hsum_qp, hxi_U, hri_U, hpi_U, hqi_U, -, hrr_U, hqp_U,
      hai_U, hbi_U, haipi_U, haiqi_U, hbipi_U⟩ :=
    exactHscgIter_step_bounds hA hb hA_lo hA_hi hb_lo hb_hi hε_pos hε_le hbad
  obtain ⟨-, -, -, -, hd_pAp, hd_rr⟩ :=
    exactHscgIter_step_and_divisor_bounds hA hb hA_lo hb_lo hb_hi hε_pos hε_le hbad
  have hri_ne : ri ≠ 0 := exactHscgIter_res_ne_zero_of_bad hb_lo hε_pos hε_le (hbad i le_rfl)
  have hsEx_eq : sEx = exactHscgStepRaw A xi ri pi := by
    rw [show sEx = exactHscgIter A b x0 (i + 1) from rfl, exactHscgIter_succ,
      exactHscgStep_of_ne_zero A xi pi hri_ne]
  have hxNext_eq : ∀ k : Fin n, sEx.1 k = xi k + ai * pi k := fun k ↦ by
    rw [hsEx_eq, exactHscgStepRaw_fst]; rfl
  have hrNext_eq : ∀ k : Fin n, sEx.2.1 k = ri k - ai * qi k := fun k ↦ by
    rw [hsEx_eq, exactHscgStepRaw_snd_fst]; rfl
  have hpNext_eq : ∀ k : Fin n, sEx.2.2 k = sEx.2.1 k + bi * pi k := fun k ↦ by
    rw [hsEx_eq, exactHscgStepRaw_snd_snd, ← exactHscgStepRaw_snd_fst, ← hsEx_eq]; rfl
  have hsum_rNext : (∑ k : Fin n, |sEx.2.1 k * sEx.2.1 k|) ≤ U :=
    norm_exactHscgIter_res_next_sum_sq_le hA hb hb_hi hε_pos hε_le i
  have hrNext_U : ∀ k : Fin n, |sEx.2.1 k| ≤ U := fun k ↦ by
    have hk := (Finset.single_le_sum (fun m _ ↦ abs_nonneg (sEx.2.1 m * sEx.2.1 m))
      (Finset.mem_univ k)).trans hsum_rNext
    rw [abs_mul, ← sq] at hk
    by_cases h1 : |sEx.2.1 k| ≤ 1
    · exact h1.trans hU1
    · push Not at h1
      have hle : |sEx.2.1 k| ≤ |sEx.2.1 k| ^ 2 := by nlinarith
      exact hle.trans hk
  have hrNext_dot_U : |sEx.2.1 ⬝ᵥ sEx.2.1| ≤ U := by
    rw [dotProduct]; exact (Finset.abs_sum_le_sum_abs _ _).trans hsum_rNext
  set qHat := flMulVecOp fl A pHat
  set rrHat := flDotOp fl rHat rHat
  set qpHat := flDotOp fl qHat pHat
  set aHat := fl (rrHat / qpHat)
  set xHatNext := flAxpyOp fl aHat xHat pHat
  set rHatNext := flSubAxpyOp fl aHat rHat qHat
  set rNextDotHat := flDotOp fl rHatNext rHatNext
  set bHat := fl (rNextDotHat / rrHat)
  set pHatNext := flAxpyOp fl bHat rHatNext pHat
  have hqHat_err : ∀ k : Fin n, |qHat k - qi k| ≤ circuitErr C (u + ω) (t + n) :=
    flMulVecOp_circuit_err hu hρ hU0 hC2 hCmul hH_add hH_mul hρ_add hρ_mul hfl hn A pHat pi t
      (hE1 _ (by omega)) hsum_Api (fun r c ↦ ((abs_entry_le_opNorm A r c).trans hA_hi).trans
        (by linarith)) hpi_U
      (fun r c ↦ by rw [sub_self, abs_zero]; exact circuitErr_nonneg (by linarith) hρ t) hpHat
  have hrrHat_err : |rrHat - ri ⬝ᵥ ri| ≤ circuitErr C (u + ω) (t + n) :=
    flDotOp_circuit_err hu hρ hU0 hC2 hCmul hH_add hH_mul hρ_add hρ_mul hfl hn rHat ri rHat ri t
      (hE1 _ (by omega)) hsum_rr hri_U hri_U hrHat hrHat
  have hrrHat_lo : d / 2 ≤ rrHat := by
    have h1 := (abs_le.mp (hrrHat_err.trans (hEd _ (by omega)))).1
    linarith
  have hqpHat_err : |qpHat - qi ⬝ᵥ pi| ≤ circuitErr C (u + ω) (t + 2 * n) := by
    have hidx : t + n + n = t + 2 * n := by omega
    rw [← hidx]
    exact flDotOp_circuit_err hu hρ hU0 hC2 hCmul hH_add hH_mul hρ_add hρ_mul hfl hn qHat qi
      pHat pi (t + n) (hE1 _ (by omega)) hsum_qp hqi_U hpi_U hqHat_err
      (fun k ↦ (hpHat k).trans (hmono (by omega)))
  have hqpHat_lo : d / 2 ≤ qpHat := by
    have h1 := (abs_le.mp (hqpHat_err.trans (hEd _ (by omega)))).1
    linarith
  have haHat_err : |aHat - ai| ≤ circuitErr C (u + ω) (t + 2 * n + 1) := by
    rw [show aHat = fl (rrHat / qpHat) from rfl,
      show ai = (ri ⬝ᵥ ri) / (qi ⬝ᵥ pi) from exactHscgAlpha_def A ri pi, circuitErr_succ]
    have hdiv := (abs_fl_div_circuit_step hu hω hU1 hd_pos hd1 hH_div hfl hrr_U hd_pAp
      (hrrHat_err.trans (hmono (by omega))) hqpHat_err (hE_le _ (by omega))).2.2.2
    rwa [← cgParamC_def A b x0 ε] at hdiv
  have hxHatNext_err : ∀ k : Fin n, |xHatNext k - sEx.1 k| ≤
      circuitErr C (u + ω) (t + 2 * n + 3) := fun k ↦ by
    have hprod : |fl (aHat * pHat k) - ai * pi k| ≤ circuitErr C (u + ω) (t + 2 * n + 2) := by
      rw [circuitErr_succ]
      exact (abs_fl_mul_circuit_step hu hU0 hCmul hH_mul hρ_mul hfl hai_U (hpi_U k) haHat_err
        ((hpHat k).trans (hmono (by omega))) (hE1 _ (by omega))).2
    rw [show xHatNext k = fl (xHat k + fl (aHat * pHat k)) from flAxpyOp_apply _ _ _ _ _,
      hxNext_eq k, circuitErr_succ]
    exact (abs_fl_add_circuit_step hu hC2 hH_add hρ_add hfl (hxi_U k) (haipi_U k)
      ((hxHat k).trans (hmono (by omega))) hprod (hE1 _ (by omega))).2
  have hrHatNext_err : ∀ k : Fin n, |rHatNext k - sEx.2.1 k| ≤
      circuitErr C (u + ω) (t + 2 * n + 3) := fun k ↦ by
    have hprod : |fl (aHat * qHat k) - ai * qi k| ≤ circuitErr C (u + ω) (t + 2 * n + 2) := by
      rw [circuitErr_succ]
      exact (abs_fl_mul_circuit_step hu hU0 hCmul hH_mul hρ_mul hfl hai_U (hqi_U k) haHat_err
        ((hqHat_err k).trans (hmono (by omega))) (hE1 _ (by omega))).2
    rw [show rHatNext k = fl (rHat k - fl (aHat * qHat k)) from flSubAxpyOp_apply _ _ _ _ _,
      hrNext_eq k, circuitErr_succ]
    exact (abs_fl_sub_circuit_step hu hC2 hH_add hρ_add hfl (hri_U k) (haiqi_U k)
      ((hrHat k).trans (hmono (by omega))) hprod (hE1 _ (by omega))).2
  have hrNextDotHat_err : |rNextDotHat - sEx.2.1 ⬝ᵥ sEx.2.1| ≤
      circuitErr C (u + ω) (t + 3 * n + 3) := by
    have hidx : (t + 2 * n + 3) + n = t + 3 * n + 3 := by omega
    rw [← hidx]
    exact flDotOp_circuit_err hu hρ hU0 hC2 hCmul hH_add hH_mul hρ_add hρ_mul hfl hn rHatNext
      sEx.2.1 rHatNext sEx.2.1 (t + 2 * n + 3) (hE1 _ (by omega)) hsum_rNext hrNext_U hrNext_U
      hrHatNext_err hrHatNext_err
  have hbHat_err : |bHat - bi| ≤ circuitErr C (u + ω) (t + 3 * n + 4) := by
    have hr_vec : ri - ai • qi = sEx.2.1 := by ext k; exact (hrNext_eq k).symm
    have hbi_eq : bi = (sEx.2.1 ⬝ᵥ sEx.2.1) / (ri ⬝ᵥ ri) := by
      change exactHscgBeta A ri pi = _
      rw [exactHscgBeta_def, hr_vec]
    rw [show bHat = fl (rNextDotHat / rrHat) from rfl, hbi_eq, circuitErr_succ]
    have hdiv := (abs_fl_div_circuit_step hu hω hU1 hd_pos hd1 hH_div hfl hrNext_dot_U hd_rr
      hrNextDotHat_err (hrrHat_err.trans (hmono (by omega))) (hE_le _ (by omega))).2.2.2
    rwa [← cgParamC_def A b x0 ε] at hdiv
  have hpHatNext_err : ∀ k : Fin n, |pHatNext k - sEx.2.2 k| ≤
      circuitErr C (u + ω) (t + 3 * n + 6) := fun k ↦ by
    have hprod : |fl (bHat * pHat k) - bi * pi k| ≤ circuitErr C (u + ω) (t + 3 * n + 5) := by
      rw [circuitErr_succ]
      exact (abs_fl_mul_circuit_step hu hU0 hCmul hH_mul hρ_mul hfl hbi_U (hpi_U k) hbHat_err
        ((hpHat k).trans (hmono (by omega))) (hE1 _ (by omega))).2
    rw [show pHatNext k = fl (rHatNext k + fl (bHat * pHat k)) from flAxpyOp_apply _ _ _ _ _,
      hpNext_eq k, circuitErr_succ]
    exact (abs_fl_add_circuit_step hu hC2 hH_add hρ_add hfl (hrNext_U k) (hbipi_U k)
      ((hrHatNext_err k).trans (hmono (by omega))) hprod (hE1 _ (by omega))).2
  have hsHat_1 : (hscgStepRaw fl (Equiv.refl (Fin n)) A xHat rHat pHat).1 = xHatNext := by
    ext k; simp [hscgStepRaw_fst, hscgAlpha_def, xHatNext, aHat, rrHat, qpHat, qHat]
  have hsHat_21 : (hscgStepRaw fl (Equiv.refl (Fin n)) A xHat rHat pHat).2.1 = rHatNext := by
    ext k; simp [hscgStepRaw_snd_fst, hscgAlpha_def, rHatNext, aHat, rrHat, qpHat, qHat]
  have hsHat_22 : (hscgStepRaw fl (Equiv.refl (Fin n)) A xHat rHat pHat).2.2 = pHatNext := by
    ext k
    simp [hscgStepRaw_snd_snd, hscgBeta_def, hscgAlpha_def, pHatNext, bHat, rNextDotHat,
      rHatNext, aHat, rrHat, qpHat, qHat]
  refine ⟨hrrHat_lo, hqpHat_lo, ?_, ?_, ?_⟩
  · intro k; rw [hsHat_1]; exact (hxHatNext_err k).trans (hmono (by omega))
  · intro k; rw [hsHat_21]; exact (hrHatNext_err k).trans (hmono (by omega))
  · intro k; rw [hsHat_22]; exact (hpHatNext_err k).trans (hmono (by omega))

private lemma cg_res_ne_zero_of_err {n : ℕ} (hn : 1 ≤ n) {ε0 δ : ℝ} (hε0 : 0 < ε0)
    (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ ε0 / (20 * Real.sqrt n)) {rHat ri : Fin n → ℝ}
    (hq : ε0 / 10 < ‖(WithLp.toLp 2 ri : EuclideanSpace ℝ (Fin n))‖)
    (hrHat : ∀ k : Fin n, |rHat k - ri k| ≤ δ) : rHat ≠ 0 := by
  intro h0
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hsub : ‖(WithLp.toLp 2 (rHat - ri) : EuclideanSpace ℝ (Fin n))‖ ≤ ε0 / 20 := by
    calc ‖(WithLp.toLp 2 (rHat - ri) : EuclideanSpace ℝ (Fin n))‖
        ≤ Real.sqrt n * δ := norm_toLp_sub_le_sqrt_mul hδ_nn (fun k ↦ by simpa using hrHat k)
      _ ≤ Real.sqrt n * (ε0 / (20 * Real.sqrt n)) :=
          mul_le_mul_of_nonneg_left hδ_le hsqrt_pos.le
      _ = ε0 / 20 := by field_simp [hsqrt_pos.ne']
  have heq : (WithLp.toLp 2 (rHat - ri) : EuclideanSpace ℝ (Fin n)) =
      -(WithLp.toLp 2 ri : EuclideanSpace ℝ (Fin n)) := by
    apply WithLp.ofLp_injective 2; simp [h0]
  rw [heq, norm_neg] at hsub
  linarith

/-- Forward error, Euclidean perturbation (`\label{eq:x-perturbation}`), selector norm bound, and
positive stored denominators along `hscgIterRawFrom` through an index `j ≤ n` such that all exact
iterates strictly before `j` violate the stopping condition. -/
theorem cg_trajectory_error_before_good {fl : ℝ → ℝ} {u ω : ℝ} {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {b x0 : Fin n → ℝ} (hb : b ≠ 0)
    (hA_lo : 1 / 2 ≤ ‖A‖) (hA_hi : ‖A‖ ≤ 1)
    (hb_lo : 1 / 2 ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖)
    (hb_hi : ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖ ≤ 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hu : 0 ≤ u) (hω : 0 ≤ ω)
    (hRange : CgRangeAssumption fl u ω A b x0 ε)
    (hSmall1 : 2 * (u + ω) * cgParamC A b x0 ε ^ cgOpCount n ≤ cgParamDelta n A ε)
    {j : ℕ} (hj : j ≤ n)
    (hbad_lt : ∀ m < j,
      (cgDyadicTol ε / 4) * ‖A‖ *
        ‖(WithLp.toLp 2 (exactHscgIter A b x0 m).1 : EuclideanSpace ℝ (Fin n))‖ <
      ‖(WithLp.toLp 2 (exactHscgIter A b x0 m).2.1 : EuclideanSpace ℝ (Fin n))‖) :
    let r0 := hscgInitRes fl (Equiv.refl (Fin n)) A b x0
    let rawState := hscgIterRawFrom fl (Equiv.refl (Fin n)) A x0 r0 r0
    (∀ i ≤ j,
      (∀ k : Fin n, |(rawState i).1 k - (exactHscgIter A b x0 i).1 k| ≤ cgParamDelta n A ε) ∧
      ‖(WithLp.toLp 2 ((rawState i).1 - (exactHscgIter A b x0 i).1) :
          EuclideanSpace ℝ (Fin n))‖ ≤ cgDyadicTol ε / 20 ∧
      ‖(WithLp.toLp 2 (rawState i).1 : EuclideanSpace ℝ (Fin n))‖ ≤ cgSelectorX A b x0) ∧
    (∀ i < j,
      (rawState i).2.1 ≠ 0 ∧
      cgParamD A ε / 2 ≤ flDotOp fl (rawState i).2.1 (rawState i).2.1 ∧
      cgParamD A ε / 2 ≤ flDotOp fl (flMulVecOp fl A (rawState i).2.2) (rawState i).2.2) := by
  dsimp only
  set r0 := hscgInitRes fl (Equiv.refl (Fin n)) A b x0
  set rawState := hscgIterRawFrom fl (Equiv.refl (Fin n)) A x0 r0 r0
  set C := cgParamC A b x0 ε
  have hn : 1 ≤ n := one_le_n_of_ne_zero hb
  have hρ : 0 ≤ u + ω := add_nonneg hu hω
  have hC2 := (cgParamC_coeffs hA x0 hb hε_pos hε_le hu hω).1
  have hDelta : circuitErr C (u + ω) (cgOpCount n) ≤ cgParamDelta n A ε :=
    (circuitErr_le hC2 hρ (cgOpCount n)).trans hSmall1
  have hδ_nn : 0 ≤ cgParamDelta n A ε := (cgParamDelta_pos hA hb hε_pos hε_le).le
  have hδ_eps : cgParamDelta n A ε ≤ cgDyadicTol ε / (20 * Real.sqrt n) := by
    rw [cgParamDelta_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  let t : ℕ → ℕ := fun i ↦ 2 * n ^ 2 + i * (2 * n ^ 2 + 11 * n - 1)
  have ht_le : ∀ i ≤ n, t i ≤ cgOpCount n := fun i hi ↦ by
    calc t i = 2 * n ^ 2 + i * (2 * n ^ 2 + 11 * n - 1) := rfl
      _ ≤ 2 * n ^ 2 + n * (2 * n ^ 2 + 11 * n - 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
      _ = cgOpCount n := cgOpCount_eq_init_add_mul n
  have hcomp : ∀ i ≤ j,
      (∀ k : Fin n, |(rawState i).1 k - (exactHscgIter A b x0 i).1 k| ≤
        circuitErr C (u + ω) (t i)) ∧
      (∀ k : Fin n, |(rawState i).2.1 k - (exactHscgIter A b x0 i).2.1 k| ≤
        circuitErr C (u + ω) (t i)) ∧
      (∀ k : Fin n, |(rawState i).2.2 k - (exactHscgIter A b x0 i).2.2 k| ≤
        circuitErr C (u + ω) (t i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa [rawState, t] using
        cg_init_error hA hb hA_lo hA_hi hb_hi hε_pos hε_le hu hω hRange hDelta
    | succ i ih =>
      intro hi1
      have hij : i ≤ j := Nat.le_of_succ_le hi1
      obtain ⟨hx, hr, hp⟩ := ih hij
      have ht_step : t i + (2 * n ^ 2 + 11 * n - 1) ≤ cgOpCount n := by
        calc t i + (2 * n ^ 2 + 11 * n - 1) = t (i + 1) := by dsimp [t]; ring
          _ ≤ cgOpCount n := ht_le (i + 1) (hi1.trans hj)
      have hbad : ∀ m ≤ i, (cgDyadicTol ε / 4) * ‖A‖ *
          ‖(WithLp.toLp 2 (exactHscgIter A b x0 m).1 : EuclideanSpace ℝ (Fin n))‖ <
          ‖(WithLp.toLp 2 (exactHscgIter A b x0 m).2.1 : EuclideanSpace ℝ (Fin n))‖ :=
        fun m hm ↦ hbad_lt m (lt_of_le_of_lt hm hi1)
      have hstep := cg_step_error hA hb hA_lo hA_hi hb_lo hb_hi hε_pos hε_le hu hω hRange hDelta
        ht_step hbad hx hr hp
      have heq_t : t (i + 1) = t i + (2 * n ^ 2 + 11 * n - 1) := by dsimp [t]; ring
      rw [heq_t, show rawState (i + 1) = hscgStepRaw fl (Equiv.refl (Fin n)) A
        (rawState i).1 (rawState i).2.1 (rawState i).2.2 from hscgIterRawFrom_succ _ _ _ _ _ _ i]
      exact ⟨hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2⟩
  have herr_delta : ∀ i ≤ j,
      (∀ k : Fin n, |(rawState i).1 k - (exactHscgIter A b x0 i).1 k| ≤ cgParamDelta n A ε) ∧
      (∀ k : Fin n, |(rawState i).2.1 k - (exactHscgIter A b x0 i).2.1 k| ≤ cgParamDelta n A ε) ∧
      (∀ k : Fin n, |(rawState i).2.2 k - (exactHscgIter A b x0 i).2.2 k| ≤
        cgParamDelta n A ε) := by
    intro i hi
    obtain ⟨hx, hr, hp⟩ := hcomp i hi
    have hmono : circuitErr C (u + ω) (t i) ≤ cgParamDelta n A ε :=
      (circuitErr_mono (by linarith) hρ (ht_le i (hi.trans hj))).trans hDelta
    exact ⟨fun k ↦ (hx k).trans hmono, fun k ↦ (hr k).trans hmono, fun k ↦ (hp k).trans hmono⟩
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hε0_pos := cgDyadicTol_pos ε
  have hε0_le := cgDyadicTol_le_one hε_pos hε_le
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨hx_del, -, -⟩ := herr_delta i hi
    have hpert : ‖(WithLp.toLp 2 ((rawState i).1 - (exactHscgIter A b x0 i).1) :
        EuclideanSpace ℝ (Fin n))‖ ≤ cgDyadicTol ε / 20 := by
      calc ‖(WithLp.toLp 2 ((rawState i).1 - (exactHscgIter A b x0 i).1) :
            EuclideanSpace ℝ (Fin n))‖
          ≤ Real.sqrt n * cgParamDelta n A ε :=
            norm_toLp_sub_le_sqrt_mul hδ_nn (fun k ↦ by simpa using hx_del k)
        _ ≤ Real.sqrt n * (cgDyadicTol ε / (20 * Real.sqrt n)) :=
            mul_le_mul_of_nonneg_left hδ_eps hsqrt_pos.le
        _ = cgDyadicTol ε / 20 := by field_simp [hsqrt_pos.ne']
    have hx_ex := norm_exactHscgIter_x_le hA hb hA_lo hb_hi x0 i
    have hx_norm : ‖(WithLp.toLp 2 (rawState i).1 : EuclideanSpace ℝ (Fin n))‖ ≤
        cgSelectorX A b x0 := by
      have hsplit : (WithLp.toLp 2 (rawState i).1 : EuclideanSpace ℝ (Fin n)) =
          WithLp.toLp 2 ((rawState i).1 - (exactHscgIter A b x0 i).1) +
            WithLp.toLp 2 (exactHscgIter A b x0 i).1 := by
        apply WithLp.ofLp_injective 2; ext k; simp
      rw [hsplit, cgSelectorX_def]
      calc ‖(WithLp.toLp 2 ((rawState i).1 - (exactHscgIter A b x0 i).1) :
              EuclideanSpace ℝ (Fin n)) + WithLp.toLp 2 (exactHscgIter A b x0 i).1‖
          ≤ ‖(WithLp.toLp 2 ((rawState i).1 - (exactHscgIter A b x0 i).1) :
              EuclideanSpace ℝ (Fin n))‖ +
            ‖(WithLp.toLp 2 (exactHscgIter A b x0 i).1 : EuclideanSpace ℝ (Fin n))‖ :=
            norm_add_le _ _
        _ ≤ cgDyadicTol ε / 20 + 2 * Matrix.l2CondNumber A * (1 + cgChi A b x0) :=
            add_le_add hpert hx_ex
        _ ≤ 2 * Matrix.l2CondNumber A * (1 + cgChi A b x0) + 1 := by linarith
    exact ⟨hx_del, hpert, hx_norm⟩
  · obtain ⟨hx, hr, hp⟩ := hcomp i hi.le
    have ht_step : t i + (2 * n ^ 2 + 11 * n - 1) ≤ cgOpCount n := by
      calc t i + (2 * n ^ 2 + 11 * n - 1) = t (i + 1) := by dsimp [t]; ring
        _ ≤ cgOpCount n := ht_le (i + 1) (hi.trans_le hj)
    have hbad : ∀ m ≤ i, (cgDyadicTol ε / 4) * ‖A‖ *
        ‖(WithLp.toLp 2 (exactHscgIter A b x0 m).1 : EuclideanSpace ℝ (Fin n))‖ <
        ‖(WithLp.toLp 2 (exactHscgIter A b x0 m).2.1 : EuclideanSpace ℝ (Fin n))‖ :=
      fun m hm ↦ hbad_lt m (lt_of_le_of_lt hm hi)
    have hstep := cg_step_error hA hb hA_lo hA_hi hb_lo hb_hi hε_pos hε_le hu hω hRange hDelta
      ht_step hbad hx hr hp
    have hq_lt := cgParamQ_lt_norm_exactHscgIter_res hb_lo hε_pos hε_le (hbad i le_rfl)
    rw [cgParamQ_def] at hq_lt
    have hr_ne := cg_res_ne_zero_of_err hn hε0_pos hδ_nn hδ_eps hq_lt
      (herr_delta i hi.le).2.1
    exact ⟨hr_ne, hstep.1, hstep.2.1⟩

end TrajectoryError

/-! ### Stopping-test certified perturbation and acceptance margin -/

section SelectorAndMargin

/-- Circuit-step coefficient inequalities for the stopping-test tuple `(V, C_s, ρ_s, H)`. -/
theorem cgSelectorCs_coeffs {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {b : Fin n → ℝ} (x0 : Fin n → ℝ) (hb : b ≠ 0) {ε u ω : ℝ}
    (hu : 0 ≤ u) (hω : 0 ≤ ω) :
    let V := cgSelectorV A b x0
    let Cs := cgSelectorCs A b x0
    let ρs := cgSelectorRho A b x0 u ω
    let H := cgRangeBound A b x0 ε
    2 ≤ V ∧ 2 ≤ Cs ∧ 2 * V + 1 ≤ Cs ∧ 2 * (V + 1) ≤ H ∧ (V + 1) ^ 2 ≤ H ∧
    u * (2 * (V + 1)) + ω ≤ Cs * ρs ∧ u * (V + 1) ^ 2 + ω ≤ Cs * ρs := by
  dsimp only
  set X := cgSelectorX A b x0
  set V := cgSelectorV A b x0
  set Cs := cgSelectorCs A b x0
  set ρs := cgSelectorRho A b x0 u ω
  set H := cgRangeBound A b x0 ε
  have hn : Nonempty (Fin n) := ⟨⟨0, one_le_n_of_ne_zero hb⟩⟩
  have hκ : 1 ≤ Matrix.l2CondNumber A := Matrix.one_le_l2CondNumber hA.isUnit
  have hχ : 1 ≤ cgChi A b x0 := one_le_cgChi A b x0
  have hX : 5 ≤ X := by
    rw [show X = cgSelectorX A b x0 from rfl, cgSelectorX_def]; nlinarith
  have hV : 196 ≤ V := by
    rw [show V = cgSelectorV A b x0 from rfl, cgSelectorV_def]; nlinarith
  have hV2 : 2 ≤ V := by linarith
  have h2V1_le_Cs : 2 * V + 1 ≤ Cs := by
    rw [show Cs = cgSelectorCs A b x0 from rfl, cgSelectorCs_def]; nlinarith
  have h2_le_Cs : 2 ≤ Cs := by linarith
  have h2V1_le_H : 2 * (V + 1) ≤ H := by
    rw [show H = cgRangeBound A b x0 ε from rfl, cgRangeBound_def]
    exact ((by nlinarith : 2 * (V + 1) ≤ 2 * (V + 1) ^ 2).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hV1sq_le_H : (V + 1) ^ 2 ≤ H := by
    rw [show H = cgRangeBound A b x0 ε from rfl, cgRangeBound_def]
    exact ((by nlinarith : (V + 1) ^ 2 ≤ 2 * (V + 1) ^ 2).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hρs_nn : 0 ≤ ρs := by
    rw [show ρs = cgSelectorRho A b x0 u ω from rfl, cgSelectorRho_def]; positivity
  have hρ_le : ρs ≤ Cs * ρs := le_mul_of_one_le_left hρs_nn (by linarith)
  have hρ_add : u * (2 * (V + 1)) + ω ≤ Cs * ρs := by
    have h1 : 2 * (V + 1) ≤ 2 * (V + 1) ^ 2 := by nlinarith
    have h2 : u * (2 * (V + 1)) + ω ≤ ρs := by
      rw [show ρs = cgSelectorRho A b x0 u ω from rfl, cgSelectorRho_def]
      nlinarith [mul_le_mul_of_nonneg_left h1 hu]
    exact h2.trans hρ_le
  have hρ_mul : u * (V + 1) ^ 2 + ω ≤ Cs * ρs := by
    have h1 : u * (V + 1) ^ 2 + ω ≤ ρs := by
      rw [show ρs = cgSelectorRho A b x0 u ω from rfl, cgSelectorRho_def]
      nlinarith [mul_nonneg hu (sq_nonneg (V + 1))]
    exact h1.trans hρ_le
  exact ⟨hV2, h2_le_Cs, h2V1_le_Cs, h2V1_le_H, hV1sq_le_H, hρ_add, hρ_mul⟩

/-- Independent stopping-test rounding perturbation bound
(`\label{eq:selector-certified-error}`). -/
theorem abs_testedCgPhiHat_sub_testedCgPhi_le {fl : ℝ → ℝ} {u ω : ℝ} {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {b x0 : Fin n → ℝ} (hb : b ≠ 0)
    (hA_hi : ‖A‖ ≤ 1) (hb_hi : ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖ ≤ 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hu : 0 ≤ u) (hω : 0 ≤ ω)
    (hRange : CgRangeAssumption fl u ω A b x0 ε)
    (hEs : cgSelectorError n A b x0 u ω ≤ cgDyadicTol ε ^ 2 / 256)
    {xHat : Fin n → ℝ}
    (hxHat : ‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖ ≤ cgSelectorX A b x0) :
    |testedCgPhiHat fl A b (cgDyadicTol ε) xHat -
        testedCgPhi A b (cgDyadicTol ε) xHat| ≤
      cgSelectorError n A b x0 u ω := by
  set X := cgSelectorX A b x0
  set V := cgSelectorV A b x0
  set Cs := cgSelectorCs A b x0
  set ρs := cgSelectorRho A b x0 u ω
  set ε0 := cgDyadicTol ε
  set wExact := b - A *ᵥ xHat
  set wHat := flSubVecOp fl b (flMulVecOp fl A xHat)
  have hn : 1 ≤ n := one_le_n_of_ne_zero hb
  have hNonempty : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hκ : 1 ≤ Matrix.l2CondNumber A := Matrix.one_le_l2CondNumber hA.isUnit
  have hχ : 1 ≤ cgChi A b x0 := one_le_cgChi A b x0
  have hX : 5 ≤ X := by
    rw [show X = cgSelectorX A b x0 from rfl, cgSelectorX_def]; nlinarith
  have hε0_pos := cgDyadicTol_pos ε
  have hε0_le := cgDyadicTol_le_one hε_pos hε_le
  have hρs_nn : 0 ≤ ρs := by
    rw [show ρs = cgSelectorRho A b x0 u ω from rfl, cgSelectorRho_def]; positivity
  obtain ⟨-, hCs2, hCsmul, hH_add, hH_mul, hρ_add, hρ_mul⟩ :=
    cgSelectorCs_coeffs hA x0 hb (ε := ε) hu hω
  have hV0 : 0 ≤ V := by rw [show V = cgSelectorV A b x0 from rfl, cgSelectorV_def]; positivity
  have hfl := (cgRangeAssumption_iff _ _ _ _ _ _ _).mp hRange |>.2.2.2.2.2.2
  have hEs_le_one : cgSelectorError n A b x0 u ω ≤ 1 := hEs.trans (by nlinarith)
  have hNs_le : 2 * n + 2 ≤ cgSelectorOpCount n := by rw [cgSelectorOpCount_def]; nlinarith
  have hErr_le : ∀ s : ℕ, s ≤ 2 * n + 2 → circuitErr Cs ρs s ≤ 1 := fun s hs ↦
    calc circuitErr Cs ρs s
        ≤ circuitErr Cs ρs (cgSelectorOpCount n) :=
          circuitErr_mono (by linarith) hρs_nn (hs.trans hNs_le)
      _ ≤ 2 * ρs * Cs ^ cgSelectorOpCount n := circuitErr_le hCs2 hρs_nn _
      _ = cgSelectorError n A b x0 u ω := (cgSelectorError_def n A b x0 u ω).symm
      _ ≤ 1 := hEs_le_one
  have hX_le_V : X ≤ V := by
    rw [show V = cgSelectorV A b x0 from rfl, cgSelectorV_def]; nlinarith
  have h1X_sq_le_V : (1 + X) ^ 2 ≤ V := by
    rw [show V = cgSelectorV A b x0 from rfl, cgSelectorV_def]; nlinarith
  have h1X_le_V : 1 + X ≤ V := (by nlinarith : 1 + X ≤ (1 + X) ^ 2).trans h1X_sq_le_V
  have hX_sq_le_V : X ^ 2 ≤ V := (by nlinarith : X ^ 2 ≤ (1 + X) ^ 2).trans h1X_sq_le_V
  have hA_V : ∀ r c : Fin n, |A r c| ≤ V := fun r c ↦
    ((abs_entry_le_opNorm A r c).trans hA_hi).trans (by linarith)
  have hxHat_V : ∀ k : Fin n, |xHat k| ≤ V := fun k ↦
    (abs_apply_le_norm_toLp xHat k).trans (hxHat.trans hX_le_V)
  have hsum_Ax : ∀ r : Fin n, (∑ c : Fin n, |A r c * xHat c|) ≤ V := fun r ↦
    calc ∑ c : Fin n, |A r c * xHat c|
        ≤ ‖(WithLp.toLp 2 (A r) : EuclideanSpace ℝ (Fin n))‖ *
            ‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖ := sum_abs_mul_le_norm_toLp _ _
      _ ≤ 1 * X := mul_le_mul ((norm_row_le_opNorm A r).trans hA_hi) hxHat (norm_nonneg _)
          zero_le_one
      _ ≤ V := by linarith
  have hAx_V : ∀ k : Fin n, |(A *ᵥ xHat) k| ≤ V := fun k ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (hsum_Ax k)
  have hb_V : ∀ k : Fin n, |b k| ≤ V := fun k ↦
    ((abs_apply_le_norm_toLp b k).trans hb_hi).trans (by linarith)
  have hw_norm : ‖(WithLp.toLp 2 wExact : EuclideanSpace ℝ (Fin n))‖ ≤ 1 + X := by
    have hAx_norm : ‖(WithLp.toLp 2 (A *ᵥ xHat) : EuclideanSpace ℝ (Fin n))‖ ≤ X := by
      have hm := A.l2_opNorm_mulVec (WithLp.toLp 2 xHat)
      have heq : (EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ xHat) = WithLp.toLp 2 (A *ᵥ xHat) :=
        rfl
      rw [heq] at hm
      calc ‖(WithLp.toLp 2 (A *ᵥ xHat) : EuclideanSpace ℝ (Fin n))‖
          ≤ ‖A‖ * ‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖ := hm
        _ ≤ 1 * X := mul_le_mul hA_hi hxHat (norm_nonneg _) zero_le_one
        _ = X := one_mul X
    have hsplit : (WithLp.toLp 2 wExact : EuclideanSpace ℝ (Fin n)) =
        WithLp.toLp 2 b - WithLp.toLp 2 (A *ᵥ xHat) := rfl
    rw [hsplit]
    calc ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n)) - WithLp.toLp 2 (A *ᵥ xHat)‖
        ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖ +
            ‖(WithLp.toLp 2 (A *ᵥ xHat) : EuclideanSpace ℝ (Fin n))‖ := norm_sub_le _ _
      _ ≤ 1 + X := add_le_add hb_hi hAx_norm
  have hw_V : ∀ k : Fin n, |wExact k| ≤ V := fun k ↦
    (abs_apply_le_norm_toLp wExact k).trans (hw_norm.trans h1X_le_V)
  have hsum_ww : (∑ k : Fin n, |wExact k * wExact k|) ≤ V := by
    rw [sum_abs_mul_self_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) hw_norm 2).trans h1X_sq_le_V
  have hww_V : |wExact ⬝ᵥ wExact| ≤ V := by
    rw [dotProduct]; exact (Finset.abs_sum_le_sum_abs _ _).trans hsum_ww
  have hsum_xx : (∑ k : Fin n, |xHat k * xHat k|) ≤ V := by
    rw [sum_abs_mul_self_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) hxHat 2).trans hX_sq_le_V
  have hxx_V : |xHat ⬝ᵥ xHat| ≤ V := by
    rw [dotProduct]; exact (Finset.abs_sum_le_sum_abs _ _).trans hsum_xx
  have hε0_V : |ε0 ^ 2 / 4| ≤ V := by
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have hscaled_V : |(ε0 ^ 2 / 4) * (xHat ⬝ᵥ xHat)| ≤ V := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have h1 : ε0 ^ 2 / 4 ≤ 1 := by nlinarith
    have h2 : |xHat ⬝ᵥ xHat| ≤ X ^ 2 := by
      rw [← norm_toLp_sq_eq_dotProduct_self, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hxHat 2
    exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans (by linarith)
  have hAx_err : ∀ k : Fin n, |flMulVecOp fl A xHat k - (A *ᵥ xHat) k| ≤
      circuitErr Cs ρs n := by
    simpa only [zero_add] using
      flMulVecOp_circuit_err hu hρs_nn hV0 hCs2 hCsmul hH_add hH_mul hρ_add hρ_mul hfl hn A
        xHat xHat 0 (hErr_le _ (by omega)) hsum_Ax hA_V hxHat_V
        (fun r c ↦ by rw [sub_self, abs_zero]; exact circuitErr_nonneg (by linarith) hρs_nn 0)
        (fun c ↦ by rw [sub_self, abs_zero]; exact circuitErr_nonneg (by linarith) hρs_nn 0)
  have hw_err : ∀ k : Fin n, |wHat k - wExact k| ≤ circuitErr Cs ρs (n + 1) := fun k ↦ by
    have hb0 : |b k - b k| ≤ circuitErr Cs ρs n := by
      rw [sub_self, abs_zero]; exact circuitErr_nonneg (by linarith : 0 ≤ Cs) hρs_nn n
    rw [show wHat k = fl (b k - flMulVecOp fl A xHat k) from flSubVecOp_apply _ _ _ _,
      show wExact k = b k - (A *ᵥ xHat) k from rfl, circuitErr_succ]
    exact (abs_fl_sub_circuit_step hu hCs2 hH_add hρ_add hfl (hb_V k) (hAx_V k) hb0 (hAx_err k)
      (hErr_le _ (by omega))).2
  have hww_err : |flDotOp fl wHat wHat - wExact ⬝ᵥ wExact| ≤
      circuitErr Cs ρs (2 * n + 1) := by
    have hidx : (n + 1) + n = 2 * n + 1 := by omega
    rw [← hidx]
    exact flDotOp_circuit_err hu hρs_nn hV0 hCs2 hCsmul hH_add hH_mul hρ_add hρ_mul hfl hn
      wHat wExact wHat wExact (n + 1) (hErr_le _ (by omega)) hsum_ww hw_V hw_V hw_err hw_err
  have hxx_err : |flDotOp fl xHat xHat - xHat ⬝ᵥ xHat| ≤ circuitErr Cs ρs n := by
    simpa only [zero_add] using
      flDotOp_circuit_err hu hρs_nn hV0 hCs2 hCsmul hH_add hH_mul hρ_add hρ_mul hfl hn
        xHat xHat xHat xHat 0 (hErr_le _ (by omega)) hsum_xx hxHat_V hxHat_V
        (fun k ↦ by rw [sub_self, abs_zero]; exact circuitErr_nonneg (by linarith) hρs_nn 0)
        (fun k ↦ by rw [sub_self, abs_zero]; exact circuitErr_nonneg (by linarith) hρs_nn 0)
  have hscaled_err : |fl ((ε0 ^ 2 / 4) * flDotOp fl xHat xHat) -
      (ε0 ^ 2 / 4) * (xHat ⬝ᵥ xHat)| ≤ circuitErr Cs ρs (n + 1) := by
    have h0 : |ε0 ^ 2 / 4 - ε0 ^ 2 / 4| ≤ circuitErr Cs ρs n := by
      rw [sub_self, abs_zero]; exact circuitErr_nonneg (by linarith : 0 ≤ Cs) hρs_nn n
    rw [circuitErr_succ]
    exact (abs_fl_mul_circuit_step hu hV0 hCsmul hH_mul hρ_mul hfl hε0_V hxx_V h0 hxx_err
      (hErr_le _ (by omega))).2
  have hphi_exact : testedCgPhi A b ε0 xHat =
      wExact ⬝ᵥ wExact - (ε0 ^ 2 / 4) * (xHat ⬝ᵥ xHat) := by
    rw [testedCgPhi_def, norm_toLp_sq_eq_dotProduct_self, norm_toLp_sq_eq_dotProduct_self]
  have hphi_err : |testedCgPhiHat fl A b ε0 xHat - testedCgPhi A b ε0 xHat| ≤
      circuitErr Cs ρs (2 * n + 2) := by
    rw [testedCgPhiHat_def, hphi_exact, show 2 * n + 2 = (2 * n + 1) + 1 by omega,
      circuitErr_succ]
    have hscaled_le : |fl ((ε0 ^ 2 / 4) * flDotOp fl xHat xHat) -
        (ε0 ^ 2 / 4) * (xHat ⬝ᵥ xHat)| ≤ circuitErr Cs ρs (2 * n + 1) :=
      hscaled_err.trans (circuitErr_mono (by linarith) hρs_nn (by omega))
    exact (abs_fl_sub_circuit_step hu hCs2 hH_add hρ_add hfl hww_V hscaled_V hww_err hscaled_le
      (hErr_le _ (by omega))).2
  calc |testedCgPhiHat fl A b ε0 xHat - testedCgPhi A b ε0 xHat|
      ≤ circuitErr Cs ρs (2 * n + 2) := hphi_err
    _ ≤ circuitErr Cs ρs (cgSelectorOpCount n) :=
        circuitErr_mono (by linarith) hρs_nn hNs_le
    _ ≤ 2 * ρs * Cs ^ cgSelectorOpCount n := circuitErr_le hCs2 hρs_nn _
    _ = cgSelectorError n A b x0 u ω := (cgSelectorError_def n A b x0 u ω).symm

/-- Existence of a minimal index `j ≤ n` where the exact CG residual satisfies
`‖r_j‖₂ ≤ (ε0 / 4) * ‖A‖ * ‖x_j‖₂`. -/
theorem exists_first_good_exactHscgIter {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b x0 : Fin n → ℝ) (ε : ℝ) :
    ∃ j ≤ n,
      ‖(WithLp.toLp 2 (exactHscgIter A b x0 j).2.1 : EuclideanSpace ℝ (Fin n))‖ ≤
        (cgDyadicTol ε / 4) * ‖A‖ *
          ‖(WithLp.toLp 2 (exactHscgIter A b x0 j).1 : EuclideanSpace ℝ (Fin n))‖ ∧
      ∀ m < j,
        (cgDyadicTol ε / 4) * ‖A‖ *
          ‖(WithLp.toLp 2 (exactHscgIter A b x0 m).1 : EuclideanSpace ℝ (Fin n))‖ <
        ‖(WithLp.toLp 2 (exactHscgIter A b x0 m).2.1 : EuclideanSpace ℝ (Fin n))‖ := by
  classical
  have hex := exists_exactHscgIter_good_le hA b x0 ε
  let j := Nat.find hex
  have hj_spec := Nat.find_spec hex
  refine ⟨j, hj_spec.1, hj_spec.2, fun m hm ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  exact Nat.find_min hex hm ⟨hm.le.trans hj_spec.1, hnot⟩

/-- Lower bound `2 / 5 ≤ ‖A‖ * ‖x_j‖₂` at an accurate exact CG iterate (`\label{eq:D-floor}`). -/
theorem norm_exactHscgIter_good_D_floor {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x0 : Fin n → ℝ} (hb_lo : 1 / 2 ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) {j : ℕ}
    (hgood : ‖(WithLp.toLp 2 (exactHscgIter A b x0 j).2.1 : EuclideanSpace ℝ (Fin n))‖ ≤
      (cgDyadicTol ε / 4) * ‖A‖ *
        ‖(WithLp.toLp 2 (exactHscgIter A b x0 j).1 : EuclideanSpace ℝ (Fin n))‖) :
    2 / 5 ≤ ‖A‖ * ‖(WithLp.toLp 2 (exactHscgIter A b x0 j).1 : EuclideanSpace ℝ (Fin n))‖ := by
  set D := ‖A‖ * ‖(WithLp.toLp 2 (exactHscgIter A b x0 j).1 : EuclideanSpace ℝ (Fin n))‖
  set bE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 b
  set xjE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (exactHscgIter A b x0 j).1
  set rjE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (exactHscgIter A b x0 j).2.1
  have hε0_le := cgDyadicTol_le_one hε_pos hε_le
  have hD_nn : 0 ≤ D := mul_nonneg (norm_nonneg A) (norm_nonneg xjE)
  have hdecomp : bE = A.toEuclideanLin xjE + rjE := by
    apply WithLp.ofLp_injective 2
    change b = A *ᵥ (exactHscgIter A b x0 j).1 + (exactHscgIter A b x0 j).2.1
    rw [exactHscgIter_res_eq, add_sub_cancel]
  have hAx_le : ‖A.toEuclideanLin xjE‖ ≤ D := by
    have hm := A.l2_opNorm_mulVec xjE
    have heq : (EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ xjE.ofLp) = A.toEuclideanLin xjE := rfl
    rwa [heq] at hm
  have htri : ‖bE‖ ≤ (1 + cgDyadicTol ε / 4) * D := by
    have h1 : ‖bE‖ ≤ ‖A.toEuclideanLin xjE‖ + ‖rjE‖ :=
      (congrArg norm hdecomp).trans_le (norm_add_le _ _)
    linarith
  have h54 : (1 + cgDyadicTol ε / 4) * D ≤ (5 / 4) * D := by nlinarith
  linarith

/-- Certified negative stopping margin at a perturbed accurate CG iterate
(`\label{eq:selector-margin}`): `Φ(xHat) ≤ -(13 / 1600) * ε0 ^ 2` and hence
`Φ̂(xHat) ≤ -(ε0 ^ 2 / 256)`. -/
theorem testedCgPhi_good_margin {fl : ℝ → ℝ} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x0 : Fin n → ℝ} (hA_hi : ‖A‖ ≤ 1)
    (hb_lo : 1 / 2 ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) {j : ℕ}
    (hgood : ‖(WithLp.toLp 2 (exactHscgIter A b x0 j).2.1 : EuclideanSpace ℝ (Fin n))‖ ≤
      (cgDyadicTol ε / 4) * ‖A‖ *
        ‖(WithLp.toLp 2 (exactHscgIter A b x0 j).1 : EuclideanSpace ℝ (Fin n))‖)
    {xHat : Fin n → ℝ}
    (hpert : ‖(WithLp.toLp 2 (xHat - (exactHscgIter A b x0 j).1) :
        EuclideanSpace ℝ (Fin n))‖ ≤ cgDyadicTol ε / 20)
    (hPhiHat : |testedCgPhiHat fl A b (cgDyadicTol ε) xHat -
        testedCgPhi A b (cgDyadicTol ε) xHat| ≤ cgDyadicTol ε ^ 2 / 256) :
    testedCgPhi A b (cgDyadicTol ε) xHat ≤ -(13 / 1600) * cgDyadicTol ε ^ 2 ∧
    testedCgPhiHat fl A b (cgDyadicTol ε) xHat ≤ -(cgDyadicTol ε ^ 2 / 256) := by
  set ε0 := cgDyadicTol ε
  set D := ‖A‖ * ‖(WithLp.toLp 2 (exactHscgIter A b x0 j).1 : EuclideanSpace ℝ (Fin n))‖
  have hε0_pos := cgDyadicTol_pos ε
  have hε0_le := cgDyadicTol_le_one hε_pos hε_le
  have hD_floor : 2 / 5 ≤ D := norm_exactHscgIter_good_D_floor hb_lo hε_pos hε_le hgood
  have hAx_diff : ‖A.toEuclideanLin
      (WithLp.toLp 2 (xHat - (exactHscgIter A b x0 j).1))‖ ≤ ε0 * D / 8 := by
    have hm := A.l2_opNorm_mulVec (WithLp.toLp 2 (xHat - (exactHscgIter A b x0 j).1))
    have heq : (EuclideanSpace.equiv (Fin n) ℝ).symm
        (A *ᵥ (xHat - (exactHscgIter A b x0 j).1)) =
        A.toEuclideanLin (WithLp.toLp 2 (xHat - (exactHscgIter A b x0 j).1)) := rfl
    rw [heq] at hm
    calc ‖A.toEuclideanLin (WithLp.toLp 2 (xHat - (exactHscgIter A b x0 j).1))‖
        ≤ ‖A‖ * ‖(WithLp.toLp 2 (xHat - (exactHscgIter A b x0 j).1) :
            EuclideanSpace ℝ (Fin n))‖ := hm
      _ ≤ 1 * (ε0 / 20) := mul_le_mul hA_hi hpert (norm_nonneg _) zero_le_one
      _ = ε0 * (2 / 5) / 8 := by ring
      _ ≤ ε0 * D / 8 := by nlinarith
  have hres_eq : (WithLp.toLp 2 (b - A *ᵥ xHat) : EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 (exactHscgIter A b x0 j).2.1 -
        A.toEuclideanLin (WithLp.toLp 2 (xHat - (exactHscgIter A b x0 j).1)) := by
    apply WithLp.ofLp_injective 2
    change b - A *ᵥ xHat =
      (exactHscgIter A b x0 j).2.1 - A *ᵥ (xHat - (exactHscgIter A b x0 j).1)
    rw [exactHscgIter_res_eq, Matrix.mulVec_sub]
    abel
  have hres_le : ‖(WithLp.toLp 2 (b - A *ᵥ xHat) : EuclideanSpace ℝ (Fin n))‖ ≤
      3 * ε0 * D / 8 := by
    rw [hres_eq]
    calc ‖(WithLp.toLp 2 (exactHscgIter A b x0 j).2.1 : EuclideanSpace ℝ (Fin n)) -
            A.toEuclideanLin (WithLp.toLp 2 (xHat - (exactHscgIter A b x0 j).1))‖
        ≤ ‖(WithLp.toLp 2 (exactHscgIter A b x0 j).2.1 : EuclideanSpace ℝ (Fin n))‖ +
            ‖A.toEuclideanLin (WithLp.toLp 2 (xHat - (exactHscgIter A b x0 j).1))‖ :=
          norm_sub_le _ _
      _ ≤ (ε0 / 4) * D + ε0 * D / 8 := add_le_add (hgood.trans_eq (mul_assoc _ _ _)) hAx_diff
      _ = 3 * ε0 * D / 8 := by ring
  have hAxHat_diff : ‖A‖ * ‖(WithLp.toLp 2 (xHat - (exactHscgIter A b x0 j).1) :
      EuclideanSpace ℝ (Fin n))‖ ≤ ε0 * D / 8 := by
    calc ‖A‖ * ‖(WithLp.toLp 2 (xHat - (exactHscgIter A b x0 j).1) :
            EuclideanSpace ℝ (Fin n))‖
        ≤ 1 * (ε0 / 20) := mul_le_mul hA_hi hpert (norm_nonneg _) zero_le_one
      _ = ε0 * (2 / 5) / 8 := by ring
      _ ≤ ε0 * D / 8 := by nlinarith
  have hxHat_lo : 7 * D / 8 ≤
      ‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖ := by
    have hsplit : (WithLp.toLp 2 (exactHscgIter A b x0 j).1 : EuclideanSpace ℝ (Fin n)) =
        WithLp.toLp 2 xHat - WithLp.toLp 2 (xHat - (exactHscgIter A b x0 j).1) := by
      apply WithLp.ofLp_injective 2; ext k; simp
    have hnorm_xj : ‖(WithLp.toLp 2 (exactHscgIter A b x0 j).1 : EuclideanSpace ℝ (Fin n))‖ ≤
        ‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖ +
        ‖(WithLp.toLp 2 (xHat - (exactHscgIter A b x0 j).1) : EuclideanSpace ℝ (Fin n))‖ := by
      rw [hsplit]; exact norm_sub_le _ _
    have hM_xHat : 7 * D / 8 ≤
        ‖A‖ * ‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖ := by
      have h1 : D ≤ ‖A‖ * ‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖ +
          ‖A‖ * ‖(WithLp.toLp 2 (xHat - (exactHscgIter A b x0 j).1) :
            EuclideanSpace ℝ (Fin n))‖ := by
        calc D = ‖A‖ * ‖(WithLp.toLp 2 (exactHscgIter A b x0 j).1 :
              EuclideanSpace ℝ (Fin n))‖ := rfl
          _ ≤ ‖A‖ * (‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖ +
                ‖(WithLp.toLp 2 (xHat - (exactHscgIter A b x0 j).1) :
                  EuclideanSpace ℝ (Fin n))‖) :=
              mul_le_mul_of_nonneg_left hnorm_xj (norm_nonneg A)
          _ = _ := by ring
      have h2 : ε0 * D / 8 ≤ D / 8 := by nlinarith
      linarith
    exact hM_xHat.trans (mul_le_of_le_one_left (norm_nonneg _) hA_hi)
  have hphi_le : testedCgPhi A b ε0 xHat ≤ -(13 / 1600) * ε0 ^ 2 := by
    have hsq1 : ‖(WithLp.toLp 2 (b - A *ᵥ xHat) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
        (3 * ε0 * D / 8) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hres_le 2
    have hsq2 : (7 * D / 8) ^ 2 ≤
        ‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hxHat_lo 2
    have hD2 : (2 / 5 : ℝ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by norm_num) hD_floor 2
    have hsub : testedCgPhi A b ε0 xHat ≤ -(13 / 256) * ε0 ^ 2 * D ^ 2 := by
      rw [testedCgPhi_def]
      have hmul2 : (ε0 ^ 2 / 4) * (7 * D / 8) ^ 2 ≤
          (ε0 ^ 2 / 4) * ‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq2 (by positivity)
      linarith [show (3 * ε0 * D / 8) ^ 2 - (ε0 ^ 2 / 4) * (7 * D / 8) ^ 2 =
        -(13 / 256) * ε0 ^ 2 * D ^ 2 by ring]
    nlinarith [sq_nonneg ε0]
  have hphiHat_le : testedCgPhiHat fl A b ε0 xHat ≤ -(ε0 ^ 2 / 256) := by
    have h1 := (abs_le.mp hPhiHat).2
    linarith [sq_nonneg ε0]
  exact ⟨hphi_le, hphiHat_le⟩

end SelectorAndMargin

/-! ### Sufficient precision backward-error theorem (`thm:cg-bit-bound`) -/

section MainTheorem

private lemma testedCgRunAux_returns_le (fl : ℝ → ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (ε0 : ℝ) {j : ℕ}
    (rawState : ℕ → (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ))
    (hstep : ∀ i,
      rawState (i + 1) = hscgStepRaw fl (Equiv.refl (Fin n)) A
        (rawState i).1 (rawState i).2.1 (rawState i).2.2)
    (hr_ne : ∀ i < j, (rawState i).2.1 ≠ 0)
    (hstop_j : testedCgPhiHat fl A b ε0 (rawState j).1 ≤ -(ε0 ^ 2 / 256)) :
    ∀ k i : ℕ, i ≤ j → j - i ≤ k →
      ∃ iStar xHat, i ≤ iStar ∧ iStar ≤ j ∧
        testedCgRunAux fl A b ε0 i (rawState i).1 (rawState i).2.1 (rawState i).2.2 k =
          .returned iStar xHat ∧
        xHat = (rawState iStar).1 ∧
        testedCgPhiHat fl A b ε0 xHat ≤ -(ε0 ^ 2 / 256) := by
  intro k
  induction k with
  | zero =>
    intro i hij hdiff
    have heq : i = j := by omega
    subst heq
    rw [testedCgRunAux_zero, ite_eq_left_iff.mpr fun h ↦ False.elim (h hstop_j)]
    exact ⟨i, (rawState i).1, le_rfl, le_rfl, rfl, rfl, hstop_j⟩
  | succ k ih =>
    intro i hij hdiff
    rw [testedCgRunAux_succ]
    by_cases htest : testedCgPhiHat fl A b ε0 (rawState i).1 ≤ -(ε0 ^ 2 / 256)
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h htest)]
      exact ⟨i, (rawState i).1, le_rfl, hij, rfl, rfl, htest⟩
    · have hij_lt : i < j := by
        rcases hij.eq_or_lt with rfl | hlt
        · exact False.elim (htest hstop_j)
        · exact hlt
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (htest h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hr_ne i hij_lt h)]
      dsimp only
      have hs_eq : hscgStepRaw fl (Equiv.refl (Fin n)) A
          (rawState i).1 (rawState i).2.1 (rawState i).2.2 = rawState (i + 1) := (hstep i).symm
      rw [hs_eq]
      obtain ⟨iStar, xHat, hi1, hiStar_le, hrun, hx_eq, hphi⟩ :=
        ih (i + 1) hij_lt (by omega)
      exact ⟨iStar, xHat, Nat.le_of_succ_le hi1, hiStar_le, hrun, hx_eq, hphi⟩

/-- **Main sufficient-precision backward-error theorem** (`\label{thm:cg-bit-bound}`,
`\label{eq:cg-eta-result}`): under scaled floating-point data `1 / 2 ≤ ‖A‖ ≤ 1`,
`1 / 2 ≤ ‖b‖₂ ≤ 1`, `A.PosDef`, `0 < ε ≤ 1`, `CgRangeAssumption`, and the two smallness
inequalities `\eqref{eq:cg-smallness}`, Algorithm 2 (`testedCgRun`) encounters only positive
finite stored denominators before returning a nonzero iterate `xHat` at step `iStar ≤ n` with
`relBackwardError A b xHat ≤ matrixOnlyBackwardError A b xHat ≤ cgDyadicTol ε ≤ ε`. -/
theorem cg_sufficient_precision_backward_error {fl : ℝ → ℝ} {u ω : ℝ} {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {b x0 : Fin n → ℝ} (hb : b ≠ 0)
    (hA_lo : 1 / 2 ≤ ‖A‖) (hA_hi : ‖A‖ ≤ 1)
    (hb_lo : 1 / 2 ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖)
    (hb_hi : ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖ ≤ 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hu_nn : 0 ≤ u) (hω_nn : 0 ≤ ω)
    (hRange : CgRangeAssumption fl u ω A b x0 ε)
    (hSmall1 : 2 * (u + ω) * cgParamC A b x0 ε ^ cgOpCount n ≤ cgParamDelta n A ε)
    (hSmall2 : cgSelectorError n A b x0 u ω ≤ cgDyadicTol ε ^ 2 / 256) :
    ∃ iStar ≤ n, ∃ xHat : Fin n → ℝ,
      testedCgRun fl A b x0 (cgDyadicTol ε) n = .returned iStar xHat ∧
      (∀ i < iStar,
        let s := hscgIterRawFrom fl (Equiv.refl (Fin n)) A x0
          (hscgInitRes fl (Equiv.refl (Fin n)) A b x0)
          (hscgInitRes fl (Equiv.refl (Fin n)) A b x0) i
        0 < flDotOp fl s.2.1 s.2.1 ∧
        0 < flDotOp fl (flMulVecOp fl A s.2.2) s.2.2) ∧
      xHat ≠ 0 ∧
      relBackwardError A (WithLp.toLp 2 b) (WithLp.toLp 2 xHat) ≤
        matrixOnlyBackwardError A (WithLp.toLp 2 b) (WithLp.toLp 2 xHat) ∧
      matrixOnlyBackwardError A (WithLp.toLp 2 b) (WithLp.toLp 2 xHat) ≤ cgDyadicTol ε ∧
      cgDyadicTol ε ≤ ε := by
  obtain ⟨j, hj_le, hj_good, hj_bad⟩ := exists_first_good_exactHscgIter hA b x0 ε
  obtain ⟨htraj_le, htraj_lt⟩ :=
    cg_trajectory_error_before_good hA hb hA_lo hA_hi hb_lo hb_hi hε_pos hε_le hu_nn hω_nn
      hRange hSmall1 hj_le hj_bad
  set r0 := hscgInitRes fl (Equiv.refl (Fin n)) A b x0
  set rawState := hscgIterRawFrom fl (Equiv.refl (Fin n)) A x0 r0 r0
  set ε0 := cgDyadicTol ε
  have hPhi_j : |testedCgPhiHat fl A b ε0 (rawState j).1 - testedCgPhi A b ε0 (rawState j).1| ≤
      ε0 ^ 2 / 256 :=
    (abs_testedCgPhiHat_sub_testedCgPhi_le hA hb hA_hi hb_hi hε_pos hε_le hu_nn hω_nn hRange
      hSmall2 (htraj_le j le_rfl).2.2).trans hSmall2
  have hstop_j : testedCgPhiHat fl A b ε0 (rawState j).1 ≤ -(ε0 ^ 2 / 256) :=
    (testedCgPhi_good_margin hA_hi hb_lo hε_pos hε_le hj_good (htraj_le j le_rfl).2.1 hPhi_j).2
  obtain ⟨iStar, xHat, -, hiStar_le_j, hrun, hxHat_eq, hphiHat_iStar⟩ :=
    testedCgRunAux_returns_le fl A b ε0 rawState
      (fun k ↦ hscgIterRawFrom_succ fl (Equiv.refl (Fin n)) A x0 r0 r0 k)
      (fun i hi ↦ (htraj_lt i hi).1) hstop_j n 0 (Nat.zero_le j) (by omega)
  have hden_pos : ∀ i < iStar,
      0 < flDotOp fl (rawState i).2.1 (rawState i).2.1 ∧
      0 < flDotOp fl (flMulVecOp fl A (rawState i).2.2) (rawState i).2.2 := fun i hi ↦ by
    have hd_pos := (cgParamD_pos_and_le_one hA hb hε_pos hε_le).1
    obtain ⟨-, h1, h2⟩ := htraj_lt i (lt_of_lt_of_le hi hiStar_le_j)
    exact ⟨by linarith, by linarith⟩
  have hxHat_X : ‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖ ≤ cgSelectorX A b x0 := by
    rw [hxHat_eq]; exact (htraj_le iStar hiStar_le_j).2.2
  have hPhi_iStar : |testedCgPhiHat fl A b ε0 xHat - testedCgPhi A b ε0 xHat| ≤
      ε0 ^ 2 / 256 :=
    (abs_testedCgPhiHat_sub_testedCgPhi_le hA hb hA_hi hb_hi hε_pos hε_le hu_nn hω_nn hRange
      hSmall2 hxHat_X).trans hSmall2
  have hPhi_nonpos : testedCgPhi A b ε0 xHat ≤ 0 := by
    have h1 := (abs_le.mp hPhi_iStar).1
    linarith
  have hres_sq : ‖(WithLp.toLp 2 (b - A *ᵥ xHat) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
      ((ε0 / 2) * ‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖) ^ 2 := by
    rw [testedCgPhi_def] at hPhi_nonpos
    linarith [show ((ε0 / 2) * ‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖) ^ 2 =
      (ε0 ^ 2 / 4) * ‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖ ^ 2 by ring]
  have hres_le : ‖(WithLp.toLp 2 (b - A *ᵥ xHat) : EuclideanSpace ℝ (Fin n))‖ ≤
      (ε0 / 2) * ‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖ :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (div_nonneg (cgDyadicTol_pos ε).le (by norm_num))
      (norm_nonneg _))).mp hres_sq
  have hxHat_ne : xHat ≠ 0 := by
    intro h0
    rw [h0, Matrix.mulVec_zero, sub_zero] at hres_le
    have h0' : ‖(WithLp.toLp 2 (0 : Fin n → ℝ) : EuclideanSpace ℝ (Fin n))‖ = 0 := by simp
    rw [h0', mul_zero] at hres_le
    linarith
  have hxHat_lp_ne : (WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    fun h0 ↦ hxHat_ne (congrArg WithLp.ofLp h0)
  have hA_ne : A ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hA_lo; linarith
  have hres_cross : ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n)) -
        A.toEuclideanLin (WithLp.toLp 2 xHat)‖ ≤
      ε0 * ‖A‖ * ‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖ := by
    have heq : (WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n)) -
        A.toEuclideanLin (WithLp.toLp 2 xHat) = WithLp.toLp 2 (b - A *ᵥ xHat) := rfl
    rw [heq]
    have hε0_nn : 0 ≤ ε0 := (cgDyadicTol_pos ε).le
    calc ‖(WithLp.toLp 2 (b - A *ᵥ xHat) : EuclideanSpace ℝ (Fin n))‖
        ≤ (ε0 / 2) * ‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖ := hres_le
      _ = ε0 * (1 / 2) * ‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖ := by ring
      _ ≤ ε0 * ‖A‖ * ‖(WithLp.toLp 2 xHat : EuclideanSpace ℝ (Fin n))‖ := by
          gcongr
  refine ⟨iStar, hiStar_le_j.trans hj_le, xHat, ?_, hden_pos, hxHat_ne, ?_, ?_, ?_⟩
  · rw [testedCgRun_def]
    simpa only [rawState, hscgIterRawFrom_zero] using hrun
  · exact relBackwardError_le_matrixOnlyBackwardError _ hA_ne hxHat_lp_ne
  · exact (matrixOnlyBackwardError_le_iff hA_ne hxHat_lp_ne ε0).mpr hres_cross
  · exact (cgDyadicTol_bounds hε_pos).2

end MainTheorem

end Papers.arxiv_2609_08066

