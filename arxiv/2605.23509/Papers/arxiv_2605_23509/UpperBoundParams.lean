module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar, Abhiruk Lahiri, C. Seshadhri,
   "Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs",
   arXiv:2605.23509, https://arxiv.org/abs/2605.23509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2605_23509.Isoperimetric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Upper-Bound Parameters and Polynomial Growth Bounds

This module fixes explicit, `n`- and `N`-independent parameters for the `b`-wise independent
partition oracle of Kumar, Lahiri, and Seshadhri (`arXiv:2605.23509`, Sections 3–5) as functions
of the excluded clique minor size `r` and proximity parameter `ε ∈ (0, 1]`:

- `ubBeta`, `ubPhiExp`, `ubPhi`, `ubStepsExp`, `ubSteps`, `ubScaleCount`, `ubRhoExp`, `ubRho`
- `ubDeltaExp`, `ubDelta`, `ubBHalf`, `ubBwise`, `ubHBar`
- `ubCv`, `ubCt`, `ubCf`, `ubSamples`, `ubSampleExtraBits`, `ubMinN`

We prove all algebraic coupling inequalities required by `UpperBoundAnalysis.lean` together with
explicit polynomial-in-`1/ε` upper bounds (depending only on `r`) for every parameter.
-/

namespace Papers.arxiv_2605_23509

public section

/-! ### 1. Parameter Definitions -/

/-- Free-set cutoff fraction `β = ε / 12`. -/
@[expose] noncomputable def ubBeta (ε : ℝ) : ℝ :=
  ε / 12

/-- Linear slope offset `A_m` in the upper bound `isoStepsExp r β (2^{-p}) ≤ 4 * p + A_m`. -/
noncomputable def ubStepsSlopeOffset (r : ℕ) (ε : ℝ) : ℕ :=
  let β := ubBeta ε
  4 * (Nat.clog 2 (81 * isoInvBeta β * (isoScaleBase r β + 1) + 2) + 8)

/-- Base offset `A_base` bounding both `isoScaleCount` and `isoRhoExp` by `20 * p + A_base`. -/
noncomputable def ubScaleOffset (r : ℕ) (ε : ℝ) : ℕ :=
  isoScaleBase r (ubBeta ε) + 5 * ubStepsSlopeOffset r ε + 2

/-- Dominant scale parameter `M_φ` used to choose the conductance exponent `ubPhiExp`. -/
noncomputable def ubPhiScale (r : ℕ) (ε : ℝ) : ℕ :=
  2000000 * (isoInvBeta (ubBeta ε)) ^ 6 + ubScaleOffset r ε + 64

/-- Conductance exponent `p_φ` with `φ = 1 / 2 ^ p_φ`. -/
noncomputable def ubPhiExp (r : ℕ) (ε : ℝ) : ℕ :=
  8 * (Nat.clog 2 (ubPhiScale r ε) + 10)

/-- Target cluster conductance `φ = 1 / 2 ^ ubPhiExp r ε`. -/
noncomputable def ubPhi (r : ℕ) (ε : ℝ) : ℝ :=
  1 / ((2 : ℝ) ^ (ubPhiExp r ε : ℝ))

/-- Diffusion-step exponent `c` (`ℓ = 2 ^ c`). -/
@[expose] noncomputable def ubStepsExp (r : ℕ) (ε : ℝ) : ℕ :=
  isoStepsExp r (ubBeta ε) (ubPhi r ε)

/-- Diffusion horizon `ℓ = 2 ^ ubStepsExp r ε`. -/
@[expose] noncomputable def ubSteps (r : ℕ) (ε : ℝ) : ℕ :=
  isoSteps r (ubBeta ε) (ubPhi r ε)

/-- Dyadic Huber scale count `J`. -/
@[expose] noncomputable def ubScaleCount (r : ℕ) (ε : ℝ) : ℕ :=
  isoScaleCount r (ubBeta ε) (ubPhi r ε)

/-- Truncation exponent `L_k` (`ρ = 1 / 2 ^ L_k`). -/
@[expose] noncomputable def ubRhoExp (r : ℕ) (ε : ℝ) : ℕ :=
  isoRhoExp r (ubBeta ε) (ubPhi r ε)

/-- Truncation threshold `ρ = 1 / 2 ^ ubRhoExp r ε`. -/
@[expose] noncomputable def ubRho (r : ℕ) (ε : ℝ) : ℝ :=
  isoRho r (ubBeta ε) (ubPhi r ε)

/-- Phase sampling probability exponent `a` (`δ = 1 / 2 ^ a`). -/
noncomputable def ubDeltaExp (r : ℕ) (ε : ℝ) : ℕ :=
  Nat.clog 2 (2 * ubSteps r ε * 2 ^ ubRhoExp r ε + 4) + 2

/-- Phase sampling probability `δ = 1 / 2 ^ ubDeltaExp r ε`. -/
noncomputable def ubDelta (r : ℕ) (ε : ℝ) : ℝ :=
  1 / ((2 : ℝ) ^ (ubDeltaExp r ε : ℝ))

/-- Half of the independence parameter `b = 2 * ubBHalf r ε`. -/
noncomputable def ubBHalf (r : ℕ) (ε : ℝ) : ℕ :=
  2 * ubSteps r ε * 2 ^ ubRhoExp r ε + 4

/-- Independence parameter `b = 2 * ubBHalf r ε ≥ 4 * ℓ / ρ`. -/
@[expose] noncomputable def ubBwise (r : ℕ) (ε : ℝ) : ℕ :=
  2 * ubBHalf r ε

/-- Isoperimetric viable-vertex fraction `c_v = 3 β² / (16 L_k)`. -/
@[expose] noncomputable def ubCv (r : ℕ) (ε : ℝ) : ℝ :=
  3 * (ubBeta ε) ^ 2 / (16 * (ubRhoExp r ε : ℝ))

/-- Isoperimetric viable-timestep fraction `c_t = 3 β / (16 L_k)`. -/
@[expose] noncomputable def ubCt (r : ℕ) (ε : ℝ) : ℝ :=
  3 * (ubBeta ε) / (16 * (ubRhoExp r ε : ℝ))

/-- Isoperimetric free-vertex density `c_f = β² / (512 J²)`. -/
@[expose] noncomputable def ubCf (r : ℕ) (ε : ℝ) : ℝ :=
  (ubBeta ε) ^ 2 / (512 * (ubScaleCount r ε : ℝ) ^ 2)

/-- Number of global partitioning phases `hBar`. -/
noncomputable def ubHBar (r : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (48 / (ε * (ubCv r ε / 8) * ubCt r ε * ubCf r ε * ubDelta r ε)) + 1

/-- Number of vertex samples `m_samp` drawn by `findr` per phase. -/
noncomputable def ubSamples (r : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil ((4 / ((ubCv r ε / 8) ^ 2)) *
    (96 * (ubHBar r ε : ℝ) * ((ubRhoExp r ε + 1 : ℕ) : ℝ) / ε)) + 1

/-- Extra random bits per `findr` sample to make modulo-`n` bias at most `ubCv / 32`. -/
noncomputable def ubSampleExtraBits (r : ℕ) (ε : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil (32 / ubCv r ε) + 2) + 2

/-- Small-graph cutoff `n₀(r, ε)` above which `b`-wise Chernoff tails are `≤ ε / (96 hBar)`. -/
noncomputable def ubMinN (r : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil ((4 * (ubBwise r ε : ℝ) ^ 2) / ((ubCv r ε / 4) * (ubDelta r ε) ^ 2) *
    (96 * (ubHBar r ε : ℝ) / ε)) + 2

/-- Smaller truncation threshold `ρ' = 1 / 2 ^ ubFindIBRhoExp r ε ≤ ρ² / (2 ℓ (ℓ + 1))`
used for local inverse-ball discovery (`findIB`). -/
noncomputable def ubFindIBRhoExp (r : ℕ) (ε : ℝ) : ℕ :=
  2 * ubRhoExp r ε + 2 * ubStepsExp r ε + 3

/-- Smaller truncation threshold `ρ' = 1 / 2 ^ ubFindIBRhoExp r ε`. -/
noncomputable def ubFindIBRho (r : ℕ) (ε : ℝ) : ℝ :=
  1 / ((2 : ℝ) ^ (ubFindIBRhoExp r ε : ℝ))

/-! ### 2. Positivity and Basic Coupling Inequalities -/

/-- Exact formula `ubBeta ε = ε / 12`. -/
theorem ubBeta_eq_div (ε : ℝ) : ubBeta ε = ε / 12 := by
  rfl

/-- Exact inverse-power-of-two formula for `ubPhi`. -/
theorem ubPhi_eq (r : ℕ) (ε : ℝ) :
    ubPhi r ε = 1 / ((2 : ℝ) ^ ubPhiExp r ε) := by
  unfold ubPhi; rw [Real.rpow_natCast]

/-- Exact inverse-power-of-two formula for `ubDelta`. -/
theorem ubDelta_eq_inv_pow (r : ℕ) (ε : ℝ) :
    ubDelta r ε = 1 / ((2 : ℝ) ^ ubDeltaExp r ε) := by
  unfold ubDelta; rw [Real.rpow_natCast]

/-- Exact inverse-power-of-two formula for `ubRho`. -/
theorem ubRho_eq (r : ℕ) (ε : ℝ) :
    ubRho r ε = 1 / ((2 : ℝ) ^ ubRhoExp r ε) :=
  isoRho_eq r (ubBeta ε) (ubPhi r ε)

/-- Exact inverse-power-of-two formula for `ubFindIBRho`. -/
theorem ubFindIBRho_eq (r : ℕ) (ε : ℝ) :
    ubFindIBRho r ε = 1 / ((2 : ℝ) ^ ubFindIBRhoExp r ε) := by
  unfold ubFindIBRho; rw [Real.rpow_natCast]

theorem ubBeta_pos {ε : ℝ} (hε0 : 0 < ε) : 0 < ubBeta ε := by
  unfold ubBeta; linarith

theorem ubBeta_le_one {ε : ℝ} (hε1 : ε ≤ 1) : ubBeta ε ≤ 1 := by
  unfold ubBeta; linarith

theorem ubPhi_pos (r : ℕ) (ε : ℝ) : 0 < ubPhi r ε := by
  rw [ubPhi_eq]; positivity

theorem ubSteps_pos (r : ℕ) (ε : ℝ) : 1 ≤ ubSteps r ε :=
  isoSteps_pos r (ubBeta ε) (ubPhi r ε)

theorem ubScaleCount_pos (r : ℕ) (ε : ℝ) : 1 ≤ ubScaleCount r ε :=
  isoScaleCount_pos r (ubBeta ε) (ubPhi r ε)

theorem ubRhoExp_ge_two (r : ℕ) (ε : ℝ) : 2 ≤ ubRhoExp r ε :=
  isoRhoExp_ge_two r (ubBeta ε) (ubPhi r ε)

theorem ubRho_pos (r : ℕ) (ε : ℝ) : 0 < ubRho r ε :=
  isoRho_pos r (ubBeta ε) (ubPhi r ε)

theorem ubRho_lt_half (r : ℕ) (ε : ℝ) : ubRho r ε < 1 / 2 :=
  isoRho_lt_half r (ubBeta ε) (ubPhi r ε)

theorem ubDelta_pos (r : ℕ) (ε : ℝ) : 0 < ubDelta r ε := by
  rw [ubDelta_eq_inv_pow]; positivity

theorem ubDelta_le_one (r : ℕ) (ε : ℝ) : ubDelta r ε ≤ 1 := by
  rw [ubDelta_eq_inv_pow, div_le_one (by positivity)]
  exact one_le_pow₀ (by norm_num)

theorem ubBHalf_ge_four (r : ℕ) (ε : ℝ) : 4 ≤ ubBHalf r ε := by
  unfold ubBHalf; omega

theorem ubBwise_eq_two_mul (r : ℕ) (ε : ℝ) : ubBwise r ε = 2 * ubBHalf r ε := by
  rfl

theorem ubCv_pos (r : ℕ) {ε : ℝ} (hε0 : 0 < ε) : 0 < ubCv r ε := by
  unfold ubCv
  have hβ := ubBeta_pos hε0
  have hLk : (0 : ℝ) < (ubRhoExp r ε : ℝ) := by
    exact_mod_cast (by have := ubRhoExp_ge_two r ε; omega : 0 < ubRhoExp r ε)
  positivity

theorem ubCv_le_one (r : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) : ubCv r ε ≤ 1 := by
  unfold ubCv
  have hβ0 := ubBeta_pos hε0
  have hβ1 := ubBeta_le_one hε1
  have hLk : (2 : ℝ) ≤ (ubRhoExp r ε : ℝ) := by exact_mod_cast ubRhoExp_ge_two r ε
  rw [div_le_one (by positivity)]
  nlinarith

theorem ubCt_pos (r : ℕ) {ε : ℝ} (hε0 : 0 < ε) : 0 < ubCt r ε := by
  unfold ubCt
  have hβ := ubBeta_pos hε0
  have hLk : (0 : ℝ) < (ubRhoExp r ε : ℝ) := by
    exact_mod_cast (by have := ubRhoExp_ge_two r ε; omega : 0 < ubRhoExp r ε)
  positivity

theorem ubCf_pos (r : ℕ) {ε : ℝ} (hε0 : 0 < ε) : 0 < ubCf r ε := by
  unfold ubCf
  have hβ := ubBeta_pos hε0
  have hJ : (0 : ℝ) < (ubScaleCount r ε : ℝ) := by exact_mod_cast ubScaleCount_pos r ε
  positivity

theorem ubHBar_pos (r : ℕ) (ε : ℝ) : 1 ≤ ubHBar r ε := by
  unfold ubHBar; omega

theorem ubSamples_pos (r : ℕ) (ε : ℝ) : 1 ≤ ubSamples r ε := by
  unfold ubSamples; omega

theorem ubMinN_ge_two (r : ℕ) (ε : ℝ) : 2 ≤ ubMinN r ε := by
  unfold ubMinN; omega

theorem ubFindIBRho_pos (r : ℕ) (ε : ℝ) : 0 < ubFindIBRho r ε := by
  rw [ubFindIBRho_eq]; positivity

/-- The `findIB` threshold satisfies `ρ' ≤ ρ² / (2 ℓ (ℓ + 1))`. -/
theorem ubFindIBRho_le_bound (r : ℕ) (ε : ℝ) :
    ubFindIBRho r ε ≤ (ubRho r ε) ^ 2 / (2 * (ubSteps r ε : ℝ) * ((ubSteps r ε : ℝ) + 1)) := by
  have hℓ1 : 1 ≤ ubSteps r ε := ubSteps_pos r ε
  have hℓ_eq : ubSteps r ε = 2 ^ ubStepsExp r ε := rfl
  have hnat : 2 * ubSteps r ε * (ubSteps r ε + 1) ≤ 2 ^ (2 * ubStepsExp r ε + 3) := by
    have h1 : ubSteps r ε + 1 ≤ 2 * ubSteps r ε := by omega
    calc
      2 * ubSteps r ε * (ubSteps r ε + 1)
          ≤ 2 * ubSteps r ε * (2 * ubSteps r ε) := Nat.mul_le_mul_left _ h1
      _ = 4 * (2 ^ ubStepsExp r ε) * (2 ^ ubStepsExp r ε) := by rw [hℓ_eq]; ring
      _ = 4 * 2 ^ (2 * ubStepsExp r ε) := by rw [mul_assoc, ← pow_add, two_mul]
      _ ≤ 8 * 2 ^ (2 * ubStepsExp r ε) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (2 * ubStepsExp r ε + 3) := by rw [pow_add]; ring
  have hnatR : 2 * (ubSteps r ε : ℝ) * ((ubSteps r ε : ℝ) + 1) ≤
      (2 : ℝ) ^ (2 * ubStepsExp r ε + 3) := by exact_mod_cast hnat
  have hexp : 2 * ubRhoExp r ε + (2 * ubStepsExp r ε + 3) = ubFindIBRhoExp r ε := by
    unfold ubFindIBRhoExp
    omega
  have hpow : (2 : ℝ) ^ (2 * ubRhoExp r ε) * (2 : ℝ) ^ (2 * ubStepsExp r ε + 3) =
      (2 : ℝ) ^ ubFindIBRhoExp r ε := by
    rw [← pow_add, hexp]
  have hrho_sq : (ubRho r ε) ^ 2 = 1 / (2 : ℝ) ^ (2 * ubRhoExp r ε) := by
    rw [ubRho_eq, div_pow, one_pow, ← pow_mul, mul_comm]
  rw [hrho_sq, div_div, ubFindIBRho_eq]
  rw [one_div_le_one_div (by positivity) (by positivity), ← hpow]
  exact mul_le_mul_of_nonneg_left hnatR (by positivity)

/-- `δ * (ℓ / ρ) ≤ 1 / 2` and `ℓ / ρ ≤ b`, enabling the `b`-wise charging argument. -/
theorem ub_delta_ball_le (r : ℕ) (ε : ℝ) :
    ubDelta r ε * ((ubSteps r ε : ℝ) / ubRho r ε) ≤ 1 / 2 ∧
    (ubSteps r ε : ℝ) / ubRho r ε ≤ (ubBwise r ε : ℝ) := by
  have hball_eq : (ubSteps r ε : ℝ) / ubRho r ε =
      ((ubSteps r ε * 2 ^ ubRhoExp r ε : ℕ) : ℝ) := by
    rw [ubRho_eq, div_eq_mul_inv, one_div, inv_inv]
    push_cast; rfl
  rw [hball_eq]
  constructor
  · rw [ubDelta_eq_inv_pow]
    have hpow : 2 * (ubSteps r ε * 2 ^ ubRhoExp r ε) ≤ 2 ^ ubDeltaExp r ε := by
      have h1 := Nat.le_pow_clog (by omega : 1 < 2) (2 * ubSteps r ε * 2 ^ ubRhoExp r ε + 4)
      have h2 : 2 ^ Nat.clog 2 (2 * ubSteps r ε * 2 ^ ubRhoExp r ε + 4) ≤ 2 ^ ubDeltaExp r ε :=
        Nat.pow_le_pow_right (by omega) (by unfold ubDeltaExp; omega)
      have hassoc : 2 * (ubSteps r ε * 2 ^ ubRhoExp r ε) = 2 * ubSteps r ε * 2 ^ ubRhoExp r ε := by
        ring
      omega
    have hpowR : 2 * ((ubSteps r ε * 2 ^ ubRhoExp r ε : ℕ) : ℝ) ≤ (2 : ℝ) ^ ubDeltaExp r ε := by
      exact_mod_cast hpow
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hpowR]
  · have hnat : ubSteps r ε * 2 ^ ubRhoExp r ε ≤ ubBwise r ε := by
      unfold ubBwise ubBHalf
      have hring : 2 * ubSteps r ε * 2 ^ ubRhoExp r ε =
          2 * (ubSteps r ε * 2 ^ ubRhoExp r ε) := by ring
      omega
    exact_mod_cast hnat

/-! ### 3. Linear-in-`p` Bounds and Conductance Ratio Bound -/

private theorem two_pow_mul_pow_four (m : ℕ) : 2 ^ m * (2 ^ m) ^ 4 = 2 ^ (5 * m) := by
  rw [← pow_mul, ← pow_add]; congr 1; ring

private theorem ub_scale_linear_bound (r : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    ubScaleCount r ε ≤ 20 * ubPhiExp r ε + ubScaleOffset r ε ∧
    ubRhoExp r ε ≤ 20 * ubPhiExp r ε + ubScaleOffset r ε := by
  have hβ := ubBeta_pos hε0
  set β := ubBeta ε
  set p := ubPhiExp r ε
  set invB := isoInvBeta β
  set K := isoConfK r β
  set C₀ := isoScaleBase r β
  have hinvB_ge : 1 / β ≤ (invB : ℝ) := inv_le_isoInvBeta β
  have hinvB1 : 1 ≤ invB := isoInvBeta_pos β
  -- Bound `isoCheegerB β (ubPhi r ε) ≤ 65 * invB * 2 ^ p`
  have hB_le : isoCheegerB β (ubPhi r ε) ≤ 65 * invB * 2 ^ p := by
    have hdiv : 64 / (β * ubPhi r ε) ≤ ((64 * invB * 2 ^ p : ℕ) : ℝ) := by
      have heq : 64 / (β * ubPhi r ε) = 64 * (1 / β) * (2 : ℝ) ^ p := by
        rw [ubPhi_eq]
        have hβne : β ≠ 0 := ne_of_gt hβ
        field_simp [hβne]; rfl
      rw [heq]
      push_cast
      have h1 := mul_le_mul_of_nonneg_left hinvB_ge (by norm_num : (0 : ℝ) ≤ 64)
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hceil : Nat.ceil (64 / (β * ubPhi r ε)) ≤ 64 * invB * 2 ^ p :=
      Nat.ceil_le.mpr hdiv
    have hpos : 1 ≤ invB * 2 ^ p := Nat.mul_pos hinvB1 (Nat.one_le_pow p 2 (by omega))
    change Nat.ceil (64 / (β * ubPhi r ε)) + 1 ≤ 65 * invB * 2 ^ p
    have hsplit : 65 * invB * 2 ^ p = 64 * invB * 2 ^ p + invB * 2 ^ p := by ring
    omega
  -- Bound `ubStepsExp r ε ≤ 4 * p + ubStepsSlopeOffset r ε`
  have hm_le : ubStepsExp r ε ≤ 4 * p + ubStepsSlopeOffset r ε := by
    have harg : isoCheegerB β (ubPhi r ε) * (C₀ + 1) + 16 ≤
        2 ^ (Nat.clog 2 (81 * invB * (C₀ + 1) + 2) + p) := by
      have h1 : isoCheegerB β (ubPhi r ε) * (C₀ + 1) + 16 ≤
          (81 * invB * (C₀ + 1)) * 2 ^ p := by
        have hmul := Nat.mul_le_mul_right (C₀ + 1) hB_le
        have h16 : 16 ≤ 16 * invB * (C₀ + 1) * 2 ^ p := by
          have hpos : 1 ≤ invB * (C₀ + 1) * 2 ^ p :=
            Nat.mul_pos (Nat.mul_pos hinvB1 (by omega)) (Nat.one_le_pow p 2 (by omega))
          have hmul16 := Nat.mul_le_mul_left 16 hpos
          have hring : 16 * (invB * (C₀ + 1) * 2 ^ p) = 16 * invB * (C₀ + 1) * 2 ^ p := by ring
          omega
        have hring1 : 65 * invB * 2 ^ p * (C₀ + 1) + 16 * invB * (C₀ + 1) * 2 ^ p =
            81 * invB * (C₀ + 1) * 2 ^ p := by ring
        omega
      have hclog := Nat.le_pow_clog (by omega : 1 < 2) (81 * invB * (C₀ + 1) + 2)
      calc
        isoCheegerB β (ubPhi r ε) * (C₀ + 1) + 16
            ≤ (81 * invB * (C₀ + 1)) * 2 ^ p := h1
        _ ≤ (2 ^ Nat.clog 2 (81 * invB * (C₀ + 1) + 2)) * 2 ^ p :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (Nat.clog 2 (81 * invB * (C₀ + 1) + 2) + p) := (pow_add ..).symm
    have hclog_le := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr harg
    change 4 * (Nat.clog 2 (isoCheegerB β (ubPhi r ε) * (C₀ + 1) + 16) + 8) ≤
      4 * p + 4 * (Nat.clog 2 (81 * invB * (C₀ + 1) + 2) + 8)
    omega
  constructor
  · change C₀ + 4 * ubStepsExp r ε + 1 ≤ 20 * p + (C₀ + 5 * ubStepsSlopeOffset r ε + 2)
    omega
  · have hC0 : 8 * K ^ 4 * invB + 2 ≤ 2 ^ C₀ := by
      have h1 := Nat.le_pow_clog (by omega : 1 < 2) (8 * K ^ 4 * invB + 2)
      have h2 : 2 ^ Nat.clog 2 (8 * K ^ 4 * invB + 2) ≤ 2 ^ C₀ :=
        Nat.pow_le_pow_right (by omega) (clog_le_isoScaleBase r β)
      omega
    have harg : 8 * ubSteps r ε * isoPartSize r β (ubPhi r ε) * invB + 2 ≤
        2 ^ (C₀ + 5 * ubStepsExp r ε) := by
      set m := ubStepsExp r ε
      have hsteps : ubSteps r ε = 2 ^ m := rfl
      have hpart : isoPartSize r β (ubPhi r ε) = (K * 2 ^ m) ^ 4 := rfl
      have h5 : 2 ^ m * (2 ^ m) ^ 4 = 2 ^ (5 * m) := two_pow_mul_pow_four m
      have heq : 8 * ubSteps r ε * isoPartSize r β (ubPhi r ε) * invB =
          (8 * K ^ 4 * invB) * 2 ^ (5 * m) := by
        rw [hsteps, hpart]
        calc
          8 * 2 ^ m * (K * 2 ^ m) ^ 4 * invB
              = (8 * K ^ 4 * invB) * (2 ^ m * (2 ^ m) ^ 4) := by ring
          _ = (8 * K ^ 4 * invB) * 2 ^ (5 * m) := by rw [h5]
      rw [heq, pow_add]
      have h1 : 1 ≤ 2 ^ (5 * m) := Nat.one_le_pow _ 2 (by omega)
      have h2 : (8 * K ^ 4 * invB) * 2 ^ (5 * m) + 2 ≤
          (8 * K ^ 4 * invB + 2) * 2 ^ (5 * m) := by
        rw [add_mul]
        exact Nat.add_le_add_left (by omega) _
      exact h2.trans (Nat.mul_le_mul_right _ hC0)
    have hclog_le := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr harg
    change Nat.clog 2 (8 * ubSteps r ε * isoPartSize r β (ubPhi r ε) * invB + 2) + 2 ≤
      20 * p + (C₀ + 5 * ubStepsSlopeOffset r ε + 2)
    omega

/-- Key conductance coupling inequality:
`4 * φ / ((c_v / 8) * c_t * c_f) ≤ ε / 48`. -/
theorem ub_phi_ratio_le (r : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    4 * ubPhi r ε / ((ubCv r ε / 8) * ubCt r ε * ubCf r ε) ≤ ε / 48 := by
  have hβ := ubBeta_pos hε0
  have hcv := ubCv_pos r hε0
  have hct := ubCt_pos r hε0
  have hcf := ubCf_pos r hε0
  obtain ⟨hJ_lin, hLk_lin⟩ := ub_scale_linear_bound r hε0
  set M := ubPhiScale r ε
  set p := ubPhiExp r ε
  set invB := isoInvBeta (ubBeta ε)
  have hM64 : 64 ≤ M := by dsimp only [M, ubPhiScale]; omega
  have hclog_le : Nat.clog 2 M ≤ M :=
    (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hp_le : p ≤ 10 * M := by
    change 8 * (Nat.clog 2 M + 10) ≤ 10 * M
    omega
  have hA_le : ubScaleOffset r ε ≤ M := by dsimp only [M, ubPhiScale]; omega
  have hJ_le : ubScaleCount r ε ≤ 256 * M := by omega
  have hLk_le : ubRhoExp r ε ≤ 256 * M := by omega
  have hinv_le : 2000000 * invB ^ 6 ≤ M := by dsimp only [M, invB, ubPhiScale]; omega
  have hnat_bound : 2000000 * invB ^ 6 * ((ubRhoExp r ε) ^ 2 * (ubScaleCount r ε) ^ 2) ≤ 2 ^ p := by
    have hprod_le : (ubRhoExp r ε) ^ 2 * (ubScaleCount r ε) ^ 2 ≤ 2 ^ 32 * M ^ 4 := by
      have h1 : (ubRhoExp r ε) ^ 2 ≤ (256 * M) ^ 2 := Nat.pow_le_pow_left hLk_le 2
      have h2 : (ubScaleCount r ε) ^ 2 ≤ (256 * M) ^ 2 := Nat.pow_le_pow_left hJ_le 2
      calc
        (ubRhoExp r ε) ^ 2 * (ubScaleCount r ε) ^ 2
            ≤ (256 * M) ^ 2 * (256 * M) ^ 2 := Nat.mul_le_mul h1 h2
        _ = 2 ^ 32 * M ^ 4 := by ring
    have hlhs : 2000000 * invB ^ 6 * ((ubRhoExp r ε) ^ 2 * (ubScaleCount r ε) ^ 2) ≤
        2 ^ 32 * M ^ 5 := by
      calc
        2000000 * invB ^ 6 * ((ubRhoExp r ε) ^ 2 * (ubScaleCount r ε) ^ 2)
            ≤ M * (2 ^ 32 * M ^ 4) := Nat.mul_le_mul hinv_le hprod_le
        _ = 2 ^ 32 * M ^ 5 := by ring
    have h2q : 1024 * M ≤ 2 ^ (Nat.clog 2 M + 10) := by
      have hclog := Nat.le_pow_clog (by omega : 1 < 2) M
      calc
        1024 * M ≤ 1024 * 2 ^ Nat.clog 2 M := Nat.mul_le_mul_left 1024 hclog
        _ = 2 ^ 10 * 2 ^ Nat.clog 2 M := by norm_num
        _ = 2 ^ (Nat.clog 2 M + 10) := by rw [← pow_add, add_comm]
    have hrhs : (1024 * M) ^ 8 ≤ 2 ^ p := by
      calc
        (1024 * M) ^ 8 ≤ (2 ^ (Nat.clog 2 M + 10)) ^ 8 := Nat.pow_le_pow_left h2q 8
        _ = 2 ^ ((Nat.clog 2 M + 10) * 8) := (pow_mul ..).symm
        _ = 2 ^ p := by
          change 2 ^ ((Nat.clog 2 M + 10) * 8) = 2 ^ (8 * (Nat.clog 2 M + 10))
          rw [mul_comm]
    have hmid : 2 ^ 32 * M ^ 5 ≤ (1024 * M) ^ 8 := by
      have hM1 : M ^ 5 ≤ M ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      have hC : 2 ^ 32 ≤ 1024 ^ 8 := by norm_num
      calc
        2 ^ 32 * M ^ 5 ≤ 1024 ^ 8 * M ^ 8 := Nat.mul_le_mul hC hM1
        _ = (1024 * M) ^ 8 := by ring
    exact hlhs.trans (hmid.trans hrhs)
  have hnatR : 2000000 * (invB : ℝ) ^ 6 * ((ubRhoExp r ε : ℝ) ^ 2 * (ubScaleCount r ε : ℝ) ^ 2) ≤
      (2 : ℝ) ^ p := by exact_mod_cast hnat_bound
  have hinvB_ge : 1 / ubBeta ε ≤ (invB : ℝ) := inv_le_isoInvBeta (ubBeta ε)
  have hinv6 : (1 / ubBeta ε) ^ 6 ≤ (invB : ℝ) ^ 6 :=
    pow_le_pow_left₀ (by positivity) hinvB_ge 6
  have hreal_bound : 2000000 * (1 / ubBeta ε) ^ 6 *
      ((ubRhoExp r ε : ℝ) ^ 2 * (ubScaleCount r ε : ℝ) ^ 2) ≤ (2 : ℝ) ^ p := by
    have h1 := mul_le_mul_of_nonneg_left hinv6 (by norm_num : (0 : ℝ) ≤ 2000000)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity :
      (0 : ℝ) ≤ (ubRhoExp r ε : ℝ) ^ 2 * (ubScaleCount r ε : ℝ) ^ 2)
    exact h2.trans hnatR
  -- Rewrite the LHS ratio explicitly
  have hratio_eq : 4 * ubPhi r ε / ((ubCv r ε / 8) * ubCt r ε * ubCf r ε) =
      (4194304 / 9 : ℝ) * ((ubRhoExp r ε : ℝ) ^ 2 * (ubScaleCount r ε : ℝ) ^ 2) /
      ((ubBeta ε) ^ 5 * (2 : ℝ) ^ p) := by
    rw [ubPhi_eq]
    unfold ubCv ubCt ubCf
    have hβne : ubBeta ε ≠ 0 := ne_of_gt hβ
    have hLkne : (ubRhoExp r ε : ℝ) ≠ 0 := by
      exact_mod_cast (by have := ubRhoExp_ge_two r ε; omega : ubRhoExp r ε ≠ 0)
    have hJne : (ubScaleCount r ε : ℝ) ≠ 0 := by
      exact_mod_cast (by have := ubScaleCount_pos r ε; omega : ubScaleCount r ε ≠ 0)
    have h2ne : (2 : ℝ) ^ p ≠ 0 := by positivity
    field_simp [hβne, hLkne, hJne, h2ne]
    ring
  rw [hratio_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hε_eq : ε = 12 * ubBeta ε := by unfold ubBeta; ring
  have hmul_b6 : 2000000 * ((ubRhoExp r ε : ℝ) ^ 2 * (ubScaleCount r ε : ℝ) ^ 2) ≤
      (ubBeta ε) ^ 6 * (2 : ℝ) ^ p := by
    have h1 : (1 / ubBeta ε) ^ 6 = 1 / (ubBeta ε) ^ 6 := by rw [div_pow, one_pow]
    rw [h1] at hreal_bound
    have h2 := mul_le_mul_of_nonneg_left hreal_bound (by positivity : (0 : ℝ) ≤ (ubBeta ε) ^ 6)
    have hβ6ne : (ubBeta ε) ^ 6 ≠ 0 := by positivity
    have h3 : (ubBeta ε) ^ 6 * (2000000 * (1 / (ubBeta ε) ^ 6) *
        ((ubRhoExp r ε : ℝ) ^ 2 * (ubScaleCount r ε : ℝ) ^ 2)) =
        2000000 * ((ubRhoExp r ε : ℝ) ^ 2 * (ubScaleCount r ε : ℝ) ^ 2) := by
      field_simp [hβ6ne]
    rw [h3] at h2
    exact h2
  have hmul_eps : ε * ((ubBeta ε) ^ 5 * (2 : ℝ) ^ p) = 12 * ((ubBeta ε) ^ 6 * (2 : ℝ) ^ p) := by
    unfold ubBeta; ring
  rw [hmul_eps]
  have hconst : (4194304 / 9 : ℝ) * 48 ≤ 12 * 2000000 := by norm_num
  have hnn : (0 : ℝ) ≤ (ubRhoExp r ε : ℝ) ^ 2 * (ubScaleCount r ε : ℝ) ^ 2 := by positivity
  nlinarith only [hmul_b6, hconst, hnn]

/-! ### 4. Phase Cutoff, Hoeffding, Bias, and `b`-Wise Chernoff Inequalities -/

/-- Phase-cutoff probability bound: `2 / (hBar * (c_v / 8) * c_t * c_f * δ) ≤ ε / 24`. -/
theorem ub_hbar_cutoff_le (r : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    2 / ((ubHBar r ε : ℝ) * (ubCv r ε / 8) * ubCt r ε * ubCf r ε * ubDelta r ε) ≤ ε / 24 := by
  have hcv := ubCv_pos r hε0
  have hct := ubCt_pos r hε0
  have hcf := ubCf_pos r hε0
  have hδ := ubDelta_pos r ε
  have hHge : 48 / (ε * (ubCv r ε / 8) * ubCt r ε * ubCf r ε * ubDelta r ε) ≤ (ubHBar r ε : ℝ) :=
    (Nat.le_ceil _).trans (by unfold ubHBar; push_cast; linarith)
  have hdenom_pos : 0 < ε * (ubCv r ε / 8) * ubCt r ε * ubCf r ε * ubDelta r ε := by positivity
  have hmul := (div_le_iff₀ hdenom_pos).mp hHge
  have hHpos : (0 : ℝ) < (ubHBar r ε : ℝ) := by exact_mod_cast ubHBar_pos r ε
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hmul]

/-- Hoeffding tail bound for `findr` using `m_samp = ubSamples r ε` samples and deviation
`γ = ubCv r ε / 8`: `2 * exp (-m_samp * γ² / 2) ≤ ε / (96 * hBar * (L_k + 1))`. -/
theorem ub_hoeffding_le (r : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    2 * Real.exp (-((ubSamples r ε : ℝ) * (ubCv r ε / 8) ^ 2 / 2)) ≤
      ε / (96 * (ubHBar r ε : ℝ) * ((ubRhoExp r ε + 1 : ℕ) : ℝ)) := by
  have hcv := ubCv_pos r hε0
  have hHpos : (0 : ℝ) < (ubHBar r ε : ℝ) := by exact_mod_cast ubHBar_pos r ε
  have hLk1 : (0 : ℝ) < ((ubRhoExp r ε + 1 : ℕ) : ℝ) := by positivity
  set x : ℝ := (ubSamples r ε : ℝ) * (ubCv r ε / 8) ^ 2 / 2
  have hx_nn : 0 ≤ x := by positivity
  have hexp_le : Real.exp (-x) ≤ 1 / (x + 1) := by
    rw [Real.exp_neg, ← one_div, one_div_le_one_div (Real.exp_pos x) (by linarith)]
    linarith [Real.add_one_le_exp x]
  have hm_ge : (4 / ((ubCv r ε / 8) ^ 2)) *
      (96 * (ubHBar r ε : ℝ) * ((ubRhoExp r ε + 1 : ℕ) : ℝ) / ε) ≤ (ubSamples r ε : ℝ) :=
    (Nat.le_ceil _).trans (by unfold ubSamples; push_cast; linarith)
  have hx_ge : 2 * (96 * (ubHBar r ε : ℝ) * ((ubRhoExp r ε + 1 : ℕ) : ℝ) / ε) ≤ x := by
    have hmul := mul_le_mul_of_nonneg_right hm_ge (by positivity : (0 : ℝ) ≤ (ubCv r ε / 8) ^ 2 / 2)
    have hne : (ubCv r ε / 8) ^ 2 ≠ 0 := by positivity
    have heq : (4 / ((ubCv r ε / 8) ^ 2)) *
        (96 * (ubHBar r ε : ℝ) * ((ubRhoExp r ε + 1 : ℕ) : ℝ) / ε) *
        ((ubCv r ε / 8) ^ 2 / 2) =
        2 * (96 * (ubHBar r ε : ℝ) * ((ubRhoExp r ε + 1 : ℕ) : ℝ) / ε) := by
      field_simp [hne]; ring
    rw [heq] at hmul
    have hx_eq : x = (ubSamples r ε : ℝ) * ((ubCv r ε / 8) ^ 2 / 2) := by
      dsimp only [x]; ring
    linarith only [hmul, hx_eq]
  calc
    2 * Real.exp (-x) ≤ 2 * (1 / (x + 1)) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    _ = 2 / (x + 1) := by ring
    _ ≤ ε / (96 * (ubHBar r ε : ℝ) * ((ubRhoExp r ε + 1 : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hx_ge (le_of_lt hε0)
      have hεne : ε ≠ 0 := ne_of_gt hε0
      have h2 : ε * (2 * (96 * (ubHBar r ε : ℝ) * ((ubRhoExp r ε + 1 : ℕ) : ℝ) / ε)) =
          2 * (96 * (ubHBar r ε : ℝ) * ((ubRhoExp r ε + 1 : ℕ) : ℝ)) := by
        field_simp [hεne]
      rw [h2] at h1
      linarith only [h1, hε0]

/-- Modulo-reduction bias bound: `1 / 2 ^ ubSampleExtraBits r ε ≤ ubCv r ε / 32`. -/
theorem ub_sample_bias_le (r : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    1 / ((2 : ℝ) ^ ubSampleExtraBits r ε) ≤ ubCv r ε / 32 := by
  have hcv := ubCv_pos r hε0
  have hceil : 32 / ubCv r ε ≤ (Nat.ceil (32 / ubCv r ε) : ℝ) := Nat.le_ceil _
  have hpow : Nat.ceil (32 / ubCv r ε) ≤ 2 ^ ubSampleExtraBits r ε := by
    have h1 := Nat.le_pow_clog (by omega : 1 < 2) (Nat.ceil (32 / ubCv r ε) + 2)
    have h2 : 2 ^ Nat.clog 2 (Nat.ceil (32 / ubCv r ε) + 2) ≤ 2 ^ ubSampleExtraBits r ε :=
      Nat.pow_le_pow_right (by omega) (by unfold ubSampleExtraBits; omega)
    omega
  have hpowR : 32 / ubCv r ε ≤ (2 : ℝ) ^ ubSampleExtraBits r ε :=
    hceil.trans (by exact_mod_cast hpow)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hdiv := (div_le_iff₀ hcv).mp hpowR
  linarith only [hdiv]

/-- `b`-wise Chernoff tail bound for all `n ≥ ubMinN r ε` on both viable sets (`M = (c_v / 4) * n`)
and the full vertex set (`M = n`). -/
theorem ub_kwise_tail_le (r : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {n : ℕ}
    (hn : ubMinN r ε ≤ n) :
    (((ubBwise r ε : ℝ) ^ 2) / ((ubCv r ε / 4 * (n : ℝ)) * (ubDelta r ε) ^ 2)) ^ ubBHalf r ε ≤
      ε / (96 * (ubHBar r ε : ℝ)) ∧
    (((ubBwise r ε : ℝ) ^ 2) / ((n : ℝ) * (ubDelta r ε) ^ 2)) ^ ubBHalf r ε ≤
      ε / (96 * (ubHBar r ε : ℝ)) := by
  have hcv := ubCv_pos r hε0
  have hcv1 := ubCv_le_one r hε0 hε1
  have hδ := ubDelta_pos r ε
  have hHpos : (0 : ℝ) < (ubHBar r ε : ℝ) := by exact_mod_cast ubHBar_pos r ε
  have hmb : 1 ≤ ubBHalf r ε := by have := ubBHalf_ge_four r ε; omega
  have hn_ge : (4 * (ubBwise r ε : ℝ) ^ 2) / ((ubCv r ε / 4) * (ubDelta r ε) ^ 2) *
      (96 * (ubHBar r ε : ℝ) / ε) ≤ (n : ℝ) := by
    have h1 : (Nat.ceil ((4 * (ubBwise r ε : ℝ) ^ 2) / ((ubCv r ε / 4) * (ubDelta r ε) ^ 2) *
        (96 * (ubHBar r ε : ℝ) / ε)) : ℝ) ≤ (n : ℝ) := by
      have : Nat.ceil ((4 * (ubBwise r ε : ℝ) ^ 2) / ((ubCv r ε / 4) * (ubDelta r ε) ^ 2) *
          (96 * (ubHBar r ε : ℝ) / ε)) ≤ n := by unfold ubMinN at hn; omega
      exact_mod_cast this
    exact (Nat.le_ceil _).trans h1
  have hbase_le : (ubBwise r ε : ℝ) ^ 2 / ((ubCv r ε / 4 * (n : ℝ)) * (ubDelta r ε) ^ 2) ≤
      ε / (96 * (ubHBar r ε : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 2 ≤ n := (ubMinN_ge_two r ε).trans hn
      exact_mod_cast (by omega : 0 < n)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hn_ge
      (by positivity : (0 : ℝ) ≤ ε * (ubCv r ε / 4) * (ubDelta r ε) ^ 2)
    have hne1 : ε ≠ 0 := ne_of_gt hε0
    have hne2 : ubCv r ε / 4 ≠ 0 := by positivity
    have hne3 : (ubDelta r ε) ^ 2 ≠ 0 := by positivity
    have heq : ε * (ubCv r ε / 4) * (ubDelta r ε) ^ 2 *
        ((4 * (ubBwise r ε : ℝ) ^ 2) / ((ubCv r ε / 4) * (ubDelta r ε) ^ 2) *
          (96 * (ubHBar r ε : ℝ) / ε)) =
        4 * ((ubBwise r ε : ℝ) ^ 2 * (96 * (ubHBar r ε : ℝ))) := by
      field_simp [hne1, hne2, hne3]
    rw [heq] at hmul
    have hnn : 0 ≤ (ubBwise r ε : ℝ) ^ 2 * (96 * (ubHBar r ε : ℝ)) := by positivity
    have hring : ε * (ubCv r ε / 4) * (ubDelta r ε) ^ 2 * (n : ℝ) =
        ε * (ubCv r ε / 4 * (n : ℝ) * (ubDelta r ε) ^ 2) := by ring
    linarith only [hmul, hnn, hring]
  have htarget_le_one : ε / (96 * (ubHBar r ε : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hH1 : (1 : ℝ) ≤ (ubHBar r ε : ℝ) := by exact_mod_cast ubHBar_pos r ε
    linarith only [hε1, hH1]
  have h1 : (((ubBwise r ε : ℝ) ^ 2) / ((ubCv r ε / 4 * (n : ℝ)) * (ubDelta r ε) ^ 2)) ^
      ubBHalf r ε ≤ ε / (96 * (ubHBar r ε : ℝ)) := by
    calc
      (((ubBwise r ε : ℝ) ^ 2) / ((ubCv r ε / 4 * (n : ℝ)) * (ubDelta r ε) ^ 2)) ^ ubBHalf r ε
          ≤ (ε / (96 * (ubHBar r ε : ℝ))) ^ ubBHalf r ε :=
            pow_le_pow_left₀ (by positivity) hbase_le _
      _ ≤ (ε / (96 * (ubHBar r ε : ℝ))) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) htarget_le_one hmb
      _ = ε / (96 * (ubHBar r ε : ℝ)) := pow_one _
  refine ⟨h1, ?_⟩
  have hle_base : (ubBwise r ε : ℝ) ^ 2 / ((n : ℝ) * (ubDelta r ε) ^ 2) ≤
      (ubBwise r ε : ℝ) ^ 2 / ((ubCv r ε / 4 * (n : ℝ)) * (ubDelta r ε) ^ 2) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 2 ≤ n := (ubMinN_ge_two r ε).trans hn
      exact_mod_cast (by omega : 0 < n)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hle1 : ubCv r ε / 4 ≤ 1 := by linarith only [hcv1]
    have hmul := mul_le_mul_of_nonneg_right hle1 (le_of_lt hn_pos)
    rw [one_mul] at hmul
    exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
  exact (pow_le_pow_left₀ (by positivity) hle_base _).trans h1

/-! ### 5. Polynomial-in-`1/ε` Growth Bounds -/

/-- Predicate asserting `0 ≤ f ε ≤ A * (1 / ε) ^ E` uniformly on `0 < ε ≤ 1`. -/
private def IsPolyInv (f : ℝ → ℝ) : Prop :=
  ∃ (A : ℝ) (E : ℕ), 0 ≤ A ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → 0 ≤ f ε ∧ f ε ≤ A * (1 / ε) ^ E

private theorem isPolyInv_const (c : ℝ) (hc : 0 ≤ c) : IsPolyInv (fun _ => c) :=
  ⟨c, 0, hc, fun _ _ _ => ⟨hc, by simp⟩⟩

private theorem isPolyInv_inv : IsPolyInv (fun ε => 1 / ε) :=
  ⟨1, 1, by norm_num, fun _ hε0 _ => ⟨by positivity, by simp⟩⟩

private theorem isPolyInv_mono {f g : ℝ → ℝ}
    (h0 : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → 0 ≤ f ε)
    (hle : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → f ε ≤ g ε) (hg : IsPolyInv g) : IsPolyInv f := by
  rcases hg with ⟨A, E, hA, h⟩
  exact ⟨A, E, hA, fun ε hε0 hε1 => ⟨h0 ε hε0 hε1, (hle ε hε0 hε1).trans (h ε hε0 hε1).2⟩⟩

private theorem isPolyInv_add {f g : ℝ → ℝ} (hf : IsPolyInv f) (hg : IsPolyInv g) :
    IsPolyInv (fun ε => f ε + g ε) := by
  rcases hf with ⟨A₁, E₁, hA₁, h₁⟩
  rcases hg with ⟨A₂, E₂, hA₂, h₂⟩
  refine ⟨A₁ + A₂, max E₁ E₂, add_nonneg hA₁ hA₂, fun ε hε0 hε1 => ?_⟩
  have hge1 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1
  have hp1 : (1 / ε) ^ E₁ ≤ (1 / ε) ^ max E₁ E₂ := pow_le_pow_right₀ hge1 (le_max_left E₁ E₂)
  have hp2 : (1 / ε) ^ E₂ ≤ (1 / ε) ^ max E₁ E₂ := pow_le_pow_right₀ hge1 (le_max_right E₁ E₂)
  have hf' := h₁ ε hε0 hε1
  have hg' := h₂ ε hε0 hε1
  refine ⟨add_nonneg hf'.1 hg'.1, ?_⟩
  have h1' : f ε ≤ A₁ * (1 / ε) ^ max E₁ E₂ := hf'.2.trans (mul_le_mul_of_nonneg_left hp1 hA₁)
  have h2' : g ε ≤ A₂ * (1 / ε) ^ max E₁ E₂ := hg'.2.trans (mul_le_mul_of_nonneg_left hp2 hA₂)
  linarith only [h1', h2']

private theorem isPolyInv_mul {f g : ℝ → ℝ} (hf : IsPolyInv f) (hg : IsPolyInv g) :
    IsPolyInv (fun ε => f ε * g ε) := by
  rcases hf with ⟨A₁, E₁, hA₁, h₁⟩
  rcases hg with ⟨A₂, E₂, hA₂, h₂⟩
  refine ⟨A₁ * A₂, E₁ + E₂, mul_nonneg hA₁ hA₂, fun ε hε0 hε1 => ?_⟩
  have hf' := h₁ ε hε0 hε1
  have hg' := h₂ ε hε0 hε1
  refine ⟨mul_nonneg hf'.1 hg'.1, ?_⟩
  have hmul := mul_le_mul hf'.2 hg'.2 hg'.1 (mul_nonneg hA₁ (by positivity))
  have hrhs : A₁ * (1 / ε) ^ E₁ * (A₂ * (1 / ε) ^ E₂) = (A₁ * A₂) * (1 / ε) ^ (E₁ + E₂) := by
    rw [pow_add]; ring
  linarith only [hmul, hrhs]

private theorem isPolyInv_const_mul {f : ℝ → ℝ} (c : ℝ) (hc : 0 ≤ c) (hf : IsPolyInv f) :
    IsPolyInv (fun ε => c * f ε) :=
  isPolyInv_mul (isPolyInv_const c hc) hf

private theorem isPolyInv_pow {f : ℝ → ℝ} (hf : IsPolyInv f) (k : ℕ) :
    IsPolyInv (fun ε => (f ε) ^ k) := by
  induction k with
  | zero => simpa using isPolyInv_const 1 (by norm_num)
  | succ k ih =>
      simp_rw [pow_succ]
      exact isPolyInv_mul ih hf

private theorem isPolyInv_natCeil {f : ℝ → ℝ} (hf : IsPolyInv f) :
    IsPolyInv (fun ε => (Nat.ceil (f ε) : ℝ)) := by
  rcases hf with ⟨A, E, hA, h⟩
  refine ⟨A + 1, E, by linarith, fun ε hε0 hε1 => ⟨Nat.cast_nonneg _, ?_⟩⟩
  have hge1 : (1 : ℝ) ≤ (1 / ε) ^ E := one_le_pow₀ ((one_le_div hε0).mpr hε1)
  have hf' := h ε hε0 hε1
  have hlt := Nat.ceil_lt_add_one hf'.1
  linarith only [hlt, hf'.2, hge1]

private theorem two_pow_clog_le (m : ℕ) : 2 ^ Nat.clog 2 m ≤ 2 * m + 1 := by
  by_cases hm : m ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl <;> simp
  · have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by omega) (by omega)
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mp (by omega)
    have heq : Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 := by omega
    rw [heq, pow_succ]
    omega

private theorem isPolyInv_two_pow_clog {g : ℝ → ℕ}
    (hg : IsPolyInv (fun ε => (g ε : ℝ))) :
    IsPolyInv (fun ε => ((2 ^ Nat.clog 2 (g ε) : ℕ) : ℝ)) := by
  refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun ε _ _ => ?_)
    (isPolyInv_add (isPolyInv_const_mul 2 (by norm_num) hg) (isPolyInv_const 1 (by norm_num)))
  exact_mod_cast two_pow_clog_le (g ε)

private theorem isPolyInv_le_two_pow {e : ℝ → ℕ}
    (he : IsPolyInv (fun ε => ((2 ^ e ε : ℕ) : ℝ))) :
    IsPolyInv (fun ε => (e ε : ℝ)) := by
  refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun ε _ _ => ?_) he
  exact_mod_cast Nat.lt_two_pow_self.le

private theorem isPolyInv_ub_diffusion (r : ℕ) :
    IsPolyInv (fun ε => (ubSteps r ε : ℝ)) ∧
    IsPolyInv (fun ε => ((2 ^ ubRhoExp r ε : ℕ) : ℝ)) ∧
    IsPolyInv (fun ε => ((2 ^ ubFindIBRhoExp r ε : ℕ) : ℝ)) ∧
    IsPolyInv (fun ε => (ubScaleCount r ε : ℝ)) ∧
    IsPolyInv (fun ε => (ubRhoExp r ε : ℝ)) ∧
    IsPolyInv (fun ε => (ubStepsExp r ε : ℝ)) := by
  have hinvBeta : IsPolyInv (fun ε => (isoInvBeta (ubBeta ε) : ℝ)) := by
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun ε hε0 _ => ?_)
      (isPolyInv_add (isPolyInv_natCeil (isPolyInv_const_mul 12 (by norm_num) isPolyInv_inv))
        (isPolyInv_const 1 (by norm_num)))
    rw [isoInvBeta_cast_eq]; unfold ubBeta
    have heq : 1 / (ε / 12) = 12 * (1 / ε) := by field_simp [ne_of_gt hε0]
    rw [heq]
  have hK : IsPolyInv (fun ε => (isoConfK r (ubBeta ε) : ℝ)) := by
    have harg : IsPolyInv (fun ε => 6240 * ((r : ℝ) + 1) ^ 2 / (ubBeta ε) ^ 2) := by
      refine isPolyInv_mono (fun ε hε0 _ => by unfold ubBeta; positivity) (fun ε hε0 _ => ?_)
        (isPolyInv_const_mul (6240 * 144 * ((r : ℝ) + 1) ^ 2) (by positivity)
          (isPolyInv_pow isPolyInv_inv 2))
      unfold ubBeta; have hne : ε ≠ 0 := ne_of_gt hε0
      exact le_of_eq (by field_simp [hne]; ring)
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun _ _ _ => ?_)
      (isPolyInv_add (isPolyInv_natCeil harg) (isPolyInv_const 1 (by norm_num)))
    rw [isoConfK_cast_eq]
  have h2C0 : IsPolyInv (fun ε => ((2 ^ isoScaleBase r (ubBeta ε) : ℕ) : ℝ)) := by
    have hinner : IsPolyInv (fun ε =>
        ((8 * (isoConfK r (ubBeta ε)) ^ 4 * isoInvBeta (ubBeta ε) + 2 : ℕ) : ℝ)) := by
      refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun _ _ _ => ?_)
        (isPolyInv_add (isPolyInv_mul (isPolyInv_const_mul 8 (by norm_num) (isPolyInv_pow hK 4))
          hinvBeta) (isPolyInv_const 2 (by norm_num)))
      push_cast; exact le_rfl
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun ε _ _ => ?_)
      (isPolyInv_const_mul 4 (by norm_num) (isPolyInv_two_pow_clog hinner))
    rw [two_pow_isoScaleBase_cast]
  have hC0 : IsPolyInv (fun ε => (isoScaleBase r (ubBeta ε) : ℝ)) := isPolyInv_le_two_pow h2C0
  have hSlope : IsPolyInv (fun ε => (ubStepsSlopeOffset r ε : ℝ)) := by
    have hinner : IsPolyInv (fun ε =>
        ((81 * isoInvBeta (ubBeta ε) * (isoScaleBase r (ubBeta ε) + 1) + 2 : ℕ) : ℝ)) := by
      refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun _ _ _ => ?_)
        (isPolyInv_add (isPolyInv_mul (isPolyInv_const_mul 81 (by norm_num) hinvBeta)
          (isPolyInv_add hC0 (isPolyInv_const 1 (by norm_num))))
          (isPolyInv_const 2 (by norm_num)))
      push_cast; exact le_rfl
    have hclog := isPolyInv_le_two_pow (isPolyInv_two_pow_clog hinner)
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun _ _ _ => ?_)
      (isPolyInv_const_mul 4 (by norm_num) (isPolyInv_add hclog (isPolyInv_const 8 (by norm_num))))
    unfold ubStepsSlopeOffset; push_cast; exact le_rfl
  have hScaleOff : IsPolyInv (fun ε => (ubScaleOffset r ε : ℝ)) := by
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun _ _ _ => ?_)
      (isPolyInv_add (isPolyInv_add hC0 (isPolyInv_const_mul 5 (by norm_num) hSlope))
        (isPolyInv_const 2 (by norm_num)))
    unfold ubScaleOffset; push_cast; exact le_rfl
  have hPhiScale : IsPolyInv (fun ε => (ubPhiScale r ε : ℝ)) := by
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun _ _ _ => ?_)
      (isPolyInv_add (isPolyInv_add
        (isPolyInv_const_mul 2000000 (by norm_num) (isPolyInv_pow hinvBeta 6)) hScaleOff)
        (isPolyInv_const 64 (by norm_num)))
    unfold ubPhiScale; push_cast; exact le_rfl
  have h2Phi : IsPolyInv (fun ε => ((2 ^ ubPhiExp r ε : ℕ) : ℝ)) := by
    have hpow8 := isPolyInv_pow
      (isPolyInv_const_mul 1024 (by norm_num) (isPolyInv_two_pow_clog hPhiScale)) 8
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun ε _ _ => ?_) hpow8
    have hnat : ∀ m : ℕ, 2 ^ (8 * (m + 10)) = (1024 * 2 ^ m) ^ 8 := fun m => by
      rw [mul_comm 8 _, pow_mul, pow_add, show (2 : ℕ) ^ 10 = 1024 by norm_num, mul_comm]
    change ((2 ^ (8 * (Nat.clog 2 (ubPhiScale r ε) + 10)) : ℕ) : ℝ) ≤ _
    rw [hnat]; push_cast; exact le_rfl
  have hCheegB : IsPolyInv (fun ε => (isoCheegerB (ubBeta ε) (ubPhi r ε) : ℝ)) := by
    have harg : IsPolyInv (fun ε => 64 / (ubBeta ε * ubPhi r ε)) := by
      refine isPolyInv_mono
        (fun ε hε0 _ => by have := ubBeta_pos hε0; have := ubPhi_pos r ε; positivity)
        (fun ε hε0 _ => ?_)
        (isPolyInv_mul (isPolyInv_const_mul 768 (by norm_num) isPolyInv_inv) h2Phi)
      rw [ubBeta_eq_div, ubPhi_eq]
      have hne : ε ≠ 0 := ne_of_gt hε0
      have h2ne : ((2 : ℝ) ^ ubPhiExp r ε) ≠ 0 := by positivity
      exact le_of_eq (by push_cast; field_simp [hne, h2ne]; ring)
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun _ _ _ => ?_)
      (isPolyInv_add (isPolyInv_natCeil harg) (isPolyInv_const 1 (by norm_num)))
    rw [isoCheegerB_cast_eq]
  have hSteps : IsPolyInv (fun ε => (ubSteps r ε : ℝ)) := by
    have harg : IsPolyInv (fun ε => ((isoCheegerB (ubBeta ε) (ubPhi r ε) *
        (isoScaleBase r (ubBeta ε) + 1) + 16 : ℕ) : ℝ)) := by
      refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun _ _ _ => ?_)
        (isPolyInv_add (isPolyInv_mul hCheegB (isPolyInv_add hC0 (isPolyInv_const 1 (by norm_num))))
          (isPolyInv_const 16 (by norm_num)))
      push_cast; exact le_rfl
    have hpow4 := isPolyInv_pow
      (isPolyInv_const_mul 256 (by norm_num) (isPolyInv_two_pow_clog harg)) 4
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun ε _ _ => ?_) hpow4
    have hnat : ∀ m : ℕ, 2 ^ (4 * (m + 8)) = (256 * 2 ^ m) ^ 4 := fun m => by
      rw [mul_comm 4 _, pow_mul, pow_add, show (2 : ℕ) ^ 8 = 256 by norm_num, mul_comm]
    have hstep_eq : ubSteps r ε = 2 ^ (4 * (Nat.clog 2 (isoCheegerB (ubBeta ε) (ubPhi r ε) *
        (isoScaleBase r (ubBeta ε) + 1) + 16) + 8)) := rfl
    rw [hstep_eq, hnat]; push_cast; exact le_rfl
  have hStepsExp : IsPolyInv (fun ε => (ubStepsExp r ε : ℝ)) := isPolyInv_le_two_pow hSteps
  have hPart : IsPolyInv (fun ε => (isoPartSize r (ubBeta ε) (ubPhi r ε) : ℝ)) := by
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun _ _ _ => ?_)
      (isPolyInv_pow (isPolyInv_mul hK hSteps) 4)
    rw [isoPartSize_cast_eq]; unfold ubSteps; exact le_rfl
  have h2Rho : IsPolyInv (fun ε => ((2 ^ ubRhoExp r ε : ℕ) : ℝ)) := by
    have harg : IsPolyInv (fun ε => ((8 * ubSteps r ε *
        isoPartSize r (ubBeta ε) (ubPhi r ε) * isoInvBeta (ubBeta ε) + 2 : ℕ) : ℝ)) := by
      refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun _ _ _ => ?_)
        (isPolyInv_add (isPolyInv_mul
          (isPolyInv_mul (isPolyInv_const_mul 8 (by norm_num) hSteps) hPart) hinvBeta)
          (isPolyInv_const 2 (by norm_num)))
      push_cast; exact le_rfl
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun ε _ _ => ?_)
      (isPolyInv_const_mul 4 (by norm_num) (isPolyInv_two_pow_clog harg))
    have hrho_eq : ubRhoExp r ε = Nat.clog 2 (8 * ubSteps r ε *
        isoPartSize r (ubBeta ε) (ubPhi r ε) * isoInvBeta (ubBeta ε) + 2) + 2 := rfl
    rw [hrho_eq, pow_add]; push_cast; ring_nf; exact le_rfl
  have hRhoExp : IsPolyInv (fun ε => (ubRhoExp r ε : ℝ)) := isPolyInv_le_two_pow h2Rho
  have h2FindIB : IsPolyInv (fun ε => ((2 ^ ubFindIBRhoExp r ε : ℕ) : ℝ)) := by
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun ε _ _ => ?_)
      (isPolyInv_mul (isPolyInv_const_mul 8 (by norm_num) (isPolyInv_pow h2Rho 2))
        (isPolyInv_pow hSteps 2))
    have hnat : ∀ a b : ℕ, 2 ^ (2 * a + 2 * b + 3) = 8 * (2 ^ a) ^ 2 * (2 ^ b) ^ 2 := fun a b => by
      rw [pow_add, pow_add, ← pow_mul, ← pow_mul, mul_comm a 2, mul_comm b 2,
        show (2 : ℕ) ^ 3 = 8 by norm_num]; ring
    have heq : ubFindIBRhoExp r ε = 2 * ubRhoExp r ε + 2 * ubStepsExp r ε + 3 := rfl
    have hst : 2 ^ ubStepsExp r ε = ubSteps r ε := rfl
    rw [heq, hnat, hst]; push_cast; exact le_rfl
  have hScaleCount : IsPolyInv (fun ε => (ubScaleCount r ε : ℝ)) := by
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun ε _ _ => ?_)
      (isPolyInv_add (isPolyInv_add hC0 (isPolyInv_const_mul 4 (by norm_num) hStepsExp))
        (isPolyInv_const 1 (by norm_num)))
    have heq : ubScaleCount r ε = isoScaleBase r (ubBeta ε) + 4 * ubStepsExp r ε + 1 := rfl
    rw [heq]; push_cast; exact le_rfl
  exact ⟨hSteps, h2Rho, h2FindIB, hScaleCount, hRhoExp, hStepsExp⟩

/-- All upper-bound parameters (as well as `2 ^ ubRhoExp` and `2 ^ ubFindIBRhoExp`) grow at most
polynomially in `1 / ε` on `0 < ε ≤ 1`, with constants and degree depending only on `r`. -/
theorem ub_params_poly_bound (r : ℕ) :
    ∃ (A E : ℕ), 1 ≤ A ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      (ubSteps r ε : ℝ) ≤ (A : ℝ) * (1 / ε) ^ E ∧
      ((2 ^ ubRhoExp r ε : ℕ) : ℝ) ≤ (A : ℝ) * (1 / ε) ^ E ∧
      ((2 ^ ubFindIBRhoExp r ε : ℕ) : ℝ) ≤ (A : ℝ) * (1 / ε) ^ E ∧
      (ubRhoExp r ε : ℝ) ≤ (A : ℝ) * (1 / ε) ^ E ∧
      (ubHBar r ε : ℝ) ≤ (A : ℝ) * (1 / ε) ^ E ∧
      (ubSamples r ε : ℝ) ≤ (A : ℝ) * (1 / ε) ^ E ∧
      (ubBwise r ε : ℝ) ≤ (A : ℝ) * (1 / ε) ^ E ∧
      (ubDeltaExp r ε : ℝ) ≤ (A : ℝ) * (1 / ε) ^ E ∧
      (ubStepsExp r ε : ℝ) ≤ (A : ℝ) * (1 / ε) ^ E ∧
      (ubSampleExtraBits r ε : ℝ) ≤ (A : ℝ) * (1 / ε) ^ E ∧
      (ubMinN r ε : ℝ) ≤ (A : ℝ) * (1 / ε) ^ E := by
  obtain ⟨hSteps, h2Rho, h2FindIB, hScaleCount, hRhoExp, hStepsExp⟩ := isPolyInv_ub_diffusion r
  have h2Delta : IsPolyInv (fun ε => ((2 ^ ubDeltaExp r ε : ℕ) : ℝ)) := by
    have harg : IsPolyInv (fun ε => ((2 * ubSteps r ε * 2 ^ ubRhoExp r ε + 4 : ℕ) : ℝ)) := by
      refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun _ _ _ => ?_)
        (isPolyInv_add (isPolyInv_mul (isPolyInv_const_mul 2 (by norm_num) hSteps) h2Rho)
          (isPolyInv_const 4 (by norm_num)))
      push_cast; exact le_rfl
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun ε _ _ => ?_)
      (isPolyInv_const_mul 4 (by norm_num) (isPolyInv_two_pow_clog harg))
    unfold ubDeltaExp; rw [pow_add]; push_cast; ring_nf; exact le_rfl
  have hDeltaExp : IsPolyInv (fun ε => (ubDeltaExp r ε : ℝ)) := isPolyInv_le_two_pow h2Delta
  have hBwise : IsPolyInv (fun ε => (ubBwise r ε : ℝ)) := by
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun _ _ _ => ?_)
      (isPolyInv_add (isPolyInv_mul (isPolyInv_const_mul 4 (by norm_num) hSteps) h2Rho)
        (isPolyInv_const 8 (by norm_num)))
    unfold ubBwise ubBHalf; push_cast; ring_nf; exact le_rfl
  have hInvCv : IsPolyInv (fun ε => 1 / ubCv r ε) := by
    refine isPolyInv_mono (fun ε hε0 _ => div_nonneg zero_le_one (le_of_lt (ubCv_pos r hε0)))
      (fun ε hε0 _ => ?_)
      (isPolyInv_mul (isPolyInv_const_mul 768 (by norm_num) hRhoExp)
        (isPolyInv_pow isPolyInv_inv 2))
    unfold ubCv ubBeta; have hne : ε ≠ 0 := ne_of_gt hε0
    exact le_of_eq (by field_simp [hne]; ring)
  have hInvCt : IsPolyInv (fun ε => 1 / ubCt r ε) := by
    refine isPolyInv_mono (fun ε hε0 _ => div_nonneg zero_le_one (le_of_lt (ubCt_pos r hε0)))
      (fun ε hε0 _ => ?_)
      (isPolyInv_mul (isPolyInv_const_mul 64 (by norm_num) hRhoExp) isPolyInv_inv)
    unfold ubCt ubBeta; have hne : ε ≠ 0 := ne_of_gt hε0
    exact le_of_eq (by field_simp [hne]; ring)
  have hInvCf : IsPolyInv (fun ε => 1 / ubCf r ε) := by
    refine isPolyInv_mono (fun ε hε0 _ => div_nonneg zero_le_one (le_of_lt (ubCf_pos r hε0)))
      (fun ε hε0 _ => ?_)
      (isPolyInv_mul (isPolyInv_const_mul 73728 (by norm_num) (isPolyInv_pow hScaleCount 2))
        (isPolyInv_pow isPolyInv_inv 2))
    unfold ubCf ubBeta; have hne : ε ≠ 0 := ne_of_gt hε0
    exact le_of_eq (by field_simp [hne]; ring)
  have hHBar : IsPolyInv (fun ε => (ubHBar r ε : ℝ)) := by
    have harg : IsPolyInv (fun ε =>
        48 / (ε * (ubCv r ε / 8) * ubCt r ε * ubCf r ε * ubDelta r ε)) := by
      refine isPolyInv_mono (fun ε hε0 _ => by
        have := ubCv_pos r hε0; have := ubCt_pos r hε0; have := ubCf_pos r hε0
        have := ubDelta_pos r ε; positivity)
        (fun ε hε0 _ => ?_)
        (isPolyInv_mul (isPolyInv_mul (isPolyInv_const_mul 384 (by norm_num) isPolyInv_inv) hInvCv)
          (isPolyInv_mul (isPolyInv_mul hInvCt hInvCf) h2Delta))
      have hne1 : ε ≠ 0 := ne_of_gt hε0
      have hne2 : ubCv r ε ≠ 0 := ne_of_gt (ubCv_pos r hε0)
      have hne3 : ubCt r ε ≠ 0 := ne_of_gt (ubCt_pos r hε0)
      have hne4 : ubCf r ε ≠ 0 := ne_of_gt (ubCf_pos r hε0)
      rw [ubDelta_eq_inv_pow]
      have hne5 : ((2 : ℝ) ^ ubDeltaExp r ε) ≠ 0 := by positivity
      exact le_of_eq (by push_cast; field_simp [hne1, hne2, hne3, hne4, hne5]; ring)
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun _ _ _ => ?_)
      (isPolyInv_add (isPolyInv_natCeil harg) (isPolyInv_const 1 (by norm_num)))
    unfold ubHBar; push_cast; exact le_rfl
  have hSamples : IsPolyInv (fun ε => (ubSamples r ε : ℝ)) := by
    have harg : IsPolyInv (fun ε => (4 / (ubCv r ε / 8) ^ 2) *
        (96 * (ubHBar r ε : ℝ) * ((ubRhoExp r ε + 1 : ℕ) : ℝ) / ε)) := by
      refine isPolyInv_mono (fun ε hε0 _ => by have := ubCv_pos r hε0; positivity)
        (fun ε hε0 _ => ?_)
        (isPolyInv_mul
          (isPolyInv_mul (isPolyInv_const_mul 24576 (by norm_num) (isPolyInv_pow hInvCv 2)) hHBar)
          (isPolyInv_mul (isPolyInv_add hRhoExp (isPolyInv_const 1 (by norm_num))) isPolyInv_inv))
      have hne1 : ε ≠ 0 := ne_of_gt hε0
      have hne2 : ubCv r ε ≠ 0 := ne_of_gt (ubCv_pos r hε0)
      exact le_of_eq (by push_cast; field_simp [hne1, hne2]; ring)
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun _ _ _ => ?_)
      (isPolyInv_add (isPolyInv_natCeil harg) (isPolyInv_const 1 (by norm_num)))
    unfold ubSamples; push_cast; exact le_rfl
  have hExtraBits : IsPolyInv (fun ε => (ubSampleExtraBits r ε : ℝ)) := by
    have harg : IsPolyInv (fun ε => ((Nat.ceil (32 / ubCv r ε) + 2 : ℕ) : ℝ)) := by
      have h1 : IsPolyInv (fun ε => 32 / ubCv r ε) :=
        isPolyInv_mono (fun ε hε0 _ => by have := ubCv_pos r hε0; positivity)
          (fun _ _ _ => by rw [mul_one_div]) (isPolyInv_const_mul 32 (by norm_num) hInvCv)
      refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun _ _ _ => ?_)
        (isPolyInv_add (isPolyInv_natCeil h1) (isPolyInv_const 2 (by norm_num)))
      push_cast; exact le_rfl
    have hclog := isPolyInv_le_two_pow (isPolyInv_two_pow_clog harg)
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun _ _ _ => ?_)
      (isPolyInv_add hclog (isPolyInv_const 2 (by norm_num)))
    unfold ubSampleExtraBits; push_cast; exact le_rfl
  have hMinN : IsPolyInv (fun ε => (ubMinN r ε : ℝ)) := by
    have harg : IsPolyInv (fun ε => (4 * (ubBwise r ε : ℝ) ^ 2) /
        ((ubCv r ε / 4) * (ubDelta r ε) ^ 2) * (96 * (ubHBar r ε : ℝ) / ε)) := by
      refine isPolyInv_mono (fun ε hε0 _ => by
        have := ubCv_pos r hε0; have := ubDelta_pos r ε; positivity)
        (fun ε hε0 _ => ?_)
        (isPolyInv_mul
          (isPolyInv_mul (isPolyInv_const_mul 1536 (by norm_num) (isPolyInv_pow hBwise 2)) hInvCv)
          (isPolyInv_mul (isPolyInv_pow h2Delta 2) (isPolyInv_mul hHBar isPolyInv_inv)))
      have hne1 : ε ≠ 0 := ne_of_gt hε0
      have hne2 : ubCv r ε ≠ 0 := ne_of_gt (ubCv_pos r hε0)
      rw [ubDelta_eq_inv_pow]
      have hne3 : ((2 : ℝ) ^ ubDeltaExp r ε) ≠ 0 := by positivity
      exact le_of_eq (by push_cast; field_simp [hne1, hne2, hne3]; ring)
    refine isPolyInv_mono (fun _ _ _ => Nat.cast_nonneg _) (fun _ _ _ => ?_)
      (isPolyInv_add (isPolyInv_natCeil harg) (isPolyInv_const 2 (by norm_num)))
    unfold ubMinN; push_cast; exact le_rfl
  rcases hSteps with ⟨A1, E1, hA1, hb1⟩
  rcases h2Rho with ⟨A2, E2, hA2, hb2⟩
  rcases h2FindIB with ⟨A3, E3, hA3, hb3⟩
  rcases hRhoExp with ⟨A4, E4, hA4, hb4⟩
  rcases hHBar with ⟨A5, E5, hA5, hb5⟩
  rcases hSamples with ⟨A6, E6, hA6, hb6⟩
  rcases hBwise with ⟨A7, E7, hA7, hb7⟩
  rcases hDeltaExp with ⟨A8, E8, hA8, hb8⟩
  rcases hStepsExp with ⟨A9, E9, hA9, hb9⟩
  rcases hExtraBits with ⟨A10, E10, hA10, hb10⟩
  rcases hMinN with ⟨A11, E11, hA11, hb11⟩
  let Areal : ℝ := A1 + A2 + A3 + A4 + A5 + A6 + A7 + A8 + A9 + A10 + A11
  let A : ℕ := Nat.ceil Areal + 1
  let E : ℕ := E1 + E2 + E3 + E4 + E5 + E6 + E7 + E8 + E9 + E10 + E11
  have hlift : ∀ {x Ai : ℝ} {Ei : ℕ} {ε : ℝ}, 0 < ε → ε ≤ 1 →
      Ai ≤ Areal → Ei ≤ E → x ≤ Ai * (1 / ε) ^ Ei →
      x ≤ (A : ℝ) * (1 / ε) ^ E := by
    intro x Ai Ei ε hε0 hε1 hAi_le hEi_le hx
    have hge1 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1
    have hA_ge : Ai ≤ (A : ℝ) :=
      hAi_le.trans ((Nat.le_ceil Areal).trans (by dsimp only [A]; push_cast; linarith))
    have hp : (1 / ε) ^ Ei ≤ (1 / ε) ^ E := pow_le_pow_right₀ hge1 hEi_le
    exact hx.trans (mul_le_mul hA_ge hp (by positivity) (by positivity))
  refine ⟨A, E, by dsimp only [A]; omega, fun {ε} hε0 hε1 =>
    ⟨hlift hε0 hε1 (by dsimp only [Areal]; linarith) (by dsimp only [E]; omega) (hb1 ε hε0 hε1).2,
     hlift hε0 hε1 (by dsimp only [Areal]; linarith) (by dsimp only [E]; omega) (hb2 ε hε0 hε1).2,
     hlift hε0 hε1 (by dsimp only [Areal]; linarith) (by dsimp only [E]; omega) (hb3 ε hε0 hε1).2,
     hlift hε0 hε1 (by dsimp only [Areal]; linarith) (by dsimp only [E]; omega) (hb4 ε hε0 hε1).2,
     hlift hε0 hε1 (by dsimp only [Areal]; linarith) (by dsimp only [E]; omega) (hb5 ε hε0 hε1).2,
     hlift hε0 hε1 (by dsimp only [Areal]; linarith) (by dsimp only [E]; omega) (hb6 ε hε0 hε1).2,
     hlift hε0 hε1 (by dsimp only [Areal]; linarith) (by dsimp only [E]; omega) (hb7 ε hε0 hε1).2,
     hlift hε0 hε1 (by dsimp only [Areal]; linarith) (by dsimp only [E]; omega) (hb8 ε hε0 hε1).2,
     hlift hε0 hε1 (by dsimp only [Areal]; linarith) (by dsimp only [E]; omega) (hb9 ε hε0 hε1).2,
     hlift hε0 hε1 (by dsimp only [Areal]; linarith) (by dsimp only [E]; omega) (hb10 ε hε0 hε1).2,
     hlift hε0 hε1 (by dsimp only [Areal]; linarith) (by dsimp only [E]; omega) (hb11 ε hε0 hε1).2⟩⟩

end

end Papers.arxiv_2605_23509
