module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Ma, Shahryar Zehtabi, Yinan Zou,
   Taejoon Kim, Christopher G. Brinton, "Transmit Coefficients and Receive Combining Vector
   Design for OTA-FL with Imperfect CSI", arXiv:2607.16983 (v1),
   https://arxiv.org/abs/2607.16983. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_16983/README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2607_16983.ReceiveCombiningOpt
public import Papers.arxiv_2607_16983.SystemModel
public import Papers.arxiv_2607_16983.TransmitPowerOpt

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Comparison Schemes and Dominance Theorems

Formalization of the baseline transmit power and receive combining comparison schemes together
with per-device, per-round, and multi-round MSE dominance guarantees and a concrete finite
strict-dominance witness from Xiaoyan Ma, Shahryar Zehtabi, Yinan Zou, Taejoon Kim, and
Christopher G. Brinton, "Transmit Coefficients and Receive Combining Vector Design for OTA-FL with
Imperfect CSI", `arXiv:2607.16983v1`.

## Main declarations

1. **Benchmark Schemes**:
   - `avgPowerBenchmarkCoeff`, `minChannelNorm`, `channelInversionBenchmarkCoeff`,
     `worstCaseCSIPower`, `worstCaseCSICoeff`, `normalizedMRCCombining`, `modifiedMMSECombining`,
     `directCombining`: the baseline transmit power and receive combining schemes.
   - `avgPowerBenchmarkCoeff_isPowerFeasible`, `channelInversionBenchmarkCoeff_isPowerFeasible`,
     `worstCaseCSICoeff_isPowerFeasible`, `modifiedMMSECombining_isMinOn_noiseless`: feasibility
     and noiseless optimality properties of the baseline schemes.

2. **Dominance Guarantees**:
   - `optimalCoeff_deviceMSE_le_avgPower`, `optimalCoeff_deviceMSE_le_channelInversion`,
     `optimalCoeff_deviceMSE_le_worstCaseCSI`, `optimalCombining_roundMSE_le_normalizedMRC`,
     `optimalCombining_roundMSE_le_modifiedMMSE`, `optimalCombining_roundMSE_le_directCombining`,
     and their `longTermMSE` counterparts (`optimalCoeff_longTermMSE_le_*`,
     `optimalCombining_longTermMSE_le_*`).

3. **Concrete Strict Dominance Witness**:
   - `exists_benchmark_dominance_witness`: explicit `T = 2, K = 2, M = 2` witness demonstrating
     strict MSE reduction over the average-power, channel-inversion, modified-MMSE,
     normalized-MRC, and direct-combining benchmarks.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.16983v1`):
* Section V-B (Performance Comparison with Benchmark Schemes): `avgPowerBenchmarkCoeff`,
  `channelInversionBenchmarkCoeff`, `worstCaseCSIPower`, `worstCaseCSICoeff`,
  `normalizedMRCCombining`, `modifiedMMSECombining`, `directCombining`, and the dominance lemmas.

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
open Finset

namespace Papers.arxiv_2607_16983

/-! ### 1. Benchmark Schemes and Feasibility -/

section BenchmarkSchemes

/-- Average power transmission benchmark: each device transmits at constant power `Pave k` with
phase aligned to `⟪b t, hHat t k⟫_ℂ`. -/
noncomputable def avgPowerBenchmarkCoeff {T K M : ℕ} (Pave : Fin K → ℝ)
    (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (t : Fin T) (k : Fin K) : ℂ :=
  alignedCoeff (Pave k) ⟪b t, hHat t k⟫_ℂ

/-- Definitional unfolding of `avgPowerBenchmarkCoeff`. -/
@[simp, grind =]
theorem avgPowerBenchmarkCoeff_def {T K M : ℕ} (Pave : Fin K → ℝ)
    (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (t : Fin T) (k : Fin K) :
    avgPowerBenchmarkCoeff Pave b hHat t k = alignedCoeff (Pave k) ⟪b t, hHat t k⟫_ℂ :=
  rfl

/-- Minimum channel norm `min_{i ∈ Fin K} ‖hHat i‖` across devices in a single round (defaulting
to `0` when `K = 0`). -/
noncomputable def minChannelNorm {K M : ℕ} (hHat : Fin K → EuclideanSpace ℂ (Fin M)) : ℝ :=
  if hK : (Finset.univ : Finset (Fin K)).Nonempty then
    (Finset.univ : Finset (Fin K)).inf' hK (fun i ↦ ‖hHat i‖)
  else 0

/-- Definitional unfolding of `minChannelNorm`. -/
theorem minChannelNorm_def {K M : ℕ} (hHat : Fin K → EuclideanSpace ℂ (Fin M)) :
    minChannelNorm hHat =
      if hK : (Finset.univ : Finset (Fin K)).Nonempty then
        (Finset.univ : Finset (Fin K)).inf' hK (fun i ↦ ‖hHat i‖)
      else 0 :=
  rfl

/-- Non-negativity of `minChannelNorm`. -/
theorem minChannelNorm_nonneg {K M : ℕ} (hHat : Fin K → EuclideanSpace ℂ (Fin M)) :
    0 ≤ minChannelNorm hHat := by
  rw [minChannelNorm_def]
  split_ifs with hK
  · exact Finset.le_inf' hK _ fun i _ ↦ norm_nonneg (hHat i)
  · exact le_rfl

/-- Every device's channel norm `‖hHat k‖` dominates `minChannelNorm hHat`. -/
theorem minChannelNorm_le {K M : ℕ} (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    minChannelNorm hHat ≤ ‖hHat k‖ := by
  have hK : (Finset.univ : Finset (Fin K)).Nonempty := ⟨k, Finset.mem_univ k⟩
  simp only [minChannelNorm_def, hK, ↓reduceDIte]
  exact Finset.inf'_le (fun i ↦ ‖hHat i‖) (Finset.mem_univ k)

/-- Channel inversion power control benchmark: each device scales its transmit amplitude by
`minChannelNorm (hHat t) * ‖hHat t k‖⁻¹` with aligned phase. -/
noncomputable def channelInversionBenchmarkCoeff {T K M : ℕ} (Pave : Fin K → ℝ)
    (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (t : Fin T) (k : Fin K) : ℂ :=
  alignedCoeff (Pave k * (minChannelNorm (hHat t) * ‖hHat t k‖⁻¹) ^ 2)
    ⟪b t, hHat t k⟫_ℂ

/-- Definitional unfolding of `channelInversionBenchmarkCoeff`. -/
@[simp, grind =]
theorem channelInversionBenchmarkCoeff_def {T K M : ℕ} (Pave : Fin K → ℝ)
    (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (t : Fin T) (k : Fin K) :
    channelInversionBenchmarkCoeff Pave b hHat t k =
      alignedCoeff (Pave k * (minChannelNorm (hHat t) * ‖hHat t k‖⁻¹) ^ 2)
        ⟪b t, hHat t k⟫_ℂ :=
  rfl

/-- Explicit amplitude-ratio form of `channelInversionBenchmarkCoeff` when `0 ≤ Pave k`. -/
theorem channelInversionBenchmarkCoeff_eq_mul_phaseAlign {T K M : ℕ} {Pave : Fin K → ℝ}
    (hPave : ∀ k, 0 ≤ Pave k) (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (t : Fin T) (k : Fin K) :
    channelInversionBenchmarkCoeff Pave b hHat t k =
      ((Real.sqrt (Pave k) * (minChannelNorm (hHat t) / ‖hHat t k‖) : ℝ) : ℂ) *
        phaseAlign ⟪b t, hHat t k⟫_ℂ := by
  have hr : 0 ≤ minChannelNorm (hHat t) * ‖hHat t k‖⁻¹ :=
    mul_nonneg (minChannelNorm_nonneg (hHat t)) (inv_nonneg.mpr (norm_nonneg _))
  rw [channelInversionBenchmarkCoeff_def, alignedCoeff_def, Real.sqrt_mul (hPave k),
    Real.sqrt_sq hr, div_eq_mul_inv]

/-- Worst-case CSI-aware power control benchmark: devices in the full-power group
(`fullPower = true`) transmit at `Pave` (capped at `Pmax`), while remaining devices apply
worst-case CSI-regularized channel inversion `(effGain / (aStar * (effGain ^ 2 + sigmaH2))) ^ 2`
capped at `Pmax`. -/
noncomputable def worstCaseCSIPower (aStar sigmaH2 Pmax Pave : ℝ) (fullPower : Bool)
    (effGain : ℝ) : ℝ :=
  min (if fullPower then Pave else (effGain / (aStar * (effGain ^ 2 + sigmaH2))) ^ 2) Pmax

/-- Definitional unfolding of `worstCaseCSIPower`. -/
@[simp, grind =]
theorem worstCaseCSIPower_def (aStar sigmaH2 Pmax Pave : ℝ) (fullPower : Bool)
    (effGain : ℝ) :
    worstCaseCSIPower aStar sigmaH2 Pmax Pave fullPower effGain =
      min (if fullPower then Pave else (effGain / (aStar * (effGain ^ 2 + sigmaH2))) ^ 2)
        Pmax :=
  rfl

/-- Non-negativity of `worstCaseCSIPower` whenever `0 ≤ Pave` and `0 ≤ Pmax`. -/
theorem worstCaseCSIPower_nonneg (aStar sigmaH2 : ℝ) {Pmax Pave : ℝ}
    (hPmax : 0 ≤ Pmax) (hPave : 0 ≤ Pave) (fullPower : Bool) (effGain : ℝ) :
    0 ≤ worstCaseCSIPower aStar sigmaH2 Pmax Pave fullPower effGain := by
  rw [worstCaseCSIPower_def]
  refine le_min ?_ hPmax
  cases fullPower
  · exact sq_nonneg _
  · exact hPave

/-- Peak power bound for `worstCaseCSIPower`. -/
theorem worstCaseCSIPower_le_max (aStar sigmaH2 Pmax Pave : ℝ) (fullPower : Bool)
    (effGain : ℝ) :
    worstCaseCSIPower aStar sigmaH2 Pmax Pave fullPower effGain ≤ Pmax :=
  min_le_right _ _

/-- Complex transmit coefficients for the worst-case CSI-aware power control benchmark. -/
noncomputable def worstCaseCSICoeff {T K M : ℕ} (aStar sigmaH2 : ℝ)
    (Pmax Pave : Fin K → ℝ) (fullPower : Fin T → Fin K → Bool)
    (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (t : Fin T) (k : Fin K) : ℂ :=
  alignedCoeff
    (worstCaseCSIPower aStar sigmaH2 (Pmax k) (Pave k) (fullPower t k) ‖⟪b t, hHat t k⟫_ℂ‖)
    ⟪b t, hHat t k⟫_ℂ

/-- Definitional unfolding of `worstCaseCSICoeff`. -/
@[simp, grind =]
theorem worstCaseCSICoeff_def {T K M : ℕ} (aStar sigmaH2 : ℝ)
    (Pmax Pave : Fin K → ℝ) (fullPower : Fin T → Fin K → Bool)
    (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (t : Fin T) (k : Fin K) :
    worstCaseCSICoeff aStar sigmaH2 Pmax Pave fullPower b hHat t k =
      alignedCoeff
        (worstCaseCSIPower aStar sigmaH2 (Pmax k) (Pave k) (fullPower t k) ‖⟪b t, hHat t k⟫_ℂ‖)
        ⟪b t, hHat t k⟫_ℂ :=
  rfl

/-- Normalized maximum-ratio combining (MRC) benchmark:
`b_MRC = ∑ k, ((‖hHat k‖ ^ 2 : ℝ) : ℂ)⁻¹ • hHat k`. -/
noncomputable def normalizedMRCCombining {K M : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  ∑ k : Fin K, ((‖hHat k‖ ^ 2 : ℝ) : ℂ)⁻¹ • hHat k

/-- Definitional unfolding of `normalizedMRCCombining`. -/
theorem normalizedMRCCombining_def {K M : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) :
    normalizedMRCCombining hHat = ∑ k : Fin K, ((‖hHat k‖ ^ 2 : ℝ) : ℂ)⁻¹ • hHat k :=
  rfl

/-- Coordinate evaluation of `normalizedMRCCombining`. -/
@[simp, grind =]
theorem normalizedMRCCombining_apply {K M : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (i : Fin M) :
    normalizedMRCCombining hHat i = ∑ k : Fin K, ((‖hHat k‖ ^ 2 : ℝ) : ℂ)⁻¹ * hHat k i := by
  simp [normalizedMRCCombining]

/-- Modified MMSE receive combining benchmark omitting channel-estimation-error variance
(`sigmaH2 = 0`), defined by `optimalCombiningVec (effChannel hHat mu) sigma02`. -/
noncomputable def modifiedMMSECombining {K M : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ) (sigma02 : ℝ) :
    EuclideanSpace ℂ (Fin M) :=
  optimalCombiningVec (effChannel hHat mu) sigma02

/-- Definitional unfolding of `modifiedMMSECombining`. -/
theorem modifiedMMSECombining_def {K M : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ) (sigma02 : ℝ) :
    modifiedMMSECombining hHat mu sigma02 =
      optimalCombiningVec (effChannel hHat mu) sigma02 :=
  rfl

/-- Underlying vector evaluation of `modifiedMMSECombining`. -/
@[simp, grind =]
theorem ofLp_modifiedMMSECombining {K M : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ) (sigma02 : ℝ) :
    WithLp.ofLp (modifiedMMSECombining hHat mu sigma02) =
      Matrix.mulVec (combiningMatrix (effChannel hHat mu) sigma02)⁻¹
        (WithLp.ofLp (combiningRHS (effChannel hHat mu))) :=
  rfl

/-- Direct combining benchmark: all-ones combining vector in `ℂ^M`. -/
noncomputable def directCombining (M : ℕ) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 (fun _ : Fin M ↦ (1 : ℂ))

/-- Definitional unfolding of `directCombining`. -/
@[simp, grind =]
theorem directCombining_def (M : ℕ) :
    directCombining M = WithLp.toLp 2 (fun _ : Fin M ↦ (1 : ℂ)) :=
  rfl

/-- Coordinate evaluation of `directCombining`. -/
@[simp, grind =]
theorem directCombining_apply (M : ℕ) (i : Fin M) :
    directCombining M i = 1 :=
  rfl

/-- Power feasibility of `avgPowerBenchmarkCoeff`. -/
theorem avgPowerBenchmarkCoeff_isPowerFeasible {T K M : ℕ} (hT : 0 < T)
    {Pmax Pave : Fin K → ℝ} (hBud : ∀ k, 0 ≤ Pave k ∧ Pave k ≤ Pmax k)
    (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) :
    IsPowerFeasible Pmax Pave (avgPowerBenchmarkCoeff Pave b hHat) := by
  refine isPowerFeasible_of_forall_le hT Pmax Pave (fun k ↦ (hBud k).2) _ fun k t ↦ ?_
  rw [avgPowerBenchmarkCoeff_def, norm_sq_alignedCoeff (hBud k).1]

/-- Power feasibility of `channelInversionBenchmarkCoeff`. -/
theorem channelInversionBenchmarkCoeff_isPowerFeasible {T K M : ℕ} (hT : 0 < T)
    {Pmax Pave : Fin K → ℝ} (hBud : ∀ k, 0 ≤ Pave k ∧ Pave k ≤ Pmax k)
    (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) :
    IsPowerFeasible Pmax Pave (channelInversionBenchmarkCoeff Pave b hHat) := by
  refine isPowerFeasible_of_forall_le hT Pmax Pave (fun k ↦ (hBud k).2) _ fun k t ↦ ?_
  set r : ℝ := minChannelNorm (hHat t) * ‖hHat t k‖⁻¹
  have hr_nonneg : 0 ≤ r :=
    mul_nonneg (minChannelNorm_nonneg (hHat t)) (inv_nonneg.mpr (norm_nonneg _))
  have hr_le_one : r ≤ 1 := by
    rcases eq_or_lt_of_le (norm_nonneg (hHat t k)) with hzero | hpos
    · simp [r, ← hzero]
    · calc
        minChannelNorm (hHat t) * ‖hHat t k‖⁻¹
          ≤ ‖hHat t k‖ * ‖hHat t k‖⁻¹ :=
            mul_le_mul_of_nonneg_right (minChannelNorm_le (hHat t) k) (inv_nonneg.mpr hpos.le)
        _ = 1 := mul_inv_cancel₀ hpos.ne'
  have hr2_le : r ^ 2 ≤ 1 := by nlinarith
  have hP_nonneg : 0 ≤ Pave k * r ^ 2 := mul_nonneg (hBud k).1 (sq_nonneg r)
  rw [channelInversionBenchmarkCoeff_def, norm_sq_alignedCoeff hP_nonneg]
  calc
    Pave k * r ^ 2 ≤ Pave k * 1 := mul_le_mul_of_nonneg_left hr2_le (hBud k).1
    _ = Pave k := mul_one _

/-- Power feasibility of `worstCaseCSICoeff` when its average-power condition holds. -/
theorem worstCaseCSICoeff_isPowerFeasible {T K M : ℕ} (aStar sigmaH2 : ℝ)
    {Pmax Pave : Fin K → ℝ} (hBud : ∀ k, 0 ≤ Pave k ∧ Pave k ≤ Pmax k)
    (fullPower : Fin T → Fin K → Bool) (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    (hAvg : ∀ k, (T : ℝ)⁻¹ * ∑ t : Fin T,
      worstCaseCSIPower aStar sigmaH2 (Pmax k) (Pave k) (fullPower t k) ‖⟪b t, hHat t k⟫_ℂ‖ ≤
      Pave k) :
    IsPowerFeasible Pmax Pave (worstCaseCSICoeff aStar sigmaH2 Pmax Pave fullPower b hHat) := by
  have hPowNonneg : ∀ k t,
      0 ≤ worstCaseCSIPower aStar sigmaH2 (Pmax k) (Pave k) (fullPower t k)
        ‖⟪b t, hHat t k⟫_ℂ‖ := fun k t ↦
    worstCaseCSIPower_nonneg aStar sigmaH2 ((hBud k).1.trans (hBud k).2) (hBud k).1 _ _
  rw [isPowerFeasible_iff]
  refine ⟨fun k t ↦ ?_, fun k ↦ ?_⟩
  · rw [worstCaseCSICoeff_def, norm_sq_alignedCoeff (hPowNonneg k t)]
    exact worstCaseCSIPower_le_max _ _ _ _ _ _
  · simp_rw [worstCaseCSICoeff_def, norm_sq_alignedCoeff (hPowNonneg k _)]
    exact hAvg k

end BenchmarkSchemes

/-! ### 2. MSE Dominance Theorems -/

section DominanceTheorems

/-- For every device `k`, `optimalTransmitCoeff` achieves at most the `deviceMSE` of
`avgPowerBenchmarkCoeff`. -/
theorem optimalCoeff_deviceMSE_le_avgPower {T K M : ℕ} (hT : 0 < T)
    {Pmax Pave : Fin K → ℝ} (hBud : ∀ k, 0 ≤ Pave k ∧ Pave k ≤ Pmax k)
    (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaH2 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (k : Fin K) :
    let z : Fin T → ℂ := fun t ↦ ⟪b t, hHat t k⟫_ℂ
    let c : Fin T → ℝ := fun t ↦ sigmaH2 * ‖b t‖ ^ 2
    deviceMSE z c (optimalTransmitCoeff z c (Pmax k) (Pave k)) ≤
      deviceMSE z c (fun t ↦ avgPowerBenchmarkCoeff Pave b hHat t k) := by
  have hfeas := avgPowerBenchmarkCoeff_isPowerFeasible hT hBud b hHat
  have hc : ∀ t, 0 ≤ sigmaH2 * ‖b t‖ ^ 2 := fun t ↦ mul_nonneg hsigmaH2 (sq_nonneg _)
  exact theorem2_optimalCoeff_isMinOn hc (fun t ↦ hfeas.1 k t) (hfeas.2 k)

/-- For every device `k`, `optimalTransmitCoeff` achieves at most the `deviceMSE` of
`channelInversionBenchmarkCoeff`. -/
theorem optimalCoeff_deviceMSE_le_channelInversion {T K M : ℕ} (hT : 0 < T)
    {Pmax Pave : Fin K → ℝ} (hBud : ∀ k, 0 ≤ Pave k ∧ Pave k ≤ Pmax k)
    (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaH2 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (k : Fin K) :
    let z : Fin T → ℂ := fun t ↦ ⟪b t, hHat t k⟫_ℂ
    let c : Fin T → ℝ := fun t ↦ sigmaH2 * ‖b t‖ ^ 2
    deviceMSE z c (optimalTransmitCoeff z c (Pmax k) (Pave k)) ≤
      deviceMSE z c (fun t ↦ channelInversionBenchmarkCoeff Pave b hHat t k) := by
  have hfeas := channelInversionBenchmarkCoeff_isPowerFeasible hT hBud b hHat
  have hc : ∀ t, 0 ≤ sigmaH2 * ‖b t‖ ^ 2 := fun t ↦ mul_nonneg hsigmaH2 (sq_nonneg _)
  exact theorem2_optimalCoeff_isMinOn hc (fun t ↦ hfeas.1 k t) (hfeas.2 k)

/-- For every device `k`, `optimalTransmitCoeff` achieves at most the `deviceMSE` of
`worstCaseCSICoeff` whenever the latter meets its average budget. -/
theorem optimalCoeff_deviceMSE_le_worstCaseCSI {T K M : ℕ} (aStar : ℝ)
    {Pmax Pave : Fin K → ℝ} (hBud : ∀ k, 0 ≤ Pave k ∧ Pave k ≤ Pmax k)
    (fullPower : Fin T → Fin K → Bool) (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaH2 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2)
    (hAvg : ∀ k, (T : ℝ)⁻¹ * ∑ t : Fin T,
      worstCaseCSIPower aStar sigmaH2 (Pmax k) (Pave k) (fullPower t k) ‖⟪b t, hHat t k⟫_ℂ‖ ≤
      Pave k)
    (k : Fin K) :
    let z : Fin T → ℂ := fun t ↦ ⟪b t, hHat t k⟫_ℂ
    let c : Fin T → ℝ := fun t ↦ sigmaH2 * ‖b t‖ ^ 2
    deviceMSE z c (optimalTransmitCoeff z c (Pmax k) (Pave k)) ≤
      deviceMSE z c (fun t ↦ worstCaseCSICoeff aStar sigmaH2 Pmax Pave fullPower b hHat t k) := by
  have hfeas := worstCaseCSICoeff_isPowerFeasible aStar sigmaH2 hBud fullPower b hHat hAvg
  have hc : ∀ t, 0 ≤ sigmaH2 * ‖b t‖ ^ 2 := fun t ↦ mul_nonneg hsigmaH2 (sq_nonneg _)
  exact theorem2_optimalCoeff_isMinOn hc (fun t ↦ hfeas.1 k t) (hfeas.2 k)

/-- Exact equivalence between `roundMSE` and `combiningRoundObj`. -/
theorem roundMSE_eq_combiningRoundObj {K M : ℕ} (b : EuclideanSpace ℂ (Fin M))
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    (sigmaH2 sigma02 : ℝ) :
    roundMSE b hHat mu sigmaH2 sigma02 =
      combiningRoundObj hHat mu sigmaH2 sigma02 b := by
  rw [roundMSE_def, combiningRoundObj_apply]

/-- Global optimality of `modifiedMMSECombining` for the noiseless-CSI (`sigmaH2 = 0`) per-round
MSE whenever `0 < sigma02`. -/
theorem modifiedMMSECombining_isMinOn_noiseless {K M : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ) {sigma02 : ℝ}
    (hsigma02 : 0 < sigma02) (b : EuclideanSpace ℂ (Fin M)) :
    roundMSE (modifiedMMSECombining hHat mu sigma02) hHat mu 0 sigma02 ≤
      roundMSE b hHat mu 0 sigma02 := by
  have hbeta : effNoiseVar mu 0 sigma02 = sigma02 := by simp [effNoiseVar_def]
  have hbeta_pos : 0 < effNoiseVar mu 0 sigma02 := by rwa [hbeta]
  rw [roundMSE_eq_combiningRoundObj, roundMSE_eq_combiningRoundObj, modifiedMMSECombining_def]
  have hMin := theorem3_combiningVec_isMinOn hHat mu le_rfl hsigma02.le hbeta_pos b
  rwa [hbeta] at hMin

/-- Per-round `roundMSE` dominance of `optimalCombiningVec` over `normalizedMRCCombining`. -/
theorem optimalCombining_roundMSE_le_normalizedMRC {K M : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    {sigmaH2 sigma02 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (hsigma02 : 0 ≤ sigma02)
    (hbeta : 0 < effNoiseVar mu sigmaH2 sigma02) :
    roundMSE (optimalCombiningVec (effChannel hHat mu) (effNoiseVar mu sigmaH2 sigma02))
        hHat mu sigmaH2 sigma02 ≤
      roundMSE (normalizedMRCCombining hHat) hHat mu sigmaH2 sigma02 := by
  rw [roundMSE_eq_combiningRoundObj, roundMSE_eq_combiningRoundObj]
  exact theorem3_combiningVec_isMinOn hHat mu hsigmaH2 hsigma02 hbeta
    (normalizedMRCCombining hHat)

/-- Per-round `roundMSE` dominance of `optimalCombiningVec` over `modifiedMMSECombining`. -/
theorem optimalCombining_roundMSE_le_modifiedMMSE {K M : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    {sigmaH2 sigma02 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (hsigma02 : 0 ≤ sigma02)
    (hbeta : 0 < effNoiseVar mu sigmaH2 sigma02) :
    roundMSE (optimalCombiningVec (effChannel hHat mu) (effNoiseVar mu sigmaH2 sigma02))
        hHat mu sigmaH2 sigma02 ≤
      roundMSE (modifiedMMSECombining hHat mu sigma02) hHat mu sigmaH2 sigma02 := by
  rw [roundMSE_eq_combiningRoundObj, roundMSE_eq_combiningRoundObj]
  exact theorem3_combiningVec_isMinOn hHat mu hsigmaH2 hsigma02 hbeta
    (modifiedMMSECombining hHat mu sigma02)

/-- Per-round `roundMSE` dominance of `optimalCombiningVec` over `directCombining`. -/
theorem optimalCombining_roundMSE_le_directCombining {K M : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    {sigmaH2 sigma02 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (hsigma02 : 0 ≤ sigma02)
    (hbeta : 0 < effNoiseVar mu sigmaH2 sigma02) :
    roundMSE (optimalCombiningVec (effChannel hHat mu) (effNoiseVar mu sigmaH2 sigma02))
        hHat mu sigmaH2 sigma02 ≤
      roundMSE (directCombining M) hHat mu sigmaH2 sigma02 := by
  rw [roundMSE_eq_combiningRoundObj, roundMSE_eq_combiningRoundObj]
  exact theorem3_combiningVec_isMinOn hHat mu hsigmaH2 hsigma02 hbeta (directCombining M)

/-- Device-wise decomposition of multi-round `longTermMSE` in terms of `deviceMSE`. -/
theorem longTermMSE_eq_sum_deviceMSE {T K M : ℕ} (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin T → Fin K → ℂ)
    (sigmaH2 sigma02 : ℝ) :
    longTermMSE b hHat mu sigmaH2 sigma02 =
      (∑ k : Fin K,
        deviceMSE (fun t ↦ ⟪b t, hHat t k⟫_ℂ) (fun t ↦ sigmaH2 * ‖b t‖ ^ 2)
          (fun t ↦ mu t k)) +
        ∑ t : Fin T, ‖b t‖ ^ 2 * sigma02 := by
  rw [longTermMSE_def]
  simp_rw [roundMSE_def, deviceMSE_def, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun t k ↦ ‖⟪b t, hHat t k⟫_ℂ * mu t k - 1‖ ^ 2)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun t k ↦ ‖mu t k‖ ^ 2 * sigmaH2 * ‖b t‖ ^ 2)]
  have hMul :
      (∑ k : Fin K, ∑ t : Fin T, ‖mu t k‖ ^ 2 * sigmaH2 * ‖b t‖ ^ 2) =
        ∑ k : Fin K, ∑ t : Fin T, ‖mu t k‖ ^ 2 * (sigmaH2 * ‖b t‖ ^ 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [hMul]

/-- Multi-round `longTermMSE` dominance of the optimal transmit coefficients over
`avgPowerBenchmarkCoeff`. -/
theorem optimalCoeff_longTermMSE_le_avgPower {T K M : ℕ} (hT : 0 < T)
    {Pmax Pave : Fin K → ℝ} (hBud : ∀ k, 0 ≤ Pave k ∧ Pave k ≤ Pmax k)
    (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaH2 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (sigma02 : ℝ) :
    let muStar : Fin T → Fin K → ℂ := fun t k ↦
      optimalTransmitCoeff (fun s ↦ ⟪b s, hHat s k⟫_ℂ) (fun s ↦ sigmaH2 * ‖b s‖ ^ 2)
        (Pmax k) (Pave k) t
    longTermMSE b hHat muStar sigmaH2 sigma02 ≤
      longTermMSE b hHat (avgPowerBenchmarkCoeff Pave b hHat) sigmaH2 sigma02 := by
  dsimp only
  rw [longTermMSE_eq_sum_deviceMSE, longTermMSE_eq_sum_deviceMSE]
  refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) le_rfl
  exact optimalCoeff_deviceMSE_le_avgPower hT hBud b hHat hsigmaH2 k

/-- Multi-round `longTermMSE` dominance of the optimal transmit coefficients over
`channelInversionBenchmarkCoeff`. -/
theorem optimalCoeff_longTermMSE_le_channelInversion {T K M : ℕ} (hT : 0 < T)
    {Pmax Pave : Fin K → ℝ} (hBud : ∀ k, 0 ≤ Pave k ∧ Pave k ≤ Pmax k)
    (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaH2 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (sigma02 : ℝ) :
    let muStar : Fin T → Fin K → ℂ := fun t k ↦
      optimalTransmitCoeff (fun s ↦ ⟪b s, hHat s k⟫_ℂ) (fun s ↦ sigmaH2 * ‖b s‖ ^ 2)
        (Pmax k) (Pave k) t
    longTermMSE b hHat muStar sigmaH2 sigma02 ≤
      longTermMSE b hHat (channelInversionBenchmarkCoeff Pave b hHat) sigmaH2 sigma02 := by
  dsimp only
  rw [longTermMSE_eq_sum_deviceMSE, longTermMSE_eq_sum_deviceMSE]
  refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) le_rfl
  exact optimalCoeff_deviceMSE_le_channelInversion hT hBud b hHat hsigmaH2 k

/-- Multi-round `longTermMSE` dominance of the optimal transmit coefficients over
`worstCaseCSICoeff` whenever the latter meets its average budget. -/
theorem optimalCoeff_longTermMSE_le_worstCaseCSI {T K M : ℕ} (aStar : ℝ)
    {Pmax Pave : Fin K → ℝ} (hBud : ∀ k, 0 ≤ Pave k ∧ Pave k ≤ Pmax k)
    (fullPower : Fin T → Fin K → Bool) (b : Fin T → EuclideanSpace ℂ (Fin M))
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaH2 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (sigma02 : ℝ)
    (hAvg : ∀ k, (T : ℝ)⁻¹ * ∑ t : Fin T,
      worstCaseCSIPower aStar sigmaH2 (Pmax k) (Pave k) (fullPower t k) ‖⟪b t, hHat t k⟫_ℂ‖ ≤
      Pave k) :
    let muStar : Fin T → Fin K → ℂ := fun t k ↦
      optimalTransmitCoeff (fun s ↦ ⟪b s, hHat s k⟫_ℂ) (fun s ↦ sigmaH2 * ‖b s‖ ^ 2)
        (Pmax k) (Pave k) t
    longTermMSE b hHat muStar sigmaH2 sigma02 ≤
      longTermMSE b hHat (worstCaseCSICoeff aStar sigmaH2 Pmax Pave fullPower b hHat)
        sigmaH2 sigma02 := by
  dsimp only
  rw [longTermMSE_eq_sum_deviceMSE, longTermMSE_eq_sum_deviceMSE]
  refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) le_rfl
  exact optimalCoeff_deviceMSE_le_worstCaseCSI aStar hBud fullPower b hHat hsigmaH2 hAvg k

/-- Multi-round `longTermMSE` dominance of the optimal combining vectors over
`normalizedMRCCombining`. -/
theorem optimalCombining_longTermMSE_le_normalizedMRC {T K M : ℕ}
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin T → Fin K → ℂ)
    {sigmaH2 sigma02 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (hsigma02 : 0 ≤ sigma02)
    (hbeta : ∀ t, 0 < effNoiseVar (mu t) sigmaH2 sigma02) :
    let bStar : Fin T → EuclideanSpace ℂ (Fin M) := fun t ↦
      optimalCombiningVec (effChannel (hHat t) (mu t)) (effNoiseVar (mu t) sigmaH2 sigma02)
    longTermMSE bStar hHat mu sigmaH2 sigma02 ≤
      longTermMSE (fun t ↦ normalizedMRCCombining (hHat t)) hHat mu sigmaH2 sigma02 := by
  dsimp only
  rw [longTermMSE_def, longTermMSE_def]
  exact Finset.sum_le_sum fun t _ ↦
    optimalCombining_roundMSE_le_normalizedMRC (hHat t) (mu t) hsigmaH2 hsigma02 (hbeta t)

/-- Multi-round `longTermMSE` dominance of the optimal combining vectors over
`modifiedMMSECombining`. -/
theorem optimalCombining_longTermMSE_le_modifiedMMSE {T K M : ℕ}
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin T → Fin K → ℂ)
    {sigmaH2 sigma02 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (hsigma02 : 0 ≤ sigma02)
    (hbeta : ∀ t, 0 < effNoiseVar (mu t) sigmaH2 sigma02) :
    let bStar : Fin T → EuclideanSpace ℂ (Fin M) := fun t ↦
      optimalCombiningVec (effChannel (hHat t) (mu t)) (effNoiseVar (mu t) sigmaH2 sigma02)
    longTermMSE bStar hHat mu sigmaH2 sigma02 ≤
      longTermMSE (fun t ↦ modifiedMMSECombining (hHat t) (mu t) sigma02) hHat mu
        sigmaH2 sigma02 := by
  dsimp only
  rw [longTermMSE_def, longTermMSE_def]
  exact Finset.sum_le_sum fun t _ ↦
    optimalCombining_roundMSE_le_modifiedMMSE (hHat t) (mu t) hsigmaH2 hsigma02 (hbeta t)

/-- Multi-round `longTermMSE` dominance of the optimal combining vectors over `directCombining`. -/
theorem optimalCombining_longTermMSE_le_directCombining {T K M : ℕ}
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (mu : Fin T → Fin K → ℂ)
    {sigmaH2 sigma02 : ℝ} (hsigmaH2 : 0 ≤ sigmaH2) (hsigma02 : 0 ≤ sigma02)
    (hbeta : ∀ t, 0 < effNoiseVar (mu t) sigmaH2 sigma02) :
    let bStar : Fin T → EuclideanSpace ℂ (Fin M) := fun t ↦
      optimalCombiningVec (effChannel (hHat t) (mu t)) (effNoiseVar (mu t) sigmaH2 sigma02)
    longTermMSE bStar hHat mu sigmaH2 sigma02 ≤
      longTermMSE (fun _ ↦ directCombining M) hHat mu sigmaH2 sigma02 := by
  dsimp only
  rw [longTermMSE_def, longTermMSE_def]
  exact Finset.sum_le_sum fun t _ ↦
    optimalCombining_roundMSE_le_directCombining (hHat t) (mu t) hsigmaH2 hsigma02 (hbeta t)

end DominanceTheorems

/-! ### 3. Concrete Strict Dominance Witness -/

section StrictDominanceWitness

private lemma complex_inner_fin2_eq (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, y⟫_ℂ = star (x 0) * y 0 + star (x 1) * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, starRingEnd_apply, mul_comm]

private lemma norm_sq_fin2_complex (x : EuclideanSpace ℂ (Fin 2)) :
    ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- Concrete `T = 2, K = 2, M = 2` non-vacuity and strict benchmark-dominance witness:
1. For `Pmax = 2`, `Pave = 1`, `sigmaH2 = 1 / 2`, `b t = (1, 0)`, `hHat 0 = ((2, 0), (1, 0))`, and
   `hHat 1 = ((1, 0), (1, 0))`, `optimalTransmitCoeff` for device `0` is power-feasible and
   achieves `deviceMSE = 4 / 9`, strictly outperforming both `avgPowerBenchmarkCoeff` (`2`) and
   `channelInversionBenchmarkCoeff` (`5 / 8`);
2. For single-round orthogonal asymmetric channels `hHat₀ = ((2, 0), (0, 1))`, `mu₀ = (1, 1)`,
   `sigmaH2 = 1 / 2`, and `sigma02 = 1`, `optimalCombiningVec` achieves `roundMSE = 1`, strictly
   outperforming `modifiedMMSECombining` (`111 / 100`), `normalizedMRCCombining` (`5 / 2`), and
   `directCombining 2` (`5`). -/
theorem exists_benchmark_dominance_witness :
    ∃ (Pmax Pave : Fin 2 → ℝ) (b : Fin 2 → EuclideanSpace ℂ (Fin 2))
      (hHat : Fin 2 → Fin 2 → EuclideanSpace ℂ (Fin 2))
      (hHat₀ : Fin 2 → EuclideanSpace ℂ (Fin 2)) (mu₀ : Fin 2 → ℂ)
      (sigmaH2 sigma02 : ℝ),
      (∀ k, 0 < Pave k ∧ Pave k < Pmax k) ∧
      0 < sigmaH2 ∧ 0 < sigma02 ∧
      IsPowerFeasible Pmax Pave (fun t k ↦
        optimalTransmitCoeff (fun s ↦ ⟪b s, hHat s k⟫_ℂ) (fun s ↦ sigmaH2 * ‖b s‖ ^ 2)
          (Pmax k) (Pave k) t) ∧
      deviceMSE (fun t ↦ ⟪b t, hHat t 0⟫_ℂ) (fun t ↦ sigmaH2 * ‖b t‖ ^ 2)
          (optimalTransmitCoeff (fun s ↦ ⟪b s, hHat s 0⟫_ℂ) (fun s ↦ sigmaH2 * ‖b s‖ ^ 2)
            (Pmax 0) (Pave 0)) <
        deviceMSE (fun t ↦ ⟪b t, hHat t 0⟫_ℂ) (fun t ↦ sigmaH2 * ‖b t‖ ^ 2)
          (fun t ↦ avgPowerBenchmarkCoeff Pave b hHat t 0) ∧
      deviceMSE (fun t ↦ ⟪b t, hHat t 0⟫_ℂ) (fun t ↦ sigmaH2 * ‖b t‖ ^ 2)
          (optimalTransmitCoeff (fun s ↦ ⟪b s, hHat s 0⟫_ℂ) (fun s ↦ sigmaH2 * ‖b s‖ ^ 2)
            (Pmax 0) (Pave 0)) <
        deviceMSE (fun t ↦ ⟪b t, hHat t 0⟫_ℂ) (fun t ↦ sigmaH2 * ‖b t‖ ^ 2)
          (fun t ↦ channelInversionBenchmarkCoeff Pave b hHat t 0) ∧
      roundMSE (optimalCombiningVec (effChannel hHat₀ mu₀) (effNoiseVar mu₀ sigmaH2 sigma02))
          hHat₀ mu₀ sigmaH2 sigma02 <
        roundMSE (modifiedMMSECombining hHat₀ mu₀ sigma02) hHat₀ mu₀ sigmaH2 sigma02 ∧
      roundMSE (optimalCombiningVec (effChannel hHat₀ mu₀) (effNoiseVar mu₀ sigmaH2 sigma02))
          hHat₀ mu₀ sigmaH2 sigma02 <
        roundMSE (normalizedMRCCombining hHat₀) hHat₀ mu₀ sigmaH2 sigma02 ∧
      roundMSE (optimalCombiningVec (effChannel hHat₀ mu₀) (effNoiseVar mu₀ sigmaH2 sigma02))
          hHat₀ mu₀ sigmaH2 sigma02 <
        roundMSE (directCombining 2) hHat₀ mu₀ sigmaH2 sigma02 := by
  let Pmax : Fin 2 → ℝ := fun _ ↦ 2
  let Pave : Fin 2 → ℝ := fun _ ↦ 1
  let e0 : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0)
  let e1 : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 1 then (1 : ℂ) else 0)
  let b : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ e0
  let hHat : Fin 2 → Fin 2 → EuclideanSpace ℂ (Fin 2) := fun t k ↦
    if t = 0 ∧ k = 0 then (2 : ℂ) • e0 else e0
  let hHat₀ : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k ↦
    if k = 0 then (2 : ℂ) • e0 else e1
  let mu₀ : Fin 2 → ℂ := fun _ ↦ 1
  let sigmaH2 : ℝ := 1 / 2
  let sigma02 : ℝ := 1
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [norm_sq_fin2_complex]
      simp [e0]
    nlinarith [norm_nonneg e0]
  have he1_norm : ‖e1‖ = 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by
      rw [norm_sq_fin2_complex]
      simp [e1]
    nlinarith [norm_nonneg e1]
  have hb_norm : ∀ t, ‖b t‖ = 1 := fun _ ↦ he0_norm
  have hz00 : ⟪b 0, hHat 0 0⟫_ℂ = 2 := by
    rw [complex_inner_fin2_eq]
    apply Complex.ext <;> simp [b, hHat, e0]
  have hz01 : ⟪b 0, hHat 0 1⟫_ℂ = 1 := by
    rw [complex_inner_fin2_eq]
    apply Complex.ext <;> simp [b, hHat, e0]
  have hz10 : ⟪b 1, hHat 1 0⟫_ℂ = 1 := by
    rw [complex_inner_fin2_eq]
    apply Complex.ext <;> simp [b, hHat, e0]
  have hz11 : ⟪b 1, hHat 1 1⟫_ℂ = 1 := by
    rw [complex_inner_fin2_eq]
    apply Complex.ext <;> simp [b, hHat, e0]
  have ha0 : ‖⟪b 0, hHat 0 0⟫_ℂ‖ = 2 := by rw [hz00]; norm_num
  have ha1 : ‖⟪b 1, hHat 1 0⟫_ℂ‖ = 1 := by rw [hz10]; norm_num
  have hc_eq : ∀ t, sigmaH2 * ‖b t‖ ^ 2 = 1 / 2 := fun t ↦ by
    rw [hb_norm t]
    norm_num [sigmaH2]
  have hBud : ∀ k, 0 ≤ Pave k ∧ Pave k ≤ Pmax k := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hFeas :
      IsPowerFeasible Pmax Pave (fun t k ↦
        optimalTransmitCoeff (fun s ↦ ⟪b s, hHat s k⟫_ℂ) (fun s ↦ sigmaH2 * ‖b s‖ ^ 2)
          (Pmax k) (Pave k) t) := by
    have hf : ∀ k,
        (∀ t, ‖optimalTransmitCoeff (fun s ↦ ⟪b s, hHat s k⟫_ℂ)
          (fun s ↦ sigmaH2 * ‖b s‖ ^ 2) (Pmax k) (Pave k) t‖ ^ 2 ≤ Pmax k) ∧
        (2 : ℝ)⁻¹ * ∑ t : Fin 2,
          ‖optimalTransmitCoeff (fun s ↦ ⟪b s, hHat s k⟫_ℂ)
            (fun s ↦ sigmaH2 * ‖b s‖ ^ 2) (Pmax k) (Pave k) t‖ ^ 2 ≤ Pave k :=
      fun k ↦ optimalTransmitCoeff_feasible _ (fun t ↦ by rw [hc_eq t]; norm_num)
        (hBud k).1 (hBud k).2
    rw [isPowerFeasible_iff]
    exact ⟨fun k t ↦ (hf k).1 t, fun k ↦ (hf k).2⟩
  have hOpt0 :
      deviceMSE (fun t ↦ ⟪b t, hHat t 0⟫_ℂ) (fun t ↦ sigmaH2 * ‖b t‖ ^ 2)
          (optimalTransmitCoeff (fun s ↦ ⟪b s, hHat s 0⟫_ℂ) (fun s ↦ sigmaH2 * ‖b s‖ ^ 2)
            (Pmax 0) (Pave 0)) = 4 / 9 := by
    have hPstar_nonneg : ∀ t,
        0 ≤ optimalPowerSchedule (fun s ↦ ‖⟪b s, hHat s 0⟫_ℂ‖)
          (fun s ↦ sigmaH2 * ‖b s‖ ^ 2) (Pmax 0) (Pave 0) t := by
      intro t
      rw [optimalPowerSchedule_def]
      split_ifs
      · exact le_rfl
      · exact waterFillPower_nonneg (by norm_num [Pmax])
      · exact waterFillPower_nonneg (by norm_num [Pmax])
      · exact le_rfl
    have hSlack :
        totalWaterFillPower (fun s ↦ ‖⟪b s, hHat s 0⟫_ℂ‖) (fun s ↦ sigmaH2 * ‖b s‖ ^ 2)
          (Pmax 0) 0 ≤ (2 : ℝ) * Pave 0 := by
      rw [totalWaterFillPower_def, Fin.sum_univ_two, waterFillPower_def, waterFillPower_def,
        ha0, ha1, hc_eq 0]
      norm_num [Pmax, Pave]
    rw [optimalTransmitCoeff_def, deviceMSE_alignedCoeff_eq _ _ hPstar_nonneg,
      optimalPowerSchedule_of_slack _ _ (by norm_num [Pave]) hSlack,
      devicePowerMSE_def, Fin.sum_univ_two, waterFillPower_def, waterFillPower_def,
      ha0, ha1, hc_eq 0]
    have hmin0 : min ((2 / (2 ^ 2 + 1 / 2 + 0)) ^ 2) (Pmax 0) = 16 / 81 := by
      norm_num [Pmax]
    have hmin1 : min ((1 / (1 ^ 2 + 1 / 2 + 0)) ^ 2) (Pmax 0) = 4 / 9 := by
      norm_num [Pmax]
    rw [hmin0, hmin1, show (16 / 81 : ℝ) = (4 / 9) ^ 2 by norm_num,
      show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  have hAvg0 :
      deviceMSE (fun t ↦ ⟪b t, hHat t 0⟫_ℂ) (fun t ↦ sigmaH2 * ‖b t‖ ^ 2)
          (fun t ↦ avgPowerBenchmarkCoeff Pave b hHat t 0) = 2 := by
    simp_rw [avgPowerBenchmarkCoeff_def]
    rw [deviceMSE_alignedCoeff_eq _ _ (fun _ ↦ by norm_num [Pave]),
      devicePowerMSE_def, Fin.sum_univ_two, ha0, ha1, hc_eq 0]
    norm_num [Pave]
  have hMin0 : minChannelNorm (hHat 0) = 1 := by
    have h0_norm : ‖hHat 0 0‖ = 2 := by
      have hsq : ‖hHat 0 0‖ ^ 2 = 4 := by
        rw [norm_sq_fin2_complex]
        simp [hHat, e0]
        norm_num
      nlinarith [norm_nonneg (hHat 0 0)]
    have h1_norm : ‖hHat 0 1‖ = 1 := by
      simpa [hHat] using he0_norm
    have hle0 : minChannelNorm (hHat 0) ≤ 1 := h1_norm ▸ minChannelNorm_le (hHat 0) 1
    have hge0 : 1 ≤ minChannelNorm (hHat 0) := by
      have hK : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
      simp only [minChannelNorm_def, hK, ↓reduceDIte]
      refine Finset.le_inf' hK _ fun i _ ↦ ?_
      fin_cases i
      · change 1 ≤ ‖hHat 0 0‖; linarith
      · change 1 ≤ ‖hHat 0 1‖; linarith
    linarith
  have hMin1 : minChannelNorm (hHat 1) = 1 := by
    have h0_norm : ‖hHat 1 0‖ = 1 := by
      simpa [hHat] using he0_norm
    have hle1 : minChannelNorm (hHat 1) ≤ 1 := h0_norm ▸ minChannelNorm_le (hHat 1) 0
    have hge1 : 1 ≤ minChannelNorm (hHat 1) := by
      have hK : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
      simp only [minChannelNorm_def, hK, ↓reduceDIte]
      refine Finset.le_inf' hK _ fun i _ ↦ ?_
      fin_cases i <;> simp [hHat, he0_norm]
    linarith
  have hCI0 :
      deviceMSE (fun t ↦ ⟪b t, hHat t 0⟫_ℂ) (fun t ↦ sigmaH2 * ‖b t‖ ^ 2)
          (fun t ↦ channelInversionBenchmarkCoeff Pave b hHat t 0) = 5 / 8 := by
    have hCI_pow : ∀ t, 0 ≤ Pave 0 * (minChannelNorm (hHat t) * ‖hHat t 0‖⁻¹) ^ 2 :=
      fun _ ↦ by positivity
    simp_rw [channelInversionBenchmarkCoeff_def]
    rw [deviceMSE_alignedCoeff_eq _ _ hCI_pow,
      devicePowerMSE_def, Fin.sum_univ_two, ha0, ha1, hc_eq 0, hMin0, hMin1]
    have hn0 : ‖hHat 0 0‖ = 2 := by
      have hsq : ‖hHat 0 0‖ ^ 2 = 4 := by
        rw [norm_sq_fin2_complex]
        simp [hHat, e0]
        norm_num
      nlinarith [norm_nonneg (hHat 0 0)]
    have hn1 : ‖hHat 1 0‖ = 1 := by
      simpa [hHat] using he0_norm
    rw [hn0, hn1]
    have hsq0 : (Pave 0 * (1 * (2 : ℝ)⁻¹) ^ 2) = (1 / 2 : ℝ) ^ 2 := by norm_num [Pave]
    have hsq1 : (Pave 0 * (1 * (1 : ℝ)⁻¹) ^ 2) = (1 : ℝ) ^ 2 := by norm_num [Pave]
    rw [hsq0, hsq1, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  have hbeta₀ : effNoiseVar mu₀ sigmaH2 sigma02 = 2 := by
    rw [effNoiseVar_def, Fin.sum_univ_two]
    norm_num [mu₀, sigmaH2, sigma02]
  have hbeta₀_pos : 0 < effNoiseVar mu₀ sigmaH2 sigma02 := by linarith
  let bStar₀ : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 3 : ℂ))
  have hNormal₀ :
      Matrix.mulVec (combiningMatrix (effChannel hHat₀ mu₀) (effNoiseVar mu₀ sigmaH2 sigma02))
          (WithLp.ofLp bStar₀) =
        WithLp.ofLp (combiningRHS (effChannel hHat₀ mu₀)) := by
    rw [hbeta₀]
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, combiningMatrix_apply, combiningRHS_apply,
        effChannel_apply, hHat₀, mu₀, bStar₀, e0, e1, map_ofNat]
      norm_num
    · simp [Matrix.mulVec, dotProduct, combiningMatrix_apply, combiningRHS_apply,
        effChannel_apply, hHat₀, mu₀, bStar₀, e0, e1]
      norm_num
  have hbStar₀_eq :
      optimalCombiningVec (effChannel hHat₀ mu₀) (effNoiseVar mu₀ sigmaH2 sigma02) = bStar₀ := by
    have hOpt := combiningMatrix_mulVec_optimalCombiningVec (effChannel hHat₀ mu₀) hbeta₀_pos
    have hInj := (posDef_combiningMatrix (effChannel hHat₀ mu₀) hbeta₀_pos).mulVec_injective
    exact WithLp.ofLp_injective 2 (hInj (hOpt.trans hNormal₀.symm))
  have hRoundOpt :
      roundMSE (optimalCombiningVec (effChannel hHat₀ mu₀) (effNoiseVar mu₀ sigmaH2 sigma02))
          hHat₀ mu₀ sigmaH2 sigma02 = 1 := by
    rw [hbStar₀_eq, roundMSE_eq_combiningRoundObj, combiningRoundObj_eq_eff, hbeta₀,
      Fin.sum_univ_two]
    have hi0 : ⟪bStar₀, effChannel hHat₀ mu₀ 0⟫_ℂ = 2 / 3 := by
      rw [complex_inner_fin2_eq]
      apply Complex.ext <;> simp [bStar₀, effChannel_apply, hHat₀, mu₀, e0, e1]; norm_num
    have hi1 : ⟪bStar₀, effChannel hHat₀ mu₀ 1⟫_ℂ = 1 / 3 := by
      rw [complex_inner_fin2_eq]
      apply Complex.ext <;> simp [bStar₀, effChannel_apply, hHat₀, mu₀, e0, e1]
    have hbn : ‖bStar₀‖ ^ 2 = 2 / 9 := by
      rw [norm_sq_fin2_complex]
      simp [bStar₀]
      norm_num
    rw [hi0, hi1, hbn]
    norm_num
  let bMMSE : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 / 5 : ℂ) else (1 / 2 : ℂ))
  have hNormalMMSE :
      Matrix.mulVec (combiningMatrix (effChannel hHat₀ mu₀) sigma02) (WithLp.ofLp bMMSE) =
        WithLp.ofLp (combiningRHS (effChannel hHat₀ mu₀)) := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, combiningMatrix_apply, combiningRHS_apply,
        effChannel_apply, hHat₀, mu₀, bMMSE, e0, e1, sigma02, map_ofNat]
      norm_num
    · simp [Matrix.mulVec, dotProduct, combiningMatrix_apply, combiningRHS_apply,
        effChannel_apply, hHat₀, mu₀, bMMSE, e0, e1, sigma02]
      norm_num
  have hbMMSE_eq : modifiedMMSECombining hHat₀ mu₀ sigma02 = bMMSE := by
    have hs02_pos : 0 < sigma02 := by norm_num [sigma02]
    have hOpt := combiningMatrix_mulVec_optimalCombiningVec (effChannel hHat₀ mu₀) hs02_pos
    have hInj := (posDef_combiningMatrix (effChannel hHat₀ mu₀) hs02_pos).mulVec_injective
    exact WithLp.ofLp_injective 2 (hInj (hOpt.trans hNormalMMSE.symm))
  have hRoundMMSE :
      roundMSE (modifiedMMSECombining hHat₀ mu₀ sigma02) hHat₀ mu₀ sigmaH2 sigma02 =
        111 / 100 := by
    rw [hbMMSE_eq, roundMSE_eq_combiningRoundObj, combiningRoundObj_eq_eff, hbeta₀,
      Fin.sum_univ_two]
    have hi0 : ⟪bMMSE, effChannel hHat₀ mu₀ 0⟫_ℂ = 4 / 5 := by
      rw [complex_inner_fin2_eq]
      apply Complex.ext <;> simp [bMMSE, effChannel_apply, hHat₀, mu₀, e0, e1]; norm_num
    have hi1 : ⟪bMMSE, effChannel hHat₀ mu₀ 1⟫_ℂ = 1 / 2 := by
      rw [complex_inner_fin2_eq]
      apply Complex.ext <;> simp [bMMSE, effChannel_apply, hHat₀, mu₀, e0, e1]
    have hbn : ‖bMMSE‖ ^ 2 = 41 / 100 := by
      rw [norm_sq_fin2_complex]
      simp [bMMSE]
      norm_num
    rw [hi0, hi1, hbn]
    norm_num
  have hRoundMRC :
      roundMSE (normalizedMRCCombining hHat₀) hHat₀ mu₀ sigmaH2 sigma02 = 5 / 2 := by
    have hn0 : ‖hHat₀ 0‖ ^ 2 = 4 := by
      rw [norm_sq_fin2_complex]
      simp [hHat₀, e0]
      norm_num
    have hn1 : ‖hHat₀ 1‖ ^ 2 = 1 := by
      rw [norm_sq_fin2_complex]
      simp [hHat₀, e1]
    have hmrc0 : normalizedMRCCombining hHat₀ 0 = 1 / 2 := by
      rw [normalizedMRCCombining_apply, Fin.sum_univ_two, hn0, hn1]
      simp [hHat₀, e0, e1]
      norm_num
    have hmrc1 : normalizedMRCCombining hHat₀ 1 = 1 := by
      rw [normalizedMRCCombining_apply, Fin.sum_univ_two, hn0, hn1]
      simp [hHat₀, e0, e1]
    rw [roundMSE_eq_combiningRoundObj, combiningRoundObj_eq_eff, hbeta₀, Fin.sum_univ_two]
    have hi0 : ⟪normalizedMRCCombining hHat₀, effChannel hHat₀ mu₀ 0⟫_ℂ = 1 := by
      rw [complex_inner_fin2_eq, hmrc0, hmrc1]
      apply Complex.ext <;> simp [effChannel_apply, hHat₀, mu₀, e0, e1]
    have hi1 : ⟪normalizedMRCCombining hHat₀, effChannel hHat₀ mu₀ 1⟫_ℂ = 1 := by
      rw [complex_inner_fin2_eq, hmrc0, hmrc1]
      apply Complex.ext <;> simp [effChannel_apply, hHat₀, mu₀, e0, e1]
    have hbn : ‖normalizedMRCCombining hHat₀‖ ^ 2 = 5 / 4 := by
      rw [norm_sq_fin2_complex, hmrc0, hmrc1]
      norm_num
    rw [hi0, hi1, hbn]
    norm_num
  have hRoundDir :
      roundMSE (directCombining 2) hHat₀ mu₀ sigmaH2 sigma02 = 5 := by
    rw [roundMSE_eq_combiningRoundObj, combiningRoundObj_eq_eff, hbeta₀, Fin.sum_univ_two]
    have hi0 : ⟪directCombining 2, effChannel hHat₀ mu₀ 0⟫_ℂ = 2 := by
      rw [complex_inner_fin2_eq]
      apply Complex.ext <;> simp [effChannel_apply, hHat₀, mu₀, e0, e1]
    have hi1 : ⟪directCombining 2, effChannel hHat₀ mu₀ 1⟫_ℂ = 1 := by
      rw [complex_inner_fin2_eq]
      apply Complex.ext <;> simp [effChannel_apply, hHat₀, mu₀, e0, e1]
    have hbn : ‖directCombining 2‖ ^ 2 = 2 := by
      rw [norm_sq_fin2_complex]
      simp
      norm_num
    rw [hi0, hi1, hbn]
    norm_num
  refine ⟨Pmax, Pave, b, hHat, hHat₀, mu₀, sigmaH2, sigma02,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, hFeas, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hOpt0, hAvg0]
    norm_num
  · rw [hOpt0, hCI0]
    norm_num
  · rw [hRoundOpt, hRoundMMSE]
    norm_num
  · rw [hRoundOpt, hRoundMRC]
    norm_num
  · rw [hRoundOpt, hRoundDir]
    norm_num

end StrictDominanceWitness

end Papers.arxiv_2607_16983
