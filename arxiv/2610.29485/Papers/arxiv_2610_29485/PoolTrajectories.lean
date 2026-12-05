module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis N. Páez-Chala, Alfred Peris,
   "Frequency Structure of AMM Liquidity Pools: A Multiresolution Analysis of Regime
   Transitions", arXiv:2610.29485, https://arxiv.org/abs/2610.29485. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29485.BandCorrelation
public import Papers.arxiv_2610_29485.CausalIndicator
public import Papers.arxiv_2610_29485.ConstantProductPool

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale Bands, Volume Correction, Signal Origins, and AMM Pool Trajectories (Sections 6–7)

Formalization under standard Lean axioms of Sections 6.2–6.3 and Sections 7.2–7.5 of Dennis N.
Páez-Chala and Alfred Peris, *"Frequency Structure of AMM Liquidity Pools: A Multiresolution
Analysis of Regime Transitions"* (`arXiv:2610.29485`):

1. **Time-Scale Bands and Physical Periods (Section 6.2 and Section 7.4)**: `fastScaleBand`
   ($D_1$--$D_4$), `mediumScaleBand` ($D_5$--$D_8$), `slowScaleBand` ($D_9$--$D_{13}$), exact
   13-scale energy partition (`localBandEnergy_partition_thirteen`), and physical period intervals
   `fiveMinPeriodMinutes` and `dailyPeriodDays`.
2. **Invariant-Growth Volume Correction (Section 6.3)**: operational constants
   `operationalVolumeTheta` (`0.3`), `operationalVolumeAlpha` (`0.02`), `operationalVolumeBeta`
   (`0.02`), `operationalVolumeCalib` (`1`), trigger predicate `shouldCorrectVolume`, implicit
   accounting volume `implicitCorrectedVolume`, exact accounting identity
   `dailyFeeYield_implicitCorrectedVolume` ($2 c \cdot P_s^{\mathrm{imp}}(t) = \Delta \ln k_t$),
   validated volume `correctedVolume`, and `correctedVolume_lt_theta_mul_of_triggered`.
3. **Crossing Origin Classification and Duration (Section 7.2)**: `isUpwardCrossing`,
   `isSlowOriginCrossing`, `isFastOriginCrossing`, `crossingOrigin_dichotomy`,
   `fastOriginCrossing_pos_detail_sum`, `consecutiveAboveCount`, `crossingDuration`, and
   `pos_crossingDuration_of_isUpwardCrossing`.
4. **Bundled AMM Pool Trajectory and Non-Degenerate Witness (Sections 5–7)**: `AmmPoolTrajectory`,
   all derived observable projections and theorems, and `exists_nontrivial_ammPoolTrajectory`.

## Main declarations

- `Papers.arxiv_2610_29485.fastScaleBand`, `Papers.arxiv_2610_29485.mediumScaleBand`,
  `Papers.arxiv_2610_29485.slowScaleBand`,
  `Papers.arxiv_2610_29485.localBandEnergy_partition_thirteen`,
  `Papers.arxiv_2610_29485.fiveMinPeriodMinutes`, `Papers.arxiv_2610_29485.dailyPeriodDays`.
- `Papers.arxiv_2610_29485.operationalVolumeTheta`,
  `Papers.arxiv_2610_29485.operationalVolumeAlpha`,
  `Papers.arxiv_2610_29485.operationalVolumeBeta`,
  `Papers.arxiv_2610_29485.operationalVolumeCalib`,
  `Papers.arxiv_2610_29485.shouldCorrectVolume`,
  `Papers.arxiv_2610_29485.implicitCorrectedVolume`,
  `Papers.arxiv_2610_29485.dailyFeeYield_implicitCorrectedVolume`,
  `Papers.arxiv_2610_29485.correctedVolume`,
  `Papers.arxiv_2610_29485.correctedVolume_lt_theta_mul_of_triggered`.
- `Papers.arxiv_2610_29485.isUpwardCrossing`,
  `Papers.arxiv_2610_29485.isSlowOriginCrossing`,
  `Papers.arxiv_2610_29485.isFastOriginCrossing`,
  `Papers.arxiv_2610_29485.crossingOrigin_dichotomy`,
  `Papers.arxiv_2610_29485.fastOriginCrossing_pos_detail_sum`,
  `Papers.arxiv_2610_29485.consecutiveAboveCount`,
  `Papers.arxiv_2610_29485.crossingDuration`,
  `Papers.arxiv_2610_29485.pos_crossingDuration_of_isUpwardCrossing`.
- `Papers.arxiv_2610_29485.AmmPoolTrajectory`,
  `Papers.arxiv_2610_29485.exists_nontrivial_ammPoolTrajectory`.

## Source correspondence

From `AMM_MRA.tex`:
- Section 6.2 & Section 7.4:
  `fastScaleBand`, `mediumScaleBand`, `slowScaleBand`, `localBandEnergy_partition_thirteen`,
  `fiveMinPeriodMinutes`, `dailyPeriodDays`.
- Section 6.3: `operationalVolumeTheta`, `operationalVolumeAlpha`, `operationalVolumeBeta`,
  `operationalVolumeCalib`, `shouldCorrectVolume`, `implicitCorrectedVolume`,
  `dailyFeeYield_implicitCorrectedVolume`, `correctedVolume`,
  `correctedVolume_lt_theta_mul_of_triggered`.
- Section 7.2: `isUpwardCrossing`,
  `isSlowOriginCrossing`, `isFastOriginCrossing`, `crossingOrigin_dichotomy`,
  `fastOriginCrossing_pos_detail_sum`, `crossingDuration`,
  `pos_crossingDuration_of_isUpwardCrossing`, `crossingDuration_ge_iff`.
- Sections 5–7 synthesis: `AmmPoolTrajectory`, `exists_nontrivial_ammPoolTrajectory`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29485

/-! ### 1. Time-Scale Bands and Physical Periods (Section 6.2 and Section 7.4) -/

section ScaleBandsAndPeriods

/-- Fast intraday scale band `D_1`--`D_4` (periods under 3 hours on the 5-minute grid). -/
def fastScaleBand : Finset ℕ :=
  Finset.Icc 1 4

/-- Definitional unfolding of `fastScaleBand`. -/
theorem fastScaleBand_def : fastScaleBand = Finset.Icc 1 4 := by rfl

/-- Membership characterization for `fastScaleBand`. -/
@[simp]
theorem mem_fastScaleBand {j : ℕ} : j ∈ fastScaleBand ↔ 1 ≤ j ∧ j ≤ 4 := by
  rw [fastScaleBand_def, Finset.mem_Icc]

/-- Medium intraday scale band `D_5`--`D_8` (periods from 3 hours to 2 days on the 5-minute
grid). -/
def mediumScaleBand : Finset ℕ :=
  Finset.Icc 5 8

/-- Definitional unfolding of `mediumScaleBand`. -/
theorem mediumScaleBand_def : mediumScaleBand = Finset.Icc 5 8 := by rfl

/-- Membership characterization for `mediumScaleBand`. -/
@[simp]
theorem mem_mediumScaleBand {j : ℕ} : j ∈ mediumScaleBand ↔ 5 ≤ j ∧ j ≤ 8 := by
  rw [mediumScaleBand_def, Finset.mem_Icc]

/-- Slow multi-day scale band `D_9`--`D_13` (periods above 2 days on the 5-minute grid). -/
def slowScaleBand : Finset ℕ :=
  Finset.Icc 9 13

/-- Definitional unfolding of `slowScaleBand`. -/
theorem slowScaleBand_def : slowScaleBand = Finset.Icc 9 13 := by rfl

/-- Membership characterization for `slowScaleBand`. -/
@[simp]
theorem mem_slowScaleBand {j : ℕ} : j ∈ slowScaleBand ↔ 9 ≤ j ∧ j ≤ 13 := by
  rw [slowScaleBand_def, Finset.mem_Icc]

/-- Disjointness of `fastScaleBand` and `mediumScaleBand`. -/
theorem disjoint_fastScaleBand_mediumScaleBand :
    Disjoint fastScaleBand mediumScaleBand := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  rw [mem_fastScaleBand] at h1
  rw [mem_mediumScaleBand] at h2
  omega

/-- Disjointness of `fastScaleBand ∪ mediumScaleBand` and `slowScaleBand`. -/
theorem disjoint_fast_union_medium_slowScaleBand :
    Disjoint (fastScaleBand ∪ mediumScaleBand) slowScaleBand := by
  rw [Finset.disjoint_left]
  intro j h12 h3
  rw [Finset.mem_union, mem_fastScaleBand, mem_mediumScaleBand] at h12
  rw [mem_slowScaleBand] at h3
  omega

/-- Exact partition of the 13-level detail band `Finset.Icc 1 13` into fast, medium, and slow
bands. -/
theorem scaleBand_union_thirteen :
    (fastScaleBand ∪ mediumScaleBand) ∪ slowScaleBand = Finset.Icc 1 13 := by
  ext j
  simp only [Finset.mem_union, mem_fastScaleBand, mem_mediumScaleBand, mem_slowScaleBand,
    Finset.mem_Icc]
  omega

/-- Additive decomposition of the 13-scale local band energy into fast (`D_1`--`D_4`), medium
(`D_5`--`D_8`), and slow (`D_9`--`D_13`) band energies. -/
theorem localBandEnergy_partition_thirteen (x : ℕ → ℝ) (w t : ℕ) :
    localBandEnergy x (Finset.Icc 1 13) w t =
      localBandEnergy x fastScaleBand w t + localBandEnergy x mediumScaleBand w t +
        localBandEnergy x slowScaleBand w t := by
  rw [← scaleBand_union_thirteen,
    localBandEnergy_union_disjoint x disjoint_fast_union_medium_slowScaleBand,
    localBandEnergy_union_disjoint x disjoint_fastScaleBand_mediumScaleBand]

/-- Physical period interval `(5 * 2^j, 5 * 2^(j + 1))` (in minutes) associated with wavelet
detail level `j` on the 5-minute sampling grid. -/
def fiveMinPeriodMinutes (j : ℕ) : ℝ × ℝ :=
  (5 * (2 : ℝ) ^ j, 5 * (2 : ℝ) ^ (j + 1))

/-- Definitional unfolding of `fiveMinPeriodMinutes`. -/
theorem fiveMinPeriodMinutes_def (j : ℕ) :
    fiveMinPeriodMinutes j = (5 * (2 : ℝ) ^ j, 5 * (2 : ℝ) ^ (j + 1)) := by rfl

/-- Lower endpoint of `fiveMinPeriodMinutes j`. -/
@[simp]
theorem fiveMinPeriodMinutes_fst (j : ℕ) :
    (fiveMinPeriodMinutes j).1 = 5 * (2 : ℝ) ^ j := by rfl

/-- Upper endpoint of `fiveMinPeriodMinutes j`. -/
@[simp]
theorem fiveMinPeriodMinutes_snd (j : ℕ) :
    (fiveMinPeriodMinutes j).2 = 5 * (2 : ℝ) ^ (j + 1) := by rfl

/-- Scale `D_1` 5-minute period interval: `10` to `20` minutes. -/
theorem fiveMinPeriodMinutes_one : fiveMinPeriodMinutes 1 = (10, 20) := by
  ext <;> norm_num

/-- Scale `D_2` 5-minute period interval: `20` to `40` minutes. -/
theorem fiveMinPeriodMinutes_two : fiveMinPeriodMinutes 2 = (20, 40) := by
  ext <;> norm_num

/-- Scale `D_3` 5-minute period interval: `40` to `80` minutes. -/
theorem fiveMinPeriodMinutes_three : fiveMinPeriodMinutes 3 = (40, 80) := by
  ext <;> norm_num

/-- Scale `D_4` 5-minute period interval: `80` to `160` minutes. -/
theorem fiveMinPeriodMinutes_four : fiveMinPeriodMinutes 4 = (80, 160) := by
  ext <;> norm_num

/-- Scale `D_5` 5-minute period interval: `160` to `320` minutes. -/
theorem fiveMinPeriodMinutes_five : fiveMinPeriodMinutes 5 = (160, 320) := by
  ext <;> norm_num

/-- Scale `D_6` 5-minute period interval: `320` to `640` minutes. -/
theorem fiveMinPeriodMinutes_six : fiveMinPeriodMinutes 6 = (320, 640) := by
  ext <;> norm_num

/-- Physical period interval `(2^j, 2^(j + 1))` (in days) associated with wavelet detail
level `j` on the daily sampling grid. -/
def dailyPeriodDays (j : ℕ) : ℝ × ℝ :=
  ((2 : ℝ) ^ j, (2 : ℝ) ^ (j + 1))

/-- Definitional unfolding of `dailyPeriodDays`. -/
theorem dailyPeriodDays_def (j : ℕ) :
    dailyPeriodDays j = ((2 : ℝ) ^ j, (2 : ℝ) ^ (j + 1)) := by rfl

/-- Lower endpoint of `dailyPeriodDays j`. -/
@[simp]
theorem dailyPeriodDays_fst (j : ℕ) :
    (dailyPeriodDays j).1 = (2 : ℝ) ^ j := by rfl

/-- Upper endpoint of `dailyPeriodDays j`. -/
@[simp]
theorem dailyPeriodDays_snd (j : ℕ) :
    (dailyPeriodDays j).2 = (2 : ℝ) ^ (j + 1) := by rfl

/-- Scale `D_1` daily period interval: `2` to `4` days. -/
theorem dailyPeriodDays_one : dailyPeriodDays 1 = (2, 4) := by
  ext <;> norm_num

/-- Scale `D_2` daily period interval: `4` to `8` days. -/
theorem dailyPeriodDays_two : dailyPeriodDays 2 = (4, 8) := by
  ext <;> norm_num

/-- Scale `D_3` daily period interval: `8` to `16` days. -/
theorem dailyPeriodDays_three : dailyPeriodDays 3 = (8, 16) := by
  ext <;> norm_num

/-- Scale `D_4` daily period interval: `16` to `32` days. -/
theorem dailyPeriodDays_four : dailyPeriodDays 4 = (16, 32) := by
  ext <;> norm_num

/-- Scale `D_5` daily period interval: `32` to `64` days. -/
theorem dailyPeriodDays_five : dailyPeriodDays 5 = (32, 64) := by
  ext <;> norm_num

/-- Scale `D_6` daily period interval: `64` to `128` days. -/
theorem dailyPeriodDays_six : dailyPeriodDays 6 = (64, 128) := by
  ext <;> norm_num

end ScaleBandsAndPeriods

/-! ### 2. Invariant-Growth Volume Correction (Section 6.3) -/

section VolumeCorrection

/-- Operational threshold `θ = 0.3` (`3 / 10`) in Section 6.3. -/
noncomputable def operationalVolumeTheta : ℝ := 3 / 10

/-- Definitional unfolding of `operationalVolumeTheta`. -/
theorem operationalVolumeTheta_def : operationalVolumeTheta = 3 / 10 := by rfl

/-- Operational turnover threshold `α = 0.02` (`1 / 50`) in Section 6.3. -/
noncomputable def operationalVolumeAlpha : ℝ := 1 / 50

/-- Definitional unfolding of `operationalVolumeAlpha`. -/
theorem operationalVolumeAlpha_def : operationalVolumeAlpha = 1 / 50 := by rfl

/-- Operational TVL-stability bound `β = 0.02` (`1 / 50`) in Section 6.3. -/
noncomputable def operationalVolumeBeta : ℝ := 1 / 50

/-- Definitional unfolding of `operationalVolumeBeta`. -/
theorem operationalVolumeBeta_def : operationalVolumeBeta = 1 / 50 := by rfl

/-- Unit calibration factor `c = 1` when the total pool fee equals the LP fee. -/
def operationalVolumeCalib : ℝ := 1

/-- Definitional unfolding of `operationalVolumeCalib`. -/
theorem operationalVolumeCalib_def : operationalVolumeCalib = 1 := by rfl

/-- Activation condition for the invariant-growth volume correction (Section 6.3):
`Δ ln k_t < θ (2 c Fee(t) / TVL_t)`, `V_t / TVL_t > α`, and `|Δ TVL_t| / TVL_t < β`. -/
def shouldCorrectVolume (theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl : ℝ) :
    Prop :=
  deltaLogK < theta * (2 * calib * dailyFeeYield feeRate volume tvl) ∧
    alpha < volume / tvl ∧ |deltaTvl| / tvl < beta

/-- Definitional unfolding of `shouldCorrectVolume`. -/
theorem shouldCorrectVolume_def
    (theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl : ℝ) :
    shouldCorrectVolume theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl =
      (deltaLogK < theta * (2 * calib * dailyFeeYield feeRate volume tvl) ∧
        alpha < volume / tvl ∧ |deltaTvl| / tvl < beta) := by rfl

/-- Characterization of `shouldCorrectVolume`. -/
theorem shouldCorrectVolume_iff
    (theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl : ℝ) :
    shouldCorrectVolume theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl ↔
      deltaLogK < theta * (2 * calib * dailyFeeYield feeRate volume tvl) ∧
        alpha < volume / tvl ∧ |deltaTvl| / tvl < beta :=
  Iff.rfl

/-- Implicit volume `V_t^imp = Δ ln k_t * TVL_t / (2 c fee)` inferred from observed invariant
growth (Section 6.3). -/
noncomputable def implicitCorrectedVolume (calib feeRate tvl deltaLogK : ℝ) : ℝ :=
  deltaLogK * tvl / (2 * calib * feeRate)

/-- Definitional unfolding of `implicitCorrectedVolume`. -/
theorem implicitCorrectedVolume_def (calib feeRate tvl deltaLogK : ℝ) :
    implicitCorrectedVolume calib feeRate tvl deltaLogK =
      deltaLogK * tvl / (2 * calib * feeRate) := by rfl

/-- Zero log-invariant change yields zero implicit corrected volume. -/
@[simp]
theorem implicitCorrectedVolume_zero_deltaLogK (calib feeRate tvl : ℝ) :
    implicitCorrectedVolume calib feeRate tvl 0 = 0 := by
  simp [implicitCorrectedVolume_def]

/-- Zero TVL yields zero implicit corrected volume. -/
@[simp]
theorem implicitCorrectedVolume_zero_tvl (calib feeRate deltaLogK : ℝ) :
    implicitCorrectedVolume calib feeRate 0 deltaLogK = 0 := by
  simp [implicitCorrectedVolume_def]

/-- Zero fee rate yields zero implicit corrected volume by division totalization. -/
@[simp]
theorem implicitCorrectedVolume_zero_feeRate (calib tvl deltaLogK : ℝ) :
    implicitCorrectedVolume calib 0 tvl deltaLogK = 0 := by
  simp [implicitCorrectedVolume_def]

/-- Accounting identity verifying that `implicitCorrectedVolume` uniquely satisfies
`2 * calib * (feeRate * V_t^imp / tvl) = deltaLogK` whenever `calib ≠ 0`, `feeRate ≠ 0`, and
`tvl ≠ 0`. -/
theorem dailyFeeYield_implicitCorrectedVolume {calib feeRate tvl deltaLogK : ℝ}
    (hcalib : calib ≠ 0) (hfee : feeRate ≠ 0) (htvl : tvl ≠ 0) :
    2 * calib * dailyFeeYield feeRate
        (implicitCorrectedVolume calib feeRate tvl deltaLogK) tvl = deltaLogK := by
  rw [dailyFeeYield_eq_mul_div, implicitCorrectedVolume_def]
  field_simp

/-- Validated interval volume: replaces `volume` with `implicitCorrectedVolume` whenever
`shouldCorrectVolume` holds, and leaves `volume` unchanged otherwise. -/
noncomputable def correctedVolume
    (theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl : ℝ) : ℝ := by
  classical
  exact if shouldCorrectVolume theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl then
    implicitCorrectedVolume calib feeRate tvl deltaLogK
  else
    volume

/-- Definitional unfolding of `correctedVolume`. -/
theorem correctedVolume_def
    (theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl : ℝ) :
    correctedVolume theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl =
      (by
        classical
        exact if shouldCorrectVolume theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl
          then implicitCorrectedVolume calib feeRate tvl deltaLogK
          else volume) := by rfl

/-- When the correction trigger holds, `correctedVolume` equals `implicitCorrectedVolume`. -/
theorem correctedVolume_of_triggered
    {theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl : ℝ}
    (htrig : shouldCorrectVolume theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl) :
    correctedVolume theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl =
      implicitCorrectedVolume calib feeRate tvl deltaLogK := by
  rw [correctedVolume_def]
  split_ifs
  rfl

/-- When the correction trigger does not hold, `correctedVolume` leaves `volume` unchanged. -/
theorem correctedVolume_of_not_triggered
    {theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl : ℝ}
    (hnot : ¬ shouldCorrectVolume theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl) :
    correctedVolume theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl = volume := by
  rw [correctedVolume_def]
  split_ifs
  rfl

/-- Whenever the volume correction is triggered (`0 < calib`, `0 < feeRate`, `0 < tvl`), the
corrected volume is strictly less than `theta * volume`. -/
theorem correctedVolume_lt_theta_mul_of_triggered
    {theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl : ℝ}
    (hcalib : 0 < calib) (hfee : 0 < feeRate) (htvl : 0 < tvl)
    (htrig : shouldCorrectVolume theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl) :
    correctedVolume theta alpha beta calib feeRate volume tvl deltaLogK deltaTvl <
      theta * volume := by
  rw [correctedVolume_of_triggered htrig, implicitCorrectedVolume_def]
  have hden : 0 < 2 * calib * feeRate := by positivity
  rw [div_lt_iff₀ hden]
  have h1 : deltaLogK < theta * (2 * calib * dailyFeeYield feeRate volume tvl) :=
    htrig.1
  rw [dailyFeeYield_eq_mul_div] at h1
  have hmul : deltaLogK * tvl <
      (theta * (2 * calib * (feeRate * (volume / tvl)))) * tvl :=
    mul_lt_mul_of_pos_right h1 htvl
  have htvl_ne : tvl ≠ 0 := htvl.ne'
  have hrhs : (theta * (2 * calib * (feeRate * (volume / tvl)))) * tvl =
      theta * volume * (2 * calib * feeRate) := by
    field_simp
  linarith

end VolumeCorrection

/-! ### 3. Crossing Origin Classification and Duration (Section 7.2) -/

section SignalOriginAndDuration

/-- Upward crossing of `m` above threshold `τ` on day `d`: `1 ≤ d`, `m (d - 1) ≤ τ`, and
`τ < m d`. -/
def isUpwardCrossing (m : ℕ → ℝ) (τ : ℝ) (d : ℕ) : Prop :=
  1 ≤ d ∧ m (d - 1) ≤ τ ∧ τ < m d

/-- Definitional unfolding of `isUpwardCrossing`. -/
theorem isUpwardCrossing_def (m : ℕ → ℝ) (τ : ℝ) (d : ℕ) :
    isUpwardCrossing m τ d = (1 ≤ d ∧ m (d - 1) ≤ τ ∧ τ < m d) := by rfl

/-- Characterization of `isUpwardCrossing`. -/
theorem isUpwardCrossing_iff (m : ℕ → ℝ) (τ : ℝ) (d : ℕ) :
    isUpwardCrossing m τ d ↔ 1 ≤ d ∧ m (d - 1) ≤ τ ∧ τ < m d :=
  Iff.rfl

/-- Day `0` cannot be an upward crossing. -/
@[simp]
theorem isUpwardCrossing_zero (m : ℕ → ℝ) (τ : ℝ) :
    ¬ isUpwardCrossing m τ 0 := by
  rw [isUpwardCrossing_iff]
  omega

/-- Slow-origin upward crossing of `m` above `τ` on day `d`: an upward crossing supported by
the 8-day causal approximation `A_3(d) > τ`. -/
def isSlowOriginCrossing (m : ℕ → ℝ) (τ : ℝ) (d : ℕ) : Prop :=
  isUpwardCrossing m τ d ∧ τ < atrousApprox m 3 d

/-- Definitional unfolding of `isSlowOriginCrossing`. -/
theorem isSlowOriginCrossing_def (m : ℕ → ℝ) (τ : ℝ) (d : ℕ) :
    isSlowOriginCrossing m τ d = (isUpwardCrossing m τ d ∧ τ < atrousApprox m 3 d) := by rfl

/-- Characterization of `isSlowOriginCrossing`. -/
theorem isSlowOriginCrossing_iff (m : ℕ → ℝ) (τ : ℝ) (d : ℕ) :
    isSlowOriginCrossing m τ d ↔ isUpwardCrossing m τ d ∧ τ < atrousApprox m 3 d :=
  Iff.rfl

/-- Fast-origin upward crossing of `m` above `τ` on day `d`: an upward crossing arising from
recent fluctuations with `A_3(d) ≤ τ`. -/
def isFastOriginCrossing (m : ℕ → ℝ) (τ : ℝ) (d : ℕ) : Prop :=
  isUpwardCrossing m τ d ∧ atrousApprox m 3 d ≤ τ

/-- Definitional unfolding of `isFastOriginCrossing`. -/
theorem isFastOriginCrossing_def (m : ℕ → ℝ) (τ : ℝ) (d : ℕ) :
    isFastOriginCrossing m τ d = (isUpwardCrossing m τ d ∧ atrousApprox m 3 d ≤ τ) := by rfl

/-- Characterization of `isFastOriginCrossing`. -/
theorem isFastOriginCrossing_iff (m : ℕ → ℝ) (τ : ℝ) (d : ℕ) :
    isFastOriginCrossing m τ d ↔ isUpwardCrossing m τ d ∧ atrousApprox m 3 d ≤ τ :=
  Iff.rfl

/-- Every upward crossing is either slow-origin (`A_3(d) > τ`) or fast-origin
(`A_3(d) ≤ τ`). -/
theorem crossingOrigin_dichotomy (m : ℕ → ℝ) (τ : ℝ) (d : ℕ)
    (hcross : isUpwardCrossing m τ d) :
    isSlowOriginCrossing m τ d ∨ isFastOriginCrossing m τ d := by
  rcases lt_or_ge τ (atrousApprox m 3 d) with hlt | hle
  · exact Or.inl ⟨hcross, hlt⟩
  · exact Or.inr ⟨hcross, hle⟩

/-- Slow-origin and fast-origin crossings are mutually exclusive. -/
theorem not_isSlowOriginCrossing_and_isFastOriginCrossing (m : ℕ → ℝ) (τ : ℝ) (d : ℕ) :
    ¬ (isSlowOriginCrossing m τ d ∧ isFastOriginCrossing m τ d) := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  linarith

/-- On any fast-origin crossing at day `d ≥ 8`, the sum of the three fastest causal detail
components `D_1(d) + D_2(d) + D_3(d)` is strictly positive. -/
theorem fastOriginCrossing_pos_detail_sum (m : ℕ → ℝ) (τ : ℝ) {d : ℕ}
    (hd : 8 ≤ d) (hfast : isFastOriginCrossing m τ d) :
    0 < ∑ j ∈ Finset.Icc 1 3, atrousDetail m j d := by
  rw [isFastOriginCrossing_iff, isUpwardCrossing_iff] at hfast
  have hpow : 2 ^ 3 ≤ d := by omega
  have hrec := mIndicator_atrous_reconstruction m (J := 3) (d := d) (by omega) hpow
  linarith [hfast.1.2.2, hfast.2]

/-- Count of consecutive days starting at `d` (capped at `n` days) on which `m` remains
strictly above `τ`. -/
noncomputable def consecutiveAboveCount (m : ℕ → ℝ) (τ : ℝ) (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => by
    classical
    exact if τ < m d then 1 + consecutiveAboveCount m τ (d + 1) n else 0

/-- At horizon `0`, `consecutiveAboveCount m τ d 0 = 0`. -/
@[simp]
theorem consecutiveAboveCount_zero (m : ℕ → ℝ) (τ : ℝ) (d : ℕ) :
    consecutiveAboveCount m τ d 0 = 0 := by rfl

/-- Recursive step for `consecutiveAboveCount` at horizon `n + 1`. -/
theorem consecutiveAboveCount_succ (m : ℕ → ℝ) (τ : ℝ) (d n : ℕ) :
    consecutiveAboveCount m τ d (n + 1) =
      (by classical exact if τ < m d then 1 + consecutiveAboveCount m τ (d + 1) n else 0) := by rfl

private lemma le_consecutiveAboveCount_iff (m : ℕ → ℝ) (τ : ℝ) :
    ∀ (n d k : ℕ),
      k ≤ consecutiveAboveCount m τ d n ↔ k ≤ n ∧ ∀ j < k, τ < m (d + j) := by
  intro n
  induction n with
  | zero =>
    intro d k
    rw [consecutiveAboveCount_zero]
    constructor
    · intro hk
      have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨le_refl 0, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    · rintro ⟨hk, _⟩
      omega
  | succ n ih =>
    intro d k
    rw [consecutiveAboveCount_succ]
    split_ifs with h0
    · cases k with
      | zero =>
        simp
      | succ k' =>
        have hk_iff : k' + 1 ≤ 1 + consecutiveAboveCount m τ (d + 1) n ↔
            k' ≤ consecutiveAboveCount m τ (d + 1) n := by omega
        rw [hk_iff, ih (d + 1) k']
        constructor
        · rintro ⟨hkn, hj⟩
          refine ⟨by omega, fun j hjk ↦ ?_⟩
          cases j with
          | zero => simpa using h0
          | succ j' =>
            have hadd : d + (j' + 1) = d + 1 + j' := by omega
            rw [hadd]
            exact hj j' (by omega)
        · rintro ⟨hkn, hj⟩
          refine ⟨by omega, fun j' hjk' ↦ ?_⟩
          have hadd : d + (j' + 1) = d + 1 + j' := by omega
          rw [← hadd]
          exact hj (j' + 1) (by omega)
    · cases k with
      | zero =>
        simp
      | succ k' =>
        constructor
        · intro hk
          omega
        · rintro ⟨_, hj⟩
          have h0' : τ < m (d + 0) := hj 0 (by omega)
          exact absurd (by simpa using h0') h0

/-- Duration (in days) of an upward crossing of `m` above `τ` starting on day `d`, measured
as the number of consecutive days in `Finset.Icc d sampleEnd` on which `m` remains strictly
above `τ` (right-censored at `sampleEnd`). -/
noncomputable def crossingDuration (m : ℕ → ℝ) (τ : ℝ) (d sampleEnd : ℕ) : ℕ :=
  consecutiveAboveCount m τ d (sampleEnd + 1 - d)

/-- Definitional unfolding of `crossingDuration`. -/
theorem crossingDuration_def (m : ℕ → ℝ) (τ : ℝ) (d sampleEnd : ℕ) :
    crossingDuration m τ d sampleEnd = consecutiveAboveCount m τ d (sampleEnd + 1 - d) := by rfl

/-- Characterization of `k ≤ crossingDuration m τ d sampleEnd`: `k ≤ sampleEnd + 1 - d` and
`τ < m (d + j)` for every offset `j < k`. -/
theorem crossingDuration_ge_iff (m : ℕ → ℝ) (τ : ℝ) (d sampleEnd k : ℕ) :
    k ≤ crossingDuration m τ d sampleEnd ↔
      k ≤ sampleEnd + 1 - d ∧ ∀ j < k, τ < m (d + j) :=
  le_consecutiveAboveCount_iff m τ (sampleEnd + 1 - d) d k

/-- Every upward crossing on day `d ≤ sampleEnd` has strictly positive duration
`0 < crossingDuration m τ d sampleEnd`. -/
theorem pos_crossingDuration_of_isUpwardCrossing {m : ℕ → ℝ} {τ : ℝ} {d sampleEnd : ℕ}
    (hd : d ≤ sampleEnd) (hcross : isUpwardCrossing m τ d) :
    0 < crossingDuration m τ d sampleEnd := by
  have h1 : 1 ≤ crossingDuration m τ d sampleEnd := by
    rw [crossingDuration_ge_iff]
    refine ⟨by omega, fun j hj ↦ ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using hcross.2.2
  omega

end SignalOriginAndDuration

/-! ### 4. AMM Pool Trajectory and Non-Degenerate Witness (Sections 5–7) -/

section PoolTrajectory

/-- Bundled daily AMM liquidity pool trajectory combining pool reserves and LP fee, traded
volume, deposited capital (TVL), intraday realised variance, and a two-state Markov
regime-switching specification. -/
@[ext]
structure AmmPoolTrajectory where
  /-- Daily constant-product pool state `(x_d, y_d, fee)`. -/
  pool : ℕ → ConstantProductPool
  /-- Daily traded volume `V_d > 0`. -/
  volume : ℕ → ℝ
  /-- Strict positivity of daily traded volume. -/
  volume_pos : ∀ d, 0 < volume d
  /-- Daily total value locked `TVL_d > 0`. -/
  tvl : ℕ → ℝ
  /-- Strict positivity of daily TVL. -/
  tvl_pos : ∀ d, 0 < tvl d
  /-- Daily intraday realised variance `RV_d^2 > 0`. -/
  rvSq : ℕ → ℝ
  /-- Strict positivity of daily realised variance. -/
  rvSq_pos : ∀ d, 0 < rvSq d
  /-- Two-state Gaussian Markov regime-switching model for daily returns. -/
  regimeChain : ProbabilityTheory.RegimeSwitchingChain
  /-- Initial regime distribution `ξ_0` on `Bool`. -/
  prior : Bool → ℝ
  /-- Pointwise nonnegativity of the initial regime distribution. -/
  prior_nonneg : ∀ s, 0 ≤ prior s
  /-- Simplex normalization `∑ s, ξ_0(s) = 1`. -/
  sum_prior_eq_one : ∑ s : Bool, prior s = 1
  /-- Sample mean `rBar` used to standardize daily log returns. -/
  rBar : ℝ
  /-- Sample standard deviation `s_r > 0` used to standardize daily log returns. -/
  sr : ℝ
  /-- Strict positivity of `s_r`. -/
  sr_pos : 0 < sr

namespace AmmPoolTrajectory

/-- Daily pool spot price series `P_d = y_d / x_d`. -/
noncomputable def spotPrice (traj : AmmPoolTrajectory) (d : ℕ) : ℝ :=
  (traj.pool d).spotPrice

/-- Definitional unfolding of `AmmPoolTrajectory.spotPrice`. -/
theorem spotPrice_def (traj : AmmPoolTrajectory) (d : ℕ) :
    traj.spotPrice d = (traj.pool d).spotPrice := by rfl

/-- Strict positivity of `AmmPoolTrajectory.spotPrice`. -/
theorem spotPrice_pos (traj : AmmPoolTrajectory) (d : ℕ) :
    0 < traj.spotPrice d :=
  (traj.pool d).spotPrice_pos

/-- Daily pool invariant series `k_d = x_d y_d`. -/
def invariant (traj : AmmPoolTrajectory) (d : ℕ) : ℝ :=
  (traj.pool d).invariant

/-- Definitional unfolding of `AmmPoolTrajectory.invariant`. -/
theorem invariant_def (traj : AmmPoolTrajectory) (d : ℕ) :
    traj.invariant d = (traj.pool d).invariant := by rfl

/-- Strict positivity of `AmmPoolTrajectory.invariant`. -/
theorem invariant_pos (traj : AmmPoolTrajectory) (d : ℕ) :
    0 < traj.invariant d :=
  (traj.pool d).invariant_pos

/-- Daily fee yield series `P_s(d) = fee * V_d / TVL_d`. -/
noncomputable def feeYield (traj : AmmPoolTrajectory) (d : ℕ) : ℝ :=
  dailyFeeYield (traj.pool d).lpFee (traj.volume d) (traj.tvl d)

/-- Definitional unfolding of `AmmPoolTrajectory.feeYield`. -/
theorem feeYield_def (traj : AmmPoolTrajectory) (d : ℕ) :
    traj.feeYield d = dailyFeeYield (traj.pool d).lpFee (traj.volume d) (traj.tvl d) := by rfl

/-- Nonnegativity of `AmmPoolTrajectory.feeYield`. -/
theorem feeYield_nonneg (traj : AmmPoolTrajectory) (d : ℕ) :
    0 ≤ traj.feeYield d :=
  dailyFeeYield_nonneg (traj.pool d).lpFee_nonneg (traj.volume_pos d).le (traj.tvl_pos d).le

/-- Daily return-to-risk indicator series `m(d) = P_s(d) / RV_d^2`. -/
noncomputable def mSeries (traj : AmmPoolTrajectory) (d : ℕ) : ℝ :=
  mIndicator (traj.feeYield d) (traj.rvSq d)

/-- Definitional unfolding of `AmmPoolTrajectory.mSeries`. -/
theorem mSeries_def (traj : AmmPoolTrajectory) (d : ℕ) :
    traj.mSeries d = mIndicator (traj.feeYield d) (traj.rvSq d) := by rfl

/-- Nonnegativity of `AmmPoolTrajectory.mSeries`. -/
theorem mSeries_nonneg (traj : AmmPoolTrajectory) (d : ℕ) :
    0 ≤ traj.mSeries d :=
  mIndicator_nonneg (traj.feeYield_nonneg d) (traj.rvSq_pos d).le

/-- Operational turnover factorization of `AmmPoolTrajectory.mSeries`. -/
theorem mSeries_eq_turnover_div_rv (traj : AmmPoolTrajectory) (d : ℕ) :
    traj.mSeries d = (traj.pool d).lpFee * ((traj.volume d / traj.tvl d) / traj.rvSq d) := by
  rw [AmmPoolTrajectory.mSeries_def, AmmPoolTrajectory.feeYield_def]
  exact mIndicator_eq_turnover_div_rv (traj.pool d).lpFee (traj.volume d) (traj.tvl d)
    (traj.rvSq d)

/-- Exact causal *à trous* reconstruction of `traj.mSeries` at depth `J ≥ 1` and `d ≥ 2 ^ J`. -/
theorem mSeries_atrous_reconstruction (traj : AmmPoolTrajectory) {J d : ℕ}
    (hJ : 1 ≤ J) (hd : 2 ^ J ≤ d) :
    traj.mSeries d =
      atrousApprox traj.mSeries J d + ∑ j ∈ Finset.Icc 1 J, atrousDetail traj.mSeries j d :=
  mIndicator_atrous_reconstruction traj.mSeries hJ hd

/-- Arbitrage cost coverage equivalence on `AmmPoolTrajectory`. -/
theorem arbitrageCoverage_iff (traj : AmmPoolTrajectory) (d : ℕ) :
    lvrArbitrageCost (traj.rvSq d) ≤ traj.feeYield d ↔ (1 / 8 : ℝ) ≤ traj.mSeries d :=
  arbitrageCoverage_iff_mIndicator_ge (traj.rvSq_pos d)

/-- Exceeding `2 / 5` on `traj.mSeries d` strictly implies arbitrage coverage. -/
theorem operationalThreshold_implies_arbitrageCoverage (traj : AmmPoolTrajectory) {d : ℕ}
    (hm : (2 / 5 : ℝ) < traj.mSeries d) :
    (1 / 8 : ℝ) < traj.mSeries d ∧ lvrArbitrageCost (traj.rvSq d) < traj.feeYield d :=
  Papers.arxiv_2610_29485.operationalThreshold_implies_arbitrageCoverage (traj.rvSq_pos d) hm

/-- Forward `k`-day return-to-risk performance `m_f(d, k)` along `traj`. -/
noncomputable def forwardPerformance (traj : AmmPoolTrajectory) (d k : ℕ) : ℝ :=
  forwardReturnToRisk traj.feeYield traj.rvSq d k

/-- Definitional unfolding of `AmmPoolTrajectory.forwardPerformance`. -/
theorem forwardPerformance_def (traj : AmmPoolTrajectory) (d k : ℕ) :
    traj.forwardPerformance d k = forwardReturnToRisk traj.feeYield traj.rvSq d k := by rfl

/-- Over a zero-day horizon `k = 0`, `traj.forwardPerformance d 0 = 0`. -/
@[simp]
theorem forwardPerformance_zero (traj : AmmPoolTrajectory) (d : ℕ) :
    traj.forwardPerformance d 0 = 0 := by
  rw [AmmPoolTrajectory.forwardPerformance_def]
  exact forwardReturnToRisk_zero traj.feeYield traj.rvSq d

/-- Risk-weighted average representation of `traj.forwardPerformance d k`. -/
theorem forwardPerformance_eq_riskWeighted_avg (traj : AmmPoolTrajectory) (d k : ℕ) :
    traj.forwardPerformance d k =
      (∑ u ∈ Finset.Icc (d + 1) (d + k), traj.mSeries u * traj.rvSq u) /
        (∑ u ∈ Finset.Icc (d + 1) (d + k), traj.rvSq u) :=
  forwardReturnToRisk_eq_riskWeighted_avg traj.feeYield traj.rvSq d k
    fun u _ ↦ traj.rvSq_pos u

/-- Absolute logarithmic return series `|r_t| = |log(P_t) - log(P_{t-1})|` of `traj`. -/
noncomputable def absLogReturn (traj : AmmPoolTrajectory) (t : ℕ) : ℝ :=
  |dailyLogReturn traj.spotPrice t|

/-- Definitional unfolding of `AmmPoolTrajectory.absLogReturn`. -/
theorem absLogReturn_def (traj : AmmPoolTrajectory) (t : ℕ) :
    traj.absLogReturn t = |dailyLogReturn traj.spotPrice t| := by rfl

/-- Scale-wise band-energy Spearman correlation `ρ_B(t)` between pool volume and absolute
log returns across band `B`, inner window `w`, and outer window `W` at time `t`. -/
noncomputable def volumeVolatilityCorr (traj : AmmPoolTrajectory)
    (B : Finset ℕ) (w W t : ℕ) : ℝ :=
  bandEnergyCorr traj.volume traj.absLogReturn B w W t

/-- Definitional unfolding of `AmmPoolTrajectory.volumeVolatilityCorr`. -/
theorem volumeVolatilityCorr_def (traj : AmmPoolTrajectory) (B : Finset ℕ) (w W t : ℕ) :
    traj.volumeVolatilityCorr B w W t =
      bandEnergyCorr traj.volume traj.absLogReturn B w W t := by rfl

/-- Range bound `traj.volumeVolatilityCorr B w W t ∈ Set.Icc (-1) 1`. -/
theorem volumeVolatilityCorr_mem_Icc (traj : AmmPoolTrajectory)
    (B : Finset ℕ) (w W t : ℕ) :
    traj.volumeVolatilityCorr B w W t ∈ Set.Icc (-1 : ℝ) 1 :=
  bandEnergyCorr_mem_Icc traj.volume traj.absLogReturn B w W t

/-- Causal fluctuation-to-trend indicator `H_i^c(t)` applied to the pool spot price series. -/
noncomputable def priceIndicatorH (traj : AmmPoolTrajectory) (i t : ℕ) : ℝ :=
  causalIndicatorH traj.spotPrice i t

/-- Definitional unfolding of `AmmPoolTrajectory.priceIndicatorH`. -/
theorem priceIndicatorH_def (traj : AmmPoolTrajectory) (i t : ℕ) :
    traj.priceIndicatorH i t = causalIndicatorH traj.spotPrice i t := by rfl

/-- Nonnegativity of `traj.priceIndicatorH i t`. -/
theorem priceIndicatorH_nonneg (traj : AmmPoolTrajectory) (i t : ℕ) :
    0 ≤ traj.priceIndicatorH i t :=
  causalIndicatorH_nonneg traj.spotPrice i t

/-- Standardized daily return series `z_d = (r_d - rBar) / s_r` of `traj`. -/
noncomputable def stdReturn (traj : AmmPoolTrajectory) (d : ℕ) : ℝ :=
  standardizedReturn (dailyLogReturn traj.spotPrice) traj.rBar traj.sr d

/-- Definitional unfolding of `AmmPoolTrajectory.stdReturn`. -/
theorem stdReturn_def (traj : AmmPoolTrajectory) (d : ℕ) :
    traj.stdReturn d = standardizedReturn (dailyLogReturn traj.spotPrice) traj.rBar traj.sr d :=
  by rfl

/-- Hamilton filtered probability of the turbulent regime on day `d` along `traj`. -/
noncomputable def turbProb (traj : AmmPoolTrajectory) (d : ℕ) : ℝ :=
  filteredStateProb traj.regimeChain traj.prior traj.stdReturn d
    (turbulentRegime traj.regimeChain)

/-- Definitional unfolding of `AmmPoolTrajectory.turbProb`. -/
theorem turbProb_def (traj : AmmPoolTrajectory) (d : ℕ) :
    traj.turbProb d =
      filteredStateProb traj.regimeChain traj.prior traj.stdReturn d
        (turbulentRegime traj.regimeChain) := by rfl

/-- Nonnegativity of `traj.turbProb d`. -/
theorem turbProb_nonneg (traj : AmmPoolTrajectory) (d : ℕ) :
    0 ≤ traj.turbProb d :=
  filteredStateProb_nonneg traj.regimeChain traj.prior_nonneg traj.stdReturn d _

/-- Upper bound `traj.turbProb d ≤ 1`. -/
theorem turbProb_le_one (traj : AmmPoolTrajectory) (d : ℕ) :
    traj.turbProb d ≤ 1 :=
  filteredStateProb_le_one traj.regimeChain traj.prior_nonneg traj.sum_prior_eq_one
    traj.stdReturn d _

/-- Operational classification of day `d` as turbulent along `traj`. -/
def turbDay (traj : AmmPoolTrajectory) (d : ℕ) : Prop :=
  isTurbulentDay traj.regimeChain traj.prior traj.stdReturn d

/-- Definitional unfolding of `AmmPoolTrajectory.turbDay`. -/
theorem turbDay_def (traj : AmmPoolTrajectory) (d : ℕ) :
    traj.turbDay d = isTurbulentDay traj.regimeChain traj.prior traj.stdReturn d := by rfl

/-- Characterization `traj.turbDay d ↔ 1 / 2 < traj.turbProb d`. -/
theorem turbDay_iff (traj : AmmPoolTrajectory) (d : ℕ) :
    traj.turbDay d ↔ (1 / 2 : ℝ) < traj.turbProb d := by
  rw [AmmPoolTrajectory.turbDay_def, AmmPoolTrajectory.turbProb_def, isTurbulentDay_iff,
    turbulentRegime_eq]

/-- Turbulence episode onset on day `d` along `traj`. -/
def turbOnset (traj : AmmPoolTrajectory) (d : ℕ) : Prop :=
  isTurbulenceOnset traj.regimeChain traj.prior traj.stdReturn d

/-- Definitional unfolding of `AmmPoolTrajectory.turbOnset`. -/
theorem turbOnset_def (traj : AmmPoolTrajectory) (d : ℕ) :
    traj.turbOnset d = isTurbulenceOnset traj.regimeChain traj.prior traj.stdReturn d := by rfl

/-- Characterization of `AmmPoolTrajectory.turbOnset`. -/
theorem turbOnset_iff (traj : AmmPoolTrajectory) (d : ℕ) :
    traj.turbOnset d ↔ 1 ≤ d ∧ ¬ traj.turbDay (d - 1) ∧ traj.turbDay d := by
  rw [AmmPoolTrajectory.turbOnset_def, isTurbulenceOnset_iff, AmmPoolTrajectory.turbDay_def,
    AmmPoolTrajectory.turbDay_def]

end AmmPoolTrajectory

private noncomputable def witnessPool (d : ℕ) : ConstantProductPool where
  reserveX := 1000 + (d : ℝ)
  reserveY := 100000 + 200 * (d : ℝ)
  reserveX_pos := by positivity
  reserveY_pos := by positivity
  lpFee := 3 / 1000
  lpFee_nonneg := by norm_num
  lpFee_lt_one := by norm_num

private noncomputable def witnessTvl (d : ℕ) : ℝ :=
  (witnessPool d).tvlInY

private lemma witnessTvl_pos (d : ℕ) : 0 < witnessTvl d :=
  (witnessPool d).tvlInY_pos

private noncomputable def witnessVolume (d : ℕ) : ℝ :=
  if d < 10 then witnessTvl d / 10 else witnessTvl d / 5

private lemma witnessVolume_pos (d : ℕ) : 0 < witnessVolume d := by
  rw [witnessVolume]
  split_ifs
  · exact div_pos (witnessTvl_pos d) (by norm_num)
  · exact div_pos (witnessTvl_pos d) (by norm_num)

private noncomputable def witnessRvSq (_ : ℕ) : ℝ :=
  1 / 1000

private noncomputable def witnessTrajectory : AmmPoolTrajectory where
  pool := witnessPool
  volume := witnessVolume
  volume_pos := witnessVolume_pos
  tvl := witnessTvl
  tvl_pos := witnessTvl_pos
  rvSq := witnessRvSq
  rvSq_pos := fun _ ↦ by
    dsimp [witnessRvSq]
    norm_num
  regimeChain := ProbabilityTheory.benchmarkChain
  prior := ProbabilityTheory.stationaryDist ProbabilityTheory.benchmarkChain
  prior_nonneg := ProbabilityTheory.stationaryDist_nonneg _
  sum_prior_eq_one := ProbabilityTheory.sum_stationaryDist_eq_one _ (by
    simp [ProbabilityTheory.benchmarkChain_def]
    norm_num)
  rBar := 0
  sr := 1
  sr_pos := by norm_num

private lemma witnessTrajectory_mSeries_eq (d : ℕ) :
    witnessTrajectory.mSeries d = if d < 10 then (3 / 10 : ℝ) else (3 / 5 : ℝ) := by
  rw [AmmPoolTrajectory.mSeries_def, mIndicator_def, AmmPoolTrajectory.feeYield_def,
    dailyFeeYield_def, intervalFee_def]
  have hfee : (witnessTrajectory.pool d).lpFee = 3 / 1000 := rfl
  have hrv : witnessTrajectory.rvSq d = 1 / 1000 := rfl
  have htvl_ne : witnessTrajectory.tvl d ≠ 0 := (witnessTrajectory.tvl_pos d).ne'
  have hvol : witnessTrajectory.volume d =
      if d < 10 then witnessTrajectory.tvl d / 10 else witnessTrajectory.tvl d / 5 := rfl
  rw [hfee, hrv, hvol]
  split_ifs
  · field_simp
  · field_simp

private lemma witnessTrajectory_upwardCrossing_10 :
    isUpwardCrossing witnessTrajectory.mSeries (2 / 5) 10 := by
  rw [isUpwardCrossing_iff]
  have hm9 : witnessTrajectory.mSeries 9 = 3 / 10 := by
    rw [witnessTrajectory_mSeries_eq]
    norm_num
  have hm10 : witnessTrajectory.mSeries 10 = 3 / 5 := by
    rw [witnessTrajectory_mSeries_eq]
    norm_num
  refine ⟨by omega, ?_, ?_⟩ <;> linarith

/-- Concrete non-degenerate intended-domain witness of an `AmmPoolTrajectory`: a multi-day
Uniswap V2 pool (`lpFee = 3 / 1000`) with strictly varying reserves and TVL equal to `tvlInY`, an
upward crossing of `mSeries` above the operational threshold `2 / 5` on day `10`, fast-origin
classification, arbitrage cost coverage (`1 / 8 < mSeries 10` and `rvSq 10 / 8 < feeYield 10`),
bounded band-energy correlation `volumeVolatilityCorr ∈ [-1, 1]`, nonnegative causal price
fluctuation-to-trend ratio `0 ≤ priceIndicatorH`, and simplex-bounded `turbProb ∈ [0, 1]`. -/
theorem exists_nontrivial_ammPoolTrajectory :
    ∃ traj : AmmPoolTrajectory,
      (∀ d, (traj.pool d).lpFee = 3 / 1000) ∧
      (traj.pool 0).reserveX ≠ (traj.pool 1).reserveX ∧
      isUpwardCrossing traj.mSeries (2 / 5) 10 ∧
      isFastOriginCrossing traj.mSeries (2 / 5) 10 ∧
      (1 / 8 : ℝ) < traj.mSeries 10 ∧
      lvrArbitrageCost (traj.rvSq 10) < traj.feeYield 10 ∧
      traj.volumeVolatilityCorr slowScaleBand 288 30 330 ∈ Set.Icc (-1 : ℝ) 1 ∧
      0 ≤ traj.priceIndicatorH 2 10 ∧
      traj.turbProb 10 ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨witnessTrajectory, fun _ ↦ rfl, ?_, witnessTrajectory_upwardCrossing_10, ?_, ?_, ?_,
    witnessTrajectory.volumeVolatilityCorr_mem_Icc slowScaleBand 288 30 330,
    witnessTrajectory.priceIndicatorH_nonneg 2 10,
    ⟨witnessTrajectory.turbProb_nonneg 10, witnessTrajectory.turbProb_le_one 10⟩⟩
  · have hx0 : (witnessTrajectory.pool 0).reserveX = 1000 := by
      simp [witnessTrajectory, witnessPool]
    have hx1 : (witnessTrajectory.pool 1).reserveX = 1001 := by
      simp [witnessTrajectory, witnessPool]
      norm_num
    linarith
  · rw [isFastOriginCrossing_iff]
    refine ⟨witnessTrajectory_upwardCrossing_10, ?_⟩
    have h8 : (2 ^ 3 : ℕ) = 8 := rfl
    rw [atrousApprox_eq_sum, h8]
    simp_rw [witnessTrajectory_mSeries_eq]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  · have hm10 : witnessTrajectory.mSeries 10 = 3 / 5 := by
      rw [witnessTrajectory_mSeries_eq]
      norm_num
    linarith
  · have hm10 : (2 / 5 : ℝ) < witnessTrajectory.mSeries 10 := by
      rw [witnessTrajectory_mSeries_eq]
      norm_num
    exact (witnessTrajectory.operationalThreshold_implies_arbitrageCoverage hm10).2

end PoolTrajectory

end Papers.arxiv_2610_29485
