module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Safi, Rizwana Ahmad, Iman
   Tavakkolnia, Harald Haas, "Q-Learning for 3D Coverage in VCSEL-based Optical Wireless
   Systems", arXiv:2602.03526, https://arxiv.org/abs/2602.03526. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03526.Benchmarks
public import Papers.arxiv_2602_03526.StochasticQLearning

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete `225`-VCSEL Sample Benchmark and Episodic `Alg1` Convergence

Formalization in Lean with standard axioms of a concrete `10`-action (`5°`–`14°` in `1°` steps),
non-degenerate sample benchmark instantiation of Section V of Safi, Ahmad, Tavakkolnia, and
Haas, *Q-Learning for 3D Coverage in VCSEL-based Optical Wireless Systems* (`arXiv:2602.03526`),
proving strict interior coverage (`0 < coverageFrac < 1`) at `table1Grids 1` (`h_r = 1.0` m) and
`table1Grids 3` (`h_r = 2.0` m) (`0 < vcselReward < 100`), together with episodic backward-induction
fixed-point characterization and block-contractive convergence of Algorithm 1 directly on
`table1VCSELEnv` (`maxSteps = 4`).

## Main declarations

- `Papers.arxiv_2602_03526.sampleNoisePower`, `Papers.arxiv_2602_03526.sampleActions`:
  concrete non-degenerate receiver noise power (`10⁻⁷` W) and discrete `10`-angle beam divergence
  action grid (`5°`–`14°` in `1°` steps).
- `Papers.arxiv_2602_03526.sample_coverageFrac_pos`,
  `Papers.arxiv_2602_03526.sample_coverageFrac_lt_one`,
  `Papers.arxiv_2602_03526.sample_coverageFrac_interior`: non-triviality proofs establishing
  `0 < coverageFrac < 1` at `table1Grids 1` (`1.0` m) and `table1Grids 3` (`2.0` m) for `5°`
  (and `0 < coverageFrac` across all four heights).
- `Papers.arxiv_2602_03526.table1EpisodicOptQ`,
  `Papers.arxiv_2602_03526.table1EpisodicOptQ_eq`,
  `Papers.arxiv_2602_03526.isOptimalDivergence_greedyFromQ_table1EpisodicOptQ`: exact episodic
  Bellman fixed-point Q-table for `table1VCSELEnv` (`done = decide (s = 3)`) and optimality of its
  greedy policy at every height state.
- `Papers.arxiv_2602_03526.sampleVCSELEpsGreedyAct`,
  `Papers.arxiv_2602_03526.sampleBenchmark_alg1Train_eventually_optimal`,
  `Papers.arxiv_2602_03526.sampleBenchmark_joint_hypotheses_satisfied`: Algorithm 1 training loop
  instantiation via `epsGreedySelect` and `epsSchedule` directly on `table1VCSELEnv`
  (`maxSteps = 4`), proving convergence of `alg1Train` to `table1EpisodicOptQ`, eventual exact
  optimality of `alg1Policy`, and joint intended-domain non-vacuity.

## Source correspondence

Corresponds to `Div_Angle_VCSEL_Final.tex`, Sections IV–V
(`Algorithm 1`, , Table I  / , and
Table II , lines 339–481):
- Section V: `sampleNoisePower`, `sampleActions`, `sampleActions_pos`,
  `sample_center_grid_receivedPowerFarField_pos`, `sample_coverageFrac_pos`,
  `sample_coverageFrac_lt_one`.
- Section IV & Section V: `table1EpisodicOptQ`,
  `isOptimalDivergence_greedyFromQ_table1EpisodicOptQ`, `sampleVCSELEpsGreedyAct`,
  `sampleBenchmark_alg1Train_eventually_optimal`, `sampleBenchmark_joint_hypotheses_satisfied`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2602_03526

/-! ### 1. Non-Degenerate Sample Noise Power and Divergence Action Grid -/

section SampleParameters

/-- Concrete non-degenerate receiver noise power (`10⁻⁷` W) producing nontrivial interior coverage
(`0 < coverageFrac < 1`) across the Table I receiver grid planes. -/
noncomputable def sampleNoisePower : ℝ := 10⁻¹ ^ 7

/-- Definitional unfolding of `sampleNoisePower`. -/
theorem sampleNoisePower_def : sampleNoisePower = 10⁻¹ ^ 7 := rfl

/-- Illustrative discrete `10`-angle divergence action grid (`5°` to `14°` in `1°` steps,
covering the angles reported across receiver heights in the results table). -/
noncomputable def sampleActions (a : Fin 10) : ℝ :=
  ((a.val : ℝ) + 5) * Real.pi / 180

/-- Definitional unfolding of `sampleActions`. -/
theorem sampleActions_def (a : Fin 10) :
    sampleActions a = ((a.val : ℝ) + 5) * Real.pi / 180 := rfl

/-- Every candidate divergence angle in `sampleActions` is strictly positive. -/
theorem sampleActions_pos (a : Fin 10) : 0 < sampleActions a := by
  rw [sampleActions_def]
  have hadd : (0 : ℝ) < (a.val : ℝ) + 5 := by positivity
  exact div_pos (mul_pos hadd Real.pi_pos) (by norm_num)

/-- At the benchmark center grid point `table1Grids 1 ⟨840, by decide⟩ = (0, 0, 1)`, the center
emitter `⟨112, by decide⟩` delivers strictly positive far-field received power for every
candidate divergence action `a : Fin 10` in `sampleActions`. -/
theorem sample_center_grid_receivedPowerFarField_pos (a : Fin 10) :
    0 < receivedPowerFarField table1VCSELArray table1RxOpt
      (table1Grids 1 ⟨840, by decide⟩) (sampleActions a) ⟨112, by decide⟩ := by
  rw [table1_center_gridPos]
  exact table1_center_receivedPowerFarField_pos (sampleActions_pos a).ne'

end SampleParameters

/-! ### 2. Strict Interior Coverage (`0 < coverageFrac < 1`) at Sample Parameters -/

section SampleCoverageInterior

private lemma table1RxOpt_concentratorGain_ge :
    (9 / 4 : ℝ) ≤ table1RxOpt.concentratorGain := by
  change (9 / 4 : ℝ) ≤ concentratorGain table1RefractiveIndex table1FovAngle
  rw [concentratorGain_def, table1RefractiveIndex_def, table1FovAngle_def]
  have hsin_pos : 0 < Real.sin (75 * Real.pi / 180) ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  have hsin_le : Real.sin (75 * Real.pi / 180) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  calc
    (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 / 1 := by norm_num
    _ ≤ (3 / 2 : ℝ) ^ 2 / Real.sin (75 * Real.pi / 180) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) hsin_pos hsin_le

private lemma table1RxOpt_concentratorGain_le :
    table1RxOpt.concentratorGain ≤ 3 := by
  change concentratorGain table1RefractiveIndex table1FovAngle ≤ 3
  rw [concentratorGain_def, table1RefractiveIndex_def, table1FovAngle_def]
  have hmem1 : Real.pi / 3 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmem2 : 75 * Real.pi / 180 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_le : Real.sin (Real.pi / 3) ≤ Real.sin (75 * Real.pi / 180) :=
    Real.strictMonoOn_sin.monotoneOn hmem1 hmem2 (by linarith [Real.pi_pos])
  have hsin3 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hsin_pos : 0 < Real.sin (Real.pi / 3) := by rw [hsin3]; positivity
  have hsq : (3 / 4 : ℝ) ≤ Real.sin (75 * Real.pi / 180) ^ 2 := by
    have hpow := sq_le_sq' (by linarith) hsin_le
    rw [hsin3, div_pow, Real.sq_sqrt (by norm_num)] at hpow
    linarith
  calc
    (3 / 2 : ℝ) ^ 2 / Real.sin (75 * Real.pi / 180) ^ 2
      ≤ (3 / 2 : ℝ) ^ 2 / (3 / 4 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq
    _ = 3 := by norm_num

private lemma table1RxOpt_detectorArea_eq :
    table1RxOpt.detectorArea = 10⁻¹ ^ 4 := rfl

private lemma table1RxOpt_fovAngle_nonneg :
    0 ≤ table1RxOpt.fovAngle := by
  change 0 ≤ table1FovAngle
  rw [table1FovAngle_def]
  positivity

private lemma table1VCSELArray_txPower_eq :
    table1VCSELArray.txPower = 1 / 100 := rfl

private lemma exp_neg_nat_le_inv_two_pow (m : ℕ) :
    Real.exp (-(m : ℝ)) ≤ 1 / (2 : ℝ) ^ m := by
  have hexp : (2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
    calc
      (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m :=
          pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le m
      _ = Real.exp ((m : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 m).symm
      _ = Real.exp (m : ℝ) := by simp
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) hexp

private lemma receivedPowerFarField_downward_upper_bound
    {rxPos : EuclideanSpace ℝ (Fin 3)} {θDiv : ℝ} (hθ : 0 < θDiv) (k : Fin 225)
    {dMin sinMin : ℝ} (hdMin : 0 < dMin) (hsinMin : 0 ≤ sinMin)
    (hd : dMin ≤ gridDist rxPos (table1VCSELArray.txPos k))
    (hsin : sinMin ≤ Real.sin (angularDiff (table1VCSELArray.θMain k)
      (table1VCSELArray.φMain k) rxPos (table1VCSELArray.txPos k))) :
    receivedPowerFarField table1VCSELArray table1RxOpt rxPos θDiv k ≤
      ((2 * (1 / 100) * (10⁻¹ ^ 4) * 3) / (Real.pi * (θDiv * dMin) ^ 2)) *
        Real.exp (-2 * (sinMin / θDiv) ^ 2) := by
  have hPt_nn : 0 ≤ table1VCSELArray.txPower := by
    rw [table1VCSELArray_txPower_eq]; norm_num
  have hAd_eq : table1RxOpt.detectorArea = 10⁻¹ ^ 4 := table1RxOpt_detectorArea_eq
  have hG_le : table1RxOpt.concentratorGain ≤ 3 := table1RxOpt_concentratorGain_le
  have hG_nn : 0 ≤ table1RxOpt.concentratorGain := by
    linarith [table1RxOpt_concentratorGain_ge]
  let ψ := incidenceAngle rxPos (table1VCSELArray.txPos k)
  let θDiff := angularDiff (table1VCSELArray.θMain k) (table1VCSELArray.φMain k)
    rxPos (table1VCSELArray.txPos k)
  let d := gridDist rxPos (table1VCSELArray.txPos k)
  have hfov_le : fovGate ψ table1RxOpt.fovAngle ≤ 1 := fovGate_le_one _ _
  have hfov_nn : 0 ≤ fovGate ψ table1RxOpt.fovAngle := fovGate_nonneg _ _
  have hcos_le : Real.cos ψ ≤ 1 := Real.cos_le_one ψ
  have hcos_fov_nn : 0 ≤ Real.cos ψ * fovGate ψ table1RxOpt.fovAngle := by
    by_cases hψ : |ψ| ≤ table1RxOpt.fovAngle
    · have hψ_le : |ψ| ≤ Real.pi / 2 := by
        refine hψ.trans ?_
        change table1FovAngle ≤ Real.pi / 2
        rw [table1FovAngle_def]
        linarith [Real.pi_pos]
      rw [fovGate_of_abs_le hψ, mul_one]
      exact Real.cos_nonneg_of_mem_Icc (abs_le.mp hψ_le)
    · rw [fovGate_of_lt_abs (not_le.mp hψ), mul_zero]
  have hθDiff_nn : 0 ≤ θDiff := angularDiff_nonneg _ _ _ _
  have hsin_le_θDiff : sinMin ≤ θDiff := hsin.trans (Real.sin_le hθDiff_nn)
  have hsq_exp : (sinMin / θDiv) ^ 2 ≤ (θDiff / θDiv) ^ 2 := by
    have hdiv : sinMin / θDiv ≤ θDiff / θDiv := div_le_div_of_nonneg_right hsin_le_θDiff hθ.le
    exact pow_le_pow_left₀ (div_nonneg hsinMin hθ.le) hdiv 2
  have hexp_le : Real.exp (-2 * (θDiff / θDiv) ^ 2) ≤ Real.exp (-2 * (sinMin / θDiv) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    exact mul_le_mul_of_nonpos_left hsq_exp (by norm_num : (-2 : ℝ) ≤ 0)
  have hden_pos : 0 < Real.pi * (θDiv * dMin) ^ 2 := by positivity
  have hden_le : Real.pi * (θDiv * dMin) ^ 2 ≤ Real.pi * (θDiv * d) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    have hmul : θDiv * dMin ≤ θDiv * d := mul_le_mul_of_nonneg_left hd hθ.le
    exact pow_le_pow_left₀ (mul_nonneg hθ.le hdMin.le) hmul 2
  have hI_le :
      farFieldIrradiance table1VCSELArray.txPower θDiv d θDiff ≤
        (2 * (1 / 100) / (Real.pi * (θDiv * dMin) ^ 2)) *
          Real.exp (-2 * (sinMin / θDiv) ^ 2) := by
    rw [farFieldIrradiance_def, table1VCSELArray_txPower_eq]
    have hfrac : 2 * (1 / 100 : ℝ) / (Real.pi * (θDiv * d) ^ 2) ≤
        2 * (1 / 100 : ℝ) / (Real.pi * (θDiv * dMin) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
    exact mul_le_mul hfrac hexp_le (Real.exp_pos _).le (by positivity)
  have hI_nn : 0 ≤ farFieldIrradiance table1VCSELArray.txPower θDiv d θDiff :=
    farFieldIrradiance_nonneg hPt_nn _ _ _
  rw [receivedPowerFarField_def, receivedPower_def]
  calc
    farFieldIrradiance table1VCSELArray.txPower θDiv d θDiff * table1RxOpt.detectorArea *
        Real.cos ψ * table1RxOpt.concentratorGain * fovGate ψ table1RxOpt.fovAngle
      = (farFieldIrradiance table1VCSELArray.txPower θDiv d θDiff * table1RxOpt.detectorArea *
          table1RxOpt.concentratorGain) * (Real.cos ψ * fovGate ψ table1RxOpt.fovAngle) := by
        ring
    _ ≤ (farFieldIrradiance table1VCSELArray.txPower θDiv d θDiff * table1RxOpt.detectorArea *
          table1RxOpt.concentratorGain) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc
          Real.cos ψ * fovGate ψ table1RxOpt.fovAngle
            ≤ 1 * 1 := mul_le_mul hcos_le hfov_le hfov_nn zero_le_one
          _ = 1 := one_mul 1
    _ = farFieldIrradiance table1VCSELArray.txPower θDiv d θDiff * table1RxOpt.detectorArea *
          table1RxOpt.concentratorGain := mul_one _
    _ ≤ ((2 * (1 / 100) / (Real.pi * (θDiv * dMin) ^ 2)) *
          Real.exp (-2 * (sinMin / θDiv) ^ 2)) * (10⁻¹ ^ 4) * 3 := by
        rw [hAd_eq]
        refine mul_le_mul (mul_le_mul_of_nonneg_right hI_le (by positivity)) hG_le hG_nn
          (by positivity)
    _ = ((2 * (1 / 100) * (10⁻¹ ^ 4) * 3) / (Real.pi * (θDiv * dMin) ^ 2)) *
          Real.exp (-2 * (sinMin / θDiv) ^ 2) := by
        ring

private lemma sin_angularDiff_downward_eq (k : Fin 225)
    {rxPos : EuclideanSpace ℝ (Fin 3)} (hz : rxPos 2 < 3) :
    Real.sin (angularDiff (table1VCSELArray.θMain k) (table1VCSELArray.φMain k)
        rxPos (table1VCSELArray.txPos k)) ^ 2 =
      ((rxPos 0 - table1VCSELArray.txPos k 0) ^ 2 +
        (rxPos 1 - table1VCSELArray.txPos k 1) ^ 2) /
          gridDist rxPos (table1VCSELArray.txPos k) ^ 2 := by
  let tx := table1VCSELArray.txPos k
  let θDiff := angularDiff (table1VCSELArray.θMain k) (table1VCSELArray.φMain k) rxPos tx
  have hdir : beamDir (table1VCSELArray.θMain k) (table1VCSELArray.φMain k) =
      WithLp.toLp 2 ![0, 0, -1] := by
    ext i
    fin_cases i <;>
      simp [table1VCSELArray_θMain, table1VCSELArray_φMain, beamDir_apply_zero,
        beamDir_apply_one, beamDir_apply_two]
  have hd_pos : 0 < gridDist rxPos tx := by
    refine (gridDist_pos_iff _ _).mpr ?_
    intro heq
    have h2 : rxPos 2 = tx 2 := by rw [heq]
    have htx2 : tx 2 = 3 := rfl
    linarith
  have hcos : Real.cos θDiff = (3 - rxPos 2) / gridDist rxPos tx := by
    have hdot : ⟪beamDir (table1VCSELArray.θMain k) (table1VCSELArray.φMain k),
        gridVec rxPos tx⟫ = 3 - rxPos 2 := by
      rw [hdir, PiLp.inner_apply, Fin.sum_univ_three]
      have htx2 : tx 2 = 3 := rfl
      simp [gridVec_apply, htx2]
    change Real.cos (angularDiff (table1VCSELArray.θMain k) (table1VCSELArray.φMain k) rxPos tx) =
      (3 - rxPos 2) / gridDist rxPos tx
    rw [angularDiff_def, InnerProductGeometry.cos_angle, norm_beamDir_eq_one, one_mul,
      ← gridDist_def, hdot]
  have hsin_sq : Real.sin θDiff ^ 2 = 1 - Real.cos θDiff ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θDiff]
  have hdsq : gridDist rxPos tx ^ 2 =
      (rxPos 0 - tx 0) ^ 2 + (rxPos 1 - tx 1) ^ 2 + (3 - rxPos 2) ^ 2 := by
    rw [gridDist_sq_eq]
    have htx2 : tx 2 = 3 := rfl
    rw [htx2]
    ring
  change Real.sin θDiff ^ 2 = _
  rw [hsin_sq, hcos, div_pow, one_sub_div (pow_ne_zero 2 hd_pos.ne')]
  congr 1
  linarith [hdsq]

private lemma exp_neg_nat_le_inv_two_seven_pow (m : ℕ) :
    Real.exp (-(m : ℝ)) ≤ 1 / (27 / 10 : ℝ) ^ m := by
  have hexp : (27 / 10 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
    have h1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc
      (27 / 10 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h1 m
      _ = Real.exp ((m : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 m).symm
      _ = Real.exp (m : ℝ) := by simp
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) hexp

private lemma sample_center_sin_ge_fifth (z : ℝ) (hz_ge : 1 / 2 ≤ z) (hz_le : z ≤ 2)
    {k : Fin 225} (hk : k ≠ ⟨112, by decide⟩) :
    (1 / 5 : ℝ) ≤ Real.sin (angularDiff (table1VCSELArray.θMain k) (table1VCSELArray.φMain k)
      (WithLp.toLp 2 ![0, 0, z]) (table1VCSELArray.txPos k)) := by
  let rxPos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, z]
  let tx := table1VCSELArray.txPos k
  have hrz : rxPos 2 < 3 := by change z < 3; linarith
  have hsin_sq := sin_angularDiff_downward_eq k hrz
  have hsin_nn : 0 ≤ Real.sin (angularDiff (table1VCSELArray.θMain k) (table1VCSELArray.φMain k)
      rxPos tx) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (angularDiff_nonneg _ _ _ _) (angularDiff_le_pi _ _ _ _)
  have hk_ne : k.val ≠ 112 := fun h => hk (Fin.ext h)
  let m : ℤ := (k.val / 15 : ℕ) - 7
  let n : ℤ := (k.val % 15 : ℕ) - 7
  have hmn_ne : m ≠ 0 ∨ n ≠ 0 := by
    by_contra hzero
    rw [not_or] at hzero
    simp only [not_ne_iff] at hzero
    have hkval : k.val = 15 * (k.val / 15) + k.val % 15 := (Nat.div_add_mod k.val 15).symm
    omega
  have hmn_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
    have hsq1 : (1 : ℤ) ≤ m ^ 2 + n ^ 2 := by
      rcases hmn_ne with hm | hn
      · have hpos : 1 ≤ m ^ 2 := by rcases Int.lt_or_gt_of_ne hm with hlt | hgt <;> nlinarith
        linarith [sq_nonneg n]
      · have hpos : 1 ≤ n ^ 2 := by rcases Int.lt_or_gt_of_ne hn with hlt | hgt <;> nlinarith
        linarith [sq_nonneg m]
    exact_mod_cast hsq1
  have hxy : (rxPos 0 - tx 0) ^ 2 + (rxPos 1 - tx 1) ^ 2 =
      ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (64 / 225 : ℝ) := by
    have hx0 : tx 0 = (m : ℝ) * (8 / 15 : ℝ) := by
      have hm_cast : (m : ℝ) = ((k.val / 15 : ℕ) : ℝ) - 7 := by
        dsimp [m]; simp only [Int.cast_sub, Int.cast_ofNat]; rfl
      change (((k.val / 15 : ℕ) : ℝ) - 7) * (table1RoomL / 15) = (m : ℝ) * (8 / 15 : ℝ)
      rw [table1RoomL_def, hm_cast]
    have hy1 : tx 1 = (n : ℝ) * (8 / 15 : ℝ) := by
      have hn_cast : (n : ℝ) = ((k.val % 15 : ℕ) : ℝ) - 7 := by
        dsimp [n]; simp only [Int.cast_sub, Int.cast_ofNat]; rfl
      change (((k.val % 15 : ℕ) : ℝ) - 7) * (table1RoomW / 15) = (n : ℝ) * (8 / 15 : ℝ)
      rw [table1RoomW_def, hn_cast]
    have hrx0 : rxPos 0 = 0 := rfl
    have hrx1 : rxPos 1 = 0 := rfl
    rw [hrx0, hrx1, hx0, hy1]
    ring
  have hdsq : gridDist rxPos tx ^ 2 =
      (rxPos 0 - tx 0) ^ 2 + (rxPos 1 - tx 1) ^ 2 + (3 - z) ^ 2 := by
    rw [gridDist_sq_eq]
    have hrx2 : rxPos 2 = z := rfl
    have htx2 : tx 2 = 3 := rfl
    rw [hrx2, htx2]
    ring
  have hnum_ge : (64 / 225 : ℝ) ≤ (rxPos 0 - tx 0) ^ 2 + (rxPos 1 - tx 1) ^ 2 := by
    rw [hxy]; nlinarith
  have hdz_sq_le : (3 - z) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith
  have hsin_ge_sq : (1 / 25 : ℝ) ≤
      ((rxPos 0 - tx 0) ^ 2 + (rxPos 1 - tx 1) ^ 2) / gridDist rxPos tx ^ 2 := by
    rw [hdsq, le_div_iff₀ (by positivity)]
    linarith
  have hsq_sin : (1 / 5 : ℝ) ^ 2 ≤ Real.sin (angularDiff (table1VCSELArray.θMain k)
      (table1VCSELArray.φMain k) rxPos tx) ^ 2 := by
    rw [hsin_sq]; linarith [hsin_ge_sq]
  exact (abs_le_of_sq_le_sq' hsq_sin hsin_nn).2

private lemma downward_rx_dist_ge (rxPos : EuclideanSpace ℝ (Fin 3)) (z dMin : ℝ)
    (hrz : rxPos 2 = z) (hdMin : 0 ≤ dMin) (hdz : dMin ≤ 3 - z) (k : Fin 225) :
    dMin ≤ gridDist rxPos (table1VCSELArray.txPos k) := by
  have hsq : dMin ^ 2 ≤ gridDist rxPos (table1VCSELArray.txPos k) ^ 2 := by
    rw [gridDist_sq_eq]
    have htx2 : table1VCSELArray.txPos k 2 = 3 := rfl
    rw [hrz, htx2]
    have hdz2 : dMin ^ 2 ≤ (z - 3) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (rxPos 0 - table1VCSELArray.txPos k 0),
      sq_nonneg (rxPos 1 - table1VCSELArray.txPos k 1)]
  exact (abs_le_of_sq_le_sq' hsq (gridDist_nonneg _ _)).2

private lemma sample_center_rx_dist_ge_of_z (z : ℝ) (hz_le : z ≤ 2) (k : Fin 225) :
    (1 : ℝ) ≤ gridDist (WithLp.toLp 2 ![0, 0, z]) (table1VCSELArray.txPos k) :=
  downward_rx_dist_ge (WithLp.toLp 2 ![0, 0, z]) z 1 rfl zero_le_one (by linarith) k

private lemma table1Heights_mem_Icc (s : Fin 4) :
    (1 / 2 : ℝ) ≤ table1Heights s ∧ table1Heights s ≤ 2 := by
  fin_cases s <;> simp [table1Heights_def] <;> norm_num

private lemma table1Grids_center (s : Fin 4) :
    table1Grids s ⟨840, by decide⟩ = WithLp.toLp 2 ![0, 0, table1Heights s] := by
  rw [table1Grids_def, table1GridRes_def]
  ext i
  fin_cases i <;> simp

/-- At every benchmark height `s : Fin 4` with `sampleNoisePower = 10⁻⁷` W and `5°` divergence
(`sampleActions 0`), the center grid point is covered, so `0 < coverageFrac`. -/
theorem sample_coverageFrac_pos_of_height (s : Fin 4) :
    0 < coverageFrac table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
      (table1Grids s) (sampleActions 0) := by
  let z : ℝ := table1Heights s
  have hz_ge : (1 / 2 : ℝ) ≤ z := (table1Heights_mem_Icc s).1
  have hz_le : z ≤ 2 := (table1Heights_mem_Icc s).2
  let rxPos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, z]
  let θ₀ : ℝ := sampleActions 0
  have hθ₀_eq : θ₀ = Real.pi / 36 := by
    dsimp [θ₀]; rw [sampleActions_def]; norm_num; ring
  have hθ₀_pos : 0 < θ₀ := sampleActions_pos 0
  have hθ₀_gt : (3 / 36 : ℝ) < θ₀ := by rw [hθ₀_eq]; linarith [Real.pi_gt_three]
  have hθ₀_lt : θ₀ < (7 / 80 : ℝ) := by rw [hθ₀_eq]; linarith [Real.pi_lt_d2]
  have hp_center : (25 / 10 ^ 6 : ℝ) ≤
      receivedPowerFarField table1VCSELArray table1RxOpt rxPos θ₀ ⟨112, by decide⟩ := by
    have htx : table1VCSELArray.txPos ⟨112, by decide⟩ = WithLp.toLp 2 ![0, 0, 3] :=
      table1_center_txPos
    have hdz_pos : 0 < 3 - z := by linarith
    have hd : gridDist rxPos (table1VCSELArray.txPos ⟨112, by decide⟩) = 3 - z := by
      refine (sq_eq_sq₀ (gridDist_nonneg _ _) hdz_pos.le).mp ?_
      rw [gridDist_sq_eq, htx]
      simp [rxPos]
      ring
    have hang : angularDiff (table1VCSELArray.θMain ⟨112, by decide⟩)
        (table1VCSELArray.φMain ⟨112, by decide⟩) rxPos
        (table1VCSELArray.txPos ⟨112, by decide⟩) = 0 := by
      have hvec : gridVec rxPos (table1VCSELArray.txPos ⟨112, by decide⟩) =
          (3 - z) • beamDir (table1VCSELArray.θMain ⟨112, by decide⟩)
            (table1VCSELArray.φMain ⟨112, by decide⟩) := by
        rw [htx]
        ext i
        fin_cases i <;>
          simp [gridVec_apply, rxPos, table1VCSELArray_θMain, table1VCSELArray_φMain,
            beamDir_apply_zero, beamDir_apply_one, beamDir_apply_two]
      exact angularDiff_eq_zero_of_smul hdz_pos hvec
    have hinc : incidenceAngle rxPos (table1VCSELArray.txPos ⟨112, by decide⟩) = 0 := by
      have hvec : table1VCSELArray.txPos ⟨112, by decide⟩ - rxPos = (3 - z) • upwardNormal := by
        rw [htx]
        ext i
        fin_cases i <;>
          simp [rxPos, upwardNormal_apply_zero, upwardNormal_apply_one, upwardNormal_apply_two]
      rw [incidenceAngle_def, hvec, InnerProductGeometry.angle_smul_right_of_pos _ _ hdz_pos,
        InnerProductGeometry.angle_self upwardNormal_ne_zero]
    rw [receivedPowerFarField_def, receivedPower_def, farFieldIrradiance_def, hd, hang, hinc,
      Real.cos_zero, fovGate_of_abs_le (by rw [abs_zero]; exact table1RxOpt_fovAngle_nonneg),
      table1VCSELArray_txPower_eq, table1RxOpt_detectorArea_eq]
    simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one]
    have hG := table1RxOpt_concentratorGain_ge
    have hpi3 : Real.pi ^ 3 < (32 : ℝ) := by
      have h1 : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
      have h3 := pow_lt_pow_left₀ h1 Real.pi_pos.le (by norm_num : 3 ≠ 0)
      linarith
    have hden_pos : 0 < Real.pi * (θ₀ * (3 - z)) ^ 2 := by positivity
    have hdz_le : 3 - z ≤ (5 / 2 : ℝ) := by linarith
    have hden_le : Real.pi * (θ₀ * (3 - z)) ^ 2 ≤ Real.pi * (θ₀ * (5 / 2)) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hdz_le hθ₀_pos.le) 2
    have hden_lt : Real.pi * (θ₀ * (3 - z)) ^ 2 < 25 / 162 := by
      have hpi_rhs : Real.pi * (θ₀ * (5 / 2)) ^ 2 = (25 / 5184 : ℝ) * Real.pi ^ 3 := by
        rw [hθ₀_eq]; ring
      calc
        Real.pi * (θ₀ * (3 - z)) ^ 2 ≤ Real.pi * (θ₀ * (5 / 2)) ^ 2 := hden_le
        _ = (25 / 5184 : ℝ) * Real.pi ^ 3 := hpi_rhs
        _ < (25 / 5184 : ℝ) * 32 := by linarith [hpi3]
        _ = 25 / 162 := by norm_num
    have hI_ge : (2 * (1 / 100 : ℝ) / (25 / 162 : ℝ)) ≤
        2 * (1 / 100 : ℝ) / (Real.pi * (θ₀ * (3 - z)) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) hden_pos hden_lt.le
    calc
      (25 / 10 ^ 6 : ℝ)
        ≤ (2 * (1 / 100 : ℝ) / (25 / 162 : ℝ)) * (10⁻¹ ^ 4) * (9 / 4 : ℝ) := by norm_num
      _ ≤ (2 * (1 / 100 : ℝ) / (Real.pi * (θ₀ * (3 - z)) ^ 2)) * (10⁻¹ ^ 4) *
            table1RxOpt.concentratorGain := by gcongr
  have hp_interf : ∀ k : Fin 225, k ≠ ⟨112, by decide⟩ →
      receivedPowerFarField table1VCSELArray table1RxOpt rxPos θ₀ k ≤ (2 / 10 ^ 8 : ℝ) := by
    intro k hk
    have hup := receivedPowerFarField_downward_upper_bound hθ₀_pos k
      (dMin := 1) (sinMin := 1 / 5) (by norm_num) (by norm_num)
      (sample_center_rx_dist_ge_of_z z hz_le k) (sample_center_sin_ge_fifth z hz_ge hz_le hk)
    have hpre_den_gt : (3 * ((3 / 36 : ℝ) * 1) ^ 2) ≤ Real.pi * (θ₀ * 1) ^ 2 := by
      have h1 : (3 / 36 : ℝ) * 1 ≤ θ₀ * 1 := by linarith [hθ₀_gt]
      have h2 : ((3 / 36 : ℝ) * 1) ^ 2 ≤ (θ₀ * 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      exact mul_le_mul Real.pi_gt_three.le h2 (by positivity) Real.pi_pos.le
    have hpre_le : (2 * (1 / 100 : ℝ) * (10⁻¹ ^ 4) * 3) / (Real.pi * (θ₀ * 1) ^ 2) ≤
        (2 * (1 / 100 : ℝ) * (10⁻¹ ^ 4) * 3) / (3 * ((3 / 36 : ℝ) * 1) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hpre_den_gt
    have hexp_arg : (10 : ℝ) ≤ 2 * ((1 / 5 : ℝ) / θ₀) ^ 2 := by
      have hdiv : (16 / 7 : ℝ) ≤ (1 / 5 : ℝ) / θ₀ := by
        rw [le_div_iff₀ hθ₀_pos]; linarith [hθ₀_lt]
      have hsq : (16 / 7 : ℝ) ^ 2 ≤ ((1 / 5 : ℝ) / θ₀) ^ 2 := pow_le_pow_left₀ (by norm_num) hdiv 2
      linarith
    have hexp_le : Real.exp (-2 * ((1 / 5 : ℝ) / θ₀) ^ 2) ≤ 1 / (27 / 10 : ℝ) ^ 10 := by
      have h1 : Real.exp (-2 * ((1 / 5 : ℝ) / θ₀) ^ 2) ≤ Real.exp (-(10 : ℕ)) := by
        refine Real.exp_le_exp.mpr ?_; push_cast; linarith
      exact h1.trans (exp_neg_nat_le_inv_two_seven_pow 10)
    refine hup.trans ?_
    calc
      ((2 * (1 / 100 : ℝ) * (10⁻¹ ^ 4) * 3) / (Real.pi * (θ₀ * 1) ^ 2)) *
          Real.exp (-2 * ((1 / 5 : ℝ) / θ₀) ^ 2)
        ≤ ((2 * (1 / 100 : ℝ) * (10⁻¹ ^ 4) * 3) / (3 * ((3 / 36 : ℝ) * 1) ^ 2)) *
            (1 / (27 / 10 : ℝ) ^ 10) :=
          mul_le_mul hpre_le hexp_le (Real.exp_pos _).le (by positivity)
      _ ≤ (2 / 10 ^ 8 : ℝ) := by norm_num
  have hPt_nn : 0 ≤ table1VCSELArray.txPower := by rw [table1VCSELArray_txPower_eq]; norm_num
  have hAd_nn : 0 ≤ table1RxOpt.detectorArea := by rw [table1RxOpt_detectorArea_eq]; positivity
  have hG_nn : 0 ≤ table1RxOpt.concentratorGain := by linarith [table1RxOpt_concentratorGain_ge]
  have hFoV_le : table1RxOpt.fovAngle ≤ Real.pi / 2 := by
    change table1FovAngle ≤ Real.pi / 2; rw [table1FovAngle_def]; linarith [Real.pi_pos]
  let p := receivedPowerFarField table1VCSELArray table1RxOpt rxPos θ₀
  have hp_nn : ∀ k, 0 ≤ p k := fun k =>
    receivedPowerFarField_nonneg table1VCSELArray table1RxOpt rxPos θ₀ k hPt_nn hAd_nn hG_nn
      hFoV_le
  have hmax : ∀ k : Fin 225, p k ≤ p ⟨112, by decide⟩ := by
    intro k
    by_cases hk : k = ⟨112, by decide⟩
    · subst hk; exact le_rfl
    · exact (hp_interf k hk).trans (by linarith [hp_center])
  have hsum_erase :
      ∑ l ∈ Finset.univ.erase ⟨112, by decide⟩, p l ≤ (225 : ℝ) * (2 / 10 ^ 8 : ℝ) := by
    calc
      ∑ l ∈ Finset.univ.erase ⟨112, by decide⟩, p l
        ≤ ∑ _l ∈ Finset.univ.erase (⟨112, by decide⟩ : Fin 225), (2 / 10 ^ 8 : ℝ) :=
          Finset.sum_le_sum fun l hl => hp_interf l (Finset.ne_of_mem_erase hl)
      _ ≤ ∑ _l : Fin 225, (2 / 10 ^ 8 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
      _ = (225 : ℝ) * (2 / 10 ^ 8 : ℝ) := by simp
  have hsinr_eq := sinr_eq_div_of_isMax (p := p) sampleNoisePower hmax
  have hden_pos : 0 < (∑ l ∈ Finset.univ.erase ⟨112, by decide⟩, p l) + sampleNoisePower := by
    refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun l _ => hp_nn l) ?_
    rw [sampleNoisePower_def]; positivity
  have hden_le : (∑ l ∈ Finset.univ.erase ⟨112, by decide⟩, p l) + sampleNoisePower ≤
      (225 : ℝ) * (2 / 10 ^ 8 : ℝ) + 10⁻¹ ^ 7 := by
    rw [sampleNoisePower_def]; linarith
  have hsinr_ge : (4 : ℝ) ≤ gridSinr table1VCSELArray table1RxOpt sampleNoisePower rxPos θ₀ := by
    rw [gridSinr_def]
    change (4 : ℝ) ≤ sinr p sampleNoisePower
    rw [hsinr_eq]
    have hp_center' : (25 / 10 ^ 6 : ℝ) ≤ p ⟨112, by decide⟩ := hp_center
    have hp_112_nn : 0 ≤ p ⟨112, by decide⟩ := hp_nn ⟨112, by decide⟩
    calc
      (4 : ℝ) ≤ (25 / 10 ^ 6 : ℝ) / ((225 : ℝ) * (2 / 10 ^ 8 : ℝ) + 10⁻¹ ^ 7) := by norm_num
      _ ≤ p ⟨112, by decide⟩ /
            ((∑ l ∈ Finset.univ.erase ⟨112, by decide⟩, p l) + sampleNoisePower) :=
          div_le_div₀ hp_112_nn hp_center' hden_pos hden_le
  have hthresh_lt : table1SinrThresh < 4 := by
    rw [table1SinrThresh_def]
    have hsq : ((10 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 < 4 ^ 2 := by
      rw [← Real.rpow_natCast ((10 : ℝ) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    have hpos : 0 ≤ (10 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    nlinarith
  have hgrid_cov : table1SinrThresh ≤ gridSinr table1VCSELArray table1RxOpt sampleNoisePower
      (table1Grids s ⟨840, by decide⟩) θ₀ := by
    rw [table1Grids_center]
    exact hthresh_lt.le.trans hsinr_ge
  rw [coverageFrac_def]
  refine div_pos ?_ (by norm_num)
  let f : Fin 1681 → ℝ := fun g =>
    if table1SinrThresh ≤ gridSinr table1VCSELArray table1RxOpt sampleNoisePower
        (table1Grids s g) θ₀
    then (1 : ℝ) else 0
  have hval : f ⟨840, by decide⟩ = 1 := ite_eq_left hgrid_cov
  have hle : f ⟨840, by decide⟩ ≤ ∑ g : Fin 1681, f g :=
    Finset.single_le_sum (fun g _ => by dsimp [f]; split_ifs <;> norm_num) (Finset.mem_univ _)
  linarith

/-- At `table1Grids 1` (`h_r = 1.0` m) with `sampleNoisePower = 10⁻⁷` W and `5°` divergence
(`sampleActions 0`), the center grid point is covered, so `0 < coverageFrac`. -/
theorem sample_coverageFrac_pos :
    0 < coverageFrac table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
      (table1Grids 1) (sampleActions 0) :=
  sample_coverageFrac_pos_of_height 1

private lemma sample_corner_sin_ge_nine_fifty (z : ℝ) (hz_ge : 1 ≤ z) (hz_le : z ≤ 2)
    (k : Fin 225) :
    (9 / 50 : ℝ) ≤ Real.sin (angularDiff (table1VCSELArray.θMain k) (table1VCSELArray.φMain k)
      (WithLp.toLp 2 ![-4, -4, z]) (table1VCSELArray.txPos k)) := by
  let rxPos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-4, -4, z]
  let tx := table1VCSELArray.txPos k
  have hrz : rxPos 2 < 3 := by change z < 3; linarith
  have hsin_sq := sin_angularDiff_downward_eq k hrz
  have hsin_nn : 0 ≤ Real.sin (angularDiff (table1VCSELArray.θMain k) (table1VCSELArray.φMain k)
      rxPos tx) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (angularDiff_nonneg _ _ _ _) (angularDiff_le_pi _ _ _ _)
  have hx_ge : (4 / 15 : ℝ) ≤ tx 0 - rxPos 0 := by
    change (4 / 15 : ℝ) ≤ (((k.val / 15 : ℕ) : ℝ) - 7) * (table1RoomL / 15) - (-4)
    rw [table1RoomL_def]
    have hnat : (0 : ℝ) ≤ (k.val / 15 : ℕ) := Nat.cast_nonneg _
    linarith
  have hy_ge : (4 / 15 : ℝ) ≤ tx 1 - rxPos 1 := by
    change (4 / 15 : ℝ) ≤ (((k.val % 15 : ℕ) : ℝ) - 7) * (table1RoomW / 15) - (-4)
    rw [table1RoomW_def]
    have hnat : (0 : ℝ) ≤ (k.val % 15 : ℕ) := Nat.cast_nonneg _
    linarith
  have hxy_ge : (32 / 225 : ℝ) ≤ (rxPos 0 - tx 0) ^ 2 + (rxPos 1 - tx 1) ^ 2 := by
    have h1 : (4 / 15 : ℝ) ^ 2 ≤ (rxPos 0 - tx 0) ^ 2 := by
      have habs : (4 / 15 : ℝ) ≤ tx 0 - rxPos 0 := hx_ge
      nlinarith
    have h2 : (4 / 15 : ℝ) ^ 2 ≤ (rxPos 1 - tx 1) ^ 2 := by
      have habs : (4 / 15 : ℝ) ≤ tx 1 - rxPos 1 := hy_ge
      nlinarith
    linarith
  have hdsq : gridDist rxPos tx ^ 2 =
      (rxPos 0 - tx 0) ^ 2 + (rxPos 1 - tx 1) ^ 2 + (3 - z) ^ 2 := by
    rw [gridDist_sq_eq]
    have hrx2 : rxPos 2 = z := rfl
    have htx2 : tx 2 = 3 := rfl
    rw [hrx2, htx2]
    ring
  have hdz_sq_le : (3 - z) ^ 2 ≤ 4 := by nlinarith
  have hsin_ge_sq : (9 / 50 : ℝ) ^ 2 ≤
      ((rxPos 0 - tx 0) ^ 2 + (rxPos 1 - tx 1) ^ 2) / gridDist rxPos tx ^ 2 := by
    rw [hdsq, le_div_iff₀ (by positivity)]
    nlinarith
  have hsq_sin : (9 / 50 : ℝ) ^ 2 ≤ Real.sin (angularDiff (table1VCSELArray.θMain k)
      (table1VCSELArray.φMain k) rxPos tx) ^ 2 := by
    rw [hsin_sq]; exact hsin_ge_sq
  exact (abs_le_of_sq_le_sq' hsq_sin hsin_nn).2

private lemma sample_corner_rx_dist_ge_of_z (z : ℝ) (hz_le : z ≤ 3 / 2) (k : Fin 225) :
    (3 / 2 : ℝ) ≤ gridDist (WithLp.toLp 2 ![-4, -4, z]) (table1VCSELArray.txPos k) :=
  downward_rx_dist_ge (WithLp.toLp 2 ![-4, -4, z]) z (3 / 2) rfl (by norm_num) (by linarith) k

private lemma sample_coverageFrac_lt_one_of_corner_bound {s : Fin 4}
    (hp_lt : ∀ k : Fin 225,
      receivedPowerFarField table1VCSELArray table1RxOpt
        (WithLp.toLp 2 ![-4, -4, table1Heights s]) (sampleActions 0) k < sampleNoisePower) :
    coverageFrac table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
      (table1Grids s) (sampleActions 0) < 1 := by
  let rxPos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-4, -4, table1Heights s]
  have hrx : table1Grids s ⟨0, by decide⟩ = rxPos := by
    rw [table1Grids_def, table1GridRes_def]
    ext i
    fin_cases i
    · simp [rxPos]; norm_num
    · simp [rxPos]; norm_num
    · simp [rxPos]
  let θ₀ : ℝ := sampleActions 0
  have hPt_nn : 0 ≤ table1VCSELArray.txPower := by rw [table1VCSELArray_txPower_eq]; norm_num
  have hAd_nn : 0 ≤ table1RxOpt.detectorArea := by rw [table1RxOpt_detectorArea_eq]; positivity
  have hG_nn : 0 ≤ table1RxOpt.concentratorGain := by linarith [table1RxOpt_concentratorGain_ge]
  have hFoV_le : table1RxOpt.fovAngle ≤ Real.pi / 2 := by
    change table1FovAngle ≤ Real.pi / 2; rw [table1FovAngle_def]; linarith [Real.pi_pos]
  let p := receivedPowerFarField table1VCSELArray table1RxOpt rxPos θ₀
  have hp_nn : ∀ k, 0 ≤ p k := fun k =>
    receivedPowerFarField_nonneg table1VCSELArray table1RxOpt rxPos θ₀ k hPt_nn hAd_nn hG_nn
      hFoV_le
  have hN0_pos : 0 < sampleNoisePower := by rw [sampleNoisePower_def]; positivity
  have hsinr_lt_one : gridSinr table1VCSELArray table1RxOpt sampleNoisePower rxPos θ₀ < 1 := by
    rw [gridSinr_def]
    calc
      sinr p sampleNoisePower ≤ p (dominantIndex p) / sampleNoisePower :=
        sinr_le_div_noise hp_nn hN0_pos
      _ < sampleNoisePower / sampleNoisePower :=
        div_lt_div_of_pos_right (hp_lt (dominantIndex p)) hN0_pos
      _ = 1 := div_self hN0_pos.ne'
  have hthresh_gt_one : (1 : ℝ) < table1SinrThresh := by
    rw [table1SinrThresh_def]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have huncov : gridSinr table1VCSELArray table1RxOpt sampleNoisePower
      (table1Grids s ⟨0, by decide⟩) θ₀ < table1SinrThresh := by
    rw [hrx]
    exact hsinr_lt_one.trans hthresh_gt_one
  rw [coverageFrac_def, div_lt_one (by norm_num : (0 : ℝ) < (1681 : ℕ))]
  have hterm : ∀ g : Fin 1681,
      (if table1SinrThresh ≤ gridSinr table1VCSELArray table1RxOpt sampleNoisePower
          (table1Grids s g) θ₀
        then (1 : ℝ) else 0) ≤
        if g = ⟨0, by decide⟩ then (0 : ℝ) else 1 := by
    intro g
    by_cases hg : g = ⟨0, by decide⟩
    · subst hg
      rw [ite_eq_right (not_le.mpr huncov), ite_eq_left rfl]
    · rw [ite_eq_right hg]
      split_ifs <;> norm_num
  calc
    ∑ g : Fin 1681,
        (if table1SinrThresh ≤ gridSinr table1VCSELArray table1RxOpt sampleNoisePower
            (table1Grids s g) θ₀
          then (1 : ℝ) else 0)
      ≤ ∑ g : Fin 1681, (if g = ⟨0, by decide⟩ then (0 : ℝ) else (1 : ℝ)) :=
        Finset.sum_le_sum fun g _ => hterm g
    _ = 1680 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_zero, zero_add]
        have hcard : (Finset.univ.filter (fun g : Fin 1681 => g ≠ ⟨0, by decide⟩)).card = 1680 := by
          have hfil : Finset.univ.filter (fun g : Fin 1681 => g ≠ ⟨0, by decide⟩) =
              Finset.univ \ {⟨0, by decide⟩} := by ext g; simp
          rw [hfil]
          have hsub : ({⟨0, by decide⟩} : Finset (Fin 1681)) ⊆ Finset.univ := Finset.subset_univ _
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_fin, Finset.card_singleton]
        rw [hcard]; norm_num
    _ < ((1681 : ℕ) : ℝ) := by norm_num

/-- At `table1Grids 1` (`h_r = 1.0` m) with `sampleNoisePower = 10⁻⁷` W and `5°` divergence
(`sampleActions 0`), the corner grid point `(-4, -4, 1)` is uncovered, so `coverageFrac < 1`. -/
theorem sample_coverageFrac_lt_one_height1 :
    coverageFrac table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
      (table1Grids 1) (sampleActions 0) < 1 := by
  refine sample_coverageFrac_lt_one_of_corner_bound fun k => ?_
  let θ₀ : ℝ := sampleActions 0
  have hθ₀_eq : θ₀ = Real.pi / 36 := by dsimp [θ₀]; rw [sampleActions_def]; norm_num; ring
  have hθ₀_pos : 0 < θ₀ := sampleActions_pos 0
  have hθ₀_gt : (3 / 36 : ℝ) < θ₀ := by rw [hθ₀_eq]; linarith [Real.pi_gt_three]
  have hθ₀_lt : θ₀ < (7 / 80 : ℝ) := by rw [hθ₀_eq]; linarith [Real.pi_lt_d2]
  have hz1 : table1Heights 1 = 1 := by rw [table1Heights_def]; norm_num
  rw [hz1]
  have hup := receivedPowerFarField_downward_upper_bound hθ₀_pos k
    (dMin := 3 / 2) (sinMin := 9 / 50) (by norm_num) (by norm_num)
    (sample_corner_rx_dist_ge_of_z 1 (by norm_num) k)
    (sample_corner_sin_ge_nine_fifty 1 (by norm_num) (by norm_num) k)
  have hpre_den_gt : (3 * ((3 / 36 : ℝ) * (3 / 2)) ^ 2) ≤ Real.pi * (θ₀ * (3 / 2)) ^ 2 := by
    have h1 : (3 / 36 : ℝ) * (3 / 2) ≤ θ₀ * (3 / 2) := by linarith [hθ₀_gt]
    have h2 : ((3 / 36 : ℝ) * (3 / 2)) ^ 2 ≤ (θ₀ * (3 / 2)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h1 2
    exact mul_le_mul Real.pi_gt_three.le h2 (by positivity) Real.pi_pos.le
  have hpre_le : (2 * (1 / 100 : ℝ) * (10⁻¹ ^ 4) * 3) / (Real.pi * (θ₀ * (3 / 2)) ^ 2) ≤
      (2 * (1 / 100 : ℝ) * (10⁻¹ ^ 4) * 3) / (3 * ((3 / 36 : ℝ) * (3 / 2)) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hpre_den_gt
  have hexp_arg : (8 : ℝ) ≤ 2 * ((9 / 50 : ℝ) / θ₀) ^ 2 := by
    have hdiv : (72 / 35 : ℝ) ≤ (9 / 50 : ℝ) / θ₀ := by
      rw [le_div_iff₀ hθ₀_pos]; linarith [hθ₀_lt]
    have hsq : (72 / 35 : ℝ) ^ 2 ≤ ((9 / 50 : ℝ) / θ₀) ^ 2 := pow_le_pow_left₀ (by norm_num) hdiv 2
    linarith
  have hexp_le : Real.exp (-2 * ((9 / 50 : ℝ) / θ₀) ^ 2) ≤ 1 / (27 / 10 : ℝ) ^ 8 := by
    have h1 : Real.exp (-2 * ((9 / 50 : ℝ) / θ₀) ^ 2) ≤ Real.exp (-(8 : ℕ)) := by
      refine Real.exp_le_exp.mpr ?_; push_cast; linarith
    exact h1.trans (exp_neg_nat_le_inv_two_seven_pow 8)
  refine hup.trans_lt ?_
  rw [sampleNoisePower_def]
  calc
    ((2 * (1 / 100 : ℝ) * (10⁻¹ ^ 4) * 3) / (Real.pi * (θ₀ * (3 / 2)) ^ 2)) *
        Real.exp (-2 * ((9 / 50 : ℝ) / θ₀) ^ 2)
      ≤ ((2 * (1 / 100 : ℝ) * (10⁻¹ ^ 4) * 3) / (3 * ((3 / 36 : ℝ) * (3 / 2)) ^ 2)) *
          (1 / (27 / 10 : ℝ) ^ 8) :=
        mul_le_mul hpre_le hexp_le (Real.exp_pos _).le (by positivity)
    _ < 10⁻¹ ^ 7 := by norm_num

private lemma sample_corner_sin_ge_third (k : Fin 225) :
    (1 / 3 : ℝ) ≤ Real.sin (angularDiff (table1VCSELArray.θMain k) (table1VCSELArray.φMain k)
      (WithLp.toLp 2 ![-4, -4, 2]) (table1VCSELArray.txPos k)) := by
  let rxPos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-4, -4, 2]
  let tx := table1VCSELArray.txPos k
  have hrz : rxPos 2 < 3 := by change (2 : ℝ) < 3; norm_num
  have hsin_sq := sin_angularDiff_downward_eq k hrz
  have hsin_nn : 0 ≤ Real.sin (angularDiff (table1VCSELArray.θMain k) (table1VCSELArray.φMain k)
      rxPos tx) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (angularDiff_nonneg _ _ _ _) (angularDiff_le_pi _ _ _ _)
  have hx_ge : (4 / 15 : ℝ) ≤ tx 0 - rxPos 0 := by
    change (4 / 15 : ℝ) ≤ (((k.val / 15 : ℕ) : ℝ) - 7) * (table1RoomL / 15) - (-4)
    rw [table1RoomL_def]
    have hnat : (0 : ℝ) ≤ (k.val / 15 : ℕ) := Nat.cast_nonneg _
    linarith
  have hy_ge : (4 / 15 : ℝ) ≤ tx 1 - rxPos 1 := by
    change (4 / 15 : ℝ) ≤ (((k.val % 15 : ℕ) : ℝ) - 7) * (table1RoomW / 15) - (-4)
    rw [table1RoomW_def]
    have hnat : (0 : ℝ) ≤ (k.val % 15 : ℕ) := Nat.cast_nonneg _
    linarith
  have hxy_ge : (32 / 225 : ℝ) ≤ (rxPos 0 - tx 0) ^ 2 + (rxPos 1 - tx 1) ^ 2 := by
    have h1 : (4 / 15 : ℝ) ^ 2 ≤ (rxPos 0 - tx 0) ^ 2 := by
      have habs : (4 / 15 : ℝ) ≤ tx 0 - rxPos 0 := hx_ge; nlinarith
    have h2 : (4 / 15 : ℝ) ^ 2 ≤ (rxPos 1 - tx 1) ^ 2 := by
      have habs : (4 / 15 : ℝ) ≤ tx 1 - rxPos 1 := hy_ge; nlinarith
    linarith
  have hdsq : gridDist rxPos tx ^ 2 =
      (rxPos 0 - tx 0) ^ 2 + (rxPos 1 - tx 1) ^ 2 + 1 := by
    rw [gridDist_sq_eq]
    have hrx2 : rxPos 2 = 2 := rfl
    have htx2 : tx 2 = 3 := rfl
    rw [hrx2, htx2]; ring
  have hsin_ge_sq : (1 / 9 : ℝ) ≤
      ((rxPos 0 - tx 0) ^ 2 + (rxPos 1 - tx 1) ^ 2) / gridDist rxPos tx ^ 2 := by
    rw [hdsq, le_div_iff₀ (by positivity)]; linarith
  have hsq_sin : (1 / 3 : ℝ) ^ 2 ≤ Real.sin (angularDiff (table1VCSELArray.θMain k)
      (table1VCSELArray.φMain k) rxPos tx) ^ 2 := by
    rw [hsin_sq]; linarith [hsin_ge_sq]
  exact (abs_le_of_sq_le_sq' hsq_sin hsin_nn).2

private lemma sample_corner_rx_dist_ge (k : Fin 225) :
    (1 : ℝ) ≤ gridDist (WithLp.toLp 2 ![-4, -4, 2]) (table1VCSELArray.txPos k) :=
  downward_rx_dist_ge (WithLp.toLp 2 ![-4, -4, 2]) 2 1 rfl zero_le_one (by norm_num) k

/-- At `table1Grids 3` (`h_r = 2.0` m) with `sampleNoisePower = 10⁻⁷` W and `5°` divergence
(`sampleActions 0`), the corner grid point `(-4, -4, 2)` is uncovered, so `coverageFrac < 1`. -/
theorem sample_coverageFrac_lt_one :
    coverageFrac table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
      (table1Grids 3) (sampleActions 0) < 1 := by
  refine sample_coverageFrac_lt_one_of_corner_bound fun k => ?_
  let θ₀ : ℝ := sampleActions 0
  have hθ₀_eq : θ₀ = Real.pi / 36 := by dsimp [θ₀]; rw [sampleActions_def]; norm_num; ring
  have hθ₀_pos : 0 < θ₀ := sampleActions_pos 0
  have hθ₀_gt : (3 / 36 : ℝ) < θ₀ := by rw [hθ₀_eq]; linarith [Real.pi_gt_three]
  have hθ₀_lt : θ₀ < (1 / 9 : ℝ) := by rw [hθ₀_eq]; linarith [Real.pi_lt_four]
  have hz3 : table1Heights 3 = 2 := by rw [table1Heights_def]; norm_num
  rw [hz3]
  have hup := receivedPowerFarField_downward_upper_bound hθ₀_pos k
    (dMin := 1) (sinMin := 1 / 3) (by norm_num) (by norm_num)
    (sample_corner_rx_dist_ge k) (sample_corner_sin_ge_third k)
  have hpre_den_gt : (3 * ((3 / 36 : ℝ) * 1) ^ 2) ≤ Real.pi * (θ₀ * 1) ^ 2 := by
    have h1 : (3 / 36 : ℝ) * 1 ≤ θ₀ * 1 := by linarith [hθ₀_gt]
    have h2 : ((3 / 36 : ℝ) * 1) ^ 2 ≤ (θ₀ * 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
    exact mul_le_mul Real.pi_gt_three.le h2 (by positivity) Real.pi_pos.le
  have hpre_le : (2 * (1 / 100 : ℝ) * (10⁻¹ ^ 4) * 3) / (Real.pi * (θ₀ * 1) ^ 2) ≤
      (2 * (1 / 100 : ℝ) * (10⁻¹ ^ 4) * 3) / (3 * ((3 / 36 : ℝ) * 1) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hpre_den_gt
  have hexp_arg : (18 : ℝ) ≤ 2 * ((1 / 3 : ℝ) / θ₀) ^ 2 := by
    have hdiv : (3 : ℝ) ≤ (1 / 3 : ℝ) / θ₀ := by rw [le_div_iff₀ hθ₀_pos]; linarith [hθ₀_lt]
    have hsq : (3 : ℝ) ^ 2 ≤ ((1 / 3 : ℝ) / θ₀) ^ 2 := pow_le_pow_left₀ (by norm_num) hdiv 2
    linarith
  have hexp_le : Real.exp (-2 * ((1 / 3 : ℝ) / θ₀) ^ 2) ≤ 1 / (2 : ℝ) ^ 18 := by
    have h1 : Real.exp (-2 * ((1 / 3 : ℝ) / θ₀) ^ 2) ≤ Real.exp (-(18 : ℕ)) := by
      refine Real.exp_le_exp.mpr ?_; push_cast; linarith
    exact h1.trans (exp_neg_nat_le_inv_two_pow 18)
  refine hup.trans_lt ?_
  rw [sampleNoisePower_def]
  calc
    ((2 * (1 / 100 : ℝ) * (10⁻¹ ^ 4) * 3) / (Real.pi * (θ₀ * 1) ^ 2)) *
        Real.exp (-2 * ((1 / 3 : ℝ) / θ₀) ^ 2)
      ≤ ((2 * (1 / 100 : ℝ) * (10⁻¹ ^ 4) * 3) / (3 * ((3 / 36 : ℝ) * 1) ^ 2)) *
          (1 / (2 : ℝ) ^ 18) :=
        mul_le_mul hpre_le hexp_le (Real.exp_pos _).le (by positivity)
    _ < 10⁻¹ ^ 7 := by norm_num

/-- Both `table1Grids 1` (`h_r = 1.0` m) and `table1Grids 3` (`h_r = 2.0` m) achieve strict
interior coverage `0 < coverageFrac < 1` at `sampleNoisePower = 10⁻⁷` W and `5°` divergence. -/
theorem sample_coverageFrac_interior :
    (0 < coverageFrac table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
        (table1Grids 1) (sampleActions 0) ∧
      coverageFrac table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
        (table1Grids 1) (sampleActions 0) < 1) ∧
    (0 < coverageFrac table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
        (table1Grids 3) (sampleActions 0) ∧
      coverageFrac table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
        (table1Grids 3) (sampleActions 0) < 1) :=
  ⟨⟨sample_coverageFrac_pos, sample_coverageFrac_lt_one_height1⟩,
    ⟨sample_coverageFrac_pos_of_height 3, sample_coverageFrac_lt_one⟩⟩

end SampleCoverageInterior

/-! ### 3. Episodic Bellman Fixed Point and Convergence of Algorithm 1 on `table1VCSELEnv` -/

section EpisodicAlg1Convergence

/-- Backward-induction optimal action-value table `table1EpisodicOptQ` for the `4`-step episodic
environment `table1VCSELEnv` (`done = decide (s = 3)`): no bootstrapping at terminal state `3`
(`Q*(3, a) = R(3, a)`), and full `table1Gamma`-bootstrapping at non-terminal states `2, 1, 0`. -/
noncomputable def table1EpisodicOptQ {A : Type*} [Fintype A] [Nonempty A]
    (N0 : ℝ) (actions : A → ℝ) : Fin 4 × A → ℝ :=
  let R := vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions
  let Q3 : A → ℝ := R 3
  let V3 : ℝ := Finset.univ.sup' Finset.univ_nonempty Q3
  let Q2 : A → ℝ := fun a => R 2 a + table1Gamma * V3
  let V2 : ℝ := Finset.univ.sup' Finset.univ_nonempty Q2
  let Q1 : A → ℝ := fun a => R 1 a + table1Gamma * V2
  let V1 : ℝ := Finset.univ.sup' Finset.univ_nonempty Q1
  let Q0 : A → ℝ := fun a => R 0 a + table1Gamma * V1
  fun sa =>
    match sa.1 with
    | ⟨0, _⟩ => Q0 sa.2
    | ⟨1, _⟩ => Q1 sa.2
    | ⟨2, _⟩ => Q2 sa.2
    | ⟨3, _⟩ => Q3 sa.2

/-- Exact coordinatewise characterization of `table1EpisodicOptQ`: at `s = 3`, it equals the
immediate reward `vcselReward ... 3 a`; at `s ∈ {0, 1, 2}`, it equals
`vcselReward ... s a + table1Gamma * max_{a'} table1EpisodicOptQ (s + 1, a')`. -/
theorem table1EpisodicOptQ_eq {A : Type*} [Fintype A] [Nonempty A]
    (N0 : ℝ) (actions : A → ℝ) (s : Fin 4) (a : A) :
    table1EpisodicOptQ N0 actions (s, a) =
      if s = 3 then
        vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions 3 a
      else
        vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions s a +
          table1Gamma * Finset.univ.sup' Finset.univ_nonempty
            (fun a' => table1EpisodicOptQ N0 actions (table1NextHeight s, a')) := by
  fin_cases s <;> rfl

private lemma reward_le_of_table1EpisodicOptQ_le {A : Type*} [Fintype A] [Nonempty A]
    (N0 : ℝ) (actions : A → ℝ) (s : Fin 4) {a b : A}
    (hq : table1EpisodicOptQ N0 actions (s, a) ≤ table1EpisodicOptQ N0 actions (s, b)) :
    vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions s a ≤
      vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions s b := by
  fin_cases s
  · change table1EpisodicOptQ N0 actions (0, a) ≤ table1EpisodicOptQ N0 actions (0, b) at hq
    change vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions 0 a ≤
      vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions 0 b
    have ha := table1EpisodicOptQ_eq N0 actions 0 a
    have hb := table1EpisodicOptQ_eq N0 actions 0 b
    rw [ha, hb] at hq
    simp only [Fin.reduceEq, ↓reduceIte] at hq
    linarith
  · change table1EpisodicOptQ N0 actions (1, a) ≤ table1EpisodicOptQ N0 actions (1, b) at hq
    change vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions 1 a ≤
      vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions 1 b
    have ha := table1EpisodicOptQ_eq N0 actions 1 a
    have hb := table1EpisodicOptQ_eq N0 actions 1 b
    rw [ha, hb] at hq
    simp only [Fin.reduceEq, ↓reduceIte] at hq
    linarith
  · change table1EpisodicOptQ N0 actions (2, a) ≤ table1EpisodicOptQ N0 actions (2, b) at hq
    change vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions 2 a ≤
      vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions 2 b
    have ha := table1EpisodicOptQ_eq N0 actions 2 a
    have hb := table1EpisodicOptQ_eq N0 actions 2 b
    rw [ha, hb] at hq
    simp only [Fin.reduceEq, ↓reduceIte] at hq
    linarith
  · change table1EpisodicOptQ N0 actions (3, a) ≤ table1EpisodicOptQ N0 actions (3, b) at hq
    change vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions 3 a ≤
      vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions 3 b
    have ha := table1EpisodicOptQ_eq N0 actions 3 a
    have hb := table1EpisodicOptQ_eq N0 actions 3 b
    rw [ha, hb] at hq
    simp only [↓reduceIte] at hq
    exact hq

/-- At every height `s : Fin 4`, greedy selection from `table1EpisodicOptQ` solves the spatial
beam-divergence coverage optimization problem over `Set.range actions`. -/
theorem isOptimalDivergence_greedyFromQ_table1EpisodicOptQ {A : Type*} [Fintype A] [Nonempty A]
    (N0 : ℝ) (actions : A → ℝ) (s : Fin 4) :
    IsOptimalDivergence (Set.range actions)
      (coverageFrac table1VCSELArray table1RxOpt N0 table1SinrThresh (table1Grids s))
      (actions (greedyFromQ (table1EpisodicOptQ N0 actions) s)) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro θ ⟨a, rfl⟩
  have hq := le_greedyFromQ (table1EpisodicOptQ N0 actions) s a
  have hmul := reward_le_of_table1EpisodicOptQ_le N0 actions s hq
  simp only [vcselReward_eq_hundred_mul_coverageFrac] at hmul
  linarith

/-- Concrete $\epsilon$-greedy action selector on `table1VCSELEnv` built directly on
`epsGreedySelect` and `epsSchedule`: every `11`-th episode (`n % 11 = 1`) triggers exploration
(`u = 0 < eps`) cycling through all `10` actions `⟨(n / 11) % 10⟩`, and all intermediate episodes
exploit `greedyFromQ Q s` (`u = 1 ≥ eps`). -/
noncomputable def sampleVCSELEpsGreedyAct (n : ℕ) (eps : ℝ) (_ : ℕ) (s : Fin 4)
    (Q : Fin 4 × Fin 10 → ℝ) : Fin 10 :=
  epsGreedySelect
    (if n % 11 = 1 then 0 else 1)
    ⟨(n / 11) % 10, Nat.mod_lt _ (by norm_num)⟩
    eps Q s

private lemma sampleVCSELEpsGreedyAct_explore (m : ℕ) (eps : ℝ) (heps : 0 < eps) (k : ℕ)
    (s : Fin 4) (Q : Fin 4 × Fin 10 → ℝ) :
    sampleVCSELEpsGreedyAct (11 * m + 1) eps k s Q =
      ⟨m % 10, Nat.mod_lt _ (by norm_num)⟩ := by
  have hmod : (11 * m + 1) % 11 = 1 := by omega
  have hdiv : (11 * m + 1) / 11 = m := by omega
  simp [sampleVCSELEpsGreedyAct, hmod, hdiv, epsGreedySelect_of_lt heps]

private lemma abs_sup'_sub_sup'_le' {ι : Type*} (t : Finset ι) (ht : t.Nonempty)
    (f g : ι → ℝ) {C : ℝ} (hC : ∀ i ∈ t, |f i - g i| ≤ C) :
    |t.sup' ht f - t.sup' ht g| ≤ C := by
  have h1 : t.sup' ht f ≤ t.sup' ht g + C := by
    refine Finset.sup'_le ht _ fun i hi => ?_
    have hfg : f i - g i ≤ C := (abs_le.mp (hC i hi)).2
    have hgi : g i ≤ t.sup' ht g := Finset.le_sup' g hi
    linarith
  have h2 : t.sup' ht g ≤ t.sup' ht f + C := by
    refine Finset.sup'_le ht _ fun i hi => ?_
    have hgf : g i - f i ≤ C := by linarith [(abs_le.mp (hC i hi)).1]
    have hfi : f i ≤ t.sup' ht f := Finset.le_sup' f hi
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_alg1Step_table1VCSELEnv_self_le {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] (N0 : ℝ) (actions : A → ℝ) (s : Fin 4) (a : A)
    (Q : Fin 4 × A → ℝ) :
    let env := table1VCSELEnv N0 actions
    let Qstar := table1EpisodicOptQ N0 actions
    let Q' := (alg1Step env table1Alpha table1Gamma (s, Q) a).2.1
    |Q' (s, a) - Qstar (s, a)| ≤
      (1 - table1Alpha * (1 - table1Gamma)) * ‖Q - Qstar‖ := by
  dsimp only
  let env := table1VCSELEnv N0 actions
  let Qstar := table1EpisodicOptQ N0 actions
  let R := vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions
  have hα₀ : 0 ≤ table1Alpha := by rw [table1Alpha_def]; norm_num
  have hα₁ : table1Alpha ≤ 1 := by rw [table1Alpha_def]; norm_num
  have hγ₀ : 0 ≤ table1Gamma := table1Gamma_nonneg
  have hγ₁ : table1Gamma < 1 := table1Gamma_lt_one
  have h1γα : 1 - table1Alpha ≤ 1 - table1Alpha * (1 - table1Gamma) := by nlinarith
  by_cases hs : s = 3
  · subst hs
    have hdone : (env.step 3 a).2.2 = true := rfl
    have hrew : (env.step 3 a).2.1 = R 3 a := rfl
    rw [alg1Step_done_true env table1Alpha table1Gamma 3 Q a hdone, hrew]
    have hq3 : Qstar (3, a) = R 3 a := by
      simpa only [Qstar, ↓reduceIte] using table1EpisodicOptQ_eq N0 actions 3 a
    have hdiff : qUpdateTerminal Q table1Alpha (R 3 a) 3 a (3, a) - Qstar (3, a) =
        (1 - table1Alpha) * (Q (3, a) - Qstar (3, a)) := by
      rw [qUpdateTerminal_self, hq3]
      ring
    have hcoord : |Q (3, a) - Qstar (3, a)| ≤ ‖Q - Qstar‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (Q - Qstar) (3, a)
    rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα₁)]
    calc
      (1 - table1Alpha) * |Q (3, a) - Qstar (3, a)|
        ≤ (1 - table1Alpha) * ‖Q - Qstar‖ :=
          mul_le_mul_of_nonneg_left hcoord (sub_nonneg.mpr hα₁)
      _ ≤ (1 - table1Alpha * (1 - table1Gamma)) * ‖Q - Qstar‖ :=
          mul_le_mul_of_nonneg_right h1γα (norm_nonneg _)
  · have hdone : (env.step s a).2.2 = false := by
      change decide (s = 3) = false
      simp [hs]
    have hs' : (env.step s a).1 = table1NextHeight s := rfl
    have hrew : (env.step s a).2.1 = R s a := rfl
    rw [alg1Step_done_false env table1Alpha table1Gamma s Q a hdone, hs', hrew]
    have hqstar : Qstar (s, a) = R s a + table1Gamma *
        Finset.univ.sup' Finset.univ_nonempty (fun a' => Qstar (table1NextHeight s, a')) := by
      have h := table1EpisodicOptQ_eq N0 actions s a
      simp only [hs, ↓reduceIte] at h
      exact h
    have hdiff :
        qUpdate Q table1Alpha (R s a) table1Gamma s a (table1NextHeight s) (s, a) - Qstar (s, a) =
          (1 - table1Alpha) * (Q (s, a) - Qstar (s, a)) +
            table1Alpha * table1Gamma *
              (Finset.univ.sup' Finset.univ_nonempty (fun a' => Q (table1NextHeight s, a')) -
                Finset.univ.sup' Finset.univ_nonempty
                  (fun a' => Qstar (table1NextHeight s, a'))) := by
      rw [qUpdate_self]
      have hmul := congr_arg (table1Alpha * ·) hqstar
      linarith
    have hsup :
        |Finset.univ.sup' Finset.univ_nonempty (fun a' => Q (table1NextHeight s, a')) -
            Finset.univ.sup' Finset.univ_nonempty (fun a' => Qstar (table1NextHeight s, a'))| ≤
          ‖Q - Qstar‖ := by
      refine abs_sup'_sub_sup'_le' Finset.univ Finset.univ_nonempty _ _ fun a' _ => ?_
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        norm_le_pi_norm (Q - Qstar) (table1NextHeight s, a')
    have hcoord : |Q (s, a) - Qstar (s, a)| ≤ ‖Q - Qstar‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (Q - Qstar) (s, a)
    calc
      |qUpdate Q table1Alpha (R s a) table1Gamma s a (table1NextHeight s) (s, a) - Qstar (s, a)|
        ≤ |(1 - table1Alpha) * (Q (s, a) - Qstar (s, a))| +
            |table1Alpha * table1Gamma *
              (Finset.univ.sup' Finset.univ_nonempty (fun a' => Q (table1NextHeight s, a')) -
                Finset.univ.sup' Finset.univ_nonempty
                  (fun a' => Qstar (table1NextHeight s, a')))| := by
            rw [hdiff]
            exact abs_add_le _ _
      _ = (1 - table1Alpha) * |Q (s, a) - Qstar (s, a)| +
            (table1Alpha * table1Gamma) *
              |Finset.univ.sup' Finset.univ_nonempty (fun a' => Q (table1NextHeight s, a')) -
                Finset.univ.sup' Finset.univ_nonempty
                  (fun a' => Qstar (table1NextHeight s, a'))| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα₁),
              abs_of_nonneg (mul_nonneg hα₀ hγ₀)]
      _ ≤ (1 - table1Alpha) * ‖Q - Qstar‖ + (table1Alpha * table1Gamma) * ‖Q - Qstar‖ := by
            gcongr
      _ = (1 - table1Alpha * (1 - table1Gamma)) * ‖Q - Qstar‖ := by ring

private lemma alg1Step_table1VCSELEnv_ne {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] (N0 : ℝ) (actions : A → ℝ) (s : Fin 4) (a : A)
    (Q : Fin 4 × A → ℝ) {sa : Fin 4 × A} (hsa : sa ≠ (s, a)) :
    (alg1Step (table1VCSELEnv N0 actions) table1Alpha table1Gamma (s, Q) a).2.1 sa = Q sa := by
  rw [alg1Step_snd_fst]
  split_ifs
  · exact qUpdateTerminal_ne Q table1Alpha _ s a hsa
  · exact qUpdate_ne Q table1Alpha _ table1Gamma s a _ hsa

private lemma norm_alg1Step_table1VCSELEnv_sub_le {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] (N0 : ℝ) (actions : A → ℝ) (s : Fin 4) (a : A) (Q : Fin 4 × A → ℝ) :
    ‖(alg1Step (table1VCSELEnv N0 actions) table1Alpha table1Gamma (s, Q) a).2.1 -
        table1EpisodicOptQ N0 actions‖ ≤
      ‖Q - table1EpisodicOptQ N0 actions‖ := by
  let Qstar := table1EpisodicOptQ N0 actions
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (Q - Qstar))).mpr fun sa => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hρ₁ : 1 - table1Alpha * (1 - table1Gamma) ≤ 1 := by
    have hα₀ : 0 ≤ table1Alpha := by rw [table1Alpha_def]; norm_num
    have hγ₁ : table1Gamma < 1 := table1Gamma_lt_one
    nlinarith
  by_cases hsa : sa = (s, a)
  · subst hsa
    exact (abs_alg1Step_table1VCSELEnv_self_le N0 actions s a Q).trans
      (mul_le_of_le_one_left (norm_nonneg _) hρ₁)
  · rw [alg1Step_table1VCSELEnv_ne N0 actions s a Q hsa]
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (Q - Qstar) sa

private lemma norm_alg1Run_table1VCSELEnv_sub_le {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] (N0 : ℝ) (actions : A → ℝ) (act : ℕ → Fin 4 → (Fin 4 × A → ℝ) → A)
    (k rem : ℕ) (s : Fin 4) (Q : Fin 4 × A → ℝ) (done : Bool) :
    ‖(alg1Run (table1VCSELEnv N0 actions) table1Alpha table1Gamma act k rem s Q done).2.1 -
        table1EpisodicOptQ N0 actions‖ ≤
      ‖Q - table1EpisodicOptQ N0 actions‖ := by
  induction rem generalizing k s Q done with
  | zero => exact le_rfl
  | succ rem ih =>
      cases done with
      | true => rw [alg1Run_done]
      | false =>
          rw [alg1Run_succ_false]
          exact (ih _ _ _ _).trans
            (norm_alg1Step_table1VCSELEnv_sub_le N0 actions s (act k s Q) Q)

private lemma norm_alg1Episode_table1VCSELEnv_sub_le {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] (N0 : ℝ) (actions : A → ℝ) (act : ℕ → Fin 4 → (Fin 4 × A → ℝ) → A)
    (maxSteps : ℕ) (Q₀ : Fin 4 × A → ℝ) :
    ‖alg1Episode (table1VCSELEnv N0 actions) table1Alpha table1Gamma act maxSteps Q₀ -
        table1EpisodicOptQ N0 actions‖ ≤
      ‖Q₀ - table1EpisodicOptQ N0 actions‖ :=
  norm_alg1Run_table1VCSELEnv_sub_le N0 actions act 0 maxSteps 0 Q₀ false

private lemma alg1Episode_table1VCSELEnv_four_constAct_abs_le {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] (N0 : ℝ) (actions : A → ℝ) (a0 : A)
    (act : ℕ → Fin 4 → (Fin 4 × A → ℝ) → A)
    (hact : ∀ k s Q, act k s Q = a0) (Q₀ : Fin 4 × A → ℝ) (s : Fin 4) :
    let Qstar := table1EpisodicOptQ N0 actions
    let Q' := alg1Episode (table1VCSELEnv N0 actions) table1Alpha table1Gamma act 4 Q₀
    |Q' (s, a0) - Qstar (s, a0)| ≤
      (1 - table1Alpha * (1 - table1Gamma)) * ‖Q₀ - Qstar‖ := by
  dsimp only
  let env := table1VCSELEnv N0 actions
  let Qstar := table1EpisodicOptQ N0 actions
  let Q1 := (alg1Step env table1Alpha table1Gamma (0, Q₀) a0).2.1
  let Q2 := (alg1Step env table1Alpha table1Gamma (1, Q1) a0).2.1
  let Q3 := (alg1Step env table1Alpha table1Gamma (2, Q2) a0).2.1
  let Q4 := (alg1Step env table1Alpha table1Gamma (3, Q3) a0).2.1
  have hQ'_eq : alg1Episode env table1Alpha table1Gamma act 4 Q₀ = Q4 := by
    rw [alg1Episode_def]
    change (alg1Run env table1Alpha table1Gamma act 0 4 0 Q₀ false).2.1 = Q4
    rw [alg1Run_succ_false, hact 0 0 Q₀]
    have hstep0 : alg1Step env table1Alpha table1Gamma (0, Q₀) a0 = (1, Q1, false) := rfl
    rw [hstep0, alg1Run_succ_false, hact 1 1 Q1]
    have hstep1 : alg1Step env table1Alpha table1Gamma (1, Q1) a0 = (2, Q2, false) := rfl
    rw [hstep1, alg1Run_succ_false, hact 2 2 Q2]
    have hstep2 : alg1Step env table1Alpha table1Gamma (2, Q2) a0 = (3, Q3, false) := rfl
    rw [hstep2, alg1Run_succ_false, hact 3 3 Q3]
    have hstep3 : alg1Step env table1Alpha table1Gamma (3, Q3) a0 = (0, Q4, true) := rfl
    rw [hstep3, alg1Run_done]
  rw [hQ'_eq]
  have hρ₀ : 0 ≤ 1 - table1Alpha * (1 - table1Gamma) := by
    have hα₁ : table1Alpha ≤ 1 := by rw [table1Alpha_def]; norm_num
    have hγ₀ : 0 ≤ table1Gamma := table1Gamma_nonneg
    have hα₀ : 0 ≤ table1Alpha := by rw [table1Alpha_def]; norm_num
    nlinarith
  have hn1 : ‖Q1 - Qstar‖ ≤ ‖Q₀ - Qstar‖ := norm_alg1Step_table1VCSELEnv_sub_le N0 actions 0 a0 Q₀
  have hn2 : ‖Q2 - Qstar‖ ≤ ‖Q₀ - Qstar‖ :=
    (norm_alg1Step_table1VCSELEnv_sub_le N0 actions 1 a0 Q1).trans hn1
  have hn3 : ‖Q3 - Qstar‖ ≤ ‖Q₀ - Qstar‖ :=
    (norm_alg1Step_table1VCSELEnv_sub_le N0 actions 2 a0 Q2).trans hn2
  fin_cases s
  · dsimp only
    have hne1 : ((0 : Fin 4), a0) ≠ ((1 : Fin 4), a0) := by simp
    have hne2 : ((0 : Fin 4), a0) ≠ ((2 : Fin 4), a0) := by simp
    have hne3 : ((0 : Fin 4), a0) ≠ ((3 : Fin 4), a0) := by simp
    change |(alg1Step env table1Alpha table1Gamma (3, Q3) a0).2.1 (0, a0) - Qstar (0, a0)| ≤ _
    rw [alg1Step_table1VCSELEnv_ne N0 actions 3 a0 Q3 hne3]
    change |(alg1Step env table1Alpha table1Gamma (2, Q2) a0).2.1 (0, a0) - Qstar (0, a0)| ≤ _
    rw [alg1Step_table1VCSELEnv_ne N0 actions 2 a0 Q2 hne2]
    change |(alg1Step env table1Alpha table1Gamma (1, Q1) a0).2.1 (0, a0) - Qstar (0, a0)| ≤ _
    rw [alg1Step_table1VCSELEnv_ne N0 actions 1 a0 Q1 hne1]
    exact abs_alg1Step_table1VCSELEnv_self_le N0 actions 0 a0 Q₀
  · dsimp only
    have hne2 : ((1 : Fin 4), a0) ≠ ((2 : Fin 4), a0) := by simp
    have hne3 : ((1 : Fin 4), a0) ≠ ((3 : Fin 4), a0) := by simp
    change |(alg1Step env table1Alpha table1Gamma (3, Q3) a0).2.1 (1, a0) - Qstar (1, a0)| ≤ _
    rw [alg1Step_table1VCSELEnv_ne N0 actions 3 a0 Q3 hne3]
    change |(alg1Step env table1Alpha table1Gamma (2, Q2) a0).2.1 (1, a0) - Qstar (1, a0)| ≤ _
    rw [alg1Step_table1VCSELEnv_ne N0 actions 2 a0 Q2 hne2]
    exact (abs_alg1Step_table1VCSELEnv_self_le N0 actions 1 a0 Q1).trans
      (mul_le_mul_of_nonneg_left hn1 hρ₀)
  · dsimp only
    have hne3 : ((2 : Fin 4), a0) ≠ ((3 : Fin 4), a0) := by simp
    change |(alg1Step env table1Alpha table1Gamma (3, Q3) a0).2.1 (2, a0) - Qstar (2, a0)| ≤ _
    rw [alg1Step_table1VCSELEnv_ne N0 actions 3 a0 Q3 hne3]
    exact (abs_alg1Step_table1VCSELEnv_self_le N0 actions 2 a0 Q2).trans
      (mul_le_mul_of_nonneg_left hn2 hρ₀)
  · dsimp only
    exact (abs_alg1Step_table1VCSELEnv_self_le N0 actions 3 a0 Q3).trans
      (mul_le_mul_of_nonneg_left hn3 hρ₀)

private lemma sample_alg1Train_mono_norm (N0 : ℝ) (actions : Fin 10 → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ‖alg1Train (table1VCSELEnv N0 actions) table1Alpha table1Gamma table1EpsMin table1EpsMax
          table1Lam sampleVCSELEpsGreedyAct 4 n -
        table1EpisodicOptQ N0 actions‖ ≤
      ‖alg1Train (table1VCSELEnv N0 actions) table1Alpha table1Gamma table1EpsMin table1EpsMax
          table1Lam sampleVCSELEpsGreedyAct 4 m -
        table1EpisodicOptQ N0 actions‖ := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
      rw [alg1Train_succ]
      exact (norm_alg1Episode_table1VCSELEnv_sub_le N0 actions _ 4 _).trans ih

private lemma sample_alg1Train_block_contraction (N0 : ℝ) (actions : Fin 10 → ℝ) (b : ℕ) :
    let Q := alg1Train (table1VCSELEnv N0 actions) table1Alpha table1Gamma table1EpsMin
      table1EpsMax table1Lam sampleVCSELEpsGreedyAct 4
    let Qstar := table1EpisodicOptQ N0 actions
    ‖Q (110 * (b + 1)) - Qstar‖ ≤
      (1 - table1Alpha * (1 - table1Gamma)) * ‖Q (110 * b) - Qstar‖ := by
  dsimp only
  let env := table1VCSELEnv N0 actions
  let Q := alg1Train env table1Alpha table1Gamma table1EpsMin table1EpsMax table1Lam
    sampleVCSELEpsGreedyAct 4
  let Qstar := table1EpisodicOptQ N0 actions
  let ρ : ℝ := 1 - table1Alpha * (1 - table1Gamma)
  have hρ₀ : 0 ≤ ρ := by
    have hα₀ : 0 ≤ table1Alpha := by rw [table1Alpha_def]; norm_num
    have hα₁ : table1Alpha ≤ 1 := by rw [table1Alpha_def]; norm_num
    have hγ₀ : 0 ≤ table1Gamma := table1Gamma_nonneg
    dsimp [ρ]; nlinarith
  have hEpsLt : table1EpsMin < table1EpsMax := by
    rw [table1EpsMin_def, table1EpsMax_def]; norm_num
  have hEpsMin0 : 0 < table1EpsMin := by rw [table1EpsMin_def]; norm_num
  have hcoord : ∀ s : Fin 4, ∀ a : Fin 10,
      ∀ n : ℕ, 110 * b + 11 * a.val + 1 ≤ n →
        |Q n (s, a) - Qstar (s, a)| ≤ ρ * ‖Q (110 * b) - Qstar‖ := by
    intro s a n hn
    induction n, hn using Nat.le_induction with
    | base =>
        let m := 10 * b + a.val
        have hstep_idx : 110 * b + 11 * a.val + 1 = (11 * m) + 1 := by ring
        have heps : 0 < epsSchedule table1EpsMin table1EpsMax table1Lam (11 * m + 1) :=
          hEpsMin0.trans (epsSchedule_gt_epsMin hEpsLt _)
        have hact : ∀ k s' Q',
            sampleVCSELEpsGreedyAct (11 * m + 1)
                (epsSchedule table1EpsMin table1EpsMax table1Lam (11 * m + 1)) k s' Q' = a := by
          intro k s' Q'
          rw [sampleVCSELEpsGreedyAct_explore m _ heps k s' Q']
          ext
          simp only [m]
          have ha : a.val < 10 := a.isLt
          omega
        have hbase_le :
            |alg1Episode env table1Alpha table1Gamma
                  (sampleVCSELEpsGreedyAct (11 * m + 1)
                    (epsSchedule table1EpsMin table1EpsMax table1Lam (11 * m + 1)))
                  4 (Q (11 * m)) (s, a) - Qstar (s, a)| ≤
              ρ * ‖Q (11 * m) - Qstar‖ :=
          alg1Episode_table1VCSELEnv_four_constAct_abs_le N0 actions a _ hact (Q (11 * m)) s
        have htrain : Q (110 * b + 11 * a.val + 1) =
            alg1Episode env table1Alpha table1Gamma
              (sampleVCSELEpsGreedyAct (11 * m + 1)
                (epsSchedule table1EpsMin table1EpsMax table1Lam (11 * m + 1)))
              4 (Q (11 * m)) := by
          rw [hstep_idx]
          exact alg1Train_succ env table1Alpha table1Gamma table1EpsMin table1EpsMax table1Lam
            sampleVCSELEpsGreedyAct 4 (11 * m)
        have hmono : ‖Q (11 * m) - Qstar‖ ≤ ‖Q (110 * b) - Qstar‖ :=
          sample_alg1Train_mono_norm N0 actions (by dsimp [m]; omega)
        rw [htrain]
        exact hbase_le.trans (mul_le_mul_of_nonneg_left hmono hρ₀)
    | succ n hn ih =>
        let eps := epsSchedule table1EpsMin table1EpsMax table1Lam (n + 1)
        let act := sampleVCSELEpsGreedyAct (n + 1) eps
        have hQ_succ : Q (n + 1) = alg1Episode env table1Alpha table1Gamma act 4 (Q n) :=
          alg1Train_succ env table1Alpha table1Gamma table1EpsMin table1EpsMax table1Lam
            sampleVCSELEpsGreedyAct 4 n
        rw [hQ_succ]
        let Q0' := Q n
        let Q1' := (alg1Step env table1Alpha table1Gamma (0, Q0') (act 0 0 Q0')).2.1
        let Q2' := (alg1Step env table1Alpha table1Gamma (1, Q1') (act 1 1 Q1')).2.1
        let Q3' := (alg1Step env table1Alpha table1Gamma (2, Q2') (act 2 2 Q2')).2.1
        let Q4' := (alg1Step env table1Alpha table1Gamma (3, Q3') (act 3 3 Q3')).2.1
        have hQ'_eq : alg1Episode env table1Alpha table1Gamma act 4 Q0' = Q4' := by
          rw [alg1Episode_def]
          change (alg1Run env table1Alpha table1Gamma act 0 4 0 Q0' false).2.1 = Q4'
          rw [alg1Run_succ_false]
          have hstep0 : alg1Step env table1Alpha table1Gamma (0, Q0') (act 0 0 Q0') =
              (1, Q1', false) := rfl
          rw [hstep0, alg1Run_succ_false]
          have hstep1 : alg1Step env table1Alpha table1Gamma (1, Q1') (act 1 1 Q1') =
              (2, Q2', false) := rfl
          rw [hstep1, alg1Run_succ_false]
          have hstep2 : alg1Step env table1Alpha table1Gamma (2, Q2') (act 2 2 Q2') =
              (3, Q3', false) := rfl
          rw [hstep2, alg1Run_succ_false]
          have hstep3 : alg1Step env table1Alpha table1Gamma (3, Q3') (act 3 3 Q3') =
              (0, Q4', true) := rfl
          rw [hstep3, alg1Run_done]
        have hn0 : ‖Q0' - Qstar‖ ≤ ‖Q (110 * b) - Qstar‖ :=
          sample_alg1Train_mono_norm N0 actions (by omega)
        have hn1 : ‖Q1' - Qstar‖ ≤ ‖Q (110 * b) - Qstar‖ :=
          (norm_alg1Step_table1VCSELEnv_sub_le N0 actions 0 _ Q0').trans hn0
        have hn2 : ‖Q2' - Qstar‖ ≤ ‖Q (110 * b) - Qstar‖ :=
          (norm_alg1Step_table1VCSELEnv_sub_le N0 actions 1 _ Q1').trans hn1
        have hn3 : ‖Q3' - Qstar‖ ≤ ‖Q (110 * b) - Qstar‖ :=
          (norm_alg1Step_table1VCSELEnv_sub_le N0 actions 2 _ Q2').trans hn2
        have hstep_coord : ∀ (s0 : Fin 4) (a0 : Fin 10) (Qi : Fin 4 × Fin 10 → ℝ),
            |Qi (s, a) - Qstar (s, a)| ≤ ρ * ‖Q (110 * b) - Qstar‖ →
            ‖Qi - Qstar‖ ≤ ‖Q (110 * b) - Qstar‖ →
            |(alg1Step env table1Alpha table1Gamma (s0, Qi) a0).2.1 (s, a) - Qstar (s, a)| ≤
              ρ * ‖Q (110 * b) - Qstar‖ := by
          intro s0 a0 Qi hprev hnorm
          by_cases heq : (s, a) = (s0, a0)
          · rw [heq]
            exact (abs_alg1Step_table1VCSELEnv_self_le N0 actions s0 a0 Qi).trans
              (mul_le_mul_of_nonneg_left hnorm hρ₀)
          · rw [alg1Step_table1VCSELEnv_ne N0 actions s0 a0 Qi heq]
            exact hprev
        rw [hQ'_eq]
        refine hstep_coord 3 (act 3 3 Q3') Q3' ?_ hn3
        refine hstep_coord 2 (act 2 2 Q2') Q2' ?_ hn2
        refine hstep_coord 1 (act 1 1 Q1') Q1' ?_ hn1
        exact hstep_coord 0 (act 0 0 Q0') Q0' ih hn0
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hρ₀ (norm_nonneg _))).mpr fun ⟨s, a⟩ => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hle_end : 110 * b + 11 * a.val + 1 ≤ 110 * (b + 1) := by
    have ha : a.val < 10 := a.isLt
    omega
  exact hcoord s a (110 * (b + 1)) hle_end

/-- Multi-episode `alg1Train` directly on the `4`-step episodic environment `table1VCSELEnv`
with `sampleVCSELEpsGreedyAct` (built on `epsGreedySelect` and `epsSchedule`) converges
geometrically to `table1EpisodicOptQ`, and `alg1Policy` eventually yields exact
`IsOptimalDivergence` at every height `s : Fin 4`. -/
theorem sampleBenchmark_alg1Train_eventually_optimal (N0 : ℝ) (actions : Fin 10 → ℝ) :
    Tendsto
      (alg1Train (table1VCSELEnv N0 actions) table1Alpha table1Gamma table1EpsMin
        table1EpsMax table1Lam sampleVCSELEpsGreedyAct 4)
      atTop
      (𝓝 (table1EpisodicOptQ N0 actions)) ∧
    ∀ᶠ nEp in atTop, ∀ s : Fin 4,
      IsOptimalDivergence (Set.range actions)
        (coverageFrac table1VCSELArray table1RxOpt N0 table1SinrThresh (table1Grids s))
        (actions (alg1Policy (table1VCSELEnv N0 actions) table1Alpha table1Gamma
          table1EpsMin table1EpsMax table1Lam sampleVCSELEpsGreedyAct 4 nEp s)) := by
  let env := table1VCSELEnv N0 actions
  let Q := alg1Train env table1Alpha table1Gamma table1EpsMin table1EpsMax table1Lam
    sampleVCSELEpsGreedyAct 4
  let Qstar := table1EpisodicOptQ N0 actions
  let ρ : ℝ := 1 - table1Alpha * (1 - table1Gamma)
  have hρ₀ : 0 ≤ ρ := by
    have hα₁ : table1Alpha ≤ 1 := by rw [table1Alpha_def]; norm_num
    have hα₀ : 0 ≤ table1Alpha := by rw [table1Alpha_def]; norm_num
    have hγ₀ : 0 ≤ table1Gamma := table1Gamma_nonneg
    dsimp [ρ]; nlinarith
  have hρ₁ : ρ < 1 := by
    have hα₀ : 0 < table1Alpha := by rw [table1Alpha_def]; norm_num
    have hγ₁ : table1Gamma < 1 := table1Gamma_lt_one
    dsimp [ρ]; nlinarith
  have hblock : ∀ b : ℕ, ‖Q (110 * (b + 1)) - Qstar‖ ≤ ρ * ‖Q (110 * b) - Qstar‖ :=
    sample_alg1Train_block_contraction N0 actions
  have hblock_tendsto : Tendsto (fun b : ℕ => ‖Q (110 * b) - Qstar‖) atTop (𝓝 0) := by
    refine ProbabilityTheory.tendsto_zero_of_contraction_perturbation
      (α := fun _ => 1 - ρ) (β := fun _ => 0) (γ := fun _ => 0)
      (fun _ => norm_nonneg _)
      (fun _ => sub_nonneg.mpr hρ₁.le)
      (fun _ => le_rfl)
      (fun hs => by
        have hconst : (1 - ρ) = 0 := by
          have := hs.tendsto_atTop_zero
          exact tendsto_nhds_unique tendsto_const_nhds this
        linarith)
      (Eventually.of_forall fun _ => by linarith)
      tendsto_const_nhds
      summable_zero
      (Eventually.of_forall fun b => by
        have hb := hblock b
        have h1 : 1 - (1 - ρ) = ρ := by ring
        rw [h1, mul_zero, add_zero, add_zero]
        exact hb)
  have hconv : Tendsto Q atTop (𝓝 Qstar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiv : Tendsto (fun n : ℕ => ‖Q (110 * (n / 110)) - Qstar‖) atTop (𝓝 0) := by
      refine hblock_tendsto.comp (tendsto_atTop_atTop.mpr fun B => ⟨110 * B, fun n hn => ?_⟩)
      exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun n => ?_)
    exact sample_alg1Train_mono_norm N0 actions (Nat.mul_div_le n 110)
  refine ⟨hconv, ?_⟩
  have hpair : ∀ s : Fin 4, ∀ a : Fin 10, Qstar (s, a) < Qstar (s, greedyFromQ Qstar s) →
      ∀ᶠ nEp in atTop, Q nEp (s, a) < Q nEp (s, greedyFromQ Qstar s) := by
    intro s a hlt
    have ht1 : Tendsto (fun nEp => Q nEp (s, a)) atTop (𝓝 (Qstar (s, a))) :=
      ((continuous_apply (s, a)).tendsto Qstar).comp hconv
    have ht2 : Tendsto (fun nEp => Q nEp (s, greedyFromQ Qstar s)) atTop
        (𝓝 (Qstar (s, greedyFromQ Qstar s))) :=
      ((continuous_apply (s, greedyFromQ Qstar s)).tendsto Qstar).comp hconv
    have hdiff : Tendsto (fun nEp => Q nEp (s, greedyFromQ Qstar s) - Q nEp (s, a)) atTop
        (𝓝 (Qstar (s, greedyFromQ Qstar s) - Qstar (s, a))) :=
      ht2.sub ht1
    exact (hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))).mono fun nEp hn => sub_pos.mp hn
  have hall : ∀ᶠ nEp in atTop, ∀ s : Fin 4, ∀ a : Fin 10,
      Qstar (s, a) < Qstar (s, greedyFromQ Qstar s) →
        Q nEp (s, a) < Q nEp (s, greedyFromQ Qstar s) :=
    Filter.eventually_all.mpr fun s => Filter.eventually_all.mpr fun a => by
      by_cases hlt : Qstar (s, a) < Qstar (s, greedyFromQ Qstar s)
      · exact (hpair s a hlt).mono fun _ hn _ => hn
      · exact Eventually.of_forall fun _ h => absurd h hlt
  refine hall.mono fun nEp hn s => ?_
  have hge : Qstar (s, greedyFromQ Qstar s) ≤
      Qstar (s, greedyFromQ (Q nEp) s) := by
    by_contra! hlt
    have hlt_n := hn s (greedyFromQ (Q nEp) s) hlt
    have hmax_n := le_greedyFromQ (Q nEp) s (greedyFromQ Qstar s)
    linarith
  have hR_le : ∀ θ ∈ Set.range actions,
      coverageFrac table1VCSELArray table1RxOpt N0 table1SinrThresh (table1Grids s) θ ≤
        coverageFrac table1VCSELArray table1RxOpt N0 table1SinrThresh (table1Grids s)
          (actions (greedyFromQ (Q nEp) s)) := by
    rintro θ ⟨a, rfl⟩
    have hle_star : Qstar (s, a) ≤ Qstar (s, greedyFromQ (Q nEp) s) :=
      (le_greedyFromQ Qstar s a).trans hge
    have hR_mono := reward_le_of_table1EpisodicOptQ_le N0 actions s hle_star
    simp only [vcselReward_eq_hundred_mul_coverageFrac] at hR_mono
    linarith
  exact ⟨⟨greedyFromQ (Q nEp) s, rfl⟩, hR_le⟩

/-- Concrete joint intended-domain non-vacuity witness on `sampleNoisePower = 10⁻⁷` W and
`sampleActions`: all `table1_joint_hypotheses_satisfied` predicates hold together with strict
interior coverage (`0 < coverageFrac < 1`) and reward (`0 < vcselReward < 100`) at both
`table1Grids 1` and `table1Grids 3`, `8000` training steps over `table1Episodes = 2000` `4`-step
episodes of `table1VCSELEnv`, and eventual exact optimality of `alg1Policy`. -/
theorem sampleBenchmark_joint_hypotheses_satisfied :
    0 < sampleNoisePower ∧
    ((0 < coverageFrac table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
          (table1Grids 1) (sampleActions 0) ∧
        coverageFrac table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
          (table1Grids 1) (sampleActions 0) < 1) ∧
      (0 < coverageFrac table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
          (table1Grids 3) (sampleActions 0) ∧
        coverageFrac table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
          (table1Grids 3) (sampleActions 0) < 1)) ∧
    ((0 < vcselReward table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
          table1Grids sampleActions 1 0 ∧
        vcselReward table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
          table1Grids sampleActions 1 0 < 100) ∧
      (0 < vcselReward table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
          table1Grids sampleActions 3 0 ∧
        vcselReward table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
          table1Grids sampleActions 3 0 < 100)) ∧
    (∀ a : Fin 10,
      0 < receivedPowerFarField table1VCSELArray table1RxOpt
        (table1Grids 1 ⟨840, by decide⟩) (sampleActions a) ⟨112, by decide⟩) ∧
    alg1TrainSteps (table1VCSELEnv sampleNoisePower sampleActions) table1Alpha table1Gamma
      table1EpsMin table1EpsMax table1Lam sampleVCSELEpsGreedyAct 4 table1Episodes = 8000 ∧
    (∀ᶠ nEp in atTop, ∀ s : Fin 4,
      IsOptimalDivergence (Set.range sampleActions)
        (coverageFrac table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
          (table1Grids s))
        (sampleActions (alg1Policy (table1VCSELEnv sampleNoisePower sampleActions)
          table1Alpha table1Gamma table1EpsMin table1EpsMax table1Lam
          sampleVCSELEpsGreedyAct 4 nEp s))) := by
  have hN0 : 0 < sampleNoisePower := by rw [sampleNoisePower_def]; positivity
  have hint := sample_coverageFrac_interior
  have hsteps := (table1_joint_hypotheses_satisfied sampleNoisePower hN0 sampleActions)
    |>.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sampleVCSELEpsGreedyAct
  refine ⟨hN0, hint, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, sample_center_grid_receivedPowerFarField_pos, hsteps, ?_⟩
  · rw [vcselReward_eq_hundred_mul_coverageFrac]; linarith [hint.1.1]
  · rw [vcselReward_eq_hundred_mul_coverageFrac]; linarith [hint.1.2]
  · rw [vcselReward_eq_hundred_mul_coverageFrac]; linarith [hint.2.1]
  · rw [vcselReward_eq_hundred_mul_coverageFrac]; linarith [hint.2.2]
  · exact (sampleBenchmark_alg1Train_eventually_optimal sampleNoisePower sampleActions).2

/-- Agreement between `table1EpisodicOptQ` and `finEpisodicOptQ` on `table1VCSELEnv`. -/
theorem table1EpisodicOptQ_eq_finEpisodicOptQ {A : Type*} [Fintype A] [Nonempty A]
    (N0 : ℝ) (actions : A → ℝ) : table1EpisodicOptQ N0 actions = finEpisodicOptQ
      (vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions)
      table1Gamma := by
  have h3 : ∀ a, table1EpisodicOptQ N0 actions (3, a) = finEpisodicOptQ
      (vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions)
      table1Gamma (3, a) := fun a => by rw [table1EpisodicOptQ_eq, finEpisodicOptQ_eq]; rfl
  have h2 : ∀ a, table1EpisodicOptQ N0 actions (2, a) = finEpisodicOptQ
      (vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions)
      table1Gamma (2, a) := fun a => by
    rw [table1EpisodicOptQ_eq, finEpisodicOptQ_eq]
    simp [-vcselReward_apply, table1NextHeight_def, h3]
  have h1 : ∀ a, table1EpisodicOptQ N0 actions (1, a) = finEpisodicOptQ
      (vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions)
      table1Gamma (1, a) := fun a => by
    rw [table1EpisodicOptQ_eq, finEpisodicOptQ_eq]
    simp [-vcselReward_apply, table1NextHeight_def, h2]
  ext ⟨s, a⟩
  fin_cases s <;> simp [-vcselReward_apply, table1EpisodicOptQ_eq, finEpisodicOptQ_eq,
    table1NextHeight_def, h1, h2, h3]

/-- Almost-sure sample-path convergence of Algorithm 1 on `table1VCSELEnv` under canonical
i.i.d. $\epsilon$-greedy exploration (`alg1SampleMeasure (Fin 10)`). -/
theorem sampleBenchmark_alg1Train_ae_eventually_optimal (N0 : ℝ) (actions : Fin 10 → ℝ) :
    ∀ᵐ ω ∂alg1SampleMeasure (Fin 10),
      Tendsto (alg1Train (table1VCSELEnv N0 actions) table1Alpha table1Gamma table1EpsMin
          table1EpsMax table1Lam (alg1StochasticAct 4 ω) 4)
        atTop (𝓝 (table1EpisodicOptQ N0 actions)) ∧
      ∀ᶠ nEp in atTop, ∀ s : Fin 4, IsOptimalDivergence (Set.range actions)
        (coverageFrac table1VCSELArray table1RxOpt N0 table1SinrThresh (table1Grids s))
        (actions (alg1Policy (table1VCSELEnv N0 actions) table1Alpha table1Gamma
          table1EpsMin table1EpsMax table1Lam (alg1StochasticAct 4 ω) 4 nEp s)) := by
  filter_upwards [ae_tendsto_alg1Train_table1VCSELEnv_stochastic N0 actions] with ω ⟨hQ, hpol⟩
  rw [← table1EpisodicOptQ_eq_finEpisodicOptQ] at hQ
  exact ⟨hQ, hpol⟩

end EpisodicAlg1Convergence

end Papers.arxiv_2602_03526
