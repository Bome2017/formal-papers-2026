module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Bingli Jiao, Rui
   Zhang, "Two-Timescale Antenna Positioning for Pinching-Antenna System Based on Statistical
   Channel Information", arXiv:2610.30670 (v1), https://arxiv.org/abs/2610.30670, DOI:
   https://doi.org/10.1109/TCOMM.2026.3745140. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30670.SingleUser
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Distributions.Gaussian.Moments
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statistical Rician Channel Law, Second Moments, and Two-Timescale Formulations

Constructs a concrete product probability space inhabiting `RicianChannelLaw`, derives the
second-moment and expected channel power identities, and formalizes the two-timescale
optimization problems (12a)--(12d) and (14) under standard Lean axioms.

## Main declarations

- `ricianIndex`, `ricianSampleSpace`, `ricianCoordMeasure`, `ricianMeasure`, `ricianChannelRV`,
  `ricianChannelRV_hasLaw`: canonical product probability space realizing `RicianChannelLaw`,
  with physical-scale witnesses `sampleRicianLaw` and `sampleSingleUser_joint_witness`.
- `integral_nlos_pathResp_normSq`, `integral_sum_pathResp_normSq`, `integral_gainConstA_eq`,
  `integral_gainConstA_singleUserLargeOpt_ge`, `integral_channelGain_at_largePos_ricianMeasure`:
  second-moment identities linking Section II Eqs. (8c)--(8d) to `nlosAndLosBasePower` and Eq. (15).
- `feasibleLargeX`, `feasibleSmallX`, `feasibleBeamformers`, `instantMaxMinRate`,
  `instantSingleUserMaxGain`, `instantMaxMinRate_singleUser_eq`, `ergodicMaxMinRate`,
  `ergodicSingleUserMaxGain`, `problem12Opt`, `problem14Opt`, `ergodicMaxMinRate_singleUser_eq`,
  `problem14Opt_eq_of_onePath`, `problem12Opt_eq_of_onePath`,
  `problem12Opt_eq_logb_problem14Opt_of_onePath`, `problem14Opt_eq_of_zeroSmallLength`:
  Problem (12) (`max1`) and Problem (14) (`max2`) formulations, single-user MRT reduction,
  and exact one-path (`L_n = 1`) / zero-interval (`D_n = 0`) scope theorems.

## Source correspondence

Corresponds to `PASS_two_timescale.tex` (`arXiv:2610.30670v1`),
Section II, Eqs. (8c)--(8d) and Eqs. (12a)--(12d), and Section III, Eqs. (14)--(15).

## Formalization notes

Eqs. (14)--(15) are valid in the one-path (`L_n = 1`) regime (and Eq. (15) holds for Problem
(14) when `D_n = 0`), as proved in `problem14Opt_eq_of_onePath`, `problem12Opt_eq_of_onePath`,
and `problem14Opt_eq_of_zeroSmallLength`; both claims fail in general (see `SingleUserErgodic`
and `SingleUserLargeOptCounterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_30670

open Real Complex MeasureTheory ProbabilityTheory Matrix

/-! ### 1. Concrete Product Probability Space for `RicianChannelLaw` (Eqs. 8c--8d) -/

/-- Coordinate index `(coordType, k, n, l)` for NLoS components: `0` real, `1` imag, `2` AoD. -/
abbrev ricianIndex {N K : ℕ} (L : Fin K → Fin N → ℕ) : Type :=
  Fin 3 × (k : Fin K) × (n : Fin N) × Fin (L k n)

/-- Canonical product sample space supporting independent NLoS path components. -/
abbrev ricianSampleSpace {N K : ℕ} (L : Fin K → Fin N → ℕ) : Type := ricianIndex L → ℝ

/-- Marginal probability measure for a single coordinate of `ricianSampleSpace`. -/
def ricianCoordMeasure {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (idx : ricianIndex p.numPaths) : Measure ℝ :=
  if idx.1.val = 0 then gaussianReal 0 (nlosHalfVar g p x₀ idx.2.1 idx.2.2.1)
  else if idx.1.val = 1 then gaussianReal 0 (nlosHalfVar g p x₀ idx.2.1 idx.2.2.1)
  else TauCeti.Probability.uniformMeasure 0 Real.pi

theorem ricianCoordMeasure_def {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (idx : ricianIndex p.numPaths) : ricianCoordMeasure g p x₀ idx =
      if idx.1.val = 0 then gaussianReal 0 (nlosHalfVar g p x₀ idx.2.1 idx.2.2.1)
      else if idx.1.val = 1 then gaussianReal 0 (nlosHalfVar g p x₀ idx.2.1 idx.2.2.1)
      else TauCeti.Probability.uniformMeasure 0 Real.pi := by rw [ricianCoordMeasure]

@[simp] theorem ricianCoordMeasure_zero {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) (l : Fin (p.numPaths k n)) : ricianCoordMeasure g p
      x₀ (0, ⟨k, ⟨n, l⟩⟩) = gaussianReal 0 (nlosHalfVar g p x₀ k n) := by
  rw [ricianCoordMeasure_def]; simp

@[simp] theorem ricianCoordMeasure_one {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) (l : Fin (p.numPaths k n)) : ricianCoordMeasure g p
      x₀ (1, ⟨k, ⟨n, l⟩⟩) = gaussianReal 0 (nlosHalfVar g p x₀ k n) := by
  rw [ricianCoordMeasure_def]; simp

@[simp] theorem ricianCoordMeasure_two {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) (l : Fin (p.numPaths k n)) : ricianCoordMeasure g p
      x₀ (2, ⟨k, ⟨n, l⟩⟩) = TauCeti.Probability.uniformMeasure 0 Real.pi := by
  rw [ricianCoordMeasure_def]; simp

instance instIsProbabilityMeasureRicianCoordMeasure {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (x₀ : Fin N → ℝ) (idx : ricianIndex p.numPaths) :
    IsProbabilityMeasure (ricianCoordMeasure g p x₀ idx) := by
  rw [ricianCoordMeasure_def]; split_ifs
  · exact instIsProbabilityMeasureGaussianReal 0 _
  · exact instIsProbabilityMeasureGaussianReal 0 _
  · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.pi_pos

/-- Canonical product probability measure `Measure.pi` for the statistical Rician channel. -/
def ricianMeasure {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) : Measure (ricianSampleSpace p.numPaths) :=
  Measure.pi (ricianCoordMeasure g p x₀)

theorem ricianMeasure_def {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) :
    ricianMeasure g p x₀ = Measure.pi (ricianCoordMeasure g p x₀) := by rw [ricianMeasure]

instance instIsProbabilityMeasureRicianMeasure {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (x₀ : Fin N → ℝ) :
    IsProbabilityMeasure (ricianMeasure g p x₀) := by rw [ricianMeasure_def]; infer_instance

/-- Canonical measurable map sending a product sample `ω` to a `PathRealization` whose index `0`
path is deterministic LoS and indices `1 ≤ l.val` are NLoS components. -/
def ricianChannelRV {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K) (x₀ : Fin N → ℝ)
    (ω : ricianSampleSpace p.numPaths) : PathRealization N K p.numPaths where
  pathResp k n l :=
    if l.val = 0 then losPathResp g p x₀ k n else ⟨ω (0, ⟨k, ⟨n, l⟩⟩), ω (1, ⟨k, ⟨n, l⟩⟩)⟩
  aod k n l :=
    if l.val = 0 then losAoD g x₀ k n else min (max (ω (2, ⟨k, ⟨n, l⟩⟩)) 0) Real.pi

theorem ricianChannelRV_def {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (ω : ricianSampleSpace p.numPaths) : ricianChannelRV g p x₀ ω = {
      pathResp := fun k n l ↦ if l.val = 0 then losPathResp g p x₀ k n else
        ⟨ω (0, ⟨k, ⟨n, l⟩⟩), ω (1, ⟨k, ⟨n, l⟩⟩)⟩
      aod := fun k n l ↦ if l.val = 0 then losAoD g x₀ k n
        else min (max (ω (2, ⟨k, ⟨n, l⟩⟩)) 0) Real.pi } := by rw [ricianChannelRV]

@[simp] theorem ricianChannelRV_pathResp_zero {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (x₀ : Fin N → ℝ) (ω : ricianSampleSpace p.numPaths) (k : Fin K)
    (n : Fin N) (hl : 0 < p.numPaths k n) : (ricianChannelRV g p x₀ ω).pathResp k n ⟨0, hl⟩ =
      losPathResp g p x₀ k n := by rw [ricianChannelRV_def]; simp

@[simp] theorem ricianChannelRV_aod_zero {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (ω : ricianSampleSpace p.numPaths) (k : Fin K) (n : Fin N)
    (hl : 0 < p.numPaths k n) : (ricianChannelRV g p x₀ ω).aod k n ⟨0, hl⟩ =
      losAoD g x₀ k n := by rw [ricianChannelRV_def]; simp

@[simp] theorem ricianChannelRV_pathResp_nlos {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (x₀ : Fin N → ℝ) (ω : ricianSampleSpace p.numPaths) (k : Fin K)
    (n : Fin N) {l : Fin (p.numPaths k n)} (hl : 1 ≤ l.val) : (ricianChannelRV g p x₀ ω).pathResp
      k n l = ⟨ω (0, ⟨k, ⟨n, l⟩⟩), ω (1, ⟨k, ⟨n, l⟩⟩)⟩ := by
  rw [ricianChannelRV_def]; simp [show l.val ≠ 0 by omega]

@[simp] theorem ricianChannelRV_aod_nlos {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (ω : ricianSampleSpace p.numPaths) (k : Fin K) (n : Fin N)
    {l : Fin (p.numPaths k n)} (hl : 1 ≤ l.val) : (ricianChannelRV g p x₀ ω).aod k n l =
      min (max (ω (2, ⟨k, ⟨n, l⟩⟩)) 0) Real.pi := by
  rw [ricianChannelRV_def]; simp [show l.val ≠ 0 by omega]

/-- Every sample realization produced by `ricianChannelRV` is LoS-consistent. -/
theorem ricianChannelRV_losConsistent {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (ω : ricianSampleSpace p.numPaths) :
    IsLoSConsistent g p x₀ (ricianChannelRV g p x₀ ω) := by
  rw [isLoSConsistent_iff]
  refine ⟨fun k n hl ↦ ⟨ricianChannelRV_aod_zero g p x₀ ω k n hl,
    ricianChannelRV_pathResp_zero g p x₀ ω k n hl⟩, fun k n l ↦ ?_⟩
  by_cases hl : l.val = 0
  · rw [show l = ⟨0, lt_of_le_of_lt (Nat.zero_le _) l.isLt⟩ from Fin.ext hl,
      ricianChannelRV_aod_zero, losAoD_def]
    exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  · rw [ricianChannelRV_aod_nlos g p x₀ ω k n (by omega)]
    exact ⟨le_min (le_max_right _ _) Real.pi_pos.le, min_le_right _ _⟩

private theorem rician_coord_iIndepFun {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) : iIndepFun (fun (idx : ricianIndex p.numPaths)
      (ω : ricianSampleSpace p.numPaths) ↦ ω idx) (ricianMeasure g p x₀) := by
  rw [ricianMeasure_def]
  exact iIndepFun_pi (μ := ricianCoordMeasure g p x₀) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)

/-- The canonical product realization `ricianChannelRV` satisfies `RicianChannelLaw` under
`ricianMeasure`. -/
theorem ricianChannelRV_hasLaw {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) :
    RicianChannelLaw (ricianMeasure g p x₀) g p x₀ (ricianChannelRV g p x₀) where
  isProb := instIsProbabilityMeasureRicianMeasure g p x₀
  losConsistent := ricianChannelRV_losConsistent g p x₀
  nlosReLaw k n l hl := by
    rw [show (fun ω ↦ ((ricianChannelRV g p x₀ ω).pathResp k n l).re) = fun ω ↦
      ω (0, ⟨k, ⟨n, l⟩⟩) from funext fun ω ↦ by simp [hl], ricianMeasure_def]
    simpa using (measurePreserving_eval (ricianCoordMeasure g p x₀) (0, ⟨k, ⟨n, l⟩⟩)).hasLaw
  nlosImLaw k n l hl := by
    rw [show (fun ω ↦ ((ricianChannelRV g p x₀ ω).pathResp k n l).im) = fun ω ↦
      ω (1, ⟨k, ⟨n, l⟩⟩) from funext fun ω ↦ by simp [hl], ricianMeasure_def]
    simpa using (measurePreserving_eval (ricianCoordMeasure g p x₀) (1, ⟨k, ⟨n, l⟩⟩)).hasLaw
  nlosReImIndep k n l hl := by
    rw [show (fun ω ↦ ((ricianChannelRV g p x₀ ω).pathResp k n l).re) = fun ω ↦
        ω (0, ⟨k, ⟨n, l⟩⟩) from funext fun ω ↦ by simp [hl],
      show (fun ω ↦ ((ricianChannelRV g p x₀ ω).pathResp k n l).im) = fun ω ↦
        ω (1, ⟨k, ⟨n, l⟩⟩) from funext fun ω ↦ by simp [hl]]
    exact (rician_coord_iIndepFun g p x₀).indepFun (fun h ↦ by cases h)
  nlosAoDLaw k n l hl := by
    have hZ : HasLaw (fun ω : ricianSampleSpace p.numPaths ↦ ω (2, ⟨k, ⟨n, l⟩⟩))
        (TauCeti.Probability.uniformMeasure 0 Real.pi) (ricianMeasure g p x₀) := by
      rw [ricianMeasure_def]
      simpa using (measurePreserving_eval (ricianCoordMeasure g p x₀) (2, ⟨k, ⟨n, l⟩⟩)).hasLaw
    have hae : ∀ᵐ ω ∂(ricianMeasure g p x₀), ω (2, ⟨k, ⟨n, l⟩⟩) ∈ Set.Ioc 0 Real.pi := by
      rw [hZ.ae_iff (measurable_mem.mpr measurableSet_Ioc)]
      exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    refine hZ.congr ?_; filter_upwards [hae] with ω hω
    rw [ricianChannelRV_aod_nlos g p x₀ ω k n hl, max_eq_left hω.1.le, min_eq_left hω.2]


/-! ### 2. Second-Moment and Expected Channel Power Identities (Eqs. 8c--8d, 15) -/

private theorem gaussian_part_sq_stats {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : NNReal} {f : Ω → ℝ} (hf : HasLaw f (gaussianReal 0 v) P) :
    Integrable (fun ω ↦ f ω ^ 2) P ∧ ∫ ω, f ω ^ 2 ∂P = (v : ℝ) := by
  refine ⟨hf.integrable_comp (memLp_id_gaussianReal 2).integrable_sq, ?_⟩
  change P[(fun x : ℝ ↦ x ^ 2) ∘ f] = _
  rw [hf.integral_comp (continuous_pow 2).aestronglyMeasurable,
    TauCeti.Probability.integral_sq_gaussianReal]; ring

theorem integrable_nlos_pathResp_normSq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K : ℕ} {g : PassGeometry N K} {p : ChannelParams N K} {x₀ : Fin N → ℝ}
    {X : Ω → PathRealization N K p.numPaths} (hLaw : RicianChannelLaw P g p x₀ X)
    (k : Fin K) (n : Fin N) (l : Fin (p.numPaths k n)) (hl : 1 ≤ l.val) :
    Integrable (fun ω ↦ ‖(X ω).pathResp k n l‖ ^ 2) P := by
  rw [show (fun ω ↦ ‖(X ω).pathResp k n l‖ ^ 2) = fun ω ↦
    ((X ω).pathResp k n l).re ^ 2 + ((X ω).pathResp k n l).im ^ 2 from
      funext fun ω ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
  exact (gaussian_part_sq_stats (hLaw.nlosReLaw k n l hl)).1.add
    (gaussian_part_sq_stats (hLaw.nlosImLaw k n l hl)).1

/-- Expected squared norm of each NLoS path response equals `2 * nlosHalfVar` (Eqs. 8c--8d). -/
theorem integral_nlos_pathResp_normSq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K : ℕ} {g : PassGeometry N K} {p : ChannelParams N K} {x₀ : Fin N → ℝ}
    {X : Ω → PathRealization N K p.numPaths} (hLaw : RicianChannelLaw P g p x₀ X)
    (k : Fin K) (n : Fin N) (l : Fin (p.numPaths k n)) (hl : 1 ≤ l.val) :
    ∫ ω, ‖(X ω).pathResp k n l‖ ^ 2 ∂P = 2 * (nlosHalfVar g p x₀ k n : ℝ) := by
  have hre := gaussian_part_sq_stats (hLaw.nlosReLaw k n l hl)
  have him := gaussian_part_sq_stats (hLaw.nlosImLaw k n l hl)
  rw [show (fun ω ↦ ‖(X ω).pathResp k n l‖ ^ 2) = fun ω ↦
      ((X ω).pathResp k n l).re ^ 2 + ((X ω).pathResp k n l).im ^ 2 from
    funext fun ω ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
    integral_add hre.1 him.1, hre.2, him.2]; ring

private theorem norm_losPathResp_sq {N K : ℕ} (g : PassGeometry N K) {p : ChannelParams N K}
    (hp : p.IsValid) (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) : ‖losPathResp g p x₀ k n‖ ^ 2 =
    p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp) * p.ricianFactor k n /
      (p.ricianFactor k n + 1) := by
  rw [ChannelParams.isValid_def] at hp; rw [losPathResp_def, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg hp.2.2.1.le (Real.rpow_nonneg
    (distToUser_nonneg g x₀ k n) _)) (hp.2.2.2.2.2.1 k n)) (by linarith [hp.2.2.2.2.2.1 k n]))

private theorem coe_nlosHalfVar_eq {N K : ℕ} (g : PassGeometry N K) {p : ChannelParams N K}
    (hp : p.IsValid) (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) (hL : 2 ≤ p.numPaths k n) :
    (nlosHalfVar g p x₀ k n : ℝ) = p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp) /
      (2 * (p.ricianFactor k n + 1) * ((p.numPaths k n : ℝ) - 1)) := by
  rw [ChannelParams.isValid_def] at hp; rw [nlosHalfVar_def, Real.coe_toNNReal]
  have hL1 : (0 : ℝ) ≤ (p.numPaths k n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p.numPaths k n : ℝ) := by exact_mod_cast hL
    linarith
  exact div_nonneg (mul_nonneg hp.2.2.1.le (Real.rpow_nonneg (distToUser_nonneg g x₀ k n) _))
    (mul_nonneg (mul_nonneg (by positivity) (by linarith [hp.2.2.2.2.2.1 k n])) hL1)

/-- Expected total path energy `E[∑_l |b_{k,n}^l|²] = β₀ d_{k,n}^{-α}` under any
`RicianChannelLaw` (Eqs. 8c--8d). -/
theorem integral_sum_pathResp_normSq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K : ℕ} {g : PassGeometry N K} {p : ChannelParams N K} {x₀ : Fin N → ℝ}
    {X : Ω → PathRealization N K p.numPaths} (hLaw : RicianChannelLaw P g p x₀ X)
    (hp : p.IsValid) (k : Fin K) (n : Fin N) (hL : 2 ≤ p.numPaths k n)
    (hd : 0 < distToUser g x₀ k n) :
    ∫ ω, ∑ l : Fin (p.numPaths k n), ‖(X ω).pathResp k n l‖ ^ 2 ∂P =
      p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp) := by
  have : IsProbabilityMeasure P := hLaw.isProb
  have hp' := hp; rw [ChannelParams.isValid_def] at hp'
  have hL_pos : 0 < p.numPaths k n := by omega
  let l₀ : Fin (p.numPaths k n) := ⟨0, hL_pos⟩; have hl0 : l₀.val = 0 := rfl
  have hlos_const : (fun ω ↦ ‖(X ω).pathResp k n l₀‖ ^ 2) =
      fun _ ↦ ‖losPathResp g p x₀ k n‖ ^ 2 := funext fun ω ↦ by
    rw [((isLoSConsistent_iff g p x₀ (X ω)).mp (hLaw.losConsistent ω)).1 k n hL_pos |>.2]
  have hint : ∀ l ∈ (Finset.univ : Finset (Fin (p.numPaths k n))),
      Integrable (fun ω ↦ ‖(X ω).pathResp k n l‖ ^ 2) P := fun l _ ↦ by
    by_cases hl : l.val = 0
    · rw [show l = l₀ from Fin.ext hl, hlos_const]; exact integrable_const _
    · exact integrable_nlos_pathResp_normSq hLaw k n l (by omega)
  rw [MeasureTheory.integral_finsetSum _ hint,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀)]
  have hlos_term : ∫ ω, ‖(X ω).pathResp k n l₀‖ ^ 2 ∂P = p.refGain * distToUser g x₀ k n ^
      (-p.pathLossExp) * p.ricianFactor k n / (p.ricianFactor k n + 1) := by
    rw [hlos_const, integral_const, Measure.real_def]; simp [norm_losPathResp_sq g hp x₀ k n]
  have hnlos_term : ∀ l ∈ Finset.univ.erase l₀, ∫ ω, ‖(X ω).pathResp k n l‖ ^ 2 ∂P = 2 *
      (p.refGain * distToUser g x₀ k n ^ (-p.pathLossExp) /
        (2 * (p.ricianFactor k n + 1) * ((p.numPaths k n : ℝ) - 1))) := fun l hl ↦ by
    have hl1 : 1 ≤ l.val := by
      have : l.val ≠ l₀.val := fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h); omega
    rw [integral_nlos_pathResp_normSq hLaw k n l hl1, coe_nlosHalfVar_eq g hp x₀ k n hL]
  rw [hlos_term, Finset.sum_congr rfl hnlos_term, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ l₀), Finset.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ p.numPaths k n), Nat.cast_one]
  have hL_ne : (p.numPaths k n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p.numPaths k n : ℝ) := by exact_mod_cast hL
    linarith
  field_simp [hL_ne, (by linarith [hp'.2.2.2.2.2.1 k n] : p.ricianFactor k n + 1 ≠ 0),
    (Real.rpow_pos_of_pos hd _).ne']

/-- Expected `gainConstA` equals `ρ_n² β₀ d_{0,n}^{-α}` for general `K ≥ 1`. -/
theorem integral_gainConstA_eq_powerScale_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K : ℕ} [NeZero K] {g : PassGeometry N K} {p : ChannelParams N K} {x₀ : Fin N → ℝ}
    {X : Ω → PathRealization N K p.numPaths} (hLaw : RicianChannelLaw P g p x₀ X)
    (hp : p.IsValid) (n : Fin N) (hL : 2 ≤ p.numPaths 0 n) (hd : 0 < distToUser g x₀ 0 n) :
    ∫ ω, gainConstA p (X ω) n ∂P =
      p.powerScale n ^ 2 * (p.refGain * distToUser g x₀ 0 n ^ (-p.pathLossExp)) := by
  simp_rw [gainConstA_def]
  rw [integral_const_mul, integral_sum_pathResp_normSq hLaw hp 0 n hL hd]

/-- Expected `gainConstA` equals `nlosAndLosBasePower` when `K = 1` (Eqs. 8c--8d, 15). -/
theorem integral_gainConstA_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {g : PassGeometry N 1} {p : ChannelParams N 1} {x₀ : Fin N → ℝ}
    {X : Ω → PathRealization N 1 p.numPaths} (hLaw : RicianChannelLaw P g p x₀ X)
    (hp : p.IsValid) (n : Fin N) (hL : 2 ≤ p.numPaths 0 n) (hd : 0 < distToUser g x₀ 0 n) :
    ∫ ω, gainConstA p (X ω) n ∂P = nlosAndLosBasePower g p x₀ n := by
  rw [integral_gainConstA_eq_powerScale_mul hLaw hp n hL hd, nlosAndLosBasePower_def]

private theorem distToUser_pos_of_transverse {N : ℕ} (g : PassGeometry N 1) (x₀ : Fin N → ℝ)
    (n : Fin N) (hc : 0 < (g.yCoord n - g.userPos 0 1) ^ 2 + (g.height - g.userPos 0 2) ^ 2) :
    0 < distToUser g x₀ 0 n := by
  have hsq : 0 < distToUser g x₀ 0 n ^ 2 := by
    rw [distToUser_sq]; linarith [sq_nonneg (x₀ n - g.userPos 0 0)]
  exact lt_of_pow_lt_pow_left₀ 2 (distToUser_nonneg g x₀ 0 n) (by simpa using hsq)

/-- `singleUserLargeOpt g` maximizes `E[gainConstA]` over `largeRegion g n` whenever transverse
distance is positive (Eq. 15). -/
theorem integral_gainConstA_singleUserLargeOpt_ge
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
    {P₂ : Measure Ω₂} {N : ℕ} {g : PassGeometry N 1} (hg : g.IsValid) {p : ChannelParams N 1}
    (hp : p.IsValid) (x₀ : Fin N → ℝ) (n : Fin N)
    (hc : 0 < (g.yCoord n - g.userPos 0 1) ^ 2 + (g.height - g.userPos 0 2) ^ 2)
    (hL : 2 ≤ p.numPaths 0 n) {t : ℝ} (ht : t ∈ largeRegion g n)
    {X₁ : Ω₁ → PathRealization N 1 p.numPaths} {X₂ : Ω₂ → PathRealization N 1 p.numPaths}
    (hLaw₁ : RicianChannelLaw P₁ g p (Function.update x₀ n t) X₁)
    (hLaw₂ : RicianChannelLaw P₂ g p (Function.update x₀ n (singleUserLargeOpt g n)) X₂) :
    ∫ ω, gainConstA p (X₁ ω) n ∂P₁ ≤ ∫ ω, gainConstA p (X₂ ω) n ∂P₂ := by
  rw [integral_gainConstA_eq hLaw₁ hp n hL (distToUser_pos_of_transverse g _ n hc),
    integral_gainConstA_eq hLaw₂ hp n hL (distToUser_pos_of_transverse g _ n hc)]
  exact nlosAndLosBasePower_singleUserLargeOpt_ge hg hp x₀ n hc ht

private theorem channelGain_at_largePos_eq {N : ℕ} (p : ChannelParams N 1)
    (r : PathRealization N 1 p.numPaths) (x₀ : Fin N → ℝ) (n : Fin N) :
    channelGain p r x₀ 0 n (x₀ n) = p.powerScale n ^ 2 *
      ∑ i : Fin (p.numPaths 0 n), ∑ j : Fin (p.numPaths 0 n),
        ((r.pathResp 0 n i).re * (r.pathResp 0 n j).re +
          (r.pathResp 0 n i).im * (r.pathResp 0 n j).im) := by
  rw [channelGain_eq_normSq_waveguide_sum, norm_mul, mul_pow, norm_waveguideResp, sq_abs]
  congr 1
  simp_rw [show ∀ l : Fin (p.numPaths 0 n), phaseVec p r x₀ 0 n (x₀ n) l = 1 from
    fun l ↦ by rw [phaseVec_apply]; simp, mul_one, ← star_sum, norm_star]
  set S : ℂ := ∑ l : Fin (p.numPaths 0 n), r.pathResp 0 n l
  have hS : ‖S‖ ^ 2 = S.re ^ 2 + S.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hS, show S.re = ∑ l, (r.pathResp 0 n l).re by simp [S],
    show S.im = ∑ l, (r.pathResp 0 n l).im by simp [S], sq, sq,
    Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm

private theorem rician_part_mul_stats {N : ℕ} (g : PassGeometry N 1) (p : ChannelParams N 1)
    (x₀ : Fin N → ℝ) (n : Fin N) (hL : 0 < p.numPaths 0 n) (c : Fin 2) :
    let f : Fin (p.numPaths 0 n) → ricianSampleSpace p.numPaths → ℝ := fun l ω ↦
      if c = 0 then ((ricianChannelRV g p x₀ ω).pathResp 0 n l).re
      else ((ricianChannelRV g p x₀ ω).pathResp 0 n l).im
    (∀ i j, Integrable (fun ω ↦ f i ω * f j ω) (ricianMeasure g p x₀)) ∧
      (∀ i j, i ≠ j → ∫ ω, f i ω * f j ω ∂(ricianMeasure g p x₀) = 0) := by
  intro f; let μ := ricianMeasure g p x₀; let l₀ : Fin (p.numPaths 0 n) := ⟨0, hL⟩
  have hl0 : l₀.val = 0 := rfl; have hLaw := ricianChannelRV_hasLaw g p x₀
  have hl1 : ∀ l ≠ l₀, 1 ≤ l.val := fun l hl ↦ by
    have : l.val ≠ l₀.val := fun h ↦ hl (Fin.ext h); omega
  have hfl : ∀ l ≠ l₀, HasLaw (f l) (gaussianReal 0 (nlosHalfVar g p x₀ 0 n)) μ := fun l hl ↦ by
    fin_cases c <;> [exact hLaw.nlosReLaw 0 n l (hl1 l hl); exact hLaw.nlosImLaw 0 n l (hl1 l hl)]
  have hf_const : f l₀ = fun _ ↦ if c = 0 then (losPathResp g p x₀ 0 n).re else
      (losPathResp g p x₀ 0 n).im := by funext ω; fin_cases c <;> simp [f, l₀]
  have hf_int : ∀ l ≠ l₀, Integrable (f l) μ :=
    fun l hl ↦ (hfl l hl).integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hf_zero : ∀ l ≠ l₀, ∫ ω, f l ω ∂μ = 0 :=
    fun l hl ↦ by rw [(hfl l hl).integral_eq, integral_id_gaussianReal]
  have hf_indep : ∀ i j, i ≠ l₀ → j ≠ l₀ → i ≠ j → IndepFun (f i) (f j) μ := by
    intro i j hi hj hij; fin_cases c
    · rw [show f i = fun ω ↦ ω (0, ⟨0, ⟨n, i⟩⟩) from funext fun ω ↦ by simp [f, hl1 i hi],
        show f j = fun ω ↦ ω (0, ⟨0, ⟨n, j⟩⟩) from funext fun ω ↦ by simp [f, hl1 j hj]]
      exact (rician_coord_iIndepFun g p x₀).indepFun (fun h ↦ by cases h; exact hij rfl)
    · rw [show f i = fun ω ↦ ω (1, ⟨0, ⟨n, i⟩⟩) from funext fun ω ↦ by simp [f, hl1 i hi],
        show f j = fun ω ↦ ω (1, ⟨0, ⟨n, j⟩⟩) from funext fun ω ↦ by simp [f, hl1 j hj]]
      exact (rician_coord_iIndepFun g p x₀).indepFun (fun h ↦ by cases h; exact hij rfl)
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · by_cases heq : i = j
    · subst heq; by_cases hi : i = l₀
      · subst hi; rw [hf_const]; exact integrable_const _
      · rw [show (fun ω ↦ f i ω * f i ω) = fun ω ↦ f i ω ^ 2 from funext fun ω ↦ by ring]
        exact (gaussian_part_sq_stats (hfl i hi)).1
    · by_cases hi : i = l₀
      · subst hi; rw [hf_const]; exact (hf_int j (Ne.symm heq)).const_mul _
      · by_cases hj : j = l₀
        · subst hj; rw [hf_const]; exact (hf_int i hi).mul_const _
        · exact (hf_indep i j hi hj heq).integrable_mul (hf_int i hi) (hf_int j hj)
  · by_cases hi : i = l₀
    · subst hi; rw [hf_const, integral_const_mul, hf_zero j (Ne.symm hij), mul_zero]
    · by_cases hj : j = l₀
      · subst hj; rw [hf_const, integral_mul_const, hf_zero i hi, zero_mul]
      · rw [(hf_indep i j hi hj hij).integral_fun_mul_eq_mul_integral
          (hf_int i hi).aestronglyMeasurable (hf_int j hj).aestronglyMeasurable,
          hf_zero i hi, zero_mul]

/-- Integrability of `channelGain` at the large-timescale point `x₀ n` under `ricianMeasure`. -/
theorem integrable_channelGain_at_largePos_ricianMeasure {N : ℕ} (g : PassGeometry N 1)
    (p : ChannelParams N 1) (x₀ : Fin N → ℝ) (n : Fin N) (hL : 0 < p.numPaths 0 n) :
    Integrable (fun ω ↦ channelGain p (ricianChannelRV g p x₀ ω) x₀ 0 n (x₀ n))
      (ricianMeasure g p x₀) := by
  let μ := ricianMeasure g p x₀; let X := ricianChannelRV g p x₀
  have hre := rician_part_mul_stats g p x₀ n hL 0; simp only [↓reduceIte] at hre
  have him := rician_part_mul_stats g p x₀ n hL 1
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at him
  rw [show (fun ω ↦ channelGain p (X ω) x₀ 0 n (x₀ n)) = fun ω ↦ p.powerScale n ^ 2 *
      ∑ i : Fin (p.numPaths 0 n), ∑ j : Fin (p.numPaths 0 n), (((X ω).pathResp 0 n i).re *
        ((X ω).pathResp 0 n j).re + ((X ω).pathResp 0 n i).im * ((X ω).pathResp 0 n j).im) from
    funext fun ω ↦ channelGain_at_largePos_eq p (X ω) x₀ n]
  exact (MeasureTheory.integrable_finsetSum _ fun i _ ↦
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hre.1 i j).add (him.1 i j)).const_mul _

/-- At `x_n = x₀ n`, the expected instantaneous channel gain under `ricianMeasure g p x₀` equals
`nlosAndLosBasePower g p x₀ n` because distinct NLoS cross-terms have zero mean and
independence. -/
theorem integral_channelGain_at_largePos_ricianMeasure {N : ℕ} (g : PassGeometry N 1)
    {p : ChannelParams N 1} (hp : p.IsValid) (x₀ : Fin N → ℝ) (n : Fin N)
    (hL : 2 ≤ p.numPaths 0 n) (hd : 0 < distToUser g x₀ 0 n) :
    ∫ ω, channelGain p (ricianChannelRV g p x₀ ω) x₀ 0 n (x₀ n) ∂(ricianMeasure g p x₀) =
      nlosAndLosBasePower g p x₀ n := by
  let μ := ricianMeasure g p x₀; let X := ricianChannelRV g p x₀
  have hL_pos : 0 < p.numPaths 0 n := by omega
  have hre := rician_part_mul_stats g p x₀ n hL_pos 0; simp only [↓reduceIte] at hre
  have him := rician_part_mul_stats g p x₀ n hL_pos 1
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at him
  have heq : (fun ω ↦ channelGain p (X ω) x₀ 0 n (x₀ n)) = fun ω ↦ p.powerScale n ^ 2 *
      ∑ i : Fin (p.numPaths 0 n), ∑ j : Fin (p.numPaths 0 n), (((X ω).pathResp 0 n i).re *
        ((X ω).pathResp 0 n j).re + ((X ω).pathResp 0 n i).im * ((X ω).pathResp 0 n j).im) :=
    funext fun ω ↦ channelGain_at_largePos_eq p (X ω) x₀ n
  have hterm_int : ∀ i j, Integrable (fun ω ↦ ((X ω).pathResp 0 n i).re *
      ((X ω).pathResp 0 n j).re + ((X ω).pathResp 0 n i).im * ((X ω).pathResp 0 n j).im) μ :=
    fun i j ↦ (hre.1 i j).add (him.1 i j)
  have houter_int : ∀ i, Integrable (fun ω ↦ ∑ j : Fin (p.numPaths 0 n),
      (((X ω).pathResp 0 n i).re * ((X ω).pathResp 0 n j).re +
        ((X ω).pathResp 0 n i).im * ((X ω).pathResp 0 n j).im)) μ :=
    fun i ↦ MeasureTheory.integrable_finsetSum _ fun j _ ↦ hterm_int i j
  rw [heq, integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ ↦ houter_int i]
  have hinner : ∀ i : Fin (p.numPaths 0 n), (∫ ω, ∑ j : Fin (p.numPaths 0 n),
      (((X ω).pathResp 0 n i).re * ((X ω).pathResp 0 n j).re +
        ((X ω).pathResp 0 n i).im * ((X ω).pathResp 0 n j).im) ∂μ) =
      ∫ ω, ‖(X ω).pathResp 0 n i‖ ^ 2 ∂μ := fun i ↦ by
    rw [MeasureTheory.integral_finsetSum _ (fun j _ ↦ hterm_int i j), Finset.sum_eq_single i
      (fun j _ hj ↦ by rw [integral_add (hre.1 i j) (him.1 i j), hre.2 i j (Ne.symm hj),
        him.2 i j (Ne.symm hj), add_zero]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply])
  simp_rw [hinner]
  have hnorm_int : ∀ i, Integrable (fun ω ↦ ‖(X ω).pathResp 0 n i‖ ^ 2) μ := fun i ↦
    (hterm_int i i).congr (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply])
  rw [← MeasureTheory.integral_finsetSum _ (fun i _ ↦ hnorm_int i), ← integral_const_mul]
  simpa only [gainConstA_def] using
    integral_gainConstA_eq (ricianChannelRV_hasLaw g p x₀) hp n hL hd

/-! ### 3. Problem (12) and Problem (14) Formulations and Single-User Reduction -/

/-- Feasible set of large-timescale PA position vectors `x^∘` satisfying Eq. (12c). -/
def feasibleLargeX {N K : ℕ} (g : PassGeometry N K) : Set (Fin N → ℝ) :=
  {x₀ : Fin N → ℝ | ∀ n, x₀ n ∈ largeRegion g n}

theorem feasibleLargeX_def {N K : ℕ} (g : PassGeometry N K) : feasibleLargeX g =
    {x₀ : Fin N → ℝ | ∀ n, x₀ n ∈ largeRegion g n} := by rw [feasibleLargeX]

@[simp] theorem mem_feasibleLargeX_iff {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) :
    x₀ ∈ feasibleLargeX g ↔ ∀ n, x₀ n ∈ largeRegion g n := by rw [feasibleLargeX_def]; rfl

theorem feasibleLargeX_nonempty {N K : ℕ} {g : PassGeometry N K} (hg : g.IsValid) :
    (feasibleLargeX g).Nonempty := ⟨fun n ↦ g.smallLength n / 2, fun n ↦ by
  rw [PassGeometry.isValid_def] at hg; rw [mem_largeRegion_iff]
  exact ⟨le_rfl, by linarith [(hg.2.2.2.1 n).2]⟩⟩

/-- Feasible set of small-timescale PA position vectors `x` satisfying Eq. (12d). -/
def feasibleSmallX {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {x : Fin N → ℝ | ∀ n, x n ∈ smallRegion g x₀ n}

theorem feasibleSmallX_def {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) :
    feasibleSmallX g x₀ = {x : Fin N → ℝ | ∀ n, x n ∈ smallRegion g x₀ n} := by
  rw [feasibleSmallX]

@[simp] theorem mem_feasibleSmallX_iff {N K : ℕ} (g : PassGeometry N K) (x₀ x : Fin N → ℝ) :
    x ∈ feasibleSmallX g x₀ ↔ ∀ n, x n ∈ smallRegion g x₀ n := by rw [feasibleSmallX_def]; rfl

theorem self_mem_feasibleSmallX {N K : ℕ} {g : PassGeometry N K} (hg : g.IsValid)
    (x₀ : Fin N → ℝ) : x₀ ∈ feasibleSmallX g x₀ := fun n ↦ by
  rw [PassGeometry.isValid_def] at hg; rw [mem_smallRegion_iff]
  have hn := (hg.2.2.2.1 n).1; exact ⟨by linarith, by linarith⟩

theorem feasibleSmallX_nonempty {N K : ℕ} {g : PassGeometry N K} (hg : g.IsValid)
    (x₀ : Fin N → ℝ) : (feasibleSmallX g x₀).Nonempty := ⟨x₀, self_mem_feasibleSmallX hg x₀⟩

/-- Feasible set of transmit beamforming matrices `W` satisfying Eq. (12b). -/
def feasibleBeamformers {N K : ℕ} (P : ℝ) : Set (Matrix (Fin N) (Fin K) ℂ) :=
  {W : Matrix (Fin N) (Fin K) ℂ | frobeniusNormSq W ≤ P}

theorem feasibleBeamformers_def {N K : ℕ} (P : ℝ) : feasibleBeamformers (N := N) (K := K) P =
    {W : Matrix (Fin N) (Fin K) ℂ | frobeniusNormSq W ≤ P} := by rw [feasibleBeamformers]

@[simp] theorem mem_feasibleBeamformers_iff {N K : ℕ} (P : ℝ) (W : Matrix (Fin N) (Fin K) ℂ) :
    W ∈ feasibleBeamformers P ↔ frobeniusNormSq W ≤ P := by rw [feasibleBeamformers_def]; rfl

theorem zero_mem_feasibleBeamformers {N K : ℕ} {P : ℝ} (hP : 0 ≤ P) :
    (0 : Matrix (Fin N) (Fin K) ℂ) ∈ feasibleBeamformers P := by
  rw [mem_feasibleBeamformers_iff, frobeniusNormSq_def]; simpa using hP

theorem feasibleBeamformers_nonempty {N K : ℕ} {P : ℝ} (hP : 0 ≤ P) :
    (feasibleBeamformers (N := N) (K := K) P).Nonempty := ⟨0, zero_mem_feasibleBeamformers hP⟩

private theorem userChannel_norm_le {N K : ℕ} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) (k : Fin K) (n : Fin N) :
    ‖userChannel p r x₀ x k n‖ ≤
      |p.powerScale n| * ∑ l : Fin (p.numPaths k n), ‖r.pathResp k n l‖ := by
  rw [userChannel_apply, norm_mul, norm_waveguideResp]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (abs_nonneg _)
  exact Finset.sum_congr rfl fun l _ ↦ by rw [norm_mul, norm_star, norm_phaseVec_apply, mul_one]

private theorem minAchievableRate_channelMatrix_le {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ x : Fin N → ℝ) {W : Matrix (Fin N) (Fin K) ℂ}
    {P σsq : ℝ} (hW : frobeniusNormSq W ≤ P) (hP : 0 ≤ P) (hσ : 0 < σsq) :
    minAchievableRate (channelMatrix p r x₀ x) W σsq ≤ Real.logb 2 (1 + P * (∑ n : Fin N,
      (|p.powerScale n| * ∑ l : Fin (p.numPaths 0 n), ‖r.pathResp 0 n l‖) ^ 2) / σsq) := by
  refine (minAchievableRate_le (channelMatrix p r x₀ x) W σsq 0).trans ?_; rw [achievableRate_def]
  refine Real.logb_le_logb_of_le (by norm_num)
    (by linarith [sinr_nonneg (channelMatrix p r x₀ x) W hσ.le 0]) ?_
  rw [add_le_add_iff_left, sinr_def]
  have hnum1 : ‖((channelMatrix p r x₀ x)ᴴ * W) 0 0‖ ≤
      ∑ n : Fin N, ‖channelMatrix p r x₀ x n 0‖ * ‖W n 0‖ := by
    rw [Matrix.mul_apply]; refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
    rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
  have hWcol : ∑ n : Fin N, ‖W n 0‖ ^ 2 ≤ P :=
    (Finset.single_le_sum (f := fun k : Fin K ↦ ∑ n : Fin N, ‖W n k‖ ^ 2)
      (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin K))).trans
      (by rw [← frobeniusNormSq_eq_sum_col]; exact hW)
  have hH_le : (∑ n : Fin N, ‖channelMatrix p r x₀ x n 0‖ ^ 2) ≤ ∑ n : Fin N,
      (|p.powerScale n| * ∑ l : Fin (p.numPaths 0 n), ‖r.pathResp 0 n l‖) ^ 2 :=
    Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (by rw [channelMatrix_apply]; exact userChannel_norm_le p r x₀ x 0 n) 2
  have hnum_le : ‖((channelMatrix p r x₀ x)ᴴ * W) 0 0‖ ^ 2 ≤ P * ∑ n : Fin N,
      (|p.powerScale n| * ∑ l : Fin (p.numPaths 0 n), ‖r.pathResp 0 n l‖) ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hnum1 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans ?_); rw [mul_comm P]
    exact mul_le_mul hH_le hWcol (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  exact div_le_div₀ (by positivity) hnum_le hσ
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Inner instantaneous max-min achievable rate `max_{x ∈ X, ‖W‖_F² ≤ P} min_k R_k` (Eq. 12a). -/
def instantMaxMinRate {N K : ℕ} [NeZero K] (p : ChannelParams N K) (g : PassGeometry N K)
    (x₀ : Fin N → ℝ) (r : PathRealization N K p.numPaths) (P σsq : ℝ) : ℝ :=
  ⨆ x : feasibleSmallX g x₀, ⨆ W : feasibleBeamformers P,
    minAchievableRate (channelMatrix p r x₀ x.1) W.1 σsq

theorem instantMaxMinRate_def {N K : ℕ} [NeZero K] (p : ChannelParams N K) (g : PassGeometry N K)
    (x₀ : Fin N → ℝ) (r : PathRealization N K p.numPaths) (P σsq : ℝ) : instantMaxMinRate p g
      x₀ r P σsq = ⨆ x : feasibleSmallX g x₀, ⨆ W : feasibleBeamformers P,
        minAchievableRate (channelMatrix p r x₀ x.1) W.1 σsq := by rw [instantMaxMinRate]

/-- Instantaneous single-user maximum channel gain `max_{x ∈ X} ‖h(x)‖₂²` in Problem (14). -/
def instantSingleUserMaxGain {N : ℕ} (p : ChannelParams N 1) (g : PassGeometry N 1)
    (x₀ : Fin N → ℝ) (r : PathRealization N 1 p.numPaths) : ℝ :=
  ⨆ x : feasibleSmallX g x₀, ∑ n : Fin N, ‖channelMatrix p r x₀ x.1 n 0‖ ^ 2

theorem instantSingleUserMaxGain_def {N : ℕ} (p : ChannelParams N 1) (g : PassGeometry N 1)
    (x₀ : Fin N → ℝ) (r : PathRealization N 1 p.numPaths) : instantSingleUserMaxGain p g x₀ r =
      ⨆ x : feasibleSmallX g x₀, ∑ n : Fin N, ‖channelMatrix p r x₀ x.1 n 0‖ ^ 2 := by
  rw [instantSingleUserMaxGain]

theorem bddAbove_instantMaxMinRate_inner {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (x₀ x : Fin N → ℝ) (r : PathRealization N K p.numPaths) {P σsq : ℝ} (hP : 0 ≤ P)
    (hσ : 0 < σsq) : BddAbove (Set.range fun W : feasibleBeamformers P ↦
      minAchievableRate (channelMatrix p r x₀ x) W.1 σsq) :=
  ⟨_, by rintro _ ⟨W, rfl⟩; exact minAchievableRate_channelMatrix_le p r x₀ x W.2 hP hσ⟩

theorem bddAbove_instantMaxMinRate {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (g : PassGeometry N K) (x₀ : Fin N → ℝ) (r : PathRealization N K p.numPaths) {P σsq : ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σsq) : BddAbove (Set.range fun x : feasibleSmallX g x₀ ↦
      ⨆ W : feasibleBeamformers P, minAchievableRate (channelMatrix p r x₀ x.1) W.1 σsq) := by
  have : Nonempty (feasibleBeamformers (N := N) (K := K) P) :=
    (feasibleBeamformers_nonempty hP).to_subtype
  exact ⟨_, by rintro _ ⟨x, rfl⟩; exact ciSup_le fun W ↦
    minAchievableRate_channelMatrix_le p r x₀ x.1 W.2 hP hσ⟩

theorem bddAbove_instantSingleUserMaxGain {N : ℕ} (p : ChannelParams N 1) (g : PassGeometry N 1)
    (x₀ : Fin N → ℝ) (r : PathRealization N 1 p.numPaths) : BddAbove (Set.range fun
      x : feasibleSmallX g x₀ ↦ ∑ n : Fin N, ‖channelMatrix p r x₀ x.1 n 0‖ ^ 2) :=
  ⟨∑ n : Fin N, (|p.powerScale n| * ∑ l : Fin (p.numPaths 0 n), ‖r.pathResp 0 n l‖) ^ 2, by
    rintro _ ⟨x, rfl⟩; exact Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (by rw [channelMatrix_apply]; exact userChannel_norm_le p r x₀ x.1 0 n) 2⟩

theorem le_instantSingleUserMaxGain {N : ℕ} (p : ChannelParams N 1) (g : PassGeometry N 1)
    (x₀ : Fin N → ℝ) (r : PathRealization N 1 p.numPaths) {x : Fin N → ℝ}
    (hx : x ∈ feasibleSmallX g x₀) : (∑ n : Fin N, ‖channelMatrix p r x₀ x n 0‖ ^ 2) ≤
      instantSingleUserMaxGain p g x₀ r := by
  rw [instantSingleUserMaxGain_def]
  exact le_ciSup (bddAbove_instantSingleUserMaxGain p g x₀ r) ⟨x, hx⟩

theorem instantSingleUserMaxGain_nonneg {N : ℕ} (p : ChannelParams N 1) (g : PassGeometry N 1)
    (hg : g.IsValid) (x₀ : Fin N → ℝ) (r : PathRealization N 1 p.numPaths) :
    0 ≤ instantSingleUserMaxGain p g x₀ r := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans
  (le_instantSingleUserMaxGain p g x₀ r (self_mem_feasibleSmallX hg x₀))

theorem instantMaxMinRate_nonneg {N K : ℕ} [NeZero K] (p : ChannelParams N K)
    (g : PassGeometry N K) (hg : g.IsValid) (x₀ : Fin N → ℝ) (r : PathRealization N K p.numPaths)
    {P σsq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq) : 0 ≤ instantMaxMinRate p g x₀ r P σsq := by
  rw [instantMaxMinRate_def]; exact (le_minAchievableRate_iff.mpr fun k ↦
    achievableRate_nonneg _ 0 hσ.le k).trans ((le_ciSup (bddAbove_instantMaxMinRate_inner p x₀ x₀
      r hP hσ) ⟨0, zero_mem_feasibleBeamformers hP⟩).trans (le_ciSup
        (bddAbove_instantMaxMinRate p g x₀ r hP hσ) ⟨x₀, self_mem_feasibleSmallX hg x₀⟩))

private theorem minAchievableRate_finOne_eq {N : ℕ} (H W : Matrix (Fin N) (Fin 1) ℂ) (σsq : ℝ) :
    minAchievableRate H W σsq = achievableRate H W σsq 0 := by
  rw [minAchievableRate_def]; exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
    (Finset.le_inf' _ _ fun k _ ↦ by fin_cases k; rfl)

private theorem achievableRate_singleUserMRT_eq_logb {N : ℕ} (H : Matrix (Fin N) (Fin 1) ℂ)
    {P σsq : ℝ} (hP : 0 ≤ P) : achievableRate H (singleUserMRT P (fun n ↦ H n 0)) σsq 0 =
      Real.logb 2 (1 + P * (∑ n : Fin N, ‖H n 0‖ ^ 2) / σsq) := by
  by_cases hH : (fun n ↦ H n 0) = 0
  · have hmul0 : (Hᴴ * singleUserMRT P (fun n ↦ H n 0)) 0 0 = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun n _ ↦ by
        simp [Matrix.conjTranspose_apply, congrFun hH n]
    rw [achievableRate_def, sinr_singleUser_eq_norm_sq_div, hmul0]; simp [congrFun hH]
  · exact achievableRate_singleUserMRT_eq H hP hH

/-- Single-user (`K = 1`) reduction of the inner `⨆` in Problem (12) to Problem (14) via MRT
optimality (`achievableRate_le_achievableRate_singleUserMRT`). -/
theorem instantMaxMinRate_singleUser_eq {N : ℕ} (p : ChannelParams N 1) (g : PassGeometry N 1)
    (hg : g.IsValid) (x₀ : Fin N → ℝ) (r : PathRealization N 1 p.numPaths)
    {P σsq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq) :
    instantMaxMinRate p g x₀ r P σsq =
      Real.logb 2 (1 + P * instantSingleUserMaxGain p g x₀ r / σsq) := by
  have : Nonempty (feasibleSmallX g x₀) := (feasibleSmallX_nonempty hg x₀).to_subtype
  have : Nonempty (feasibleBeamformers (N := N) (K := 1) P) :=
    (feasibleBeamformers_nonempty hP).to_subtype
  refine le_antisymm ?_ ?_
  · rw [instantMaxMinRate_def]; refine ciSup_le fun x ↦ ciSup_le fun W ↦ ?_
    rw [minAchievableRate_finOne_eq]
    have hmrt := (achievableRate_le_achievableRate_singleUserMRT (channelMatrix p r x₀ x.1) W.1
      hP hσ W.2).trans_eq (achievableRate_singleUserMRT_eq_logb _ hP)
    exact hmrt.trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) (add_le_add_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_instantSingleUserMaxGain p g x₀ r x.2) hP) hσ.le) 1))
  · rcases eq_or_lt_of_le hP with rfl | hP_pos
    · simpa using instantMaxMinRate_nonneg p g hg x₀ r le_rfl hσ
    · set M := instantMaxMinRate p g x₀ r P σsq
      have hG_le : instantSingleUserMaxGain p g x₀ r ≤ ((2 : ℝ) ^ M - 1) * σsq / P := by
        rw [instantSingleUserMaxGain_def]; refine ciSup_le fun x ↦ ?_
        have hx_rate : Real.logb 2 (1 + P * (∑ n : Fin N,
            ‖channelMatrix p r x₀ x.1 n 0‖ ^ 2) / σsq) ≤ M := by
          rw [← achievableRate_singleUserMRT_eq_logb _ hP, ← minAchievableRate_finOne_eq]
          exact (le_ciSup (bddAbove_instantMaxMinRate_inner p x₀ x.1 r hP hσ)
            ⟨singleUserMRT P (fun n ↦ channelMatrix p r x₀ x.1 n 0),
              frobeniusNormSq_singleUserMRT_le hP _⟩).trans
            (le_ciSup (bddAbove_instantMaxMinRate p g x₀ r hP hσ) x)
        have hrpow := (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp hx_rate
        exact (le_div_iff₀ hP_pos).mpr (by rw [mul_comm]; exact (div_le_iff₀ hσ).mp (by linarith))
      have hposG : 0 < 1 + P * instantSingleUserMaxGain p g x₀ r / σsq := by
        have := instantSingleUserMaxGain_nonneg p g hg x₀ r; positivity
      refine (Real.logb_le_iff_le_rpow (by norm_num) hposG).mpr ?_
      have hmul : P * instantSingleUserMaxGain p g x₀ r ≤ ((2 : ℝ) ^ M - 1) * σsq := by
        rw [mul_comm]; exact (le_div_iff₀ hP_pos).mp hG_le
      linarith [(div_le_iff₀ hσ).mpr hmul]

/-- Ergodic max-min achievable rate objective `E[max_{x, W} min_k R_k]` in Problem (12a). -/
def ergodicMaxMinRate {Ω : Type*} [MeasurableSpace Ω] (P_meas : Measure Ω)
    {N K : ℕ} [NeZero K] (p : ChannelParams N K) (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (X : Ω → PathRealization N K p.numPaths) (P σsq : ℝ) : ℝ :=
  ∫ ω, instantMaxMinRate p g x₀ (X ω) P σsq ∂P_meas

theorem ergodicMaxMinRate_def {Ω : Type*} [MeasurableSpace Ω] (P_meas : Measure Ω) {N K : ℕ}
    [NeZero K] (p : ChannelParams N K) (g : PassGeometry N K) (x₀ : Fin N → ℝ)
    (X : Ω → PathRealization N K p.numPaths) (P σsq : ℝ) : ergodicMaxMinRate P_meas p g x₀ X P
      σsq = ∫ ω, instantMaxMinRate p g x₀ (X ω) P σsq ∂P_meas := by rw [ergodicMaxMinRate]

/-- Ergodic single-user maximum channel gain objective `E[max_x ‖h(x)‖₂²]` in Problem (14). -/
def ergodicSingleUserMaxGain {Ω : Type*} [MeasurableSpace Ω] (P_meas : Measure Ω)
    {N : ℕ} (p : ChannelParams N 1) (g : PassGeometry N 1) (x₀ : Fin N → ℝ)
    (X : Ω → PathRealization N 1 p.numPaths) : ℝ :=
  ∫ ω, instantSingleUserMaxGain p g x₀ (X ω) ∂P_meas

theorem ergodicSingleUserMaxGain_def {Ω : Type*} [MeasurableSpace Ω] (P_meas : Measure Ω) {N : ℕ}
    (p : ChannelParams N 1) (g : PassGeometry N 1) (x₀ : Fin N → ℝ)
    (X : Ω → PathRealization N 1 p.numPaths) : ergodicSingleUserMaxGain P_meas p g x₀ X =
      ∫ ω, instantSingleUserMaxGain p g x₀ (X ω) ∂P_meas := by rw [ergodicSingleUserMaxGain]

/-- Optimal ergodic max-min rate of Problem (12) (`max1`) over `x^∘ ∈ feasibleLargeX g`. -/
def problem12Opt {N K : ℕ} [NeZero K] (p : ChannelParams N K) (g : PassGeometry N K)
    (P σsq : ℝ) : ℝ := ⨆ x₀ : feasibleLargeX g,
  ergodicMaxMinRate (ricianMeasure g p x₀.1) p g x₀.1 (ricianChannelRV g p x₀.1) P σsq

theorem problem12Opt_def {N K : ℕ} [NeZero K] (p : ChannelParams N K) (g : PassGeometry N K)
    (P σsq : ℝ) : problem12Opt p g P σsq = ⨆ x₀ : feasibleLargeX g, ergodicMaxMinRate
      (ricianMeasure g p x₀.1) p g x₀.1 (ricianChannelRV g p x₀.1) P σsq := by rw [problem12Opt]

/-- Optimal ergodic single-user channel gain of Problem (14) (`max2`). -/
def problem14Opt {N : ℕ} (p : ChannelParams N 1) (g : PassGeometry N 1) : ℝ :=
  ⨆ x₀ : feasibleLargeX g,
    ergodicSingleUserMaxGain (ricianMeasure g p x₀.1) p g x₀.1 (ricianChannelRV g p x₀.1)

theorem problem14Opt_def {N : ℕ} (p : ChannelParams N 1) (g : PassGeometry N 1) :
    problem14Opt p g = ⨆ x₀ : feasibleLargeX g, ergodicSingleUserMaxGain
      (ricianMeasure g p x₀.1) p g x₀.1 (ricianChannelRV g p x₀.1) := by rw [problem14Opt]

/-- Pointwise single-user reduction inside the outer expectation of Problem (12) (Eqs. 12, 14). -/
theorem ergodicMaxMinRate_singleUser_eq {Ω : Type*} [MeasurableSpace Ω] (P_meas : Measure Ω)
    {N : ℕ} (p : ChannelParams N 1) (g : PassGeometry N 1) (hg : g.IsValid) (x₀ : Fin N → ℝ)
    (X : Ω → PathRealization N 1 p.numPaths) {P σsq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq) :
    ergodicMaxMinRate P_meas p g x₀ X P σsq =
      ∫ ω, Real.logb 2 (1 + P * instantSingleUserMaxGain p g x₀ (X ω) / σsq) ∂P_meas := by
  rw [ergodicMaxMinRate_def]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    instantMaxMinRate_singleUser_eq p g hg x₀ (X ω) hP hσ)

private theorem measurable_rician_gain_at {N : ℕ} (g : PassGeometry N 1)
    (p : ChannelParams N 1) (x₀ x : Fin N → ℝ) :
    Measurable (fun ω : ricianSampleSpace p.numPaths ↦
      ∑ n : Fin N, ‖channelMatrix p (ricianChannelRV g p x₀ ω) x₀ x n 0‖ ^ 2) := by
  refine Finset.measurable_sum Finset.univ fun n _ ↦ ?_
  have hpr : ∀ l : Fin (p.numPaths 0 n), Measurable (fun ω : ricianSampleSpace p.numPaths ↦
      (ricianChannelRV g p x₀ ω).pathResp 0 n l) := fun l ↦ by
    by_cases hl : l.val = 0
    · have hl' : l = ⟨0, lt_of_le_of_lt (Nat.zero_le _) l.isLt⟩ := Fin.ext hl
      simp_rw [hl', ricianChannelRV_pathResp_zero g p x₀ _ 0 n _]
      exact measurable_const
    · have hl1 : 1 ≤ l.val := Nat.one_le_iff_ne_zero.mpr hl
      simp_rw [ricianChannelRV_pathResp_nlos g p x₀ _ 0 n hl1]
      rw [show (fun ω : ricianSampleSpace p.numPaths ↦
          (⟨ω (0, ⟨0, ⟨n, l⟩⟩), ω (1, ⟨0, ⟨n, l⟩⟩)⟩ : ℂ)) =
          fun ω ↦ (ω (0, ⟨0, ⟨n, l⟩⟩) : ℂ) + Complex.I * (ω (1, ⟨0, ⟨n, l⟩⟩) : ℂ) from
        funext fun ω ↦ Complex.ext (by simp) (by simp)]
      exact (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)).add
        ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)).const_mul Complex.I)
  have haod : ∀ l : Fin (p.numPaths 0 n), Measurable (fun ω : ricianSampleSpace p.numPaths ↦
      (ricianChannelRV g p x₀ ω).aod 0 n l) := fun l ↦ by
    by_cases hl : l.val = 0
    · have hl' : l = ⟨0, lt_of_le_of_lt (Nat.zero_le _) l.isLt⟩ := Fin.ext hl
      simp_rw [hl', ricianChannelRV_aod_zero g p x₀ _ 0 n _]
      exact measurable_const
    · have hl1 : 1 ≤ l.val := Nat.one_le_iff_ne_zero.mpr hl
      simp_rw [ricianChannelRV_aod_nlos g p x₀ _ 0 n hl1]
      exact ((measurable_pi_apply _).max measurable_const).min measurable_const
  simp_rw [channelMatrix_apply, userChannel_apply]
  refine ((Finset.measurable_sum Finset.univ fun l _ ↦ ?_).const_mul _).norm.pow_const 2
  have hstar : Measurable (fun ω : ricianSampleSpace p.numPaths ↦
      star ((ricianChannelRV g p x₀ ω).pathResp 0 n l)) :=
    continuous_star.measurable.comp (hpr l)
  have hph : Measurable (fun ω : ricianSampleSpace p.numPaths ↦
      phaseVec p (ricianChannelRV g p x₀ ω) x₀ 0 n (x n) l) := by
    simp_rw [phaseVec_apply]
    refine Complex.continuous_exp.measurable.comp ?_
    refine (Complex.continuous_ofReal.measurable.comp ?_).const_mul Complex.I
    exact (Real.continuous_cos.measurable.comp (haod l)).const_mul _
  exact hstar.mul hph

private theorem continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_singleUser_gain {N : ℕ} (p : ChannelParams N 1)
    (r : PathRealization N 1 p.numPaths) (x₀ : Fin N → ℝ) :
    Continuous (fun x : Fin N → ℝ ↦ ∑ n : Fin N, ‖channelMatrix p r x₀ x n 0‖ ^ 2) := by
  refine continuous_finset_sum' Finset.univ (fun n x ↦ ‖channelMatrix p r x₀ x n 0‖ ^ 2)
    fun n _ ↦ ?_
  simp_rw [channelMatrix_apply, userChannel_apply]
  have hwg : Continuous (fun x : Fin N → ℝ ↦ waveguideResp p n (x n)) := by
    simp_rw [waveguideResp_def]
    refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply n)))))
  refine (hwg.mul (continuous_finset_sum' Finset.univ
    (fun l x ↦ star (r.pathResp 0 n l) * phaseVec p r x₀ 0 n (x n) l) fun l _ ↦ ?_)).norm.pow 2
  refine continuous_const.mul ?_
  simp_rw [phaseVec_apply]
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_const.mul ((continuous_apply n).sub continuous_const)).mul continuous_const)))

/-- Measurability of `instantSingleUserMaxGain p g x₀ (ricianChannelRV g p x₀ ω)`. -/
theorem measurable_instantSingleUserMaxGain {N : ℕ} (p : ChannelParams N 1)
    (g : PassGeometry N 1) (hg : g.IsValid) (x₀ : Fin N → ℝ) :
    Measurable (fun ω : ricianSampleSpace p.numPaths ↦
      instantSingleUserMaxGain p g x₀ (ricianChannelRV g p x₀ ω)) := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (feasibleSmallX g x₀)
  have : Nonempty (feasibleSmallX g x₀) := (feasibleSmallX_nonempty hg x₀).to_subtype
  have : Countable D := hD_cnt.to_subtype
  have : Nonempty D := hD_dense.nonempty.to_subtype
  let f : ricianSampleSpace p.numPaths → (Fin N → ℝ) → ℝ :=
    fun ω x ↦ ∑ n : Fin N, ‖channelMatrix p (ricianChannelRV g p x₀ ω) x₀ x n 0‖ ^ 2
  have heq : (fun ω ↦ instantSingleUserMaxGain p g x₀ (ricianChannelRV g p x₀ ω)) =
      fun ω ↦ ⨆ d : D, f ω d.1.1 := by
    funext ω; rw [instantSingleUserMaxGain_def]
    have hbdd_D : BddAbove (Set.range fun d : D ↦ f ω d.1.1) := by
      obtain ⟨M, hM⟩ := bddAbove_instantSingleUserMaxGain p g x₀ (ricianChannelRV g p x₀ ω)
      exact ⟨M, by rintro _ ⟨d, rfl⟩; exact hM ⟨d.1, rfl⟩⟩
    refine le_antisymm (ciSup_le fun x ↦ ?_) (ciSup_le fun d ↦
      le_ciSup (bddAbove_instantSingleUserMaxGain p g x₀ (ricianChannelRV g p x₀ ω)) d.1)
    have hcl : x ∈ closure D := by rw [hD_dense.closure_eq]; exact Set.mem_univ x
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hcl
    have hlim : Filter.Tendsto (fun m ↦ f ω (u m).1) Filter.atTop (nhds (f ω x.1)) :=
      (continuous_singleUser_gain p (ricianChannelRV g p x₀ ω) x₀).continuousAt.tendsto.comp
        ((continuous_subtype_val.tendsto x).comp hu_lim)
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun m ↦ le_ciSup hbdd_D ⟨u m, hu_mem m⟩)
  rw [heq]; exact Measurable.iSup fun d ↦ measurable_rician_gain_at g p x₀ d.1.1

private theorem pathResp_normSq_integrable_all {N : ℕ} (g : PassGeometry N 1)
    (p : ChannelParams N 1) (x₀ : Fin N → ℝ) (n : Fin N) (l : Fin (p.numPaths 0 n)) :
    Integrable (fun ω ↦ ‖(ricianChannelRV g p x₀ ω).pathResp 0 n l‖ ^ 2)
      (ricianMeasure g p x₀) := by
  by_cases hl : l.val = 0
  · have hl' : l = ⟨0, lt_of_le_of_lt (Nat.zero_le _) l.isLt⟩ := Fin.ext hl
    simp_rw [hl', ricianChannelRV_pathResp_zero]; exact integrable_const _
  · exact integrable_nlos_pathResp_normSq (ricianChannelRV_hasLaw g p x₀) 0 n l (by omega)

/-- Integrability of `instantSingleUserMaxGain` under `ricianMeasure g p x₀`. -/
theorem integrable_instantSingleUserMaxGain {N : ℕ} (p : ChannelParams N 1)
    (g : PassGeometry N 1) (hg : g.IsValid) (x₀ : Fin N → ℝ) :
    Integrable (fun ω ↦ instantSingleUserMaxGain p g x₀ (ricianChannelRV g p x₀ ω))
      (ricianMeasure g p x₀) := by
  let X := ricianChannelRV g p x₀
  let dom : ricianSampleSpace p.numPaths → ℝ := fun ω ↦ ∑ n : Fin N, p.powerScale n ^ 2 *
    (p.numPaths 0 n : ℝ) * ∑ l : Fin (p.numPaths 0 n), ‖(X ω).pathResp 0 n l‖ ^ 2
  have hdom_int : Integrable dom (ricianMeasure g p x₀) :=
    MeasureTheory.integrable_finsetSum _ fun n _ ↦
      (MeasureTheory.integrable_finsetSum _ fun l _ ↦
        pathResp_normSq_integrable_all g p x₀ n l).const_mul _
  refine hdom_int.mono' (measurable_instantSingleUserMaxGain p g hg x₀).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (instantSingleUserMaxGain_nonneg p g hg x₀ (X ω)),
    instantSingleUserMaxGain_def]
  have : Nonempty (feasibleSmallX g x₀) := (feasibleSmallX_nonempty hg x₀).to_subtype
  refine ciSup_le fun x ↦ Finset.sum_le_sum fun n _ ↦ ?_
  have hnorm : ‖channelMatrix p (X ω) x₀ x.1 n 0‖ ≤
      |p.powerScale n| * ∑ l : Fin (p.numPaths 0 n), ‖(X ω).pathResp 0 n l‖ := by
    rw [channelMatrix_apply]; exact userChannel_norm_le p (X ω) x₀ x.1 0 n
  have hle := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  refine hle.trans ?_
  rw [mul_pow, sq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (p.numPaths 0 n)))
    (fun _ ↦ (1 : ℝ)) (fun l ↦ ‖(X ω).pathResp 0 n l‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hcs
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)

/-- Integrability of `Real.logb 2 (1 + P * instantSingleUserMaxGain / σsq)` under `ricianMeasure`.
-/
theorem integrable_logb_instantSingleUserMaxGain {N : ℕ} (p : ChannelParams N 1)
    (g : PassGeometry N 1) (hg : g.IsValid) (x₀ : Fin N → ℝ) {P σsq : ℝ} (hP : 0 ≤ P)
    (hσ : 0 < σsq) :
    Integrable (fun ω ↦ Real.logb 2
      (1 + P * instantSingleUserMaxGain p g x₀ (ricianChannelRV g p x₀ ω) / σsq))
      (ricianMeasure g p x₀) := by
  let M : ricianSampleSpace p.numPaths → ℝ :=
    fun ω ↦ instantSingleUserMaxGain p g x₀ (ricianChannelRV g p x₀ ω)
  have hmeas : Measurable (fun ω ↦ Real.logb 2 (1 + P * M ω / σsq)) := by
    simp only [Real.logb]
    exact (Real.measurable_log.comp
      (((measurable_instantSingleUserMaxGain p g hg x₀).const_mul P).div_const σsq |>.const_add 1)
      ).div_const _
  refine ((integrable_instantSingleUserMaxGain p g hg x₀).const_mul
    (P / (σsq * Real.log 2))).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hM : 0 ≤ M ω := instantSingleUserMaxGain_nonneg p g hg x₀ _
  have hlog_nn : 0 ≤ Real.logb 2 (1 + P * M ω / σsq) :=
    Real.logb_nonneg one_lt_two (by linarith [show 0 ≤ P * M ω / σsq by positivity])
  rw [Real.norm_of_nonneg hlog_nn, Real.logb]
  have hle : Real.log (1 + P * M ω / σsq) ≤ P * M ω / σsq := by
    simpa [add_sub_cancel_left] using
      Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + P * M ω / σsq)
  have hdiv := div_le_div_of_nonneg_right hle (Real.log_pos one_lt_two).le
  have heq : P * M ω / σsq / Real.log 2 = P / (σsq * Real.log 2) * M ω := by ring
  linarith

private theorem integral_sum_pathResp_normSq_le {N : ℕ} (g : PassGeometry N 1)
    {p : ChannelParams N 1} (hp : p.IsValid) (x₀ : Fin N → ℝ) (n : Fin N)
    (hd : 0 < distToUser g x₀ 0 n) :
    ∫ ω, ∑ l : Fin (p.numPaths 0 n), ‖(ricianChannelRV g p x₀ ω).pathResp 0 n l‖ ^ 2
      ∂(ricianMeasure g p x₀) ≤ p.refGain * distToUser g x₀ 0 n ^ (-p.pathLossExp) := by
  have hp' := hp; rw [ChannelParams.isValid_def] at hp'
  have hL1 := hp'.2.2.2.2.2.2 0 n
  rcases eq_or_lt_of_le hL1 with h1 | h2
  · have heq : (fun ω ↦ ∑ l : Fin (p.numPaths 0 n),
        ‖(ricianChannelRV g p x₀ ω).pathResp 0 n l‖ ^ 2) =
        fun _ ↦ ‖losPathResp g p x₀ 0 n‖ ^ 2 := funext fun ω ↦ by
      have hsub : ∀ l : Fin (p.numPaths 0 n), l = ⟨0, hL1⟩ := fun l ↦ by ext; omega
      rw [Finset.sum_eq_single ⟨0, hL1⟩ (fun l _ hl ↦ absurd (hsub l) hl)
        (fun hm ↦ absurd (Finset.mem_univ _) hm), ricianChannelRV_pathResp_zero]
    rw [heq, integral_const, Measure.real_def]; simp only [measure_univ, ENNReal.toReal_one,
      one_smul, norm_losPathResp_sq g hp x₀ 0 n]
    have hk : p.ricianFactor 0 n / (p.ricianFactor 0 n + 1) ≤ 1 :=
      (div_le_one (by linarith [hp'.2.2.2.2.2.1 0 n])).mpr (by linarith)
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (mul_nonneg hp'.2.2.1.le (Real.rpow_nonneg
      (distToUser_nonneg g x₀ 0 n) _)) hk
  · exact le_of_eq (integral_sum_pathResp_normSq (ricianChannelRV_hasLaw g p x₀) hp 0 n h2 hd)

/-- `problem14Opt p g` is bounded above uniformly when all PA-to-user transverse distances are
strictly positive. -/
theorem bddAbove_problem14Opt {N : ℕ} {g : PassGeometry N 1} (hg : g.IsValid)
    {p : ChannelParams N 1} (hp : p.IsValid)
    (hc : ∀ n, 0 < (g.yCoord n - g.userPos 0 1) ^ 2 + (g.height - g.userPos 0 2) ^ 2) :
    BddAbove (Set.range fun x₀ : feasibleLargeX g ↦
      ergodicSingleUserMaxGain (ricianMeasure g p x₀.1) p g x₀.1 (ricianChannelRV g p x₀.1)) := by
  have hp' := hp; rw [ChannelParams.isValid_def] at hp'
  let dMin : Fin N → ℝ := fun n ↦
    Real.sqrt ((g.yCoord n - g.userPos 0 1) ^ 2 + (g.height - g.userPos 0 2) ^ 2)
  refine ⟨∑ n : Fin N, p.powerScale n ^ 2 * (p.numPaths 0 n : ℝ) *
      (p.refGain * dMin n ^ (-p.pathLossExp)), ?_⟩
  rintro _ ⟨x₀, rfl⟩
  dsimp only; rw [ergodicSingleUserMaxGain_def]
  let X := ricianChannelRV g p x₀.1
  let dom : ricianSampleSpace p.numPaths → ℝ := fun ω ↦ ∑ n : Fin N, p.powerScale n ^ 2 *
    (p.numPaths 0 n : ℝ) * ∑ l : Fin (p.numPaths 0 n), ‖(X ω).pathResp 0 n l‖ ^ 2
  have hdom_int : Integrable dom (ricianMeasure g p x₀.1) :=
    MeasureTheory.integrable_finsetSum _ fun n _ ↦ (MeasureTheory.integrable_finsetSum _ fun l _ ↦
      pathResp_normSq_integrable_all g p x₀.1 n l).const_mul _
  have hle_dom : ∀ ω, instantSingleUserMaxGain p g x₀.1 (X ω) ≤ dom ω := fun ω ↦ by
    rw [instantSingleUserMaxGain_def]
    have : Nonempty (feasibleSmallX g x₀.1) := (feasibleSmallX_nonempty hg x₀.1).to_subtype
    refine ciSup_le fun x ↦ Finset.sum_le_sum fun n _ ↦ ?_
    have hnorm : ‖channelMatrix p (X ω) x₀.1 x.1 n 0‖ ≤
        |p.powerScale n| * ∑ l : Fin (p.numPaths 0 n), ‖(X ω).pathResp 0 n l‖ := by
      rw [channelMatrix_apply]; exact userChannel_norm_le p (X ω) x₀.1 x.1 0 n
    have hle := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    refine hle.trans ?_
    rw [mul_pow, sq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (p.numPaths 0 n)))
        (fun _ ↦ (1 : ℝ)) (fun l ↦ ‖(X ω).pathResp 0 n l‖)) (sq_nonneg _)
  have hint_mono := integral_mono (integrable_instantSingleUserMaxGain p g hg x₀.1) hdom_int hle_dom
  refine hint_mono.trans ?_
  rw [MeasureTheory.integral_finsetSum _ fun n _ ↦ (MeasureTheory.integrable_finsetSum _ fun l _ ↦
    pathResp_normSq_integrable_all g p x₀.1 n l).const_mul _]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have hd_le : dMin n ≤ distToUser g x₀.1 0 n := by
    refine Real.sqrt_le_iff.mpr ⟨distToUser_nonneg g x₀.1 0 n, ?_⟩
    rw [distToUser_sq]; linarith [sq_nonneg (x₀.1 n - g.userPos 0 0)]
  have hdMin_pos : 0 < dMin n := Real.sqrt_pos.mpr (hc n)
  exact (integral_sum_pathResp_normSq_le g hp x₀.1 n (hdMin_pos.trans_le hd_le)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hdMin_pos hd_le
      (by linarith [hp'.2.2.2.1])) hp'.2.2.1.le)

/-- `problem12Opt p g P σsq` is bounded above uniformly in the single-user case (`K = 1`) when
all PA-to-user transverse distances are strictly positive. -/
theorem bddAbove_problem12Opt_singleUser {N : ℕ} {g : PassGeometry N 1} (hg : g.IsValid)
    {p : ChannelParams N 1} (hp : p.IsValid)
    (hc : ∀ n, 0 < (g.yCoord n - g.userPos 0 1) ^ 2 + (g.height - g.userPos 0 2) ^ 2)
    {P σsq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq) :
    BddAbove (Set.range fun x₀ : feasibleLargeX g ↦
      ergodicMaxMinRate (ricianMeasure g p x₀.1) p g x₀.1 (ricianChannelRV g p x₀.1) P σsq) := by
  obtain ⟨U, hU⟩ := bddAbove_problem14Opt hg hp hc
  refine ⟨P / (σsq * Real.log 2) * U, ?_⟩
  rintro _ ⟨x₀, rfl⟩
  dsimp only; rw [ergodicMaxMinRate_singleUser_eq _ p g hg x₀.1 _ hP hσ]
  have hle : ∀ ω, Real.logb 2 (1 + P * instantSingleUserMaxGain p g x₀.1
      (ricianChannelRV g p x₀.1 ω) / σsq) ≤
      P / (σsq * Real.log 2) * instantSingleUserMaxGain p g x₀.1 (ricianChannelRV g p x₀.1 ω) :=
    fun ω ↦ by
      have hM := instantSingleUserMaxGain_nonneg p g hg x₀.1 (ricianChannelRV g p x₀.1 ω)
      rw [Real.logb]
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + P *
        instantSingleUserMaxGain p g x₀.1 (ricianChannelRV g p x₀.1 ω) / σsq)
      rw [add_sub_cancel_left] at h1
      have h2 := div_le_div_of_nonneg_right h1 (Real.log_pos one_lt_two).le
      linarith [show P * instantSingleUserMaxGain p g x₀.1 (ricianChannelRV g p x₀.1 ω) / σsq /
        Real.log 2 = P / (σsq * Real.log 2) * instantSingleUserMaxGain p g x₀.1
        (ricianChannelRV g p x₀.1 ω) by ring]
  have hint := integral_mono (integrable_logb_instantSingleUserMaxGain p g hg x₀.1 hP hσ)
    ((integrable_instantSingleUserMaxGain p g hg x₀.1).const_mul _) hle
  rw [integral_const_mul] at hint
  have hU_x := hU ⟨x₀, rfl⟩
  dsimp only at hU_x
  rw [ergodicSingleUserMaxGain_def] at hU_x
  exact hint.trans (mul_le_mul_of_nonneg_left hU_x (by positivity))

/-- Exact evaluation of `ergodicSingleUserMaxGain` in the one-path regime (`∀ n, L_n = 1`). -/
theorem ergodicSingleUserMaxGain_of_onePath {N : ℕ} {g : PassGeometry N 1} (hg : g.IsValid)
    {p : ChannelParams N 1} (hp : p.IsValid) (x₀ : Fin N → ℝ) (hL : ∀ n, p.numPaths 0 n = 1) :
    ergodicSingleUserMaxGain (ricianMeasure g p x₀) p g x₀ (ricianChannelRV g p x₀) =
      ∑ n : Fin N, p.powerScale n ^ 2 * (p.refGain * distToUser g x₀ 0 n ^ (-p.pathLossExp) *
        p.ricianFactor 0 n / (p.ricianFactor 0 n + 1)) := by
  have heq : (fun ω ↦ instantSingleUserMaxGain p g x₀ (ricianChannelRV g p x₀ ω)) = fun _ ↦
      ∑ n : Fin N, p.powerScale n ^ 2 * (p.refGain * distToUser g x₀ 0 n ^ (-p.pathLossExp) *
        p.ricianFactor 0 n / (p.ricianFactor 0 n + 1)) := funext fun ω ↦ by
    rw [instantSingleUserMaxGain_def]
    have : Nonempty (feasibleSmallX g x₀) := (feasibleSmallX_nonempty hg x₀).to_subtype
    have hconst : ∀ x : feasibleSmallX g x₀, (∑ n : Fin N,
        ‖channelMatrix p (ricianChannelRV g p x₀ ω) x₀ x.1 n 0‖ ^ 2) =
        ∑ n : Fin N, p.powerScale n ^ 2 * (p.refGain * distToUser g x₀ 0 n ^ (-p.pathLossExp) *
          p.ricianFactor 0 n / (p.ricianFactor 0 n + 1)) := fun x ↦
        Finset.sum_congr rfl fun n _ ↦ by
      have hl0 : 0 < p.numPaths 0 n := by rw [hL n]; exact Nat.zero_lt_one
      rw [channelMatrix_apply, ← channelGain_apply_eq,
        channelGain_onePath p _ x₀ n (hL n) (x.1 n),
        ricianChannelRV_pathResp_zero g p x₀ ω 0 n hl0,
        norm_losPathResp_sq g hp x₀ 0 n]
    simp_rw [hconst]; exact ciSup_const
  rw [ergodicSingleUserMaxGain_def, heq, integral_const, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_smul]

/-- **Positive scope theorem for Eq. (15) in the one-path regime (`L_n = 1`)**: `singleUserLargeOpt`
maximizes `ergodicSingleUserMaxGain` and attains `problem14Opt p g`. -/
theorem problem14Opt_eq_of_onePath {N : ℕ} {g : PassGeometry N 1} (hg : g.IsValid)
    {p : ChannelParams N 1} (hp : p.IsValid) (hL : ∀ n, p.numPaths 0 n = 1)
    (hc : ∀ n, 0 < (g.yCoord n - g.userPos 0 1) ^ 2 + (g.height - g.userPos 0 2) ^ 2) :
    problem14Opt p g = ergodicSingleUserMaxGain (ricianMeasure g p (singleUserLargeOpt g)) p g
      (singleUserLargeOpt g) (ricianChannelRV g p (singleUserLargeOpt g)) := by
  have hp' := hp; rw [ChannelParams.isValid_def] at hp'
  let xOpt : feasibleLargeX g :=
    ⟨singleUserLargeOpt g, fun n ↦ singleUserLargeOpt_mem_largeRegion hg n⟩
  have hle : ∀ x₀ : feasibleLargeX g,
      ergodicSingleUserMaxGain (ricianMeasure g p x₀.1) p g x₀.1 (ricianChannelRV g p x₀.1) ≤
        ergodicSingleUserMaxGain (ricianMeasure g p xOpt.1) p g xOpt.1
          (ricianChannelRV g p xOpt.1) := fun x₀ ↦ by
    rw [ergodicSingleUserMaxGain_of_onePath hg hp x₀.1 hL,
      ergodicSingleUserMaxGain_of_onePath hg hp xOpt.1 hL]
    refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hd_pos : 0 < distToUser g (singleUserLargeOpt g) 0 n :=
      distToUser_pos_of_transverse g _ n (hc n)
    have hd_le : distToUser g (singleUserLargeOpt g) 0 n ≤ distToUser g x₀.1 0 n :=
      distToUser_singleUserLargeOpt_le_any hg x₀.1 n ((mem_feasibleLargeX_iff g x₀.1).mp x₀.2 n)
    have hpow : distToUser g x₀.1 0 n ^ (-p.pathLossExp) ≤
        distToUser g xOpt.1 0 n ^ (-p.pathLossExp) :=
      Real.rpow_le_rpow_of_nonpos hd_pos hd_le (by linarith [hp'.2.2.2.1])
    have hk : 0 ≤ p.ricianFactor 0 n := hp'.2.2.2.2.2.1 0 n
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow hp'.2.2.1.le) hk) (by linarith)
  have : Nonempty (feasibleLargeX g) := (feasibleLargeX_nonempty hg).to_subtype
  rw [problem14Opt_def]
  exact le_antisymm (ciSup_le hle) (le_ciSup (bddAbove_problem14Opt hg hp hc) xOpt)

/-- **Positive scope theorem for Eqs. (14)--(15) in the one-path regime (`L_n = 1`)**:
`singleUserLargeOpt` also maximizes `ergodicMaxMinRate` and attains `problem12Opt p g P σsq`. -/
theorem problem12Opt_eq_of_onePath {N : ℕ} {g : PassGeometry N 1} (hg : g.IsValid)
    {p : ChannelParams N 1} (hp : p.IsValid) (hL : ∀ n, p.numPaths 0 n = 1)
    (hc : ∀ n, 0 < (g.yCoord n - g.userPos 0 1) ^ 2 + (g.height - g.userPos 0 2) ^ 2)
    {P σsq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq) :
    problem12Opt p g P σsq = ergodicMaxMinRate (ricianMeasure g p (singleUserLargeOpt g)) p g
      (singleUserLargeOpt g) (ricianChannelRV g p (singleUserLargeOpt g)) P σsq := by
  have hp' := hp; rw [ChannelParams.isValid_def] at hp'
  let xOpt : feasibleLargeX g :=
    ⟨singleUserLargeOpt g, fun n ↦ singleUserLargeOpt_mem_largeRegion hg n⟩
  have hgain_eq : ∀ x₀,
      ergodicMaxMinRate (ricianMeasure g p x₀) p g x₀ (ricianChannelRV g p x₀) P σsq =
      Real.logb 2 (1 + P * ergodicSingleUserMaxGain (ricianMeasure g p x₀) p g x₀
        (ricianChannelRV g p x₀) / σsq) := fun x₀ ↦ by
    have heq : ∀ ω, instantSingleUserMaxGain p g x₀ (ricianChannelRV g p x₀ ω) =
        ergodicSingleUserMaxGain (ricianMeasure g p x₀) p g x₀ (ricianChannelRV g p x₀) := by
      have h1 : ∀ ω, instantSingleUserMaxGain p g x₀ (ricianChannelRV g p x₀ ω) =
          ∑ n : Fin N, p.powerScale n ^ 2 * (p.refGain * distToUser g x₀ 0 n ^ (-p.pathLossExp) *
            p.ricianFactor 0 n / (p.ricianFactor 0 n + 1)) := fun ω ↦ by
        rw [instantSingleUserMaxGain_def]
        have : Nonempty (feasibleSmallX g x₀) := (feasibleSmallX_nonempty hg x₀).to_subtype
        have hconst : ∀ x : feasibleSmallX g x₀, (∑ n : Fin N,
            ‖channelMatrix p (ricianChannelRV g p x₀ ω) x₀ x.1 n 0‖ ^ 2) =
            ∑ n : Fin N, p.powerScale n ^ 2 * (p.refGain * distToUser g x₀ 0 n ^ (-p.pathLossExp) *
              p.ricianFactor 0 n / (p.ricianFactor 0 n + 1)) := fun x ↦
          Finset.sum_congr rfl fun n _ ↦ by
            have hl0 : 0 < p.numPaths 0 n := by rw [hL n]; exact Nat.zero_lt_one
            rw [channelMatrix_apply, ← channelGain_apply_eq,
              channelGain_onePath p _ x₀ n (hL n) (x.1 n),
              ricianChannelRV_pathResp_zero g p x₀ ω 0 n hl0,
              norm_losPathResp_sq g hp x₀ 0 n]
        simp_rw [hconst]; exact ciSup_const
      intro ω; rw [ergodicSingleUserMaxGain_of_onePath hg hp x₀ hL, h1 ω]
    rw [ergodicMaxMinRate_singleUser_eq _ p g hg x₀ _ hP hσ]
    simp_rw [heq]
    rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hle : ∀ x₀ : feasibleLargeX g,
      ergodicMaxMinRate (ricianMeasure g p x₀.1) p g x₀.1 (ricianChannelRV g p x₀.1) P σsq ≤
        ergodicMaxMinRate (ricianMeasure g p xOpt.1) p g xOpt.1
          (ricianChannelRV g p xOpt.1) P σsq := fun x₀ ↦ by
    rw [hgain_eq x₀.1, hgain_eq xOpt.1]
    have hg_le : ergodicSingleUserMaxGain (ricianMeasure g p x₀.1) p g x₀.1
        (ricianChannelRV g p x₀.1) ≤
        ergodicSingleUserMaxGain (ricianMeasure g p xOpt.1) p g xOpt.1
          (ricianChannelRV g p xOpt.1) := by
      rw [← problem14Opt_eq_of_onePath hg hp hL hc, problem14Opt_def]
      exact le_ciSup (bddAbove_problem14Opt hg hp hc) x₀
    have hnn : 0 ≤ ergodicSingleUserMaxGain (ricianMeasure g p x₀.1) p g x₀.1
        (ricianChannelRV g p x₀.1) := by
      rw [ergodicSingleUserMaxGain_of_onePath hg hp x₀.1 hL]
      exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg
        (mul_nonneg hp'.2.2.1.le (Real.rpow_nonneg (distToUser_nonneg g x₀.1 0 n) _))
        (hp'.2.2.2.2.2.1 0 n)) (by linarith [hp'.2.2.2.2.2.1 0 n]))
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg_le hP) hσ.le) 1)
  have : Nonempty (feasibleLargeX g) := (feasibleLargeX_nonempty hg).to_subtype
  rw [problem12Opt_def]
  exact le_antisymm (ciSup_le hle) (le_ciSup (bddAbove_problem12Opt_singleUser hg hp hc hP hσ) xOpt)

/-- In the one-path regime (`L_n = 1`), Problem (12) reduces exactly to
`log₂(1 + P * problem14Opt / σ²)` (validating Eq. 14). -/
theorem problem12Opt_eq_logb_problem14Opt_of_onePath {N : ℕ} {g : PassGeometry N 1}
    (hg : g.IsValid) {p : ChannelParams N 1} (hp : p.IsValid) (hL : ∀ n, p.numPaths 0 n = 1)
    (hc : ∀ n, 0 < (g.yCoord n - g.userPos 0 1) ^ 2 + (g.height - g.userPos 0 2) ^ 2)
    {P σsq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq) :
    problem12Opt p g P σsq = Real.logb 2 (1 + P * problem14Opt p g / σsq) := by
  rw [problem12Opt_eq_of_onePath hg hp hL hc hP hσ, problem14Opt_eq_of_onePath hg hp hL hc]
  set xOpt := singleUserLargeOpt g
  have heq : ∀ ω, instantSingleUserMaxGain p g xOpt (ricianChannelRV g p xOpt ω) =
      ergodicSingleUserMaxGain (ricianMeasure g p xOpt) p g xOpt (ricianChannelRV g p xOpt) := by
    have h1 : ∀ ω, instantSingleUserMaxGain p g xOpt (ricianChannelRV g p xOpt ω) =
        ∑ n : Fin N, p.powerScale n ^ 2 * (p.refGain * distToUser g xOpt 0 n ^ (-p.pathLossExp) *
          p.ricianFactor 0 n / (p.ricianFactor 0 n + 1)) := fun ω ↦ by
      rw [instantSingleUserMaxGain_def]
      have : Nonempty (feasibleSmallX g xOpt) := (feasibleSmallX_nonempty hg xOpt).to_subtype
      have hconst : ∀ x : feasibleSmallX g xOpt, (∑ n : Fin N,
          ‖channelMatrix p (ricianChannelRV g p xOpt ω) xOpt x.1 n 0‖ ^ 2) =
          ∑ n : Fin N, p.powerScale n ^ 2 * (p.refGain * distToUser g xOpt 0 n ^ (-p.pathLossExp) *
            p.ricianFactor 0 n / (p.ricianFactor 0 n + 1)) := fun x ↦
        Finset.sum_congr rfl fun n _ ↦ by
          have hl0 : 0 < p.numPaths 0 n := by rw [hL n]; exact Nat.zero_lt_one
          rw [channelMatrix_apply, ← channelGain_apply_eq,
            channelGain_onePath p _ xOpt n (hL n) (x.1 n),
            ricianChannelRV_pathResp_zero g p xOpt ω 0 n hl0,
            norm_losPathResp_sq g hp xOpt 0 n]
      simp_rw [hconst]; exact ciSup_const
    intro ω; rw [ergodicSingleUserMaxGain_of_onePath hg hp xOpt hL, h1 ω]
  rw [ergodicMaxMinRate_singleUser_eq _ p g hg xOpt _ hP hσ]
  simp_rw [heq]
  rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- Exact evaluation of `ergodicSingleUserMaxGain` when `∀ n, g.smallLength n = 0` and
`2 ≤ p.numPaths 0 n`. -/
theorem ergodicSingleUserMaxGain_of_zeroSmallLength {N : ℕ} {g : PassGeometry N 1} (hg : g.IsValid)
    {p : ChannelParams N 1} (hp : p.IsValid) (x₀ : Fin N → ℝ)
    (hD : ∀ n, g.smallLength n = 0) (hL : ∀ n, 2 ≤ p.numPaths 0 n)
    (hc : ∀ n, 0 < distToUser g x₀ 0 n) :
    ergodicSingleUserMaxGain (ricianMeasure g p x₀) p g x₀ (ricianChannelRV g p x₀) =
      ∑ n : Fin N, nlosAndLosBasePower g p x₀ n := by
  have heq : (fun ω ↦ instantSingleUserMaxGain p g x₀ (ricianChannelRV g p x₀ ω)) = fun ω ↦
      ∑ n : Fin N, channelGain p (ricianChannelRV g p x₀ ω) x₀ 0 n (x₀ n) := funext fun ω ↦ by
    rw [instantSingleUserMaxGain_def]
    have : Nonempty (feasibleSmallX g x₀) := (feasibleSmallX_nonempty hg x₀).to_subtype
    have huniq : ∀ x : feasibleSmallX g x₀, (∑ n : Fin N,
        ‖channelMatrix p (ricianChannelRV g p x₀ ω) x₀ x.1 n 0‖ ^ 2) =
        ∑ n : Fin N, channelGain p (ricianChannelRV g p x₀ ω) x₀ 0 n (x₀ n) := fun x ↦ by
      have hx_eq : x.1 = x₀ := funext fun n ↦ by
        have hm :=
          (mem_smallRegion_iff g x₀ n (x.1 n)).mp ((mem_feasibleSmallX_iff g x₀ x.1).mp x.2 n)
        rw [hD n, zero_div, sub_zero, add_zero] at hm; exact le_antisymm hm.2 hm.1
      rw [hx_eq]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [channelMatrix_apply, ← channelGain_apply_eq]
    simp_rw [huniq]; exact ciSup_const
  rw [ergodicSingleUserMaxGain_def, heq, MeasureTheory.integral_finsetSum _ fun n _ ↦
    integrable_channelGain_at_largePos_ricianMeasure g p x₀ n (by have := hL n; omega)]
  exact Finset.sum_congr rfl fun n _ ↦
    integral_channelGain_at_largePos_ricianMeasure g hp x₀ n (hL n) (hc n)

/-- **Positive scope theorem for Eq. (15) in the zero-interval regime (`D_n = 0`)**: when
small-scale refinement is absent (`∀ n, g.smallLength n = 0`), `singleUserLargeOpt` solves
Problem (14). -/
theorem problem14Opt_eq_of_zeroSmallLength {N : ℕ} {g : PassGeometry N 1} (hg : g.IsValid)
    {p : ChannelParams N 1} (hp : p.IsValid) (hD : ∀ n, g.smallLength n = 0)
    (hL : ∀ n, 2 ≤ p.numPaths 0 n)
    (hc : ∀ n, 0 < (g.yCoord n - g.userPos 0 1) ^ 2 + (g.height - g.userPos 0 2) ^ 2) :
    problem14Opt p g = ergodicSingleUserMaxGain (ricianMeasure g p (singleUserLargeOpt g)) p g
      (singleUserLargeOpt g) (ricianChannelRV g p (singleUserLargeOpt g)) := by
  have hp' := hp; rw [ChannelParams.isValid_def] at hp'
  let xOpt : feasibleLargeX g :=
    ⟨singleUserLargeOpt g, fun n ↦ singleUserLargeOpt_mem_largeRegion hg n⟩
  have hle : ∀ x₀ : feasibleLargeX g,
      ergodicSingleUserMaxGain (ricianMeasure g p x₀.1) p g x₀.1 (ricianChannelRV g p x₀.1) ≤
        ergodicSingleUserMaxGain (ricianMeasure g p xOpt.1) p g xOpt.1
          (ricianChannelRV g p xOpt.1) := fun x₀ ↦ by
    rw [ergodicSingleUserMaxGain_of_zeroSmallLength hg hp x₀.1 hD hL
        (fun n ↦ distToUser_pos_of_transverse g x₀.1 n (hc n)),
      ergodicSingleUserMaxGain_of_zeroSmallLength hg hp xOpt.1 hD hL
        (fun n ↦ distToUser_pos_of_transverse g xOpt.1 n (hc n))]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [nlosAndLosBasePower_def, nlosAndLosBasePower_def]
    have hd_pos : 0 < distToUser g (singleUserLargeOpt g) 0 n :=
      distToUser_pos_of_transverse g _ n (hc n)
    have hd_le : distToUser g (singleUserLargeOpt g) 0 n ≤ distToUser g x₀.1 0 n :=
      distToUser_singleUserLargeOpt_le_any hg x₀.1 n ((mem_feasibleLargeX_iff g x₀.1).mp x₀.2 n)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hd_pos hd_le (by linarith [hp'.2.2.2.1])) hp'.2.2.1.le)
      (sq_nonneg _)
  have : Nonempty (feasibleLargeX g) := (feasibleLargeX_nonempty hg).to_subtype
  rw [problem14Opt_def]
  exact le_antisymm (ciSup_le hle) (le_ciSup (bddAbove_problem14Opt hg hp hc) xOpt)

/-! ### 4. Physical-Scale Intended-Domain Witnesses -/

/-- Large-timescale PA positions `x^∘ = [50, 50]^T` for `sampleGeometry`. -/
def sampleX₀ : Fin 2 → ℝ := fun _ ↦ 50

theorem sampleX₀_mem_largeRegion (n : Fin 2) : sampleX₀ n ∈ largeRegion sampleGeometry n := by
  rw [mem_largeRegion_iff, sampleGeometry_def, sampleX₀]
  fin_cases n <;> norm_num

/-- Non-vacuous `RicianChannelLaw` witness on `sampleGeometry` and `sampleChannelParams`. -/
theorem sampleRicianLaw : RicianChannelLaw (ricianMeasure sampleGeometry sampleChannelParams
    sampleX₀) sampleGeometry sampleChannelParams sampleX₀ (ricianChannelRV sampleGeometry
    sampleChannelParams sampleX₀) := ricianChannelRV_hasLaw sampleGeometry sampleChannelParams _

/-- Non-degenerate 2-waveguide, 1-user PASS geometry matching the single-user physical setup. -/
def sampleSingleUserGeometry : PassGeometry 2 1 where
  sx := 100; sy := 100; height := 10; yCoord := ![0, 100]
  smallLength := ![1, 1]; userPos := ![WithLp.toLp 2 ![35, 20, 0]]

theorem sampleSingleUserGeometry_isValid : sampleSingleUserGeometry.IsValid := by
  rw [PassGeometry.isValid_def, sampleSingleUserGeometry]
  exact ⟨by norm_num, by norm_num, fun n ↦ by fin_cases n <;> norm_num,
    fun n ↦ by fin_cases n <;> norm_num, fun k ↦ by fin_cases k; simp; norm_num⟩

/-- Non-degenerate single-user channel parameters with `L = 4` paths per PA. -/
def sampleSingleUserParams : ChannelParams 2 1 where
  wavelength := 1 / 100; waveIndex := 7 / 5; refGain := 1 / 10000; pathLossExp := 14 / 5
  powerScale := ![1, 1]; ricianFactor := fun _ _ ↦ 10; numPaths := fun _ _ ↦ 4

theorem sampleSingleUserParams_isValid : sampleSingleUserParams.IsValid := by
  rw [ChannelParams.isValid_def, sampleSingleUserParams]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    fun n ↦ by fin_cases n <;> norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩

/-- Non-vacuous single-user `RicianChannelLaw` and expected-power witness at
`singleUserLargeOpt sampleSingleUserGeometry`. -/
theorem sampleSingleUser_joint_witness (n : Fin 2) :
    let xOpt := singleUserLargeOpt sampleSingleUserGeometry
    RicianChannelLaw (ricianMeasure sampleSingleUserGeometry sampleSingleUserParams xOpt)
        sampleSingleUserGeometry sampleSingleUserParams xOpt
        (ricianChannelRV sampleSingleUserGeometry sampleSingleUserParams xOpt) ∧
      (∀ t ∈ largeRegion sampleSingleUserGeometry n, ∫ ω, gainConstA sampleSingleUserParams
          (ricianChannelRV sampleSingleUserGeometry sampleSingleUserParams
            (Function.update xOpt n t) ω) n ∂(ricianMeasure sampleSingleUserGeometry
            sampleSingleUserParams (Function.update xOpt n t)) ≤
        ∫ ω, gainConstA sampleSingleUserParams (ricianChannelRV sampleSingleUserGeometry
            sampleSingleUserParams xOpt ω) n ∂(ricianMeasure sampleSingleUserGeometry
            sampleSingleUserParams xOpt)) ∧
      ∫ ω, channelGain sampleSingleUserParams (ricianChannelRV sampleSingleUserGeometry
          sampleSingleUserParams xOpt ω) xOpt 0 n (xOpt n)
        ∂(ricianMeasure sampleSingleUserGeometry sampleSingleUserParams xOpt) =
        nlosAndLosBasePower sampleSingleUserGeometry sampleSingleUserParams xOpt n := by
  intro xOpt
  have hc : 0 < (sampleSingleUserGeometry.yCoord n - sampleSingleUserGeometry.userPos 0 1) ^ 2 +
      (sampleSingleUserGeometry.height - sampleSingleUserGeometry.userPos 0 2) ^ 2 := by
    fin_cases n <;> simp [sampleSingleUserGeometry] <;> norm_num
  have hL : 2 ≤ sampleSingleUserParams.numPaths 0 n := by simp [sampleSingleUserParams]
  refine ⟨ricianChannelRV_hasLaw _ _ _, fun t ht ↦ ?_, ?_⟩
  · simpa [show Function.update xOpt n (singleUserLargeOpt sampleSingleUserGeometry n) = xOpt from
      Function.update_eq_self n xOpt] using integral_gainConstA_singleUserLargeOpt_ge
      sampleSingleUserGeometry_isValid sampleSingleUserParams_isValid xOpt n hc hL ht
      (ricianChannelRV_hasLaw _ _ _) (ricianChannelRV_hasLaw _ _ _)
  · exact integral_channelGain_at_largePos_ricianMeasure sampleSingleUserGeometry
      sampleSingleUserParams_isValid xOpt n hL (distToUser_pos_of_transverse _ _ n hc)

end Papers.arxiv_2610_30670

end
