module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seokhyun Jeong, Sangmok Shin, Seungnyun
   Kim, Jiao Wu, Byonghyo Shim, "Large Multimodal Model-Based Environment-Aware Mobility
   Management", arXiv:2607.09795 (v1), https://arxiv.org/abs/2607.09795. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.Prod
public import Papers.arxiv_2607_09795.BlockageAndHandover
public import Papers.arxiv_2607_09795.CapacityMap
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Counterexamples for Source Statement Discrepancies

This module constructs explicit counterexamples on canonical probability, channel,
planar-reflector, Fresnel, and extended-real handover carriers for the mathematical statement
discrepancies in `arXiv:2607.09795v1`. All declarations in this module are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_09795.properComplexGaussian_standing_assumptions`: under the canonical
  circularly symmetric standard complex Gaussian measure $\mathcal{CN}(0, 1)$ on
  `Fin 1 → ℂ`, small-scale fading has zero mean $\mathbb{E}[z_0] = 0$ and unit second moment
  $\mathbb{E}[\lvert z_0\rvert^2] = 1$.
* `Papers.arxiv_2607_09795.lemma1_cn01_nonconvergence_in_prob`: under $\alpha_0 \sim
  \mathcal{CN}(0, 1)$ with $\beta_0 = 1$, $\frac{1}{N_x N_y}\Vert\mathbf{h}_m[s]\Vert_2^2 =
  \lvert z_0\rvert^2$ for every $N_x, N_y \ge 1$, its tail probability above $2$ equals
  $e^{-2} > 0$ independently of $(N_x, N_y)$, and it fails to converge in probability to
  $\beta_0 = 1$ as $(N_x, N_y) \to (\infty, \infty)$.
* `Papers.arxiv_2607_09795.lemma1_cn01_strict_jensen_counterexample`: under
  $\alpha_0 \sim \mathcal{CN}(0, 1)$ with $B = P_{\mathrm{t}} = \sigma_{\mathrm{n}}^2 = 1$ and
  $\beta_0 = 1$, the expected MISO-OFDM capacity is strictly smaller than
  `idealCapacity 1 1 1 1 1 (fun _ _ ↦ 1)` for every $N_x, N_y \ge 1$.
* `Papers.arxiv_2607_09795.reflectionDelay_duplicate_offset_counterexample`: on the plane
  $x_0 = 1$ with $\mathbf{p}_{\mathrm{ue}} = (3, 0, 0)$ and
  $\mathbf{p}_{\mathrm{sbs}} = (2, 0, 0)$, the mirror-image delay is $3$ whereas subtracting
  $b$ a second time gives $1$.
* `Papers.arxiv_2607_09795.fresnelCoeff_denominator_counterexample` and
  `fresnelCoeff_oblique_radicand_counterexample`: normal-incidence ($\psi = 0, \varepsilon = 4$,
  where `fresnelReflectance 4 0 = 1 / 3 ≠ 1`) and oblique-incidence ($\psi = \pi/6,
  \varepsilon = 5/4$) counterexamples for the literal Fresnel denominator.
* `Papers.arxiv_2607_09795.rear_ue_antipodal_projection_counterexample`: for camera orientation
  $(\theta, \phi) = (0, 0)$ at the origin and a forward obstacle at depth $2$, a rear UE at
  $(-4, 0, 0)$ has negative camera depth $z_r = -4 < 0$ yet projects to the identical image
  coordinates $(0, 0) \in \mathcal{A}_0$ and distance $4 > 2$ as the forward UE $(4, 0, 0)$,
  whereas `losIndicator` with the forward-depth guard evaluates to `true`.
* `Papers.arxiv_2607_09795.penalty_zero_times_bot_interior_timing_counterexample` and
  `penalty_zero_times_bot_counterexample`: both for strictly interior physical handover timing
  $0 < \tau_{\mathrm{ho}} < \tau_s - \tau_{\mathrm{ce}}$ ($\tau_s = 10, \tau_{\mathrm{ce}} = 2,
  \tau_{\mathrm{ho}} = 4$) with an outage target cell ($R = 0 < R_{\min} = 1$) and at the
  boundary $\tau_{\mathrm{ho}} = \tau_s - \tau_{\mathrm{ce}}$, `stepScore = ⊥` whereas literal
  multiplication in `EReal` evaluates $0 \cdot (-\infty)$ to $0 \neq \bot$.

## Source correspondence

* `Technical-Inputs/Section-II.tex`, `Technical-Inputs/Section-III.tex`, and
  `Technical-Inputs/Appendix.tex`.
-/

public section

namespace Papers.arxiv_2607_09795

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder

private theorem singlePathChannelVec_norm_sq (fc B d lam τ θ φ : ℝ) (α : ℂ) (Nx Ny : ℕ)
    (s : Fin 1) :
    ‖channelVec fc B d lam Nx Ny 1 1 (fun _ ↦ ⟨fun _ ↦ 1, α, τ, θ, φ⟩) s‖ ^ 2 =
      ‖α‖ ^ 2 * ((Nx * Ny : ℕ) : ℝ) := by
  rw [channelVec_def, Fin.sum_univ_one, norm_smul, mul_pow, upaSteeringVec_norm_sq]
  have hphase : ‖subcarrierPhaseVec fc B τ 1 s‖ = 1 := by
    rw [subcarrierPhaseVec_apply, Complex.norm_exp_I_mul_ofReal]
  rw [norm_mul, norm_mul, hphase]
  simp only [Real.sqrt_one, Complex.ofReal_one, norm_one, one_mul, mul_one, Nat.cast_mul]

private theorem map_norm_sq_cn01 :
    (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)).map
      (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2) = expMeasure 1 := by
  have hmap := map_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ)
    (Matrix.PosDef.one (n := Fin 1) (R := ℂ)).posSemidef 0
  simpa using hmap

private theorem cn01_tail_gt_two :
    properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
      {z : Fin 1 → ℂ | 2 < ‖z 0‖ ^ 2} = ENNReal.ofReal (Real.exp (-2)) := by
  have hmeas : Measurable (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2) :=
    ((continuous_norm.comp (continuous_apply (0 : Fin 1))).pow 2).measurable
  have hpre : {z : Fin 1 → ℂ | 2 < ‖z 0‖ ^ 2} =
      (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2) ⁻¹' Set.Ioi (2 : ℝ) := rfl
  rw [hpre, ← Measure.map_apply hmeas measurableSet_Ioi, map_norm_sq_cn01,
    measure_Ioi_expMeasure zero_lt_one 2]
  norm_num

/-- Under the canonical proper complex Gaussian distribution $\mathcal{CN}(0, 1)$ on
`Fin 1 → ℂ`, the fading random variable $z_0$ satisfies both standing assumptions
$\mathbb{E}[z_0] = 0$ and $\mathbb{E}[\lvert z_0\rvert^2] = 1$. -/
theorem properComplexGaussian_standing_assumptions :
    (∫ z : Fin 1 → ℂ, z 0
      ∂properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 0 ∧
    (∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 2
      ∂properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
  set μ := properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hInt : Integrable (id : (Fin 1 → ℂ) → (Fin 1 → ℂ)) μ := by
    rw [integrable_pi_iff]
    intro i
    exact (memLp_apply_properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) i 1
      ENNReal.one_ne_top).integrable le_rfl
  have hMean : (∫ z : Fin 1 → ℂ, z 0 ∂μ) = 0 := by
    have hproj := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).integral_comp_comm
      hInt
    simpa [μ, integral_id_properComplexGaussianMeasure] using hproj
  have hVar : (∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 2 ∂μ) = 1 := by
    simpa [μ] using integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ)
      (Matrix.PosDef.one (n := Fin 1) (R := ℂ)).posSemidef 0
  exact ⟨hMean, hVar⟩

/-- For a single-path channel with unit large-scale gain $\beta_0 = 1$ and $\alpha_0 \sim
\mathcal{CN}(0, 1)$, the normalized squared array norm equals $\lvert z_0\rvert^2$ identically
for all $N_x, N_y \ge 1$, exceeds $2$ with constant probability $e^{-2} > 0$, deviates from
$\beta_0 = 1$ by more than $1/2$ with probability at least $e^{-2}$, and therefore does not
converge in probability to $\beta_0 = 1$ as $(N_x, N_y) \to (\infty, \infty)$. -/
theorem lemma1_cn01_nonconvergence_in_prob (fc B d lam τ θ φ : ℝ) {Nx Ny : ℕ}
    (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    (∀ z : Fin 1 → ℂ,
      ‖channelVec fc B d lam Nx Ny 1 1 (fun _ ↦ ⟨fun _ ↦ 1, z 0, τ, θ, φ⟩) 0‖ ^ 2 /
        ((Nx * Ny : ℕ) : ℝ) = ‖z 0‖ ^ 2) ∧
    properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
      {z : Fin 1 → ℂ | 2 <
        ‖channelVec fc B d lam Nx Ny 1 1 (fun _ ↦ ⟨fun _ ↦ 1, z 0, τ, θ, φ⟩) 0‖ ^ 2 /
          ((Nx * Ny : ℕ) : ℝ)} = ENNReal.ofReal (Real.exp (-2)) ∧
    ENNReal.ofReal (Real.exp (-2)) ≤
      properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
        {z : Fin 1 → ℂ | (1 / 2 : ℝ) <
          |‖channelVec fc B d lam Nx Ny 1 1 (fun _ ↦ ⟨fun _ ↦ 1, z 0, τ, θ, φ⟩) 0‖ ^ 2 /
            ((Nx * Ny : ℕ) : ℝ) - 1|} ∧
    ¬ Filter.Tendsto (fun N : ℕ × ℕ ↦
      properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
        {z : Fin 1 → ℂ | (1 / 2 : ℝ) <
          |‖channelVec fc B d lam N.1 N.2 1 1 (fun _ ↦ ⟨fun _ ↦ 1, z 0, τ, θ, φ⟩) 0‖ ^ 2 /
            ((N.1 * N.2 : ℕ) : ℝ) - 1|})
      (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
  set μ := properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hnorm : ∀ {M₁ M₂ : ℕ}, 1 ≤ M₁ → 1 ≤ M₂ → ∀ z : Fin 1 → ℂ,
      ‖channelVec fc B d lam M₁ M₂ 1 1 (fun _ ↦ ⟨fun _ ↦ 1, z 0, τ, θ, φ⟩) 0‖ ^ 2 /
        ((M₁ * M₂ : ℕ) : ℝ) = ‖z 0‖ ^ 2 := by
    intro M₁ M₂ hM₁ hM₂ z
    have hne : ((M₁ * M₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hM₁ hM₂).ne'
    rw [singlePathChannelVec_norm_sq, mul_div_cancel_right₀ _ hne]
  have htail : ∀ {M₁ M₂ : ℕ}, 1 ≤ M₁ → 1 ≤ M₂ →
      ENNReal.ofReal (Real.exp (-2)) ≤ μ {z : Fin 1 → ℂ | (1 / 2 : ℝ) <
        |‖channelVec fc B d lam M₁ M₂ 1 1 (fun _ ↦ ⟨fun _ ↦ 1, z 0, τ, θ, φ⟩) 0‖ ^ 2 /
          ((M₁ * M₂ : ℕ) : ℝ) - 1|} := by
    intro M₁ M₂ hM₁ hM₂
    rw [← cn01_tail_gt_two]
    refine measure_mono fun z hz ↦ ?_
    change 2 < ‖z 0‖ ^ 2 at hz
    change (1 / 2 : ℝ) < |‖channelVec fc B d lam M₁ M₂ 1 1
      (fun _ ↦ ⟨fun _ ↦ 1, z 0, τ, θ, φ⟩) 0‖ ^ 2 / ((M₁ * M₂ : ℕ) : ℝ) - 1|
    rw [hnorm hM₁ hM₂ z, abs_of_pos (by linarith)]
    linarith
  refine ⟨hnorm hNx hNy, ?_, htail hNx hNy, ?_⟩
  · simp_rw [hnorm hNx hNy]
    exact cn01_tail_gt_two
  · intro htend
    have hpos : (0 : ENNReal) < ENNReal.ofReal (Real.exp (-2)) :=
      ENNReal.ofReal_pos.mpr (Real.exp_pos (-2))
    have hev₁ : ∀ᶠ N : ℕ × ℕ in Filter.atTop ×ˢ Filter.atTop,
        μ {z : Fin 1 → ℂ | (1 / 2 : ℝ) <
          |‖channelVec fc B d lam N.1 N.2 1 1 (fun _ ↦ ⟨fun _ ↦ 1, z 0, τ, θ, φ⟩) 0‖ ^ 2 /
            ((N.1 * N.2 : ℕ) : ℝ) - 1|} < ENNReal.ofReal (Real.exp (-2)) :=
      htend.eventually (Iio_mem_nhds hpos)
    have hev₂ : ∀ᶠ N : ℕ × ℕ in Filter.atTop ×ˢ Filter.atTop, 1 ≤ N.1 ∧ 1 ≤ N.2 :=
      (Filter.eventually_ge_atTop 1).prod_mk (Filter.eventually_ge_atTop 1)
    obtain ⟨N, hlt, hN₁, hN₂⟩ := (hev₁.and hev₂).exists
    exact (not_le_of_gt hlt) (htail hN₁ hN₂)

private theorem log_three_halves_le : Real.log (3 / 2) ≤ 9 / 20 := by
  rw [show (3 / 2 : ℝ) = (5 / 4) * (6 / 5) by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_le_sub_one_of_pos (x := 5 / 4) (by norm_num),
    Real.log_le_sub_one_of_pos (x := 6 / 5) (by norm_num)]

/-- Under $\alpha_0 \sim \mathcal{CN}(0, 1)$ with $B = P_{\mathrm{t}} = \sigma_{\mathrm{n}}^2 = 1$,
$S = L = 1$, and $\beta_0 = 1$, the expected MISO-OFDM capacity satisfies strict Jensen
inequality $\mathbb{E}[R(m)] < R_{\mathrm{ideal}}(m)$ for every array size $N_x, N_y \ge 1$. -/
theorem lemma1_cn01_strict_jensen_counterexample (fc d lam τ θ φ : ℝ) {Nx Ny : ℕ}
    (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    ∫ z : Fin 1 → ℂ, channelCapacity 1 1 1 (Nx * Ny) 1
        (fun s ↦ flattenUPA Nx Ny
          (channelVec fc 1 d lam Nx Ny 1 1 (fun _ ↦ ⟨fun _ ↦ 1, z 0, τ, θ, φ⟩) s))
      ∂properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) <
      idealCapacity 1 1 1 1 1 (fun _ _ ↦ 1) := by
  set μ := properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNne : ((Nx * Ny : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hNx hNy).ne'
  have hcap_eq : ∀ z : Fin 1 → ℂ,
      channelCapacity 1 1 1 (Nx * Ny) 1 (fun s ↦ flattenUPA Nx Ny
        (channelVec fc 1 d lam Nx Ny 1 1 (fun _ ↦ ⟨fun _ ↦ 1, z 0, τ, θ, φ⟩) s)) =
        Real.logb 2 (1 + ‖z 0‖ ^ 2) := by
    intro z
    rw [channelCapacity_def, Fin.sum_univ_one, one_mul, norm_flattenUPA,
      singlePathChannelVec_norm_sq, mul_one, one_div, inv_mul_eq_div,
      mul_div_cancel_right₀ _ hNne]
  have hideal : idealCapacity 1 1 1 1 1 (fun _ _ ↦ 1) = 1 := by
    rw [idealCapacity_def, Fin.sum_univ_one, Fin.sum_univ_one]
    norm_num
  set A : Set (Fin 1 → ℂ) := {z | 2 < ‖z 0‖ ^ 2}
  have hmeasA : MeasurableSet A :=
    measurableSet_lt measurable_const
      ((continuous_norm.comp (continuous_apply (0 : Fin 1))).pow 2).measurable
  set δ : ℝ := (1 / 20) / Real.log 2
  have hδ_pos : 0 < δ := div_pos (by norm_num) hlog2
  let ub : (Fin 1 → ℂ) → ℝ :=
    fun z ↦ (1 + (‖z 0‖ ^ 2 - 1) / (2 * Real.log 2)) - A.indicator (fun _ ↦ δ) z
  have hpwise : ∀ z : Fin 1 → ℂ, Real.logb 2 (1 + ‖z 0‖ ^ 2) ≤ ub z := by
    intro z
    set y : ℝ := ‖z 0‖ ^ 2
    have hy : 0 ≤ y := sq_nonneg _
    by_cases hzA : z ∈ A
    · have hy2 : 2 < y := hzA
      have hlog_ub : Real.log (1 + y) ≤ Real.log 2 + (y - 1) / 2 - 1 / 20 := by
        rw [show 1 + y = 2 * ((3 / 2) * ((1 + y) / 3)) by ring,
          Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
        linarith [log_three_halves_le,
          Real.log_le_sub_one_of_pos (x := (1 + y) / 3) (by linarith)]
      have hdiv := div_le_div_of_nonneg_right hlog_ub hlog2.le
      simp only [ub, Set.indicator_of_mem hzA, δ, Real.logb]
      have hlog2_ne : Real.log 2 ≠ 0 := hlog2.ne'
      exact hdiv.trans_eq (by field_simp; ring)
    · have hlog_ub : Real.log (1 + y) ≤ Real.log 2 + (y - 1) / 2 := by
        rw [show 1 + y = 2 * ((1 + y) / 2) by ring, Real.log_mul (by norm_num) (by linarith)]
        linarith [Real.log_le_sub_one_of_pos (x := (1 + y) / 2) (by linarith)]
      have hdiv := div_le_div_of_nonneg_right hlog_ub hlog2.le
      simp only [ub, Set.indicator_of_notMem hzA, sub_zero, Real.logb]
      have hlog2_ne : Real.log 2 ≠ 0 := hlog2.ne'
      exact hdiv.trans_eq (by field_simp; ring)
  have hIntNorm : Integrable (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2) μ := by
    simpa using integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 0
  have hIntCap : Integrable (fun z : Fin 1 → ℂ ↦ Real.logb 2 (1 + ‖z 0‖ ^ 2)) μ := by
    have h := integrable_channelCapacity μ (B := 1) zero_le_one zero_lt_one (Nat.mul_pos hNx hNy) 1
      (fun s z ↦ flattenUPA Nx Ny
        (channelVec fc 1 d lam Nx Ny 1 1 (fun _ ↦ ⟨fun _ ↦ 1, z 0, τ, θ, φ⟩) s))
      (fun s ↦ by
        simpa only [norm_flattenUPA] using integrable_channelVec_norm_sq μ fc 1 d lam Nx Ny 1 1
          (fun _ _ ↦ 1) (fun _ ↦ τ) (fun _ ↦ θ) (fun _ ↦ φ) (fun _ z ↦ z 0)
          (fun _ _ ↦ by
            simpa using integrable_mul_conj_sub_properComplexGaussianMeasure
              (0 : Fin 1 → ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) s)
    simpa only [hcap_eq] using h
  have hIntSub : Integrable (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2 - 1) μ :=
    hIntNorm.sub (integrable_const 1)
  have hIntDiv : Integrable (fun z : Fin 1 → ℂ ↦ (‖z 0‖ ^ 2 - 1) / (2 * Real.log 2)) μ :=
    hIntSub.div_const _
  have hIntLin : Integrable (fun z : Fin 1 → ℂ ↦ 1 + (‖z 0‖ ^ 2 - 1) / (2 * Real.log 2)) μ :=
    (integrable_const 1).add hIntDiv
  have hIntInd : Integrable (A.indicator (fun _ : Fin 1 → ℂ ↦ δ)) μ :=
    (integrable_const δ).indicator hmeasA
  have hIntUb : Integrable ub μ := hIntLin.sub hIntInd
  simp_rw [hcap_eq, hideal]
  have hle : (∫ z : Fin 1 → ℂ, Real.logb 2 (1 + ‖z 0‖ ^ 2) ∂μ) ≤ ∫ z : Fin 1 → ℂ, ub z ∂μ :=
    integral_mono hIntCap hIntUb hpwise
  have hIntLin_val :
      (∫ z : Fin 1 → ℂ, (1 + (‖z 0‖ ^ 2 - 1) / (2 * Real.log 2)) ∂μ) = 1 := by
    rw [integral_add (integrable_const 1) hIntDiv, integral_div,
      integral_sub hIntNorm (integrable_const 1), integral_const, probReal_univ, one_smul,
      properComplexGaussian_standing_assumptions.2]
    ring
  have hIntInd_pos : 0 < ∫ z : Fin 1 → ℂ, A.indicator (fun _ ↦ δ) z ∂μ := by
    rw [integral_indicator hmeasA, setIntegral_const, smul_eq_mul, measureReal_def,
      show A = {z : Fin 1 → ℂ | 2 < ‖z 0‖ ^ 2} from rfl, cn01_tail_gt_two,
      ENNReal.toReal_ofReal (Real.exp_pos (-2)).le]
    exact mul_pos (Real.exp_pos (-2)) hδ_pos
  have hub_val : (∫ z : Fin 1 → ℂ, ub z ∂μ) =
      1 - ∫ z : Fin 1 → ℂ, A.indicator (fun _ ↦ δ) z ∂μ := by
    change (∫ z : Fin 1 → ℂ,
      (1 + (‖z 0‖ ^ 2 - 1) / (2 * Real.log 2)) - A.indicator (fun _ ↦ δ) z ∂μ) = _
    rw [integral_sub hIntLin hIntInd, hIntLin_val]
  linarith

/-- Single-realization evaluation at fading realization $\alpha_0 = 1/2$: for unit large-scale
gain $\beta_0 = 1$, $\frac{1}{N}\Vert \mathbf{h}_m[s]\Vert_2^2 = 1/4 < 1$ identically for all
array dimensions $N_x, N_y \ge 1$. -/
theorem lemma1_large_n_counterexample (fc B d lam τ θ φ : ℝ) {Nx Ny : ℕ}
    (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    ‖channelVec fc B d lam Nx Ny 1 1
        (fun _ ↦ ⟨fun _ ↦ 1, (1 / 2 : ℂ), τ, θ, φ⟩) ⟨0, Nat.zero_lt_one⟩‖ ^ 2 /
      ((Nx * Ny : ℕ) : ℝ) = 1 / 4 ∧
    ‖channelVec fc B d lam Nx Ny 1 1
        (fun _ ↦ ⟨fun _ ↦ 1, (1 / 2 : ℂ), τ, θ, φ⟩) ⟨0, Nat.zero_lt_one⟩‖ ^ 2 /
      ((Nx * Ny : ℕ) : ℝ) < 1 := by
  have hNne : ((Nx * Ny : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hNx hNy).ne'
  have hval :
      ‖channelVec fc B d lam Nx Ny 1 1
          (fun _ ↦ ⟨fun _ ↦ 1, (1 / 2 : ℂ), τ, θ, φ⟩) ⟨0, Nat.zero_lt_one⟩‖ ^ 2 /
        ((Nx * Ny : ℕ) : ℝ) = 1 / 4 := by
    rw [singlePathChannelVec_norm_sq, mul_div_cancel_right₀ _ hNne]
    norm_num
  exact ⟨hval, hval ▸ by norm_num⟩

/-- Single-realization capacity evaluation at $\alpha_0 = 1/2$ with $B = P_{\mathrm{t}} =
\sigma_{\mathrm{n}}^2 = 1$ and $S = 1$: the instantaneous MISO-OFDM capacity equals
$\log_2(5/4) < \log_2 2 = R_{\mathrm{ideal}}(m)$ for all $N_x, N_y \ge 1$. -/
theorem lemma1_capacity_strict_lt_counterexample (fc d lam τ θ φ : ℝ) {Nx Ny : ℕ}
    (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    channelCapacity 1 1 1 (Nx * Ny) 1
        (fun s ↦ flattenUPA Nx Ny
          (channelVec fc 1 d lam Nx Ny 1 1 (fun _ ↦ ⟨fun _ ↦ 1, (1 / 2 : ℂ), τ, θ, φ⟩) s)) =
      Real.logb 2 (5 / 4) ∧
    idealCapacity 1 1 1 1 1 (fun _ _ ↦ 1) = Real.logb 2 2 ∧
    channelCapacity 1 1 1 (Nx * Ny) 1
        (fun s ↦ flattenUPA Nx Ny
          (channelVec fc 1 d lam Nx Ny 1 1 (fun _ ↦ ⟨fun _ ↦ 1, (1 / 2 : ℂ), τ, θ, φ⟩) s)) <
      idealCapacity 1 1 1 1 1 (fun _ _ ↦ 1) := by
  have hcap :
      channelCapacity 1 1 1 (Nx * Ny) 1
          (fun s ↦ flattenUPA Nx Ny
            (channelVec fc 1 d lam Nx Ny 1 1 (fun _ ↦ ⟨fun _ ↦ 1, (1 / 2 : ℂ), τ, θ, φ⟩) s)) =
        Real.logb 2 (5 / 4) := by
    rw [channelCapacity_def, Fin.sum_univ_one, one_mul, norm_flattenUPA]
    have hnorm := (lemma1_large_n_counterexample fc 1 d lam τ θ φ hNx hNy).1
    have h0 : (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := rfl
    rw [h0, mul_one, one_div_mul_eq_div, hnorm]
    norm_num
  have hideal : idealCapacity 1 1 1 1 1 (fun _ _ ↦ 1) = Real.logb 2 2 := by
    rw [idealCapacity_def, Fin.sum_univ_one, Fin.sum_univ_one]
    norm_num
  refine ⟨hcap, hideal, ?_⟩
  rw [hcap, hideal]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

/-- Smooth dielectric planar reflector $\{x \in \mathbb{R}^3 \mid x_0 = 1\}$ with unit normal
$\mathbf{n} = (1, 0, 0)$, offset $b = 1$, zero roughness, and permittivity $\varepsilon = 4$. -/
noncomputable def offsetOneReflector : PlanarReflector where
  normal := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
  offset := 1
  roughness := 0
  permittivity := 4
  normal_norm := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

/-- Concrete UE position $\mathbf{p}_{\mathrm{ue}} = (3, 0, 0)$ at perpendicular distance
$\gamma = 2$ in front of `offsetOneReflector`. -/
noncomputable def offsetOneUEPos : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![3, 0, 0]

/-- Concrete SBS position $\mathbf{p}_{\mathrm{sbs}} = (2, 0, 0)$ at perpendicular distance
$\delta = 1$ in front of `offsetOneReflector`. -/
noncomputable def offsetOneSBSPos : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![2, 0, 0]

/-- With unit normal $\mathbf{n} = (1, 0, 0)$, plane offset $b = 1$,
$\mathbf{p}_{\mathrm{ue}} = (3, 0, 0)$ ($\gamma = 2$), $\mathbf{p}_{\mathrm{sbs}} = (2, 0, 0)$
($\delta = 1$), and $c = 1$, the mirror-image reflection delay is $3$, whereas subtracting $b$
a second time yields $1 \neq 3$. -/
theorem reflectionDelay_duplicate_offset_counterexample :
    ueSignedDist offsetOneReflector offsetOneUEPos = 2 ∧
    sbsSignedDist offsetOneReflector offsetOneSBSPos = 1 ∧
    reflectionDelay 1 offsetOneReflector offsetOneUEPos offsetOneSBSPos = 3 ∧
    reflectionDelayPaperLiteral 1 offsetOneReflector offsetOneUEPos offsetOneSBSPos = 1 ∧
    reflectionDelayPaperLiteral 1 offsetOneReflector offsetOneUEPos offsetOneSBSPos ≠
      reflectionDelay 1 offsetOneReflector offsetOneUEPos offsetOneSBSPos := by
  have hue : ueSignedDist offsetOneReflector offsetOneUEPos = 2 := by
    rw [ueSignedDist_def]
    simp [offsetOneReflector, offsetOneUEPos,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hsbs : sbsSignedDist offsetOneReflector offsetOneSBSPos = 1 := by
    rw [sbsSignedDist_def]
    simp [offsetOneReflector, offsetOneSBSPos,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have htrue : reflectionDelay 1 offsetOneReflector offsetOneUEPos offsetOneSBSPos = 3 := by
    rw [reflectionDelay_def, mirrorImagePoint_def, hue, div_one, EuclideanSpace.norm_eq,
      Fin.sum_univ_three]
    simp only [offsetOneReflector, offsetOneUEPos, offsetOneSBSPos, Fin.isValue, PiLp.sub_apply,
      PiLp.smul_apply, WithLp.equiv_symm_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlit :
      reflectionDelayPaperLiteral 1 offsetOneReflector offsetOneUEPos offsetOneSBSPos = 1 := by
    rw [reflectionDelayPaperLiteral_def, hue, div_one, EuclideanSpace.norm_eq,
      Fin.sum_univ_three]
    simp only [offsetOneReflector, offsetOneUEPos, offsetOneSBSPos, Fin.isValue, PiLp.sub_apply,
      PiLp.smul_apply, WithLp.equiv_symm_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  exact ⟨hue, hsbs, htrue, hlit, by rw [hlit, htrue]; norm_num⟩

/-- At normal incidence $\psi = 0$ on a dielectric reflector with permittivity
$\varepsilon = 4$, the signed TE Fresnel amplitude is $-1/3$ and its nonnegative reflectance
magnitude is $1/3$, whereas the literal denominator with a minus sign evaluates to $1$. -/
theorem fresnelCoeff_denominator_counterexample :
    fresnelCoeff 4 0 = -(1 / 3) ∧
    fresnelReflectance 4 0 = 1 / 3 ∧
    fresnelCoeffPaperLiteral 4 0 = 1 ∧
    fresnelCoeffPaperLiteral 4 0 ≠ fresnelCoeff 4 0 ∧
    fresnelCoeffPaperLiteral 4 0 ≠ fresnelReflectance 4 0 := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have htrue : fresnelCoeff 4 0 = -(1 / 3) := by
    rw [fresnelCoeff_def, Real.cos_zero, Real.sin_zero]
    norm_num [hsqrt4]
  have hrefl : fresnelReflectance 4 0 = 1 / 3 := by
    rw [fresnelReflectance_def, htrue]
    norm_num
  have hlit : fresnelCoeffPaperLiteral 4 0 = 1 := by
    rw [fresnelCoeffPaperLiteral_def, Real.cos_zero, Real.sin_zero]
    norm_num [hsqrt4]
  exact ⟨htrue, hrefl, hlit, by rw [hlit, htrue]; norm_num, by rw [hlit, hrefl]; norm_num⟩

/-- At oblique incidence $\psi = \pi / 6$ ($\sin\psi = 1/2 > 0$) and permittivity
$\varepsilon = 5/4 > 1$, the physical Fresnel coefficient is strictly negative whereas the
literal expression with $-\sqrt{\varepsilon + \sin^2\psi}$ in the denominator is positive. -/
theorem fresnelCoeff_oblique_radicand_counterexample :
    fresnelCoeff (5 / 4) (Real.pi / 6) < 0 ∧
    0 < fresnelCoeffPaperLiteral (5 / 4) (Real.pi / 6) ∧
    fresnelCoeffPaperLiteral (5 / 4) (Real.pi / 6) ≠ fresnelCoeff (5 / 4) (Real.pi / 6) := by
  have hcos : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hsin : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hrt3_lt : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hnum_neg : Real.sqrt 3 / 2 - 1 < 0 := by linarith
  have htrue_neg : fresnelCoeff (5 / 4) (Real.pi / 6) < 0 := by
    rw [fresnelCoeff_def, hcos, hsin]
    have hsq : Real.sqrt (5 / 4 - (1 / 2 : ℝ) ^ 2) = 1 := by norm_num
    rw [hsq]
    exact div_neg_of_neg_of_pos hnum_neg (by linarith)
  have hlit_pos : 0 < fresnelCoeffPaperLiteral (5 / 4) (Real.pi / 6) := by
    rw [fresnelCoeffPaperLiteral_def, hcos, hsin]
    have hsq₁ : Real.sqrt (5 / 4 - (1 / 2 : ℝ) ^ 2) = 1 := by norm_num
    have hden_neg : Real.sqrt 3 / 2 - Real.sqrt (5 / 4 + (1 / 2 : ℝ) ^ 2) < 0 := by
      have hge1 : (1 : ℝ) ≤ Real.sqrt (5 / 4 + (1 / 2 : ℝ) ^ 2) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    rw [hsq₁]
    exact div_pos_of_neg_of_neg hnum_neg hden_neg
  exact ⟨htrue_neg, hlit_pos, (lt_trans htrue_neg hlit_pos).ne'⟩

/-- Antipodal rear-hemisphere camera projection counterexample: with camera at
the origin $\mathbf{p}_{\mathrm{sbs}} = (0, 0, 0)$ oriented along $+x_0$ ($\theta = \phi = 0$) and
a forward obstacle box centered at $(0, 0)$ of depth $2$ and size $1 \times 1$, the rear UE
$\mathbf{p}_{\mathrm{rear}} = (-4, 0, 0)$ lies behind the SBS ($z_r = -4 < 0$) on the opposite
side from the forward obstacle, yet unguarded perspective division $(x_r / z_r, y_r / z_r) =
(0, 0)$ falls inside the forward obstacle box with $d_{\mathrm{obs}} = 2 < 4 =
\Vert\mathbf{p}_{\mathrm{rear}} - \mathbf{p}_{\mathrm{sbs}}\Vert_2$; `losIndicator` with the
forward-depth guard $z_r > 0$ evaluates to `true` on $\mathbf{p}_{\mathrm{rear}}$ and `false` on
$\mathbf{p}_{\mathrm{fwd}} = (4, 0, 0)$. -/
theorem rear_ue_antipodal_projection_counterexample :
    let pSBS : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 0]
    let pFwd : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![4, 0, 0]
    let pRear : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-4, 0, 0]
    let obs : ObstacleBox := ⟨0, 0, 2, 1, 1⟩
    cameraRelVec 0 0 pRear pSBS 2 = -4 ∧
    inObstacleBox obs (cameraImageCoords 0 0 pRear pSBS) ∧
    obs.dObs < ‖pRear - pSBS‖ ∧
    losIndicator 0 0 pRear pSBS {obs} = true ∧
    losIndicator 0 0 pFwd pSBS {obs} = false := by
  intro pSBS pFwd pRear obs
  have hrear_z : cameraRelVec 0 0 pRear pSBS 2 = -4 := by
    simp [cameraRelVec_def, cameraRotMatrix_def, pRear, pSBS, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  have hrear_x : cameraRelVec 0 0 pRear pSBS 0 = 0 := by
    simp [cameraRelVec_def, cameraRotMatrix_def, pRear, pSBS, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  have hrear_y : cameraRelVec 0 0 pRear pSBS 1 = 0 := by
    simp [cameraRelVec_def, cameraRotMatrix_def, pRear, pSBS, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  have hfwd_z : cameraRelVec 0 0 pFwd pSBS 2 = 4 := by
    simp [cameraRelVec_def, cameraRotMatrix_def, pFwd, pSBS, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  have hfwd_x : cameraRelVec 0 0 pFwd pSBS 0 = 0 := by
    simp [cameraRelVec_def, cameraRotMatrix_def, pFwd, pSBS, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  have hfwd_y : cameraRelVec 0 0 pFwd pSBS 1 = 0 := by
    simp [cameraRelVec_def, cameraRotMatrix_def, pFwd, pSBS, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  have hdist_rear : ‖pRear - pSBS‖ = 4 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [pRear, pSBS, Fin.isValue, PiLp.sub_apply, WithLp.equiv_symm_apply, Real.norm_eq_abs,
      sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdist_fwd : ‖pFwd - pSBS‖ = 4 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [pFwd, pSBS, Fin.isValue, PiLp.sub_apply, WithLp.equiv_symm_apply, Real.norm_eq_abs,
      sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hrear_z, ?_, ?_, ?_, ?_⟩
  · rw [inObstacleBox_iff, cameraImageCoords_fst, cameraImageCoords_snd, hrear_x, hrear_y, hrear_z]
    simp [obs]
  · rw [hdist_rear]
    simp [obs]
    norm_num
  · exact losIndicator_of_nonpos_depth (by linarith) {obs}
  · rw [losIndicator_eq_false_iff]
    refine ⟨obs, Finset.mem_singleton_self obs, ?_⟩
    rw [isBlockedByObstacle_iff, inObstacleBox_iff, cameraImageCoords_fst, cameraImageCoords_snd,
      hfwd_x, hfwd_y, hfwd_z, hdist_fwd]
    simp [obs]
    norm_num

/-- Literal multiplicative compliance indicator $\mathbbm{1}_{\mathrm{min}} \in \{1, -\infty\}$
taking value $1$ when $r_{\mathrm{eff}} \ge r_{\min}$ and $\bot \in \mathrm{EReal}$ otherwise. -/
noncomputable def complianceIndicatorLiteral (rMin rEff : ℝ) : EReal :=
  if rMin ≤ rEff then (1 : EReal) else ⊥

theorem complianceIndicatorLiteral_def (rMin rEff : ℝ) :
    complianceIndicatorLiteral rMin rEff = if rMin ≤ rEff then (1 : EReal) else ⊥ := by rfl

/-- Under strictly interior physical handover timing $\tau_s = 10$, $\tau_{\mathrm{ce}} = 2$,
$\tau_{\mathrm{ho}} = 4$ ($0 < \tau_{\mathrm{ho}} < \tau_s - \tau_{\mathrm{ce}}$, leaving
positive data duration $\tau_{\mathrm{dt}} = 4 > 0$) and an outage target cell
($r_{\mathrm{curr}} = 0$) with QoS threshold $R_{\min} = 1 > 0$, `effectiveCapacity` equals $0$,
`stepScore` evaluates to $\bot$, while literal `EReal` multiplication evaluates
$0 \cdot (-\infty)$ to $0 \neq \bot$. -/
theorem penalty_zero_times_bot_interior_timing_counterexample :
    ((0 : ℝ) < 4 ∧ (4 : ℝ) < 10 - 2) ∧
    effectiveCapacity 10 2 4 0 (0 : Fin 2) 1 = 0 ∧
    stepScore (fun mPrev mCurr ↦ effectiveCapacity 10 2 4 0 mPrev mCurr)
      (fun _ _ ↦ 1) (0 : Fin 2) 1 = ⊥ ∧
    complianceIndicatorLiteral 1 (effectiveCapacity 10 2 4 0 (0 : Fin 2) 1) = ⊥ ∧
    ((effectiveCapacity 10 2 4 0 (0 : Fin 2) 1 : ℝ) : EReal) *
      complianceIndicatorLiteral 1 (effectiveCapacity 10 2 4 0 (0 : Fin 2) 1) = 0 ∧
    ((effectiveCapacity 10 2 4 0 (0 : Fin 2) 1 : ℝ) : EReal) *
      complianceIndicatorLiteral 1 (effectiveCapacity 10 2 4 0 (0 : Fin 2) 1) ≠ ⊥ := by
  have heff : effectiveCapacity 10 2 4 0 (0 : Fin 2) 1 = 0 := by
    rw [effectiveCapacity_def]
    ring
  have hstep : stepScore (fun mPrev mCurr ↦ effectiveCapacity 10 2 4 0 mPrev mCurr)
      (fun _ _ ↦ 1) (0 : Fin 2) 1 = ⊥ :=
    stepScore_of_lt (by rw [heff]; norm_num)
  have hind : complianceIndicatorLiteral 1 (effectiveCapacity 10 2 4 0 (0 : Fin 2) 1) = ⊥ := by
    rw [complianceIndicatorLiteral_def, heff, ite_eq_right_iff.mpr (by norm_num)]
  have hprod :
      ((effectiveCapacity 10 2 4 0 (0 : Fin 2) 1 : ℝ) : EReal) *
        complianceIndicatorLiteral 1 (effectiveCapacity 10 2 4 0 (0 : Fin 2) 1) = 0 := by
    rw [hind, heff, EReal.coe_zero, zero_mul]
  exact ⟨by norm_num, heff, hstep, hind, hprod, by rw [hprod]; exact EReal.zero_ne_bot⟩

/-- When $\tau_s = 10$, $\tau_{\mathrm{ce}} = 2$, $\tau_{\mathrm{ho}} = 8$,
$r_{\mathrm{curr}} = 5$, and a handover occurs ($m_{\mathrm{prev}} \neq m_{\mathrm{curr}}$),
the canonical `effectiveCapacity` equals $0 < R_{\min} = 1$, `stepScore` evaluates to $\bot$,
yet multiplying by $-\infty$ in `EReal` yields $0 \cdot (-\infty) = 0 \neq -\infty$. -/
theorem penalty_zero_times_bot_counterexample {M : ℕ} {mPrev mCurr : Fin M}
    (hho : mPrev ≠ mCurr) :
    effectiveCapacity 10 2 8 5 mPrev mCurr = 0 ∧
    ¬ ((1 : ℝ) ≤ effectiveCapacity 10 2 8 5 mPrev mCurr) ∧
    stepScore (effectiveCapacity 10 2 8 5) (fun _ _ ↦ 1) mPrev mCurr = ⊥ ∧
    complianceIndicatorLiteral 1 (effectiveCapacity 10 2 8 5 mPrev mCurr) = ⊥ ∧
    ((effectiveCapacity 10 2 8 5 mPrev mCurr : ℝ) : EReal) *
      complianceIndicatorLiteral 1 (effectiveCapacity 10 2 8 5 mPrev mCurr) = 0 ∧
    ((effectiveCapacity 10 2 8 5 mPrev mCurr : ℝ) : EReal) *
      complianceIndicatorLiteral 1 (effectiveCapacity 10 2 8 5 mPrev mCurr) ≠ ⊥ := by
  have heff : effectiveCapacity 10 2 8 5 mPrev mCurr = 0 := by
    rw [effectiveCapacity_def, handoverCostCoeff_def, handoverIndicator_of_ne hho]
    norm_num
  have hviol : ¬ ((1 : ℝ) ≤ effectiveCapacity 10 2 8 5 mPrev mCurr) := by
    rw [heff]
    norm_num
  have hstep : stepScore (effectiveCapacity 10 2 8 5) (fun _ _ ↦ 1) mPrev mCurr = ⊥ :=
    stepScore_of_lt (by rw [heff]; norm_num)
  have hind : complianceIndicatorLiteral 1 (effectiveCapacity 10 2 8 5 mPrev mCurr) = ⊥ := by
    rw [complianceIndicatorLiteral_def, ite_eq_right_iff.mpr fun h ↦ (hviol h).elim]
  have hprod :
      ((effectiveCapacity 10 2 8 5 mPrev mCurr : ℝ) : EReal) *
        complianceIndicatorLiteral 1 (effectiveCapacity 10 2 8 5 mPrev mCurr) = 0 := by
    rw [hind, heff, EReal.coe_zero, zero_mul]
  exact ⟨heff, hviol, hstep, hind, hprod, by rw [hprod]; exact EReal.zero_ne_bot⟩

/-- Concrete two-SBS instance (`0 ≠ 1` in `Fin 2`) witnessing zero effective capacity during
boundary handover and non-penalization under literal multiplication by `⊥ : EReal`. -/
theorem penalty_zero_times_bot_fin2_counterexample :
    effectiveCapacity 10 2 8 5 (0 : Fin 2) 1 = 0 ∧
    stepScore (effectiveCapacity 10 2 8 5) (fun _ _ ↦ 1) (0 : Fin 2) 1 = ⊥ ∧
    ((effectiveCapacity 10 2 8 5 (0 : Fin 2) 1 : ℝ) : EReal) *
      complianceIndicatorLiteral 1 (effectiveCapacity 10 2 8 5 (0 : Fin 2) 1) = 0 ∧
    ((effectiveCapacity 10 2 8 5 (0 : Fin 2) 1 : ℝ) : EReal) *
      complianceIndicatorLiteral 1 (effectiveCapacity 10 2 8 5 (0 : Fin 2) 1) ≠ ⊥ := by
  have h := penalty_zero_times_bot_counterexample (by decide : (0 : Fin 2) ≠ 1)
  exact ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end Papers.arxiv_2607_09795
