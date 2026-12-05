module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Abedi, Ahmed Badawy, Amr Mohamed,
   "Communication Security via Temporal Dependency", arXiv:2607.24578,
   https://arxiv.org/abs/2607.24578. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.24578/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Rayleigh Fading Channel and Outage-Based Packet Success Probability

Physical-layer channel model and outage-based packet success probability for a point-to-point
Rayleigh fading link with intentional interference, formalizing the general fading laws of
Section V-A of Mohsen Abedi, Ahmed Badawy, and Amr Mohamed, *Communication Security via Temporal
Dependency* (`arXiv:2607.24578v1`) under standard Lean axioms.

Alice transmits with total power $P$, allocating $\alpha P$ to the data signal and $(1 - \alpha) P$
to intentional interference transmitted from a separate antenna whose complex fading coefficient
$g \sim \mathcal{CN}(0, \Omega_{\mathrm{AN}})$ is statistically independent of the data
channel $h \sim \mathcal{CN}(0, \Omega)$. Both complex channel coefficients are modeled on
`Fin 2 → ℂ` via `TauCeti.Probability.properComplexGaussianMeasure`.

## Main declarations

* `targetRate`: target spectral efficiency $R_t = R_c \log_2 M_{\mathrm{mod}}$.
* `sinrThreshold`: capacity-outage SINR threshold $\nu(R_t) = 2^{R_t} - 1$.
* `powerSINR` and `channelSINR`: instantaneous received SINR
  $\gamma = \frac{\alpha P |h|^2}{(1 - \alpha) P |g|^2 + \sigma^2}$.
* `fadingCovMatrix` and `rayleighPairMeasure`: diagonal complex covariance
  $\mathrm{diag}(\Omega, \Omega_{\mathrm{AN}})$ and the joint proper complex Gaussian law
  $\mathcal{CN}(0, \mathrm{diag}(\Omega, \Omega_{\mathrm{AN}}))$ on `Fin 2 → ℂ`, together
  with Rayleigh envelope marginals and independent exponential squared-gain laws.
* `packetSuccessGeneral`, `measureReal_rayleighPairMeasure_channelSINR`, and
  `hasLaw_measureReal_channelSINR`: closed-form packet success probability
  $\mathbb{P}(\gamma > \nu(R_t))$ under independent Rayleigh fading.

## Source correspondence

* Section V-A, `\label{eq:SINRs}`: `channelSINR`, `powerSINR`, `channelSINR_eq_powerSINR`.
* Section V-A, `\label{eq:PtP_P_loss}`: `targetRate`, `sinrThreshold`, `fadingCovMatrix`,
  `rayleighPairMeasure`, `packetSuccessGeneral`, `measureReal_rayleighPairMeasure_channelSINR`,
  `hasLaw_measureReal_channelSINR`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_24578

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal ComplexOrder Matrix

/-! ### 1. Target Rate, SINR Threshold, and Channel SINR -/

section RateAndSINR

/-- Target spectral efficiency $R_t = R_c \log_2 M_{\mathrm{mod}}$ in bits per channel use, for
code rate $R_c$ and modulation order $M_{\mathrm{mod}}$. -/
def targetRate (Rc : ℝ) (Mmod : ℕ) : ℝ :=
  Rc * Real.logb 2 (Mmod : ℝ)

/-- Definitional unfolding of `targetRate`. -/
theorem targetRate_def (Rc : ℝ) (Mmod : ℕ) :
    targetRate Rc Mmod = Rc * Real.logb 2 (Mmod : ℝ) := (rfl)

@[simp, grind =] theorem targetRate_zero_left (Mmod : ℕ) : targetRate 0 Mmod = 0 := by
  simp [targetRate]

@[simp, grind =] theorem targetRate_one_right (Rc : ℝ) : targetRate Rc 1 = 0 := by
  simp [targetRate]

@[simp, grind =] theorem targetRate_two_right (Rc : ℝ) : targetRate Rc 2 = Rc := by
  rw [targetRate_def, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one]

/-- For a $2^k$-ary constellation ($M_{\mathrm{mod}} = 2^k$), the target rate equals
$R_c \cdot k$. -/
@[simp, grind =] theorem targetRate_two_pow (Rc : ℝ) (k : ℕ) :
    targetRate Rc (2 ^ k) = Rc * k := by
  rw [targetRate_def, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]

/-- Nonnegativity of `targetRate` for $R_c \ge 0$ and $M_{\mathrm{mod}} \ge 1$. -/
theorem targetRate_nonneg {Rc : ℝ} {Mmod : ℕ} (hRc : 0 ≤ Rc) (hM : 1 ≤ Mmod) :
    0 ≤ targetRate Rc Mmod := by
  rw [targetRate_def]
  exact mul_nonneg hRc (Real.logb_nonneg (b := 2) (by norm_num) (Nat.one_le_cast.mpr hM))

/-- Strict positivity of `targetRate` for $R_c > 0$ and $M_{\mathrm{mod}} \ge 2$. -/
theorem targetRate_pos {Rc : ℝ} {Mmod : ℕ} (hRc : 0 < Rc) (hM : 2 ≤ Mmod) :
    0 < targetRate Rc Mmod := by
  rw [targetRate_def]
  have hM' : (1 : ℝ) < (Mmod : ℝ) := Nat.one_lt_cast.mpr (Nat.lt_of_lt_of_le one_lt_two hM)
  exact mul_pos hRc (Real.logb_pos (b := 2) (by norm_num) hM')

/-- Monotonicity of `targetRate` in the code rate $R_c$ when $M_{\mathrm{mod}} \ge 1$. -/
theorem targetRate_mono_left {Rc₁ Rc₂ : ℝ} {Mmod : ℕ} (hRc : Rc₁ ≤ Rc₂) (hM : 1 ≤ Mmod) :
    targetRate Rc₁ Mmod ≤ targetRate Rc₂ Mmod := by
  rw [targetRate_def, targetRate_def]
  exact mul_le_mul_of_nonneg_right hRc
    (Real.logb_nonneg (b := 2) (by norm_num) (Nat.one_le_cast.mpr hM))

/-- Monotonicity of `targetRate` in $M_{\mathrm{mod}} \ge 1$ for $R_c \ge 0$. -/
theorem targetRate_mono_right {Rc : ℝ} {M₁ M₂ : ℕ} (hRc : 0 ≤ Rc) (hM₁ : 1 ≤ M₁)
    (hM : M₁ ≤ M₂) : targetRate Rc M₁ ≤ targetRate Rc M₂ := by
  rw [targetRate_def, targetRate_def]
  have hpos₁ : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hle : (M₁ : ℝ) ≤ (M₂ : ℝ) := Nat.cast_le.mpr hM
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) hpos₁ hle) hRc

/-- Outage SINR threshold $\nu(R_t) = 2^{R_t} - 1$ required to support target rate $R_t$. -/
def sinrThreshold (Rt : ℝ) : ℝ :=
  (2 : ℝ) ^ Rt - 1

/-- Definitional unfolding of `sinrThreshold`. -/
theorem sinrThreshold_def (Rt : ℝ) : sinrThreshold Rt = (2 : ℝ) ^ Rt - 1 := (rfl)

@[simp, grind =] theorem sinrThreshold_zero : sinrThreshold 0 = 0 := by norm_num [sinrThreshold]

@[simp, grind =] theorem sinrThreshold_one : sinrThreshold 1 = 1 := by norm_num [sinrThreshold]

@[simp, grind =] theorem sinrThreshold_two : sinrThreshold 2 = 3 := by norm_num [sinrThreshold]

@[simp, grind =] theorem sinrThreshold_add_one (Rt : ℝ) :
    sinrThreshold Rt + 1 = (2 : ℝ) ^ Rt := sub_add_cancel _ _

/-- Strict monotonicity of the SINR threshold $R_t \mapsto 2^{R_t} - 1$. -/
theorem strictMono_sinrThreshold : StrictMono sinrThreshold :=
  fun _ _ hab ↦ sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hab) 1

/-- Monotonicity of `sinrThreshold`. -/
theorem monotone_sinrThreshold : Monotone sinrThreshold :=
  strictMono_sinrThreshold.monotone

/-- Nonnegativity of `sinrThreshold` for $R_t \ge 0$. -/
theorem sinrThreshold_nonneg {Rt : ℝ} (hRt : 0 ≤ Rt) : 0 ≤ sinrThreshold Rt :=
  sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hRt)

@[simp] theorem sinrThreshold_nonneg_iff {Rt : ℝ} : 0 ≤ sinrThreshold Rt ↔ 0 ≤ Rt := by
  nth_rw 1 [← sinrThreshold_zero]
  exact strictMono_sinrThreshold.le_iff_le

/-- Strict positivity of `sinrThreshold` for $R_t > 0$. -/
theorem sinrThreshold_pos {Rt : ℝ} (hRt : 0 < Rt) : 0 < sinrThreshold Rt :=
  sub_pos.mpr (Real.one_lt_rpow (by norm_num) hRt)

@[simp] theorem sinrThreshold_pos_iff {Rt : ℝ} : 0 < sinrThreshold Rt ↔ 0 < Rt := by
  nth_rw 1 [← sinrThreshold_zero]
  exact strictMono_sinrThreshold.lt_iff_lt

/-- Continuity of `sinrThreshold`. -/
@[fun_prop] theorem continuous_sinrThreshold : Continuous sinrThreshold := by
  unfold sinrThreshold
  fun_prop

/-- Instantaneous received SINR in terms of squared channel gains $h_{\mathrm{sq}} = |h|^2$ and
$g_{\mathrm{sq}} = |g|^2$:
$\gamma = \frac{\alpha P h_{\mathrm{sq}}}{(1 - \alpha) P g_{\mathrm{sq}} + \sigma^2}$. -/
def powerSINR (α P σSq hSq gSq : ℝ) : ℝ :=
  (α * P * hSq) / ((1 - α) * P * gSq + σSq)

/-- Definitional unfolding of `powerSINR`. -/
theorem powerSINR_def (α P σSq hSq gSq : ℝ) :
    powerSINR α P σSq hSq gSq = (α * P * hSq) / ((1 - α) * P * gSq + σSq) := (rfl)

/-- Instantaneous received SINR for complex fading coefficients $h, g \in \mathbb{C}$, transmit
power $P$, power-allocation factor $\alpha$, and thermal noise power $\sigma^2$. -/
def channelSINR (α P σSq : ℝ) (h g : ℂ) : ℝ :=
  (α * P * ‖h‖ ^ 2) / ((1 - α) * P * ‖g‖ ^ 2 + σSq)

/-- Definitional unfolding of `channelSINR`. -/
theorem channelSINR_def (α P σSq : ℝ) (h g : ℂ) :
    channelSINR α P σSq h g = (α * P * ‖h‖ ^ 2) / ((1 - α) * P * ‖g‖ ^ 2 + σSq) := (rfl)

/-- `channelSINR` factors through `powerSINR` applied to $\|h\|^2$ and $\|g\|^2$. -/
theorem channelSINR_eq_powerSINR (α P σSq : ℝ) (h g : ℂ) :
    channelSINR α P σSq h g = powerSINR α P σSq (‖h‖ ^ 2) (‖g‖ ^ 2) := (rfl)

@[simp, grind =] theorem powerSINR_zero_signal (α P σSq gSq : ℝ) :
    powerSINR α P σSq 0 gSq = 0 := by simp [powerSINR]

@[simp, grind =] theorem channelSINR_zero_signal (α P σSq : ℝ) (g : ℂ) :
    channelSINR α P σSq 0 g = 0 := by simp [channelSINR]

@[simp, grind =] theorem powerSINR_one_alloc (P σSq hSq gSq : ℝ) :
    powerSINR 1 P σSq hSq gSq = P * hSq / σSq := by simp [powerSINR]

@[simp, grind =] theorem channelSINR_one_alloc (P σSq : ℝ) (h g : ℂ) :
    channelSINR 1 P σSq h g = P * ‖h‖ ^ 2 / σSq := by simp [channelSINR]

/-- Nonnegativity of `powerSINR` for physically valid power, allocation, noise, and gain values. -/
theorem powerSINR_nonneg {α P σSq hSq gSq : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hP : 0 ≤ P)
    (hσ : 0 ≤ σSq) (hh : 0 ≤ hSq) (hg : 0 ≤ gSq) :
    0 ≤ powerSINR α P σSq hSq gSq := by
  rw [powerSINR_def]
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  positivity

/-- Nonnegativity of `channelSINR` for $\alpha \in [0, 1]$, $P \ge 0$, and $\sigma^2 \ge 0$. -/
theorem channelSINR_nonneg {α P σSq : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hP : 0 ≤ P)
    (hσ : 0 ≤ σSq) (h g : ℂ) :
    0 ≤ channelSINR α P σSq h g :=
  powerSINR_nonneg hα0 hα1 hP hσ (sq_nonneg _) (sq_nonneg _)

/-- Phase invariance of `channelSINR` under independent unit-modulus rotations of $h$ and $g$. -/
theorem channelSINR_mul_unit (α P σSq : ℝ) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h g : ℂ) :
    channelSINR α P σSq (u * h) (v * g) = channelSINR α P σSq h g := by
  simp [channelSINR, hu, hv]

/-- When the interference-plus-noise denominator is strictly positive and $\alpha, P > 0$,
exceeding threshold $\nu$ is equivalent to a linear lower bound on $h_{\mathrm{sq}}$. -/
theorem lt_powerSINR_iff {ν α P σSq hSq gSq : ℝ} (hα : 0 < α) (hP : 0 < P)
    (hden : 0 < (1 - α) * P * gSq + σSq) :
    ν < powerSINR α P σSq hSq gSq ↔
      ν * σSq / (α * P) + ν * (1 - α) / α * gSq < hSq := by
  have hαP : 0 < α * P := mul_pos hα hP
  rw [powerSINR_def, lt_div_iff₀ hden, mul_comm (α * P) hSq, ← div_lt_iff₀ hαP]
  have hlin : ν * ((1 - α) * P * gSq + σSq) / (α * P) =
      ν * σSq / (α * P) + ν * (1 - α) / α * gSq := by
    field_simp [hα.ne', hP.ne']
    ring
  rw [hlin]

@[fun_prop] theorem measurable_powerSINR (α P σSq : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ powerSINR α P σSq p.1 p.2 := by
  unfold powerSINR
  fun_prop

@[fun_prop] theorem measurable_channelSINR (α P σSq : ℝ) :
    Measurable fun p : ℂ × ℂ ↦ channelSINR α P σSq p.1 p.2 := by
  unfold channelSINR
  fun_prop

end RateAndSINR

/-! ### 2. Joint Proper Complex Gaussian Fading Law -/

section RayleighPairMeasure

/-- Diagonal complex covariance matrix $\mathrm{diag}(\Omega_{\mathrm{sig}}, \Omega_{\mathrm{an}})$
for independent centered proper complex Gaussian data and intentional-interference channels. -/
def fadingCovMatrix (Ωsig Ωan : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((Ωsig : ℝ) : ℂ), ((Ωan : ℝ) : ℂ)]

/-- Definitional unfolding of `fadingCovMatrix`. -/
theorem fadingCovMatrix_def (Ωsig Ωan : ℝ) :
    fadingCovMatrix Ωsig Ωan = Matrix.diagonal ![((Ωsig : ℝ) : ℂ), ((Ωan : ℝ) : ℂ)] := (rfl)

@[simp, grind =] theorem fadingCovMatrix_zero_zero (Ωsig Ωan : ℝ) :
    fadingCovMatrix Ωsig Ωan 0 0 = (Ωsig : ℂ) := by simp [fadingCovMatrix]

@[simp, grind =] theorem fadingCovMatrix_one_one (Ωsig Ωan : ℝ) :
    fadingCovMatrix Ωsig Ωan 1 1 = (Ωan : ℂ) := by simp [fadingCovMatrix]

@[simp, grind =] theorem fadingCovMatrix_zero_one (Ωsig Ωan : ℝ) :
    fadingCovMatrix Ωsig Ωan 0 1 = 0 := by simp [fadingCovMatrix]

@[simp, grind =] theorem fadingCovMatrix_one_zero (Ωsig Ωan : ℝ) :
    fadingCovMatrix Ωsig Ωan 1 0 = 0 := by simp [fadingCovMatrix]

/-- `fadingCovMatrix Ωsig Ωan` is Hermitian positive semidefinite for $\Omega_{\mathrm{sig}} \ge 0$
and $\Omega_{\mathrm{an}} \ge 0$. -/
theorem posSemidef_fadingCovMatrix {Ωsig Ωan : ℝ} (hΩsig : 0 ≤ Ωsig) (hΩan : 0 ≤ Ωan) :
    (fadingCovMatrix Ωsig Ωan).PosSemidef := by
  rw [fadingCovMatrix_def, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> simp [Complex.zero_le_real, hΩsig, hΩan]

@[simp] theorem posSemidef_fadingCovMatrix_iff {Ωsig Ωan : ℝ} :
    (fadingCovMatrix Ωsig Ωan).PosSemidef ↔ 0 ≤ Ωsig ∧ 0 ≤ Ωan := by
  rw [fadingCovMatrix_def, Matrix.posSemidef_diagonal_iff, Fin.forall_fin_two]
  simp [Complex.zero_le_real]

/-- `fadingCovMatrix Ωsig Ωan` is strictly positive definite for $\Omega_{\mathrm{sig}} > 0$ and
$\Omega_{\mathrm{an}} > 0$. -/
theorem posDef_fadingCovMatrix {Ωsig Ωan : ℝ} (hΩsig : 0 < Ωsig) (hΩan : 0 < Ωan) :
    (fadingCovMatrix Ωsig Ωan).PosDef := by
  rw [fadingCovMatrix_def, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> simp [Complex.zero_lt_real, hΩsig, hΩan]

@[simp] theorem posDef_fadingCovMatrix_iff {Ωsig Ωan : ℝ} :
    (fadingCovMatrix Ωsig Ωan).PosDef ↔ 0 < Ωsig ∧ 0 < Ωan := by
  rw [fadingCovMatrix_def, Matrix.posDef_diagonal_iff, Fin.forall_fin_two]
  simp [Complex.zero_lt_real]

/-- Canonical joint proper complex Gaussian channel law
$\mathcal{CN}(0, \mathrm{diag}(\Omega_{\mathrm{sig}}, \Omega_{\mathrm{an}}))$ on `Fin 2 → ℂ`,
where coordinate `0` is the data channel $h$ and coordinate `1` is the co-located
intentional-interference channel $g$. -/
def rayleighPairMeasure (Ωsig Ωan : ℝ) : Measure (Fin 2 → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 (fadingCovMatrix Ωsig Ωan)

/-- Definitional unfolding of `rayleighPairMeasure`. -/
theorem rayleighPairMeasure_def (Ωsig Ωan : ℝ) :
    rayleighPairMeasure Ωsig Ωan =
      TauCeti.Probability.properComplexGaussianMeasure 0 (fadingCovMatrix Ωsig Ωan) := (rfl)

/-- `rayleighPairMeasure Ωsig Ωan` is a probability measure for all real parameters. -/
instance instIsProbabilityMeasureRayleighPairMeasure (Ωsig Ωan : ℝ) :
    IsProbabilityMeasure (rayleighPairMeasure Ωsig Ωan) := by
  rw [rayleighPairMeasure_def]
  infer_instance

private lemma indepFun_of_map {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} [IsFiniteMeasure μ]
    {T : α → β} (hT : AEMeasurable T μ) {f : β → γ} {g : β → δ}
    (hf : Measurable f) (hg : Measurable g) :
    IndepFun (f ∘ T) (g ∘ T) μ ↔ IndepFun f g (μ.map T) := by
  have hmapFinite : IsFiniteMeasure (μ.map T) := Measure.isFiniteMeasure_map μ T
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp_aemeasurable hT) (hg.comp_aemeasurable hT),
    indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable (hf.prodMk hg).aemeasurable hT,
    AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hT,
    AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hT]
  rfl

/-- Under `rayleighPairMeasure Ωsig Ωan` with $0 \le \Omega_{\mathrm{sig}}$ and
$0 \le \Omega_{\mathrm{an}}$, coordinates `z ↦ z 0` and `z ↦ z 1` are independent. -/
theorem indepFun_eval_rayleighPairMeasure {Ωsig Ωan : ℝ}
    (hΩsig : 0 ≤ Ωsig) (hΩan : 0 ≤ Ωan) :
    IndepFun (fun z : Fin 2 → ℂ ↦ z 0) (fun z : Fin 2 → ℂ ↦ z 1)
      (rayleighPairMeasure Ωsig Ωan) := by
  let C := fadingCovMatrix Ωsig Ωan
  have hC : C.PosSemidef := posSemidef_fadingCovMatrix hΩsig hΩan
  have hS : (TauCeti.Probability.complexGaussianRealCovariance C).PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C).2 hC
  let A : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.of fun i k ↦ if ![Sum.inl 0, Sum.inr 0] i = k then 1 else 0
  let B : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.of fun i k ↦ if ![Sum.inl 1, Sum.inr 1] i = k then 1 else 0
  have hcross : A * TauCeti.Probability.complexGaussianRealCovariance C * B.transpose = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, C, Matrix.mul_apply, Fintype.sum_sum_type]
  let μ := multivariateGaussian (TauCeti.complexToRealEuclidean (Fin 2) 0)
    (TauCeti.Probability.complexGaussianRealCovariance C)
  have hindAB : IndepFun (fun x ↦ A.toEuclideanLin x) (fun x ↦ B.toEuclideanLin x) μ :=
    (TauCeti.Probability.indepFun_matrix_multivariateGaussian_iff _ hS A B).2 hcross
  let recombine : EuclideanSpace ℝ (Fin 2) → ℂ := fun u ↦ (u 0 : ℂ) + (u 1 : ℂ) * Complex.I
  have hrec : Measurable recombine := by fun_prop
  have hind01 : IndepFun (fun x ↦ (TauCeti.complexToRealEuclidean (Fin 2)).symm x 0)
      (fun x ↦ (TauCeti.complexToRealEuclidean (Fin 2)).symm x 1) μ := by
    refine (hindAB.comp hrec hrec).congr (ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · have hA : (A.toEuclideanLin x).ofLp = A.mulVec x.ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A x
      simp [recombine, hA, A, TauCeti.complexToRealEuclidean_symm_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type]
    · have hB : (B.toEuclideanLin x).ofLp = B.mulVec x.ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) B x
      simp [recombine, hB, B, TauCeti.complexToRealEuclidean_symm_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type]
  rw [rayleighPairMeasure_def, TauCeti.Probability.properComplexGaussianMeasure_def]
  exact (indepFun_of_map (by fun_prop) (measurable_pi_apply 0) (measurable_pi_apply 1)).1 hind01

/-- On any probability space, if `fun ω ↦ ![h ω, g ω]` has law `rayleighPairMeasure Ωsig Ωan`
with $0 \le \Omega_{\mathrm{sig}}$ and $0 \le \Omega_{\mathrm{an}}$, then $h$ and $g$ are
statistically independent. -/
theorem indepFun_of_hasLaw_rayleighPairMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ₀ : Measure Ω₀} {h g : Ω₀ → ℂ} {Ωsig Ωan : ℝ}
    (hΩsig : 0 ≤ Ωsig) (hΩan : 0 ≤ Ωan)
    (hLaw : HasLaw (fun ω ↦ ![h ω, g ω]) (rayleighPairMeasure Ωsig Ωan) ℙ₀) :
    IndepFun h g ℙ₀ := by
  have hprob : IsProbabilityMeasure ℙ₀ := hLaw.isProbabilityMeasure
  have hind := indepFun_eval_rayleighPairMeasure hΩsig hΩan
  rw [← hLaw.map_eq] at hind
  exact (indepFun_of_map hLaw.aemeasurable (measurable_pi_apply 0) (measurable_pi_apply 1)).2 hind

/-- For $\Omega_{\mathrm{sig}} > 0$ and $\Omega_{\mathrm{an}} \ge 0$, the data-channel envelope
`z ↦ ‖z 0‖` follows the Rayleigh law `chiMeasure 2 (Real.sqrt (Ωsig / 2))`. -/
@[simp] theorem map_norm_zero_rayleighPairMeasure {Ωsig Ωan : ℝ}
    (hΩsig : 0 < Ωsig) (hΩan : 0 ≤ Ωan) :
    (rayleighPairMeasure Ωsig Ωan).map (fun z ↦ ‖z 0‖) =
      TauCeti.Probability.chiMeasure 2 (Real.sqrt (Ωsig / 2)) := by
  have hC := posSemidef_fadingCovMatrix hΩsig.le hΩan
  have h := TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure
    (0 : Fin 2 → ℂ) hC 0 (by simpa using hΩsig)
  simpa [rayleighPairMeasure_def] using h

/-- For $\Omega_{\mathrm{sig}} \ge 0$ and $\Omega_{\mathrm{an}} > 0$, the interference envelope
`z ↦ ‖z 1‖` follows the Rayleigh law `chiMeasure 2 (Real.sqrt (Ωan / 2))`. -/
@[simp] theorem map_norm_one_rayleighPairMeasure {Ωsig Ωan : ℝ}
    (hΩsig : 0 ≤ Ωsig) (hΩan : 0 < Ωan) :
    (rayleighPairMeasure Ωsig Ωan).map (fun z ↦ ‖z 1‖) =
      TauCeti.Probability.chiMeasure 2 (Real.sqrt (Ωan / 2)) := by
  have hC := posSemidef_fadingCovMatrix hΩsig hΩan.le
  have h := TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure
    (0 : Fin 2 → ℂ) hC 1 (by simpa using hΩan)
  simpa [rayleighPairMeasure_def] using h

/-- For $\Omega_{\mathrm{sig}} > 0$ and $\Omega_{\mathrm{an}} > 0$, the joint envelope pair
`z ↦ (‖z 0‖, ‖z 1‖)` has the product of their Rayleigh laws. -/
theorem map_norm_prod_rayleighPairMeasure {Ωsig Ωan : ℝ}
    (hΩsig : 0 < Ωsig) (hΩan : 0 < Ωan) :
    (rayleighPairMeasure Ωsig Ωan).map (fun z ↦ (‖z 0‖, ‖z 1‖)) =
      (TauCeti.Probability.chiMeasure 2 (Real.sqrt (Ωsig / 2))).prod
        (TauCeti.Probability.chiMeasure 2 (Real.sqrt (Ωan / 2))) := by
  have hind : IndepFun (fun z : Fin 2 → ℂ ↦ ‖z 0‖) (fun z : Fin 2 → ℂ ↦ ‖z 1‖)
      (rayleighPairMeasure Ωsig Ωan) :=
    (indepFun_eval_rayleighPairMeasure hΩsig.le hΩan.le).comp measurable_norm measurable_norm
  have hmap := hind.map_prod_eq_prod_map_map
    (measurable_norm.comp (measurable_pi_apply 0)).aemeasurable
    (measurable_norm.comp (measurable_pi_apply 1)).aemeasurable
  dsimp only [Function.comp_def] at hmap
  rw [hmap, map_norm_zero_rayleighPairMeasure hΩsig hΩan.le,
    map_norm_one_rayleighPairMeasure hΩsig.le hΩan]

/-- For $\Omega_{\mathrm{sig}} > 0$ and $\Omega_{\mathrm{an}} \ge 0$, `z ↦ ‖z 0‖ ^ 2` follows the
exponential law `expMeasure Ωsig⁻¹`. -/
@[simp] theorem map_norm_sq_zero_rayleighPairMeasure {Ωsig Ωan : ℝ}
    (hΩsig : 0 < Ωsig) (hΩan : 0 ≤ Ωan) :
    (rayleighPairMeasure Ωsig Ωan).map (fun z ↦ ‖z 0‖ ^ 2) = expMeasure Ωsig⁻¹ := by
  have hC := posSemidef_fadingCovMatrix hΩsig.le hΩan
  have h := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin 2 → ℂ) hC 0
  simp only [Pi.zero_apply, sub_zero, fadingCovMatrix_zero_zero, Complex.ofReal_re] at h
  rw [rayleighPairMeasure_def, h, TauCeti.Probability.expMeasure_map_const_mul hΩsig, one_div]

/-- For $\Omega_{\mathrm{sig}} \ge 0$ and $\Omega_{\mathrm{an}} > 0$, `z ↦ ‖z 1‖ ^ 2` follows the
exponential law `expMeasure Ωan⁻¹`. -/
@[simp] theorem map_norm_sq_one_rayleighPairMeasure {Ωsig Ωan : ℝ}
    (hΩsig : 0 ≤ Ωsig) (hΩan : 0 < Ωan) :
    (rayleighPairMeasure Ωsig Ωan).map (fun z ↦ ‖z 1‖ ^ 2) = expMeasure Ωan⁻¹ := by
  have hC := posSemidef_fadingCovMatrix hΩsig hΩan.le
  have h := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin 2 → ℂ) hC 1
  simp only [Pi.zero_apply, sub_zero, fadingCovMatrix_one_one, Complex.ofReal_re] at h
  rw [rayleighPairMeasure_def, h, TauCeti.Probability.expMeasure_map_const_mul hΩan, one_div]

/-- For $\Omega_{\mathrm{sig}} > 0$ and $\Omega_{\mathrm{an}} > 0$, the squared channel gains
`z ↦ (‖z 0‖ ^ 2, ‖z 1‖ ^ 2)` have joint pushforward law
`(expMeasure Ωsig⁻¹).prod (expMeasure Ωan⁻¹)`. -/
theorem map_norm_sq_prod_rayleighPairMeasure {Ωsig Ωan : ℝ}
    (hΩsig : 0 < Ωsig) (hΩan : 0 < Ωan) :
    (rayleighPairMeasure Ωsig Ωan).map (fun z ↦ (‖z 0‖ ^ 2, ‖z 1‖ ^ 2)) =
      (expMeasure Ωsig⁻¹).prod (expMeasure Ωan⁻¹) := by
  have hsq : Measurable fun w : ℂ ↦ ‖w‖ ^ 2 := by fun_prop
  have hind : IndepFun (fun z : Fin 2 → ℂ ↦ ‖z 0‖ ^ 2) (fun z : Fin 2 → ℂ ↦ ‖z 1‖ ^ 2)
      (rayleighPairMeasure Ωsig Ωan) :=
    (indepFun_eval_rayleighPairMeasure hΩsig.le hΩan.le).comp hsq hsq
  have hmap := hind.map_prod_eq_prod_map_map
    (hsq.comp (measurable_pi_apply 0)).aemeasurable
    (hsq.comp (measurable_pi_apply 1)).aemeasurable
  dsimp only [Function.comp_def] at hmap
  rw [hmap, map_norm_sq_zero_rayleighPairMeasure hΩsig hΩan.le,
    map_norm_sq_one_rayleighPairMeasure hΩsig.le hΩan]

end RayleighPairMeasure

/-! ### 3. Exact Closed-Form Packet Success Probability -/

section PacketSuccessGeneral

/-- Closed-form packet success probability $\mathbb{P}(\gamma > \nu(R_t))$ for a Rayleigh fading
link with signal mean power $\Omega_{\mathrm{sig}}$, intentional-interference mean power
$\Omega_{\mathrm{an}}$, transmit power $P$, power split $\alpha$, thermal noise $\sigma^2$, and
target rate $R_t$. -/
def packetSuccessGeneral (α P Ωsig Ωan σSq Rt : ℝ) : ℝ :=
  Real.exp (- (sinrThreshold Rt * σSq) / (α * P * Ωsig)) /
    (1 + (sinrThreshold Rt * (1 - α) * Ωan) / (α * Ωsig))

/-- Definitional unfolding of `packetSuccessGeneral`. -/
theorem packetSuccessGeneral_def (α P Ωsig Ωan σSq Rt : ℝ) :
    packetSuccessGeneral α P Ωsig Ωan σSq Rt =
      Real.exp (- (sinrThreshold Rt * σSq) / (α * P * Ωsig)) /
        (1 + (sinrThreshold Rt * (1 - α) * Ωan) / (α * Ωsig)) := (rfl)

@[simp, grind =] theorem packetSuccessGeneral_one_alloc (P Ωsig Ωan σSq Rt : ℝ) :
    packetSuccessGeneral 1 P Ωsig Ωan σSq Rt =
      Real.exp (- (sinrThreshold Rt * σSq) / (P * Ωsig)) := by simp [packetSuccessGeneral]

/-- At zero target rate $R_t = 0$, `packetSuccessGeneral` equals $1$. -/
theorem packetSuccessGeneral_zero_rate (α P Ωsig Ωan σSq : ℝ) :
    packetSuccessGeneral α P Ωsig Ωan σSq 0 = 1 := by simp [packetSuccessGeneral]

/-- Strict positivity of `packetSuccessGeneral` for $\alpha \in (0, 1]$,
$\Omega_{\mathrm{sig}} > 0$, $\Omega_{\mathrm{an}} \ge 0$, and $R_t \ge 0$. -/
theorem packetSuccessGeneral_pos {α Ωsig Ωan : ℝ} (P σSq : ℝ) {Rt : ℝ}
    (hα : α ∈ Ioc 0 1) (hΩsig : 0 < Ωsig) (hΩan : 0 ≤ Ωan) (hRt : 0 ≤ Rt) :
    0 < packetSuccessGeneral α P Ωsig Ωan σSq Rt := by
  rw [packetSuccessGeneral_def]
  have hν : 0 ≤ sinrThreshold Rt := sinrThreshold_nonneg hRt
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hαPos : 0 < α := hα.1
  exact div_pos (Real.exp_pos _) (by positivity)

private lemma measureReal_expMeasure_prod_affine_lt {r₁ r₂ a b : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((expMeasure r₁).prod (expMeasure r₂)).real { p : ℝ × ℝ | a + b * p.2 < p.1 } =
      Real.exp (-(r₁ * a)) * (r₂ / (r₂ + r₁ * b)) := by
  have hprob₁ : IsProbabilityMeasure (expMeasure r₁) := isProbabilityMeasure_expMeasure hr₁
  have hprob₂ : IsProbabilityMeasure (expMeasure r₂) := isProbabilityMeasure_expMeasure hr₂
  let E : Set (ℝ × ℝ) := { p : ℝ × ℝ | a + b * p.2 < p.1 }
  have hE : MeasurableSet E :=
    measurableSet_lt (measurable_const.add (measurable_const.mul measurable_snd)) measurable_fst
  let g : ℝ → ℝ := fun y ↦ Real.exp (-(r₁ * a)) * Real.exp ((-(r₁ * b)) * y)
  have htr : -(r₁ * b) < r₂ := (neg_nonpos.mpr (mul_nonneg hr₁.le hb)).trans_lt hr₂
  have hg_int : Integrable g (expMeasure r₂) :=
    ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr₂).2 htr).const_mul _
  have hg_nn : 0 ≤ᵐ[expMeasure r₂] g :=
    ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hl : ∫⁻ y, expMeasure r₁ ((fun x : ℝ ↦ (x, y)) ⁻¹' E) ∂expMeasure r₂ =
      ∫⁻ y, ENNReal.ofReal (g y) ∂expMeasure r₂ := by
    refine lintegral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r₂] with y hy
    have hsec_eq : (fun x : ℝ ↦ (x, y)) ⁻¹' E = Ioi (a + b * y) := rfl
    have haby : 0 ≤ a + b * y := add_nonneg ha (mul_nonneg hb hy.le)
    rw [hsec_eq, TauCeti.Probability.measure_Ioi_expMeasure hr₁ (a + b * y), ite_eq_left haby]
    congr 1
    simp only [g, ← Real.exp_add]
    congr 1
    ring
  have hprod_eq : ((expMeasure r₁).prod (expMeasure r₂)) E =
      ENNReal.ofReal (∫ y, g y ∂expMeasure r₂) := by
    rw [Measure.prod_apply_symm hE, hl, ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
  rw [measureReal_def, hprod_eq, ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nn)]
  calc
    ∫ y, g y ∂expMeasure r₂
        = Real.exp (-(r₁ * a)) * mgf id (expMeasure r₂) (-(r₁ * b)) := by
      simp only [g, mgf, id_eq, integral_const_mul]
    _ = Real.exp (-(r₁ * a)) * (r₂ / (r₂ + r₁ * b)) := by
      rw [TauCeti.Probability.mgf_id_expMeasure hr₂ htr, sub_neg_eq_add]

/-- Product-exponential packet success probability theorem for independent squared channel gains
$(h_{\mathrm{sq}}, g_{\mathrm{sq}}) \sim
  \mathrm{Exp}(\Omega_{\mathrm{sig}}^{-1}) \otimes \mathrm{Exp}(\Omega_{\mathrm{an}}^{-1})$. -/
theorem measureReal_expMeasure_prod_powerSINR {α P Ωsig Ωan σSq Rt : ℝ}
    (hP : 0 < P) (hα : α ∈ Ioc 0 1) (hΩsig : 0 < Ωsig) (hΩan : 0 < Ωan)
    (hσ : 0 ≤ σSq) (hRt : 0 ≤ Rt) (hden : 0 < σSq ∨ α < 1) :
    ((expMeasure Ωsig⁻¹).prod (expMeasure Ωan⁻¹)).real
        { p : ℝ × ℝ | sinrThreshold Rt < powerSINR α P σSq p.1 p.2 } =
      packetSuccessGeneral α P Ωsig Ωan σSq Rt := by
  have hr₁ : 0 < Ωsig⁻¹ := inv_pos.mpr hΩsig
  have hr₂ : 0 < Ωan⁻¹ := inv_pos.mpr hΩan
  have hprob₁ : IsProbabilityMeasure (expMeasure Ωsig⁻¹) := isProbabilityMeasure_expMeasure hr₁
  have hprob₂ : IsProbabilityMeasure (expMeasure Ωan⁻¹) := isProbabilityMeasure_expMeasure hr₂
  have hα0 : 0 < α := hα.1
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hν : 0 ≤ sinrThreshold Rt := sinrThreshold_nonneg hRt
  let a : ℝ := sinrThreshold Rt * σSq / (α * P)
  let b : ℝ := sinrThreshold Rt * (1 - α) / α
  have hae : ∀ᵐ p : ℝ × ℝ ∂(expMeasure Ωsig⁻¹).prod (expMeasure Ωan⁻¹), 0 < p.2 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (TauCeti.Probability.ae_pos_expMeasure Ωan⁻¹)
  have hcongr : ({ p : ℝ × ℝ | sinrThreshold Rt < powerSINR α P σSq p.1 p.2 } : Set (ℝ × ℝ))
      =ᵐ[(expMeasure Ωsig⁻¹).prod (expMeasure Ωan⁻¹)]
      { p : ℝ × ℝ | a + b * p.2 < p.1 } := by
    filter_upwards [hae] with p hp2
    have hden_p : 0 < (1 - α) * P * p.2 + σSq := by
      rcases hden with hσpos | hαlt
      · linarith [mul_nonneg (mul_nonneg h1α hP.le) hp2.le]
      · linarith [mul_pos (mul_pos (sub_pos.mpr hαlt) hP) hp2]
    exact lt_powerSINR_iff hα0 hP hden_p
  rw [measureReal_congr hcongr,
    measureReal_expMeasure_prod_affine_lt hr₁ hr₂ (by positivity) (by positivity),
    packetSuccessGeneral_def]
  have hexp : -(Ωsig⁻¹ * a) = -(sinrThreshold Rt * σSq) / (α * P * Ωsig) := by
    simp only [a]
    field_simp [hΩsig.ne', hα0.ne', hP.ne']
  have hrat : Ωan⁻¹ / (Ωan⁻¹ + Ωsig⁻¹ * b) =
      1 / (1 + sinrThreshold Rt * (1 - α) * Ωan / (α * Ωsig)) := by
    simp only [b]
    field_simp [hΩsig.ne', hΩan.ne', hα0.ne']
  rw [hexp, hrat, mul_one_div]

/-- Exact packet success probability under the canonical joint proper complex Gaussian fading
measure `rayleighPairMeasure Ωsig Ωan` for $P > 0$, $\alpha \in (0, 1]$,
$\Omega_{\mathrm{sig}} > 0$, $\Omega_{\mathrm{an}} > 0$, $\sigma^2 \ge 0$, $R_t \ge 0$, and
$0 < \sigma^2 \lor \alpha < 1$. -/
theorem measureReal_rayleighPairMeasure_channelSINR {α P Ωsig Ωan σSq Rt : ℝ}
    (hP : 0 < P) (hα : α ∈ Ioc 0 1) (hΩsig : 0 < Ωsig) (hΩan : 0 < Ωan)
    (hσ : 0 ≤ σSq) (hRt : 0 ≤ Rt) (hden : 0 < σSq ∨ α < 1) :
    (rayleighPairMeasure Ωsig Ωan).real
        { z : Fin 2 → ℂ | sinrThreshold Rt < channelSINR α P σSq (z 0) (z 1) } =
      packetSuccessGeneral α P Ωsig Ωan σSq Rt := by
  let S : Set (ℝ × ℝ) := { p : ℝ × ℝ | sinrThreshold Rt < powerSINR α P σSq p.1 p.2 }
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_powerSINR α P σSq)
  have hpre : { z : Fin 2 → ℂ | sinrThreshold Rt < channelSINR α P σSq (z 0) (z 1) } =
      (fun z : Fin 2 → ℂ ↦ (‖z 0‖ ^ 2, ‖z 1‖ ^ 2)) ⁻¹' S := rfl
  rw [hpre, ← map_measureReal_apply (by fun_prop) hS,
    map_norm_sq_prod_rayleighPairMeasure hΩsig hΩan,
    measureReal_expMeasure_prod_powerSINR hP hα hΩsig hΩan hσ hRt hden]

/-- Exact packet success probability under positive receiver thermal noise power $\sigma^2 > 0$
for all $\alpha \in (0, 1]$. -/
theorem measureReal_rayleighPairMeasure_channelSINR_of_noise_pos {α P Ωsig Ωan σSq Rt : ℝ}
    (hP : 0 < P) (hα : α ∈ Ioc 0 1) (hΩsig : 0 < Ωsig) (hΩan : 0 < Ωan)
    (hσ : 0 < σSq) (hRt : 0 ≤ Rt) :
    (rayleighPairMeasure Ωsig Ωan).real
        { z : Fin 2 → ℂ | sinrThreshold Rt < channelSINR α P σSq (z 0) (z 1) } =
      packetSuccessGeneral α P Ωsig Ωan σSq Rt :=
  measureReal_rayleighPairMeasure_channelSINR hP hα hΩsig hΩan hσ.le hRt (Or.inl hσ)

/-- Exact packet success probability under active intentional interference $\alpha \in (0, 1)$
for all nonnegative noise levels $\sigma^2 \ge 0$ (including noiseless SIR $\sigma^2 = 0$). -/
theorem measureReal_rayleighPairMeasure_channelSINR_of_alloc_lt_one {α P Ωsig Ωan σSq Rt : ℝ}
    (hP : 0 < P) (hα : α ∈ Ioo 0 1) (hΩsig : 0 < Ωsig) (hΩan : 0 < Ωan)
    (hσ : 0 ≤ σSq) (hRt : 0 ≤ Rt) :
    (rayleighPairMeasure Ωsig Ωan).real
        { z : Fin 2 → ℂ | sinrThreshold Rt < channelSINR α P σSq (z 0) (z 1) } =
      packetSuccessGeneral α P Ωsig Ωan σSq Rt :=
  measureReal_rayleighPairMeasure_channelSINR hP ⟨hα.1, hα.2.le⟩ hΩsig hΩan hσ hRt (Or.inr hα.2)

/-- Sharpness of the denominator positivity guard: `channelSINR` reproduces
`packetSuccessGeneral` if and only if $0 < \sigma^2 \lor \alpha < 1$ (excluding only the
simultaneous $\alpha = 1, \sigma^2 = 0$ point where division by zero occurs). -/
theorem measureReal_rayleighPairMeasure_channelSINR_iff {α P Ωsig Ωan σSq Rt : ℝ}
    (hP : 0 < P) (hα : α ∈ Ioc 0 1) (hΩsig : 0 < Ωsig) (hΩan : 0 < Ωan)
    (hσ : 0 ≤ σSq) (hRt : 0 ≤ Rt) :
    (rayleighPairMeasure Ωsig Ωan).real
        { z : Fin 2 → ℂ | sinrThreshold Rt < channelSINR α P σSq (z 0) (z 1) } =
      packetSuccessGeneral α P Ωsig Ωan σSq Rt ↔ 0 < σSq ∨ α < 1 := by
  refine ⟨fun heq ↦ ?_, measureReal_rayleighPairMeasure_channelSINR hP hα hΩsig hΩan hσ hRt⟩
  by_contra! hnot
  have hσ0 : σSq = 0 := le_antisymm hnot.1 hσ
  have hα1 : α = 1 := le_antisymm hα.2 hnot.2
  subst hσ0 hα1
  have hset : ({ z : Fin 2 → ℂ | sinrThreshold Rt < channelSINR 1 P 0 (z 0) (z 1) } :
      Set (Fin 2 → ℂ)) = ∅ := by
    ext z
    simp [channelSINR, not_lt.mpr (sinrThreshold_nonneg hRt)]
  rw [hset, measureReal_empty, packetSuccessGeneral_one_alloc] at heq
  simp at heq

/-- Arbitrary probability-space form of the packet success formula: for any complex random
variables $h, g : \Omega_0 \to \mathbb{C}$ on $(\Omega_0, \mathbb{P}_0)$ whose joint pair
`fun ω ↦ ![h ω, g ω]` has law `rayleighPairMeasure Ωsig Ωan`. -/
theorem hasLaw_measureReal_channelSINR {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ₀ : Measure Ω₀} {h g : Ω₀ → ℂ}
    {α P Ωsig Ωan σSq Rt : ℝ}
    (hLaw : HasLaw (fun ω ↦ ![h ω, g ω]) (rayleighPairMeasure Ωsig Ωan) ℙ₀)
    (hP : 0 < P) (hα : α ∈ Ioc 0 1) (hΩsig : 0 < Ωsig) (hΩan : 0 < Ωan)
    (hσ : 0 ≤ σSq) (hRt : 0 ≤ Rt) (hden : 0 < σSq ∨ α < 1) :
    ℙ₀.real { ω : Ω₀ | sinrThreshold Rt < channelSINR α P σSq (h ω) (g ω) } =
      packetSuccessGeneral α P Ωsig Ωan σSq Rt := by
  let E : Set (Fin 2 → ℂ) :=
    { z : Fin 2 → ℂ | sinrThreshold Rt < channelSINR α P σSq (z 0) (z 1) }
  have hmeas : Measurable fun z : Fin 2 → ℂ ↦ channelSINR α P σSq (z 0) (z 1) := by
    unfold channelSINR
    fun_prop
  have hE : MeasurableSet E := measurableSet_lt measurable_const hmeas
  have hpre : { ω : Ω₀ | sinrThreshold Rt < channelSINR α P σSq (h ω) (g ω) } =
      (fun ω ↦ ![h ω, g ω]) ⁻¹' E := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hLaw.aemeasurable hE, hLaw.map_eq,
    measureReal_rayleighPairMeasure_channelSINR hP hα hΩsig hΩan hσ hRt hden]

/-- Thermal-noise specialization ($\sigma^2 > 0$) of `hasLaw_measureReal_channelSINR` on an
arbitrary measurable space $(\Omega_0, \mathbb{P}_0)$ for all $\alpha \in (0, 1]$. -/
theorem hasLaw_measureReal_channelSINR_of_noise_pos {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ₀ : Measure Ω₀} {h g : Ω₀ → ℂ}
    {α P Ωsig Ωan σSq Rt : ℝ}
    (hLaw : HasLaw (fun ω ↦ ![h ω, g ω]) (rayleighPairMeasure Ωsig Ωan) ℙ₀)
    (hP : 0 < P) (hα : α ∈ Ioc 0 1) (hΩsig : 0 < Ωsig) (hΩan : 0 < Ωan)
    (hσ : 0 < σSq) (hRt : 0 ≤ Rt) :
    ℙ₀.real { ω : Ω₀ | sinrThreshold Rt < channelSINR α P σSq (h ω) (g ω) } =
      packetSuccessGeneral α P Ωsig Ωan σSq Rt :=
  hasLaw_measureReal_channelSINR hLaw hP hα hΩsig hΩan hσ.le hRt (Or.inl hσ)

/-- Independent-marginal form of the packet success formula on an arbitrary probability space for
independent $h, g : \Omega_0 \to \mathbb{C}$ whose squared moduli follow
$\mathrm{Exp}(\Omega_{\mathrm{sig}}^{-1})$ and $\mathrm{Exp}(\Omega_{\mathrm{an}}^{-1})$. -/
theorem indepFun_hasLaw_expMeasure_channelSINR {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ℙ₀ : Measure Ω₀} [IsProbabilityMeasure ℙ₀] {h g : Ω₀ → ℂ}
    {α P Ωsig Ωan σSq Rt : ℝ}
    (hind : IndepFun h g ℙ₀)
    (hh : HasLaw (fun ω ↦ ‖h ω‖ ^ 2) (expMeasure Ωsig⁻¹) ℙ₀)
    (hg : HasLaw (fun ω ↦ ‖g ω‖ ^ 2) (expMeasure Ωan⁻¹) ℙ₀)
    (hP : 0 < P) (hα : α ∈ Ioc 0 1) (hΩsig : 0 < Ωsig) (hΩan : 0 < Ωan)
    (hσ : 0 ≤ σSq) (hRt : 0 ≤ Rt) (hden : 0 < σSq ∨ α < 1) :
    ℙ₀.real { ω : Ω₀ | sinrThreshold Rt < channelSINR α P σSq (h ω) (g ω) } =
      packetSuccessGeneral α P Ωsig Ωan σSq Rt := by
  have hsq : Measurable fun w : ℂ ↦ ‖w‖ ^ 2 := by fun_prop
  have hPair : HasLaw (fun ω ↦ (‖h ω‖ ^ 2, ‖g ω‖ ^ 2))
      ((expMeasure Ωsig⁻¹).prod (expMeasure Ωan⁻¹)) ℙ₀ := (hind.comp hsq hsq).hasLaw_prod hh hg
  let S : Set (ℝ × ℝ) := { p : ℝ × ℝ | sinrThreshold Rt < powerSINR α P σSq p.1 p.2 }
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_powerSINR α P σSq)
  have hpre : { ω : Ω₀ | sinrThreshold Rt < channelSINR α P σSq (h ω) (g ω) } =
      (fun ω ↦ (‖h ω‖ ^ 2, ‖g ω‖ ^ 2)) ⁻¹' S := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hPair.aemeasurable hS, hPair.map_eq,
    measureReal_expMeasure_prod_powerSINR hP hα hΩsig hΩan hσ hRt hden]

end PacketSuccessGeneral

end Papers.arxiv_2607_24578

end
