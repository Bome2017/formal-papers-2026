module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Zayyani, Felipe A. P. de Figueiredo,
   "Fluid Antenna Multiple Access for Noise Modulation", arXiv:2608.30104 (v1),
   https://arxiv.org/abs/2608.30104v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gamma
public import PaperLib.Analysis.RadonTransform.BesselZero
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Signal and Spatial Channel Model for Two-Level NoiseMod-FAMA

This module formalizes Section II of Zayyani and de Figueiredo
(`arXiv:2608.30104v1`): the two-level noise modulation (NoiseMod) power parameterization,
the multi-user co-channel received sample and conditional variance model, the finite-sample
energy statistic and its Gamma distribution under complex Gaussian sampling, and the
Jakes-correlated integer-$\mu$ $\kappa$-$\mu$ joint spatial channel benchmark.

## Main declarations

* `noiseModLowLevel`, `noiseModHighLevel`, `noiseModLevel`: two-level NoiseMod transmit
  variances parameterized by average variance $\bar P_u$ and variance ratio $\alpha > 1$.
* `aggregateInterference`, `totalNoiseInterference`, `receivedVariance`: instantaneous
  bit-state-aware aggregate interference $J_k$, noise-plus-interference $C_k$, and received
  variance $V_{b,k}$ at port $k$.
* `sampleEnergyStat`, `iidComplexGaussianMeasure`, `hasLaw_normalizedEnergy_gammaMeasure`:
  finite-sample energy statistic $T = \frac{1}{N_s}\sum_{n=1}^{N_s}|Y_n|^2$ and its exact
  $\mathrm{Gamma}(N_s, 1)$ distribution under $Y_n \stackrel{\text{i.i.d.}}{\sim}
  \mathcal{CN}(0, V_b)$.
* `jakesCorrelationMatrix`, `jakesCorrelationMatrix_posSemidef`: full pairwise Jakes spatial
  correlation matrix $[\mathbf R]_{k\ell} = J_0(2\pi(k-\ell)W/(N_p-1))$ and its positive
  semidefiniteness proved via the Jacobi--Anger integral representation.
* `kappaMuScatterVar`, `kappaMuDominantAmp`, `kappaMuJointPower`, `kappaMuJointMeasure`:
  integer-$\mu$ $\kappa$-$\mu$ joint correlated channel benchmark.

## Source correspondence

* `fama_noisemod_fama_journal.tex`:
  - `\label{eq:levels}`: `noiseModLowLevel`, `noiseModHighLevel`, `noiseMod_mean_level`,
    `noiseMod_level_ratio`.
  - `\label{eq:rx}`, `\label{eq:Vb}`: `receivedSample`,
    `aggregateInterference`, `totalNoiseInterference`, `receivedVariance`.
  - `\label{eq:gamma_stat}`: `sampleEnergyStat`, `hasLaw_normalizedEnergy_gammaMeasure`.
  - `\label{eq:jakes}`, `\label{eq:kmu_joint}`: `jakesCorrelationMatrix`,
    `jakesCorrelationMatrix_posSemidef`, `kappaMuJointPower`, `kappaMuJointMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2608_30104

/-! ### Two-level NoiseMod power levels -/

/-- Low-state transmit variance `P_{u,0} = 2 * Pbar / (1 + α)` for two-level NoiseMod
with average transmit variance `Pbar` and variance ratio `α > 1`. -/
def noiseModLowLevel (Pbar α : ℝ) : ℝ :=
  2 * Pbar / (1 + α)

/-- Unfolding lemma for `noiseModLowLevel`. -/
theorem noiseModLowLevel_def (Pbar α : ℝ) :
    noiseModLowLevel Pbar α = 2 * Pbar / (1 + α) := by
  rfl

/-- High-state transmit variance `P_{u,1} = α * P_{u,0}` for two-level NoiseMod. -/
def noiseModHighLevel (Pbar α : ℝ) : ℝ :=
  α * noiseModLowLevel Pbar α

/-- Unfolding lemma for `noiseModHighLevel`. -/
theorem noiseModHighLevel_def (Pbar α : ℝ) :
    noiseModHighLevel Pbar α = α * noiseModLowLevel Pbar α := by
  rfl

/-- Bit-indexed transmit variance `P_{u,b}` for `b : Bool`. -/
def noiseModLevel (Pbar α : ℝ) (b : Bool) : ℝ :=
  cond b (noiseModHighLevel Pbar α) (noiseModLowLevel Pbar α)

/-- Unfolding lemma for `noiseModLevel`. -/
theorem noiseModLevel_def (Pbar α : ℝ) (b : Bool) :
    noiseModLevel Pbar α b = cond b (noiseModHighLevel Pbar α) (noiseModLowLevel Pbar α) := by
  rfl

@[simp]
theorem noiseModLevel_false (Pbar α : ℝ) :
    noiseModLevel Pbar α false = noiseModLowLevel Pbar α := by
  rfl

@[simp]
theorem noiseModLevel_true (Pbar α : ℝ) :
    noiseModLevel Pbar α true = noiseModHighLevel Pbar α := by
  rfl

/-- Equiprobable average transmit variance equals `Pbar` whenever `1 + α ≠ 0`. -/
theorem noiseMod_mean_level {Pbar α : ℝ} (hα : 1 + α ≠ 0) :
    (noiseModLowLevel Pbar α + noiseModHighLevel Pbar α) / 2 = Pbar := by
  rw [noiseModHighLevel_def, noiseModLowLevel_def]
  field_simp [hα]

/-- High-to-low variance ratio equals `α` for nonzero `Pbar` and `1 + α ≠ 0`. -/
theorem noiseMod_level_ratio {Pbar α : ℝ} (hP : Pbar ≠ 0) (hα : 1 + α ≠ 0) :
    noiseModHighLevel Pbar α / noiseModLowLevel Pbar α = α := by
  rw [noiseModHighLevel_def, noiseModLowLevel_def]
  have h0 : 2 * Pbar / (1 + α) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hP) hα
  exact mul_div_cancel_right₀ α h0

/-- The low-state variance is strictly positive when `0 < Pbar` and `1 < α`. -/
theorem noiseModLowLevel_pos {Pbar α : ℝ} (hP : 0 < Pbar) (hα : 1 < α) :
    0 < noiseModLowLevel Pbar α := by
  rw [noiseModLowLevel_def]
  exact div_pos (by linarith) (by linarith)

/-- The high-state variance is strictly positive when `0 < Pbar` and `1 < α`. -/
theorem noiseModHighLevel_pos {Pbar α : ℝ} (hP : 0 < Pbar) (hα : 1 < α) :
    0 < noiseModHighLevel Pbar α := by
  rw [noiseModHighLevel_def]
  exact mul_pos (by linarith) (noiseModLowLevel_pos hP hα)

/-- Strict level ordering `P_{u,0} < P_{u,1}` when `0 < Pbar` and `1 < α`. -/
theorem noiseModLowLevel_lt_highLevel {Pbar α : ℝ} (hP : 0 < Pbar) (hα : 1 < α) :
    noiseModLowLevel Pbar α < noiseModHighLevel Pbar α := by
  rw [noiseModHighLevel_def]
  nlinarith [noiseModLowLevel_pos hP hα]

/-! ### Co-channel received signal and bit-state-aware variance model -/

/-- Instantaneous channel power gain `|h|^2` for a complex baseband gain `h : ℂ`. -/
def channelGain (h : ℂ) : ℝ :=
  Complex.normSq h

/-- Unfolding lemma for `channelGain`. -/
theorem channelGain_def (h : ℂ) : channelGain h = Complex.normSq h := by
  rfl

theorem channelGain_nonneg (h : ℂ) : 0 ≤ channelGain h :=
  Complex.normSq_nonneg h

/-- Received complex baseband sample at a fluid-antenna port for desired symbol `xD`,
interferer symbols `xI`, channel gains `h, g`, and thermal noise `w`. -/
def receivedSample {ι : Type*} (h : ℂ) (xD : ℂ) (g : ι → ℂ) (xI : ι → ℂ)
    (w : ℂ) (s : Finset ι) : ℂ :=
  h * xD + (∑ i ∈ s, g i * xI i) + w

/-- Unfolding lemma for `receivedSample`. -/
theorem receivedSample_def {ι : Type*} (h : ℂ) (xD : ℂ) (g : ι → ℂ) (xI : ι → ℂ)
    (w : ℂ) (s : Finset ι) :
    receivedSample h xD g xI w s = h * xD + (∑ i ∈ s, g i * xI i) + w := by
  rfl

/-- Instantaneous bit-state-aware aggregate interference variance
`J_k = ∑_{i ∈ s} P_{i, B_i} G_{i,k}`. -/
def aggregateInterference {ι : Type*} (P : ι → Bool → ℝ) (B : ι → Bool)
    (G : ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ i ∈ s, P i (B i) * G i

/-- Unfolding lemma for `aggregateInterference`. -/
theorem aggregateInterference_def {ι : Type*} (P : ι → Bool → ℝ) (B : ι → Bool)
    (G : ι → ℝ) (s : Finset ι) :
    aggregateInterference P B G s = ∑ i ∈ s, P i (B i) * G i := by
  rfl

/-- Nonnegativity of `aggregateInterference` when transmit powers and channel gains are
nonnegative. -/
theorem aggregateInterference_nonneg {ι : Type*} {P : ι → Bool → ℝ} {B : ι → Bool}
    {G : ι → ℝ} {s : Finset ι} (hP : ∀ i ∈ s, 0 ≤ P i (B i)) (hG : ∀ i ∈ s, 0 ≤ G i) :
    0 ≤ aggregateInterference P B G s := by
  rw [aggregateInterference_def]
  exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hP i hi) (hG i hi)

/-- Total thermal-noise plus interference variance `C_k = σ_w^2 + J_k`. -/
def totalNoiseInterference (σwSq J : ℝ) : ℝ :=
  σwSq + J

/-- Unfolding lemma for `totalNoiseInterference`. -/
theorem totalNoiseInterference_def (σwSq J : ℝ) :
    totalNoiseInterference σwSq J = σwSq + J := by
  rfl

theorem totalNoiseInterference_pos {σwSq J : ℝ} (hσ : 0 < σwSq) (hJ : 0 ≤ J) :
    0 < totalNoiseInterference σwSq J := by
  rw [totalNoiseInterference_def]
  linarith

/-- Conditional received sample variance `V_{b,k} = C_k + H_k * P_{D,b}` at port `k`. -/
def receivedVariance (σwSq J H PD : ℝ) : ℝ :=
  totalNoiseInterference σwSq J + H * PD

/-- Unfolding lemma for `receivedVariance`. -/
theorem receivedVariance_def (σwSq J H PD : ℝ) :
    receivedVariance σwSq J H PD = totalNoiseInterference σwSq J + H * PD := by
  rfl

theorem receivedVariance_pos {σwSq J H PD : ℝ} (hσ : 0 < σwSq) (hJ : 0 ≤ J)
    (hH : 0 ≤ H) (hPD : 0 ≤ PD) :
    0 < receivedVariance σwSq J H PD := by
  rw [receivedVariance_def]
  linarith [totalNoiseInterference_pos hσ hJ, mul_nonneg hH hPD]

theorem receivedVariance_zero_lt_one {σwSq J H PD0 PD1 : ℝ}
    (hH : 0 < H) (hP : PD0 < PD1) :
    receivedVariance σwSq J H PD0 < receivedVariance σwSq J H PD1 := by
  rw [receivedVariance_def, receivedVariance_def]
  linarith [mul_lt_mul_of_pos_left hP hH]

/-! ### Finite-sample energy statistic and Gamma distribution -/

/-- Finite-sample mean energy statistic `T = (1 / N_s) * ∑_{n=1}^{N_s} |Y_n|^2`. -/
def sampleEnergyStat {n : ℕ} (Y : Fin n → ℂ) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, Complex.normSq (Y k)

/-- Unfolding lemma for `sampleEnergyStat`. -/
theorem sampleEnergyStat_def {n : ℕ} (Y : Fin n → ℂ) :
    sampleEnergyStat Y = (1 / (n : ℝ)) * ∑ k : Fin n, Complex.normSq (Y k) := by
  rfl

/-- Joint law of `n` i.i.d. circularly symmetric complex Gaussian samples `Y_k ~ CN(0, V)`. -/
def iidComplexGaussianMeasure (n : ℕ) (V : ℝ) : Measure (Fin n → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 ((V : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))

/-- Unfolding lemma for `iidComplexGaussianMeasure`. -/
theorem iidComplexGaussianMeasure_def (n : ℕ) (V : ℝ) :
    iidComplexGaussianMeasure n V =
      TauCeti.Probability.properComplexGaussianMeasure 0
        ((V : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  rfl

private lemma complexGaussianRealCovariance_smul_one (n : ℕ) (V : ℝ) :
    TauCeti.Probability.complexGaussianRealCovariance
        ((V : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      (V / 2) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rw [TauCeti.Probability.complexGaussianRealCovariance_inl_inl]
    by_cases h : i = j <;> simp [h]
  · rw [TauCeti.Probability.complexGaussianRealCovariance_inl_inr]
    by_cases h : i = j <;> simp [h]
  · rw [TauCeti.Probability.complexGaussianRealCovariance_inr_inl]
    by_cases h : i = j <;> simp [h]
  · rw [TauCeti.Probability.complexGaussianRealCovariance_inr_inr]
    by_cases h : i = j <;> simp [h]

private lemma normSq_complexToRealEuclidean (n : ℕ) (Y : Fin n → ℂ) :
    ‖TauCeti.complexToRealEuclidean (Fin n) Y‖ ^ 2 = ∑ k : Fin n, Complex.normSq (Y k) := by
  rw [← real_inner_self_eq_norm_sq, TauCeti.inner_complexToRealEuclidean]
  simp [dotProduct, Complex.normSq_apply]

private lemma measurable_sampleEnergyStat (n : ℕ) :
    Measurable (@sampleEnergyStat n) := by
  unfold sampleEnergyStat
  fun_prop

private lemma map_normSq_multivariateGaussian_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 < c) :
    (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι)
        (c • (1 : Matrix ι ι ℝ))).map (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) =
      (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι)).map (c * ·) := by
  have hpi :
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι)
          (c • (1 : Matrix ι ι ℝ))) =
        (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal c)).map
          (WithLp.toLp 2) := by
    have h1 := ProbabilityTheory.map_pi_eq_stdGaussian (ι := ι)
    have h2 :
        (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1).map
          (fun (f : ι → ℝ) (i : ι) ↦ Real.sqrt c * f i) =
        Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal c) := by
      rw [Measure.pi_map_pi fun _ : ι ↦ (measurable_const_mul (Real.sqrt c)).aemeasurable]
      congr 1
      funext i
      have hm := ProbabilityTheory.gaussianReal_map_const_mul (Real.sqrt c) (μ := 0) (v := 1)
      convert hm using 2
      · ring
      · ext
        simp [Real.sq_sqrt hc.le, hc.le]
    have hsmul : ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι)
        (c • (1 : Matrix ι ι ℝ)) =
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ Real.sqrt c • x) := by
      refine Measure.ext_of_charFun ?_
      ext t
      rw [ProbabilityTheory.charFun_multivariateGaussian (Matrix.PosSemidef.one.smul hc.le),
        charFun_map_smul, ProbabilityTheory.charFun_stdGaussian]
      have hquad : (t.ofLp ⬝ᵥ (c • (1 : Matrix ι ι ℝ)) *ᵥ t.ofLp) = ‖Real.sqrt c • t‖ ^ 2 := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
          norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg c), mul_pow, Real.sq_sqrt hc.le]
        congr 1
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, sq, Real.norm_eq_abs]
      simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hquad,
        Complex.ofReal_pow]
      congr 1
      ring
    rw [hsmul, ← h1, ← h2, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
  rw [hpi, Measure.map_map (by fun_prop) (by fun_prop)]
  have hsum :
      (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal c)).map
        (fun f : ι → ℝ ↦ ∑ i : ι, f i ^ 2) =
      (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι)).map (c * ·) := by
    have hlaw : HasLaw (fun f : ι → ℝ ↦ ∑ i : ι, (f i / Real.sqrt c) ^ 2)
        (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι))
        (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal c)) := by
      have hind := ProbabilityTheory.iIndepFun_pi
        (μ := fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal c))
        (X := fun _ (x : ℝ) ↦ (x / Real.sqrt c) ^ 2)
        (fun _ ↦ by fun_prop)
      have hres := TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared
        (k := fun _ : ι ↦ (1 : ℝ)) hind fun i ↦ ?_
      · simpa using hres
      · constructor
        · exact (((measurable_pi_apply (X := fun _ : ι ↦ ℝ) i).div_const (Real.sqrt c)).pow_const
            2).aemeasurable
        · have hmap1 :
              (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal c)).map
                (fun f : ι → ℝ ↦ (f i / Real.sqrt c) ^ 2) =
              ((Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal c)).map
                (fun f : ι → ℝ ↦ f i)).map (fun x : ℝ ↦ (x / Real.sqrt c) ^ 2) := by
            symm
            rw [Measure.map_map (by fun_prop) (measurable_pi_apply (X := fun _ : ι ↦ ℝ) i)]
            rfl
          rw [hmap1, (measurePreserving_eval (fun _ : ι ↦
            ProbabilityTheory.gaussianReal 0 (Real.toNNReal c)) i).map_eq]
          have hnorm : (ProbabilityTheory.gaussianReal 0 (Real.toNNReal c)).map
              (fun x : ℝ ↦ x / Real.sqrt c) = ProbabilityTheory.gaussianReal 0 1 := by
            have hm := ProbabilityTheory.gaussianReal_map_const_mul (Real.sqrt c)⁻¹
              (μ := 0) (v := Real.toNNReal c)
            convert hm using 2
            · ext x
              ring
            · ring
            · ext
              simp [hc.le, Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne']
          have hnorm_sq : (ProbabilityTheory.gaussianReal 0 (Real.toNNReal c)).map
              (fun x : ℝ ↦ (x / Real.sqrt c) ^ 2) =
              ((ProbabilityTheory.gaussianReal 0 (Real.toNNReal c)).map
                (fun x : ℝ ↦ x / Real.sqrt c)).map (fun z : ℝ ↦ z ^ 2) := by
            rw [Measure.map_map (by fun_prop) (by fun_prop)]
            rfl
          rw [hnorm_sq, hnorm, TauCeti.Probability.gaussianReal_map_sq]
    rw [← hlaw.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext f
    simp only [Function.comp_apply, div_pow, Real.sq_sqrt hc.le, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hc.ne']
  convert hsum using 2
  ext f
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

/-- Under `n ≥ 1` i.i.d. `CN(0, V)` samples (`0 < V`), the normalized energy statistic
`n * T / V` follows `Gamma(n, 1)` (`ProbabilityTheory.gammaMeasure (n : ℝ) 1`). -/
theorem hasLaw_normalizedEnergy_gammaMeasure {n : ℕ} [NeZero n] {V : ℝ} (hV : 0 < V) :
    HasLaw (fun Y : Fin n → ℂ ↦ (n : ℝ) * sampleEnergyStat Y / V)
      (ProbabilityTheory.gammaMeasure (n : ℝ) 1)
      (iidComplexGaussianMeasure n V) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hv2 : 0 < V / 2 := half_pos hV
  have hmeas : Measurable (fun Y : Fin n → ℂ ↦ (n : ℝ) * sampleEnergyStat Y / V) :=
    ((measurable_const.mul (measurable_sampleEnergyStat n)).div_const V)
  refine ⟨hmeas.aemeasurable, ?_⟩
  have heq : (fun Y : Fin n → ℂ ↦ (n : ℝ) * sampleEnergyStat Y / V) =
      (fun r : ℝ ↦ (1 / V) * r) ∘
        (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ ‖x‖ ^ 2) ∘
        TauCeti.complexToRealEuclidean (Fin n) := by
    ext Y
    simp only [Function.comp_apply, sampleEnergyStat_def, normSq_complexToRealEuclidean]
    field_simp [hn_pos.ne', hV.ne']
  rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop)]
  rw [iidComplexGaussianMeasure_def,
    TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure,
    complexGaussianRealCovariance_smul_one, map_zero,
    map_normSq_multivariateGaussian_smul_one hv2]
  simp only [Fintype.card_sum, Fintype.card_fin]
  have h2n : (0 : ℝ) < ((n + n : ℕ) : ℝ) := by push_cast; linarith
  rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure h2n,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun r : ℝ ↦ (1 / V) * r) ∘ (fun r : ℝ ↦ (V / 2) * r)) =
      fun r : ℝ ↦ (1 / 2) * r := by
    ext r
    simp only [Function.comp_apply]
    field_simp [hV.ne']
  rw [hcomp, TauCeti.Probability.gammaMeasure_map_const_mul (by norm_num : (0 : ℝ) < 1 / 2)]
  push_cast
  have hshape : ((n : ℝ) + (n : ℝ)) / 2 = (n : ℝ) := by ring
  have hrate : (1 / 2 : ℝ) / (1 / 2 : ℝ) = 1 := by norm_num
  rw [hshape, hrate]

/-! ### Jakes-correlated integer-μ κ-μ spatial channel benchmark -/

/-- Full pairwise Jakes spatial correlation matrix `[R]_{k,l} = J_0(2π(k - l)W / (N_p - 1))`
for `N_p > 1`, and `[1]` for `N_p ≤ 1`. -/
def jakesCorrelationMatrix (Np : ℕ) (W : ℝ) : Matrix (Fin Np) (Fin Np) ℝ :=
  Matrix.of fun (k l : Fin Np) ↦
    if Np ≤ 1 then 1
    else Real.besselJ 0 (2 * Real.pi * ((k : ℝ) - (l : ℝ)) * W / ((Np : ℝ) - 1))

/-- Unfolding lemma for `jakesCorrelationMatrix`. -/
theorem jakesCorrelationMatrix_def (Np : ℕ) (W : ℝ) :
    jakesCorrelationMatrix Np W =
      Matrix.of fun (k l : Fin Np) ↦
        if Np ≤ 1 then 1
        else Real.besselJ 0 (2 * Real.pi * ((k : ℝ) - (l : ℝ)) * W / ((Np : ℝ) - 1)) := by
  rfl

@[simp]
theorem jakesCorrelationMatrix_diag (Np : ℕ) (W : ℝ) (k : Fin Np) :
    jakesCorrelationMatrix Np W k k = 1 := by
  rw [jakesCorrelationMatrix_def, Matrix.of_apply]
  split_ifs with h
  · rfl
  · simp

theorem jakesCorrelationMatrix_symm (Np : ℕ) (W : ℝ) :
    (jakesCorrelationMatrix Np W).IsSymm := by
  ext k l
  rw [jakesCorrelationMatrix_def, Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]
  split_ifs with h
  · rfl
  · have heven : Real.besselJ 0 (- (2 * Real.pi * ((k : ℝ) - (l : ℝ)) * W / ((Np : ℝ) - 1))) =
        Real.besselJ 0 (2 * Real.pi * ((k : ℝ) - (l : ℝ)) * W / ((Np : ℝ) - 1)) :=
      Real.even_besselJ_zero _
    convert heven using 2
    ring

theorem abs_jakesCorrelationMatrix_le_one (Np : ℕ) (W : ℝ) (k l : Fin Np) :
    |jakesCorrelationMatrix Np W k l| ≤ 1 := by
  rw [jakesCorrelationMatrix_def, Matrix.of_apply]
  split_ifs with h
  · norm_num
  · simpa using Real.abs_besselJ_natCast_le_one 0
      (2 * Real.pi * ((k : ℝ) - (l : ℝ)) * W / ((Np : ℝ) - 1))

private lemma intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hsum_int : IntervalIntegrable (fun θ ↦ ∑ j ∈ s, f j θ) volume a b := by
      have h1 := IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      convert h1 using 1
      ext θ
      simp
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- The full pairwise Jakes spatial correlation matrix is positive semidefinite for all
`Np : ℕ` and `W : ℝ`. -/
theorem jakesCorrelationMatrix_posSemidef (Np : ℕ) (W : ℝ) :
    (jakesCorrelationMatrix Np W).PosSemidef := by
  refine ⟨jakesCorrelationMatrix_symm Np W, fun u ↦ ?_⟩
  rw [Finsupp.sum_fintype u _ (fun _ ↦ by
    simp only [star_zero, zero_mul, Finsupp.sum, Finset.sum_const_zero])]
  simp_rw [Finsupp.sum_fintype u _ (fun _ ↦ mul_zero _), star_trivial]
  by_cases hNp : Np ≤ 1
  · have hquad : ∑ k : Fin Np, ∑ l : Fin Np, u k * jakesCorrelationMatrix Np W k l * u l =
        (∑ k : Fin Np, u k) ^ 2 := by
      simp only [jakesCorrelationMatrix_def, Matrix.of_apply, hNp, ↓reduceIte, mul_one, sq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hquad]
    exact sq_nonneg _
  · set c : ℝ := 2 * Real.pi * W / ((Np : ℝ) - 1)
    set φ : ℝ → Fin Np → ℂ := fun θ k ↦
      (u k : ℂ) * Complex.exp (Complex.I * (c : ℂ) * ((k : ℝ) : ℂ) * (Real.cos θ : ℂ))
    have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    have hint_eq :
        ((∑ k : Fin Np, ∑ l : Fin Np, u k * jakesCorrelationMatrix Np W k l * u l : ℝ) : ℂ) =
          (1 / (2 * Real.pi : ℂ)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ k : Fin Np, ∑ l : Fin Np,
              φ θ k * star (φ θ l) := by
      have hterm : ∀ k l : Fin Np,
          ((u k * jakesCorrelationMatrix Np W k l * u l : ℝ) : ℂ) =
            (1 / (2 * Real.pi : ℂ)) *
              ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ k * star (φ θ l) := by
        intro k l
        have hR : (jakesCorrelationMatrix Np W k l : ℂ) =
            (1 / (2 * Real.pi : ℂ)) *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                Complex.exp (Complex.I * ((c * ((k : ℝ) - (l : ℝ)) : ℝ) : ℂ) *
                  (Real.cos (θ - 0) : ℂ)) := by
          have hj := Real.integral_exp_I_mul_cos_sub (c * ((k : ℝ) - (l : ℝ))) 0
          rw [hj]
          have harg : c * ((k : ℝ) - (l : ℝ)) =
              2 * Real.pi * ((k : ℝ) - (l : ℝ)) * W / ((Np : ℝ) - 1) := by
            dsimp [c]
            ring
          simp only [jakesCorrelationMatrix_def, Matrix.of_apply, hNp, ↓reduceIte, harg]
          field_simp [h2pi.ne']
        have hexp_eq : ∀ θ : ℝ,
            (u k : ℂ) * (u l : ℂ) *
              Complex.exp (Complex.I * ((c * ((k : ℝ) - (l : ℝ)) : ℝ) : ℂ) *
                (Real.cos (θ - 0) : ℂ)) =
              φ θ k * star (φ θ l) := by
          intro θ
          dsimp [φ]
          rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]
          rw [sub_zero, mul_mul_mul_comm (u k : ℂ), ← Complex.exp_add]
          congr 2
          push_cast
          ring
        calc
          ((u k * jakesCorrelationMatrix Np W k l * u l : ℝ) : ℂ)
              = (u k : ℂ) * (u l : ℂ) * (jakesCorrelationMatrix Np W k l : ℂ) := by
                push_cast; ring
          _ = (1 / (2 * Real.pi : ℂ)) *
                ∫ θ in (0 : ℝ)..(2 * Real.pi),
                  (u k : ℂ) * (u l : ℂ) *
                    Complex.exp (Complex.I * ((c * ((k : ℝ) - (l : ℝ)) : ℝ) : ℂ) *
                      (Real.cos (θ - 0) : ℂ)) := by
                rw [hR, intervalIntegral.integral_const_mul]
                ring
          _ = (1 / (2 * Real.pi : ℂ)) *
                ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ k * star (φ θ l) := by
                congr 1
                exact intervalIntegral.integral_congr fun θ _ ↦ hexp_eq θ
      simp only [Complex.ofReal_sum]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [intervalIntegral_finset_sum_complex]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hmul_sum :
            (∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ k * ∑ l : Fin Np, star (φ θ l)) =
              ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ l : Fin Np, φ θ k * star (φ θ l) :=
          intervalIntegral.integral_congr fun θ _ ↦ Finset.mul_sum _ _ _
        rw [hmul_sum, intervalIntegral_finset_sum_complex]
        intro l _
        exact Continuous.intervalIntegrable (by unfold φ; fun_prop) _ _
      · intro k _
        exact Continuous.intervalIntegrable (by unfold φ; fun_prop) _ _
    have hnonneg_integrand : ∀ θ : ℝ,
        0 ≤ (∑ k : Fin Np, ∑ l : Fin Np, φ θ k * star (φ θ l)).re := by
      intro θ
      have hsq : ∑ k : Fin Np, ∑ l : Fin Np, φ θ k * star (φ θ l) =
          (∑ k : Fin Np, φ θ k) * star (∑ k : Fin Np, φ θ k) := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hsq]
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (∑ k : Fin Np, φ θ k).re, sq_nonneg (∑ k : Fin Np, φ θ k).im]
    have hre := congrArg Complex.re hint_eq
    simp only [Complex.ofReal_re, one_div, Complex.mul_re] at hre
    have him2pi : ((2 * (Real.pi : ℂ))⁻¹).im = 0 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_im]
    have hre2pi : ((2 * (Real.pi : ℂ))⁻¹).re = (2 * Real.pi)⁻¹ := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [him2pi, hre2pi, zero_mul, sub_zero] at hre
    rw [hre]
    refine mul_nonneg (inv_nonneg.2 h2pi.le) ?_
    have hint_re :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ k : Fin Np, ∑ l : Fin Np, φ θ k * star (φ θ l)).re =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (∑ k : Fin Np, ∑ l : Fin Np, φ θ k * star (φ θ l)).re := by
      have hcomp := Complex.reCLM.intervalIntegral_comp_comm
        (f := fun θ : ℝ ↦ ∑ k : Fin Np, ∑ l : Fin Np, φ θ k * star (φ θ l))
        (a := 0) (b := 2 * Real.pi)
        (Continuous.intervalIntegrable (μ := volume) (by unfold φ; fun_prop) 0 (2 * Real.pi))
      exact hcomp.symm
    rw [hint_re, intervalIntegral.integral_of_le h2pi.le]
    exact setIntegral_nonneg measurableSet_Ioc fun θ _ ↦ hnonneg_integrand θ

/-- Scattered per-cluster variance `v = Ω / (μ * (1 + κ))` in the integer-`μ` `κ`-`μ` model. -/
def kappaMuScatterVar (Ω κ : ℝ) (μ : ℕ) : ℝ :=
  Ω / ((μ : ℝ) * (1 + κ))

/-- Unfolding lemma for `kappaMuScatterVar`. -/
theorem kappaMuScatterVar_def (Ω κ : ℝ) (μ : ℕ) :
    kappaMuScatterVar Ω κ μ = Ω / ((μ : ℝ) * (1 + κ)) := by
  rfl

theorem kappaMuScatterVar_pos {Ω κ : ℝ} {μ : ℕ} (hΩ : 0 < Ω) (hκ : 0 ≤ κ) (hμ : 0 < μ) :
    0 < kappaMuScatterVar Ω κ μ := by
  rw [kappaMuScatterVar_def]
  have hμ' : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.2 hμ
  exact div_pos hΩ (mul_pos hμ' (by linarith))

/-- Coherent dominant component amplitude `d = sqrt(v * κ)` across the aperture. -/
def kappaMuDominantAmp (Ω κ : ℝ) (μ : ℕ) : ℝ :=
  Real.sqrt (kappaMuScatterVar Ω κ μ * κ)

/-- Unfolding lemma for `kappaMuDominantAmp`. -/
theorem kappaMuDominantAmp_def (Ω κ : ℝ) (μ : ℕ) :
    kappaMuDominantAmp Ω κ μ = Real.sqrt (kappaMuScatterVar Ω κ μ * κ) := by
  rfl

/-- Realized port-`k` channel power gain `H_k = ∑_{c=1}^{μ} |d + Z_{c,k}|^2` under the
integer-`μ` `κ`-`μ` joint cluster construction. -/
def kappaMuJointPower {Np : ℕ} (Ω κ : ℝ) (μ : ℕ) (Z : Fin μ → Fin Np → ℂ) (k : Fin Np) : ℝ :=
  ∑ c : Fin μ, Complex.normSq ((kappaMuDominantAmp Ω κ μ : ℂ) + Z c k)

/-- Unfolding lemma for `kappaMuJointPower`. -/
theorem kappaMuJointPower_def {Np : ℕ} (Ω κ : ℝ) (μ : ℕ) (Z : Fin μ → Fin Np → ℂ)
    (k : Fin Np) :
    kappaMuJointPower Ω κ μ Z k =
      ∑ c : Fin μ, Complex.normSq ((kappaMuDominantAmp Ω κ μ : ℂ) + Z c k) := by
  rfl

theorem kappaMuJointPower_nonneg {Np : ℕ} (Ω κ : ℝ) (μ : ℕ) (Z : Fin μ → Fin Np → ℂ)
    (k : Fin Np) :
    0 ≤ kappaMuJointPower Ω κ μ Z k := by
  rw [kappaMuJointPower_def]
  exact Finset.sum_nonneg fun c _ ↦ Complex.normSq_nonneg _

/-- Joint probability measure of the `μ` independent Jakes-correlated circularly symmetric
complex Gaussian cluster fields `Z_c ~ CN(0, v * R)` on `Fin μ → Fin Np → ℂ`. -/
def kappaMuJointMeasure (Np μ : ℕ) (Ω κ W : ℝ) : Measure (Fin μ → Fin Np → ℂ) :=
  Measure.pi fun _ : Fin μ ↦
    TauCeti.Probability.properComplexGaussianMeasure 0
      ((kappaMuScatterVar Ω κ μ : ℂ) • (jakesCorrelationMatrix Np W).map Complex.ofReal)

/-- Unfolding lemma for `kappaMuJointMeasure`. -/
theorem kappaMuJointMeasure_def (Np μ : ℕ) (Ω κ W : ℝ) :
    kappaMuJointMeasure Np μ Ω κ W =
      Measure.pi fun _ : Fin μ ↦
        TauCeti.Probability.properComplexGaussianMeasure 0
          ((kappaMuScatterVar Ω κ μ : ℂ) • (jakesCorrelationMatrix Np W).map Complex.ofReal) := by
  rfl

/-- Intended-domain non-vacuity witness: `kappaMuJointMeasure` is a genuine probability measure
for any aperture `W : ℝ`, port count `Np : ℕ`, positive integer `μ`, mean power `Ω > 0`, and
Rician parameter `κ ≥ 0`. -/
instance isProbabilityMeasure_kappaMuJointMeasure (Np μ : ℕ) (Ω κ W : ℝ) :
    IsProbabilityMeasure (kappaMuJointMeasure Np μ Ω κ W) := by
  rw [kappaMuJointMeasure_def]
  infer_instance

end Papers.arxiv_2608_30104

end
