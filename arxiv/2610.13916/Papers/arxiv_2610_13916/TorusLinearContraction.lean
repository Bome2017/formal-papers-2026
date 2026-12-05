module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, Luc Brogat-Motte, Silvia
   Villa, Lorenzo Rosasco, "Markov Chain Convergence in Kernel-Induced Geometry",
   arXiv:2610.13916 (v1), https://arxiv.org/abs/2610.13916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13916.TorusFourierKernel

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Probability.Kernel.Composition.MapComap
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Torus Linear-Noise Markov Dynamics and Fourier Contraction

This module formalizes Appendix B.2 (`fourier.tex`) of Kachaiev, Brogat-Motte, Villa, and
Rosasco (`arXiv:2610.13916v1`) on the flat torus `UnitAddTorus ι`:

- `IsTorusProbDensity`, `torusNoiseMeasure`, `torusLinearNoiseKernel`: Markov kernel for
  $X_{t+1} = \ell \cdot X_t + \omega + \xi_{t+1}$ with $L^1$ probability density $\upsilon$.
- `invariant_torusLinearNoiseKernel`, `integral_mFourier_torusLinearNoiseKernel`: invariance of
  normalized Lebesgue measure `volume` and exact mode action
  $P e_m = e_m(\omega)\,\widehat{\upsilon}(-m)\,e_{\ell m}$.
- `markovSpectralRadius_torusLinearNoiseKernel`,
  `markovSpectralRadius_torusLinearNoiseKernel_lt_one`: exact $L^2_0(\pi)$ spectral radius
  $\rho = \sup_{m \ne 0} |\widehat{\upsilon}(m)| < 1$.
- `fourierScaleContraction`, `fourierScaleNormSq_markovBochnerFun`,
  `fourierScaleNormSq_markovBochnerFun_le`, `fourierScaleNormSq_markovBochnerFun_mFourier`,
  `mmd_fourierScaleFeature_pow_comp_le`, `isUniformMMDRelaxed_torusLinearNoiseKernel`: exact
  weighted Hilbert-scale contraction with mode sharpness and uniform $n$-step MMD decay.

## Source correspondence

- `fourier.tex`:
  - `\label{app:fourier-contraction}`, `\label{eq:fourier-general-dynamics}`,
    `\label{eq:fourier-markov-action}`, `\label{lem:fourier-contraction}`,
    `\label{eq:fourier-l2-contraction}`, `\label{eq:fourier-weighted-contraction}`,
    `\label{eq:fourier-uniform-mmd}`: `IsTorusProbDensity`, `torusLinearNoiseKernel`,
    `invariant_torusLinearNoiseKernel`, `integral_mFourier_torusLinearNoiseKernel`,
    `markovSpectralRadius_torusLinearNoiseKernel`,
    `markovSpectralRadius_torusLinearNoiseKernel_lt_one`, `fourierScaleContraction`,
    `fourierScaleNormSq_markovBochnerFun`, `fourierScaleNormSq_markovBochnerFun_le`,
    `fourierScaleNormSq_markovBochnerFun_mFourier`, `mmd_fourierScaleFeature_pow_comp_le`,
    `isUniformMMDRelaxed_torusLinearNoiseKernel`.

-/

public section

noncomputable section

open ComplexConjugate Filter InnerProductSpace ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2610_13916

open MeasureTheory

/-! ### 3. General torus linear-noise dynamics and Fourier contraction (Lemma B.1) -/

section TorusLinearNoiseContraction

variable {ι : Type*} [Fintype ι]

/-- Nonnegative $L^1$ probability density on `UnitAddTorus ι` with respect to normalized Lebesgue
measure `volume`. -/
def IsTorusProbDensity (υ : UnitAddTorus ι → ℝ) : Prop :=
  (∀ u, 0 ≤ υ u) ∧ Integrable υ volume ∧ ∫ u, υ u ∂volume = 1

theorem isTorusProbDensity_def (υ : UnitAddTorus ι → ℝ) :
    IsTorusProbDensity υ = ((∀ u, 0 ≤ υ u) ∧ Integrable υ volume ∧ ∫ u, υ u ∂volume = 1) := by rfl

@[simp, grind =]
theorem isTorusProbDensity_iff {υ : UnitAddTorus ι → ℝ} :
    IsTorusProbDensity υ ↔ (∀ u, 0 ≤ υ u) ∧ Integrable υ volume ∧ ∫ u, υ u ∂volume = 1 := by rfl

/-- Noise measure on `UnitAddTorus ι` with density $\upsilon$ against `volume`. -/
def torusNoiseMeasure (υ : UnitAddTorus ι → ℝ) : Measure (UnitAddTorus ι) :=
  volume.withDensity fun u ↦ ENNReal.ofReal (υ u)

theorem isProbabilityMeasure_torusNoiseMeasure {υ : UnitAddTorus ι → ℝ}
    (hυ : IsTorusProbDensity υ) : IsProbabilityMeasure (torusNoiseMeasure υ) :=
  ⟨by rw [torusNoiseMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hυ.2.1 (.of_forall hυ.1), hυ.2.2, ENNReal.ofReal_one]⟩

private lemma integral_torusNoiseMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ) (g : UnitAddTorus ι → E) :
    ∫ u, g u ∂(torusNoiseMeasure υ) = ∫ u, υ u • g u ∂volume := by
  have h1 := integral_withDensity_eq_integral_toReal_smul₀
    (ENNReal.measurable_ofReal.comp_aemeasurable hυ.2.1.aemeasurable)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g
  refine h1.trans (integral_congr_ae (.of_forall fun u ↦ ?_))
  dsimp only; rw [Function.comp_apply, ENNReal.toReal_ofReal (hυ.1 u)]

/-- Markov transition kernel of $X_{t+1} = \ell \cdot X_t + \omega + \xi_{t+1}$ on
`UnitAddTorus ι` with noise density $\upsilon$. -/
def torusLinearNoiseKernel (ℓ : ℕ) (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ}
    (_hυ : IsTorusProbDensity υ) : Kernel (UnitAddTorus ι) (UnitAddTorus ι) :=
  driftNoiseKernel (fun x ↦ ℓ • x + ω) (torusNoiseMeasure υ)

theorem torusLinearNoiseKernel_def (ℓ : ℕ) (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ}
    (hυ : IsTorusProbDensity υ) :
    torusLinearNoiseKernel ℓ ω hυ =
      driftNoiseKernel (fun x ↦ ℓ • x + ω) (torusNoiseMeasure υ) := by rfl

instance instIsMarkovKernelTorusLinearNoiseKernel (ℓ : ℕ) (ω : UnitAddTorus ι)
    {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ) :
    IsMarkovKernel (torusLinearNoiseKernel ℓ ω hυ) := by
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  exact isMarkovKernel_driftNoiseKernel ((continuous_nsmul ℓ).add continuous_const).measurable _

private lemma mFourier_nsmul (ℓ : ℕ) (m : ι → ℤ) (x : UnitAddTorus ι) :
    UnitAddTorus.mFourier m (ℓ • x) = UnitAddTorus.mFourier (ℓ • m) x := by
  induction ℓ with
  | zero => rw [zero_smul, zero_smul, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply,
      mFourier_apply_zero]
  | succ ℓ ih =>
    rw [succ_nsmul, succ_nsmul, UnitAddTorus.mFourier_apply_add, UnitAddTorus.mFourier_add, ih]

/-- Exact Fourier-mode action
$P e_m(x) = e_m(\omega)\,\widehat{\upsilon}(-m)\,e_{\ell m}(x)$. -/
theorem integral_mFourier_torusLinearNoiseKernel (ℓ : ℕ) (ω : UnitAddTorus ι)
    {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ) (m : ι → ℤ) (x : UnitAddTorus ι) :
    ∫ y, UnitAddTorus.mFourier m y ∂(torusLinearNoiseKernel ℓ ω hυ x) =
      UnitAddTorus.mFourier m ω *
        UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m) *
        UnitAddTorus.mFourier (ℓ • m) x := by
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  have hm_drift : Measurable (fun z : UnitAddTorus ι ↦ ℓ • z + ω) :=
    ((continuous_nsmul ℓ).add continuous_const).measurable
  rw [torusLinearNoiseKernel_def, driftNoiseKernel_apply hm_drift,
    integral_map (measurable_const_add _).aemeasurable
      (UnitAddTorus.mFourier m).continuous.aestronglyMeasurable,
    integral_torusNoiseMeasure hυ]
  have heq : (fun u : UnitAddTorus ι ↦ υ u • UnitAddTorus.mFourier m (ℓ • x + ω + u)) =
      fun u ↦ (UnitAddTorus.mFourier m ω * UnitAddTorus.mFourier (ℓ • m) x) *
        (UnitAddTorus.mFourier (-(-m)) u • (υ u : ℂ)) := funext fun u ↦ by
    rw [Complex.real_smul, smul_eq_mul, UnitAddTorus.mFourier_apply_add,
      UnitAddTorus.mFourier_apply_add, mFourier_nsmul, neg_neg]
    ring
  rw [heq, integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  ring

private lemma eq_of_forall_integral_mFourier_eq {μ ν : Measure (UnitAddTorus ι)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ m : ι → ℤ, ∫ x, UnitAddTorus.mFourier m x ∂μ = ∫ x, UnitAddTorus.mFourier m x ∂ν) :
    μ = ν := by
  have hspan : Set.EqOn (fun f : C(UnitAddTorus ι, ℂ) ↦ ∫ x, f x ∂μ)
      (fun f ↦ ∫ x, f x ∂ν)
      (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι))) :
        Set C(UnitAddTorus ι, ℂ)) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨m, rfl⟩ := hf; exact h m
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [ContinuousMap.coe_add, Pi.add_apply] at hf hg ⊢
      have hfi (σ : Measure (UnitAddTorus ι)) [IsFiniteMeasure σ] (u : C(UnitAddTorus ι, ℂ)) :
          Integrable u σ :=
        u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_add (hfi μ f) (hfi μ g), integral_add (hfi ν f) (hfi ν g), hf, hg]
    | smul c f _ hf =>
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul, hf]
  have hdense : Dense (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι))) :
      Set C(UnitAddTorus ι, ℂ)) := by
    rw [dense_iff_closure_eq]
    exact congrArg SetLike.coe UnitAddTorus.span_mFourier_closure_eq_top
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  let fc : C(UnitAddTorus ι, ℂ) :=
    ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hcont (σ : Measure (UnitAddTorus ι)) [IsFiniteMeasure σ] :
      Continuous fun g : C(UnitAddTorus ι, ℂ) ↦ ∫ x, g x ∂σ := by
    refine continuous_iff_continuousAt.mpr fun g₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    refine ⟨ε / (σ.real univ + 1), by positivity, fun g hg ↦ ?_⟩
    rw [dist_eq_norm, ← integral_sub (g.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (g₀.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    have hbd : ∀ x, ‖g x - g₀ x‖ ≤ dist g g₀ := fun x ↦ by
      simpa [dist_eq_norm] using ContinuousMap.norm_coe_le_norm (g - g₀) x
    calc ‖∫ x, g x - g₀ x ∂σ‖ ≤ ∫ x, ‖g x - g₀ x‖ ∂σ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, dist g g₀ ∂σ := integral_mono ((g.continuous.sub g₀.continuous).norm
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) hbd
      _ = σ.real univ * dist g g₀ := by simp [smul_eq_mul]
      _ ≤ σ.real univ * (ε / (σ.real univ + 1)) :=
          mul_le_mul_of_nonneg_left hg.le measureReal_nonneg
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [measureReal_nonneg (μ := σ) (s := univ)]
  have htop := Continuous.ext_on hdense (hcont μ) (hcont ν) hspan
  have hf := congrFun htop fc
  change ∫ x, Complex.ofRealCLM (f x) ∂μ = ∫ x, Complex.ofRealCLM (f x) ∂ν at hf
  rw [Complex.ofRealCLM.integral_comp_comm (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),
    Complex.ofRealCLM.integral_comp_comm (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))] at hf
  exact Complex.ofReal_injective hf

private lemma nsmul_ne_zero_of_ne_zero {ι' : Type*} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {m : ι' → ℤ}
    (hm : m ≠ 0) : ℓ • m ≠ 0 := by
  intro h0
  apply hm
  ext i
  have hi := congrFun h0 i
  change (ℓ : ℤ) * m i = 0 at hi
  exact (mul_eq_zero.mp hi).resolve_left (Int.natCast_ne_zero.mpr (by omega))

/-- Normalized Lebesgue measure `volume` on `UnitAddTorus ι` is invariant under
`torusLinearNoiseKernel ℓ ω hυ` for every integer $\ell \ge 1$. -/
theorem invariant_torusLinearNoiseKernel {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι)
    {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ) :
    (torusLinearNoiseKernel ℓ ω hυ).Invariant volume := by
  rw [Kernel.Invariant]
  refine eq_of_forall_integral_mFourier_eq fun m ↦ ?_
  have hint_const : Integrable (UnitAddTorus.mFourier m)
      ((torusLinearNoiseKernel ℓ ω hυ ∘ₖ Kernel.const Unit volume) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact (UnitAddTorus.mFourier m).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hint_const, Kernel.const_apply]
  simp_rw [integral_mFourier_torusLinearNoiseKernel ℓ ω hυ m, integral_const_mul,
    integral_mFourier_volume]
  by_cases hm : m = 0
  · subst hm
    simp only [smul_zero, ↓reduceIte, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply,
      one_mul, mul_one, neg_zero]
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero,
      UnitAddTorus.mFourier_zero]
    change ∫ z : UnitAddTorus ι, (1 : ℂ) • Complex.ofRealCLM (υ z) ∂volume = 1
    simp_rw [one_smul]
    rw [Complex.ofRealCLM.integral_comp_comm hυ.2.1, hυ.2.2]
    rfl
  · rw [ite_eq_right_iff.mpr fun h0 ↦ (nsmul_ne_zero_of_ne_zero hℓ hm h0).elim,
      ite_eq_right_iff.mpr fun h0 ↦ (hm h0).elim, mul_zero]

private lemma mFourierCoeff_ofReal_neg (υ : UnitAddTorus ι → ℝ) (m : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m) =
      conj (UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_neg, ← integral_conj]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  change UnitAddTorus.mFourier m z * (υ z : ℂ) =
    conj (UnitAddTorus.mFourier (-m) z * (υ z : ℂ))
  rw [map_mul, UnitAddTorus.mFourier_neg, RCLike.conj_conj, Complex.conj_ofReal]

private lemma norm_mFourierCoeff_ofReal_neg (υ : UnitAddTorus ι → ℝ) (m : ι → ℤ) :
    ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m)‖ =
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m‖ := by
  rw [mFourierCoeff_ofReal_neg, RCLike.norm_conj]

private lemma mFourier_nsmul_mode (k : ℕ) (m : ι → ℤ) (u : UnitAddTorus ι) :
    UnitAddTorus.mFourier m u ^ k = UnitAddTorus.mFourier (k • m) u := by
  induction k with
  | zero => simp [UnitAddTorus.mFourier_zero]
  | succ k ih => rw [pow_succ, ih, succ_nsmul, UnitAddTorus.mFourier_add, mul_comm]

private lemma nsmul_injective_of_ne_zero {ι' : Type*} {m : ι' → ℤ} (hm : m ≠ 0) :
    Function.Injective (fun k : ℕ ↦ k • m) := by
  intro j k hjk
  by_contra hne
  wlog hlt : j < k generalizing j k
  · exact this hjk.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hsub : (k - j) • m = 0 := by
    ext i
    have hi := congrFun hjk i
    change ((j : ℤ) * m i) = ((k : ℤ) * m i) at hi
    change ((↑(k - j) : ℤ) * m i) = 0
    rw [Nat.cast_sub hlt.le, sub_mul, hi, sub_self]
  exact nsmul_ne_zero_of_ne_zero (Nat.sub_pos_of_lt hlt) hm hsub

private lemma integrable_of_continuous {ι' E : Type*} [TopologicalSpace ι'] [CompactSpace ι']
    [MeasurableSpace ι'] [OpensMeasurableSpace ι'] [NormedAddCommGroup E]
    {σ : Measure ι'} [IsFiniteMeasure σ] {g : ι' → E}
    (hg : Continuous g) : Integrable g σ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma volume_mFourier_eq_zero {m : ι → ℤ} (hm : m ≠ 0) (z₀ : ℂ) :
    volume {u : UnitAddTorus ι | UnitAddTorus.mFourier m u = z₀} = 0 := by
  let E : Set (UnitAddTorus ι) := {u | UnitAddTorus.mFourier m u = z₀}
  by_cases hz₀ : ‖z₀‖ = 1
  · have hE_meas : MeasurableSet E :=
      (isClosed_eq (UnitAddTorus.mFourier m).continuous continuous_const).measurableSet
    have hE_real_zero : volume.real E = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
      rw [zero_add]
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      let S : UnitAddTorus ι → ℂ := fun u ↦
        ∑ k ∈ Finset.range (N + 1), (conj z₀ * UnitAddTorus.mFourier m u) ^ k
      have hS_cont : Continuous S := continuous_finsetSum _ fun k _ ↦
        (continuous_const.mul (UnitAddTorus.mFourier m).continuous).pow k
      have hint_sq : Integrable (fun u : UnitAddTorus ι ↦ ‖S u‖ ^ 2) volume :=
        integrable_of_continuous (hS_cont.norm.pow 2)
      have hS_on_E : ∀ u ∈ E, (((N + 1 : ℕ) : ℝ)) ^ 2 ≤ ‖S u‖ ^ 2 := fun u hu ↦ by
        have hterm (k : ℕ) : (conj z₀ * UnitAddTorus.mFourier m u) ^ k = 1 := by
          rw [Set.mem_ofPred_eq.mp hu, Complex.conj_mul', hz₀, Complex.ofReal_one, one_pow,
            one_pow]
        have hSu : S u = ((N + 1 : ℕ) : ℂ) := by
          simp [S, hterm, Finset.sum_const, Finset.card_range]
        rw [hSu, Complex.norm_natCast]
      have hS_int_eq : ∫ u : UnitAddTorus ι, ‖S u‖ ^ 2 ∂volume = ((N + 1 : ℕ) : ℝ) := by
        let T : ℕ → ℕ → UnitAddTorus ι → ℂ := fun j k u ↦
          ((conj z₀) ^ k * z₀ ^ j) * UnitAddTorus.mFourier ((k : ℕ) • m - (j : ℕ) • m) u
        have hTc (j k : ℕ) : Continuous (T j k) :=
          continuous_const.mul (UnitAddTorus.mFourier _).continuous
        have hexp (u : UnitAddTorus ι) :
            ((‖S u‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
              T j k u := by
          rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [T]
          rw [map_pow, map_mul, RCLike.conj_conj, mul_pow, mul_pow, mFourier_nsmul_mode,
            ← map_pow, mFourier_nsmul_mode, sub_eq_add_neg, UnitAddTorus.mFourier_add,
            UnitAddTorus.mFourier_neg]
          ring
        have hint_c : ∫ u : UnitAddTorus ι, ((‖S u‖ ^ 2 : ℝ) : ℂ) ∂volume = ((N + 1 : ℕ) : ℂ) := by
          simp_rw [hexp]
          rw [integral_finsetSum (Finset.range (N + 1)) fun j _ ↦
            integrable_of_continuous (continuous_finsetSum _ fun k _ ↦ hTc j k)]
          have hsum_j : ∑ j ∈ Finset.range (N + 1), ∫ u : UnitAddTorus ι,
              ∑ k ∈ Finset.range (N + 1), T j k u ∂volume =
              ∑ _ ∈ Finset.range (N + 1), (1 : ℂ) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [integral_finsetSum (Finset.range (N + 1))
              fun k _ ↦ integrable_of_continuous (hTc j k)]
            have hterm_jk (k : ℕ) : ∫ u : UnitAddTorus ι, T j k u ∂volume =
                if k = j then 1 else 0 := by
              change ∫ u : UnitAddTorus ι,
                  ((conj z₀) ^ k * z₀ ^ j) •
                    UnitAddTorus.mFourier ((k : ℕ) • m - (j : ℕ) • m) u ∂volume = _
              rw [integral_smul, integral_mFourier_volume]
              split_ifs with hsub hkj hkj
              · subst hkj
                rw [← mul_pow, Complex.conj_mul', hz₀, Complex.ofReal_one, one_pow, one_pow,
                  smul_eq_mul, mul_one]
              · exact (hkj (nsmul_injective_of_ne_zero hm (sub_eq_zero.mp hsub))).elim
              · subst hkj; exact (hsub (sub_self _)).elim
              · simp
            simp_rw [hterm_jk]
            exact (Finset.sum_ite_eq' (Finset.range (N + 1)) j (fun _ ↦ (1 : ℂ))).trans
              (ite_eq_left_iff.mpr fun hnot ↦ (hnot hj).elim)
          rw [hsum_j, Finset.sum_const, Finset.card_range, nsmul_one]
        have hre := congrArg Complex.re hint_c
        change (∫ u : UnitAddTorus ι, Complex.ofRealCLM (‖S u‖ ^ 2) ∂volume).re =
          ((N + 1 : ℕ) : ℂ).re at hre
        rw [Complex.ofRealCLM.integral_comp_comm hint_sq] at hre
        simpa using hre
      have hbound : volume.real E * ((N + 1 : ℕ) : ℝ) ^ 2 ≤ ((N + 1 : ℕ) : ℝ) := by
        calc volume.real E * ((N + 1 : ℕ) : ℝ) ^ 2
            = ∫ _ in E, (((N + 1 : ℕ) : ℝ) ^ 2) ∂volume := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ ∫ u in E, ‖S u‖ ^ 2 ∂volume := setIntegral_mono_on
              (integrableOn_const (C := ((N + 1 : ℕ) : ℝ) ^ 2))
              hint_sq.integrableOn hE_meas hS_on_E
          _ ≤ ∫ u : UnitAddTorus ι, ‖S u‖ ^ 2 ∂volume :=
              setIntegral_le_integral hint_sq (.of_forall fun _ ↦ sq_nonneg _)
          _ = ((N + 1 : ℕ) : ℝ) := hS_int_eq
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      calc volume.real E ≤ 1 / ((N : ℝ) + 1) := by
            rw [Nat.cast_add, Nat.cast_one] at hbound
            rw [le_div_iff₀ hpos, mul_comm]; nlinarith [sq_nonneg ((N : ℝ) + 1)]
        _ ≤ ε := hN.le
    exact (measureReal_eq_zero_iff).mp hE_real_zero
  · have hE_empty : E = ∅ := by
      ext u; simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hu; exact hz₀ (hu ▸ UnitAddTorus.norm_mFourier_apply m u)
    change volume E = 0; rw [hE_empty, measure_empty]

private lemma norm_mFourierCoeff_le_one_of_isTorusProbDensity {υ : UnitAddTorus ι → ℝ}
    (hυ : IsTorusProbDensity υ) (m : ι → ℤ) :
    ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m‖ ≤ 1 := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  calc ‖∫ u, UnitAddTorus.mFourier (-m) u • (υ u : ℂ) ∂volume‖
      ≤ ∫ u, ‖UnitAddTorus.mFourier (-m) u • (υ u : ℂ)‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ = ∫ u, υ u ∂volume := integral_congr_ae (.of_forall fun u ↦ by
        dsimp only
        rw [smul_eq_mul, norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (hυ.1 u)])
    _ = 1 := hυ.2.2

/-- Every non-constant Fourier mode of a torus $L^1$ probability density satisfies
$|\widehat{\upsilon}(m)| < 1$. -/
theorem norm_mFourierCoeff_lt_one_of_isTorusProbDensity {υ : UnitAddTorus ι → ℝ}
    (hυ : IsTorusProbDensity υ) {m : ι → ℤ} (hm : m ≠ 0) :
    ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m‖ < 1 := by
  refine lt_of_le_of_ne (norm_mFourierCoeff_le_one_of_isTorusProbDensity hυ m) fun heq ↦ ?_
  let c : ℂ := UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m
  let w : ℂ := conj c
  have hw_norm : ‖w‖ = 1 := by simp [w, c, heq]
  have hw_mul : w * c = 1 := by
    rw [show w * c = conj c * c from rfl, Complex.conj_mul', heq]
    norm_num
  have hint_c : Integrable (fun u : UnitAddTorus ι ↦ UnitAddTorus.mFourier (-m) u * (υ u : ℂ))
      volume :=
    (Complex.ofRealCLM.integrable_comp hυ.2.1).bdd_mul
      (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
      (.of_forall fun u ↦ by rw [UnitAddTorus.norm_mFourier_apply])
  have hint_w := hint_c.const_mul w
  have heq_f : (fun u : UnitAddTorus ι ↦ (1 - (w * UnitAddTorus.mFourier (-m) u).re) * υ u) =
      fun u ↦ υ u - Complex.reCLM (w * (UnitAddTorus.mFourier (-m) u * (υ u : ℂ))) :=
    funext fun u ↦ by
      change _ = υ u - ((w * (UnitAddTorus.mFourier (-m) u * (υ u : ℂ))).re)
      rw [← mul_assoc]; simp [Complex.mul_re]; ring
  have hint_re : Integrable (fun u : UnitAddTorus ι ↦
      (1 - (w * UnitAddTorus.mFourier (-m) u).re) * υ u) volume := by
    rw [heq_f]; exact hυ.2.1.sub (Complex.reCLM.integrable_comp hint_w)
  have hnonneg (u : UnitAddTorus ι) : 0 ≤ (1 - (w * UnitAddTorus.mFourier (-m) u).re) * υ u := by
    refine mul_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)) (hυ.1 u)
    rw [norm_mul, hw_norm, UnitAddTorus.norm_mFourier_apply, mul_one]
  have hint_zero : ∫ u : UnitAddTorus ι,
      (1 - (w * UnitAddTorus.mFourier (-m) u).re) * υ u ∂volume = 0 := by
    rw [heq_f, integral_sub hυ.2.1 (Complex.reCLM.integrable_comp hint_w),
      Complex.reCLM.integral_comp_comm hint_w]
    have hc_eq : ∫ u : UnitAddTorus ι, UnitAddTorus.mFourier (-m) u * (υ u : ℂ) ∂volume = c := by
      simpa [smul_eq_mul] using
        (TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume (fun u ↦ (υ u : ℂ)) m).symm
    change ∫ u, υ u ∂volume -
        (∫ u, w * (UnitAddTorus.mFourier (-m) u * (υ u : ℂ)) ∂volume).re = 0
    rw [integral_const_mul, hc_eq, hυ.2.2, hw_mul, Complex.one_re, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg hnonneg hint_re).mp hint_zero
  have hnull : ∀ᵐ u : UnitAddTorus ι ∂volume, UnitAddTorus.mFourier (-m) u ≠ conj w := by
    rw [ae_iff]
    convert volume_mFourier_eq_zero (neg_ne_zero.mpr hm) (conj w) using 2; ext u; simp
  have hυ_zero : υ =ᵐ[volume] 0 := by
    filter_upwards [hae, hnull] with u hu hne
    rcases mul_eq_zero.mp hu with h1 | h0
    · exfalso
      have hre1 : (w * UnitAddTorus.mFourier (-m) u).re = 1 := (sub_eq_zero.mp h1).symm
      have hnorm1 : ‖w * UnitAddTorus.mFourier (-m) u‖ = 1 := by
        rw [norm_mul, hw_norm, UnitAddTorus.norm_mFourier_apply, mul_one]
      have him0 : (w * UnitAddTorus.mFourier (-m) u).im = 0 := by
        have hn := Complex.normSq_apply (w * UnitAddTorus.mFourier (-m) u)
        rw [Complex.normSq_eq_norm_sq, hnorm1, one_pow, hre1] at hn
        exact sq_eq_zero_iff.mp (by nlinarith)
      have hwm1 : w * UnitAddTorus.mFourier (-m) u = 1 :=
        Complex.ext (by simpa using hre1) (by simpa using him0)
      apply hne
      calc UnitAddTorus.mFourier (-m) u = conj w * (w * UnitAddTorus.mFourier (-m) u) := by
            rw [← mul_assoc, Complex.conj_mul', hw_norm, Complex.ofReal_one, one_pow, one_mul]
        _ = conj w := by rw [hwm1, mul_one]
    · exact h0
  exact zero_ne_one (calc (0 : ℝ) = ∫ _, (0 : ℝ) ∂volume := by simp
    _ = ∫ u, υ u ∂volume := integral_congr_ae hυ_zero.symm
    _ = 1 := hυ.2.2)

private lemma lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ t, ‖(u : α → ℂ) t‖ ^ 2 ∂μ := by
  have hint := L2.integrable_inner (𝕜 := ℂ) u u
  have hinn : ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := by rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
  have hre : (⟪u, u⟫_ℂ).re = ∫ x, (⟪(u : α → ℂ) x, (u : α → ℂ) x⟫_ℂ).re ∂μ := by
    rw [L2.inner_def, ← RCLike.re_to_complex, ← integral_re hint]
    exact integral_congr_ae (.of_forall fun _ ↦ RCLike.re_to_complex)
  rw [hinn, hre]
  exact integral_congr_ae (.of_forall fun a ↦ by
    dsimp only; rw [← RCLike.re_to_complex, inner_self_eq_norm_sq])

private lemma eq_of_measure_cast_lp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ₁ μ₂ : Measure α} (heq : μ₁ = μ₂) (u : Lp E 2 μ₁) :
    ((heq ▸ u : Lp E 2 μ₂) : α → E) =ᵐ[μ₁] (u : α → E) := by subst heq; rfl

private lemma eq_of_measure_cast_lp' {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ₁ μ₂ : Measure α} (heq : μ₁ = μ₂) (u : Lp E 2 μ₁) :
    ((heq ▸ u : Lp E 2 μ₂) : α → E) =ᵐ[μ₂] (u : α → E) := by subst heq; rfl

private lemma integral_sq_cast_lp {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} (heq : μ₁ = μ₂) (u : Lp ℂ 2 μ₁) :
    (∫ t, ‖((heq ▸ u : Lp ℂ 2 μ₂) : α → ℂ) t‖ ^ 2 ∂μ₂) = ‖u‖ ^ 2 := by
  subst heq; exact (lp_norm_sq_eq_integral u).symm

private lemma mFourierCoeff_cast_lp {μ₁ μ₂ : Measure (UnitAddTorus ι)} (heq : μ₁ = μ₂)
    (u : Lp ℂ 2 μ₁) (m : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (((heq ▸ u : Lp ℂ 2 μ₂) : UnitAddTorus ι → ℂ)) m =
      UnitAddTorus.mFourierCoeff (u : UnitAddTorus ι → ℂ) m := by subst heq; rfl

private lemma coeFn_markovBochnerL2Op_cast {α : Type*} [MeasurableSpace α]
    {P : Kernel α α} [IsMarkovKernel P] {μ₁ μ₂ : Measure α} (heq : μ₁ = μ₂)
    (hπ : P.Invariant μ₁) (u : Lp ℂ 2 μ₁) :
    (markovBochnerL2Op P hπ ℂ u : α → ℂ) =ᵐ[μ₂]
      markovBochnerFun P (u : α → ℂ) := by
  subst heq; exact coeFn_markovBochnerL2Op P hπ ℂ u

/-- Riemann--Lebesgue finiteness for $L^1$ torus functions: only finitely many modes satisfy
$\varepsilon \le |\widehat{\upsilon}(m)|$. -/
theorem finite_le_norm_mFourierCoeff {υ : UnitAddTorus ι → ℝ} (hυ : Integrable υ volume)
    {ε : ℝ} (hε : 0 < ε) :
    {m : ι → ℤ | ε ≤ ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m‖}.Finite := by
  let f : ℕ → UnitAddTorus ι → ℝ := fun N u ↦ max (-(N : ℝ)) (min (υ u) (N : ℝ))
  have hf_eq (N : ℕ) :
      f N =ᵐ[volume] fun u ↦ max (-(N : ℝ)) (min (hυ.aestronglyMeasurable.mk υ u) (N : ℝ)) := by
    filter_upwards [hυ.aestronglyMeasurable.ae_eq_mk] with u hu; simp [f, hu]
  have hf_aem (N : ℕ) : AEStronglyMeasurable (f N) volume :=
    ((measurable_const.max (hυ.aestronglyMeasurable.stronglyMeasurable_mk.measurable.min
      measurable_const)).aestronglyMeasurable).congr (hf_eq N).symm
  have hbound (N : ℕ) (u : UnitAddTorus ι) : ‖υ u - f N u‖ ≤ 2 * |υ u| := by
    rw [Real.norm_eq_abs]
    have hfab : |f N u| ≤ |υ u| := by
      dsimp only [f]
      rcases le_total (υ u) 0 with hle | hge
      · rw [min_eq_left (hle.trans (Nat.cast_nonneg N)), abs_le]
        exact ⟨le_max_of_le_right (by linarith [abs_of_nonpos hle]),
          max_le (by linarith [abs_nonneg (υ u)]) (hle.trans (abs_nonneg _))⟩
      · rw [max_eq_right (le_min ((neg_nonpos.mpr (Nat.cast_nonneg N)).trans hge)
            ((neg_nonpos.mpr (Nat.cast_nonneg N)).trans (Nat.cast_nonneg N))),
          abs_of_nonneg (le_min hge (Nat.cast_nonneg N)), abs_of_nonneg hge]
        exact min_le_left _ _
    exact (abs_sub _ _).trans (by linarith)
  have hlim : ∀ᵐ u : UnitAddTorus ι ∂volume, Tendsto (fun N ↦ υ u - f N u) atTop (𝓝 0) :=
    .of_forall fun u ↦ by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt |υ u|
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
      have hN' : |υ u| < (N : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hN)
      dsimp only [f]
      rw [min_eq_left ((le_abs_self _).trans hN'.le),
        max_eq_right (by linarith [neg_abs_le (υ u)]), sub_self]
  have htend : Tendsto (fun N ↦ ∫ u, ‖υ u - f N u‖ ∂volume) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : UnitAddTorus ι, (0 : ℝ) ∂volume := by simp
    rw [h0]
    exact tendsto_integral_of_dominated_convergence (fun u ↦ 2 * |υ u|)
      (fun N ↦ (hυ.aestronglyMeasurable.sub (hf_aem N)).norm) (hυ.abs.const_mul 2)
      (fun N ↦ .of_forall fun u ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbound N u)
      (hlim.mono fun u hu ↦ hu.norm.trans_eq (by simp))
  obtain ⟨N, hN_err⟩ := ((tendsto_order.mp htend).2 (ε / 2) (by positivity)).exists
  let g : UnitAddTorus ι → ℂ := fun u ↦ (f N u : ℂ)
  have hg_mem : MemLp g 2 volume :=
    MemLp.of_bound (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable (hf_aem N)) (N : ℝ)
      (.of_forall fun u ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le
          ((neg_nonpos.mpr (Nat.cast_nonneg N)).trans (Nat.cast_nonneg N)) (min_le_right _ _)⟩)
  have hdiff_bound (m : ι → ℤ) :
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m - UnitAddTorus.mFourierCoeff g m‖ <
        ε / 2 := by
    have h1 : Integrable (fun u ↦ UnitAddTorus.mFourier (-m) u * (υ u : ℂ)) volume :=
      (Complex.ofRealCLM.integrable_comp hυ).bdd_mul
        (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
        (.of_forall fun u ↦ by rw [UnitAddTorus.norm_mFourier_apply])
    have h2 : Integrable (fun u ↦ UnitAddTorus.mFourier (-m) u * g u) volume :=
      (hg_mem.integrable one_le_two).bdd_mul
        (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
        (.of_forall fun u ↦ by rw [UnitAddTorus.norm_mFourier_apply])
    have hsub : UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m - UnitAddTorus.mFourierCoeff g m =
        ∫ u, UnitAddTorus.mFourier (-m) u * ((υ u : ℂ) - g u) ∂volume := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      change (∫ u, UnitAddTorus.mFourier (-m) u * (υ u : ℂ) ∂volume) -
          (∫ u, UnitAddTorus.mFourier (-m) u * g u ∂volume) = _
      rw [← integral_sub h1 h2]
      exact integral_congr_ae (.of_forall fun u ↦ by ring)
    rw [hsub]
    calc ‖∫ u, UnitAddTorus.mFourier (-m) u * ((υ u : ℂ) - g u) ∂volume‖
        ≤ ∫ u, ‖UnitAddTorus.mFourier (-m) u * ((υ u : ℂ) - g u)‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ = ∫ u, ‖υ u - f N u‖ ∂volume := integral_congr_ae (.of_forall fun u ↦ by
          dsimp only
          rw [norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul, ← Complex.ofReal_sub,
            Complex.norm_real])
      _ < ε / 2 := hN_err
  have hg_sum : Summable (fun m : ι → ℤ ↦ ‖UnitAddTorus.mFourierCoeff g m‖ ^ 2) := by
    let hpi := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := ι)
    let gLp : Lp ℂ 2 (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle) := (hpi ▸ hg_mem).toLp g
    have hparseval := (UnitAddTorus.hasSum_sq_mFourierCoeff (d := ι) gLp).summable
    have hcoe : (gLp : UnitAddTorus ι → ℂ) =ᵐ[volume] g := by
      have hfun : ∀ {μ₁ μ₂ : Measure (UnitAddTorus ι)} (heq : μ₁ = μ₂) (hm : MemLp g 2 μ₁),
          (hm.toLp g : UnitAddTorus ι → ℂ) =ᵐ[μ₂] g :=
        fun heq hm ↦ by subst heq; exact hm.coeFn_toLp
      exact hfun hpi.symm (hpi ▸ hg_mem)
    have hcoeff (m : ι → ℤ) :
        UnitAddTorus.mFourierCoeff (gLp : UnitAddTorus ι → ℂ) m =
          UnitAddTorus.mFourierCoeff g m := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      exact integral_congr_ae (ae_eq_rfl.mul hcoe)
    simpa only [hcoeff] using hparseval
  have hfin : {m : ι → ℤ | (ε / 2) ^ 2 ≤ ‖UnitAddTorus.mFourierCoeff g m‖ ^ 2}.Finite := by
    have hev : ∀ᶠ m in cofinite, ‖UnitAddTorus.mFourierCoeff g m‖ ^ 2 < (ε / 2) ^ 2 :=
      hg_sum.tendsto_cofinite_zero.eventually (gt_mem_nhds (by positivity))
    simpa only [Filter.eventually_cofinite, not_lt] using hev
  refine hfin.subset fun m hm ↦ ?_
  have hm_ge : ε ≤ ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m‖ := hm
  have htri := norm_le_norm_add_norm_sub'
    (UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m) (UnitAddTorus.mFourierCoeff g m)
  have hsub_ge : ε / 2 ≤ ‖UnitAddTorus.mFourierCoeff g m‖ := by linarith [hdiff_bound m]
  exact pow_le_pow_left₀ (by positivity) hsub_ge 2

private lemma nsmul_strict_injective {ι' : Type*} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Function.Injective (fun m : ι' → ℤ ↦ ℓ • m) := by
  intro m₁ m₂ h; ext i
  have hi := congrFun h i
  change (ℓ : ℤ) * m₁ i = (ℓ : ℤ) * m₂ i at hi
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (by omega)) hi

private lemma invariant_torusLinearNoiseKernel_pi {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ) :
    (torusLinearNoiseKernel ℓ ω hυ).Invariant (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle) :=
  TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := ι) ▸
    invariant_torusLinearNoiseKernel hℓ ω hυ

private lemma mFourierCoeff_markovBochnerFun_mFourierLp {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (m n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff
        (markovBochnerL2Op (torusLinearNoiseKernel ℓ ω hυ)
          (invariant_torusLinearNoiseKernel_pi hℓ ω hυ) ℂ
          (UnitAddTorus.mFourierLp 2 m) : UnitAddTorus ι → ℂ) n =
      if ℓ • m = n then
        UnitAddTorus.mFourier m ω * UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m)
      else 0 := by
  let P := torusLinearNoiseKernel ℓ ω hυ
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  let hpi := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := ι)
  let hinv := invariant_torusLinearNoiseKernel_pi hℓ ω hυ
  have hTe_ae :
      (markovBochnerL2Op P hinv ℂ (UnitAddTorus.mFourierLp 2 m) : UnitAddTorus ι → ℂ) =ᵐ[volume]
      fun x ↦ (UnitAddTorus.mFourier m ω *
        UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m)) •
        UnitAddTorus.mFourier (ℓ • m) x := by
    have hcoe := coeFn_markovBochnerL2Op_cast hpi.symm hinv (UnitAddTorus.mFourierLp 2 m)
    have hm_ae : (UnitAddTorus.mFourierLp (d := ι) 2 m : UnitAddTorus ι → ℂ) =ᵐ[P ∘ₘ volume]
        UnitAddTorus.mFourier m := by
      rw [(invariant_torusLinearNoiseKernel hℓ ω hυ).def, hpi]
      exact UnitAddTorus.coeFn_mFourierLp 2 m
    filter_upwards [hcoe, Measure.ae_ae_of_ae_comp hm_ae] with x hx hmx
    rw [hx, markovBochnerFun_apply, integral_congr_ae hmx,
      integral_mFourier_torusLinearNoiseKernel ℓ ω hυ m x, smul_eq_mul]
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    integral_congr_ae (ae_eq_rfl.smul hTe_ae)]
  simp_rw [smul_comm (UnitAddTorus.mFourier (-n) _)]
  rw [integral_smul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_apply, smul_eq_mul]
  by_cases h : ℓ • m = n <;> simp [h, eq_comm]

/-- Exact Fourier-coefficient action of `markovBochnerFun (torusLinearNoiseKernel ℓ ω hυ)` on
functions in `Lp ℂ 2 (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)`. -/
theorem mFourierCoeff_markovBochnerFun {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι)
    {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (f : Lp ℂ 2 (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (markovBochnerFun (torusLinearNoiseKernel ℓ ω hυ) f) n =
      ∑' m : ι → ℤ, if ℓ • m = n then
        UnitAddTorus.mFourier m ω *
          UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m) *
          UnitAddTorus.mFourierCoeff f m
      else 0 := by
  let P := torusLinearNoiseKernel ℓ ω hυ
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  let hpi := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := ι)
  let hinv := invariant_torusLinearNoiseKernel_pi hℓ ω hυ
  let T := markovBochnerL2Op P hinv ℂ
  have hcoe := coeFn_markovBochnerL2Op_cast hpi.symm hinv f
  have hLHS_eq : UnitAddTorus.mFourierCoeff (markovBochnerFun P f) n =
      UnitAddTorus.mFourierCoeff (T f : UnitAddTorus ι → ℂ) n := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (ae_eq_rfl.mul hcoe.symm)
  let lpEvalC : lp (fun _ : ι → ℤ ↦ ℂ) 2 →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ v n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun v ↦ by
        change ‖v n‖ ≤ 1 * ‖v‖; rw [one_mul]; exact lp.norm_apply_le_norm two_ne_zero v n)
  let φ : Lp ℂ 2 (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle) →L[ℂ] ℂ :=
    lpEvalC.comp UnitAddTorus.mFourierBasis.repr.toLinearIsometry.toContinuousLinearMap
  have hT_sum : HasSum (fun m : ι → ℤ ↦ T (UnitAddTorus.mFourierCoeff f m •
      UnitAddTorus.mFourierLp 2 m)) (T f) :=
    T.hasSum (UnitAddTorus.hasSum_mFourier_series_L2 f)
  have hφ_sum := φ.hasSum hT_sum
  have hLHS : φ (T f) = UnitAddTorus.mFourierCoeff (T f : UnitAddTorus ι → ℂ) n :=
    UnitAddTorus.mFourierBasis_repr (T f) n
  have hterm (m : ι → ℤ) :
      φ (T (UnitAddTorus.mFourierCoeff f m • UnitAddTorus.mFourierLp 2 m)) =
        if ℓ • m = n then
          UnitAddTorus.mFourier m ω * UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m) *
            UnitAddTorus.mFourierCoeff f m
        else 0 := by
    have hsmul_T : T (UnitAddTorus.mFourierCoeff f m • UnitAddTorus.mFourierLp 2 m) =
        UnitAddTorus.mFourierCoeff f m • T (UnitAddTorus.mFourierLp 2 m) := by
      ext1
      have hsm_b : (⇑(UnitAddTorus.mFourierCoeff f m •
          UnitAddTorus.mFourierLp (d := ι) 2 m) : UnitAddTorus ι → ℂ) =ᵐ[P ∘ₘ
            (Measure.pi fun _ ↦ AddCircle.haarAddCircle)]
          fun x ↦ UnitAddTorus.mFourierCoeff f m •
            (UnitAddTorus.mFourierLp (d := ι) 2 m : UnitAddTorus ι → ℂ) x := by
        rw [hinv.def]; exact Lp.coeFn_smul _ _
      filter_upwards [coeFn_markovBochnerL2Op P hinv ℂ _,
        coeFn_markovBochnerL2Op P hinv ℂ (UnitAddTorus.mFourierLp 2 m),
        Lp.coeFn_smul (UnitAddTorus.mFourierCoeff f m) (T (UnitAddTorus.mFourierLp 2 m)),
        Measure.ae_ae_of_ae_comp hsm_b] with x hx1 hx2 hx3 hxb
      rw [hx1, markovBochnerFun_apply, integral_congr_ae hxb, hx3, Pi.smul_apply, hx2,
        markovBochnerFun_apply]
      exact integral_smul _ _
    rw [hsmul_T, φ.map_smul]
    change UnitAddTorus.mFourierCoeff f m * UnitAddTorus.mFourierBasis.repr
        (T (UnitAddTorus.mFourierLp 2 m)) n = _
    rw [UnitAddTorus.mFourierBasis_repr, mFourierCoeff_markovBochnerFun_mFourierLp hℓ ω hυ m n]
    split_ifs <;> ring
  rw [hLHS_eq, ← hLHS, ← hφ_sum.tsum_eq]
  exact tsum_congr hterm

private lemma mFourierCoeff_markovBochnerFun_of_continuous {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (f : C(UnitAddTorus ι, ℂ)) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (markovBochnerFun (torusLinearNoiseKernel ℓ ω hυ) f) n =
      ∑' m : ι → ℤ, if ℓ • m = n then
        UnitAddTorus.mFourier m ω * UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m) *
          UnitAddTorus.mFourierCoeff f m
      else 0 := by
  let P := torusLinearNoiseKernel ℓ ω hυ
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  let μ₀ : Measure (UnitAddTorus ι) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  let fLp := ContinuousMap.toLp 2 μ₀ ℂ f
  have hf_ae : (fLp : UnitAddTorus ι → ℂ) =ᵐ[P ∘ₘ volume] f := by
    rw [(invariant_torusLinearNoiseKernel hℓ ω hυ).def,
      TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact ContinuousMap.coeFn_toLp μ₀ f
  have hfun_ae : markovBochnerFun P (fLp : UnitAddTorus ι → ℂ) =ᵐ[volume]
      markovBochnerFun P f := by
    filter_upwards [Measure.ae_ae_of_ae_comp hf_ae] with x hx; exact integral_congr_ae hx
  have hLHS : UnitAddTorus.mFourierCoeff (markovBochnerFun P f) n =
      UnitAddTorus.mFourierCoeff (markovBochnerFun P fLp) n := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (ae_eq_rfl.mul hfun_ae.symm)
  have hf_coe (m : ι → ℤ) : UnitAddTorus.mFourierCoeff (fLp : UnitAddTorus ι → ℂ) m =
      UnitAddTorus.mFourierCoeff f m := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hflp_v : (fLp : UnitAddTorus ι → ℂ) =ᵐ[volume] f := by
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
      exact ContinuousMap.coeFn_toLp μ₀ f
    exact integral_congr_ae (ae_eq_rfl.mul hflp_v)
  rw [hLHS, mFourierCoeff_markovBochnerFun hℓ ω hυ fLp n]
  exact tsum_congr fun m ↦ by split_ifs <;> simp [hf_coe]

private lemma mFourierCoeff_markovBochnerFun_nsmul {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι)
    {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (f : Lp ℂ 2 (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)) (m : ι → ℤ) :
    UnitAddTorus.mFourierCoeff
        (markovBochnerFun (torusLinearNoiseKernel ℓ ω hυ) f) (ℓ • m) =
      UnitAddTorus.mFourier m ω * UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m) *
        UnitAddTorus.mFourierCoeff f m := by
  rw [mFourierCoeff_markovBochnerFun hℓ ω hυ f (ℓ • m)]
  refine (tsum_eq_single m (L := SummationFilter.unconditional _) fun m' hm' ↦ ?_).trans
    (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
  exact ite_eq_right_iff.mpr fun h ↦ (hm' (nsmul_strict_injective hℓ h)).elim

private lemma mFourierCoeff_markovBochnerFun_of_notMem_range {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (f : Lp ℂ 2 (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)) {n : ι → ℤ}
    (hn : n ∉ Set.range (fun m : ι → ℤ ↦ ℓ • m)) :
    UnitAddTorus.mFourierCoeff (markovBochnerFun (torusLinearNoiseKernel ℓ ω hυ) f) n = 0 := by
  rw [mFourierCoeff_markovBochnerFun hℓ ω hυ f n]
  exact (tsum_congr fun m ↦ ite_eq_right_iff.mpr fun h ↦ (hn ⟨m, h⟩).elim).trans tsum_zero

private lemma bddAbove_norm_mFourierCoeff (υ : UnitAddTorus ι → ℝ) (_hυ : Integrable υ volume) :
    BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖) := by
  refine ⟨∫ u, ‖υ u‖ ∂volume, ?_⟩
  rintro _ ⟨m, rfl⟩
  dsimp only
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  calc ‖∫ u, UnitAddTorus.mFourier (-m.1) u • (υ u : ℂ) ∂volume‖
      ≤ ∫ u, ‖UnitAddTorus.mFourier (-m.1) u • (υ u : ℂ)‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ = ∫ u, ‖υ u‖ ∂volume := integral_congr_ae (.of_forall fun u ↦ by
        dsimp only
        rw [smul_eq_mul, norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul, Complex.norm_real])

private lemma norm_sq_centeredMarkovBochnerL2Op_complex {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (f : centeredBochnerL2 ℂ (volume : Measure (UnitAddTorus ι))) :
    ‖centeredMarkovBochnerL2Op (torusLinearNoiseKernel ℓ ω hυ)
        (invariant_torusLinearNoiseKernel hℓ ω hυ) ℂ f‖ ^ 2 =
      ∑' m : {m : ι → ℤ // m ≠ 0},
        ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ ^ 2 *
          ‖UnitAddTorus.mFourierCoeff (f.1 : UnitAddTorus ι → ℂ) m.1‖ ^ 2 := by
  let P := torusLinearNoiseKernel ℓ ω hυ
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  let hpi := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := ι)
  let hinvV := invariant_torusLinearNoiseKernel hℓ ω hυ
  let f₀ : Lp ℂ 2 (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle) := hpi ▸ f.1
  let g : Lp ℂ 2 (volume : Measure (UnitAddTorus ι)) := (centeredMarkovBochnerL2Op P hinvV ℂ f).1
  let g₀ : Lp ℂ 2 (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle) := hpi ▸ g
  have hf₀_ae : (f₀ : UnitAddTorus ι → ℂ) =ᵐ[volume] (f.1 : UnitAddTorus ι → ℂ) :=
    eq_of_measure_cast_lp hpi f.1
  have hg₀_ae : (g₀ : UnitAddTorus ι → ℂ) =ᵐ[volume] (g : UnitAddTorus ι → ℂ) :=
    eq_of_measure_cast_lp hpi g
  have hg_ae : (g : UnitAddTorus ι → ℂ) =ᵐ[volume]
      markovBochnerFun P (f₀ : UnitAddTorus ι → ℂ) := by
    have h2 : (f₀ : UnitAddTorus ι → ℂ) =ᵐ[P ∘ₘ volume] (f.1 : UnitAddTorus ι → ℂ) := by
      rw [hinvV.def]; exact hf₀_ae
    filter_upwards [coeFn_markovBochnerL2Op P hinvV ℂ f.1,
      Measure.ae_ae_of_ae_comp h2] with x hx1 hx2
    change (markovBochnerL2Op P hinvV ℂ f.1 : UnitAddTorus ι → ℂ) x =
      markovBochnerFun P (f₀ : UnitAddTorus ι → ℂ) x
    rw [hx1, markovBochnerFun_apply, markovBochnerFun_apply, integral_congr_ae hx2]
  have hf_coeff (n : ι → ℤ) : UnitAddTorus.mFourierCoeff (f₀ : UnitAddTorus ι → ℂ) n =
      UnitAddTorus.mFourierCoeff (f.1 : UnitAddTorus ι → ℂ) n :=
    mFourierCoeff_cast_lp hpi f.1 n
  have hg_coeff (n : ι → ℤ) : UnitAddTorus.mFourierCoeff (g₀ : UnitAddTorus ι → ℂ) n =
      UnitAddTorus.mFourierCoeff (markovBochnerFun P (f₀ : UnitAddTorus ι → ℂ)) n := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (ae_eq_rfl.mul (hg₀_ae.trans hg_ae))
  have hf₀_zero : UnitAddTorus.mFourierCoeff (f₀ : UnitAddTorus ι → ℂ) 0 = 0 := by
    rw [hf_coeff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero,
      UnitAddTorus.mFourier_zero]
    simpa [one_smul] using mem_centeredBochnerL2_iff.mp f.2
  have hg_zero : UnitAddTorus.mFourierCoeff (g₀ : UnitAddTorus ι → ℂ) 0 = 0 := by
    rw [hg_coeff 0, mFourierCoeff_markovBochnerFun hℓ ω hυ f₀ 0]
    refine (tsum_congr fun m ↦ ?_).trans tsum_zero
    by_cases hm : m = 0
    · subst hm; simp [hf₀_zero]
    · exact ite_eq_right_iff.mpr fun h0 ↦ (nsmul_ne_zero_of_ne_zero hℓ hm h0).elim
  have hsum_all : HasSum (fun n : ι → ℤ ↦
      ‖UnitAddTorus.mFourierCoeff (g₀ : UnitAddTorus ι → ℂ) n‖ ^ 2)
      (‖centeredMarkovBochnerL2Op P hinvV ℂ f‖ ^ 2) := by
    have hp := UnitAddTorus.hasSum_sq_mFourierCoeff g₀
    have hnorm_g₀ : (∫ t : UnitAddTorus ι, ‖(g₀ : UnitAddTorus ι → ℂ) t‖ ^ 2 ∂
        (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)) =
        ‖centeredMarkovBochnerL2Op P hinvV ℂ f‖ ^ 2 := by
      have hsub := integral_sq_cast_lp hpi g
      change (∫ t : UnitAddTorus ι, ‖(g₀ : UnitAddTorus ι → ℂ) t‖ ^ 2 ∂
          (Measure.pi fun _ ↦ AddCircle.haarAddCircle)) = ‖g‖ ^ 2 at hsub
      exact hsub.trans (congrArg (· ^ 2) (Submodule.norm_coe _))
    change HasSum (fun i ↦ ‖UnitAddTorus.mFourierCoeff (g₀ : UnitAddTorus ι → ℂ) i‖ ^ 2)
      (∫ t : UnitAddTorus ι, ‖(g₀ : UnitAddTorus ι → ℂ) t‖ ^ 2 ∂
        (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)) at hp
    rwa [hnorm_g₀] at hp
  have hsum_sub : HasSum (fun n : {n : ι → ℤ // n ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (g₀ : UnitAddTorus ι → ℂ) n.1‖ ^ 2)
      (‖centeredMarkovBochnerL2Op P hinvV ℂ f‖ ^ 2) := by
    refine (Subtype.val_injective.hasSum_iff fun n hn ↦ ?_).mpr hsum_all
    have hn0 : n = 0 := by by_contra hne; exact hn ⟨⟨n, hne⟩, rfl⟩
    subst hn0; simp [hg_zero]
  let inc : {m : ι → ℤ // m ≠ 0} → {n : ι → ℤ // n ≠ 0} :=
    fun m ↦ ⟨ℓ • m.1, nsmul_ne_zero_of_ne_zero hℓ m.2⟩
  have hinc_inj : Function.Injective inc :=
    fun m₁ m₂ h ↦ Subtype.ext (nsmul_strict_injective hℓ (congrArg Subtype.val h))
  have hvanish : ∀ n : {n : ι → ℤ // n ≠ 0}, n ∉ Set.range inc →
      ‖UnitAddTorus.mFourierCoeff (g₀ : UnitAddTorus ι → ℂ) n.1‖ ^ 2 = 0 := fun n hn ↦ by
    have hn' : n.1 ∉ Set.range (fun m : ι → ℤ ↦ ℓ • m) := by
      rintro ⟨m, hm⟩
      by_cases hm0 : m = 0
      · subst hm0; simp at hm; exact n.2 hm.symm
      · exact hn ⟨⟨m, hm0⟩, Subtype.ext hm⟩
    rw [hg_coeff n.1, mFourierCoeff_markovBochnerFun_of_notMem_range hℓ ω hυ f₀ hn', norm_zero,
      sq_eq_zero_iff]
  have hhas : HasSum (fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ ^ 2 *
        ‖UnitAddTorus.mFourierCoeff (f.1 : UnitAddTorus ι → ℂ) m.1‖ ^ 2)
      (‖centeredMarkovBochnerL2Op P hinvV ℂ f‖ ^ 2) := by
    refine ((hinc_inj.hasSum_iff hvanish).mpr hsum_sub).congr_fun fun m ↦ ?_
    dsimp only [Function.comp_def, inc]
    rw [hg_coeff (ℓ • m.1), mFourierCoeff_markovBochnerFun_nsmul hℓ ω hυ f₀ m.1, norm_mul,
      norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul, norm_mFourierCoeff_ofReal_neg,
      hf_coeff m.1, mul_pow]
  exact hhas.tsum_eq.symm

/-- Exact $L^2_0(\pi)$ spectral radius of `torusLinearNoiseKernel ℓ ω hυ`:
$\rho = \sup_{m \ne 0} |\widehat{\upsilon}(m)|$. -/
theorem markovSpectralRadius_torusLinearNoiseKernel {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ) :
    markovSpectralRadius (torusLinearNoiseKernel ℓ ω hυ)
        (invariant_torusLinearNoiseKernel hℓ ω hυ) =
      ⨆ m : {m : ι → ℤ // m ≠ 0},
        ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ := by
  let P := torusLinearNoiseKernel ℓ ω hυ
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  let hpi := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := ι)
  let hinv := invariant_torusLinearNoiseKernel hℓ ω hυ
  let ρ := ⨆ m : {m : ι → ℤ // m ≠ 0}, ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖
  have hρ0 : 0 ≤ ρ := Real.iSup_nonneg fun m ↦ norm_nonneg _
  by_cases hι : IsEmpty ι
  · have : IsEmpty {m : ι → ℤ // m ≠ 0} :=
      ⟨fun m ↦ m.2 (funext fun i ↦ (IsEmpty.false i).elim)⟩
    have hsub : Subsingleton (UnitAddTorus ι) := inferInstance
    rw [show (⨆ m : {m : ι → ℤ // m ≠ 0},
        ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖) = 0 from Real.iSup_of_isEmpty _,
      markovSpectralRadius_def, norm_eq_zero]
    rw [ContinuousLinearMap.ext_iff]; intro f
    have hzero : f = 0 := by
      apply Subtype.ext; apply Lp.ext
      refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun x ↦ ?_)
        (Lp.coeFn_zero ℝ 2 volume).symm
      have hconst : ∀ z : UnitAddTorus ι, (f.1 : UnitAddTorus ι → ℝ) z =
          (f.1 : UnitAddTorus ι → ℝ) x := fun z ↦ by rw [Subsingleton.elim z x]
      have hint0 : (∫ z : UnitAddTorus ι, (f.1 : UnitAddTorus ι → ℝ) z ∂volume) =
          (f.1 : UnitAddTorus ι → ℝ) x := by
        simp_rw [hconst, integral_const, probReal_univ, one_smul]
      rw [mem_centeredL2_iff.mp f.2] at hint0
      exact hint0.symm
    rw [hzero, map_zero]
    rfl
  · rw [not_isEmpty_iff] at hι
    have : Nonempty {m : ι → ℤ // m ≠ 0} :=
      ⟨⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 hι.some)⟩⟩
    have hbdd := bddAbove_norm_mFourierCoeff υ hυ.2.1
    rw [← norm_centeredMarkovBochnerL2Op_eq P hinv ℂ]
    refine le_antisymm ?_ (ciSup_le fun m ↦ ?_)
    · refine ContinuousLinearMap.opNorm_le_bound _ hρ0 fun f ↦ ?_
      have hnorm_eq := norm_sq_centeredMarkovBochnerL2Op_complex hℓ ω hυ f
      let f₀ : Lp ℂ 2 (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle) := hpi ▸ f.1
      have hf_coeff (k : ι → ℤ) : UnitAddTorus.mFourierCoeff (f₀ : UnitAddTorus ι → ℂ) k =
          UnitAddTorus.mFourierCoeff (f.1 : UnitAddTorus ι → ℂ) k :=
        mFourierCoeff_cast_lp hpi f.1 k
      have hf_parseval := UnitAddTorus.hasSum_sq_mFourierCoeff f₀
      have hnorm_f₀ : (∫ t : UnitAddTorus ι, ‖(f₀ : UnitAddTorus ι → ℂ) t‖ ^ 2 ∂
          (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)) = ‖f‖ ^ 2 := by
        have hsub := integral_sq_cast_lp hpi f.1
        change (∫ t : UnitAddTorus ι, ‖(f₀ : UnitAddTorus ι → ℂ) t‖ ^ 2 ∂
            (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)) = ‖f.1‖ ^ 2 at hsub
        exact hsub.trans (congrArg (· ^ 2) (Submodule.norm_coe _))
      change HasSum (fun i ↦ ‖UnitAddTorus.mFourierCoeff (f₀ : UnitAddTorus ι → ℂ) i‖ ^ 2)
        (∫ t : UnitAddTorus ι, ‖(f₀ : UnitAddTorus ι → ℂ) t‖ ^ 2 ∂
          (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)) at hf_parseval
      rw [hnorm_f₀] at hf_parseval
      have hf_sub_sum : Summable (fun m : {m : ι → ℤ // m ≠ 0} ↦
          ‖UnitAddTorus.mFourierCoeff (f.1 : UnitAddTorus ι → ℂ) m.1‖ ^ 2) :=
        (hf_parseval.summable.comp_injective Subtype.val_injective).congr fun m ↦ by
          dsimp only [Function.comp_def]; rw [hf_coeff]
      have hparseval_sub : ∑' m : {m : ι → ℤ // m ≠ 0},
          ‖UnitAddTorus.mFourierCoeff (f.1 : UnitAddTorus ι → ℂ) m.1‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        have hle : (∑' m : {m : ι → ℤ // m ≠ 0},
            ‖UnitAddTorus.mFourierCoeff (f₀ : UnitAddTorus ι → ℂ) m.1‖ ^ 2) ≤ ‖f‖ ^ 2 :=
          (tsum_comp_le_tsum_of_inj hf_parseval.summable (fun _ ↦ sq_nonneg _)
            (Subtype.val_injective (p := fun m : ι → ℤ ↦ m ≠ 0))).trans_eq hf_parseval.tsum_eq
        simpa only [hf_coeff] using hle
      have hterm_le (m : {m : ι → ℤ // m ≠ 0}) :
          ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ ^ 2 *
              ‖UnitAddTorus.mFourierCoeff (f.1 : UnitAddTorus ι → ℂ) m.1‖ ^ 2 ≤
            ρ ^ 2 * ‖UnitAddTorus.mFourierCoeff (f.1 : UnitAddTorus ι → ℂ) m.1‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (le_ciSup hbdd m) 2) (sq_nonneg _)
      have hprod_sum : Summable (fun m : {m : ι → ℤ // m ≠ 0} ↦
          ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ ^ 2 *
            ‖UnitAddTorus.mFourierCoeff (f.1 : UnitAddTorus ι → ℂ) m.1‖ ^ 2) :=
        Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
          hterm_le (hf_sub_sum.mul_left (ρ ^ 2))
      have hsq : ‖centeredMarkovBochnerL2Op P hinv ℂ f‖ ^ 2 ≤ (ρ * ‖f‖) ^ 2 := by
        calc ‖centeredMarkovBochnerL2Op P hinv ℂ f‖ ^ 2
            = ∑' m : {m : ι → ℤ // m ≠ 0},
                ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ ^ 2 *
                  ‖UnitAddTorus.mFourierCoeff (f.1 : UnitAddTorus ι → ℂ) m.1‖ ^ 2 := hnorm_eq
          _ ≤ ∑' m : {m : ι → ℤ // m ≠ 0},
                ρ ^ 2 * ‖UnitAddTorus.mFourierCoeff (f.1 : UnitAddTorus ι → ℂ) m.1‖ ^ 2 :=
              hprod_sum.tsum_le_tsum hterm_le (hf_sub_sum.mul_left _)
          _ = ρ ^ 2 * ∑' m : {m : ι → ℤ // m ≠ 0},
                ‖UnitAddTorus.mFourierCoeff (f.1 : UnitAddTorus ι → ℂ) m.1‖ ^ 2 := tsum_mul_left
          _ ≤ ρ ^ 2 * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hparseval_sub (sq_nonneg ρ)
          _ = (ρ * ‖f‖) ^ 2 := by ring
      exact le_of_sq_le_sq hsq (mul_nonneg hρ0 (norm_nonneg f))
    · let eLp : Lp ℂ 2 (volume : Measure (UnitAddTorus ι)) :=
        hpi.symm ▸ UnitAddTorus.mFourierLp (d := ι) 2 m.1
      have heLp_ae : (eLp : UnitAddTorus ι → ℂ) =ᵐ[volume] UnitAddTorus.mFourier m.1 :=
        (eq_of_measure_cast_lp' hpi.symm (UnitAddTorus.mFourierLp (d := ι) 2 m.1)).trans
          (by rw [hpi]; exact UnitAddTorus.coeFn_mFourierLp (d := ι) 2 m.1)
      have heLp_mem : eLp ∈ centeredBochnerL2 ℂ (volume : Measure (UnitAddTorus ι)) := by
        rw [mem_centeredBochnerL2_iff, integral_congr_ae heLp_ae, integral_mFourier_volume]
        exact ite_eq_right_iff.mpr fun h0 ↦ (m.2 h0).elim
      let fm : centeredBochnerL2 ℂ (volume : Measure (UnitAddTorus ι)) := ⟨eLp, heLp_mem⟩
      have hfm_norm : ‖fm‖ = 1 := by
        rw [← Submodule.norm_coe, Lp.norm_def]
        have he_norm : eLpNorm (eLp : UnitAddTorus ι → ℂ) 2 volume =
            eLpNorm (fun _ : UnitAddTorus ι ↦ (1 : ℂ)) 2 volume :=
          eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) aestronglyMeasurable_const
            (heLp_ae.mono fun x hx ↦ by rw [hx, UnitAddTorus.norm_mFourier_apply, norm_one])
        rw [he_norm, eLpNorm_const (1 : ℂ) two_ne_zero (IsProbabilityMeasure.ne_zero volume)]
        simp
      have hfm_sq : ‖centeredMarkovBochnerL2Op P hinv ℂ fm‖ ^ 2 =
          ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ ^ 2 := by
        rw [norm_sq_centeredMarkovBochnerL2Op_complex hℓ ω hυ fm]
        have hterm (k : {k : ι → ℤ // k ≠ 0}) :
            ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) k.1‖ ^ 2 *
              ‖UnitAddTorus.mFourierCoeff (fm.1 : UnitAddTorus ι → ℂ) k.1‖ ^ 2 =
              if k = m then ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ ^ 2 else 0 := by
          have hk : UnitAddTorus.mFourierCoeff (fm.1 : UnitAddTorus ι → ℂ) k.1 =
              if k = m then 1 else 0 := by
            rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
            have hint_eq : ∫ z, UnitAddTorus.mFourier (-k.1) z • (eLp : UnitAddTorus ι → ℂ) z ∂
                volume = ∫ z, UnitAddTorus.mFourier (-k.1) z • UnitAddTorus.mFourier m.1 z ∂
                volume := integral_congr_ae (ae_eq_rfl.mul heLp_ae)
            change ∫ z, UnitAddTorus.mFourier (-k.1) z • (eLp : UnitAddTorus ι → ℂ) z ∂volume = _
            rw [hint_eq, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
              TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_apply]
            by_cases hkm : k = m
            · subst hkm; simp
            · have hne : k.1 ≠ m.1 := fun heq ↦ hkm (Subtype.ext heq)
              rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
                ite_eq_right_iff.mpr fun h ↦ (hkm h).elim]
          rw [hk]; split_ifs with h
          · subst h; simp
          · simp
        simp_rw [hterm, tsum_ite_eq]
      have hle := (centeredMarkovBochnerL2Op P hinv ℂ).le_opNorm fm
      rw [hfm_norm, mul_one] at hle
      exact le_of_sq_le_sq (hfm_sq ▸ pow_le_pow_left₀ (norm_nonneg _) hle 2) (norm_nonneg _)

/-- Strict $L^2_0(\pi)$ spectral gap (`ρ < 1`) for every `IsTorusProbDensity υ` and `1 ≤ ℓ`. -/
theorem markovSpectralRadius_torusLinearNoiseKernel_lt_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ) :
    markovSpectralRadius (torusLinearNoiseKernel ℓ ω hυ)
      (invariant_torusLinearNoiseKernel hℓ ω hυ) < 1 := by
  rw [markovSpectralRadius_torusLinearNoiseKernel hℓ ω hυ]
  let S : Set (ι → ℤ) :=
    {m : ι → ℤ | (1 / 2 : ℝ) ≤ ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m‖}
  have hS_fin : S.Finite := finite_le_norm_mFourierCoeff hυ.2.1 (by norm_num)
  let F : Finset {m : ι → ℤ // m ≠ 0} := hS_fin.toFinset.subtype (fun m : ι → ℤ ↦ m ≠ 0)
  by_cases hF : F.Nonempty
  · obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image F
      (fun m : {m : ι → ℤ // m ≠ 0} ↦ ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖) hF
    let c₀ : ℝ := ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m₀.1‖
    have hm₀_ge : (1 / 2 : ℝ) ≤ c₀ := hS_fin.mem_toFinset.mp (Finset.mem_subtype.mp hm₀)
    have hsup_le : (⨆ m : {m : ι → ℤ // m ≠ 0},
        ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖) ≤ c₀ := by
      refine Real.iSup_le (fun m ↦ ?_) (norm_nonneg _)
      by_cases hm : m ∈ F
      · exact hmax m hm
      · have hm_lt : ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ < 1 / 2 := by
          by_contra hnot; push Not at hnot; apply hm; rw [Finset.mem_subtype]
          exact hS_fin.mem_toFinset.mpr hnot
        exact hm_lt.le.trans hm₀_ge
    exact hsup_le.trans_lt (norm_mFourierCoeff_lt_one_of_isTorusProbDensity hυ m₀.2)
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    have hle : (⨆ m : {m : ι → ℤ // m ≠ 0},
        ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖) ≤ (1 / 2 : ℝ) := by
      refine Real.iSup_le (fun m ↦ ?_) (by norm_num)
      by_contra hnot; push Not at hnot
      have hmF : m ∈ F := by rw [Finset.mem_subtype]; exact hS_fin.mem_toFinset.mpr hnot.le
      rw [hF] at hmF; exact Finset.notMem_empty m hmF
    exact hle.trans_lt (by norm_num)

/-- Weighted Hilbert-scale contraction constant
$R_\alpha := \sup_{m \ne 0} |\widehat{\upsilon}(m)|\,(a_m / a_{\ell m})^{\alpha / 2}$. -/
def fourierScaleContraction (a : (ι → ℤ) → ℝ) (α : ℝ) (ℓ : ℕ)
    (υ : UnitAddTorus ι → ℝ) : ℝ :=
  ⨆ m : {m : ι → ℤ // m ≠ 0},
    ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ * (a m.1 / a (ℓ • m.1)) ^ (α / 2)

theorem fourierScaleContraction_def (a : (ι → ℤ) → ℝ) (α : ℝ) (ℓ : ℕ)
    (υ : UnitAddTorus ι → ℝ) :
    fourierScaleContraction a α ℓ υ =
      ⨆ m : {m : ι → ℤ // m ≠ 0},
        ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
          (a m.1 / a (ℓ • m.1)) ^ (α / 2) := by rfl

private lemma rpow_half_sq_mul_neg {x y α : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ((x / y) ^ (α / 2)) ^ 2 * x ^ (-α) = y ^ (-α) := by
  rw [← Real.rpow_natCast, Nat.cast_two, ← Real.rpow_mul (div_pos hx hy).le,
    div_mul_cancel₀ _ two_ne_zero, Real.div_rpow hx.le hy.le, Real.rpow_neg hx.le,
    Real.rpow_neg hy.le, div_mul_eq_mul_div,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hx α).ne', one_div]

/-- Exact weighted Hilbert-scale norm identity $\|P f\|_\alpha^2 =
\sum_{m \ne 0} a_{\ell m}^{-\alpha} |\widehat{\upsilon}(m)|^2 |\widehat{f}(m)|^2$. -/
theorem fourierScaleNormSq_markovBochnerFun {a : (ι → ℤ) → ℝ} (_ha : ∀ m, m ≠ 0 → 0 < a m)
    (α : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ}
    (hυ : IsTorusProbDensity υ) (f : C(UnitAddTorus ι, ℂ)) :
    fourierScaleNormSq a α (markovBochnerFun (torusLinearNoiseKernel ℓ ω hυ) f) =
      ∑' m : {m : ι → ℤ // m ≠ 0},
        a (ℓ • m.1) ^ (-α) * ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ ^ 2 *
          ‖UnitAddTorus.mFourierCoeff f m.1‖ ^ 2 := by
  let P := torusLinearNoiseKernel ℓ ω hυ
  let inc : {m : ι → ℤ // m ≠ 0} → {n : ι → ℤ // n ≠ 0} :=
    fun m ↦ ⟨ℓ • m.1, nsmul_ne_zero_of_ne_zero hℓ m.2⟩
  have hinc_inj : Function.Injective inc :=
    fun m₁ m₂ h ↦ Subtype.ext (nsmul_strict_injective hℓ (congrArg Subtype.val h))
  let F : {n : ι → ℤ // n ≠ 0} → ℝ :=
    fun n ↦ a n.1 ^ (-α) * ‖UnitAddTorus.mFourierCoeff (markovBochnerFun P f) n.1‖ ^ 2
  have hsupp : Function.support F ⊆ Set.range inc := fun n hn ↦ by
    by_contra hnot; apply hn; dsimp only [F]
    have hn' : n.1 ∉ Set.range (fun m : ι → ℤ ↦ ℓ • m) := by
      rintro ⟨m, hm⟩
      by_cases hm0 : m = 0
      · subst hm0; simp at hm; exact n.2 hm.symm
      · exact hnot ⟨⟨m, hm0⟩, Subtype.ext hm⟩
    rw [mFourierCoeff_markovBochnerFun_of_continuous hℓ ω hυ f n.1]
    have hzero : (∑' m : ι → ℤ, if ℓ • m = n.1 then
        UnitAddTorus.mFourier m ω * UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m) *
          UnitAddTorus.mFourierCoeff f m else 0) = 0 :=
      (tsum_congr fun m ↦ ite_eq_right_iff.mpr fun h ↦ (hn' ⟨m, h⟩).elim).trans tsum_zero
    rw [hzero, norm_zero, sq_eq_zero_iff.mpr rfl, mul_zero]
  rw [fourierScaleNormSq_def, ← hinc_inj.tsum_eq hsupp]
  refine tsum_congr fun m ↦ ?_
  dsimp only [Function.comp_def, F, inc]
  rw [mFourierCoeff_markovBochnerFun_of_continuous hℓ ω hυ f (ℓ • m.1)]
  have hsing : (∑' m' : ι → ℤ, if ℓ • m' = ℓ • m.1 then
      UnitAddTorus.mFourier m' ω * UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m') *
        UnitAddTorus.mFourierCoeff f m' else 0) =
      UnitAddTorus.mFourier m.1 ω * UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) (-m.1) *
        UnitAddTorus.mFourierCoeff f m.1 := by
    refine (tsum_eq_single m.1 (L := SummationFilter.unconditional _) fun m' hm' ↦ ?_).trans
      (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
    exact ite_eq_right_iff.mpr fun h ↦ (hm' (nsmul_strict_injective hℓ h)).elim
  rw [hsing, norm_mul, norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul,
    norm_mFourierCoeff_ofReal_neg, mul_pow, mul_assoc]

/-- Weighted Hilbert-scale contraction bound $\|P f\|_\alpha^2 \le R_\alpha^2 \|f\|_\alpha^2$. -/
theorem fourierScaleNormSq_markovBochnerFun_le {a : (ι → ℤ) → ℝ} (ha : ∀ m, m ≠ 0 → 0 < a m)
    {α : ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ}
    (hυ : IsTorusProbDensity υ)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    {f : C(UnitAddTorus ι, ℂ)}
    (hf : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦
      a m.1 ^ (-α) * ‖UnitAddTorus.mFourierCoeff f m.1‖ ^ 2) :
    fourierScaleNormSq a α (markovBochnerFun (torusLinearNoiseKernel ℓ ω hυ) f) ≤
      fourierScaleContraction a α ℓ υ ^ 2 * fourierScaleNormSq a α f := by
  rw [fourierScaleNormSq_markovBochnerFun ha α hℓ ω hυ f, fourierScaleNormSq_def]
  let R := fourierScaleContraction a α ℓ υ
  have hterm (m : {m : ι → ℤ // m ≠ 0}) :
      a (ℓ • m.1) ^ (-α) * ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ ^ 2 *
          ‖UnitAddTorus.mFourierCoeff f m.1‖ ^ 2 ≤
        R ^ 2 * (a m.1 ^ (-α) * ‖UnitAddTorus.mFourierCoeff f m.1‖ ^ 2) := by
    have ham := ha m.1 m.2
    have halm := ha (ℓ • m.1) (nsmul_ne_zero_of_ne_zero hℓ m.2)
    have hratio_sq : (‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2)) ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (div_pos ham halm).le _))
        (le_ciSup hbdd m) 2
    calc a (ℓ • m.1) ^ (-α) * ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ ^ 2 *
            ‖UnitAddTorus.mFourierCoeff f m.1‖ ^ 2
        = (‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
              (a m.1 / a (ℓ • m.1)) ^ (α / 2)) ^ 2 *
            (a m.1 ^ (-α) * ‖UnitAddTorus.mFourierCoeff f m.1‖ ^ 2) := by
          rw [mul_pow, ← rpow_half_sq_mul_neg ham halm]; ring
      _ ≤ R ^ 2 * (a m.1 ^ (-α) * ‖UnitAddTorus.mFourierCoeff f m.1‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hratio_sq
            (mul_nonneg (Real.rpow_nonneg ham.le _) (sq_nonneg _))
  have hLHS_sum : Summable (fun m : {m : ι → ℤ // m ≠ 0} ↦
      a (ℓ • m.1) ^ (-α) * ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ ^ 2 *
        ‖UnitAddTorus.mFourierCoeff f m.1‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (mul_nonneg
        (Real.rpow_nonneg (ha (ℓ • m.1) (nsmul_ne_zero_of_ne_zero hℓ m.2)).le _) (sq_nonneg _))
      (sq_nonneg _)) hterm (hf.mul_left (R ^ 2))
  exact (hLHS_sum.tsum_le_tsum hterm (hf.mul_left _)).trans_eq tsum_mul_left

/-- Mode sharpness of `fourierScaleContraction` on each Fourier character $e_m$ ($m \ne 0$). -/
theorem fourierScaleNormSq_markovBochnerFun_mFourier {a : (ι → ℤ) → ℝ}
    (ha : ∀ m, m ≠ 0 → 0 < a m) (α : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι)
    {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ) {m : ι → ℤ} (hm : m ≠ 0) :
    fourierScaleNormSq a α
        (markovBochnerFun (torusLinearNoiseKernel ℓ ω hυ) (UnitAddTorus.mFourier m)) =
      (‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m‖ *
        (a m / a (ℓ • m)) ^ (α / 2)) ^ 2 *
        fourierScaleNormSq a α (UnitAddTorus.mFourier m) := by
  rw [fourierScaleNormSq_markovBochnerFun ha α hℓ ω hυ (UnitAddTorus.mFourier m),
    fourierScaleNormSq_def]
  have hsing_coe (k : {k : ι → ℤ // k ≠ 0}) :
      ‖UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier m) k.1‖ ^ 2 =
        if k = ⟨m, hm⟩ then 1 else 0 := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_apply]
    by_cases hk : k = ⟨m, hm⟩
    · subst hk; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hk (Subtype.ext h)).elim,
        ite_eq_right_iff.mpr fun h ↦ (hk h).elim]; simp
  have hRHS_eq : ∑' k : {k : ι → ℤ // k ≠ 0},
      a k.1 ^ (-α) * ‖UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier m) k.1‖ ^ 2 =
      a m ^ (-α) := by
    have hfun : (fun k : {k : ι → ℤ // k ≠ 0} ↦
        a k.1 ^ (-α) * ‖UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier m) k.1‖ ^ 2) =
        fun k ↦ if k = ⟨m, hm⟩ then a m ^ (-α) else 0 := funext fun k ↦ by
      rw [hsing_coe k]
      split_ifs with hk
      · subst hk; simp
      · simp
    rw [hfun, tsum_ite_eq]
  have hLHS_eq : ∑' k : {k : ι → ℤ // k ≠ 0},
      a (ℓ • k.1) ^ (-α) * ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) k.1‖ ^ 2 *
        ‖UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier m) k.1‖ ^ 2 =
      a (ℓ • m) ^ (-α) * ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m‖ ^ 2 := by
    have hfun : (fun k : {k : ι → ℤ // k ≠ 0} ↦
        a (ℓ • k.1) ^ (-α) * ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) k.1‖ ^ 2 *
          ‖UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier m) k.1‖ ^ 2) =
        fun k ↦ if k = ⟨m, hm⟩ then
          a (ℓ • m) ^ (-α) * ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m‖ ^ 2
        else 0 := funext fun k ↦ by
      rw [hsing_coe k]
      split_ifs with hk
      · subst hk; simp
      · simp
    rw [hfun, tsum_ite_eq]
  rw [hRHS_eq, hLHS_eq, mul_pow,
    ← rpow_half_sq_mul_neg (ha m hm) (ha (ℓ • m) (nsmul_ne_zero_of_ne_zero hℓ hm))]
  ring

private lemma integral_star_mFourier_bind (ℓ : ℕ) (ω : UnitAddTorus ι)
    {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (μ : Measure (UnitAddTorus ι)) [IsProbabilityMeasure μ] (m : ι → ℤ) :
    ∫ y, star (UnitAddTorus.mFourier m y) ∂((torusLinearNoiseKernel ℓ ω hυ) ∘ₘ μ) =
      UnitAddTorus.mFourier (-m) ω * UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m *
        ∫ x, star (UnitAddTorus.mFourier (ℓ • m) x) ∂μ := by
  let P := torusLinearNoiseKernel ℓ ω hυ
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  have hint_comp : Integrable (fun y ↦ star (UnitAddTorus.mFourier m y))
      ((P ∘ₖ Kernel.const Unit μ) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact integrable_of_continuous (continuous_star.comp (UnitAddTorus.mFourier m).continuous)
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hint_comp, Kernel.const_apply]
  have hinner (x : UnitAddTorus ι) :
      ∫ y, star (UnitAddTorus.mFourier m y) ∂P x =
        (UnitAddTorus.mFourier (-m) ω * UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m) *
          star (UnitAddTorus.mFourier (ℓ • m) x) := by
    have heq1 : (fun y : UnitAddTorus ι ↦ star (UnitAddTorus.mFourier m y)) =
        fun y ↦ UnitAddTorus.mFourier (-m) y := funext fun _ ↦ UnitAddTorus.mFourier_neg.symm
    have heq2 : UnitAddTorus.mFourier (ℓ • (-m)) x = star (UnitAddTorus.mFourier (ℓ • m) x) := by
      rw [smul_neg, UnitAddTorus.mFourier_neg]; rfl
    rw [heq1, integral_mFourier_torusLinearNoiseKernel ℓ ω hυ (-m) x, neg_neg, heq2]
  exact (integral_congr_ae (.of_forall hinner)).trans (integral_const_mul _ _)

private lemma summable_fourierSignedDualNormSq_volume_right {a : (ι → ℤ) → ℝ}
    (ha : ∀ m, m ≠ 0 → 0 < a m) {α : ℝ}
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    (τ : Measure (UnitAddTorus ι)) [IsProbabilityMeasure τ] :
    Summable fun k : {k : ι → ℤ // k ≠ 0} ↦
      a k.1 ^ α * ‖∫ x, star (UnitAddTorus.mFourier k.1 x) ∂τ‖ ^ 2 := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (ha k.1 k.2).le _) (sq_nonneg _))
    (fun k ↦ mul_le_of_le_one_right (Real.rpow_nonneg (ha k.1 k.2).le _) ?_) hκ
  refine pow_le_one₀ (norm_nonneg _) ?_
  have hn : ∀ x : UnitAddTorus ι, ‖star (UnitAddTorus.mFourier k.1 x)‖ = (1 : ℝ) := fun x ↦ by
    rw [norm_star, UnitAddTorus.norm_mFourier_apply]
  calc ‖∫ x, star (UnitAddTorus.mFourier k.1 x) ∂τ‖
      ≤ ∫ x, ‖star (UnitAddTorus.mFourier k.1 x)‖ ∂τ := norm_integral_le_integral_norm _
    _ = ∫ _, (1 : ℝ) ∂τ := integral_congr_ae (.of_forall hn)
    _ = 1 := by simp

private lemma fourierSignedDualNormSq_comp_volume_term_le {a : (ι → ℤ) → ℝ}
    (ha : ∀ m, m ≠ 0 → 0 < a m) {α : ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι)
    {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (μ : Measure (UnitAddTorus ι)) [IsProbabilityMeasure μ] (m : {m : ι → ℤ // m ≠ 0}) :
    a m.1 ^ α *
        ‖∫ y, star (UnitAddTorus.mFourier m.1 y) ∂((torusLinearNoiseKernel ℓ ω hυ) ∘ₘ μ)‖ ^ 2 ≤
      fourierScaleContraction a α ℓ υ ^ 2 *
        (a (ℓ • m.1) ^ α * ‖∫ x, star (UnitAddTorus.mFourier (ℓ • m.1) x) ∂μ‖ ^ 2) := by
  have ham := ha m.1 m.2
  have halm := ha (ℓ • m.1) (nsmul_ne_zero_of_ne_zero hℓ m.2)
  have hpow_eq : ((a m.1 / a (ℓ • m.1)) ^ (α / 2)) ^ 2 * a (ℓ • m.1) ^ α = a m.1 ^ α := by
    rw [← Real.rpow_natCast, Nat.cast_two, ← Real.rpow_mul (div_pos ham halm).le,
      div_mul_cancel₀ _ two_ne_zero, Real.div_rpow ham.le halm.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos halm α).ne']
  have hratio_sq : (‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
      (a m.1 / a (ℓ • m.1)) ^ (α / 2)) ^ 2 ≤ fourierScaleContraction a α ℓ υ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (div_pos ham halm).le _))
      (le_ciSup hbdd m) 2
  rw [integral_star_mFourier_bind ℓ ω hυ μ m.1, norm_mul, norm_mul,
    UnitAddTorus.norm_mFourier_apply, one_mul, mul_pow]
  have hid : a m.1 ^ α * (‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ ^ 2 *
      ‖∫ x, star (UnitAddTorus.mFourier (ℓ • m.1) x) ∂μ‖ ^ 2) =
      (‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2)) ^ 2 *
      (a (ℓ • m.1) ^ α * ‖∫ x, star (UnitAddTorus.mFourier (ℓ • m.1) x) ∂μ‖ ^ 2) := by
    rw [mul_pow, ← hpow_eq]; ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right hratio_sq
    (mul_nonneg (Real.rpow_nonneg halm.le _) (sq_nonneg _))

private lemma tsum_fourier_comp_le {β : Type*} (f g : β → ℝ) (inc : β → β)
    (hinc : Function.Injective inc) (hf : Summable f) (hg : Summable g)
    (hg_nn : ∀ k, 0 ≤ g k) (c : ℝ) (hc : 0 ≤ c) (hle : ∀ m, f m ≤ c * g (inc m)) :
    (∑' m, f m) ≤ c * ∑' k, g k :=
  calc ∑' m, f m
      ≤ ∑' m, c * g (inc m) := hf.tsum_le_tsum hle ((hg.comp_injective hinc).mul_left c)
    _ = c * ∑' m, g (inc m) := tsum_mul_left
    _ ≤ c * ∑' k, g k :=
        mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj hg hg_nn hinc) hc

private lemma fourierSignedDualNormSq_comp_volume_le {a : (ι → ℤ) → ℝ}
    (ha : ∀ m, m ≠ 0 → 0 < a m) {α : ℝ}
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ}
    (hυ : IsTorusProbDensity υ)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (μ : Measure (UnitAddTorus ι)) [IsProbabilityMeasure μ] :
    fourierSignedDualNormSq a α ((torusLinearNoiseKernel ℓ ω hυ) ∘ₘ μ) volume ≤
      fourierScaleContraction a α ℓ υ ^ 2 * fourierSignedDualNormSq a α μ volume := by
  let inc : {m : ι → ℤ // m ≠ 0} → {k : ι → ℤ // k ≠ 0} :=
    fun m ↦ ⟨ℓ • m.1, nsmul_ne_zero_of_ne_zero hℓ m.2⟩
  have hinc_inj : Function.Injective inc :=
    fun m₁ m₂ h ↦ Subtype.ext (nsmul_strict_injective hℓ (congrArg Subtype.val h))
  have hf_sum : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α *
      ‖∫ y, star (UnitAddTorus.mFourier m.1 y) ∂((torusLinearNoiseKernel ℓ ω hυ) ∘ₘ μ)‖ ^ 2 :=
    summable_fourierSignedDualNormSq_volume_right ha hκ ((torusLinearNoiseKernel ℓ ω hυ) ∘ₘ μ)
  have hg_sum : Summable fun k : {k : ι → ℤ // k ≠ 0} ↦
      a k.1 ^ α * ‖∫ x, star (UnitAddTorus.mFourier k.1 x) ∂μ‖ ^ 2 :=
    summable_fourierSignedDualNormSq_volume_right ha hκ μ
  have hle : ∀ m : {m : ι → ℤ // m ≠ 0},
      a m.1 ^ α *
          ‖∫ y, star (UnitAddTorus.mFourier m.1 y) ∂((torusLinearNoiseKernel ℓ ω hυ) ∘ₘ μ)‖ ^ 2 ≤
        fourierScaleContraction a α ℓ υ ^ 2 *
          (a (inc m).1 ^ α * ‖∫ x, star (UnitAddTorus.mFourier (inc m).1 x) ∂μ‖ ^ 2) :=
    fun m ↦ fourierSignedDualNormSq_comp_volume_term_le ha hℓ ω hυ hbdd μ m
  rw [fourierSignedDualNormSq_volume_right a α ((torusLinearNoiseKernel ℓ ω hυ) ∘ₘ μ),
    fourierSignedDualNormSq_volume_right a α μ]
  exact tsum_fourier_comp_le _ _ inc hinc_inj hf_sum hg_sum
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (ha k.1 k.2).le _) (sq_nonneg _))
    (fourierScaleContraction a α ℓ υ ^ 2) (sq_nonneg _) hle

private lemma mmd_fourierScaleFeature_oneStep_le {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a) {α : ℝ}
    (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ}
    (hυ : IsTorusProbDensity υ)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (μ : Measure (UnitAddTorus ι)) [IsProbabilityMeasure μ] :
    mmd (fourierScaleFeature ha hκ) ((torusLinearNoiseKernel ℓ ω hυ) ∘ₘ μ) volume ≤
      fourierScaleContraction a α ℓ υ * mmd (fourierScaleFeature ha hκ) μ volume := by
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  have hR0 : 0 ≤ fourierScaleContraction a α ℓ υ := Real.iSup_nonneg fun m ↦ mul_nonneg
    (norm_nonneg _)
    (Real.rpow_nonneg (div_pos (ha.pos m.2) (ha.pos (nsmul_ne_zero_of_ne_zero hℓ m.2))).le _)
  have hsq : mmd (fourierScaleFeature ha hκ) ((torusLinearNoiseKernel ℓ ω hυ) ∘ₘ μ) volume ^ 2 ≤
      (fourierScaleContraction a α ℓ υ * mmd (fourierScaleFeature ha hκ) μ volume) ^ 2 := by
    rw [mmd_fourierScaleFeature_sq ha hκ, mul_pow, mmd_fourierScaleFeature_sq ha hκ]
    exact fourierSignedDualNormSq_comp_volume_le (fun _ ↦ ha.pos) hκ hℓ ω hυ hbdd μ
  exact le_of_sq_le_sq hsq (mul_nonneg hR0 (mmd_nonneg _ _ _))

/-- Uniform $n$-step MMD contraction for `torusLinearNoiseKernel ℓ ω hυ` toward `volume`:
$\mathrm{MMD}_\alpha(\mu P^n, \pi) \le \kappa_\alpha R_\alpha^n$. -/
theorem mmd_fourierScaleFeature_pow_comp_le {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a)
    {α : ℝ} (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ}
    (hυ : IsTorusProbDensity υ)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (μ : Measure (UnitAddTorus ι)) [IsProbabilityMeasure μ] (n : ℕ) :
    mmd (fourierScaleFeature ha hκ)
        (((torusLinearNoiseKernel ℓ ω hυ) ^ n : Kernel _ _) ∘ₘ μ) volume ≤
      fourierScaleConst a α * fourierScaleContraction a α ℓ υ ^ n := by
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  have hR0 : 0 ≤ fourierScaleContraction a α ℓ υ := Real.iSup_nonneg fun m ↦ mul_nonneg
    (norm_nonneg _)
    (Real.rpow_nonneg (div_pos (ha.pos m.2) (ha.pos (nsmul_ne_zero_of_ne_zero hℓ m.2))).le _)
  induction n with
  | zero =>
    have h0 : (((torusLinearNoiseKernel ℓ ω hυ) ^ 0 : Kernel _ _) ∘ₘ μ) = μ := by
      simp [Kernel.one_def]
    rw [h0, pow_zero, mul_one]
    have hsq : mmd (fourierScaleFeature ha hκ) μ volume ^ 2 ≤ fourierScaleConst a α ^ 2 := by
      rw [mmd_fourierScaleFeature_sq ha hκ]
      exact fourierSignedDualNormSq_prob_volume_le (fun m hm ↦ (ha.pos hm).le) hκ μ
    exact le_of_sq_le_sq hsq (fourierScaleConst_nonneg a α)
  | succ n ih =>
    have hsucc : (((torusLinearNoiseKernel ℓ ω hυ) ^ (n + 1) : Kernel _ _) ∘ₘ μ) =
        (torusLinearNoiseKernel ℓ ω hυ) ∘ₘ
          (((torusLinearNoiseKernel ℓ ω hυ) ^ n : Kernel _ _) ∘ₘ μ) := by
      rw [Nat.add_comm n 1, pow_add, pow_one]
      exact (Measure.comp_assoc (μ := μ)
        (κ := (torusLinearNoiseKernel ℓ ω hυ) ^ n) (η := torusLinearNoiseKernel ℓ ω hυ)).symm
    calc mmd (fourierScaleFeature ha hκ)
            (((torusLinearNoiseKernel ℓ ω hυ) ^ (n + 1) : Kernel _ _) ∘ₘ μ) volume
        = mmd (fourierScaleFeature ha hκ) ((torusLinearNoiseKernel ℓ ω hυ) ∘ₘ
            (((torusLinearNoiseKernel ℓ ω hυ) ^ n : Kernel _ _) ∘ₘ μ)) volume := by rw [hsucc]
      _ ≤ fourierScaleContraction a α ℓ υ * mmd (fourierScaleFeature ha hκ)
            (((torusLinearNoiseKernel ℓ ω hυ) ^ n : Kernel _ _) ∘ₘ μ) volume :=
          mmd_fourierScaleFeature_oneStep_le ha hκ hℓ ω hυ hbdd _
      _ ≤ fourierScaleContraction a α ℓ υ *
            (fourierScaleConst a α * fourierScaleContraction a α ℓ υ ^ n) :=
          mul_le_mul_of_nonneg_left ih hR0
      _ = fourierScaleConst a α * fourierScaleContraction a α ℓ υ ^ (n + 1) := by
          rw [pow_succ']; ring

/-- Uniform geometric MMD relaxation (`IsUniformMMDRelaxed`) for `torusLinearNoiseKernel ℓ ω hυ`
whenever $R_\alpha < 1$. -/
theorem isUniformMMDRelaxed_torusLinearNoiseKernel {a : (ι → ℤ) → ℝ}
    (ha : IsSymmetricFourierWeight a)
    {α : ℝ} (hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ a m.1 ^ α)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ}
    (hυ : IsTorusProbDensity υ)
    (hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (a m.1 / a (ℓ • m.1)) ^ (α / 2)))
    (hR : fourierScaleContraction a α ℓ υ < 1) :
    IsUniformMMDRelaxed (torusLinearNoiseKernel ℓ ω hυ) volume (fourierScaleFeature ha hκ)
      (fourierScaleConst a α) (fourierScaleContraction a α ℓ υ) := by
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  have hsm : StronglyMeasurable (fourierScaleFeature ha hκ) :=
    stronglyMeasurable_fourierScaleFeature ha hκ
  have hbddϕ : ∀ x, ‖fourierScaleFeature ha hκ x‖ ≤ fourierScaleConst a α :=
    fun x ↦ (norm_fourierScaleFeature ha hκ x).le
  have hR0 : 0 ≤ fourierScaleContraction a α ℓ υ := Real.iSup_nonneg fun m ↦ mul_nonneg
    (norm_nonneg _) (Real.rpow_nonneg (div_pos (ha.pos m.2)
      (ha.pos (nsmul_ne_zero_of_ne_zero hℓ m.2))).le _)
  refine IsUniformMMDRelaxed.of_norm_le hsm hbddϕ (fourierScaleConst_nonneg a α) hR0 hR
    fun n x ↦ ?_
  have h := mmd_fourierScaleFeature_pow_comp_le ha hκ hℓ ω hυ hbdd (Measure.dirac x) n
  rwa [Measure.dirac_bind ((torusLinearNoiseKernel ℓ ω hυ) ^ n).measurable x] at h

end TorusLinearNoiseContraction

end Papers.arxiv_2610_13916
