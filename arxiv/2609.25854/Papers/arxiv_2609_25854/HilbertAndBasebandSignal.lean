module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Georg Brachtendorf, Kai Bittner, "A
   Multirate Transient Simulation Technique for Circuits described by Integro-Differential
   Equations", arXiv:2609.25854, https://arxiv.org/abs/2609.25854. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25854.PeriodicDiracAndFourier
public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Hilbert Transform, Analytic Signals, and Equivalent Complex Baseband Signal

This module formalizes Section 6.1.1 (Steps 1–2) and Remark 6.1 of Hans Georg Brachtendorf and Kai
Bittner, *A Multirate Transient Simulation Technique for Circuits described by Integro-Differential
Equations* (`arXiv:2609.25854`), under standard Lean axioms.

## Main declarations

* `hilbertL2`, `analyticMultiplierPos`, `analyticMultiplierNeg`, `analyticSignalPosL2`,
  `analyticSignalNegL2`: `L²` Hilbert transform on `ℝ` (matching `MeasureTheory.hilbertTransform`
  on `ℂ` and `TauCeti.rieszTransform F (1 : ℝ)` on any complex Hilbert space `F`) and the
  analytic-signal operators `1 ± I • H` with frequency-domain multipliers `1 ± sign ω`.
* `IsRealValuedL2`, `IsRealValuedL2C`, `isRealValuedL2_hilbertTransform`,
  `isRealValuedL2C_hilbertL2`: real-valuedness preservation under the Hilbert transform.
* `modulateSym`, `modulateL2`, `ecbSignalL2`, `basebandInphase`, `basebandQuadrature`,
  `basebandInphaseVec`, `basebandQuadratureVec`, `rfSignalFromEcbL2`, `rfSignalFromEcbVecL2`,
  `ae_rfSignalFromEcbL2_ecbSignalL2`, `ae_rfSignalFromEcbVecL2_ecbSignalL2`,
  `norm_ecbSignalL2_of_isRealValued`, `norm_ecbSignalL2_of_isRealValuedC`: modulation, the
  Equivalent Complex Baseband (ECB) signal transform `x_BB = (√2)⁻¹ e^{-j ω₀ t} (x_RF + j H x_RF)`,
  quadrature decomposition, exact inverse reconstruction `x_RF = √2 Re(x_BB e^{j ω₀ t})`, and the
  equal-power theorem.

## Source correspondence

* Section 6.1.1 (Step 1, Hilbert transform and analytic signal): `hilbertL2`,
  `hilbertL2_ℂ_eq_hilbertTransform`, `analyticMultiplierPos`, `analyticMultiplierNeg`,
  `analyticSignalPosL2`, `analyticSignalNegL2`, `coeFn_fourier_analyticSignalPosL2`,
  `isRealValuedL2_hilbertTransform`, `isRealValuedL2C_hilbertL2`.
* Section 6.1.1 (Step 2, modulation, quadrature, inverse reconstruction) and Remark 6.1:
  `modulateL2`, `coeFn_fourier_modulateL2`, `ecbSignalL2`, `coeFn_fourier_ecbSignalL2`,
  `basebandInphase`, `basebandQuadrature`, `rfSignalFromEcbL2`, `rfSignalFromEcbVecL2`,
  `ae_rfSignalFromEcbL2_ecbSignalL2`, `ae_rfSignalFromEcbVecL2_ecbSignalL2`,
  `norm_ecbSignalL2_of_isRealValued`, `norm_ecbSignalL2_of_isRealValuedC`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_25854

open MeasureTheory Filter Topology
open scoped Convolution ENNReal FourierTransform RealInnerProductSpace SchwartzMap

/-! ### Auxiliary `L²` Schwartz-density, postcomposition, and angular-Fourier lemmas -/

private lemma schwartz_seq_tendsto_Lp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : Lp F 2 (volume : Measure ℝ)) :
    ∃ u : ℕ → 𝓢(ℝ, F), Tendsto (fun n ↦ (u n).toLp 2 (volume : Measure ℝ)) atTop (𝓝 f) := by
  have hmem : f ∈ closure (Set.range (SchwartzMap.toLpCLM ℝ F 2 (volume : Measure ℝ))) := by
    rw [(SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := F) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top).closure_range]
    exact Set.mem_univ f
  obtain ⟨v, hv, hvf⟩ := mem_closure_iff_seq_limit.mp hmem
  choose u hu using hv
  refine ⟨u, ?_⟩
  convert hvf using 2 with n
  exact hu n

lemma exists_schwartz_seq_ae_pair {F G H : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedAddCommGroup H]
    (A : Lp F 2 (volume : Measure ℝ) → Lp G 2 (volume : Measure ℝ))
    (B : Lp F 2 (volume : Measure ℝ) → Lp H 2 (volume : Measure ℝ))
    (hA : Continuous A) (hB : Continuous B) (f : Lp F 2 (volume : Measure ℝ)) :
    ∃ ψ : ℕ → 𝓢(ℝ, F),
      (∀ᵐ ξ ∂volume, Tendsto (fun m ↦ (A ((ψ m).toLp 2 volume) : ℝ → G) ξ)
        atTop (𝓝 ((A f : ℝ → G) ξ))) ∧
      (∀ᵐ ξ ∂volume, Tendsto (fun m ↦ (B ((ψ m).toLp 2 volume) : ℝ → H) ξ)
        atTop (𝓝 ((B f : ℝ → H) ξ))) := by
  obtain ⟨φ, hφ⟩ := schwartz_seq_tendsto_Lp f
  obtain ⟨ns, hns, hae₁⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((hA.tendsto f).comp hφ)).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hae₂⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((hB.tendsto f).comp hφ).comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨fun m ↦ φ (ns (ms m)), ?_, hae₂⟩
  exact hae₁.mono fun ξ hξ ↦ hξ.comp hms.tendsto_atTop

theorem fourier_compLpL {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (L : F →L[ℂ] G) (f : Lp F 2 (volume : Measure ℝ)) :
    𝓕 (L.compLpL 2 (volume : Measure ℝ) f) = L.compLpL 2 (volume : Measure ℝ) (𝓕 f) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := F) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top) f ?_ fun φ ↦ ?_
  · exact isClosed_eq
      ((FourierTransform.fourierCLM ℂ (Lp G 2 (volume : Measure ℝ))).continuous.comp
        (L.compLpL 2 (volume : Measure ℝ)).continuous)
      ((L.compLpL 2 (volume : Measure ℝ)).continuous.comp
        (FourierTransform.fourierCLM ℂ (Lp F 2 (volume : Measure ℝ))).continuous)
  · have hcomp : L.compLpL 2 (volume : Measure ℝ) (φ.toLp 2 volume) =
        (φ.postcompCLM L).toLp 2 volume := by
      apply Lp.ext
      filter_upwards [L.coeFn_compLpL (φ.toLp 2 volume),
        (φ.postcompCLM L).coeFn_toLp 2 volume, φ.coeFn_toLp 2 volume] with t h₁ h₂ h₃
      rw [h₁, h₂, h₃, SchwartzMap.postcompCLM_apply]
    have hfour : 𝓕 (φ.postcompCLM L) = (𝓕 φ).postcompCLM L := by
      ext ξ
      rw [SchwartzMap.fourier_coe, SchwartzMap.postcompCLM_apply, SchwartzMap.fourier_coe,
        Real.fourier_eq, Real.fourier_eq]
      have hint : Integrable (fun v : ℝ ↦ 𝐞 (-⟪v, ξ⟫) • ⇑φ v) volume :=
        (Real.fourierIntegral_convergent_iff ξ).mpr φ.integrable
      rw [← L.integral_comp_comm hint]
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      simp only [SchwartzMap.postcompCLM_apply, Circle.smul_def, map_smul]
    rw [SchwartzMap.toLpCLM_apply, hcomp, SchwartzMap.toLp_fourier_eq, hfour,
      SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [(𝓕 φ).postcompCLM L |>.coeFn_toLp 2 volume,
      L.coeFn_compLpL ((𝓕 φ).toLp 2 volume), (𝓕 φ).coeFn_toLp 2 volume] with ξ h₁ h₂ h₃
    rw [h₁, h₂, h₃, SchwartzMap.postcompCLM_apply]

theorem compLpL_fourierMultiplierCLM {F G : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (L : F →L[ℂ] G) (m : Lp ℂ ∞ (volume : Measure ℝ)) :
    L.compLpL 2 (volume : Measure ℝ) ∘L Lp.fourierMultiplierCLM F m =
      Lp.fourierMultiplierCLM G m ∘L L.compLpL 2 (volume : Measure ℝ) := by
  ext1 f
  refine (Lp.fourierTransformₗᵢ ℝ G).injective ?_
  change (𝓕 (L.compLpL 2 volume (Lp.fourierMultiplierCLM F m f)) : Lp G 2 (volume : Measure ℝ)) =
    (𝓕 (Lp.fourierMultiplierCLM G m (L.compLpL 2 volume f)) : Lp G 2 (volume : Measure ℝ))
  rw [fourier_compLpL, Lp.fourier_fourierMultiplierCLM, Lp.fourier_fourierMultiplierCLM,
    fourier_compLpL]
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (m • 𝓕 f : Lp F 2 volume),
    Lp.coeFn_lpSMul (r := 2) m (𝓕 f),
    Lp.coeFn_lpSMul (r := 2) m (L.compLpL 2 volume (𝓕 f)),
    L.coeFn_compLpL (𝓕 f)] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, Pi.smul_apply', Pi.smul_apply', h₄, map_smul]

lemma angFourier_twoPi_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℝ → E) (ξ : ℝ) : angFourier f (2 * Real.pi * ξ) = 𝓕 f ξ := by
  rw [angFourier_def, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

lemma angFourier_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : ℝ → E} (hf : Integrable f volume) (ω : ℝ) :
    L (angFourier f ω) = angFourier (fun t ↦ L (f t)) ω := by
  rw [angFourier_eq_integral, angFourier_eq_integral]
  have hint : Integrable (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) • f t)
      volume := by
    have hcont : Continuous (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) := by
      fun_prop
    refine hf.norm.mono' (hcont.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (.of_forall fun t ↦ ?_)
    have harg : -Complex.I * (ω : ℂ) * (t : ℂ) = ((-(ω * t) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_smul, harg, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← L.integral_comp_comm hint]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  exact map_smul L _ _

/-! ### Step 1: Hilbert transform and analytic signals -/

/-- The `L²` Hilbert transform on `ℝ` with values in a complex Hilbert space `F`, defined as the
unit-direction Riesz transform `TauCeti.rieszTransform F (1 : ℝ)`. -/
def hilbertL2 (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :
    Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  TauCeti.rieszTransform F (1 : ℝ)

lemma hilbertL2_def (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :
    hilbertL2 F = TauCeti.rieszTransform F (1 : ℝ) := rfl

lemma hilbertL2_ℂ_eq_hilbertTransform : hilbertL2 ℂ = MeasureTheory.hilbertTransform := rfl

/-- The Hilbert transform squares to `-id`: `H (H f) = -f`. -/
theorem hilbertL2_comp_hilbertL2 (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] :
    hilbertL2 F ∘L hilbertL2 F = -ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure ℝ)) := by
  simpa [hilbertL2_def] using
    TauCeti.sum_rieszTransform_compL_rieszTransform (F := F) (OrthonormalBasis.singleton Unit ℝ)

@[simp]
theorem hilbertL2_hilbertL2_apply (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (f : Lp F 2 (volume : Measure ℝ)) :
    hilbertL2 F (hilbertL2 F f) = -f := by
  simpa using congrArg (fun T ↦ T f) (hilbertL2_comp_hilbertL2 F)

/-- The Hilbert transform is an isometry on `L²(ℝ, F)`. -/
theorem norm_hilbertL2_apply (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (f : Lp F 2 (volume : Measure ℝ)) :
    ‖hilbertL2 F f‖ = ‖f‖ := by
  have hsq : ‖hilbertL2 F f‖ ^ 2 = ‖f‖ ^ 2 := by
    simpa [hilbertL2_def] using
      TauCeti.sum_norm_rieszTransform_apply_sq (F := F) (OrthonormalBasis.singleton Unit ℝ) f
  nlinarith [norm_nonneg (hilbertL2 F f), norm_nonneg f]

/-- Skew-adjointness of `hilbertL2`: `H† = -H`. -/
theorem adjoint_hilbertL2 (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] :
    ContinuousLinearMap.adjoint (hilbertL2 F) = -hilbertL2 F :=
  TauCeti.adjoint_rieszTransform (1 : ℝ)

/-- Off-support singular-integral representation `(1 / π t) * f` for `hilbertL2 F`. -/
theorem ae_hilbertL2_eq_integral {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (f : Lp F 2 (volume : Measure ℝ)) {s : Set ℝ} (hs : IsCompact s)
    (hf : ∀ᵐ y ∂volume, y ∉ s → f y = 0) :
    ∀ᵐ x ∂volume, x ∉ s →
      hilbertL2 F f x = ∫ y : ℝ, (Real.pi * (x - y))⁻¹ • f y := by
  filter_upwards [TauCeti.ae_rieszTransform_eq_integral (1 : ℝ) f hs hf] with x hx hxs
  simpa [hilbertL2_def, rieszKernel_real_one] using hx hxs

theorem compLpL_hilbertL2 {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (L : F →L[ℂ] G) :
    L.compLpL 2 (volume : Measure ℝ) ∘L hilbertL2 F =
      hilbertL2 G ∘L L.compLpL 2 (volume : Measure ℝ) := by
  rw [hilbertL2_def, hilbertL2_def, TauCeti.rieszTransform_def, TauCeti.rieszTransform_def]
  exact compLpL_fourierMultiplierCLM L (TauCeti.rieszSymbolLp (1 : ℝ))

/-- Exact value of the 1D Riesz symbol `-i ξ / |ξ| = -i sign(ξ)` at every `ξ : ℝ`. -/
lemma rieszSymbol_real_one (ξ : ℝ) :
    TauCeti.rieszSymbol (1 : ℝ) ξ = -Complex.I * (Real.sign ξ : ℂ) := by
  rw [TauCeti.rieszSymbol_apply]
  congr 1
  norm_cast
  simp only [RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs]
  rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt, div_neg, div_self hlt.ne]
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt, div_self hgt.ne']

/-- Fourier-side action of `hilbertL2`: `𝓕 (H x) ξ = -i sign(ξ) (𝓕 x ξ)` a.e. -/
theorem coeFn_fourier_hilbertL2 (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (x : Lp F 2 (volume : Measure ℝ)) :
    (𝓕 (hilbertL2 F x) : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (-Complex.I * (Real.sign ξ : ℂ)) • (𝓕 x : Lp F 2 (volume : Measure ℝ)) ξ := by
  rw [hilbertL2_def, TauCeti.fourier_rieszTransform]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ))
      (𝓕 x : Lp F 2 (volume : Measure ℝ)),
    TauCeti.coeFn_rieszSymbolLp (1 : ℝ)] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply', h₂, rieszSymbol_real_one]

/-- Positive analytic-signal frequency multiplier `H_RF^+(ω) = 1 + sign(ω)`. -/
def analyticMultiplierPos (ω : ℝ) : ℂ := ((1 + Real.sign ω : ℝ) : ℂ)

lemma analyticMultiplierPos_def (ω : ℝ) :
    analyticMultiplierPos ω = ((1 + Real.sign ω : ℝ) : ℂ) := rfl

@[simp, grind =]
lemma analyticMultiplierPos_apply (ω : ℝ) :
    analyticMultiplierPos ω = ((1 + Real.sign ω : ℝ) : ℂ) := rfl

/-- Negative analytic-signal frequency multiplier `H_RF^-(ω) = 1 - sign(ω)`. -/
def analyticMultiplierNeg (ω : ℝ) : ℂ := ((1 - Real.sign ω : ℝ) : ℂ)

lemma analyticMultiplierNeg_def (ω : ℝ) :
    analyticMultiplierNeg ω = ((1 - Real.sign ω : ℝ) : ℂ) := rfl

@[simp, grind =]
lemma analyticMultiplierNeg_apply (ω : ℝ) :
    analyticMultiplierNeg ω = ((1 - Real.sign ω : ℝ) : ℂ) := rfl

lemma analyticMultiplierPos_pos {ω : ℝ} (hω : 0 < ω) : analyticMultiplierPos ω = 2 := by
  simp [analyticMultiplierPos, Real.sign_of_pos hω]
  norm_num

lemma analyticMultiplierPos_neg {ω : ℝ} (hω : ω < 0) : analyticMultiplierPos ω = 0 := by
  simp [analyticMultiplierPos, Real.sign_of_neg hω]

lemma analyticMultiplierNeg_pos {ω : ℝ} (hω : 0 < ω) : analyticMultiplierNeg ω = 0 := by
  simp [analyticMultiplierNeg, Real.sign_of_pos hω]

lemma analyticMultiplierNeg_neg {ω : ℝ} (hω : ω < 0) : analyticMultiplierNeg ω = 2 := by
  simp [analyticMultiplierNeg, Real.sign_of_neg hω]
  norm_num

lemma real_sign_mul_pos {a ω : ℝ} (ha : 0 < a) : Real.sign (a * ω) = Real.sign ω := by
  rcases lt_trichotomy ω 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hlt)]
  · simp
  · rw [Real.sign_of_pos hgt, Real.sign_of_pos (mul_pos ha hgt)]

lemma analyticMultiplierPos_twoPi_mul (ξ : ℝ) :
    analyticMultiplierPos (2 * Real.pi * ξ) = analyticMultiplierPos ξ := by
  simp [analyticMultiplierPos, real_sign_mul_pos Real.two_pi_pos]

lemma analyticMultiplierNeg_twoPi_mul (ξ : ℝ) :
    analyticMultiplierNeg (2 * Real.pi * ξ) = analyticMultiplierNeg ξ := by
  simp [analyticMultiplierNeg, real_sign_mul_pos Real.two_pi_pos]

/-- Positive analytic-signal operator `x ↦ x + j H x` on `L²(ℝ, F)`. -/
def analyticSignalPosL2 (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] : Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure ℝ)) + Complex.I • hilbertL2 F

lemma analyticSignalPosL2_def (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] :
    analyticSignalPosL2 F =
      ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure ℝ)) + Complex.I • hilbertL2 F := rfl

@[simp, grind =]
lemma analyticSignalPosL2_apply (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (x : Lp F 2 (volume : Measure ℝ)) :
    analyticSignalPosL2 F x = x + Complex.I • hilbertL2 F x := rfl

/-- Negative analytic-signal operator `x ↦ x - j H x` on `L²(ℝ, F)`. -/
def analyticSignalNegL2 (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] : Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure ℝ)) - Complex.I • hilbertL2 F

lemma analyticSignalNegL2_def (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] :
    analyticSignalNegL2 F =
      ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure ℝ)) - Complex.I • hilbertL2 F := rfl

@[simp, grind =]
lemma analyticSignalNegL2_apply (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (x : Lp F 2 (volume : Measure ℝ)) :
    analyticSignalNegL2 F x = x - Complex.I • hilbertL2 F x := rfl

theorem compLpL_analyticSignalPosL2 {F G : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (L : F →L[ℂ] G) :
    L.compLpL 2 (volume : Measure ℝ) ∘L analyticSignalPosL2 F =
      analyticSignalPosL2 G ∘L L.compLpL 2 (volume : Measure ℝ) := by
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, analyticSignalPosL2_apply, map_add, map_smul]
  have hH := congrArg (fun T ↦ T f) (compLpL_hilbertL2 L)
  simp only [ContinuousLinearMap.comp_apply] at hH
  rw [hH]

/-- Frequency-domain characterization of `analyticSignalPosL2`:
`𝓕 (x + j H x) ξ = (1 + sign(ξ)) 𝓕 x ξ` a.e. -/
theorem coeFn_fourier_analyticSignalPosL2 (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (x : Lp F 2 (volume : Measure ℝ)) :
    (𝓕 (analyticSignalPosL2 F x) : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ analyticMultiplierPos ξ • (𝓕 x : Lp F 2 (volume : Measure ℝ)) ξ := by
  have hadd : (𝓕 (analyticSignalPosL2 F x) : Lp F 2 (volume : Measure ℝ)) =
      𝓕 x + Complex.I • 𝓕 (hilbertL2 F x) := by
    rw [analyticSignalPosL2_apply, FourierAdd.fourier_add, FourierSMul.fourier_smul]
  rw [hadd]
  filter_upwards [Lp.coeFn_add (𝓕 x : Lp F 2 (volume : Measure ℝ))
      (Complex.I • (𝓕 (hilbertL2 F x) : Lp F 2 (volume : Measure ℝ))),
    Lp.coeFn_smul Complex.I (𝓕 (hilbertL2 F x) : Lp F 2 (volume : Measure ℝ)),
    coeFn_fourier_hilbertL2 F x]
    with ξ h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, smul_smul, analyticMultiplierPos_apply]
  have hcoef : (1 : ℂ) + Complex.I * (-Complex.I * (Real.sign ξ : ℂ)) =
      ((1 + Real.sign ξ : ℝ) : ℂ) := by
    push_cast
    calc (1 : ℂ) + Complex.I * (-Complex.I * (Real.sign ξ : ℂ))
        = 1 + -(Complex.I ^ 2) * (Real.sign ξ : ℂ) := by ring
      _ = 1 + (Real.sign ξ : ℂ) := by rw [Complex.I_sq, neg_neg, one_mul]
  nth_rw 1 [← one_smul ℂ ((𝓕 x : Lp F 2 (volume : Measure ℝ)) ξ)]
  rw [← add_smul, hcoef]

/-- Frequency-domain characterization of `analyticSignalNegL2`:
`𝓕 (x - j H x) ξ = (1 - sign(ξ)) 𝓕 x ξ` a.e. -/
theorem coeFn_fourier_analyticSignalNegL2 (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (x : Lp F 2 (volume : Measure ℝ)) :
    (𝓕 (analyticSignalNegL2 F x) : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ analyticMultiplierNeg ξ • (𝓕 x : Lp F 2 (volume : Measure ℝ)) ξ := by
  have hsub : (𝓕 (analyticSignalNegL2 F x) : Lp F 2 (volume : Measure ℝ)) =
      𝓕 x - Complex.I • 𝓕 (hilbertL2 F x) := by
    rw [analyticSignalNegL2_apply, sub_eq_add_neg, FourierAdd.fourier_add,
      ← neg_one_smul ℂ (Complex.I • hilbertL2 F x), FourierSMul.fourier_smul, neg_one_smul,
      FourierSMul.fourier_smul, ← sub_eq_add_neg]
  rw [hsub]
  filter_upwards [Lp.coeFn_sub (𝓕 x : Lp F 2 (volume : Measure ℝ))
      (Complex.I • (𝓕 (hilbertL2 F x) : Lp F 2 (volume : Measure ℝ))),
    Lp.coeFn_smul Complex.I (𝓕 (hilbertL2 F x) : Lp F 2 (volume : Measure ℝ)),
    coeFn_fourier_hilbertL2 F x]
    with ξ h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, smul_smul, analyticMultiplierNeg_apply,
    sub_eq_add_neg, ← neg_smul]
  have hcoef : (1 : ℂ) + -(Complex.I * (-Complex.I * (Real.sign ξ : ℂ))) =
      ((1 - Real.sign ξ : ℝ) : ℂ) := by
    push_cast
    calc (1 : ℂ) + -(Complex.I * (-Complex.I * (Real.sign ξ : ℂ)))
        = 1 + (Complex.I ^ 2) * (Real.sign ξ : ℂ) := by ring
      _ = 1 - (Real.sign ξ : ℂ) := by rw [Complex.I_sq, neg_one_mul, sub_eq_add_neg]
  nth_rw 1 [← one_smul ℂ ((𝓕 x : Lp F 2 (volume : Measure ℝ)) ξ)]
  rw [← add_smul, hcoef]

/-- Angular-frequency form of `analyticSignalPosL2` for `x ∈ L¹ ∩ L²`. -/
theorem coeFn_fourier_analyticSignalPosL2_of_integrable {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {x : ℝ → F} (hx₁ : Integrable x volume)
    (hx₂ : MemLp x 2 volume) :
    (𝓕 (analyticSignalPosL2 F (hx₂.toLp x)) : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ analyticMultiplierPos (2 * Real.pi * ξ) • angFourier x (2 * Real.pi * ξ) := by
  filter_upwards [coeFn_fourier_analyticSignalPosL2 F (hx₂.toLp x),
    hx₁.coeFn_fourier_toLp hx₂] with ξ h₁ h₂
  rw [h₁, h₂, analyticMultiplierPos_twoPi_mul, angFourier_twoPi_mul]

/-- Angular-frequency form of `analyticSignalNegL2` for `x ∈ L¹ ∩ L²`. -/
theorem coeFn_fourier_analyticSignalNegL2_of_integrable {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {x : ℝ → F} (hx₁ : Integrable x volume)
    (hx₂ : MemLp x 2 volume) :
    (𝓕 (analyticSignalNegL2 F (hx₂.toLp x)) : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ analyticMultiplierNeg (2 * Real.pi * ξ) • angFourier x (2 * Real.pi * ξ) := by
  filter_upwards [coeFn_fourier_analyticSignalNegL2 F (hx₂.toLp x),
    hx₁.coeFn_fourier_toLp hx₂] with ξ h₁ h₂
  rw [h₁, h₂, analyticMultiplierNeg_twoPi_mul, angFourier_twoPi_mul]

/-- Predicate expressing that an `L²(ℝ, ℂ)` signal is real-valued almost everywhere. -/
def IsRealValuedL2 (u : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ᵐ t ∂volume, (u t).im = 0

lemma isRealValuedL2_def (u : Lp ℂ 2 (volume : Measure ℝ)) :
    IsRealValuedL2 u ↔ ∀ᵐ t ∂volume, (u t).im = 0 := Iff.rfl

lemma isRealValuedL2_iff_star_eq (u : Lp ℂ 2 (volume : Measure ℝ)) :
    IsRealValuedL2 u ↔ star u = u := by
  rw [isRealValuedL2_def, Lp.ext_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [Lp.coeFn_star u, h] with t ht him
    rw [ht, Pi.star_apply, Complex.star_def, Complex.conj_eq_iff_im.mpr him]
  · filter_upwards [Lp.coeFn_star u, h] with t ht heq
    rw [ht, Pi.star_apply, Complex.star_def] at heq
    exact Complex.conj_eq_iff_im.mp heq

/-- Predicate expressing that an `L²(ℝ, ℂ^N)` signal has real-valued coordinates almost
everywhere. -/
def IsRealValuedL2C {N : ℕ} (u : Lp (CStateVec N) 2 (volume : Measure ℝ)) : Prop :=
  ∀ᵐ t ∂volume, ∀ j : Fin N, (u t j).im = 0

lemma isRealValuedL2C_def {N : ℕ} (u : Lp (CStateVec N) 2 (volume : Measure ℝ)) :
    IsRealValuedL2C u ↔ ∀ᵐ t ∂volume, ∀ j : Fin N, (u t j).im = 0 := Iff.rfl

lemma isRealValuedL2C_iff_forall_proj {N : ℕ} (u : Lp (CStateVec N) 2 (volume : Measure ℝ)) :
    IsRealValuedL2C u ↔ ∀ j : Fin N,
      IsRealValuedL2 ((EuclideanSpace.proj j : CStateVec N →L[ℂ] ℂ).compLpL 2 volume u) := by
  rw [isRealValuedL2C_def, ae_all_iff]
  refine forall_congr' fun j ↦ ?_
  rw [isRealValuedL2_def]
  have hcoe := (EuclideanSpace.proj j : CStateVec N →L[ℂ] ℂ).coeFn_compLpL (μ := volume) u
  exact eventually_congr (hcoe.mono fun t ht ↦ by rw [ht, EuclideanSpace.coe_proj])

private lemma continuous_star_Lp_ℂ :
    Continuous (fun f : Lp ℂ 2 (volume : Measure ℝ) ↦ star f) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun {g} hgf ↦ ?_⟩
  simpa only [dist_eq_norm, ← star_sub, norm_star] using hgf

/-- Conjugate-reflection symmetry of the `L²(ℝ, ℂ)` Fourier transform:
`𝓕 (star u) ξ = star (𝓕 u (-ξ))` a.e. -/
theorem coeFn_fourier_star (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (𝓕 (star u) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ starRingEnd ℂ ((𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) (-ξ)) := by
  have hA : Continuous (fun g : Lp ℂ 2 (volume : Measure ℝ) ↦
      (𝓕 (star g) : Lp ℂ 2 (volume : Measure ℝ))) :=
    (FourierTransform.fourierCLM ℂ (Lp ℂ 2 volume)).continuous.comp continuous_star_Lp_ℂ
  have hB : Continuous (fun g : Lp ℂ 2 (volume : Measure ℝ) ↦
      (𝓕 g : Lp ℂ 2 (volume : Measure ℝ))) :=
    (FourierTransform.fourierCLM ℂ (Lp ℂ 2 volume)).continuous
  obtain ⟨φ, hae₂, hae₁⟩ := exists_schwartz_seq_ae_pair _ _ hA hB u
  have hae₁' := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hae₁
  have hsch : ∀ᵐ ξ ∂volume, ∀ m : ℕ,
      ((𝓕 (star ((φ m).toLp 2 (volume : Measure ℝ))) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ =
        starRingEnd ℂ (((𝓕 ((φ m).toLp 2 (volume : Measure ℝ)) :
          Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) (-ξ)) := by
    refine ae_all_iff.mpr fun m ↦ ?_
    set ψ : 𝓢(ℝ, ℂ) := φ m
    have hstar_mem : MemLp (fun t : ℝ ↦ star (ψ t)) 2 volume := (ψ.memLp 2 volume).star
    have hstar_int : Integrable (fun t : ℝ ↦ star (ψ t)) volume :=
      ψ.integrable.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (.of_forall fun t ↦ by simp)
    have hstar_eq : star (ψ.toLp 2 (volume : Measure ℝ)) =
        hstar_mem.toLp (fun t : ℝ ↦ star (ψ t)) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_star (ψ.toLp 2 volume), hstar_mem.coeFn_toLp,
        ψ.coeFn_toLp 2 volume] with t ht₁ ht₂ ht₃
      rw [ht₁, Pi.star_apply, ht₂, ht₃]
    have h1 := hstar_int.coeFn_fourier_toLp hstar_mem
    rw [← hstar_eq] at h1
    have h2 : ∀ ξ : ℝ, 𝓕 (fun t ↦ star (ψ t)) ξ = starRingEnd ℂ (𝓕 (⇑ψ) (-ξ)) := fun ξ ↦ by
      rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul, map_mul, Complex.star_def,
        ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, inner_neg_right, neg_neg]
    have h3 : ((𝓕 (ψ.toLp 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
        𝓕 (⇑ψ) := by
      rw [SchwartzMap.toLp_fourier_eq]
      exact (𝓕 ψ).coeFn_toLp 2 volume
    have h3neg :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h3
    filter_upwards [h1, h3neg] with ξ hξ₁ hξ₃
    rw [hξ₁, h2, ← hξ₃]
  filter_upwards [hae₁', hae₂, hsch] with ξ hξ₁ hξ₂ hξs
  refine tendsto_nhds_unique hξ₂ ?_
  exact ((Complex.continuous_conj.tendsto _).comp hξ₁).congr (fun m ↦ (hξs m).symm)

/-- The Hilbert transform commutes with complex conjugation:
`star (hilbertTransform u) = hilbertTransform (star u)`. -/
theorem star_hilbertTransform (u : Lp ℂ 2 (volume : Measure ℝ)) :
    star (hilbertTransform u) = hilbertTransform (star u) := by
  refine (Lp.fourierTransformₗᵢ ℝ ℂ).injective ?_
  change (𝓕 (star (hilbertL2 ℂ u)) : Lp ℂ 2 (volume : Measure ℝ)) =
    (𝓕 (hilbertL2 ℂ (star u)) : Lp ℂ 2 (volume : Measure ℝ))
  apply Lp.ext
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (coeFn_fourier_hilbertL2 ℂ u)
  filter_upwards [coeFn_fourier_star (hilbertL2 ℂ u), hneg,
    coeFn_fourier_hilbertL2 ℂ (star u), coeFn_fourier_star u] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, Real.sign_neg, Complex.ofReal_neg]
  ring

/-- The Hilbert transform preserves real-valuedness on `L²(ℝ, ℂ)`. -/
theorem isRealValuedL2_hilbertTransform {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : IsRealValuedL2 u) : IsRealValuedL2 (hilbertTransform u) := by
  rw [isRealValuedL2_iff_star_eq] at hu ⊢
  rw [star_hilbertTransform, hu]

/-- The Hilbert transform preserves real-valuedness on `L²(ℝ, ℂ^N)`. -/
theorem isRealValuedL2C_hilbertL2 {N : ℕ} {u : Lp (CStateVec N) 2 (volume : Measure ℝ)}
    (hu : IsRealValuedL2C u) : IsRealValuedL2C (hilbertL2 (CStateVec N) u) := by
  rw [isRealValuedL2C_iff_forall_proj] at hu ⊢
  intro j
  have hcomm := congrArg (fun T ↦ T u)
    (compLpL_hilbertL2 (EuclideanSpace.proj j : CStateVec N →L[ℂ] ℂ))
  simp only [ContinuousLinearMap.comp_apply, hilbertL2_ℂ_eq_hilbertTransform] at hcomm
  rw [hcomm]
  exact isRealValuedL2_hilbertTransform (hu j)

/-! ### Step 2: Modulation, ECB signal transform, and equal power -/

/-- Unimodular complex carrier modulation factor `e^{j ω₀ t}`. -/
def modulateSym (ω₀ t : ℝ) : ℂ := Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ))

lemma modulateSym_def (ω₀ : ℝ) :
    modulateSym ω₀ = fun t : ℝ ↦ Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ)) := rfl

@[simp, grind =]
lemma modulateSym_apply (ω₀ t : ℝ) :
    modulateSym ω₀ t = Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ)) := rfl

lemma norm_modulateSym (ω₀ t : ℝ) : ‖modulateSym ω₀ t‖ = 1 := by
  have harg : Complex.I * (ω₀ : ℂ) * (t : ℂ) = ((ω₀ * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [modulateSym_apply, harg, Complex.norm_exp_ofReal_mul_I]

lemma modulateSym_zero (t : ℝ) : modulateSym 0 t = 1 := by
  simp [modulateSym_apply]

lemma modulateSym_add (ω₁ ω₂ t : ℝ) :
    modulateSym (ω₁ + ω₂) t = modulateSym ω₁ t * modulateSym ω₂ t := by
  simp only [modulateSym_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma modulateSym_eq_fourierChar (ω₀ t : ℝ) :
    modulateSym ω₀ t = 𝐞 ⟪t, ω₀ / (2 * Real.pi)⟫ := by
  have harg : Complex.I * (ω₀ : ℂ) * (t : ℂ) = ⟪t, ω₀⟫ * Complex.I := by
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  rw [modulateSym_apply, harg, TauCeti.exp_inner_mul_I_eq_fourierChar t ω₀, smul_eq_mul,
    div_eq_inv_mul]

@[fun_prop]
lemma continuous_modulateSym (ω₀ : ℝ) : Continuous (modulateSym ω₀) := by
  unfold modulateSym
  fun_prop

lemma memLp_modulateSym (ω₀ : ℝ) : MemLp (modulateSym ω₀) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound (continuous_modulateSym ω₀).aestronglyMeasurable 1
    (Eventually.of_forall fun t ↦ (norm_modulateSym ω₀ t).le)

/-- Isometric `L²` carrier-modulation operator `x(t) ↦ e^{j ω₀ t} x(t)`. -/
def modulateL2 (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (ω₀ : ℝ) :
    Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  Lp.multiplicationOperator ((memLp_modulateSym ω₀).toLp _)

lemma modulateL2_def (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (ω₀ : ℝ) :
    modulateL2 F ω₀ = Lp.multiplicationOperator ((memLp_modulateSym ω₀).toLp _) := rfl

theorem coeFn_modulateL2 (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (ω₀ : ℝ)
    (f : Lp F 2 (volume : Measure ℝ)) :
    ⇑(modulateL2 F ω₀ f) =ᵐ[volume] fun t : ℝ ↦ modulateSym ω₀ t • f t := by
  rw [modulateL2_def]
  filter_upwards [Lp.multiplicationOperator_ae ((memLp_modulateSym ω₀).toLp _) f,
    (memLp_modulateSym ω₀).coeFn_toLp] with t h₁ h₂
  rw [h₁, h₂]

theorem norm_modulateL2_apply (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (ω₀ : ℝ)
    (f : Lp F 2 (volume : Measure ℝ)) : ‖modulateL2 F ω₀ f‖ = ‖f‖ := by
  rw [modulateL2_def]
  refine Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one ?_ f
  filter_upwards [(memLp_modulateSym ω₀).coeFn_toLp] with t ht
  rw [ht, norm_modulateSym]

@[simp]
theorem modulateL2_zero (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    modulateL2 F 0 = ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure ℝ)) := by
  rw [modulateL2_def, Lp.multiplicationOperator_of_ae_eq_const (c := 1), one_smul]
  filter_upwards [(memLp_modulateSym 0).coeFn_toLp] with t ht
  rw [ht, modulateSym_zero]

theorem modulateL2_add (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (ω₁ ω₂ : ℝ) :
    modulateL2 F (ω₁ + ω₂) = modulateL2 F ω₁ ∘L modulateL2 F ω₂ := by
  rw [modulateL2_def, modulateL2_def, modulateL2_def,
    Lp.multiplicationOperator_comp_multiplicationOperator]
  congr 1
  apply Lp.ext
  filter_upwards [(memLp_modulateSym (ω₁ + ω₂)).coeFn_toLp,
    Lp.coeFn_mul ((memLp_modulateSym ω₁).toLp _) ((memLp_modulateSym ω₂).toLp _),
    (memLp_modulateSym ω₁).coeFn_toLp, (memLp_modulateSym ω₂).coeFn_toLp] with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.mul_apply, h₃, h₄, modulateSym_add]

@[simp]
theorem modulateL2_neg_modulateL2 (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (ω₀ : ℝ)
    (f : Lp F 2 (volume : Measure ℝ)) : modulateL2 F (-ω₀) (modulateL2 F ω₀ f) = f := by
  have h := congrArg (fun T ↦ T f) (modulateL2_add F (-ω₀) ω₀)
  simp only [neg_add_cancel, modulateL2_zero, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply] at h
  exact h.symm

@[simp]
theorem modulateL2_modulateL2_neg (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (ω₀ : ℝ)
    (f : Lp F 2 (volume : Measure ℝ)) : modulateL2 F ω₀ (modulateL2 F (-ω₀) f) = f := by
  simpa using modulateL2_neg_modulateL2 F (-ω₀) f

theorem compLpL_modulateL2 {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (L : F →L[ℂ] G) (ω₀ : ℝ) :
    L.compLpL 2 (volume : Measure ℝ) ∘L modulateL2 F ω₀ =
      modulateL2 G ω₀ ∘L L.compLpL 2 (volume : Measure ℝ) := by
  ext1 f
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (modulateL2 F ω₀ f), coeFn_modulateL2 F ω₀ f,
    coeFn_modulateL2 G ω₀ (L.compLpL 2 volume f), L.coeFn_compLpL f] with t h₁ h₂ h₃ h₄
  simp only [ContinuousLinearMap.comp_apply] at *
  rw [h₁, h₂, h₃, h₄, map_smul]

/-- Frequency-shift action of general modulation on `L²(ℝ, F)`. -/
theorem coeFn_fourier_modulateL2_apply (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (ω : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    (𝓕 (modulateL2 F ω f) : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (𝓕 f : Lp F 2 (volume : Measure ℝ)) (ξ - ω / (2 * Real.pi)) := by
  have hA : Continuous (fun g : Lp F 2 (volume : Measure ℝ) ↦
      (𝓕 (modulateL2 F ω g) : Lp F 2 (volume : Measure ℝ))) :=
    (FourierTransform.fourierCLM ℂ (Lp F 2 volume)).continuous.comp (modulateL2 F ω).continuous
  have hB : Continuous (fun g : Lp F 2 (volume : Measure ℝ) ↦
      (𝓕 g : Lp F 2 (volume : Measure ℝ))) :=
    (FourierTransform.fourierCLM ℂ (Lp F 2 volume)).continuous
  obtain ⟨φ, hae₂, hae₁⟩ := exists_schwartz_seq_ae_pair _ _ hA hB f
  have hae₁' := (measurePreserving_sub_right (volume : Measure ℝ)
    (ω / (2 * Real.pi))).quasiMeasurePreserving.ae hae₁
  have hsch : ∀ᵐ ξ ∂volume, ∀ m : ℕ,
      ((𝓕 (modulateL2 F ω ((φ m).toLp 2 (volume : Measure ℝ))) :
        Lp F 2 (volume : Measure ℝ)) : ℝ → F) ξ =
        ((𝓕 ((φ m).toLp 2 (volume : Measure ℝ)) :
          Lp F 2 (volume : Measure ℝ)) : ℝ → F) (ξ - ω / (2 * Real.pi)) := by
    refine ae_all_iff.mpr fun m ↦ ?_
    set ψ : 𝓢(ℝ, F) := φ m
    have hm_int : Integrable (fun t : ℝ ↦ modulateSym ω t • ψ t) volume :=
      ψ.integrable.norm.mono'
        ((continuous_modulateSym ω).aestronglyMeasurable.smul ψ.continuous.aestronglyMeasurable)
        (.of_forall fun t ↦ by rw [norm_smul, norm_modulateSym, one_mul])
    have hm_mem2 : MemLp (fun t : ℝ ↦ modulateSym ω t • ψ t) 2 volume :=
      MemLp.mono (ψ.memLp 2 volume)
        ((continuous_modulateSym ω).aestronglyMeasurable.smul ψ.continuous.aestronglyMeasurable)
        (.of_forall fun t ↦ by rw [norm_smul, norm_modulateSym, one_mul])
    have hmod_eq : modulateL2 F ω (ψ.toLp 2 (volume : Measure ℝ)) =
        hm_mem2.toLp (fun t : ℝ ↦ modulateSym ω t • ψ t) := by
      apply Lp.ext
      filter_upwards [coeFn_modulateL2 F ω (ψ.toLp 2 volume), hm_mem2.coeFn_toLp,
        ψ.coeFn_toLp 2 volume] with t h₁ h₂ h₃
      rw [h₁, h₂, h₃]
    have h1 := hm_int.coeFn_fourier_toLp hm_mem2
    rw [← hmod_eq] at h1
    have h2 : ∀ ξ : ℝ, 𝓕 (fun t : ℝ ↦ modulateSym ω t • ψ t) ξ =
        𝓕 (⇑ψ) (ξ - ω / (2 * Real.pi)) := fun ξ ↦ by
      simp_rw [modulateSym_eq_fourierChar]
      exact TauCeti.fourier_fourierChar_smul (⇑ψ) (ω / (2 * Real.pi)) ξ
    have h3 : ((𝓕 (ψ.toLp 2 (volume : Measure ℝ)) : Lp F 2 (volume : Measure ℝ)) : ℝ → F) =ᵐ[volume]
        𝓕 (⇑ψ) := by
      rw [SchwartzMap.toLp_fourier_eq]
      exact (𝓕 ψ).coeFn_toLp 2 volume
    have h3sh := (measurePreserving_sub_right (volume : Measure ℝ)
      (ω / (2 * Real.pi))).quasiMeasurePreserving.ae h3
    filter_upwards [h1, h3sh] with ξ hξ₁ hξ₃
    rw [hξ₁, h2, ← hξ₃]
  filter_upwards [hae₁', hae₂, hsch] with ξ hξ₁ hξ₂ hξs
  exact tendsto_nhds_unique hξ₂ (hξ₁.congr fun m ↦ (hξs m).symm)

/-- Frequency-shift identity for downward carrier modulation `e^{-j ω₀ t}`:
`𝓕 (modulateL2 F (-ω₀) f) ξ = 𝓕 f (ξ + ω₀ / (2π))` a.e. -/
theorem coeFn_fourier_modulateL2 (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (ω₀ : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    (𝓕 (modulateL2 F (-ω₀) f) : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (𝓕 f : Lp F 2 (volume : Measure ℝ)) (ξ + ω₀ / (2 * Real.pi)) := by
  filter_upwards [coeFn_fourier_modulateL2_apply F (-ω₀) f] with ξ hξ
  simpa [neg_div, sub_neg_eq_add] using hξ

/-- The Equivalent Complex Baseband (ECB) signal transformation
`x_BB(t) = (√2)⁻¹ (x_RF(t) + j H{x_RF}(t)) e^{-j ω₀ t}` on `L²(ℝ, F)`. -/
def ecbSignalL2 (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (ω₀ : ℝ) : Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (modulateL2 F (-ω₀) ∘L analyticSignalPosL2 F)

lemma ecbSignalL2_def (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (ω₀ : ℝ) :
    ecbSignalL2 F ω₀ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (modulateL2 F (-ω₀) ∘L analyticSignalPosL2 F) := rfl

@[simp, grind =]
lemma ecbSignalL2_apply (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (ω₀ : ℝ) (x : Lp F 2 (volume : Measure ℝ)) :
    ecbSignalL2 F ω₀ x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • modulateL2 F (-ω₀) (analyticSignalPosL2 F x) := rfl

theorem compLpL_ecbSignalL2 {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (L : F →L[ℂ] G) (ω₀ : ℝ) :
    L.compLpL 2 (volume : Measure ℝ) ∘L ecbSignalL2 F ω₀ =
      ecbSignalL2 G ω₀ ∘L L.compLpL 2 (volume : Measure ℝ) := by
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, ecbSignalL2_apply, map_smul]
  have hm := congrArg (fun T ↦ T (analyticSignalPosL2 F f)) (compLpL_modulateL2 L (-ω₀))
  have ha := congrArg (fun T ↦ T f) (compLpL_analyticSignalPosL2 L)
  simp only [ContinuousLinearMap.comp_apply] at hm ha
  rw [hm, ha]

/-- Frequency-domain characterization of the ECB signal transform:
`𝓕 x_BB ξ = (√2)⁻¹ (1 + sign(2π ξ + ω₀)) 𝓕 x_RF (ξ + ω₀ / 2π)` a.e. -/
theorem coeFn_fourier_ecbSignalL2 (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (ω₀ : ℝ) (x : Lp F 2 (volume : Measure ℝ)) :
    (𝓕 (ecbSignalL2 F ω₀ x) : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (analyticMultiplierPos (2 * Real.pi * ξ + ω₀) •
          (𝓕 x : Lp F 2 (volume : Measure ℝ)) (ξ + ω₀ / (2 * Real.pi))) := by
  rw [ecbSignalL2_apply, FourierSMul.fourier_smul]
  have htr := (measurePreserving_add_right (volume : Measure ℝ)
    (ω₀ / (2 * Real.pi))).quasiMeasurePreserving.ae (coeFn_fourier_analyticSignalPosL2 F x)
  filter_upwards [Lp.coeFn_smul (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      (𝓕 (modulateL2 F (-ω₀) (analyticSignalPosL2 F x)) : Lp F 2 (volume : Measure ℝ)),
    coeFn_fourier_modulateL2 F ω₀ (analyticSignalPosL2 F x), htr] with ξ h₁ h₂ h₃
  rw [h₁, Pi.smul_apply, h₂, h₃]
  have harg : 2 * Real.pi * (ξ + ω₀ / (2 * Real.pi)) = 2 * Real.pi * ξ + ω₀ := by
    field_simp [Real.two_pi_pos.ne']
  have hsign : analyticMultiplierPos (ξ + ω₀ / (2 * Real.pi)) =
      analyticMultiplierPos (2 * Real.pi * ξ + ω₀) := by
    rw [← harg, analyticMultiplierPos_twoPi_mul]
  rw [hsign]

/-- Angular-frequency characterization of `ecbSignalL2` for `x ∈ L¹ ∩ L²`. -/
theorem coeFn_fourier_ecbSignalL2_of_integrable (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (ω₀ : ℝ) {x : ℝ → F} (hx₁ : Integrable x volume)
    (hx₂ : MemLp x 2 volume) :
    (𝓕 (ecbSignalL2 F ω₀ (hx₂.toLp x)) : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (analyticMultiplierPos (2 * Real.pi * ξ + ω₀) • angFourier x (2 * Real.pi * ξ + ω₀)) := by
  have htr := (measurePreserving_add_right (volume : Measure ℝ)
    (ω₀ / (2 * Real.pi))).quasiMeasurePreserving.ae (hx₁.coeFn_fourier_toLp hx₂)
  filter_upwards [coeFn_fourier_ecbSignalL2 F ω₀ (hx₂.toLp x), htr] with ξ h₁ h₂
  rw [h₁, h₂]
  have harg : (2 * Real.pi * ξ + ω₀) / (2 * Real.pi) = ξ + ω₀ / (2 * Real.pi) := by
    field_simp [Real.two_pi_pos.ne']
  rw [angFourier_def, harg]

/-- In-phase component `x_I(t) = Re(x_BB(t))` of a scalar ECB signal in `L²(ℝ, ℝ)`. -/
def basebandInphase (xBB : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℝ 2 (volume : Measure ℝ) :=
  Complex.reCLM.compLpL 2 (volume : Measure ℝ) xBB

lemma basebandInphase_def (xBB : Lp ℂ 2 (volume : Measure ℝ)) :
    basebandInphase xBB = Complex.reCLM.compLpL 2 (volume : Measure ℝ) xBB := rfl

/-- Quadrature component `x_Q(t) = Im(x_BB(t))` of a scalar ECB signal in `L²(ℝ, ℝ)`. -/
def basebandQuadrature (xBB : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℝ 2 (volume : Measure ℝ) :=
  Complex.imCLM.compLpL 2 (volume : Measure ℝ) xBB

lemma basebandQuadrature_def (xBB : Lp ℂ 2 (volume : Measure ℝ)) :
    basebandQuadrature xBB = Complex.imCLM.compLpL 2 (volume : Measure ℝ) xBB := rfl

/-- Quadrature decomposition `x_BB = x_I + j x_Q` for scalar `L²` ECB signals. -/
theorem eq_inphase_add_I_quadrature (xBB : Lp ℂ 2 (volume : Measure ℝ)) :
    xBB = Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ) (basebandInphase xBB) +
      Complex.I • Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ) (basebandQuadrature xBB) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLpL 2 volume (basebandInphase xBB))
      (Complex.I • Complex.ofRealCLM.compLpL 2 volume (basebandQuadrature xBB)),
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLpL 2 volume (basebandQuadrature xBB)),
    Complex.ofRealCLM.coeFn_compLpL (basebandInphase xBB),
    Complex.ofRealCLM.coeFn_compLpL (basebandQuadrature xBB),
    Complex.reCLM.coeFn_compLpL xBB, Complex.imCLM.coeFn_compLpL xBB]
    with t hadd hsmul hre1 him1 hre2 him2
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hre1, him1, basebandInphase_def,
    basebandQuadrature_def, hre2, him2]
  exact (Complex.re_add_im (xBB t)).symm.trans (by simp [mul_comm])

/-- Vector in-phase component `x_I(t) = Re(x_BB(t))` in `L²(ℝ, ℝ^N)`. -/
def basebandInphaseVec {N : ℕ} (xBB : Lp (CStateVec N) 2 (volume : Measure ℝ)) :
    Lp (StateVec N) 2 (volume : Measure ℝ) :=
  stateReProj.compLpL 2 (volume : Measure ℝ) xBB

lemma basebandInphaseVec_def {N : ℕ} (xBB : Lp (CStateVec N) 2 (volume : Measure ℝ)) :
    basebandInphaseVec xBB = stateReProj.compLpL 2 (volume : Measure ℝ) xBB := rfl

/-- Vector quadrature component `x_Q(t) = Im(x_BB(t))` in `L²(ℝ, ℝ^N)`. -/
def basebandQuadratureVec {N : ℕ} (xBB : Lp (CStateVec N) 2 (volume : Measure ℝ)) :
    Lp (StateVec N) 2 (volume : Measure ℝ) :=
  stateImProj.compLpL 2 (volume : Measure ℝ) xBB

lemma basebandQuadratureVec_def {N : ℕ} (xBB : Lp (CStateVec N) 2 (volume : Measure ℝ)) :
    basebandQuadratureVec xBB = stateImProj.compLpL 2 (volume : Measure ℝ) xBB := rfl

/-- Quadrature decomposition `x_BB = x_I + j x_Q` for vector `L²(ℝ, ℂ^N)` ECB signals. -/
theorem eq_inphaseVec_add_I_quadratureVec {N : ℕ}
    (xBB : Lp (CStateVec N) 2 (volume : Measure ℝ)) :
    xBB = realToComplex.compLpL 2 (volume : Measure ℝ) (basebandInphaseVec xBB) +
      Complex.I • realToComplex.compLpL 2 (volume : Measure ℝ) (basebandQuadratureVec xBB) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (realToComplex.compLpL 2 volume (basebandInphaseVec xBB))
      (Complex.I • realToComplex.compLpL 2 volume (basebandQuadratureVec xBB)),
    Lp.coeFn_smul Complex.I (realToComplex.compLpL 2 volume (basebandQuadratureVec xBB)),
    realToComplex.coeFn_compLpL (basebandInphaseVec xBB),
    realToComplex.coeFn_compLpL (basebandQuadratureVec xBB),
    stateReProj.coeFn_compLpL xBB, stateImProj.coeFn_compLpL xBB]
    with t hadd hsmul hre1 him1 hre2 him2
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hre1, him1, basebandInphaseVec_def,
    basebandQuadratureVec_def, hre2, him2]
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, realToComplex_apply, stateReProj_apply,
    stateImProj_apply, smul_eq_mul]
  exact (Complex.re_add_im (xBB t j)).symm.trans (by simp [mul_comm])

/-- Reverse ECB-to-RF reconstruction `√2 Re(x_BB(t) e^{j ω₀ t})` for scalar `L²` signals. -/
def rfSignalFromEcbL2 (ω₀ : ℝ) (xBB : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  (Real.sqrt 2 : ℝ) • Complex.reCLM.compLpL 2 (volume : Measure ℝ) (modulateL2 ℂ ω₀ xBB)

lemma rfSignalFromEcbL2_def (ω₀ : ℝ) (xBB : Lp ℂ 2 (volume : Measure ℝ)) :
    rfSignalFromEcbL2 ω₀ xBB =
      (Real.sqrt 2 : ℝ) • Complex.reCLM.compLpL 2 (volume : Measure ℝ) (modulateL2 ℂ ω₀ xBB) :=
  rfl

/-- Reverse ECB-to-RF reconstruction `√2 Re(x_BB(t) e^{j ω₀ t})` for vector `L²(ℝ, ℂ^N)` signals. -/
def rfSignalFromEcbVecL2 {N : ℕ} (ω₀ : ℝ) (xBB : Lp (CStateVec N) 2 (volume : Measure ℝ)) :
    Lp (StateVec N) 2 (volume : Measure ℝ) :=
  (Real.sqrt 2 : ℝ) • stateReProj.compLpL 2 (volume : Measure ℝ) (modulateL2 (CStateVec N) ω₀ xBB)

lemma rfSignalFromEcbVecL2_def {N : ℕ} (ω₀ : ℝ)
    (xBB : Lp (CStateVec N) 2 (volume : Measure ℝ)) :
    rfSignalFromEcbVecL2 ω₀ xBB =
      (Real.sqrt 2 : ℝ) • stateReProj.compLpL 2 (volume : Measure ℝ)
        (modulateL2 (CStateVec N) ω₀ xBB) := rfl

/-- Exact inverse reconstruction of a real-valued `L²(ℝ, ℂ)` signal from its ECB waveform:
`√2 Re(x_BB(t) e^{j ω₀ t}) = x_RF(t)` a.e. -/
theorem ae_rfSignalFromEcbL2_ecbSignalL2 (ω₀ : ℝ) {xRF : Lp ℂ 2 (volume : Measure ℝ)}
    (hreal : IsRealValuedL2 xRF) :
    ∀ᵐ t ∂volume, ((rfSignalFromEcbL2 ω₀ (ecbSignalL2 ℂ ω₀ xRF) t : ℝ) : ℂ) = xRF t := by
  have hmod : modulateL2 ℂ ω₀ (ecbSignalL2 ℂ ω₀ xRF) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • analyticSignalPosL2 ℂ xRF := by
    rw [ecbSignalL2_apply, map_smul, modulateL2_modulateL2_neg]
  have hH : IsRealValuedL2 (hilbertTransform xRF) := isRealValuedL2_hilbertTransform hreal
  have hsqrt : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2 : ℝ)
      (Complex.reCLM.compLpL 2 volume (modulateL2 ℂ ω₀ (ecbSignalL2 ℂ ω₀ xRF))),
    Complex.reCLM.coeFn_compLpL (modulateL2 ℂ ω₀ (ecbSignalL2 ℂ ω₀ xRF)),
    Lp.coeFn_smul (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) (analyticSignalPosL2 ℂ xRF),
    Lp.coeFn_add xRF (Complex.I • hilbertL2 ℂ xRF),
    Lp.coeFn_smul Complex.I (hilbertL2 ℂ xRF),
    hreal, hH] with t h₁ h₂ h₃ h₄ h₅ hrim hHim
  rw [rfSignalFromEcbL2_def, h₁, Pi.smul_apply, h₂, hmod, h₃, Pi.smul_apply,
    analyticSignalPosL2_apply, h₄, Pi.add_apply, h₅, Pi.smul_apply]
  simp only [Complex.reCLM_apply, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero, hilbertL2_ℂ_eq_hilbertTransform]
  rw [hHim, neg_zero, add_zero]
  have hmul : Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * (xRF t).re) = (xRF t).re := by
    field_simp [hsqrt]
  rw [hmul]
  exact Complex.ext rfl hrim.symm

/-- `L²` equality version of scalar inverse ECB reconstruction. -/
theorem rfSignalFromEcbL2_ecbSignalL2 (ω₀ : ℝ) {xRF : Lp ℂ 2 (volume : Measure ℝ)}
    (hreal : IsRealValuedL2 xRF) :
    Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ) (rfSignalFromEcbL2 ω₀ (ecbSignalL2 ℂ ω₀ xRF)) =
      xRF := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (rfSignalFromEcbL2 ω₀ (ecbSignalL2 ℂ ω₀ xRF)),
    ae_rfSignalFromEcbL2_ecbSignalL2 ω₀ hreal] with t h₁ h₂
  rw [h₁, Complex.ofRealCLM_apply, h₂]

/-- Exact inverse reconstruction of a real-valued `L²(ℝ, ℂ^N)` signal from its ECB waveform. -/
theorem ae_rfSignalFromEcbVecL2_ecbSignalL2 {N : ℕ} (ω₀ : ℝ)
    {xRF : Lp (CStateVec N) 2 (volume : Measure ℝ)} (hreal : IsRealValuedL2C xRF) :
    ∀ᵐ t ∂volume,
      realToComplex (rfSignalFromEcbVecL2 ω₀ (ecbSignalL2 (CStateVec N) ω₀ xRF) t) = xRF t := by
  have hmod : modulateL2 (CStateVec N) ω₀ (ecbSignalL2 (CStateVec N) ω₀ xRF) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • analyticSignalPosL2 (CStateVec N) xRF := by
    rw [ecbSignalL2_apply, map_smul, modulateL2_modulateL2_neg]
  have hH : IsRealValuedL2C (hilbertL2 (CStateVec N) xRF) := isRealValuedL2C_hilbertL2 hreal
  have hsqrt : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2 : ℝ)
      (stateReProj.compLpL 2 volume
        (modulateL2 (CStateVec N) ω₀ (ecbSignalL2 (CStateVec N) ω₀ xRF))),
    stateReProj.coeFn_compLpL (modulateL2 (CStateVec N) ω₀ (ecbSignalL2 (CStateVec N) ω₀ xRF)),
    Lp.coeFn_smul (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) (analyticSignalPosL2 (CStateVec N) xRF),
    Lp.coeFn_add xRF (Complex.I • hilbertL2 (CStateVec N) xRF),
    Lp.coeFn_smul Complex.I (hilbertL2 (CStateVec N) xRF),
    hreal, hH] with t h₁ h₂ h₃ h₄ h₅ hrim hHim
  rw [rfSignalFromEcbVecL2_def, h₁, Pi.smul_apply, h₂, hmod, h₃, Pi.smul_apply,
    analyticSignalPosL2_apply, h₄, Pi.add_apply, h₅, Pi.smul_apply]
  ext j
  simp only [realToComplex_apply, PiLp.smul_apply, stateReProj_apply, PiLp.add_apply, smul_eq_mul,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  rw [hHim j, neg_zero, add_zero]
  have hmul : Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * (xRF t j).re) = (xRF t j).re := by
    field_simp [hsqrt]
  rw [hmul]
  exact Complex.ext rfl (hrim j).symm

/-- `L²` equality version of vector inverse ECB reconstruction. -/
theorem rfSignalFromEcbVecL2_ecbSignalL2 {N : ℕ} (ω₀ : ℝ)
    {xRF : Lp (CStateVec N) 2 (volume : Measure ℝ)} (hreal : IsRealValuedL2C xRF) :
    realToComplex.compLpL 2 (volume : Measure ℝ)
        (rfSignalFromEcbVecL2 ω₀ (ecbSignalL2 (CStateVec N) ω₀ xRF)) = xRF := by
  apply Lp.ext
  filter_upwards [realToComplex.coeFn_compLpL
      (rfSignalFromEcbVecL2 ω₀ (ecbSignalL2 (CStateVec N) ω₀ xRF)),
    ae_rfSignalFromEcbVecL2_ecbSignalL2 ω₀ hreal] with t h₁ h₂
  rw [h₁, h₂]

private lemma re_inner_hilbertL2_eq_zero (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (u : Lp F 2 (volume : Measure ℝ)) :
    (inner ℂ u (hilbertL2 F u)).re = 0 := by
  have hskew : inner ℂ u (hilbertL2 F u) = -star (inner ℂ u (hilbertL2 F u)) := by
    calc inner ℂ u (hilbertL2 F u)
        = inner ℂ (ContinuousLinearMap.adjoint (hilbertL2 F) u) u :=
          (ContinuousLinearMap.adjoint_inner_left (hilbertL2 F) u u).symm
      _ = inner ℂ (-hilbertL2 F u) u := by rw [adjoint_hilbertL2]; rfl
      _ = -inner ℂ (hilbertL2 F u) u := inner_neg_left _ _
      _ = -star (inner ℂ u (hilbertL2 F u)) := by rw [← inner_conj_symm]; rfl
  have hre := congrArg Complex.re hskew
  simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hre
  linarith

/-- Orthogonality of a real-valued `L²(ℝ, ℂ)` signal and its Hilbert transform:
`⟪x_RF, H x_RF⟫ = 0`. -/
theorem inner_hilbertL2_eq_zero_of_isRealValued {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : IsRealValuedL2 u) : inner ℂ u (hilbertL2 ℂ u) = 0 := by
  have hre := re_inner_hilbertL2_eq_zero ℂ u
  have him : (inner ℂ u (hilbertL2 ℂ u)).im = 0 := by
    have hH : IsRealValuedL2 (hilbertL2 ℂ u) := by
      rw [hilbertL2_ℂ_eq_hilbertTransform]
      exact isRealValuedL2_hilbertTransform hu
    rw [L2.inner_def]
    have hae : (fun t : ℝ ↦ inner ℂ (u t) (hilbertL2 ℂ u t)) =ᵐ[volume]
        fun t : ℝ ↦ (((u t).re * (hilbertL2 ℂ u t).re : ℝ) : ℂ) := by
      filter_upwards [hu, hH] with t h1 h2
      rw [RCLike.inner_apply, Complex.conj_eq_iff_im.mpr h1]
      apply Complex.ext
      · simp [h1, h2, mul_comm]
      · simp [h1, h2]
    rw [integral_congr_ae hae, integral_complex_ofReal, Complex.ofReal_im]
  exact Complex.ext hre him

/-- Orthogonality of a real-valued `L²(ℝ, ℂ^N)` signal and its Hilbert transform:
`⟪x_RF, H x_RF⟫ = 0`. -/
theorem inner_hilbertL2_eq_zero_of_isRealValuedC {N : ℕ}
    {u : Lp (CStateVec N) 2 (volume : Measure ℝ)} (hu : IsRealValuedL2C u) :
    inner ℂ u (hilbertL2 (CStateVec N) u) = 0 := by
  have hre := re_inner_hilbertL2_eq_zero (CStateVec N) u
  have him : (inner ℂ u (hilbertL2 (CStateVec N) u)).im = 0 := by
    have hH : IsRealValuedL2C (hilbertL2 (CStateVec N) u) := isRealValuedL2C_hilbertL2 hu
    rw [L2.inner_def]
    have hae : (fun t : ℝ ↦ inner ℂ (u t) (hilbertL2 (CStateVec N) u t)) =ᵐ[volume]
        fun t : ℝ ↦
          ((∑ j : Fin N, (u t j).re * (hilbertL2 (CStateVec N) u t j).re : ℝ) : ℂ) := by
      filter_upwards [hu, hH] with t h1 h2
      rw [PiLp.inner_apply]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, Complex.conj_eq_iff_im.mpr (h1 j)]
      apply Complex.ext
      · simp [h1 j, h2 j, mul_comm]
      · simp [h1 j, h2 j]
    rw [integral_congr_ae hae, integral_complex_ofReal, Complex.ofReal_im]
  exact Complex.ext hre him

private lemma norm_ecbSignalL2_of_inner_eq_zero (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (ω₀ : ℝ) {u : Lp F 2 (volume : Measure ℝ)}
    (hinn : inner ℂ u (hilbertL2 F u) = 0) : ‖ecbSignalL2 F ω₀ u‖ = ‖u‖ := by
  rw [ecbSignalL2_apply, norm_smul, norm_modulateL2_apply, analyticSignalPosL2_apply]
  have hI : inner ℂ u (Complex.I • hilbertL2 F u) = 0 := by
    rw [inner_smul_right, hinn, mul_zero]
  have hsq : ‖u + Complex.I • hilbertL2 F u‖ ^ 2 = 2 * ‖u‖ ^ 2 := by
    rw [@norm_add_sq ℂ _ _ _ _ u (Complex.I • hilbertL2 F u), hI, RCLike.zero_re, mul_zero,
      add_zero, norm_smul, Complex.norm_I, one_mul, norm_hilbertL2_apply, two_mul]
  have hnorm : ‖u + Complex.I • hilbertL2 F u‖ = Real.sqrt 2 * ‖u‖ := by
    have h1 : ‖u + Complex.I • hilbertL2 F u‖ ^ 2 = (Real.sqrt 2 * ‖u‖) ^ 2 := by
      rw [hsq, mul_pow, Real.sq_sqrt zero_le_two]
    nlinarith [norm_nonneg (u + Complex.I • hilbertL2 F u),
      mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg u)]
  rw [hnorm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hsqrt]

/-- Equal-power theorem (scalar case): for any real-valued `L²(ℝ, ℂ)` signal `x_RF`, its
ECB envelope `x_BB` has the exact same `L²` norm (`‖x_BB‖₂ = ‖x_RF‖₂`). -/
theorem norm_ecbSignalL2_of_isRealValued (ω₀ : ℝ) {xRF : Lp ℂ 2 (volume : Measure ℝ)}
    (hreal : IsRealValuedL2 xRF) : ‖ecbSignalL2 ℂ ω₀ xRF‖ = ‖xRF‖ :=
  norm_ecbSignalL2_of_inner_eq_zero ℂ ω₀ (inner_hilbertL2_eq_zero_of_isRealValued hreal)

/-- Equal-power theorem (vector case): for any real-valued `L²(ℝ, ℂ^N)` signal `x_RF`,
its ECB envelope `x_BB` has the exact same `L²` norm (`‖x_BB‖₂ = ‖x_RF‖₂`). -/
theorem norm_ecbSignalL2_of_isRealValuedC {N : ℕ} (ω₀ : ℝ)
    {xRF : Lp (CStateVec N) 2 (volume : Measure ℝ)} (hreal : IsRealValuedL2C xRF) :
    ‖ecbSignalL2 (CStateVec N) ω₀ xRF‖ = ‖xRF‖ :=
  norm_ecbSignalL2_of_inner_eq_zero (CStateVec N) ω₀
    (inner_hilbertL2_eq_zero_of_isRealValuedC hreal)

end Papers.arxiv_2609_25854
