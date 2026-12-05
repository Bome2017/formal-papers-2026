module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, Vitaly Volpert,
   "Solvability of a class of integro-differential equations with Laplace and bi-Laplace
   operators", arXiv:2603.07804, https://arxiv.org/abs/2603.07804v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_07804/README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Convolution.Young

/-!
# Angular-Frequency Fourier Transform and Sobolev Space $H^4(\mathbb{R}^d)$

This module formalizes the angular-frequency Fourier transform and the Sobolev space
$H^4(\mathbb{R}^d)$ from Vitali Vougalter and Vitaly Volpert,
*Solvability of a class of integro-differential equations with Laplace and bi-Laplace operators*
(`arXiv:2603.07804v1`):

1. **Standard angular-frequency Fourier transform**:
   `fourierStd` and `fourierStdReal` specialize `MeasureTheory.bochnerFourier` to
   $\mathbb{R}^d$, establishing the $L^1 \to L^\infty$ bound `norm_fourierStd_le`,
   the unitary Plancherel equivalence `fourierStdL2Equiv` on $L^2(\mathbb{R}^d)$, the convolution
   identity `fourierStdReal_convolution` on $L^1(\mathbb{R}^d)$, and Young's $L^1 * L^2 \to L^2$
   membership `memLp_convolution_two`.
2. **Sobolev space $H^4(\mathbb{R}^d)$**:
   `SobolevH4 d` models real $L^2(\mathbb{R}^d)$ functions whose Fourier-defined bi-Laplacian
   $\Delta^2 u$ lies in $L^2(\mathbb{R}^d)$, endowed with its exact Hilbert space structure
   `‖u‖ ^ 2 = ‖u.toLp‖ ^ 2 + ‖u.biharmonicL2‖ ^ 2` (`norm_sq_eq`), completeness
   `CompleteSpace (SobolevH4 d)`, bounded projections `toLpCLM` and `biharmonicCLM`, and
   Fourier synthesis `SobolevH4.exists_of_fourier`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2603_07804

open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform InnerProductSpace Convolution Topology

/-! ### 1. Standard angular-frequency Fourier transform -/

section FourierTransform

/-- Standard angular-frequency Fourier transform on $\mathbb{R}^d$:
$\widehat{\phi}(p) = (2\pi)^{-d/2} \int_{\mathbb{R}^d} e^{-i \langle x, p\rangle} \phi(x)\,dx$. -/
@[expose]
def fourierStd {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : EuclideanSpace ℝ (Fin d)) : ℂ :=
  MeasureTheory.bochnerFourier φ p

/-- Definitional unfolding of `fourierStd`. -/
theorem fourierStd_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : EuclideanSpace ℝ (Fin d)) :
    fourierStd φ p =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        ∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * φ x := by
  simp [fourierStd, MeasureTheory.bochnerFourier_apply, Complex.real_smul]

/-- Pointwise evaluation formula for `fourierStd`. -/
@[simp, grind =]
theorem fourierStd_apply {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : EuclideanSpace ℝ (Fin d)) :
    fourierStd φ p =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        ∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * φ x :=
  fourierStd_def φ p

/-- Standard angular-frequency Fourier transform of a real-valued function on $\mathbb{R}^d$. -/
@[expose]
def fourierStdReal {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) : ℂ :=
  fourierStd (fun x ↦ (φ x : ℂ)) p

/-- Definitional unfolding of `fourierStdReal`. -/
theorem fourierStdReal_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    fourierStdReal φ p = fourierStd (fun x ↦ (φ x : ℂ)) p :=
  rfl

/-- Pointwise evaluation formula for `fourierStdReal`. -/
@[simp, grind =]
theorem fourierStdReal_apply {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    fourierStdReal φ p =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        ∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * (φ x : ℂ) :=
  fourierStd_def (fun x ↦ (φ x : ℂ)) p

/-- Hermitian symmetry of the Fourier transform of a real-valued function:
$\widehat{\phi}(-p) = \overline{\widehat{\phi}(p)}$. -/
theorem fourierStdReal_neg {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    fourierStdReal φ (-p) = star (fourierStdReal φ p) := by
  rw [fourierStdReal_def, fourierStd_def, fourierStdReal_def, fourierStd_def]
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  congr 1
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_mul, map_neg, Complex.conj_ofReal,
    Complex.conj_I, inner_neg_right]
  simp only [Complex.ofReal_neg]
  ring_nf

/-- Uniform $L^1 \to L^\infty$ bound for `fourierStd`:
$|\widehat{\phi}(p)| \le (2\pi)^{-d/2} \int_{\mathbb{R}^d} |\phi(x)|\,dx$. -/
theorem norm_fourierStd_le {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : EuclideanSpace ℝ (Fin d)) :
    ‖fourierStd φ p‖ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ x, ‖φ x‖ := by
  rw [fourierStd_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
  dsimp only
  rw [norm_mul]
  have hexp : ‖Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I)‖ = 1 := by
    have hrew : -(⟪x, p⟫_ℝ : ℂ) * Complex.I = ((-⟪x, p⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, one_mul]

/-- Uniform $L^1 \to L^\infty$ bound for `fourierStdReal`. -/
theorem norm_fourierStdReal_le {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    ‖fourierStdReal φ p‖ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ x, |φ x| := by
  have h := norm_fourierStd_le (fun x ↦ (φ x : ℂ)) p
  simpa only [fourierStdReal_def, Complex.norm_real, Real.norm_eq_abs] using h

/-- Unitary Plancherel equivalence on $L^2(\mathbb{R}^d; \mathbb{C})$ with angular-frequency
normalization. -/
@[expose]
def fourierStdL2Equiv (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ d

/-- Definitional unfolding of `fourierStdL2Equiv`. -/
theorem fourierStdL2Equiv_def (d : ℕ) :
    fourierStdL2Equiv d = MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ d :=
  rfl

/-- On $L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$, `fourierStdL2Equiv` agrees almost everywhere
with the pointwise integral `fourierStd`. -/
theorem ae_eq_fourierStd_of_integrable {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : Integrable φ volume) (hφ₂ : MemLp φ 2 volume) :
    (⇑(fourierStdL2Equiv d (hφ₂.toLp φ)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fourierStd φ :=
  hφ.coeFn_bochnerPlancherelEquiv_toLp hφ₂

/-- Plancherel $L^2$ norm identity for `fourierStd` on $L^1 \cap L^2$. -/
theorem integral_norm_sq_fourierStd_eq {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : Integrable φ volume) (hφ₂ : MemLp φ 2 volume) :
    ∫ p, ‖fourierStd φ p‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 :=
  hφ.integral_norm_sq_bochnerFourier_eq hφ₂

/-- Convolution-to-product formula on $L^1(\mathbb{R}^d)$ for `fourierStdReal`:
$\widehat{K * G}(p) = (2\pi)^{d/2} \widehat{K}(p) \widehat{G}(p)$. -/
theorem fourierStdReal_convolution {d : ℕ} {K G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Integrable K volume) (hG : Integrable G volume)
    (p : EuclideanSpace ℝ (Fin d)) :
    fourierStdReal (MeasureTheory.convolution K G (ContinuousLinearMap.mul ℝ ℝ) volume) p =
      (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * fourierStdReal K p * fourierStdReal G p := by
  have hKc : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (K x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hK
  have hGc : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (G x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hG
  have hconv : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((MeasureTheory.convolution K G (ContinuousLinearMap.mul ℝ ℝ) volume) x : ℂ)) =
      (fun x ↦ (K x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x ↦ (G x : ℂ)) := by
    ext x
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    rw [← integral_complex_ofReal]
    congr 1
    ext y
    exact Complex.ofReal_mul (K y) (G (x - y))
  rw [fourierStdReal_def, fourierStd, bochnerFourier_eq_smul_fourier, hconv,
    Real.fourier_mul_convolution_eq hKc hGc]
  rw [fourierStdReal_def, fourierStdReal_def, fourierStd, fourierStd,
    bochnerFourier_eq_smul_fourier, bochnerFourier_eq_smul_fourier]
  simp only [finrank_euclideanSpace_fin, Complex.real_smul]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpow : ((2 * Real.pi) ^ ((d : ℝ) / 2)) * ((2 * Real.pi) ^ (-(d : ℝ) / 2)) *
      ((2 * Real.pi) ^ (-(d : ℝ) / 2)) = (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_add hpi, ← Real.rpow_add hpi]
    congr 1
    ring
  calc (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        (𝓕 (fun x ↦ (K x : ℂ)) ((2 * Real.pi)⁻¹ • p) *
          𝓕 (fun x ↦ (G x : ℂ)) ((2 * Real.pi)⁻¹ • p))
      = ((((2 * Real.pi) ^ ((d : ℝ) / 2)) * ((2 * Real.pi) ^ (-(d : ℝ) / 2)) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 2)) : ℝ) : ℂ) *
        (𝓕 (fun x ↦ (K x : ℂ)) ((2 * Real.pi)⁻¹ • p) *
          𝓕 (fun x ↦ (G x : ℂ)) ((2 * Real.pi)⁻¹ • p)) := by rw [hpow]
    _ = _ := by push_cast; ring

/-- Young's $L^1 * L^2 \to L^2$ inequality: the convolution of $K \in L^2(\mathbb{R}^d)$ with
$G \in L^1(\mathbb{R}^d)$ belongs to $L^2(\mathbb{R}^d)$. -/
theorem memLp_convolution_two {d : ℕ} {K G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK₂ : MemLp K 2 volume) (hG : Integrable G volume) :
    MemLp (MeasureTheory.convolution K G (ContinuousLinearMap.mul ℝ ℝ) volume) 2 volume := by
  have hflip : (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.mul ℝ ℝ := by
    ext
    simp
  have hswap : MeasureTheory.convolution K G (ContinuousLinearMap.mul ℝ ℝ) volume =
      MeasureTheory.convolution G K (ContinuousLinearMap.mul ℝ ℝ) volume := by
    rw [← convolution_flip, hflip]
  rw [hswap, memLp_iff]
  refine (eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
    hG.aestronglyMeasurable hK₂.aestronglyMeasurable (by norm_num)).trans_lt ?_
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top ?_) hK₂.eLpNorm_lt_top
  exact (memLp_one_iff_integrable.mpr hG).eLpNorm_lt_top

end FourierTransform

/-! ### 2. Helper lemmas for $L^2(\mathbb{R}^d)$ norms, conjugation, and reflection -/

section L2Helpers

/-- Injectivity of real-to-complex coercion on $L^2$. -/
theorem ofReal_compLp_injective {E : Type*} [MeasureSpace E] :
    Function.Injective (Complex.ofRealCLM.compLpL 2 (volume : Measure E)) := by
  intro u v h
  apply Lp.ext_iff.mpr
  have hae := Lp.ext_iff.mp h
  filter_upwards [Complex.ofRealCLM.coeFn_compLp u, Complex.ofRealCLM.coeFn_compLp v, hae]
    with x hx1 hx2 hx3
  exact Complex.ofReal_injective (hx1.symm.trans (hx3.trans hx2))

/-- Squared $L^2$ norm expressed as an integral of pointwise squared norms. -/
theorem norm_sq_Lp_two_eq_integral {E H : Type*}
    [MeasureSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : Lp H 2 (volume : Measure E)) :
    ‖g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = ⟪g, g⟫_ℝ := (real_inner_self_eq_norm_sq g).symm
  rw [hre, L2.inner_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  exact real_inner_self_eq_norm_sq (g x)

/-- Real-to-complex coercion preserves the $L^2$ norm. -/
theorem norm_ofReal_compLp {E : Type*} [MeasureSpace E]
    (v : Lp ℝ 2 (volume : Measure E)) :
    ‖Complex.ofRealCLM.compLp v‖ = ‖v‖ := by
  have hsq : ‖Complex.ofRealCLM.compLp v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_Lp_two_eq_integral, norm_sq_Lp_two_eq_integral]
    refine integral_congr_ae ((Complex.ofRealCLM.coeFn_compLp v).mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
  nlinarith [norm_nonneg (Complex.ofRealCLM.compLp v), norm_nonneg v]

private def conjL2 (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume

private def reflL2 (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  MeasureTheory.Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin d)) ℂ (-1) (by norm_num)

private lemma coeFn_conjL2 {d : ℕ}
    (Z : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⇑(conjL2 d Z) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun p ↦ star (Z p) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLp Z

private lemma coeFn_reflL2 {d : ℕ}
    (Z : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⇑(reflL2 d Z) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun p ↦ Z (-p) := by
  dsimp only [reflL2]
  filter_upwards [MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv (E := EuclideanSpace ℝ (Fin d))
    (H := ℂ) (-1) (by norm_num) Z] with p hp
  simpa using hp

private lemma reflL2_fourierStd_ofReal (d : ℕ)
    (v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    reflL2 d (fourierStdL2Equiv d (Complex.ofRealCLM.compLp v)) =
      conjL2 d (fourierStdL2Equiv d (Complex.ofRealCLM.compLp v)) := by
  let F_real : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ((fourierStdL2Equiv d).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
      (Complex.ofRealCLM.compLpL 2 volume)
  let L₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ((reflL2 d).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp F_real
  let L₂ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (conjL2 d).comp F_real
  change L₁ v = L₂ v
  refine DenseRange.induction_on (p := fun w ↦ L₁ w = L₂ w)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) v
    (isClosed_eq L₁.continuous L₂.continuous) fun φ ↦ ?_
  rw [SchwartzMap.toLpCLM_apply]
  apply Lp.ext_iff.mpr
  have hφ_int : Integrable (φ : EuclideanSpace ℝ (Fin d) → ℝ) volume := φ.integrable
  have hφ₂ : MemLp (φ : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := φ.memLp 2 volume
  have hφc_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (φ x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hφ_int
  have hφc₂ : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ (φ x : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' hφ₂
  have htoLp : Complex.ofRealCLM.compLp (φ.toLp 2 volume) =
      hφc₂.toLp (fun x : EuclideanSpace ℝ (Fin d) ↦ (φ x : ℂ)) := by
    apply Lp.ext_iff.mpr
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (φ.toLp 2 volume),
      φ.coeFn_toLp 2 volume, hφc₂.coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, Complex.ofRealCLM_apply, hx2, hx3]
  have hqmp : QuasiMeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) • p)
      volume volume :=
    Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
  have hf_ae : (⇑(F_real (φ.toLp 2 volume)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fourierStdReal (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    change (⇑(fourierStdL2Equiv d (Complex.ofRealCLM.compLp (φ.toLp 2 volume))) : _) =ᵐ[volume] _
    rw [htoLp]
    exact ae_eq_fourierStd_of_integrable hφc_int hφc₂
  filter_upwards [coeFn_reflL2 (F_real (φ.toLp 2 volume)),
    coeFn_conjL2 (F_real (φ.toLp 2 volume)), hqmp.ae_eq_comp hf_ae, hf_ae]
    with p hp1 hp2 hp3 hp4
  change (⇑((reflL2 d) (F_real (φ.toLp 2 volume)))) p =
    (⇑((conjL2 d) (F_real (φ.toLp 2 volume)))) p
  rw [hp1, hp2, hp4]
  have hp3' : (F_real (φ.toLp 2 volume)) (-p) =
      fourierStdReal (φ : EuclideanSpace ℝ (Fin d) → ℝ) (-p) := by
    simpa [Function.comp_apply] using hp3
  rw [hp3', fourierStdReal_neg]

private lemma fourierStd_conjL2 (d : ℕ)
    (Z : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    fourierStdL2Equiv d (conjL2 d Z) = reflL2 d (conjL2 d (fourierStdL2Equiv d Z)) := by
  let L₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ((fourierStdL2Equiv d).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
      (conjL2 d)
  let L₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ((reflL2 d).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
      ((conjL2 d).comp
        ((fourierStdL2Equiv d).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ))
  change L₁ Z = L₂ Z
  refine DenseRange.induction_on (p := fun w ↦ L₁ w = L₂ w)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) Z
    (isClosed_eq L₁.continuous L₂.continuous) fun φ ↦ ?_
  rw [SchwartzMap.toLpCLM_apply]
  apply Lp.ext_iff.mpr
  have hφ_int : Integrable (φ : EuclideanSpace ℝ (Fin d) → ℂ) volume := φ.integrable
  have hφ₂ : MemLp (φ : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume := φ.memLp 2 volume
  have hφstar_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ star (φ x)) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hφ_int
  have hφstar₂ : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ star (φ x)) 2 volume :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' hφ₂
  have hconj_toLp : conjL2 d (φ.toLp 2 volume) =
      hφstar₂.toLp (fun x : EuclideanSpace ℝ (Fin d) ↦ star (φ x)) := by
    apply Lp.ext_iff.mpr
    filter_upwards [coeFn_conjL2 (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
      hφstar₂.coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  have htoLp : φ.toLp 2 volume = hφ₂.toLp (φ : EuclideanSpace ℝ (Fin d) → ℂ) :=
    Lp.ext_iff.mpr ((φ.coeFn_toLp 2 volume).trans hφ₂.coeFn_toLp.symm)
  have hqmp : QuasiMeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) • p)
      volume volume :=
    Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
  have hFφ : (⇑(fourierStdL2Equiv d (φ.toLp 2 volume)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fourierStd (φ : EuclideanSpace ℝ (Fin d) → ℂ) := by
    rw [htoLp]
    exact ae_eq_fourierStd_of_integrable hφ_int hφ₂
  have hFstar : (⇑(fourierStdL2Equiv d (conjL2 d (φ.toLp 2 volume))) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fourierStd (fun x : EuclideanSpace ℝ (Fin d) ↦ star (φ x)) := by
    rw [hconj_toLp]
    exact ae_eq_fourierStd_of_integrable hφstar_int hφstar₂
  filter_upwards [hFstar,
    coeFn_reflL2 (conjL2 d (fourierStdL2Equiv d (φ.toLp 2 volume))),
    hqmp.ae_eq_comp (coeFn_conjL2 (fourierStdL2Equiv d (φ.toLp 2 volume))),
    hqmp.ae_eq_comp hFφ] with p hp1 hp2 hp3 hp4
  change (⇑((fourierStdL2Equiv d) ((conjL2 d) (φ.toLp 2 volume)))) p =
    (⇑((reflL2 d) ((conjL2 d) ((fourierStdL2Equiv d) (φ.toLp 2 volume))))) p
  have hp3' : (conjL2 d (fourierStdL2Equiv d (φ.toLp 2 volume))) (-p) =
      star ((fourierStdL2Equiv d (φ.toLp 2 volume)) (-p)) := by
    simpa [Function.comp_apply] using hp3
  have hp4' : (fourierStdL2Equiv d (φ.toLp 2 volume)) (-p) =
      fourierStd (φ : EuclideanSpace ℝ (Fin d) → ℂ) (-p) := by
    simpa [Function.comp_apply] using hp4
  rw [hp1, hp2, hp3', hp4', fourierStd_def, fourierStd_def, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  congr 1
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal,
    Complex.conj_I, inner_neg_right]
  simp only [Complex.ofReal_neg]
  ring_nf

/-- Compatibility of real and complex scalar multiplication on complex $L^2$ spaces. -/
theorem ofReal_smul_Lp {E : Type*} [MeasureSpace E]
    (c : ℝ) (Z : Lp ℂ 2 (volume : Measure E)) :
    (c : ℝ) • Z = (c : ℂ) • Z := by
  apply Lp.ext_iff.mpr
  filter_upwards [Lp.coeFn_smul c Z, Lp.coeFn_smul (c : ℂ) Z] with x hx1 hx2
  rw [hx1, hx2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

private lemma exists_ofReal_compLp_of_reflL2_eq_conjL2 {d : ℕ}
    {Ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hΨ : reflL2 d Ψ = conjL2 d Ψ) :
    ∃ v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      fourierStdL2Equiv d (Complex.ofRealCLM.compLp v) = Ψ := by
  let Z : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := (fourierStdL2Equiv d).symm Ψ
  have hFZ : fourierStdL2Equiv d Z = Ψ := (fourierStdL2Equiv d).apply_symm_apply Ψ
  have hconjZ : conjL2 d Z = Z := by
    apply (fourierStdL2Equiv d).injective
    rw [fourierStd_conjL2, hFZ, ← hΨ]
    apply Lp.ext_iff.mpr
    have hqmp : QuasiMeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) • p)
        volume volume :=
      Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
    filter_upwards [coeFn_reflL2 (reflL2 d Ψ), hqmp.ae_eq_comp (coeFn_reflL2 Ψ)] with p hp1 hp2
    have hp2' : (reflL2 d Ψ) (-p) = Ψ (-(-p)) := by simpa [Function.comp_apply] using hp2
    rw [hp1, hp2', neg_neg]
  let v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := Complex.reCLM.compLp Z
  refine ⟨v, ?_⟩
  have hofReal : Complex.ofRealCLM.compLp v = Z := by
    apply Lp.ext_iff.mpr
    have hae_conj : (⇑(conjL2 d Z) : _) =ᵐ[volume] ⇑Z := Lp.ext_iff.mp hconjZ
    filter_upwards [Complex.ofRealCLM.coeFn_compLp v, Complex.reCLM.coeFn_compLp Z,
      coeFn_conjL2 Z, hae_conj] with x hx1 hx2 hx3 hx4
    rw [hx1, Complex.ofRealCLM_apply, hx2, Complex.reCLM_apply]
    have him : (Z x).im = 0 := by
      have hstar : star (Z x) = Z x := hx3.symm.trans hx4
      have him_eq : -(Z x).im = (Z x).im := congrArg Complex.im hstar
      linarith
    exact Complex.ext rfl (by simp [him])
  rw [hofReal, hFZ]

end L2Helpers

/-! ### 3. Sobolev space $H^4(\mathbb{R}^d)$ -/

section SobolevH4Space

/-- The Sobolev space $H^4(\mathbb{R}^d)$: real $L^2(\mathbb{R}^d)$ functions $u$
whose Fourier-defined bi-Laplacian $\Delta^2 u$ belongs to $L^2(\mathbb{R}^d)$. -/
@[ext]
structure SobolevH4 (d : ℕ) where
  /-- The underlying real $L^2(\mathbb{R}^d)$ function. -/
  toLp : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- The bi-Laplacian $\Delta^2 u$ in real $L^2(\mathbb{R}^d)$. -/
  biharmonicL2 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- Fourier-side relation $\widehat{\Delta^2 u}(p) = |p|^4 \widehat{u}(p)$ almost everywhere. -/
  fourier_biharmonic_ae :
    (⇑(fourierStdL2Equiv d (Complex.ofRealCLM.compLp biharmonicL2)) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun p ↦ ((‖p‖ ^ 4 : ℝ) : ℂ) *
        (fourierStdL2Equiv d (Complex.ofRealCLM.compLp toLp)) p

/-- An element of `SobolevH4 d` is uniquely determined by its underlying `toLp` function. -/
theorem SobolevH4.ext_toLp {d : ℕ} {u v : SobolevH4 d} (h : u.toLp = v.toLp) : u = v := by
  refine SobolevH4.ext h ?_
  apply ofReal_compLp_injective
  apply (fourierStdL2Equiv d).injective
  apply Lp.ext_iff.mpr
  filter_upwards [u.fourier_biharmonic_ae, v.fourier_biharmonic_ae] with p hpu hpv
  change (⇑(fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.biharmonicL2))) p =
    (⇑(fourierStdL2Equiv d (Complex.ofRealCLM.compLp v.biharmonicL2))) p
  rw [hpu, hpv, h]

instance (d : ℕ) : Zero (SobolevH4 d) where
  zero :=
    { toLp := 0
      biharmonicL2 := 0
      fourier_biharmonic_ae := by
        have h0 : Complex.ofRealCLM.compLp
            (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) = 0 :=
          map_zero (Complex.ofRealCLM.compLpL 2 volume)
        rw [h0, map_zero]
        filter_upwards [Lp.coeFn_zero ℂ 2
          (volume : Measure (EuclideanSpace ℝ (Fin d)))] with p _
        simp }

instance (d : ℕ) : Add (SobolevH4 d) where
  add u v :=
    { toLp := u.toLp + v.toLp
      biharmonicL2 := u.biharmonicL2 + v.biharmonicL2
      fourier_biharmonic_ae := by
        have h1 : Complex.ofRealCLM.compLp (u.biharmonicL2 + v.biharmonicL2) =
            Complex.ofRealCLM.compLp u.biharmonicL2 +
              Complex.ofRealCLM.compLp v.biharmonicL2 :=
          map_add (Complex.ofRealCLM.compLpL 2 volume) u.biharmonicL2 v.biharmonicL2
        have h2 : Complex.ofRealCLM.compLp (u.toLp + v.toLp) =
            Complex.ofRealCLM.compLp u.toLp + Complex.ofRealCLM.compLp v.toLp :=
          map_add (Complex.ofRealCLM.compLpL 2 volume) u.toLp v.toLp
        rw [h1, h2, map_add, map_add]
        filter_upwards [
          Lp.coeFn_add (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.biharmonicL2))
            (fourierStdL2Equiv d (Complex.ofRealCLM.compLp v.biharmonicL2)),
          Lp.coeFn_add (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp))
            (fourierStdL2Equiv d (Complex.ofRealCLM.compLp v.toLp)),
          u.fourier_biharmonic_ae, v.fourier_biharmonic_ae] with p hp1 hp2 hpu hpv
        rw [hp1, Pi.add_apply, hp2, Pi.add_apply, hpu, hpv]
        ring }

instance (d : ℕ) : Neg (SobolevH4 d) where
  neg u :=
    { toLp := -u.toLp
      biharmonicL2 := -u.biharmonicL2
      fourier_biharmonic_ae := by
        have h1 : Complex.ofRealCLM.compLp (-u.biharmonicL2) =
            -Complex.ofRealCLM.compLp u.biharmonicL2 :=
          map_neg (Complex.ofRealCLM.compLpL 2 volume) u.biharmonicL2
        have h2 : Complex.ofRealCLM.compLp (-u.toLp) = -Complex.ofRealCLM.compLp u.toLp :=
          map_neg (Complex.ofRealCLM.compLpL 2 volume) u.toLp
        rw [h1, h2, map_neg, map_neg]
        filter_upwards [
          Lp.coeFn_neg (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.biharmonicL2)),
          Lp.coeFn_neg (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp)),
          u.fourier_biharmonic_ae] with p hp1 hp2 hpu
        rw [hp1, Pi.neg_apply, hp2, Pi.neg_apply, hpu]
        ring }

instance (d : ℕ) : Sub (SobolevH4 d) where
  sub u v :=
    { toLp := u.toLp - v.toLp
      biharmonicL2 := u.biharmonicL2 - v.biharmonicL2
      fourier_biharmonic_ae := by
        have h1 : Complex.ofRealCLM.compLp (u.biharmonicL2 - v.biharmonicL2) =
            Complex.ofRealCLM.compLp u.biharmonicL2 -
              Complex.ofRealCLM.compLp v.biharmonicL2 :=
          map_sub (Complex.ofRealCLM.compLpL 2 volume) u.biharmonicL2 v.biharmonicL2
        have h2 : Complex.ofRealCLM.compLp (u.toLp - v.toLp) =
            Complex.ofRealCLM.compLp u.toLp - Complex.ofRealCLM.compLp v.toLp :=
          map_sub (Complex.ofRealCLM.compLpL 2 volume) u.toLp v.toLp
        rw [h1, h2, map_sub, map_sub]
        filter_upwards [
          Lp.coeFn_sub (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.biharmonicL2))
            (fourierStdL2Equiv d (Complex.ofRealCLM.compLp v.biharmonicL2)),
          Lp.coeFn_sub (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp))
            (fourierStdL2Equiv d (Complex.ofRealCLM.compLp v.toLp)),
          u.fourier_biharmonic_ae, v.fourier_biharmonic_ae] with p hp1 hp2 hpu hpv
        rw [hp1, Pi.sub_apply, hp2, Pi.sub_apply, hpu, hpv]
        ring }

instance (d : ℕ) : SMul ℝ (SobolevH4 d) where
  smul c u :=
    { toLp := c • u.toLp
      biharmonicL2 := c • u.biharmonicL2
      fourier_biharmonic_ae := by
        have h1 : Complex.ofRealCLM.compLp (c • u.biharmonicL2) =
            (c : ℂ) • Complex.ofRealCLM.compLp u.biharmonicL2 :=
          (map_smul (Complex.ofRealCLM.compLpL 2 volume) c u.biharmonicL2).trans
            (ofReal_smul_Lp c _)
        have h2 : Complex.ofRealCLM.compLp (c • u.toLp) =
            (c : ℂ) • Complex.ofRealCLM.compLp u.toLp :=
          (map_smul (Complex.ofRealCLM.compLpL 2 volume) c u.toLp).trans
            (ofReal_smul_Lp c _)
        rw [h1, h2, map_smul, map_smul]
        filter_upwards [Lp.coeFn_smul (c : ℂ)
            (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.biharmonicL2)),
          Lp.coeFn_smul (c : ℂ)
            (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp)),
          u.fourier_biharmonic_ae] with p hp1 hp2 hpu
        rw [hp1, Pi.smul_apply, hp2, Pi.smul_apply, hpu, smul_eq_mul, smul_eq_mul]
        ring }

@[simp] theorem SobolevH4.toLp_zero {d : ℕ} : (0 : SobolevH4 d).toLp = 0 := rfl
@[simp] theorem SobolevH4.toLp_add {d : ℕ} (u v : SobolevH4 d) :
    (u + v).toLp = u.toLp + v.toLp := rfl
@[simp] theorem SobolevH4.toLp_neg {d : ℕ} (u : SobolevH4 d) : (-u).toLp = -u.toLp := rfl
@[simp] theorem SobolevH4.toLp_sub {d : ℕ} (u v : SobolevH4 d) :
    (u - v).toLp = u.toLp - v.toLp := rfl
@[simp] theorem SobolevH4.toLp_smul {d : ℕ} (c : ℝ) (u : SobolevH4 d) :
    (c • u).toLp = c • u.toLp := rfl

@[simp] theorem SobolevH4.biharmonicL2_zero {d : ℕ} : (0 : SobolevH4 d).biharmonicL2 = 0 := rfl
@[simp] theorem SobolevH4.biharmonicL2_add {d : ℕ} (u v : SobolevH4 d) :
    (u + v).biharmonicL2 = u.biharmonicL2 + v.biharmonicL2 := rfl
@[simp] theorem SobolevH4.biharmonicL2_neg {d : ℕ} (u : SobolevH4 d) :
    (-u).biharmonicL2 = -u.biharmonicL2 := rfl
@[simp] theorem SobolevH4.biharmonicL2_sub {d : ℕ} (u v : SobolevH4 d) :
    (u - v).biharmonicL2 = u.biharmonicL2 - v.biharmonicL2 := rfl
@[simp] theorem SobolevH4.biharmonicL2_smul {d : ℕ} (c : ℝ) (u : SobolevH4 d) :
    (c • u).biharmonicL2 = c • u.biharmonicL2 := rfl

instance (d : ℕ) : AddCommGroup (SobolevH4 d) where
  add_assoc _ _ _ := SobolevH4.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := SobolevH4.ext (zero_add _) (zero_add _)
  add_zero _ := SobolevH4.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel _ := SobolevH4.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := SobolevH4.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := SobolevH4.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance (d : ℕ) : Module ℝ (SobolevH4 d) where
  one_smul _ := SobolevH4.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := SobolevH4.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := SobolevH4.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := SobolevH4.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := SobolevH4.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := SobolevH4.ext (zero_smul _ _) (zero_smul _ _)

/-- Pre-inner-product core on $H^4(\mathbb{R}^d)$ inducing the norm
$\|u\|_{H^4}^2 = \|u\|_{L^2}^2 + \|\Delta^2 u\|_{L^2}^2$. -/
@[instance_reducible]
def SobolevH4.innerProductCore (d : ℕ) : InnerProductSpace.Core ℝ (SobolevH4 d) where
  inner u v := ⟪u.toLp, v.toLp⟫_ℝ + ⟪u.biharmonicL2, v.biharmonicL2⟫_ℝ
  conj_inner_symm u v := by
    simp [real_inner_comm]
  re_inner_nonneg u := by
    dsimp only [RCLike.re_to_real]
    exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  definite u h := by
    have h1 : 0 ≤ ⟪u.toLp, u.toLp⟫_ℝ := real_inner_self_nonneg
    have h2 : 0 ≤ ⟪u.biharmonicL2, u.biharmonicL2⟫_ℝ := real_inner_self_nonneg
    have hu1 : ⟪u.toLp, u.toLp⟫_ℝ = 0 := by linarith
    have hu2 : ⟪u.biharmonicL2, u.biharmonicL2⟫_ℝ = 0 := by linarith
    exact SobolevH4.ext (inner_self_eq_zero.mp hu1) (inner_self_eq_zero.mp hu2)
  add_left u v w := by
    simp only [SobolevH4.toLp_add, SobolevH4.biharmonicL2_add, inner_add_left]
    ring
  smul_left u v r := by
    simp only [SobolevH4.toLp_smul, SobolevH4.biharmonicL2_smul, real_inner_smul_left,
      starRingEnd_apply, star_trivial]
    ring

instance (d : ℕ) : NormedAddCommGroup (SobolevH4 d) :=
  (SobolevH4.innerProductCore d).toNormedAddCommGroup

instance (d : ℕ) : InnerProductSpace ℝ (SobolevH4 d) :=
  InnerProductSpace.ofCore (SobolevH4.innerProductCore d).toCore

/-- Exact Hilbert-space norm identity on $H^4(\mathbb{R}^d)$:
$\|u\|_{H^4(\mathbb{R}^d)}^2 =
  \|u\|_{L^2(\mathbb{R}^d)}^2 + \|\Delta^2 u\|_{L^2(\mathbb{R}^d)}^2$. -/
theorem SobolevH4.norm_sq_eq {d : ℕ} (u : SobolevH4 d) :
    ‖u‖ ^ 2 = ‖u.toLp‖ ^ 2 + ‖u.biharmonicL2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq u.toLp,
    ← real_inner_self_eq_norm_sq u.biharmonicL2]
  rfl

/-- The $L^2(\mathbb{R}^d)$ norm is bounded by the $H^4(\mathbb{R}^d)$ norm. -/
theorem SobolevH4.norm_toLp_le {d : ℕ} (u : SobolevH4 d) : ‖u.toLp‖ ≤ ‖u‖ := by
  have hsq : ‖u.toLp‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [u.norm_sq_eq]
    linarith [sq_nonneg ‖u.biharmonicL2‖]
  nlinarith [norm_nonneg u.toLp, norm_nonneg u]

/-- The $L^2(\mathbb{R}^d)$ norm of $\Delta^2 u$ is bounded by the $H^4(\mathbb{R}^d)$ norm. -/
theorem SobolevH4.norm_biharmonicL2_le {d : ℕ} (u : SobolevH4 d) : ‖u.biharmonicL2‖ ≤ ‖u‖ := by
  have hsq : ‖u.biharmonicL2‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [u.norm_sq_eq]
    linarith [sq_nonneg ‖u.toLp‖]
  nlinarith [norm_nonneg u.biharmonicL2, norm_nonneg u]

instance (d : ℕ) : CompleteSpace (SobolevH4 d) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hlip1 : LipschitzWith 1 (fun x : SobolevH4 d ↦ x.toLp) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul, SobolevH4.toLp_sub] using
        (x - y).norm_toLp_le
  have hlip2 : LipschitzWith 1 (fun x : SobolevH4 d ↦ x.biharmonicL2) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul, SobolevH4.biharmonicL2_sub] using
        (x - y).norm_biharmonicL2_le
  have hu1 : CauchySeq (fun n ↦ (u n).toLp) := hlip1.uniformContinuous.comp_cauchySeq hu
  have hu2 : CauchySeq (fun n ↦ (u n).biharmonicL2) := hlip2.uniformContinuous.comp_cauchySeq hu
  obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hu1
  obtain ⟨w_lim, hw_lim⟩ := cauchySeq_tendsto_of_complete hu2
  have hcont : Continuous fun v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ↦
      fourierStdL2Equiv d (Complex.ofRealCLM.compLp v) :=
    (fourierStdL2Equiv d).continuous.comp (Complex.ofRealCLM.compLpL 2 volume).continuous
  have hFu : Tendsto (fun n ↦ fourierStdL2Equiv d (Complex.ofRealCLM.compLp (u n).toLp))
      atTop (𝓝 (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u_lim))) :=
    (hcont.tendsto u_lim).comp hu_lim
  have hFw : Tendsto (fun n ↦ fourierStdL2Equiv d (Complex.ofRealCLM.compLp (u n).biharmonicL2))
      atTop (𝓝 (fourierStdL2Equiv d (Complex.ofRealCLM.compLp w_lim))) :=
    (hcont.tendsto w_lim).comp hw_lim
  obtain ⟨ns, hns_mono, hae_u⟩ := (tendstoInMeasure_of_tendsto_Lp hFu).exists_seq_tendsto_ae
  obtain ⟨ms, hms_mono, hae_w⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hFw.comp hns_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hae_compat :
      (⇑(fourierStdL2Equiv d (Complex.ofRealCLM.compLp w_lim)) :
          EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun p ↦ ((‖p‖ ^ 4 : ℝ) : ℂ) *
          (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u_lim)) p := by
    have hae_step : ∀ᵐ p ∂volume, ∀ k : ℕ,
        (fourierStdL2Equiv d (Complex.ofRealCLM.compLp (u (ns (ms k))).biharmonicL2)) p =
          ((‖p‖ ^ 4 : ℝ) : ℂ) *
            (fourierStdL2Equiv d (Complex.ofRealCLM.compLp (u (ns (ms k))).toLp)) p :=
      ae_all_iff.mpr fun k ↦ (u (ns (ms k))).fourier_biharmonic_ae
    filter_upwards [hae_u, hae_w, hae_step] with p hpu hpw hpk
    have hpu' : Tendsto
        (fun k ↦ (fourierStdL2Equiv d (Complex.ofRealCLM.compLp (u (ns (ms k))).toLp)) p)
        atTop (𝓝 ((fourierStdL2Equiv d (Complex.ofRealCLM.compLp u_lim)) p)) :=
      hpu.comp hms_mono.tendsto_atTop
    have hlim_rhs : Tendsto
        (fun k ↦ ((‖p‖ ^ 4 : ℝ) : ℂ) *
          (fourierStdL2Equiv d (Complex.ofRealCLM.compLp (u (ns (ms k))).toLp)) p)
        atTop (𝓝 (((‖p‖ ^ 4 : ℝ) : ℂ) *
          (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u_lim)) p)) :=
      hpu'.const_mul _
    exact tendsto_nhds_unique hpw (hlim_rhs.congr fun k ↦ (hpk k).symm)
  let lim : SobolevH4 d :=
    { toLp := u_lim
      biharmonicL2 := w_lim
      fourier_biharmonic_ae := hae_compat }
  refine ⟨lim, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hsq_lim : Tendsto (fun n ↦ ‖u n - lim‖ ^ 2) atTop (𝓝 0) := by
    have h1 := ((tendsto_iff_norm_sub_tendsto_zero.mp hu_lim).pow 2)
    have h2 := ((tendsto_iff_norm_sub_tendsto_zero.mp hw_lim).pow 2)
    simpa [SobolevH4.norm_sq_eq, lim] using h1.add h2
  have hsqrt := hsq_lim.sqrt
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

/-- Canonical projection $H^4(\mathbb{R}^d) \to L^2(\mathbb{R}^d)$ as a bounded linear map. -/
@[expose]
def SobolevH4.toLpCLM (d : ℕ) :
    SobolevH4 d →L[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  LinearMap.mkContinuous
    { toFun := fun u : SobolevH4 d ↦ u.toLp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun u ↦ by simpa using u.norm_toLp_le)

/-- Evaluation of `SobolevH4.toLpCLM`. -/
@[simp]
theorem SobolevH4.toLpCLM_apply {d : ℕ} (u : SobolevH4 d) :
    SobolevH4.toLpCLM d u = u.toLp :=
  rfl

/-- The bi-Laplacian $\Delta^2 : H^4(\mathbb{R}^d) \to L^2(\mathbb{R}^d)$ as a bounded linear
map. -/
@[expose]
def SobolevH4.biharmonicCLM (d : ℕ) :
    SobolevH4 d →L[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  LinearMap.mkContinuous
    { toFun := fun u : SobolevH4 d ↦ u.biharmonicL2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun u ↦ by simpa using u.norm_biharmonicL2_le)

/-- Evaluation of `SobolevH4.biharmonicCLM`. -/
@[simp]
theorem SobolevH4.biharmonicCLM_apply {d : ℕ} (u : SobolevH4 d) :
    SobolevH4.biharmonicCLM d u = u.biharmonicL2 :=
  rfl

/-- Squared $L^2(\mathbb{R}^d)$ norm of `hf₂.toLp f` as an integral. -/
theorem norm_toLp_sq_eq_integral {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf₂ : MemLp f 2 volume) :
    ‖hf₂.toLp f‖ ^ 2 = ∫ x : EuclideanSpace ℝ (Fin d), f x ^ 2 := by
  rw [norm_sq_Lp_two_eq_integral]
  refine integral_congr_ae (hf₂.coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, Real.norm_eq_abs, sq_abs]

/-- Real $L^2(\mathbb{R}^d)$ synthesis from a Hermitian-symmetric complex $L^2$ Fourier
transform. -/
theorem SobolevH4.exists_real_of_fourier_symm {d : ℕ}
    {Ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hΨ_symm : (⇑Ψ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun p ↦ star (Ψ (-p))) :
    ∃ v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      fourierStdL2Equiv d (Complex.ofRealCLM.compLp v) = Ψ := by
  have hΨ_rc : reflL2 d Ψ = conjL2 d Ψ := by
    apply Lp.ext_iff.mpr
    filter_upwards [coeFn_reflL2 Ψ, coeFn_conjL2 Ψ, hΨ_symm] with p hp1 hp2 hp3
    rw [hp1, hp2]
    exact (star_star (Ψ (-p))).symm.trans (congrArg star hp3.symm)
  exact exists_ofReal_compLp_of_reflL2_eq_conjL2 hΨ_rc

/-- Fourier synthesis of an element $u \in H^4(\mathbb{R}^d)$ from a Hermitian-symmetric
$L^2(\mathbb{R}^d; \mathbb{C})$ Fourier transform $\Psi$ whose $|p|^4 \Psi$ also lies in
$L^2(\mathbb{R}^d; \mathbb{C})$. -/
theorem SobolevH4.exists_of_fourier {d : ℕ}
    {Ψ Φ₄ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hΨ_symm : (⇑Ψ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun p ↦ star (Ψ (-p)))
    (hΦ₄_ae : (⇑Φ₄ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun p ↦ ((‖p‖ ^ 4 : ℝ) : ℂ) * Ψ p) :
    ∃ u : SobolevH4 d,
      fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp) = Ψ ∧
      fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.biharmonicL2) = Φ₄ := by
  have hqmp : QuasiMeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) • p)
      volume volume :=
    Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
  have hΦ₄_symm : (⇑Φ₄ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun p ↦ star (Φ₄ (-p)) := by
    filter_upwards [hqmp.ae_eq_comp hΦ₄_ae, hΦ₄_ae, hΨ_symm] with p hp1 hp2 hp3
    have hp1' : Φ₄ (-p) = ((‖-p‖ ^ 4 : ℝ) : ℂ) * Ψ (-p) := by
      simpa [Function.comp_apply] using hp1
    have hΨ_star : Ψ (-p) = star (Ψ p) :=
      (star_star (Ψ (-p))).symm.trans (congrArg star hp3.symm)
    rw [hp2, hp1', norm_neg, hΨ_star, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]
  obtain ⟨u₀, hu₀⟩ := SobolevH4.exists_real_of_fourier_symm hΨ_symm
  obtain ⟨w₀, hw₀⟩ := SobolevH4.exists_real_of_fourier_symm hΦ₄_symm
  refine ⟨{ toLp := u₀, biharmonicL2 := w₀, fourier_biharmonic_ae := ?_ }, hu₀, hw₀⟩
  rw [hw₀, hu₀]
  exact hΦ₄_ae

end SobolevH4Space

end Papers.arxiv_2603_07804
