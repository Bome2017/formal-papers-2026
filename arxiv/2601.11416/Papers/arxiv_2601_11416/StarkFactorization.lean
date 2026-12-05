module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey A. Ponomarenko, Morteza Hajati,
   "Wigner picture of partially coherent accelerating beams", arXiv:2601.11416 (v1),
   https://arxiv.org/abs/2601.11416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11416.ParaxialEvolution

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Stark Hamiltonian Evolution and Operator Factorization (Equations 4–5)

This module formalizes the Stark/linear-potential Hamiltonian evolution $\exp(-i z \hat{H})$ for
$\hat{H} = \hat{k}^2 / 2 + \hat{x}$ and the operator factorization identity from Eqs. (4)–(5) of
S. A. Ponomarenko and M. Hajati, *Wigner picture of partially coherent accelerating beams*,
`arXiv:2601.11416v1`, together with the Case-1 disproof of the literal cubic phase $e^{iz^3/6}$
printed in Eq. (4).

## Main declarations

* `Papers.arxiv_2601_11416.linHamPhase`,
  `Papers.arxiv_2601_11416.linHamPropagator`,
  `Papers.arxiv_2601_11416.linHamSchwartz`,
  `Papers.arxiv_2601_11416.linHamSchwartz_pde`: unitary Stark evolution $\exp(-i z \hat{H})$
  on $L^2(\mathbb{R}, \mathbb{C})$ and $\mathcal{S}(\mathbb{R}, \mathbb{C})$ solving
  $i \partial_z \psi = (-\tfrac{1}{2}\partial_x^2 + x)\psi$ (Eq. 5).
* `Papers.arxiv_2601_11416.paraxialPropagator_eq_factorization`,
  `Papers.arxiv_2601_11416.paraxialSchwartz_eq_factorization`: repaired factorization
  $e^{-iz\hat{k}^2/2} = e^{-iz^3/3} e^{izx} e^{-i\hat{k} z^2/2} e^{-iz\hat{H}}$ (Eq. 4).
* `Papers.arxiv_2601_11416.literal_eq4_factorization_false`,
  `Papers.arxiv_2601_11416.exists_nonzero_lp_for_literal_eq4`: counterexample refuting the
  literal cubic phase $e^{iz^3/6}$ printed in Eq. (4) together with a nonzero
  Gaussian $L^2$ witness.

## Source correspondence

* `Wigner_picture_of_partially_coherent_accelerating_beams.tex`:
  - Eq. (4) (, line 72) and Eq. (5) (line 76): `linHamPropagator`,
    `linHamSchwartz`, `linHamSchwartz_pde`, `paraxialPropagator_eq_factorization`,
    `paraxialSchwartz_eq_factorization`, `literal_eq4_factorization_false`.

## Formalization Notes

* Eq. (4) ( at line 73 of
  `Wigner_picture_of_partially_coherent_accelerating_beams.tex`, `arXiv:2601.11416v1`) prints
  the cubic phase factor $e^{i z^3 / 6}$, whereas exact equality requires $e^{-i z^3 / 3}$
  (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory Complex Filter
open scoped FourierTransform SchwartzMap LineDeriv Topology

namespace Papers.arxiv_2601_11416

private lemma hasDerivAt_cexp_ofReal {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((f s : ℂ) * I))
      (((f' : ℂ) * I) * Complex.exp ((f t : ℂ) * I)) t :=
  (hf.ofReal_comp.mul_const I).cexp.congr_deriv (mul_comm _ _)

private lemma integrable_pow_mul_fourier_schwartz (u : 𝓢(ℝ, ℂ)) (k : ℕ) :
    Integrable (fun ξ : ℝ ↦ ‖ξ‖ ^ k * ‖𝓕 u ξ‖) := by
  let p : ℕ := (volume : Measure ℝ).integrablePower
  obtain ⟨C₀, _, hC₀⟩ := (𝓕 u).decay 0 0
  obtain ⟨C₁, _, hC₁⟩ := (𝓕 u).decay (k + p) 0
  let C : ℝ := 2 ^ (k + p) * (C₀ + C₁)
  refine ((Measure.integrable_pow_neg_integrablePower
    (μ := (volume : Measure ℝ))).const_mul C).mono'
    ((by fun_prop : Continuous fun ξ : ℝ ↦ ‖ξ‖ ^ k * ‖𝓕 u ξ‖).aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h1p : (1 + ‖ξ‖) ^ (k + p) ≤ 2 ^ (k + p) * (1 + ‖ξ‖ ^ (k + p)) := by
    rcases le_total ‖ξ‖ 1 with hξ | hξ
    · have hA : (1 + ‖ξ‖) ^ (k + p) ≤ (2 : ℝ) ^ (k + p) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      calc (1 + ‖ξ‖) ^ (k + p) ≤ 2 ^ (k + p) * 1 := by linarith
        _ ≤ 2 ^ (k + p) * (1 + ‖ξ‖ ^ (k + p)) := by
            gcongr; linarith [pow_nonneg (norm_nonneg ξ) (k + p)]
    · calc (1 + ‖ξ‖) ^ (k + p) ≤ (2 * ‖ξ‖) ^ (k + p) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2 ^ (k + p) * ‖ξ‖ ^ (k + p) := mul_pow _ _ _
        _ ≤ 2 ^ (k + p) * (1 + ‖ξ‖ ^ (k + p)) := by gcongr; linarith
  have hd0 : ‖𝓕 u ξ‖ ≤ C₀ := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hC₀ ξ
  have hd1 : ‖ξ‖ ^ (k + p) * ‖𝓕 u ξ‖ ≤ C₁ := by
    simpa only [norm_iteratedFDeriv_zero] using hC₁ ξ
  calc ‖ξ‖ ^ k * ‖𝓕 u ξ‖ * (1 + ‖ξ‖) ^ p
      ≤ (1 + ‖ξ‖) ^ k * ‖𝓕 u ξ‖ * (1 + ‖ξ‖) ^ p := by
        gcongr; exact le_add_of_nonneg_left zero_le_one
    _ = (1 + ‖ξ‖) ^ (k + p) * ‖𝓕 u ξ‖ := by rw [pow_add]; ring
    _ ≤ 2 ^ (k + p) * (1 + ‖ξ‖ ^ (k + p)) * ‖𝓕 u ξ‖ := by gcongr
    _ = 2 ^ (k + p) * (‖𝓕 u ξ‖ + ‖ξ‖ ^ (k + p) * ‖𝓕 u ξ‖) := by ring
    _ ≤ C := by dsimp only [C]; gcongr

private lemma lineDerivOp_one_eq_deriv (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (∂_{(1 : ℝ)} f) x = deriv f x := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact ((SchwartzMap.differentiableAt f).hasFDerivAt.hasDerivAt).deriv

private lemma deriv_deriv_schwartz_eq_fourier (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    deriv (deriv f) x =
      ∫ ξ : ℝ, (𝐞 (ξ * x) : ℂ) * (-(2 * Real.pi) ^ 2 * ξ ^ 2 * 𝓕 f ξ) := by
  have h1 : (fun y : ℝ ↦ deriv f y) = (∂_{(1 : ℝ)} f : 𝓢(ℝ, ℂ)) :=
    funext fun y ↦ (lineDerivOp_one_eq_deriv f y).symm
  have h2 : deriv (deriv f) x = (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} f)) x := by
    change deriv (fun y ↦ deriv f y) x = _
    rw [h1]
    exact (lineDerivOp_one_eq_deriv (∂_{(1 : ℝ)} f) x).symm
  have hinv_eq : (𝓕⁻ (𝓕 (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} f))) : 𝓢(ℝ, ℂ)) =
      ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} f) := FourierTransform.fourierInv_fourier_eq _
  have hinv := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g x) hinv_eq
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hinv
  rw [h2, ← hinv]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  simp only [SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply, RCLike.inner_apply, conj_trivial,
    Circle.smul_def, smul_eq_mul, one_mul, Complex.real_smul, mul_comm x ξ]
  push_cast
  ring

/-! ### 1. Stark Hamiltonian Propagator (Equation 5) -/

/-- Unimodular Fourier phase `ξ ↦ exp(-i (2π² ξ² z + π ξ z² + z³ / 6))` appearing in the
characteristic solution of the Stark Hamiltonian `Ĥ = k̂² / 2 + x̂`. -/
def linHamPhase (z ξ : ℝ) : ℂ :=
  Complex.exp (((-(2 * Real.pi ^ 2 * ξ ^ 2 * z + Real.pi * ξ * z ^ 2 +
    z ^ 3 / 6) : ℝ) : ℂ) * Complex.I)

theorem linHamPhase_apply (z ξ : ℝ) :
    linHamPhase z ξ = Complex.exp (((-(2 * Real.pi ^ 2 * ξ ^ 2 * z + Real.pi * ξ * z ^ 2 +
      z ^ 3 / 6) : ℝ) : ℂ) * Complex.I) := by
  rfl

@[simp]
theorem norm_linHamPhase (z ξ : ℝ) : ‖linHamPhase z ξ‖ = 1 := by
  rw [linHamPhase_apply]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma hasTemperateGrowth_linHamPhase (z : ℝ) :
    (linHamPhase z).HasTemperateGrowth := by
  have hq : (fun ξ : ℝ ↦
      -(2 * Real.pi ^ 2 * ξ ^ 2 * z + Real.pi * ξ * z ^ 2 + z ^ 3 / 6)).HasTemperateGrowth := by
    fun_prop
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hq

private lemma memLp_linHamPhase (z : ℝ) : MemLp (linHamPhase z) ⊤ volume := by
  have hc : Continuous (linHamPhase z) := by unfold linHamPhase; fun_prop
  exact memLp_top_of_bound hc.aestronglyMeasurable 1
    (Eventually.of_forall fun ξ ↦ (norm_linHamPhase z ξ).le)

/-- The unitary evolution group `exp(-i z Ĥ)` generated by the Stark/linear-potential Hamiltonian
`Ĥ = k̂² / 2 + x̂` (Eq. 5) on `L²(ℝ, ℂ)`, constructed directly from its characteristic solution on
the Fourier side without assuming Eq. (4). -/
def linHamPropagator (z : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  FourierTransform.fourierInvCLM ℂ (Lp ℂ 2 (volume : Measure ℝ)) ∘L
    ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ⊤ 2 2
      ((memLp_linHamPhase z).toLp (linHamPhase z))) ∘L
    translateLp (-z / (2 * Real.pi)) ∘L
    FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℝ))

/-- On the Fourier side, `linHamPropagator z` acts by frequency shift `ξ ↦ ξ + z/(2π)` and
multiplication by `linHamPhase z`. -/
theorem coeFn_fourier_linHamPropagator (z : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (linHamPropagator z f) =ᵐ[volume]
      fun ξ ↦ linHamPhase z ξ * translateLp (-z / (2 * Real.pi)) (𝓕 f) ξ := by
  have hm := memLp_linHamPhase z
  have hF : (𝓕 (linHamPropagator z f) : Lp ℂ 2 (volume : Measure ℝ)) =
      hm.toLp (linHamPhase z) • translateLp (-z / (2 * Real.pi)) (𝓕 f) := by
    dsimp only [linHamPropagator]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, FourierTransform.fourierInvCLM_apply,
      FourierTransform.fourierCLM_apply, FourierTransform.fourier_fourierInv_eq]
    apply Lp.ext
    filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder
      (r := 2) (hm.toLp (linHamPhase z))
      (translateLp (-z / (2 * Real.pi)) (𝓕 f)),
      Lp.coeFn_lpSMul (r := 2) (hm.toLp (linHamPhase z))
        (translateLp (-z / (2 * Real.pi)) (𝓕 f))] with ξ h₁ h₂
    rw [ContinuousLinearMap.holderL_apply_apply, h₁, h₂]
    rfl
  filter_upwards [hF ▸ Lp.coeFn_lpSMul (r := 2) (hm.toLp (linHamPhase z))
    (translateLp (-z / (2 * Real.pi)) (𝓕 f)), hm.coeFn_toLp] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply', h₂, smul_eq_mul]

/-- The Stark evolution `exp(-i z Ĥ)` preserves the `L²` norm for all `z : ℝ`. -/
@[simp]
theorem norm_linHamPropagator_apply (z : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖linHamPropagator z f‖ = ‖f‖ := by
  rw [← Lp.norm_fourier_eq]
  have h1 : ‖(𝓕 (linHamPropagator z f) : Lp ℂ 2 (volume : Measure ℝ))‖ =
      ‖translateLp (-z / (2 * Real.pi)) (𝓕 f)‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine (eLpNorm_norm _ (Lp.aestronglyMeasurable _)).symm.trans
      ((eLpNorm_congr_ae ?_).trans (eLpNorm_norm _ (Lp.aestronglyMeasurable _)))
    filter_upwards [coeFn_fourier_linHamPropagator z f] with ξ hξ
    rw [hξ, norm_mul, norm_linHamPhase, one_mul]
  rw [h1, norm_translateLp_apply, Lp.norm_fourier_eq]

/-- At `z = 0`, `linHamPropagator 0 = id`. -/
@[simp]
theorem linHamPropagator_zero :
    linHamPropagator 0 = ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  ext1 f
  refine (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).injective ?_
  change (𝓕 (linHamPropagator 0 f) : Lp ℂ 2 (volume : Measure ℝ)) =
    𝓕 (ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) f)
  apply Lp.ext
  filter_upwards [coeFn_fourier_linHamPropagator 0 f, coeFn_translateLp 0 (𝓕 f)] with ξ h₁ h₂
  rw [h₁]
  simp only [neg_zero, zero_div, h₂, sub_zero, ContinuousLinearMap.id_apply]
  simp [linHamPhase_apply]

/-- Group law for the Stark propagator: `exp(-i(z₁ + z₂)Ĥ) = exp(-i z₁ Ĥ) exp(-i z₂ Ĥ)`. -/
theorem linHamPropagator_add (z₁ z₂ : ℝ) :
    linHamPropagator (z₁ + z₂) = linHamPropagator z₁ ∘L linHamPropagator z₂ := by
  ext1 f
  refine (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).injective ?_
  change (𝓕 (linHamPropagator (z₁ + z₂) f) : Lp ℂ 2 (volume : Measure ℝ)) =
    𝓕 (linHamPropagator z₁ (linHamPropagator z₂ f))
  apply Lp.ext
  have hsub := (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ)
    (-z₁ / (2 * Real.pi))).quasiMeasurePreserving.ae_eq_comp
    (coeFn_fourier_linHamPropagator z₂ f)
  have htr2 := (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ)
    (-z₁ / (2 * Real.pi))).quasiMeasurePreserving.ae_eq_comp
    (coeFn_translateLp (-z₂ / (2 * Real.pi)) (𝓕 f))
  have htr : translateLp (-z₁ / (2 * Real.pi)) (𝓕 (linHamPropagator z₂ f)) =ᵐ[volume]
      fun ξ ↦ linHamPhase z₂ (ξ + z₁ / (2 * Real.pi)) *
        𝓕 f (ξ + (z₁ + z₂) / (2 * Real.pi)) := by
    filter_upwards [coeFn_translateLp (-z₁ / (2 * Real.pi)) (𝓕 (linHamPropagator z₂ f)),
      hsub, htr2] with ξ h₁ h₂ h₃
    simp only [Function.comp_apply] at h₂ h₃
    rw [h₁, h₂, h₃]
    congr 2 <;> ring
  filter_upwards [coeFn_fourier_linHamPropagator (z₁ + z₂) f,
    coeFn_fourier_linHamPropagator z₁ (linHamPropagator z₂ f),
    coeFn_translateLp (-(z₁ + z₂) / (2 * Real.pi)) (𝓕 f),
    htr] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, ← mul_assoc]
  have hadd_arg : ξ - -(z₁ + z₂) / (2 * Real.pi) = ξ + (z₁ + z₂) / (2 * Real.pi) := by ring
  rw [hadd_arg]
  congr 1
  rw [linHamPhase_apply, linHamPhase_apply, linHamPhase_apply, ← Complex.exp_add]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring

/-- The Stark evolution operator `exp(-i z Ĥ)` on Schwartz space `𝓢(ℝ, ℂ)`. -/
def linHamSchwartz (z : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (FourierTransform.fourierInvCLM ℂ 𝓢(ℝ, ℂ)) ∘L
    (SchwartzMap.smulLeftCLM ℂ (linHamPhase z)) ∘L
    (SchwartzMap.compSubConstCLM (𝕜 := ℂ) (-z / (2 * Real.pi))) ∘L
    (FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ))

theorem fourier_linHamSchwartz_apply (z : ℝ) (u : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (linHamSchwartz z u) ξ = linHamPhase z ξ * 𝓕 u (ξ + z / (2 * Real.pi)) := by
  dsimp only [linHamSchwartz]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, FourierTransform.fourierInvCLM_apply,
    FourierTransform.fourierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_linHamPhase z),
    SchwartzMap.compSubConstCLM_apply, smul_eq_mul]
  congr 2
  ring

theorem linHamSchwartz_toLp (z : ℝ) (u : 𝓢(ℝ, ℂ)) :
    (linHamSchwartz z u).toLp 2 = linHamPropagator z (u.toLp 2) := by
  refine (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).injective ?_
  change (𝓕 ((linHamSchwartz z u).toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) =
    𝓕 (linHamPropagator z (u.toLp 2))
  rw [SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  have h5 := (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ)
    (-z / (2 * Real.pi))).quasiMeasurePreserving.ae_eq_comp
    ((SchwartzMap.toLp_fourier_eq u).symm ▸ (𝓕 u).coeFn_toLp 2 volume)
  filter_upwards [(𝓕 (linHamSchwartz z u)).coeFn_toLp 2 volume,
    coeFn_fourier_linHamPropagator z (u.toLp 2),
    coeFn_translateLp (-z / (2 * Real.pi)) (𝓕 (u.toLp 2)), h5] with ξ h₁ h₂ h₃ h₅
  rw [h₁, h₂, h₃, fourier_linHamSchwartz_apply]
  congr 1
  simp only [Function.comp_apply] at h₅
  rw [neg_div, sub_neg_eq_add] at h₅
  rw [neg_div, sub_neg_eq_add]
  exact h₅.symm

/-! ### 2. Repaired Eq. (4) Factorization and Case-1 Disproof -/

/-- **Repaired operator factorization (Eq. 4)** on `L²(ℝ, ℂ)`:
`exp(-i z k̂² / 2) = exp(-i z³ / 3) exp(i z x) exp(-i k̂ z² / 2) exp(-i z Ĥ)`. -/
theorem paraxialPropagator_eq_factorization (z : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    paraxialPropagator z f =
      Complex.exp (((-(z ^ 3 / 3) : ℝ) : ℂ) * Complex.I) •
        modulateLp z (translateLp (z ^ 2 / 2) (linHamPropagator z f)) := by
  refine (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).injective ?_
  change (𝓕 (paraxialPropagator z f) : Lp ℂ 2 (volume : Measure ℝ)) =
    𝓕 (Complex.exp (((-(z ^ 3 / 3) : ℝ) : ℂ) * Complex.I) •
      modulateLp z (translateLp (z ^ 2 / 2) (linHamPropagator z f)))
  rw [FourierSMul.fourier_smul, fourier_modulateLp]
  apply Lp.ext
  have hshift := (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ)
    (z / (2 * Real.pi))).quasiMeasurePreserving.ae_eq_comp
    (coeFn_fourier_translateLp (z ^ 2 / 2) (linHamPropagator z f))
  have hlin := (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ)
    (z / (2 * Real.pi))).quasiMeasurePreserving.ae_eq_comp
    (coeFn_fourier_linHamPropagator z f)
  have htr2 := (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ)
    (z / (2 * Real.pi))).quasiMeasurePreserving.ae_eq_comp
    (coeFn_translateLp (-z / (2 * Real.pi)) (𝓕 f))
  filter_upwards [coeFn_fourier_paraxialPropagator z f,
    Lp.coeFn_smul (Complex.exp (((-(z ^ 3 / 3) : ℝ) : ℂ) * Complex.I))
      (translateLp (z / (2 * Real.pi)) (𝓕 (translateLp (z ^ 2 / 2) (linHamPropagator z f)))),
    coeFn_translateLp (z / (2 * Real.pi)) (𝓕 (translateLp (z ^ 2 / 2) (linHamPropagator z f))),
    hshift, hlin, htr2] with ξ h_lhs h_smul h_tr h_sh h_ln h_tr2
  simp only [Function.comp_apply] at h_sh h_ln h_tr2
  rw [h_lhs, h_smul, Pi.smul_apply, smul_eq_mul, h_tr, h_sh, h_ln, h_tr2]
  have harg : (ξ - z / (2 * Real.pi)) - -z / (2 * Real.pi) = ξ := by ring
  rw [harg, paraxialPhase_apply, linHamPhase_apply]
  have hmul : Complex.exp (((-(z ^ 3 / 3) : ℝ) : ℂ) * Complex.I) *
      (Complex.exp (((-(2 * Real.pi * (z ^ 2 / 2) * (ξ - z / (2 * Real.pi))) : ℝ) : ℂ) *
        Complex.I) *
        (Complex.exp (((-(2 * Real.pi ^ 2 * (ξ - z / (2 * Real.pi)) ^ 2 * z +
          Real.pi * (ξ - z / (2 * Real.pi)) * z ^ 2 + z ^ 3 / 6) : ℝ) : ℂ) * Complex.I) *
          𝓕 f ξ)) =
      Complex.exp (((-(2 * Real.pi ^ 2 * z * ξ ^ 2) : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ := by
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 3
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring
  exact hmul.symm

private lemma toLp_smul_schwartz (c : ℂ) (u : 𝓢(ℝ, ℂ)) :
    (c • u).toLp 2 volume = c • u.toLp 2 volume := by
  apply Lp.ext
  filter_upwards [(c • u).coeFn_toLp 2 volume, Lp.coeFn_smul c (u.toLp 2 volume),
    u.coeFn_toLp 2 volume] with x h₁ h₂ h₃
  rw [h₁, h₂, smul_apply, Pi.smul_apply, h₃]

/-- **Repaired operator factorization (Eq. 4)** on Schwartz space `𝓢(ℝ, ℂ)`. -/
theorem paraxialSchwartz_eq_factorization (z : ℝ) (u : 𝓢(ℝ, ℂ)) :
    paraxialSchwartz z u =
      Complex.exp (((-(z ^ 3 / 3) : ℝ) : ℂ) * Complex.I) •
        modulateSchwartz z (SchwartzMap.compSubConstCLM (𝕜 := ℂ) (z ^ 2 / 2)
          (linHamSchwartz z u)) := by
  have htoLp : (paraxialSchwartz z u).toLp 2 =
      (Complex.exp (((-(z ^ 3 / 3) : ℝ) : ℂ) * Complex.I) •
        modulateSchwartz z (SchwartzMap.compSubConstCLM (𝕜 := ℂ) (z ^ 2 / 2)
          (linHamSchwartz z u))).toLp 2 := by
    rw [paraxialSchwartz_toLp, paraxialPropagator_eq_factorization,
      toLp_smul_schwartz, modulateSchwartz_toLp, compSubConstCLM_toLp, linHamSchwartz_toLp]
  have h1 := (paraxialSchwartz z u).coeFn_toLp 2 volume
  have h2 := (Complex.exp (((-(z ^ 3 / 3) : ℝ) : ℂ) * Complex.I) •
    modulateSchwartz z (SchwartzMap.compSubConstCLM (𝕜 := ℂ) (z ^ 2 / 2)
      (linHamSchwartz z u))).coeFn_toLp 2 volume
  have hae := h1.symm.trans (htoLp ▸ h2)
  ext x
  exact congrFun ((Continuous.ae_eq_iff_eq volume (by fun_prop) (by fun_prop)).mp hae) x

/-- Coordinate expression of the Stark evolution on Schwartz space:
`(exp(-i z Ĥ) u)(x) = exp(-i(z x + z³ / 6)) (exp(-i z k̂² / 2) u)(x + z² / 2)`. -/
theorem linHamSchwartz_apply_eq (z : ℝ) (u : 𝓢(ℝ, ℂ)) (x : ℝ) :
    linHamSchwartz z u x =
      Complex.exp (((-(z * x + z ^ 3 / 6) : ℝ) : ℂ) * Complex.I) *
        paraxialSchwartz z u (x + z ^ 2 / 2) := by
  have hpt := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g (x + z ^ 2 / 2))
    (paraxialSchwartz_eq_factorization z u)
  rw [smul_apply, smul_eq_mul, modulateSchwartz_apply,
    SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right] at hpt
  rw [hpt, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  have hsum : (((-(z * x + z ^ 3 / 6) : ℝ) : ℂ) * Complex.I +
      (((-(z ^ 3 / 3) : ℝ) : ℂ) * Complex.I +
        ((z * (x + z ^ 2 / 2) : ℝ) : ℂ) * Complex.I)) = 0 := by
    push_cast; ring
  rw [add_assoc, hsum, Complex.exp_zero, one_mul]

/-- **Stark/linear-potential Schrödinger PDE on Schwartz space** (Eq. 5):
`i ∂_z (exp(-i z Ĥ) u₀)(x) = (-(1/2) ∂_x² + x) (exp(-i z Ĥ) u₀)(x)`. -/
theorem linHamSchwartz_pde (u₀ : 𝓢(ℝ, ℂ)) (x z : ℝ) :
    Complex.I * deriv (fun t : ℝ ↦ linHamSchwartz t u₀ x) z =
      -(1 / 2 : ℂ) * deriv (deriv (linHamSchwartz z u₀)) x +
        (x : ℂ) * linHamSchwartz z u₀ x := by
  let φ : ℝ → ℂ := fun y ↦ Complex.exp (((-(z * y + z ^ 3 / 6) : ℝ) : ℂ) * Complex.I)
  let ψ : ℝ → ℂ := fun y ↦ paraxialSchwartz z u₀ (y + z ^ 2 / 2)
  have hφ_d (y : ℝ) : HasDerivAt φ (-((z : ℂ) * I) * φ y) y := by
    have harg : HasDerivAt (fun s : ℝ ↦ -(z * s + z ^ 3 / 6)) (-z) y := by
      refine (((hasDerivAt_id y).const_mul (-z) |>.add_const
        (-(z ^ 3 / 6))).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv
        (mul_one _)
      dsimp only [id_eq]; ring
    exact (hasDerivAt_cexp_ofReal harg).congr_deriv (by dsimp only [φ]; push_cast; ring)
  have hψ_d (y : ℝ) : HasDerivAt ψ (deriv (paraxialSchwartz z u₀) (y + z ^ 2 / 2)) y := by
    have hshift : HasDerivAt (fun r : ℝ ↦ r + z ^ 2 / 2) 1 y := by
      simpa using (hasDerivAt_id y).add_const (z ^ 2 / 2)
    have hps : HasDerivAt (paraxialSchwartz z u₀ : ℝ → ℂ)
        (deriv (paraxialSchwartz z u₀) (y + z ^ 2 / 2)) (y + z ^ 2 / 2) :=
      ((paraxialSchwartz z u₀).differentiableAt (x := y + z ^ 2 / 2)).hasDerivAt
    exact (hps.scomp y hshift).congr_deriv (one_smul ℝ _)
  have hψ'_d (y : ℝ) :
      HasDerivAt (fun r : ℝ ↦ deriv (paraxialSchwartz z u₀) (r + z ^ 2 / 2))
        (deriv (deriv (paraxialSchwartz z u₀)) (y + z ^ 2 / 2)) y := by
    have h1 : deriv (paraxialSchwartz z u₀) =
        (∂_{(1 : ℝ)} (paraxialSchwartz z u₀) : 𝓢(ℝ, ℂ)) :=
      funext fun r ↦ (lineDerivOp_one_eq_deriv (paraxialSchwartz z u₀) r).symm
    have hps : HasDerivAt (deriv (paraxialSchwartz z u₀))
        (deriv (deriv (paraxialSchwartz z u₀)) (y + z ^ 2 / 2)) (y + z ^ 2 / 2) := by
      rw [h1]
      exact ((∂_{(1 : ℝ)} (paraxialSchwartz z u₀)).differentiableAt
        (x := y + z ^ 2 / 2)).hasDerivAt
    have hshift : HasDerivAt (fun r : ℝ ↦ r + z ^ 2 / 2) 1 y := by
      simpa using (hasDerivAt_id y).add_const (z ^ 2 / 2)
    exact (hps.scomp y hshift).congr_deriv (one_smul ℝ _)
  have h_dx : deriv (linHamSchwartz z u₀) =
      fun y : ℝ ↦ φ y * (-((z : ℂ) * I) * ψ y +
        deriv (paraxialSchwartz z u₀) (y + z ^ 2 / 2)) := by
    ext y
    have hfun : (linHamSchwartz z u₀ : ℝ → ℂ) = φ * ψ :=
      funext fun r ↦ linHamSchwartz_apply_eq z u₀ r
    rw [hfun, ((hφ_d y).mul (hψ_d y)).deriv]
    ring
  have h_dxx : deriv (deriv (linHamSchwartz z u₀)) x =
      φ x * ((-(z : ℂ) ^ 2) * ψ x - 2 * (z : ℂ) * I *
        deriv (paraxialSchwartz z u₀) (x + z ^ 2 / 2) +
        deriv (deriv (paraxialSchwartz z u₀)) (x + z ^ 2 / 2)) := by
    rw [h_dx]
    have hd2 :
        HasDerivAt
          (fun y : ℝ ↦
            φ y * (-((z : ℂ) * I) * ψ y + deriv (paraxialSchwartz z u₀) (y + z ^ 2 / 2)))
          ((-((z : ℂ) * I) * φ x) *
            (-((z : ℂ) * I) * ψ x + deriv (paraxialSchwartz z u₀) (x + z ^ 2 / 2)) +
            φ x * (-((z : ℂ) * I) * deriv (paraxialSchwartz z u₀) (x + z ^ 2 / 2) +
              deriv (deriv (paraxialSchwartz z u₀)) (x + z ^ 2 / 2))) x :=
      ((hφ_d x).mul (((hψ_d x).const_mul (-((z : ℂ) * I))).add (hψ'_d x)))
    rw [hd2.deriv]
    calc (-((z : ℂ) * I) * φ x) *
          (-((z : ℂ) * I) * ψ x + deriv (paraxialSchwartz z u₀) (x + z ^ 2 / 2)) +
          φ x * (-((z : ℂ) * I) * deriv (paraxialSchwartz z u₀) (x + z ^ 2 / 2) +
            deriv (deriv (paraxialSchwartz z u₀)) (x + z ^ 2 / 2))
        = φ x * ((I * I) * (z : ℂ) ^ 2 * ψ x -
            2 * (z : ℂ) * I * deriv (paraxialSchwartz z u₀) (x + z ^ 2 / 2) +
            deriv (deriv (paraxialSchwartz z u₀)) (x + z ^ 2 / 2)) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  let G : ℝ → ℝ → ℂ := fun t ξ ↦
    (𝐞 (ξ * (x + t ^ 2 / 2)) : ℂ) * (paraxialPhase t ξ * 𝓕 u₀ ξ)
  have hG_eq (t : ℝ) : paraxialSchwartz t u₀ (x + t ^ 2 / 2) = ∫ ξ : ℝ, G t ξ := by
    have hinv_eq : (𝓕⁻ (𝓕 (paraxialSchwartz t u₀)) : 𝓢(ℝ, ℂ)) = paraxialSchwartz t u₀ :=
      FourierTransform.fourierInv_fourier_eq _
    have hinv := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g (x + t ^ 2 / 2)) hinv_eq
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hinv
    rw [← hinv]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [G]
    rw [Circle.smul_def, RCLike.inner_apply, conj_trivial, smul_eq_mul,
      fourier_paraxialSchwartz_apply, mul_comm (x + t ^ 2 / 2) ξ]
  let G' : ℝ → ℝ → ℂ := fun t ξ ↦
    (𝐞 (ξ * (x + t ^ 2 / 2)) : ℂ) *
      ((2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (t : ℂ) -
        2 * (Real.pi : ℂ) ^ 2 * I * (ξ : ℂ) ^ 2) * (paraxialPhase t ξ * 𝓕 u₀ ξ))
  let R₀ : ℝ := |z| + 1
  let bdG : ℝ → ℝ := fun ξ ↦
    2 * Real.pi * R₀ * (‖ξ‖ ^ 1 * ‖𝓕 u₀ ξ‖) + 2 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 u₀ ξ‖)
  have hbdG_int : Integrable bdG :=
    ((integrable_pow_mul_fourier_schwartz u₀ 1).const_mul _).add
      ((integrable_pow_mul_fourier_schwartz u₀ 2).const_mul _)
  have hG_int (t : ℝ) : Integrable (G t) := by
    refine ((integrable_pow_mul_fourier_schwartz u₀ 0).const_mul 1).mono'
      ((by fun_prop : Continuous (G t)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [G]
    rw [norm_mul, norm_mul, Circle.norm_coe, norm_paraxialPhase, one_mul, one_mul, one_mul,
      pow_zero, one_mul]
  have hG_param := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Metric.ball z 1) (F := G) (F' := G') (bound := bdG) (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun t ↦ (hG_int t).aestronglyMeasurable)
    (hG_int z)
    ((by fun_prop : Continuous (G' z)).aestronglyMeasurable)
    (Eventually.of_forall fun ξ t ht ↦ by
      have ht_le : |t| ≤ R₀ := by
        have hdz : |t - z| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        have h1 : |t| - |z| ≤ |t - z| := abs_sub_abs_le_abs_sub t z
        dsimp only [R₀]; linarith
      dsimp only [G', bdG]
      simp only [norm_mul, Circle.norm_coe, one_mul, norm_paraxialPhase, pow_one]
      have htri : ‖2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (t : ℂ) -
          2 * (Real.pi : ℂ) ^ 2 * I * (ξ : ℂ) ^ 2‖ ≤
          2 * Real.pi * R₀ * ‖ξ‖ + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
        calc ‖2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (t : ℂ) -
              2 * (Real.pi : ℂ) ^ 2 * I * (ξ : ℂ) ^ 2‖
            ≤ ‖2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (t : ℂ)‖ +
                ‖2 * (Real.pi : ℂ) ^ 2 * I * (ξ : ℂ) ^ 2‖ := norm_sub_le _ _
          _ = 2 * Real.pi * |ξ| * |t| + 2 * Real.pi ^ 2 * |ξ| ^ 2 := by
              simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
                Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
          _ ≤ 2 * Real.pi * |ξ| * R₀ + 2 * Real.pi ^ 2 * |ξ| ^ 2 := by gcongr
          _ = 2 * Real.pi * R₀ * ‖ξ‖ + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
              rw [Real.norm_eq_abs]; ring
      calc ‖2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (t : ℂ) -
            2 * (Real.pi : ℂ) ^ 2 * I * (ξ : ℂ) ^ 2‖ * ‖𝓕 u₀ ξ‖
          ≤ (2 * Real.pi * R₀ * ‖ξ‖ + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖𝓕 u₀ ξ‖ :=
            mul_le_mul_of_nonneg_right htri (norm_nonneg _)
        _ = 2 * Real.pi * R₀ * (‖ξ‖ * ‖𝓕 u₀ ξ‖) +
            2 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 u₀ ξ‖) := by ring)
    hbdG_int
    (Eventually.of_forall fun ξ t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (𝐞 (ξ * (x + s ^ 2 / 2)) : ℂ))
          ((2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (t : ℂ)) *
            (𝐞 (ξ * (x + t ^ 2 / 2)) : ℂ)) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (ξ * (x + s ^ 2 / 2)))
            (2 * Real.pi * ξ * t) t := by
          have hs2 := (((hasDerivAt_id t).pow 2).div_const 2).const_add x
          exact ((hs2.const_mul ξ).const_mul (2 * Real.pi) |>.congr_of_eventuallyEq
            (Eventually.of_forall fun s ↦ by dsimp only [id_eq]; rfl)).congr_deriv
            (by dsimp only [id_eq]; ring)
        refine ((hasDerivAt_cexp_ofReal ha).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
          ).congr_deriv ?_
        · rw [Real.fourierChar_apply]
        · rw [Real.fourierChar_apply]
          push_cast; ring
      have h2 : HasDerivAt (fun s : ℝ ↦
          Complex.exp (((-(2 * Real.pi ^ 2 * s * ξ ^ 2) : ℝ) : ℂ) * I))
          ((-2 * (Real.pi : ℂ) ^ 2 * I * (ξ : ℂ) ^ 2) *
            Complex.exp (((-(2 * Real.pi ^ 2 * t * ξ ^ 2) : ℝ) : ℂ) * I)) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ -(2 * Real.pi ^ 2 * s * ξ ^ 2))
            (-(2 * Real.pi ^ 2 * ξ ^ 2)) t := by
          refine (((hasDerivAt_id t).const_mul (-(2 * Real.pi ^ 2 * ξ ^ 2))).congr_of_eventuallyEq
            (Eventually.of_forall fun s ↦ ?_)).congr_deriv (mul_one _)
          dsimp only [id_eq]; ring
        exact (hasDerivAt_cexp_ofReal ha).congr_deriv (by push_cast; ring)
      refine ((h1.mul (h2.mul_const (𝓕 u₀ ξ))).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · dsimp only [G]; rw [paraxialPhase_apply]; rfl
      · dsimp only [G']; rw [paraxialPhase_apply]; ring)).2
  have hG_deriv_id :
      ∫ ξ : ℝ, G' z ξ =
        (z : ℂ) * deriv (paraxialSchwartz z u₀) (x + z ^ 2 / 2) +
          (I / 2) * deriv (deriv (paraxialSchwartz z u₀)) (x + z ^ 2 / 2) := by
    have hd1 : deriv (paraxialSchwartz z u₀) (x + z ^ 2 / 2) =
        ∫ ξ : ℝ, (𝐞 (ξ * (x + z ^ 2 / 2)) : ℂ) *
          (2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (paraxialPhase z ξ * 𝓕 u₀ ξ)) := by
      rw [← lineDerivOp_one_eq_deriv]
      have hinv_eq : (𝓕⁻ (𝓕 (∂_{(1 : ℝ)} (paraxialSchwartz z u₀))) : 𝓢(ℝ, ℂ)) =
          ∂_{(1 : ℝ)} (paraxialSchwartz z u₀) := FourierTransform.fourierInv_fourier_eq _
      have hinv := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g (x + z ^ 2 / 2)) hinv_eq
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hinv
      rw [← hinv]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      simp only [SchwartzMap.fourier_lineDerivOp_apply, RCLike.inner_apply, conj_trivial,
        Circle.smul_def, smul_eq_mul, fourier_paraxialSchwartz_apply,
        mul_comm (x + z ^ 2 / 2) ξ]
      push_cast; ring
    have hd2 := deriv_deriv_schwartz_eq_fourier (paraxialSchwartz z u₀) (x + z ^ 2 / 2)
    rw [hd1, hd2, ← integral_const_mul, ← integral_const_mul]
    have hi1 : Integrable (fun ξ : ℝ ↦ (z : ℂ) * ((𝐞 (ξ * (x + z ^ 2 / 2)) : ℂ) *
        (2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (paraxialPhase z ξ * 𝓕 u₀ ξ)))) := by
      refine ((integrable_pow_mul_fourier_schwartz u₀ 1).const_mul (|z| * (2 * Real.pi))).mono'
        ((by fun_prop : Continuous fun ξ : ℝ ↦ _).aestronglyMeasurable)
        (Eventually.of_forall fun ξ ↦ ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, one_mul,
        norm_paraxialPhase, mul_one, Complex.norm_ofNat, abs_of_pos Real.pi_pos, Complex.norm_I,
        pow_one]
      ring_nf; rfl
    have hi2 : Integrable (fun ξ : ℝ ↦ (I / 2) * ((𝐞 (ξ * (x + z ^ 2 / 2)) : ℂ) *
        (-(2 * Real.pi) ^ 2 * (ξ : ℂ) ^ 2 * 𝓕 (paraxialSchwartz z u₀) ξ))) := by
      refine ((integrable_pow_mul_fourier_schwartz u₀ 2).const_mul (2 * Real.pi ^ 2)).mono'
        ((by fun_prop : Continuous fun ξ : ℝ ↦ _).aestronglyMeasurable)
        (Eventually.of_forall fun ξ ↦ ?_)
      simp only [fourier_paraxialSchwartz_apply, norm_mul,
        show I / 2 = ((1 / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), Complex.norm_I, mul_one,
        Circle.norm_coe, one_mul, norm_paraxialPhase, norm_neg, norm_pow,
        Complex.norm_ofNat, abs_of_pos Real.pi_pos, Real.norm_eq_abs]
      ring_nf; rfl
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [G']
    rw [fourier_paraxialSchwartz_apply]
    ring
  have hG_deriv : HasDerivAt (fun t : ℝ ↦ paraxialSchwartz t u₀ (x + t ^ 2 / 2))
      ((z : ℂ) * deriv (paraxialSchwartz z u₀) (x + z ^ 2 / 2) +
        (I / 2) * deriv (deriv (paraxialSchwartz z u₀)) (x + z ^ 2 / 2)) z := by
    simp_rw [← hG_eq] at hG_param
    rwa [hG_deriv_id] at hG_param
  have hphase_t : HasDerivAt
      (fun t : ℝ ↦ Complex.exp (((-(t * x + t ^ 3 / 6) : ℝ) : ℂ) * I))
      (-(((x + z ^ 2 / 2 : ℝ) : ℂ) * I) * φ x) z := by
    have ha : HasDerivAt (fun t : ℝ ↦ -(t * x + t ^ 3 / 6)) (-(x + z ^ 2 / 2)) z := by
      have hp := ((hasDerivAt_id z).mul_const (-x)).sub ((hasDerivAt_pow 3 z).div_const 6)
      refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
      · simp only [Pi.sub_apply, id_eq]; ring
      · simp only [Nat.cast_ofNat]; ring
    exact (hasDerivAt_cexp_ofReal ha).congr_deriv (by dsimp only [φ]; push_cast; ring)
  have h_dt : deriv (fun t : ℝ ↦ linHamSchwartz t u₀ x) z =
      φ x * (-(((x + z ^ 2 / 2 : ℝ) : ℂ) * I) * ψ x +
        ((z : ℂ) * deriv (paraxialSchwartz z u₀) (x + z ^ 2 / 2) +
          (I / 2) * deriv (deriv (paraxialSchwartz z u₀)) (x + z ^ 2 / 2))) := by
    have hfun : (fun t : ℝ ↦ linHamSchwartz t u₀ x) =
        (fun t : ℝ ↦ Complex.exp (((-(t * x + t ^ 3 / 6) : ℝ) : ℂ) * I)) *
          fun t : ℝ ↦ paraxialSchwartz t u₀ (x + t ^ 2 / 2) :=
      funext fun t ↦ linHamSchwartz_apply_eq t u₀ x
    rw [hfun, (hphase_t.mul hG_deriv).deriv]
    dsimp only [ψ]; ring
  rw [h_dt, h_dxx, linHamSchwartz_apply_eq z u₀ x]
  dsimp only [φ, ψ]
  calc I * (Complex.exp (((-(z * x + z ^ 3 / 6) : ℝ) : ℂ) * I) *
        (-(((x + z ^ 2 / 2 : ℝ) : ℂ) * I) * paraxialSchwartz z u₀ (x + z ^ 2 / 2) +
          ((z : ℂ) * deriv (paraxialSchwartz z u₀) (x + z ^ 2 / 2) +
            (I / 2) * deriv (deriv (paraxialSchwartz z u₀)) (x + z ^ 2 / 2))))
      = Complex.exp (((-(z * x + z ^ 3 / 6) : ℝ) : ℂ) * I) *
          ((-(I * I)) * ((x + z ^ 2 / 2 : ℝ) : ℂ) * paraxialSchwartz z u₀ (x + z ^ 2 / 2) +
            (z : ℂ) * I * deriv (paraxialSchwartz z u₀) (x + z ^ 2 / 2) +
            ((I * I) / 2) * deriv (deriv (paraxialSchwartz z u₀)) (x + z ^ 2 / 2)) := by ring
    _ = Complex.exp (((-(z * x + z ^ 3 / 6) : ℝ) : ℂ) * I) *
          (((x + z ^ 2 / 2 : ℝ) : ℂ) * paraxialSchwartz z u₀ (x + z ^ 2 / 2) +
            (z : ℂ) * I * deriv (paraxialSchwartz z u₀) (x + z ^ 2 / 2) -
            (1 / 2 : ℂ) * deriv (deriv (paraxialSchwartz z u₀)) (x + z ^ 2 / 2)) := by
          rw [Complex.I_mul_I]; ring
    _ = -(1 / 2 : ℂ) * (Complex.exp (((-(z * x + z ^ 3 / 6) : ℝ) : ℂ) * I) *
          (-(z : ℂ) ^ 2 * paraxialSchwartz z u₀ (x + z ^ 2 / 2) -
            2 * (z : ℂ) * I * deriv (paraxialSchwartz z u₀) (x + z ^ 2 / 2) +
            deriv (deriv (paraxialSchwartz z u₀)) (x + z ^ 2 / 2))) +
          (x : ℂ) * (Complex.exp (((-(z * x + z ^ 3 / 6) : ℝ) : ℂ) * I) *
            paraxialSchwartz z u₀ (x + z ^ 2 / 2)) := by
          push_cast; ring

/-- **Case-1 disproof of literal Eq. (4)**: the cubic phase `exp(i z³ / 6)`
printed in Eq. (4) fails for every nonzero `f : L²(ℝ, ℂ)` at `z = 1`. -/
theorem literal_eq4_factorization_false (f : Lp ℂ 2 (volume : Measure ℝ)) (hf : f ≠ 0) :
    paraxialPropagator 1 f ≠
      Complex.exp (((1 ^ 3 / 6 : ℝ) : ℂ) * Complex.I) •
        modulateLp 1 (translateLp (1 ^ 2 / 2) (linHamPropagator 1 f)) := by
  intro h
  have hrep := paraxialPropagator_eq_factorization 1 f
  rw [hrep] at h
  let u : Lp ℂ 2 (volume : Measure ℝ) :=
    modulateLp 1 (translateLp (1 ^ 2 / 2) (linHamPropagator 1 f))
  have hu_norm : ‖u‖ = ‖f‖ := by
    have h1 : ‖paraxialPropagator 1 f‖ =
        ‖Complex.exp (((-(1 ^ 3 / 3) : ℝ) : ℂ) * Complex.I) • u‖ := congrArg norm hrep
    rw [norm_paraxialPropagator_apply, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul] at h1
    exact h1.symm
  have hu_ne : u ≠ 0 := fun hz ↦ hf (norm_eq_zero.mp (hu_norm.symm.trans (hz ▸ norm_zero)))
  have hdiff : (Complex.exp (((-(1 ^ 3 / 3) : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((1 ^ 3 / 6 : ℝ) : ℂ) * Complex.I)) • u = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact h
  rcases smul_eq_zero.mp hdiff with hcoef | huz
  · have heq : Complex.exp (((-(1 ^ 3 / 3) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((1 ^ 3 / 6 : ℝ) : ℂ) * Complex.I) := sub_eq_zero.mp hcoef
    have hmul : Complex.exp (((1 / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
      calc Complex.exp (((1 / 2 : ℝ) : ℂ) * Complex.I)
          = Complex.exp (((1 ^ 3 / 6 : ℝ) : ℂ) * Complex.I -
              (((-(1 ^ 3 / 3) : ℝ) : ℂ) * Complex.I)) := by congr 1; push_cast; ring
        _ = Complex.exp (((1 ^ 3 / 6 : ℝ) : ℂ) * Complex.I) /
              Complex.exp (((-(1 ^ 3 / 3) : ℝ) : ℂ) * Complex.I) := Complex.exp_sub _ _
        _ = 1 := by rw [heq, div_self (Complex.exp_ne_zero _)]
    have hre := congrArg Complex.re hmul
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hlt : Real.cos (1 / 2) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by norm_num, by linarith [Real.two_le_pi]⟩ (by norm_num)
    rw [Real.cos_zero] at hlt
    linarith
  · exact hu_ne huz

/-- Explicit non-zero Gaussian `L²` witness witnessing non-vacuity of
`literal_eq4_factorization_false`. -/
theorem exists_nonzero_lp_for_literal_eq4 :
    ∃ f : Lp ℂ 2 (volume : Measure ℝ), f ≠ 0 ∧
      paraxialPropagator 1 f ≠
        Complex.exp (((1 ^ 3 / 6 : ℝ) : ℂ) * Complex.I) •
          modulateLp 1 (translateLp (1 ^ 2 / 2) (linHamPropagator 1 f)) := by
  let g : ℝ → ℂ := fun x ↦ Complex.exp (-(x : ℂ) ^ 2)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg_int : Integrable (fun x : ℝ ↦ ‖g x‖ ^ 2) := by
    have h2 : (fun x : ℝ ↦ ‖g x‖ ^ 2) = fun x : ℝ ↦ Real.exp (-2 * x ^ 2) := by
      ext x
      dsimp only [g]
      rw [Complex.norm_exp, show (-((x : ℂ) ^ 2)).re = -x ^ 2 by
        rw [← Complex.ofReal_pow, Complex.neg_re, Complex.ofReal_re],
        sq, ← Real.exp_add, show -x ^ 2 + -x ^ 2 = -2 * x ^ 2 by ring]
    rw [h2]
    exact integrable_exp_neg_mul_sq two_pos
  have hg_mem : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable).mpr hg_int
  have hf_ne : hg_mem.toLp g ≠ 0 := by
    intro hz
    have hae : (hg_mem.toLp g : ℝ → ℂ) =ᵐ[volume] 0 := by rw [hz]; exact Lp.coeFn_zero _ _ _
    have hae2 : g =ᵐ[volume] 0 := (hg_mem.coeFn_toLp).symm.trans hae
    have hcont : g = (0 : ℝ → ℂ) :=
      (Continuous.ae_eq_iff_eq volume hg_cont continuous_zero).mp hae2
    have h0 := congrFun hcont 0
    simp [g] at h0
  exact ⟨hg_mem.toLp g, hf_ne, literal_eq4_factorization_false _ hf_ne⟩

end Papers.arxiv_2601_11416
