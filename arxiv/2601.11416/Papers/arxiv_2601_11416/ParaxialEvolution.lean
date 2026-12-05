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

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.PDE.Schrodinger.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.L2Multiplier

/-!
# Paraxial Free-Space Evolution, Translation, and Modulation

This module formalizes the paraxial free-space Schrödinger evolution and the elementary unitary
translation and spatial-modulation operators from Equations (1)–(3) of S. A. Ponomarenko and
M. Hajati, *Wigner picture of partially coherent accelerating beams*, `arXiv:2601.11416v1`.

## Main declarations

* `Papers.arxiv_2601_11416.paraxialPropagator`,
  `Papers.arxiv_2601_11416.paraxialSchwartz`,
  `Papers.arxiv_2601_11416.paraxialSchwartz_pde`: paraxial free-space evolution operator
  $\exp(-i z \hat{k}^2 / 2)$ on $L^2(\mathbb{R}, \mathbb{C})$ and $\mathcal{S}(\mathbb{R},
  \mathbb{C})$ solving $i\partial_z \Psi = -\tfrac{1}{2}\partial_x^2 \Psi$ (Eqs. 1–3).
* `Papers.arxiv_2601_11416.translateLp`,
  `Papers.arxiv_2601_11416.coeFn_fourier_translateLp`: spatial translation $(T_a f)(x) =
  f(x - a)$ on $L^2(\mathbb{R}, \mathbb{C})$ and its Fourier multiplier symbol.
* `Papers.arxiv_2601_11416.modulateLp`,
  `Papers.arxiv_2601_11416.modulateSchwartz`,
  `Papers.arxiv_2601_11416.fourier_modulateLp`: spatial phase modulation $(M_c f)(x) =
  e^{i c x} f(x)$ and its frequency-translation law on the Fourier side.

## Source correspondence

* `Wigner_picture_of_partially_coherent_accelerating_beams.tex`:
  - Eq. (1) (, line 59) – Eq. (3) (, line 67):
    `paraxialPropagator`, `paraxialSchwartz`, `hasDerivAt_paraxialSchwartz`,
    `paraxialSchwartz_pde`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Eqs. 4, 8, and 14).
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

/-! ### 1. Paraxial Free-Space Propagator (Equations 1–3) -/

/-- The paraxial free-space evolution operator `exp(-i z k̂² / 2)` on `L²(ℝ, ℂ)` (Eqs. 1–3),
realized as `TauCeti.schrodingerPropagator ℂ (z / 2)` with Fourier symbol
`ξ ↦ exp(-2π² i z ξ²)`. -/
def paraxialPropagator (z : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  TauCeti.schrodingerPropagator ℂ (z / 2)

theorem paraxialPropagator_def (z : ℝ) :
    paraxialPropagator z = TauCeti.schrodingerPropagator ℂ (z / 2) := by
  rfl

/-- At `z = 0`, the paraxial propagator is the identity on `L²(ℝ, ℂ)`. -/
@[simp]
theorem paraxialPropagator_zero :
    paraxialPropagator 0 = ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  simp [paraxialPropagator_def]

/-- Group law for the paraxial propagator: `U(z₁ + z₂) = U(z₁) ∘ U(z₂)`. -/
theorem paraxialPropagator_add (z₁ z₂ : ℝ) :
    paraxialPropagator (z₁ + z₂) = paraxialPropagator z₁ ∘L paraxialPropagator z₂ := by
  rw [paraxialPropagator_def, paraxialPropagator_def, paraxialPropagator_def,
    TauCeti.schrodingerPropagator_def, TauCeti.schrodingerPropagator_def,
    TauCeti.schrodingerPropagator_def, add_div, TauCeti.phasePropagator_add]

theorem paraxialPropagator_add_apply (z₁ z₂ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    paraxialPropagator (z₁ + z₂) f = paraxialPropagator z₁ (paraxialPropagator z₂ f) := by
  rw [paraxialPropagator_add, ContinuousLinearMap.comp_apply]

/-- Total beam power (`L²` norm) is conserved by paraxial free-space propagation. -/
@[simp]
theorem norm_paraxialPropagator_apply (z : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖paraxialPropagator z f‖ = ‖f‖ := by
  rw [paraxialPropagator_def, TauCeti.schrodingerPropagator_def, TauCeti.norm_phasePropagator_apply]

/-- The paraxial propagator preserves the `L²` inner product. -/
@[simp]
theorem inner_paraxialPropagator_apply (z : ℝ) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    inner ℂ (paraxialPropagator z f) (paraxialPropagator z g) = inner ℂ f g := by
  rw [paraxialPropagator_def, TauCeti.schrodingerPropagator_def,
    TauCeti.inner_phasePropagator_apply]

/-- Unimodular Fourier symbol `ξ ↦ exp(-2π² i z ξ²)` of the paraxial propagator. -/
def paraxialPhase (z ξ : ℝ) : ℂ :=
  Complex.exp (((-(2 * Real.pi ^ 2 * z * ξ ^ 2) : ℝ) : ℂ) * Complex.I)

theorem paraxialPhase_apply (z ξ : ℝ) :
    paraxialPhase z ξ = Complex.exp (((-(2 * Real.pi ^ 2 * z * ξ ^ 2) : ℝ) : ℂ) * Complex.I) := by
  rfl

@[simp]
theorem norm_paraxialPhase (z ξ : ℝ) : ‖paraxialPhase z ξ‖ = 1 := by
  rw [paraxialPhase_apply]
  exact Complex.norm_exp_ofReal_mul_I _

@[fun_prop]
theorem continuous_paraxialPhase (z : ℝ) : Continuous (paraxialPhase z) := by
  unfold paraxialPhase
  fun_prop

private lemma paraxialPhase_eq_phaseSymbol (z ξ : ℝ) :
    paraxialPhase z ξ = TauCeti.phaseSymbol TauCeti.laplacianSymbol (z / 2) ξ := by
  rw [paraxialPhase_apply, TauCeti.phaseSymbol_apply, TauCeti.laplacianSymbol_apply]
  congr 2
  rw [Real.norm_eq_abs, sq_abs]
  push_cast
  ring

private lemma hasTemperateGrowth_paraxialPhase (z : ℝ) :
    (paraxialPhase z).HasTemperateGrowth := by
  have hq : (fun ξ : ℝ ↦ -(2 * Real.pi ^ 2 * z * ξ ^ 2)).HasTemperateGrowth := by fun_prop
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hq

private lemma memLp_paraxialPhase (z : ℝ) : MemLp (paraxialPhase z) ⊤ volume :=
  memLp_top_of_bound (continuous_paraxialPhase z).aestronglyMeasurable 1
    (Eventually.of_forall fun ξ ↦ (norm_paraxialPhase z ξ).le)

/-- Action of the paraxial propagator on the Fourier transform of an `L²` function. -/
theorem coeFn_fourier_paraxialPropagator (z : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (paraxialPropagator z f) =ᵐ[volume] fun ξ ↦ paraxialPhase z ξ * 𝓕 f ξ := by
  rw [paraxialPropagator_def, TauCeti.schrodingerPropagator_def]
  filter_upwards [TauCeti.coeFn_fourier_phasePropagator TauCeti.laplacianSymbol (z / 2) f] with ξ hξ
  rw [hξ, smul_eq_mul, paraxialPhase_eq_phaseSymbol]

/-- The paraxial propagator `exp(-i z k̂² / 2)` acting continuously on Schwartz space `𝓢(ℝ, ℂ)`. -/
def paraxialSchwartz (z : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (paraxialPhase z)

theorem paraxialSchwartz_def (z : ℝ) :
    paraxialSchwartz z = SchwartzMap.fourierMultiplierCLM ℂ (paraxialPhase z) := by
  rfl

/-- Fourier transform of `paraxialSchwartz z u` is multiplication by `paraxialPhase z`. -/
theorem fourier_paraxialSchwartz_apply (z : ℝ) (u : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (paraxialSchwartz z u) ξ = paraxialPhase z ξ * 𝓕 u ξ := by
  rw [paraxialSchwartz_def, SchwartzMap.fourierMultiplierCLM_apply]
  have hinv : 𝓕 (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (paraxialPhase z) (𝓕 u))) =
      SchwartzMap.smulLeftCLM ℂ (paraxialPhase z) (𝓕 u) :=
    FourierTransform.fourier_fourierInv_eq _
  have hpt := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g ξ) hinv
  rw [hpt, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_paraxialPhase z), smul_eq_mul]

/-- The Schwartz-space paraxial propagator agrees with `paraxialPropagator z` in `L²(ℝ, ℂ)`. -/
theorem paraxialSchwartz_toLp (z : ℝ) (u : 𝓢(ℝ, ℂ)) :
    (paraxialSchwartz z u).toLp 2 = paraxialPropagator z (u.toLp 2) := by
  have heq : (memLp_paraxialPhase z).toLp (paraxialPhase z) =
      (TauCeti.memLp_phaseSymbol TauCeti.laplacianSymbol (z / 2)).toLp _ := by
    apply Lp.ext
    filter_upwards [(memLp_paraxialPhase z).coeFn_toLp,
      (TauCeti.memLp_phaseSymbol TauCeti.laplacianSymbol (z / 2)).coeFn_toLp] with ξ h₁ h₂
    rw [h₁, h₂, paraxialPhase_eq_phaseSymbol]
  rw [paraxialPropagator_def, TauCeti.schrodingerPropagator_def, TauCeti.phasePropagator_def,
    ← heq, paraxialSchwartz_def,
    SchwartzMap.toLp_fourierMultiplierCLM_eq (hasTemperateGrowth_paraxialPhase z)
      (memLp_paraxialPhase z) u]

@[simp]
theorem paraxialSchwartz_zero (u : 𝓢(ℝ, ℂ)) : paraxialSchwartz 0 u = u := by
  have h : paraxialSchwartz 0 u = 𝓕⁻ (𝓕 u) := by
    rw [paraxialSchwartz_def, SchwartzMap.fourierMultiplierCLM_apply]
    congr 1
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_paraxialPhase 0)]
    simp [paraxialPhase_apply]
  rw [h, FourierTransform.fourierInv_fourier_eq]

theorem paraxialSchwartz_add (z₁ z₂ : ℝ) (u : 𝓢(ℝ, ℂ)) :
    paraxialSchwartz (z₁ + z₂) u = paraxialSchwartz z₁ (paraxialSchwartz z₂ u) := by
  apply SchwartzMap.ext
  intro x
  have hF : (𝓕 (paraxialSchwartz (z₁ + z₂) u) : 𝓢(ℝ, ℂ)) =
      𝓕 (paraxialSchwartz z₁ (paraxialSchwartz z₂ u)) := by
    ext ξ
    rw [fourier_paraxialSchwartz_apply, fourier_paraxialSchwartz_apply,
      fourier_paraxialSchwartz_apply, paraxialPhase_apply, paraxialPhase_apply,
      paraxialPhase_apply, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h1 : (𝓕⁻ (𝓕 (paraxialSchwartz (z₁ + z₂) u)) : 𝓢(ℝ, ℂ)) = paraxialSchwartz (z₁ + z₂) u :=
    FourierTransform.fourierInv_fourier_eq _
  have h2 : (𝓕⁻ (𝓕 (paraxialSchwartz z₁ (paraxialSchwartz z₂ u))) : 𝓢(ℝ, ℂ)) =
      paraxialSchwartz z₁ (paraxialSchwartz z₂ u) :=
    FourierTransform.fourierInv_fourier_eq _
  exact congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g x) (h1.symm.trans (by rw [hF]; exact h2))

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

/-- **Paraxial Schrödinger PDE on Schwartz space** (Eq. 1): for any `u₀ : 𝓢(ℝ, ℂ)` and `x, z : ℝ`,
`∂_z Ψ(x, z) = (i / 2) ∂_x² Ψ(x, z)` where `Ψ(·, z) = paraxialSchwartz z u₀`. -/
theorem hasDerivAt_paraxialSchwartz (u₀ : 𝓢(ℝ, ℂ)) (x z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ paraxialSchwartz t u₀ x)
      ((Complex.I / 2) * deriv (deriv (paraxialSchwartz z u₀)) x) z := by
  let F : ℝ → ℝ → ℂ := fun t ξ ↦ (𝐞 (ξ * x) : ℂ) * (paraxialPhase t ξ * 𝓕 u₀ ξ)
  let F' : ℝ → ℝ → ℂ := fun t ξ ↦
    (𝐞 (ξ * x) : ℂ) * (-2 * (Real.pi : ℂ) ^ 2 * Complex.I * (ξ : ℂ) ^ 2 *
      (paraxialPhase t ξ * 𝓕 u₀ ξ))
  let bound : ℝ → ℝ := fun ξ ↦ 2 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 u₀ ξ‖)
  have h_eq (t : ℝ) : paraxialSchwartz t u₀ x = ∫ ξ : ℝ, F t ξ := by
    rw [paraxialSchwartz_def, SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [F]
    rw [Circle.smul_def, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_paraxialPhase t),
      RCLike.inner_apply, conj_trivial, SchwartzMap.fourier_coe, smul_eq_mul, smul_eq_mul,
      mul_comm x ξ]
  have hbd_int : Integrable bound := (integrable_pow_mul_fourier_schwartz u₀ 2).const_mul _
  have hF_int (t : ℝ) : Integrable (F t) := by
    refine ((integrable_pow_mul_fourier_schwartz u₀ 0).const_mul 1).mono'
      ((by dsimp only [F, paraxialPhase]; fun_prop : Continuous (F t)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [F]
    rw [norm_mul, norm_mul, Circle.norm_coe, norm_paraxialPhase, one_mul, one_mul, one_mul,
      pow_zero, one_mul]
  have hderiv_param := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Set.univ) (F := F) (F' := F') (bound := bound) Filter.univ_mem
    (Eventually.of_forall fun t ↦ (hF_int t).aestronglyMeasurable)
    (hF_int z)
    ((by dsimp only [F', paraxialPhase]; fun_prop : Continuous (F' z)).aestronglyMeasurable)
    (Eventually.of_forall fun ξ t _ ↦ by
      dsimp only [F', bound]
      simp only [norm_mul, Circle.norm_coe, one_mul, norm_paraxialPhase, norm_pow,
        norm_neg, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
      ring_nf; rfl)
    hbd_int
    (Eventually.of_forall fun ξ t _ ↦ by
      dsimp only [F, F', paraxialPhase]
      have harg : HasDerivAt (fun s : ℝ ↦ -(2 * Real.pi ^ 2 * s * ξ ^ 2))
          (-(2 * Real.pi ^ 2 * ξ ^ 2)) t := by
        refine (((hasDerivAt_id t).const_mul (-(2 * Real.pi ^ 2 * ξ ^ 2))).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ ?_)).congr_deriv (mul_one _)
        dsimp only [id_eq]; ring
      have hd := hasDerivAt_cexp_ofReal harg
      exact ((hd.mul_const (𝓕 u₀ ξ)).const_mul (𝐞 (ξ * x) : ℂ)).congr_deriv
        (by push_cast; ring))).2
  simp_rw [← h_eq] at hderiv_param
  refine hderiv_param.congr_deriv ?_
  rw [deriv_deriv_schwartz_eq_fourier (paraxialSchwartz z u₀) x, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [F']
  rw [fourier_paraxialSchwartz_apply, paraxialPhase_apply]
  push_cast
  ring

/-- Paraxial Schrödinger equation in physical form: `i ∂_z Ψ(x, z) = -(1 / 2) ∂_x² Ψ(x, z)`. -/
theorem paraxialSchwartz_pde (u₀ : 𝓢(ℝ, ℂ)) (x z : ℝ) :
    Complex.I * deriv (fun t : ℝ ↦ paraxialSchwartz t u₀ x) z =
      -(1 / 2 : ℂ) * deriv (deriv (paraxialSchwartz z u₀)) x := by
  rw [(hasDerivAt_paraxialSchwartz u₀ x z).deriv]
  calc Complex.I * ((Complex.I / 2) * deriv (deriv (paraxialSchwartz z u₀)) x)
      = (Complex.I * Complex.I / 2) * deriv (deriv (paraxialSchwartz z u₀)) x := by ring
    _ = -(1 / 2 : ℂ) * deriv (deriv (paraxialSchwartz z u₀)) x := by
        rw [Complex.I_mul_I]; ring

/-! ### 2. Spatial Translation and Phase Modulation Operators -/

/-- Spatial translation operator `(T_a f)(x) = f(x - a)` (`exp(-i k̂ a)`) on `L²(ℝ, ℂ)`. -/
def translateLp (a : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ x - a)
    (MeasureTheory.measurePreserving_sub_right volume a)).toContinuousLinearMap

theorem translateLp_def (a : ℝ) :
    translateLp a = (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ x - a)
      (MeasureTheory.measurePreserving_sub_right volume a)).toContinuousLinearMap := by
  rfl

theorem coeFn_translateLp (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    translateLp a f =ᵐ[volume] fun x ↦ f (x - a) :=
  Lp.coeFn_compMeasurePreserving f (MeasureTheory.measurePreserving_sub_right volume a)

@[simp]
theorem norm_translateLp_apply (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖translateLp a f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ x - a)
    (MeasureTheory.measurePreserving_sub_right volume a)).norm_map f

/-- Spatial translation `(x ↦ u(x - a))` on Schwartz space agrees with `translateLp a` in `L²`. -/
theorem compSubConstCLM_toLp (a : ℝ) (u : 𝓢(ℝ, ℂ)) :
    (SchwartzMap.compSubConstCLM (𝕜 := ℂ) a u).toLp 2 = translateLp a (u.toLp 2) := by
  apply Lp.ext
  have hu := (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ)
    a).quasiMeasurePreserving.ae_eq_comp (u.coeFn_toLp 2 volume)
  filter_upwards [(SchwartzMap.compSubConstCLM (𝕜 := ℂ) a u).coeFn_toLp 2 volume,
    coeFn_translateLp a (u.toLp 2), hu] with x hx₁ hx₂ hx₃
  rw [hx₁, hx₂, SchwartzMap.compSubConstCLM_apply]
  exact hx₃.symm

/-- Spatial phase modulation operator `(M_c f)(x) = exp(i c x) f(x)` on `L²(ℝ, ℂ)`. -/
def modulateLp (c : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  let m : ℝ → ℂ := fun x ↦ Complex.exp (((c * x : ℝ) : ℂ) * Complex.I)
  let hm : MemLp m ⊤ volume :=
    memLp_top_of_bound (by dsimp only [m]; fun_prop : Continuous m).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ (Complex.norm_exp_ofReal_mul_I (c * x)).le)
  (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ⊤ 2 2 (hm.toLp m)

private lemma hasTemperateGrowth_modulate (c : ℝ) :
    (fun x : ℝ ↦ Complex.exp (((c * x : ℝ) : ℂ) * Complex.I)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop : (fun x : ℝ ↦ c * x).HasTemperateGrowth)

/-- Spatial phase modulation `u ↦ exp(i c x) u` on Schwartz space `𝓢(ℝ, ℂ)`. -/
def modulateSchwartz (c : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ Complex.exp (((c * x : ℝ) : ℂ) * Complex.I))

@[simp]
theorem modulateSchwartz_apply (c : ℝ) (u : 𝓢(ℝ, ℂ)) (x : ℝ) :
    modulateSchwartz c u x = Complex.exp (((c * x : ℝ) : ℂ) * Complex.I) * u x := by
  rw [modulateSchwartz, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_modulate c),
    smul_eq_mul]

theorem coeFn_modulateLp (c : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    modulateLp c f =ᵐ[volume] fun x ↦ Complex.exp (((c * x : ℝ) : ℂ) * Complex.I) * f x := by
  let m : ℝ → ℂ := fun x ↦ Complex.exp (((c * x : ℝ) : ℂ) * Complex.I)
  have hc : Continuous m := by dsimp only [m]; fun_prop
  have hm : MemLp m ⊤ volume :=
    memLp_top_of_bound hc.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ (Complex.norm_exp_ofReal_mul_I (c * x)).le)
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder
    (r := 2) (hm.toLp m) f, hm.coeFn_toLp] with x h₁ h₂
  dsimp only [modulateLp]
  rw [ContinuousLinearMap.holderL_apply_apply, h₁, h₂]
  rfl

theorem modulateSchwartz_toLp (c : ℝ) (u : 𝓢(ℝ, ℂ)) :
    (modulateSchwartz c u).toLp 2 = modulateLp c (u.toLp 2) := by
  apply Lp.ext
  filter_upwards [(modulateSchwartz c u).coeFn_toLp 2 volume, coeFn_modulateLp c (u.toLp 2),
    u.coeFn_toLp 2 volume] with x h₁ h₂ h₃
  rw [h₁, h₂, modulateSchwartz_apply, h₃]

private theorem fourier_compSubConstCLM_apply (a : ℝ) (u : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (SchwartzMap.compSubConstCLM (𝕜 := ℂ) a u) ξ =
      Complex.exp (((-(2 * Real.pi * a * ξ) : ℝ) : ℂ) * Complex.I) * 𝓕 u ξ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← integral_const_mul]
  have h1 : (∫ x : ℝ, 𝐞 (-inner ℝ x ξ) • SchwartzMap.compSubConstCLM (𝕜 := ℂ) a u x) =
      ∫ y : ℝ, (𝐞 (-((y + a) * ξ)) : ℂ) * u y := by
    have hsh2 := integral_sub_right_eq_self
      (fun y : ℝ ↦ (𝐞 (-((y + a) * ξ)) : ℂ) * u y) a (μ := volume)
    rw [← hsh2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, SchwartzMap.compSubConstCLM_apply, RCLike.inner_apply,
      conj_trivial, mul_comm ξ x, sub_add_cancel]
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm ξ y,
    Real.fourierChar_apply, Real.fourierChar_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- On the Fourier side, `translateLp a` multiplies by `exp(-2π i a ξ)`. -/
theorem coeFn_fourier_translateLp (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (translateLp a f) =ᵐ[volume]
      fun ξ ↦ Complex.exp (((-(2 * Real.pi * a * ξ) : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ := by
  let m : ℝ → ℂ := fun ξ ↦ Complex.exp (((-(2 * Real.pi * a * ξ) : ℝ) : ℂ) * Complex.I)
  have hc : Continuous m := by dsimp only [m]; fun_prop
  have hm : MemLp m ⊤ volume :=
    memLp_top_of_bound hc.aestronglyMeasurable 1
      (Eventually.of_forall fun ξ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have heq : (𝓕 (translateLp a f) : Lp ℂ 2 (volume : Measure ℝ)) = hm.toLp m • 𝓕 f := by
    refine DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f ?_ fun u ↦ ?_
    · refine isClosed_eq ?_ ?_
      · exact (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℝ))).continuous.comp
          (translateLp a).continuous
      · exact (((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL
          volume ⊤ 2 2 (hm.toLp m)).continuous).comp
          (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℝ))).continuous
    · change 𝓕 (translateLp a (u.toLp 2)) =
        (hm.toLp m • 𝓕 (u.toLp 2) : Lp ℂ 2 (volume : Measure ℝ))
      rw [← compSubConstCLM_toLp a u, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
      apply Lp.ext
      filter_upwards [(𝓕 (SchwartzMap.compSubConstCLM (𝕜 := ℂ) a u)).coeFn_toLp 2 volume,
        Lp.coeFn_lpSMul (r := 2) (hm.toLp m) ((𝓕 u).toLp 2), hm.coeFn_toLp,
        (𝓕 u).coeFn_toLp 2 volume] with ξ h₁ h₂ h₃ h₄
      rw [h₁, h₂, Pi.smul_apply', h₃, h₄, smul_eq_mul, fourier_compSubConstCLM_apply]
  filter_upwards [heq ▸ Lp.coeFn_lpSMul (r := 2) (hm.toLp m) (𝓕 f), hm.coeFn_toLp] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply', h₂, smul_eq_mul]

private theorem fourier_modulateSchwartz_apply (c : ℝ) (u : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (modulateSchwartz c u) ξ = 𝓕 u (ξ - c / (2 * Real.pi)) := by
  have hmod : (modulateSchwartz c u : ℝ → ℂ) =
      fun y ↦ 𝐞 (inner ℝ y (c / (2 * Real.pi))) • u y := by
    ext y
    rw [modulateSchwartz_apply, RCLike.inner_apply, conj_trivial, Circle.smul_def, smul_eq_mul,
      Real.fourierChar_apply]
    congr 2
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  rw [SchwartzMap.fourier_coe, hmod, TauCeti.fourier_fourierChar_smul, SchwartzMap.fourier_coe]

/-- On the Fourier side, `modulateLp c` translates frequency by `c / (2π)`. -/
theorem fourier_modulateLp (c : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (modulateLp c f) = translateLp (c / (2 * Real.pi)) (𝓕 f) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f ?_ fun u ↦ ?_
  · exact isClosed_eq
      ((FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℝ))).continuous.comp
        (modulateLp c).continuous)
      ((translateLp (c / (2 * Real.pi))).continuous.comp
        (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℝ))).continuous)
  · change 𝓕 (modulateLp c (u.toLp 2)) = translateLp (c / (2 * Real.pi)) (𝓕 (u.toLp 2))
    rw [← modulateSchwartz_toLp c u, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq,
      ← compSubConstCLM_toLp (c / (2 * Real.pi)) (𝓕 u)]
    congr 1
    ext ξ
    rw [SchwartzMap.compSubConstCLM_apply, fourier_modulateSchwartz_apply]

end Papers.arxiv_2601_11416
