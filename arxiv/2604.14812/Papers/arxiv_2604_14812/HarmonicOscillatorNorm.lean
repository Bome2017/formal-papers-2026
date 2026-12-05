module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Carlos del Valle, Paul Bergold,
   Karolina Kropielnicka, "Time-Dependent Logarithmic Perturbation Theory for Quantum Dynamics:
   Formulation and Applications", arXiv:2604.14812 (v2), https://arxiv.org/abs/2604.14812, DOI:
   https://doi.org/10.1088/1751-8121/ae8c92. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_14812.HarmonicOscillator
public import Papers.arxiv_2604_14812.GaugeSemigroup
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Harmonic Oscillator Weighted `L²` Setting, Exact Normalization, and Dyson Taylor Expansion

This module complements `Papers.«arxiv-2604.14812».HarmonicOscillator` by formalizing three
structural analytic results for the driven one-dimensional harmonic oscillator from del Valle,
Bergold, and Kropielnicka (`arXiv:2604.14812v2`, `TDLPT-revised_v2.tex`):

* **Weighted `L²` necessity (Appendix A)**: for any driving profile `g` and time `t` with
  nonvanishing driving integral, the linear-growth first-order correction `hoPhi1 g · t` does not
  belong to unweighted `L²(ℝ)` (nor `L²(EuclideanSpace ℝ (Fin 1))`), whereas for every `g` and
  `t` it belongs to `L²(ℝ, ψ₀² dx)` with exact Gaussian second-moment norm
  `∫ x, ‖hoPhi1 g x t‖² ψ₀(x)² dx = ‖I(t)‖² / 2`. A concrete witness (`g ≡ 1`, `t = π / 2`) is
  proved unconditionally.
* **Exact `L²` normalization (Section 4.1)**: for every continuous driving profile `g` and all
  `lam, t : ℝ`, differentiating `2 Re(Φ₂(t)) + Im(I(t))²` in time shows it vanishes identically,
  yielding the coherent-state Gaussian density `‖hoExactWavefun g lam x t‖² = ψ₀(x - lam Im I(t))²`
  and hence `∫ x, ‖hoExactWavefun g lam x t‖² dx = 1`.
* **Taylor/Dyson expansion recovery (Section 4.1)**: expanding
  `hoExactWavefun g lam x t = exp(Φ₀ + λ Φ₁ + λ² Φ₂)` in powers of `λ` around `0` recovers the
  second-order Dyson expansion up to `O(|λ|³)`.

## Main declarations

* `Papers.«arxiv-2604.14812».hoPhi1_not_memLp`,
  `Papers.«arxiv-2604.14812».hoPhi1_oneD_not_memLp`: failure of `Φ₁` to lie in unweighted `L²`.
* `Papers.«arxiv-2604.14812».hoPhi1_memLp_weighted`,
  `Papers.«arxiv-2604.14812».hoPhi1_weighted_norm_sq_integral`: membership of `Φ₁` in
  `L²(ℝ, ψ₀² dx)` and explicit weighted norm squared.
* `Papers.«arxiv-2604.14812».hoPhi1_constOne_witness`: concrete unconditional separation witness
  at `g ≡ 1`, `t = π / 2`.
* `Papers.«arxiv-2604.14812».hoExactWavefun_norm_sq`,
  `Papers.«arxiv-2604.14812».hoExactWavefun_normalized`: exact shifted-Gaussian density and unit
  `L²(ℝ)` normalization of `hoExactWavefun`.
* `Papers.«arxiv-2604.14812».hoExactWavefun_taylor_isBigO`: `O(|λ|³)` Taylor/Dyson recovery.

## Source correspondence

* `TDLPT-revised_v2.tex` Section 4.1 (`Harmonic Oscillator in an External Electric Field`,
  lines 737–745).
* `TDLPT-revised_v2.tex` Appendix A (`Unitary Equivalence and Weighted L² Setting`,
  lines 1227–1236).
-/

public section

namespace Papers.arxiv_2604_14812

open MeasureTheory Filter Set Asymptotics
open scoped Interval Topology SchwartzMap

section AppendixAWeightedSetting

private noncomputable def hoDriveInt (g : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, (g s : ℂ) * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ))

private theorem hoDriveInt_def (g : ℝ → ℝ) (t : ℝ) :
    hoDriveInt g t =
      ∫ s in (0 : ℝ)..t, (g s : ℂ) * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ)) :=
  (rfl)

private theorem hoPhi1_eq_driveInt (g : ℝ → ℝ) (x t : ℝ) :
    hoPhi1 g x t = -Complex.I * (x : ℂ) * hoDriveInt g t :=
  hoPhi1_def g x t

private theorem norm_hoPhi1_eq (g : ℝ → ℝ) (x t : ℝ) :
    ‖hoPhi1 g x t‖ = ‖hoDriveInt g t‖ * |x| := by
  rw [hoPhi1_eq_driveInt, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_comm]

private theorem norm_hoPhi1_sq_eq (g : ℝ → ℝ) (x t : ℝ) :
    ‖hoPhi1 g x t‖ ^ 2 = ‖hoDriveInt g t‖ ^ 2 * x ^ 2 := by
  rw [norm_hoPhi1_eq, mul_pow, sq_abs]

private theorem continuous_hoPhi1_space (g : ℝ → ℝ) (t : ℝ) :
    Continuous (fun x : ℝ ↦ hoPhi1 g x t) := by
  have hfun : (fun x : ℝ ↦ hoPhi1 g x t) =
      fun x : ℝ ↦ (-Complex.I * hoDriveInt g t) * (x : ℂ) :=
    funext fun x ↦ by rw [hoPhi1_eq_driveInt]; ring
  rw [hfun]
  fun_prop

private theorem oneD_coord_measurePreserving :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private noncomputable def coord1DMeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private theorem coord1DMeasEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    coord1DMeasEquiv x = x 0 :=
  rfl

private theorem coord1DMeasEquiv_measurePreserving :
    MeasurePreserving coord1DMeasEquiv volume volume :=
  oneD_coord_measurePreserving

private theorem not_integrable_sq_real : ¬ Integrable (fun x : ℝ ↦ x ^ 2) (volume : Measure ℝ) := by
  intro hsq
  have hdom : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ici (1 : ℝ)) volume := by
    refine hsq.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [Set.mem_Ici] at hx
    rw [Real.norm_eq_abs, abs_of_nonneg zero_le_one]
    nlinarith
  rw [integrableOn_const_iff] at hdom
  rcases hdom with hzero | hfin
  · simp at hzero
  · exact hfin.ne Real.volume_Ici

/-- The ground-state probability density `ψ₀(x)²` is integrable on `ℝ`. -/
theorem hoPsi0_sq_integrable : Integrable (fun x : ℝ ↦ hoPsi0 x ^ 2) := by
  have hmem := (TauCeti.hermiteSchwartzMap 0).memLp 2 (volume : Measure ℝ)
  have hint := (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  refine hint.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [TauCeti.hermiteSchwartzMap_apply, hoPsi0_def]

/-- The weighted second-moment integrand `x² ψ₀(x)²` is integrable on `ℝ`. -/
theorem hoPsi0_second_moment_integrable : Integrable (fun x : ℝ ↦ x ^ 2 * hoPsi0 x ^ 2) := by
  have hmem := xHermite0Schwartz.memLp 2 (volume : Measure ℝ)
  have hint := (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  refine hint.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [xHermite0Schwartz_apply, mul_pow]

/-- Exact Gaussian second moment `∫ x, x² ψ₀(x)² dx = 1 / 2` for the 1D harmonic oscillator
ground state. -/
theorem hoPsi0_second_moment : ∫ x : ℝ, x ^ 2 * hoPsi0 x ^ 2 = 1 / 2 := by
  have hsch := TauCeti.mul_hermiteSchwartzMap 0
  have h12 : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  simp only [Nat.cast_zero, zero_div, Real.sqrt_zero, zero_smul, add_zero, zero_add] at hsch
  rw [h12] at hsch
  have hpt : ∀ x : ℝ, x ^ 2 * hoPsi0 x ^ 2 =
      (1 / 2 : ℝ) * (TauCeti.hermiteFunction 1 x * TauCeti.hermiteFunction 1 x) := by
    intro x
    have hx : x * hoPsi0 x = (1 / Real.sqrt 2) * TauCeti.hermiteFunction 1 x := by
      have hxe := congrArg (fun f : 𝓢(ℝ, ℝ) ↦ f x) hsch
      rw [← xHermite0Schwartz_def] at hxe
      simpa [xHermite0Schwartz_apply, TauCeti.hermiteSchwartzMap_apply, smul_eq_mul] using hxe
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    calc x ^ 2 * hoPsi0 x ^ 2
        = (x * hoPsi0 x) ^ 2 := (mul_pow _ _ _).symm
      _ = ((1 / Real.sqrt 2) * TauCeti.hermiteFunction 1 x) ^ 2 := by rw [hx]
      _ = (1 / Real.sqrt 2) ^ 2 * (TauCeti.hermiteFunction 1 x * TauCeti.hermiteFunction 1 x) := by
            ring
      _ = (1 / 2 : ℝ) * (TauCeti.hermiteFunction 1 x * TauCeti.hermiteFunction 1 x) := by rw [hsq2]
  simp_rw [hpt]
  rw [integral_const_mul]
  have horth := TauCeti.integral_hermiteFunction_mul_hermiteFunction 1 1
  simp only [↓reduceIte] at horth
  rw [horth, mul_one]

/-- Whenever the harmonic-oscillator driving integral is nonzero, the first-order correction
`x ↦ Φ₁(x, t)` grows linearly in `x` and therefore fails to lie in unweighted `L²(ℝ)`. -/
theorem hoPhi1_not_memLp (g : ℝ → ℝ) (t : ℝ)
    (hI : ∫ s in (0 : ℝ)..t,
      (g s : ℂ) * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ)) ≠ 0) :
    ¬ MemLp (fun x : ℝ ↦ hoPhi1 g x t) 2 volume := by
  intro hmem
  have hint := (memLp_two_iff_integrable_sq_norm
    (continuous_hoPhi1_space g t).aestronglyMeasurable).mp hmem
  have hnorm_pos : 0 < ‖hoDriveInt g t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hI)
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (volume : Measure ℝ) := by
    have hmul := hint.const_mul (‖hoDriveInt g t‖ ^ 2)⁻¹
    refine hmul.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [norm_hoPhi1_sq_eq, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
  exact not_integrable_sq_real hsq

/-- `EuclideanSpace ℝ (Fin 1)` analogue of `hoPhi1_not_memLp`: whenever the driving integral is
nonzero, `x ↦ Φ₁(x 0, t)` fails to lie in unweighted `L²(EuclideanSpace ℝ (Fin 1))`. -/
theorem hoPhi1_oneD_not_memLp (g : ℝ → ℝ) (t : ℝ)
    (hI : ∫ s in (0 : ℝ)..t,
      (g s : ℂ) * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ)) ≠ 0) :
    ¬ MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ hoPhi1 g (x 0) t) 2 volume := by
  intro hmem
  have hsymm : MeasurePreserving coord1DMeasEquiv.symm volume volume :=
    coord1DMeasEquiv_measurePreserving.symm coord1DMeasEquiv
  have h1d : MemLp (fun x : ℝ ↦ hoPhi1 g x t) 2 volume := by
    have hcomp := hmem.comp_measurePreserving hsymm
    have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ hoPhi1 g (y 0) t) ∘ coord1DMeasEquiv.symm =
        fun x : ℝ ↦ hoPhi1 g x t := by
      funext x
      change hoPhi1 g (coord1DMeasEquiv (coord1DMeasEquiv.symm x)) t = hoPhi1 g x t
      rw [MeasurableEquiv.apply_symm_apply]
    rwa [hfun] at hcomp
  exact hoPhi1_not_memLp g t hI h1d

/-- For every driving profile `g : ℝ → ℝ` and every time `t : ℝ`, `‖Φ₁(x, t)‖² ψ₀(x)²` is
integrable on `ℝ`. -/
theorem hoPhi1_sq_mul_hoPsi0_sq_integrable (g : ℝ → ℝ) (t : ℝ) :
    Integrable (fun x : ℝ ↦ ‖hoPhi1 g x t‖ ^ 2 * hoPsi0 x ^ 2) := by
  have hmul := hoPsi0_second_moment_integrable.const_mul (‖hoDriveInt g t‖ ^ 2)
  refine hmul.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_hoPhi1_sq_eq]
  ring

/-- Explicit weighted `L²(ℝ, ψ₀² dx)` squared norm of `Φ₁(·, t)`:
`∫ x, ‖Φ₁(x, t)‖² ψ₀(x)² dx = ‖∫₀ᵗ g(s) exp(-i(t - s)) ds‖² / 2`. -/
theorem hoPhi1_weighted_norm_sq_integral (g : ℝ → ℝ) (t : ℝ) :
    ∫ x : ℝ, ‖hoPhi1 g x t‖ ^ 2 * hoPsi0 x ^ 2 =
      ‖∫ s in (0 : ℝ)..t,
        (g s : ℂ) * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ))‖ ^ 2 / 2 := by
  have hfun : (fun x : ℝ ↦ ‖hoPhi1 g x t‖ ^ 2 * hoPsi0 x ^ 2) =
      fun x : ℝ ↦ ‖hoDriveInt g t‖ ^ 2 * (x ^ 2 * hoPsi0 x ^ 2) :=
    funext fun x ↦ by rw [norm_hoPhi1_sq_eq]; ring
  rw [hfun, integral_const_mul, hoPsi0_second_moment, hoDriveInt_def]
  ring

/-- For every driving profile `g : ℝ → ℝ` and every time `t : ℝ`, `x ↦ Φ₁(x 0, t)` belongs to the
ground-state weighted space `L²(ℝ, ψ₀² dx)`. -/
theorem hoPhi1_memLp_weighted (g : ℝ → ℝ) (t : ℝ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ hoPhi1 g (x 0) t) 2
      (weightedMeasure (fun y ↦ hoPsi0 (y 0)) Set.univ) := by
  have hcont_coord : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hcont_phi : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ hoPhi1 g (x 0) t) :=
    (continuous_hoPhi1_space g t).comp hcont_coord
  rw [memLp_two_iff_integrable_sq_norm hcont_phi.aestronglyMeasurable,
    weightedMeasure_def, Measure.restrict_univ]
  have hw_meas :
      Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (hoPsi0 (y 0) ^ 2)) :=
    ((continuous_hoPsi0.comp hcont_coord).pow 2).measurable.ennreal_ofReal
  have hw_lt : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
      ENNReal.ofReal (hoPsi0 (y 0) ^ 2) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff hw_meas hw_lt]
  have h1d := hoPhi1_sq_mul_hoPsi0_sq_integrable g t
  have hpull : Integrable
      ((fun x : ℝ ↦ ‖hoPhi1 g x t‖ ^ 2 * hoPsi0 x ^ 2) ∘ coord1DMeasEquiv)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    (coord1DMeasEquiv_measurePreserving.integrable_comp_emb
      coord1DMeasEquiv.measurableEmbedding).mpr h1d
  refine hpull.congr (Eventually.of_forall fun y ↦ ?_)
  simp only [Function.comp_apply, coord1DMeasEquiv_apply, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Concrete unconditional witness separating unweighted `L²` from weighted `L²(ℝ, ψ₀² dx)` for
constant driving `g ≡ 1` at `t = π / 2`. -/
theorem hoPhi1_constOne_witness :
    ¬ MemLp (fun x : ℝ ↦ hoPhi1 (fun _ ↦ 1) x (Real.pi / 2)) 2 volume ∧
    ¬ MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ hoPhi1 (fun _ ↦ 1) (x 0) (Real.pi / 2)) 2 volume ∧
    MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ hoPhi1 (fun _ ↦ 1) (x 0) (Real.pi / 2)) 2
      (weightedMeasure (fun y ↦ hoPsi0 (y 0)) Set.univ) := by
  have hne : ∫ s in (0 : ℝ)..(Real.pi / 2),
      ((1 : ℝ) : ℂ) * Complex.exp (-Complex.I * (((Real.pi / 2 - s : ℝ) : ℂ))) ≠ 0 := by
    have hsplit : ∫ s in (0 : ℝ)..(Real.pi / 2),
        ((1 : ℝ) : ℂ) * Complex.exp (-Complex.I * (((Real.pi / 2 - s : ℝ) : ℂ))) =
        Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) *
          ∫ s in (0 : ℝ)..(Real.pi / 2), Complex.exp (Complex.I * (s : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [Complex.ofReal_one, one_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hsplit, integral_exp_mul_complex Complex.I_ne_zero]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hexp_pos : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat]
      exact Complex.exp_pi_div_two_mul_I
    have hexp_neg : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
      rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by
        ring, Complex.exp_neg, hexp_pos, Complex.inv_I]
    rw [hexp_pos, hexp_neg]
    intro h0
    have hval : -Complex.I * ((Complex.I - 1) / Complex.I) = 1 - Complex.I := by
      field_simp [Complex.I_ne_zero]
      ring
    rw [hval] at h0
    have hre := congrArg Complex.re h0
    simp at hre
  exact ⟨hoPhi1_not_memLp (fun _ ↦ 1) (Real.pi / 2) hne,
    hoPhi1_oneD_not_memLp (fun _ ↦ 1) (Real.pi / 2) hne,
    hoPhi1_memLp_weighted (fun _ ↦ 1) (Real.pi / 2)⟩

end AppendixAWeightedSetting

section ExactNormalization

private theorem hoDriveInt_eq_exp_mul (g : ℝ → ℝ) (t : ℝ) :
    hoDriveInt g t =
      Complex.exp (-Complex.I * (t : ℂ)) *
        ∫ s in (0 : ℝ)..t, (g s : ℂ) * Complex.exp (Complex.I * (s : ℂ)) := by
  rw [hoDriveInt_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hexp : Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

private theorem hasDerivAt_hoDriveInt {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (hoDriveInt g) (-Complex.I * hoDriveInt g t + (g t : ℂ)) t := by
  let J : ℝ → ℂ := fun r ↦ ∫ s in (0 : ℝ)..r, (g s : ℂ) * Complex.exp (Complex.I * (s : ℂ))
  have hJ_cont : Continuous fun s : ℝ ↦ (g s : ℂ) * Complex.exp (Complex.I * (s : ℂ)) := by
    fun_prop
  have hJ : HasDerivAt J ((g t : ℂ) * Complex.exp (Complex.I * (t : ℂ))) t :=
    intervalIntegral.integral_hasDerivAt_right (hJ_cont.intervalIntegrable 0 t)
      (hJ_cont.stronglyMeasurableAtFilter _ _) hJ_cont.continuousAt
  have hE : HasDerivAt (fun r : ℝ ↦ Complex.exp (-Complex.I * (r : ℂ)))
      (-Complex.I * Complex.exp (-Complex.I * (t : ℂ))) t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -Complex.I * (r : ℂ)) (-Complex.I) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (-Complex.I)
    simpa [mul_comm] using h1.cexp
  have hprod := hE.mul hJ
  have hfun : (fun r : ℝ ↦ Complex.exp (-Complex.I * (r : ℂ))) * J = hoDriveInt g :=
    funext fun r ↦ (hoDriveInt_eq_exp_mul g r).symm
  rw [hfun] at hprod
  convert hprod using 1
  have hcancel : Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [hoDriveInt_eq_exp_mul g t]
  calc
    -Complex.I * (Complex.exp (-Complex.I * (t : ℂ)) * J t) + (g t : ℂ)
      = -Complex.I * Complex.exp (-Complex.I * (t : ℂ)) * J t +
          (g t : ℂ) *
            (Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (t : ℂ))) := by
        rw [hcancel, mul_one]; ring
    _ = -Complex.I * Complex.exp (-Complex.I * (t : ℂ)) * J t +
          Complex.exp (-Complex.I * (t : ℂ)) *
            ((g t : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
        ring

private theorem hasDerivAt_hoPhi2_local {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (hoPhi2 g) (-Complex.I * hoQ2 g t) t := by
  have hcont_drive : Continuous (hoDriveInt g) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_hoDriveInt hg r).continuousAt
  have hQcont : Continuous (hoQ2 g) := by
    have hfun : hoQ2 g = fun r ↦ (1 / 2 : ℂ) * hoDriveInt g r ^ 2 :=
      funext fun r ↦ hoQ2_def g r
    rw [hfun]
    exact continuous_const.mul (hcont_drive.pow 2)
  have hI : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, hoQ2 g s) (hoQ2 g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hQcont.intervalIntegrable 0 t)
      (hQcont.stronglyMeasurableAtFilter _ _) hQcont.continuousAt
  have hfun : hoPhi2 g = fun r ↦ -Complex.I * ∫ s in (0 : ℝ)..r, hoQ2 g s :=
    funext (hoPhi2_def g)
  rw [hfun]
  exact hI.const_mul (-Complex.I)

/-- Key normalization conservation identity: for any continuous driving profile `g : ℝ → ℝ` and
all `t : ℝ`, `2 Re(Φ₂(t)) + Im(∫₀ᵗ g(s) exp(-i(t - s)) ds)² = 0`. -/
theorem hoPhi2_re_eq_neg_half_im_sq (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
    2 * (hoPhi2 g t).re +
      (∫ s in (0 : ℝ)..t,
        (g s : ℂ) * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ))).im ^ 2 = 0 := by
  let F : ℝ → ℝ := fun r ↦ 2 * (hoPhi2 g r).re + (hoDriveInt g r).im ^ 2
  have hderiv : ∀ r : ℝ, HasDerivAt F 0 r := by
    intro r
    have hdPhi2 : HasDerivAt (fun s ↦ (hoPhi2 g s).re) ((-Complex.I * hoQ2 g r).re) r :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_hoPhi2_local hg r)
    have hdIm : HasDerivAt (fun s ↦ (hoDriveInt g s).im)
        ((-Complex.I * hoDriveInt g r + (g r : ℂ)).im) r :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_hoDriveInt hg r)
    have hF := (hdPhi2.const_mul 2).add (hdIm.pow 2)
    convert hF using 1
    have hre_phi2 : (-Complex.I * hoQ2 g r).re =
        (hoDriveInt g r).re * (hoDriveInt g r).im := by
      rw [hoQ2_def, ← hoDriveInt_def]
      simp [pow_two]
      ring
    have him_drive : (-Complex.I * hoDriveInt g r + (g r : ℂ)).im = -(hoDriveInt g r).re := by
      simp
    rw [hre_phi2, him_drive]
    ring
  have hconst : F t = F 0 :=
    is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
      (fun r ↦ (hderiv r).deriv) t 0
  have hF0 : F 0 = 0 := by
    simp [F, hoPhi2_zero, hoDriveInt_def]
  simpa only [F, hoDriveInt_def] using hconst.trans hF0

/-- Exact shifted-Gaussian probability density of the truncated TDLPT wave function:
`‖hoExactWavefun g lam x t‖² = ψ₀(x - lam * Im(∫₀ᵗ g(s) exp(-i(t - s)) ds))²`. -/
theorem hoExactWavefun_norm_sq (g : ℝ → ℝ) (hg : Continuous g) (lam x t : ℝ) :
    ‖hoExactWavefun g lam x t‖ ^ 2 =
      hoPsi0 (x - lam *
        (∫ s in (0 : ℝ)..t,
          (g s : ℂ) * Complex.exp (-Complex.I * ((t - s : ℝ) : ℂ))).im) ^ 2 := by
  let b : ℝ := (hoDriveInt g t).im
  have hkey : 2 * (hoPhi2 g t).re + b ^ 2 = 0 := hoPhi2_re_eq_neg_half_im_sq g hg t
  rw [hoExactWavefun_def, Complex.norm_exp, ← Real.exp_nat_mul, hoPsi0_eq_exp_neg_hoPhi0Fun,
    ← Real.exp_nat_mul]
  congr 1
  have hre : (hoPhi0 x t + (lam : ℂ) * hoPhi1 g x t + (lam : ℂ) ^ 2 * hoPhi2 g t).re =
      -hoPhi0Fun x + lam * x * b + lam ^ 2 * (hoPhi2 g t).re := by
    rw [hoPhi0_def, hoPhi1_eq_driveInt]
    simp [b, pow_two]
    ring
  rw [Nat.cast_ofNat, hre, hoPhi0Fun_def, hoPhi0Fun_def]
  change 2 * (-(x ^ 2 / 2 + Real.log Real.pi / 4) + lam * x * b + lam ^ 2 * (hoPhi2 g t).re) =
    2 * -((x - lam * b) ^ 2 / 2 + Real.log Real.pi / 4)
  nlinarith

/-- For every continuous driving profile `g : ℝ → ℝ` and all `lam, t : ℝ`, the probability density
`x ↦ ‖hoExactWavefun g lam x t‖²` is integrable on `ℝ`. -/
theorem hoExactWavefun_norm_sq_integrable (g : ℝ → ℝ) (hg : Continuous g) (lam t : ℝ) :
    Integrable (fun x : ℝ ↦ ‖hoExactWavefun g lam x t‖ ^ 2) := by
  let a : ℝ := lam * (hoDriveInt g t).im
  have hshift : Integrable (fun x : ℝ ↦ hoPsi0 (x - a) ^ 2) (volume : Measure ℝ) :=
    hoPsi0_sq_integrable.comp_sub_right a
  refine hshift.congr (Eventually.of_forall fun x ↦ ?_)
  exact (hoExactWavefun_norm_sq g hg lam x t).symm

/-- For every continuous driving profile `g : ℝ → ℝ` and all `lam, t : ℝ`, `x ↦ hoExactWavefun`
belongs to `L²(ℝ)`. -/
theorem hoExactWavefun_memLp (g : ℝ → ℝ) (hg : Continuous g) (lam t : ℝ) :
    MemLp (fun x : ℝ ↦ hoExactWavefun g lam x t) 2 volume := by
  have hcont : Continuous (fun x : ℝ ↦ hoExactWavefun g lam x t) := by
    have hfun : (fun x : ℝ ↦ hoExactWavefun g lam x t) =
        fun x : ℝ ↦ Complex.exp (hoPhi0 x t + (lam : ℂ) * hoPhi1 g x t +
          (lam : ℂ) ^ 2 * hoPhi2 g t) :=
      funext fun x ↦ hoExactWavefun_def g lam x t
    rw [hfun]
    have h0 : Continuous (fun x : ℝ ↦ hoPhi0 x t) := by
      have h0f : (fun x : ℝ ↦ hoPhi0 x t) =
          fun x : ℝ ↦ -(((x ^ 2 / 2 + Real.log Real.pi / 4 : ℝ) : ℂ)) -
            Complex.I * (1 / 2 : ℂ) * (t : ℂ) :=
        funext fun x ↦ by rw [hoPhi0_def, hoPhi0Fun_def]
      rw [h0f]
      fun_prop
    exact Complex.continuous_exp.comp
      ((h0.add (continuous_const.mul (continuous_hoPhi1_space g t))).add continuous_const)
  exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
    (hoExactWavefun_norm_sq_integrable g hg lam t)

/-- Exact `L²(ℝ)` normalization of the driven harmonic oscillator wave function:
`∫ x : ℝ, ‖hoExactWavefun g lam x t‖² dx = 1` for every continuous `g : ℝ → ℝ` and all
`lam, t : ℝ`. -/
theorem hoExactWavefun_normalized (g : ℝ → ℝ) (hg : Continuous g) (lam t : ℝ) :
    ∫ x : ℝ, ‖hoExactWavefun g lam x t‖ ^ 2 = 1 := by
  let a : ℝ := lam * (hoDriveInt g t).im
  have heq : (fun x : ℝ ↦ ‖hoExactWavefun g lam x t‖ ^ 2) =
      fun x : ℝ ↦ hoPsi0 (x - a) ^ 2 :=
    funext fun x ↦ hoExactWavefun_norm_sq g hg lam x t
  rw [heq, integral_sub_right_eq_self (fun x : ℝ ↦ hoPsi0 x ^ 2) a, hoPsi0_normalized]

end ExactNormalization

section TaylorDysonRecovery

/-- Factorization of `hoExactWavefun` separating the free ground-state time evolution
`ψ₀(x) exp(-i t / 2)` from the perturbation factor `exp(λ Φ₁ + λ² Φ₂)`. -/
theorem hoExactWavefun_eq_ground_mul_exp (g : ℝ → ℝ) (lam x t : ℝ) :
    hoExactWavefun g lam x t =
      (hoPsi0 x : ℂ) * Complex.exp (-Complex.I * (1 / 2 : ℂ) * (t : ℂ)) *
        Complex.exp ((lam : ℂ) * hoPhi1 g x t + (lam : ℂ) ^ 2 * hoPhi2 g t) := by
  rw [hoExactWavefun_def, add_assoc, Complex.exp_add, hoPhi0_def, sub_eq_add_neg, Complex.exp_add,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, hoPsi0_eq_exp_neg_hoPhi0Fun]
  ring_nf

private theorem cexp_quadratic_taylor_isBigO (A B : ℂ) :
    (fun lam : ℝ ↦
      Complex.exp ((lam : ℂ) * A + (lam : ℂ) ^ 2 * B) -
        (1 + (lam : ℂ) * A + (lam : ℂ) ^ 2 * (B + A ^ 2 / 2)))
      =O[𝓝 (0 : ℝ)] (fun lam : ℝ ↦ |lam| ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  let M : ℝ := ‖A‖ + ‖B‖
  let δ : ℝ := min 1 (1 / (M + 1))
  have hM_nn : 0 ≤ M := add_nonneg (norm_nonneg A) (norm_nonneg B)
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨M ^ 3 + ‖A * B‖ + ‖B ^ 2 / 2‖, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with lam hlam
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hlam
  have hlam_le_one : |lam| ≤ 1 := le_trans hlam.le (min_le_left _ _)
  have hlam_le_inv : |lam| ≤ 1 / (M + 1) := le_trans hlam.le (min_le_right _ _)
  let z : ℂ := (lam : ℂ) * A + (lam : ℂ) ^ 2 * B
  have hz_norm : ‖z‖ ≤ M * |lam| := by
    calc ‖z‖
        ≤ ‖(lam : ℂ) * A‖ + ‖(lam : ℂ) ^ 2 * B‖ := norm_add_le _ _
      _ = |lam| * ‖A‖ + |lam| ^ 2 * ‖B‖ := by
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |lam| * ‖A‖ + |lam| * ‖B‖ := by
            have hsq : |lam| ^ 2 ≤ |lam| := by nlinarith [abs_nonneg lam]
            gcongr
      _ = M * |lam| := by dsimp only [M]; ring
  have hz_le_one : ‖z‖ ≤ 1 := by
    have h1 : M * |lam| ≤ M / (M + 1) := by
      calc M * |lam| ≤ M * (1 / (M + 1)) := by gcongr
        _ = M / (M + 1) := by ring
    have h2 : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    exact le_trans hz_norm (le_trans h1 h2)
  have hexp := Complex.exp_bound hz_le_one (n := 3) (by decide)
  have hsum3 : ∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ) = 1 + z + z ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum3] at hexp
  have hconst_le : ((Nat.succ 3 : ℝ) * ((Nat.factorial 3 : ℝ) * (3 : ℕ))⁻¹) ≤ 1 := by
    norm_num [Nat.factorial]
  have hexp_le : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ M ^ 3 * |lam| ^ 3 := by
    calc ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖
        ≤ ‖z‖ ^ 3 * ((Nat.succ 3 : ℝ) * ((Nat.factorial 3 : ℝ) * (3 : ℕ))⁻¹) := hexp
      _ ≤ ‖z‖ ^ 3 * 1 := by gcongr
      _ = ‖z‖ ^ 3 := mul_one _
      _ ≤ (M * |lam|) ^ 3 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 3
      _ = M ^ 3 * |lam| ^ 3 := mul_pow M |lam| 3
  have halg : Complex.exp z - (1 + (lam : ℂ) * A + (lam : ℂ) ^ 2 * (B + A ^ 2 / 2)) =
      (Complex.exp z - (1 + z + z ^ 2 / 2)) +
        (lam : ℂ) ^ 3 * (A * B + (lam : ℂ) * (B ^ 2 / 2)) := by
    dsimp only [z]
    ring
  have hpoly_le : ‖(lam : ℂ) ^ 3 * (A * B + (lam : ℂ) * (B ^ 2 / 2))‖ ≤
      (‖A * B‖ + ‖B ^ 2 / 2‖) * |lam| ^ 3 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hinner : ‖A * B + (lam : ℂ) * (B ^ 2 / 2)‖ ≤ ‖A * B‖ + ‖B ^ 2 / 2‖ := by
      calc ‖A * B + (lam : ℂ) * (B ^ 2 / 2)‖
          ≤ ‖A * B‖ + ‖(lam : ℂ) * (B ^ 2 / 2)‖ := norm_add_le _ _
        _ = ‖A * B‖ + |lam| * ‖B ^ 2 / 2‖ := by
              rw [norm_mul (lam : ℂ), Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖A * B‖ + 1 * ‖B ^ 2 / 2‖ := by gcongr
        _ = ‖A * B‖ + ‖B ^ 2 / 2‖ := by rw [one_mul]
    calc |lam| ^ 3 * ‖A * B + (lam : ℂ) * (B ^ 2 / 2)‖
        ≤ |lam| ^ 3 * (‖A * B‖ + ‖B ^ 2 / 2‖) := by gcongr
      _ = (‖A * B‖ + ‖B ^ 2 / 2‖) * |lam| ^ 3 := mul_comm _ _
  rw [halg, Real.norm_of_nonneg (pow_nonneg (abs_nonneg lam) 3)]
  calc ‖(Complex.exp z - (1 + z + z ^ 2 / 2)) +
          (lam : ℂ) ^ 3 * (A * B + (lam : ℂ) * (B ^ 2 / 2))‖
      ≤ ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ +
          ‖(lam : ℂ) ^ 3 * (A * B + (lam : ℂ) * (B ^ 2 / 2))‖ := norm_add_le _ _
    _ ≤ M ^ 3 * |lam| ^ 3 + (‖A * B‖ + ‖B ^ 2 / 2‖) * |lam| ^ 3 := add_le_add hexp_le hpoly_le
    _ = (M ^ 3 + ‖A * B‖ + ‖B ^ 2 / 2‖) * |lam| ^ 3 := by ring

/-- Taylor/Dyson series recovery from the exact truncated TDLPT wave function: expanding
`hoExactWavefun g lam x t = exp(Φ₀ + λ Φ₁ + λ² Φ₂)` in powers of `λ` around `0` agrees with
`ψ₀(x) exp(-i t / 2) (1 + λ Φ₁ + λ² (Φ₂ + Φ₁² / 2))` up to `O(|λ|³)`. -/
theorem hoExactWavefun_taylor_isBigO (g : ℝ → ℝ) (x t : ℝ) :
    (fun lam : ℝ ↦
      hoExactWavefun g lam x t -
        (hoPsi0 x : ℂ) * Complex.exp (-Complex.I * (1 / 2 : ℂ) * (t : ℂ)) *
          (1 + (lam : ℂ) * hoPhi1 g x t +
            (lam : ℂ) ^ 2 * (hoPhi2 g t + hoPhi1 g x t ^ 2 / 2)))
      =O[𝓝 (0 : ℝ)] (fun lam : ℝ ↦ |lam| ^ 3) := by
  let c : ℂ := (hoPsi0 x : ℂ) * Complex.exp (-Complex.I * (1 / 2 : ℂ) * (t : ℂ))
  have hfun :
      (fun lam : ℝ ↦
        hoExactWavefun g lam x t -
          c * (1 + (lam : ℂ) * hoPhi1 g x t +
            (lam : ℂ) ^ 2 * (hoPhi2 g t + hoPhi1 g x t ^ 2 / 2))) =
      fun lam : ℝ ↦
        c * (Complex.exp ((lam : ℂ) * hoPhi1 g x t + (lam : ℂ) ^ 2 * hoPhi2 g t) -
          (1 + (lam : ℂ) * hoPhi1 g x t +
            (lam : ℂ) ^ 2 * (hoPhi2 g t + hoPhi1 g x t ^ 2 / 2))) := by
    funext lam
    rw [hoExactWavefun_eq_ground_mul_exp, mul_sub]
  rw [hfun]
  exact (cexp_quadratic_taylor_isBigO (hoPhi1 g x t) (hoPhi2 g t)).const_mul_left c

end TaylorDysonRecovery

end Papers.arxiv_2604_14812
