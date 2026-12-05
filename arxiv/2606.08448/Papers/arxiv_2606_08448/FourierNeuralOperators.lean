module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilin You, Zhenli Xu, Wei Cai, "Multiscale
   Fourier Neural Operator for Inverse Wave Scattering in Highly Oscillatory Media",
   arXiv:2606.08448, https://arxiv.org/abs/2606.08448v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Continuous Fourier Basis, Spectral Convolution, and FNO Architectures

This module formalizes the continuous periodic Fourier basis on $[0, 1]^d$, the truncated
spectral convolution operator and its global spatial integral kernel representation, and the
continuous Fourier Neural Operator (FNO) and Multiscale Fourier Neural Operator (MscaleFNO)
forward architectures from `arXiv:2606.08448` (Section 3.2), proved under standard Lean axioms.

## Main declarations

* **Continuous periodic Fourier basis and unit hypercube**:
  - `Papers.arxiv_2606_08448.fourierMode`, `Papers.arxiv_2606_08448.unitCube`,
    `Papers.arxiv_2606_08448.volume_unitCube`, `Papers.arxiv_2606_08448.volume_real_unitCube`.
  - `Papers.arxiv_2606_08448.cubeFourierCoeff`,
    `Papers.arxiv_2606_08448.cubeFourierCoeffComplex`,
    `Papers.arxiv_2606_08448.integral_fourierMode_mul_star` ($L^2([0, 1]^d)$ orthonormality).
* **Truncated mode box and global spectral convolution**:
  - `Papers.arxiv_2606_08448.lowFreqModes`, `Papers.arxiv_2606_08448.card_lowFreqModes`.
  - `Papers.arxiv_2606_08448.spectralConvComplex`, `Papers.arxiv_2606_08448.spectralConvOp`,
    `Papers.arxiv_2606_08448.spectralKernel`.
  - `Papers.arxiv_2606_08448.spectralConvComplex_eq_integral_spectralKernel` (spatial integral
    convolution identity on $[0, 1]^d$) and
    `Papers.arxiv_2606_08448.spectralConvComplex_eq_ofReal_spectralConvOp_of_conj_symm`
    (exact real-valuedness under Hermitian mode symmetry $R(-\kappa) = \overline{R(\kappa)}$).
* **Continuous FNO and MscaleFNO architectures**:
  - `Papers.arxiv_2606_08448.FourierLayer`, `Papers.arxiv_2606_08448.FNOArch`,
    `Papers.arxiv_2606_08448.twoChannelToComplex`, `Papers.arxiv_2606_08448.MscaleFNOArch`,
    `Papers.arxiv_2606_08448.MscaleFNOArch.eval_single_unit_scale`.

## Source correspondence

* Section 3.2 (`main.tex` lines 414–485):
  - Eqs. (16)–(19) (lines 424–443): `fourierMode`, `cubeFourierCoeff`, `lowFreqModes`,
    `spectralConvOp`, `spectralKernel`, `spectralConvComplex_eq_integral_spectralKernel`,
    `FourierLayer`, `FNOArch`.
  - Eq. (20) & two-channel complex recombination (lines 456–468): `twoChannelToComplex`,
    `helmholtzInput`, `scaledHelmholtzConcat`, `MscaleFNOArch`,
    `MscaleFNOArch.eval_single_unit_scale`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Matrix

namespace Papers.arxiv_2606_08448

/-! ### 1. Continuous Periodic Fourier Modes and Unit Hypercube Orthonormality -/

section FourierBasis

/-- The continuous $1$-periodic complex Fourier mode
$e_\kappa(x) = \exp(2\pi i \sum_{j=1}^d \kappa_j x_j)$ on $\mathbb{R}^d$. -/
noncomputable def fourierMode {d : ℕ} (κ : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (κ j : ℂ) * (x j : ℂ))

/-- Definitional expansion of `fourierMode`. -/
theorem fourierMode_def {d : ℕ} (κ : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierMode κ x =
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (κ j : ℂ) * (x j : ℂ)) :=
  rfl

/-- Alternative representation of `fourierMode` as $\exp((2\pi \sum_j \kappa_j x_j) i)$. -/
theorem fourierMode_eq_exp_ofReal_mul_I {d : ℕ} (κ : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fourierMode κ x =
      Complex.exp (((2 * Real.pi * ∑ j : Fin d, (κ j : ℝ) * x j : ℝ) : ℂ) * Complex.I) := by
  rw [fourierMode_def]
  congr 1
  push_cast
  ring

@[simp, grind =]
theorem fourierMode_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    fourierMode (0 : Fin d → ℤ) x = 1 := by
  simp [fourierMode_def]

@[simp, grind =]
theorem fourierMode_eval_zero {d : ℕ} (κ : Fin d → ℤ) :
    fourierMode κ (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [fourierMode_def]

/-- Wavevector addition corresponds to pointwise multiplication of Fourier modes. -/
theorem fourierMode_add {d : ℕ} (κ μ : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierMode (κ + μ) x = fourierMode κ x * fourierMode μ x := by
  rw [fourierMode_def, fourierMode_def, fourierMode_def, ← Complex.exp_add]
  congr 1
  have hsum : (∑ j : Fin d, (((κ + μ) j : ℤ) : ℂ) * (x j : ℂ)) =
      (∑ j : Fin d, (κ j : ℂ) * (x j : ℂ)) + ∑ j : Fin d, (μ j : ℂ) * (x j : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [add_mul]
  rw [hsum, mul_add]

/-- Reversing the integer wavevector conjugates the complex Fourier mode. -/
theorem fourierMode_neg_eq_conj {d : ℕ} (κ : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierMode (-κ) x = star (fourierMode κ x) := by
  rw [fourierMode_eq_exp_ofReal_mul_I, fourierMode_eq_exp_ofReal_mul_I,
    Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  push_cast
  ring

/-- Wavevector subtraction corresponds to multiplying by the conjugate mode. -/
theorem fourierMode_sub {d : ℕ} (κ μ : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierMode (κ - μ) x = fourierMode κ x * star (fourierMode μ x) := by
  rw [sub_eq_add_neg, fourierMode_add, fourierMode_neg_eq_conj]

/-- Spatial translation converts into multiplication of Fourier modes. -/
theorem fourierMode_spatial_add {d : ℕ} (κ : Fin d → ℤ) (x y : EuclideanSpace ℝ (Fin d)) :
    fourierMode κ (x + y) = fourierMode κ x * fourierMode κ y := by
  rw [fourierMode_def, fourierMode_def, fourierMode_def, ← Complex.exp_add]
  congr 1
  have hsum : (∑ j : Fin d, (κ j : ℂ) * (((x + y) j : ℝ) : ℂ)) =
      (∑ j : Fin d, (κ j : ℂ) * (x j : ℂ)) + ∑ j : Fin d, (κ j : ℂ) * (y j : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_add]
  rw [hsum, mul_add]

/-- Spatial negation conjugates the complex Fourier mode. -/
theorem fourierMode_spatial_neg {d : ℕ} (κ : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierMode κ (-x) = star (fourierMode κ x) := by
  rw [fourierMode_eq_exp_ofReal_mul_I, fourierMode_eq_exp_ofReal_mul_I,
    Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp only [PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib]
  push_cast
  ring

/-- Spatial difference factors as $e_\kappa(x - y) = e_\kappa(x)\,\overline{e_\kappa(y)}$. -/
theorem fourierMode_spatial_sub {d : ℕ} (κ : Fin d → ℤ) (x y : EuclideanSpace ℝ (Fin d)) :
    fourierMode κ (x - y) = fourierMode κ x * star (fourierMode κ y) := by
  rw [sub_eq_add_neg, fourierMode_spatial_add, fourierMode_spatial_neg]

/-- Every Fourier mode has unit complex modulus everywhere on $\mathbb{R}^d$. -/
@[simp]
theorem norm_fourierMode {d : ℕ} (κ : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fourierMode κ x‖ = 1 := by
  rw [fourierMode_eq_exp_ofReal_mul_I]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Tensor-product factorization of a $d$-dimensional Fourier mode into $1$-dimensional modes. -/
theorem fourierMode_eq_prod {d : ℕ} (κ : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierMode κ x =
      ∏ j : Fin d, Complex.exp (2 * Real.pi * Complex.I * (κ j : ℂ) * (x j : ℂ)) := by
  rw [fourierMode_def, ← Complex.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Every Fourier mode is smooth ($C^n$ for all $n \in \mathbb{N}_{\infty\omega}$, including
$\top$) as a map $\mathbb{R}^d \to \mathbb{C}$. -/
theorem contDiff_fourierMode {d : ℕ} {n : ℕ∞ω} (κ : Fin d → ℤ) :
    ContDiff ℝ n (fourierMode (d := d) κ) := by
  unfold fourierMode
  refine Complex.contDiff_exp.comp (contDiff_const.mul ?_)
  refine ContDiff.sum fun j _ ↦ contDiff_const.mul ?_
  exact Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

/-- Every Fourier mode is continuous on $\mathbb{R}^d$. -/
theorem continuous_fourierMode {d : ℕ} (κ : Fin d → ℤ) :
    Continuous (fourierMode (d := d) κ) :=
  (contDiff_fourierMode (n := 0) κ).continuous

/-- The $d$-dimensional unit hypercube $[0, 1]^d \subset \mathrm{EuclideanSpace}\,\mathbb{R}\,
(\mathrm{Fin}\,d)$. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional expansion of `unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1} :=
  rfl

@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- The unit hypercube $[0, 1]^d$ is closed. -/
theorem isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) := by
  have heq : unitCube d = ⋂ j : Fin d, (EuclideanSpace.proj j) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (EuclideanSpace.proj j).continuous

/-- The unit hypercube $[0, 1]^d$ is compact. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have hpre : unitCube d =
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹'
        Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp [Pi.le_def, forall_and]
  rw [hpre]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The unit hypercube $[0, 1]^d$ is Borel measurable. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  (isClosed_unitCube d).measurableSet

/-- The Lebesgue measure of the $d$-dimensional unit hypercube $[0, 1]^d$ equals $1$. -/
@[simp]
theorem volume_unitCube (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (unitCube d) = 1 := by
  let rect : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' rect = unitCube d := by
    ext x
    simp [rect, Pi.le_def, forall_and]
  have hm : MeasurableSet rect := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    hm.nullMeasurableSet]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) rect = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Icc]

/-- The real-valued Lebesgue volume of $[0, 1]^d$ equals $1$. -/
@[simp]
theorem volume_real_unitCube (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (unitCube d) = 1 := by
  simp [Measure.real]

private lemma setIntegral_unitCube_prod {d : ℕ} (g : Fin d → ℝ → ℂ) :
    ∫ x in unitCube d, (∏ j : Fin d, g j (x j)) =
      ∏ j : Fin d, ∫ u in Set.Icc (0 : ℝ) 1, g j u := by
  let S : Fin d → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1
  have hS : ∀ j : Fin d, MeasurableSet (S j) := fun _ ↦ measurableSet_Icc
  have hpre : unitCube d = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Set.univ.pi S := by
    ext x
    simp [S, Pi.le_def, forall_and]
  rw [hpre]
  refine ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
    |>.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun x : Fin d → ℝ ↦ ∏ j, g j (x j)) (Set.univ.pi S)).trans ?_
  rw [← integral_indicator (MeasurableSet.univ_pi hS),
    show (Set.univ.pi S).indicator (fun x : Fin d → ℝ ↦ ∏ j, g j (x j)) =
        fun x ↦ ∏ j, (S j).indicator (g j) (x j) by
      ext x
      by_cases hx : x ∈ Set.univ.pi S
      · rw [Set.indicator_of_mem hx]
        exact Finset.prod_congr rfl fun j _ ↦ (Set.indicator_of_mem (hx j trivial) _).symm
      · rw [Set.indicator_of_notMem hx]
        rcases not_forall.mp (by simpa [Set.mem_pi] using hx) with ⟨j₀, hj₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)).symm,
    integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun j _ ↦ integral_indicator (hS j)

private lemma integral_exp_two_pi_I_int_Icc (m : ℤ) :
    (∫ u in Set.Icc (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) =
      if m = 0 then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  split_ifs with hm
  · subst hm
    simp
  · let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
    have hc : c ≠ 0 := by
      refine mul_ne_zero (Int.cast_ne_zero.mpr hm) ?_
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have heq : (fun u : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))) =
        fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) := by
      ext u
      dsimp [c]
      ring_nf
    rw [heq, integral_exp_mul_complex hc]
    have hexp1 : Complex.exp c = 1 := Complex.exp_int_mul_two_pi_mul_I m
    simp [hexp1]

/-- Integral of a single periodic Fourier mode over $[0, 1]^d$: equal to $1$ for $\kappa = 0$ and
$0$ for all nonzero integer wavevectors $\kappa \in \mathbb{Z}^d$. -/
theorem integral_fourierMode_unitCube {d : ℕ} (κ : Fin d → ℤ) :
    (∫ x in unitCube d, fourierMode κ x) = if κ = 0 then 1 else 0 := by
  simp_rw [fourierMode_eq_prod]
  rw [setIntegral_unitCube_prod
    (fun j u ↦ Complex.exp (2 * Real.pi * Complex.I * (κ j : ℂ) * (u : ℂ)))]
  simp_rw [integral_exp_two_pi_I_int_Icc]
  by_cases hκ : κ = 0
  · subst hκ
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hκ h))]
    have hex : ∃ j : Fin d, κ j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hκ (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀)
      (ite_eq_right_iff.mpr (fun h ↦ False.elim (hj₀ h)))

/-- Exact $L^2([0, 1]^d)$ orthonormality of the continuous periodic Fourier modes:
$\int_{[0, 1]^d} e_\kappa(x)\,\overline{e_\mu(x)}\,dx = \delta_{\kappa, \mu}$. -/
theorem integral_fourierMode_mul_star {d : ℕ} (κ μ : Fin d → ℤ) :
    (∫ x in unitCube d, fourierMode κ x * star (fourierMode μ x)) =
      if κ = μ then 1 else 0 := by
  simp_rw [← fourierMode_sub]
  simp [integral_fourierMode_unitCube, sub_eq_zero]

/-- Channelwise Fourier coefficient
$\hat v_c(\kappa) = \int_{[0, 1]^d} v_c(x)\,\overline{e_\kappa(x)}\,dx$
of a real $C$-channel spatial field $v : \mathbb{R}^d \to \mathbb{R}^C$ on $[0, 1]^d$. -/
noncomputable def cubeFourierCoeff {d C : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ)) (κ : Fin d → ℤ) : Fin C → ℂ :=
  fun c ↦ ∫ x in unitCube d, (v x c : ℂ) * star (fourierMode κ x)

/-- Definitional expansion of `cubeFourierCoeff`. -/
theorem cubeFourierCoeff_def {d C : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ)) (κ : Fin d → ℤ) :
    cubeFourierCoeff v κ =
      fun c ↦ ∫ x in unitCube d, (v x c : ℂ) * star (fourierMode κ x) :=
  rfl

@[simp, grind =]
theorem cubeFourierCoeff_apply {d C : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ)) (κ : Fin d → ℤ) (c : Fin C) :
    cubeFourierCoeff v κ c = ∫ x in unitCube d, (v x c : ℂ) * star (fourierMode κ x) :=
  rfl

/-- Scalar complex Fourier coefficient
$\hat u(\kappa) = \int_{[0, 1]^d} u(x)\,\overline{e_\kappa(x)}\,dx$
of a complex spatial field $u : \mathbb{R}^d \to \mathbb{C}$ on $[0, 1]^d$. -/
noncomputable def cubeFourierCoeffComplex {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (κ : Fin d → ℤ) : ℂ :=
  ∫ x in unitCube d, u x * star (fourierMode κ x)

/-- Definitional expansion of `cubeFourierCoeffComplex`. -/
theorem cubeFourierCoeffComplex_def {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (κ : Fin d → ℤ) :
    cubeFourierCoeffComplex u κ = ∫ x in unitCube d, u x * star (fourierMode κ x) :=
  rfl

/-- Each channel of `cubeFourierCoeff` agrees with `cubeFourierCoeffComplex` applied to that real
channel viewed in $\mathbb{C}$. -/
theorem cubeFourierCoeff_eq_cubeFourierCoeffComplex {d C : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ)) (κ : Fin d → ℤ) (c : Fin C) :
    cubeFourierCoeff v κ c = cubeFourierCoeffComplex (fun x ↦ (v x c : ℂ)) κ :=
  rfl

/-- Conjugate symmetry $\hat v_c(-\kappa) = \overline{\hat v_c(\kappa)}$ of Fourier coefficients of
real-valued channel fields. -/
theorem cubeFourierCoeff_neg {d C : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ)) (κ : Fin d → ℤ) (c : Fin C) :
    cubeFourierCoeff v (-κ) c = star (cubeFourierCoeff v κ c) := by
  rw [cubeFourierCoeff_apply, cubeFourierCoeff_apply]
  have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦ (v x c : ℂ) * star (fourierMode (-κ) x)) =
      fun x ↦ star ((v x c : ℂ) * star (fourierMode κ x)) := by
    ext x
    rw [fourierMode_neg_eq_conj, star_star, star_mul', star_star, Complex.star_def,
      Complex.conj_ofReal]
  rw [hcongr]
  simpa only [Complex.star_def] using
    integral_conj (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCube d))
      (f := fun x ↦ (v x c : ℂ) * star (fourierMode κ x))

/-- The Fourier coefficient of a basis mode $e_\kappa$ at wavevector $\mu$ equals
$\delta_{\kappa, \mu}$. -/
@[simp]
theorem cubeFourierCoeffComplex_fourierMode {d : ℕ} (κ μ : Fin d → ℤ) :
    cubeFourierCoeffComplex (fourierMode κ) μ = if κ = μ then 1 else 0 :=
  integral_fourierMode_mul_star κ μ

end FourierBasis

/-! ### 2. Truncated Mode Box, Spectral Convolution & Global Integral Kernel -/

section SpectralConvolution

/-- The symmetric low-frequency integer mode box $\{-k_{\max}, \dots, k_{\max}\}^d \subset
\mathbb{Z}^d$ retained by a truncated Fourier layer. -/
def lowFreqModes (d kMax : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(kMax : ℤ)) (kMax : ℤ)

/-- Definitional expansion of `lowFreqModes`. -/
theorem lowFreqModes_def (d kMax : ℕ) :
    lowFreqModes d kMax =
      Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(kMax : ℤ)) (kMax : ℤ) :=
  rfl

/-- Membership in `lowFreqModes` characterized via `Finset.Icc`. -/
theorem mem_lowFreqModes_iff_mem_Icc {d kMax : ℕ} {κ : Fin d → ℤ} :
    κ ∈ lowFreqModes d kMax ↔ ∀ j : Fin d, κ j ∈ Finset.Icc (-(kMax : ℤ)) (kMax : ℤ) := by
  simp [lowFreqModes_def]

/-- Wavevector $\kappa$ belongs to `lowFreqModes d kMax` if and only if $|\kappa_j| \le k_{\max}$
along every coordinate axis $j$. -/
@[simp, grind =]
theorem mem_lowFreqModes_iff {d kMax : ℕ} {κ : Fin d → ℤ} :
    κ ∈ lowFreqModes d kMax ↔ ∀ j : Fin d, |κ j| ≤ (kMax : ℤ) := by
  simp [lowFreqModes_def, abs_le]

/-- `lowFreqModes` is symmetric under negation $\kappa \mapsto -\kappa$. -/
theorem neg_mem_lowFreqModes_iff {d kMax : ℕ} {κ : Fin d → ℤ} :
    -κ ∈ lowFreqModes d kMax ↔ κ ∈ lowFreqModes d kMax := by
  simp [mem_lowFreqModes_iff]

/-- The zero wavevector always lies in `lowFreqModes d kMax`. -/
theorem zero_mem_lowFreqModes (d kMax : ℕ) : (0 : Fin d → ℤ) ∈ lowFreqModes d kMax := by
  simp [mem_lowFreqModes_iff]

/-- Exact cardinality of the symmetric $d$-dimensional low-frequency mode box:
$|\{-k_{\max}, \dots, k_{\max}\}^d| = (2 k_{\max} + 1)^d$. -/
@[simp]
theorem card_lowFreqModes (d kMax : ℕ) :
    (lowFreqModes d kMax).card = (2 * kMax + 1) ^ d := by
  rw [lowFreqModes_def, Fintype.card_piFinset]
  have hIcc : (Finset.Icc (-(kMax : ℤ)) (kMax : ℤ)).card = 2 * kMax + 1 := by
    rw [Int.card_Icc]
    omega
  simp [hIcc]

/-- Unprojected complex truncated spectral convolution operator
$\sum_{|\kappa|_\infty \le k_{\max}} (R(\kappa)\,\hat v(\kappa))\,e_\kappa(x)$. -/
noncomputable def spectralConvComplex {d C : ℕ} (kMax : ℕ)
    (R : (Fin d → ℤ) → Matrix (Fin C) (Fin C) ℂ)
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : Fin C → ℂ :=
  fun c ↦ ∑ κ ∈ lowFreqModes d kMax, (R κ *ᵥ cubeFourierCoeff v κ) c * fourierMode κ x

/-- Definitional expansion of `spectralConvComplex`. -/
theorem spectralConvComplex_def {d C : ℕ} (kMax : ℕ)
    (R : (Fin d → ℤ) → Matrix (Fin C) (Fin C) ℂ)
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    spectralConvComplex kMax R v x =
      fun c ↦ ∑ κ ∈ lowFreqModes d kMax, (R κ *ᵥ cubeFourierCoeff v κ) c * fourierMode κ x :=
  rfl

@[simp, grind =]
theorem spectralConvComplex_apply {d C : ℕ} (kMax : ℕ)
    (R : (Fin d → ℤ) → Matrix (Fin C) (Fin C) ℂ)
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (c : Fin C) :
    spectralConvComplex kMax R v x c =
      ∑ κ ∈ lowFreqModes d kMax, (R κ *ᵥ cubeFourierCoeff v κ) c * fourierMode κ x :=
  rfl

/-- Real-valued truncated spectral convolution operator
$\mathrm{Re}\,\mathcal{F}^{-1}(R \cdot \mathcal{F}(v))(x)$ used in a real-channel Fourier layer. -/
noncomputable def spectralConvOp {d C : ℕ} (kMax : ℕ)
    (R : (Fin d → ℤ) → Matrix (Fin C) (Fin C) ℂ)
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : Fin C → ℝ :=
  fun c ↦ (∑ κ ∈ lowFreqModes d kMax, (R κ *ᵥ cubeFourierCoeff v κ) c * fourierMode κ x).re

/-- Definitional expansion of `spectralConvOp`. -/
theorem spectralConvOp_def {d C : ℕ} (kMax : ℕ)
    (R : (Fin d → ℤ) → Matrix (Fin C) (Fin C) ℂ)
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    spectralConvOp kMax R v x =
      fun c ↦ (∑ κ ∈ lowFreqModes d kMax, (R κ *ᵥ cubeFourierCoeff v κ) c * fourierMode κ x).re :=
  rfl

@[simp, grind =]
theorem spectralConvOp_apply {d C : ℕ} (kMax : ℕ)
    (R : (Fin d → ℤ) → Matrix (Fin C) (Fin C) ℂ)
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (c : Fin C) :
    spectralConvOp kMax R v x c = (spectralConvComplex kMax R v x c).re :=
  rfl

@[simp]
theorem spectralConvComplex_zero_weight {d C : ℕ} (kMax : ℕ)
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    spectralConvComplex kMax (0 : (Fin d → ℤ) → Matrix (Fin C) (Fin C) ℂ) v x = 0 := by
  ext c
  simp

@[simp]
theorem spectralConvOp_zero_weight {d C : ℕ} (kMax : ℕ)
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    spectralConvOp kMax (0 : (Fin d → ℤ) → Matrix (Fin C) (Fin C) ℂ) v x = 0 := by
  ext c
  simp

/-- Matrix-valued trigonometric convolution kernel
$K_R(z) = \sum_{|\kappa|_\infty \le k_{\max}} e_\kappa(z)\,R(\kappa)$ associated with spectral
weight tensor $R$. -/
noncomputable def spectralKernel {d C : ℕ} (kMax : ℕ)
    (R : (Fin d → ℤ) → Matrix (Fin C) (Fin C) ℂ)
    (z : EuclideanSpace ℝ (Fin d)) : Matrix (Fin C) (Fin C) ℂ :=
  ∑ κ ∈ lowFreqModes d kMax, fourierMode κ z • R κ

/-- Definitional expansion of `spectralKernel`. -/
theorem spectralKernel_def {d C : ℕ} (kMax : ℕ)
    (R : (Fin d → ℤ) → Matrix (Fin C) (Fin C) ℂ)
    (z : EuclideanSpace ℝ (Fin d)) :
    spectralKernel kMax R z = ∑ κ ∈ lowFreqModes d kMax, fourierMode κ z • R κ :=
  rfl

@[simp, grind =]
theorem spectralKernel_apply {d C : ℕ} (kMax : ℕ)
    (R : (Fin d → ℤ) → Matrix (Fin C) (Fin C) ℂ)
    (z : EuclideanSpace ℝ (Fin d)) (c c' : Fin C) :
    spectralKernel kMax R z c c' = ∑ κ ∈ lowFreqModes d kMax, fourierMode κ z * R κ c c' := by
  simp [spectralKernel_def, Matrix.sum_apply]

private lemma integrableOn_channel_mul_star_fourierMode {d C : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ)} (hv : IntegrableOn v (unitCube d))
    (κ : Fin d → ℤ) (c : Fin C) :
    IntegrableOn (fun y ↦ (v y c : ℂ) * star (fourierMode κ y)) (unitCube d) := by
  have hvc : IntegrableOn (fun y ↦ v y c) (unitCube d) :=
    (integrable_pi_iff.mp hv) c
  have hvc_complex : IntegrableOn (fun y ↦ (v y c : ℂ)) (unitCube d) :=
    Complex.ofRealCLM.integrable_comp hvc
  have hmode_cont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ star (fourierMode κ y)) :=
    continuous_star.comp (continuous_fourierMode κ)
  have hmul : IntegrableOn (fun y ↦ star (fourierMode κ y) * (v y c : ℂ)) (unitCube d) := by
    refine hvc_complex.bdd_mul hmode_cont.aestronglyMeasurable (c := 1) ?_
    filter_upwards with y
    simp
  simpa only [mul_comm] using hmul

/-- Global spatial integral convolution theorem: for every integrable $C$-channel field $v$ on
$[0, 1]^d$, the spectral mode-multiplication operator $\mathcal{F}^{-1}(R \cdot \mathcal{F}(v))(x)$
equals the global spatial integral convolution $\int_{[0, 1]^d} K_R(x - y)\,v(y)\,dy$. -/
theorem spectralConvComplex_eq_integral_spectralKernel {d C : ℕ} (kMax : ℕ)
    (R : (Fin d → ℤ) → Matrix (Fin C) (Fin C) ℂ)
    {v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ)} (hv : IntegrableOn v (unitCube d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spectralConvComplex kMax R v x =
      ∫ y in unitCube d, spectralKernel kMax R (x - y) *ᵥ fun c ↦ (v y c : ℂ) := by
  have hint_coord : ∀ c : Fin C,
      IntegrableOn
        (fun y ↦ (spectralKernel kMax R (x - y) *ᵥ fun c' ↦ (v y c' : ℂ)) c)
        (unitCube d) := by
    intro c
    have hexpand : (fun y ↦ (spectralKernel kMax R (x - y) *ᵥ fun c' ↦ (v y c' : ℂ)) c) =
        fun y ↦ ∑ κ ∈ lowFreqModes d kMax, ∑ c' : Fin C,
          (R κ c c' * fourierMode κ x) * ((v y c' : ℂ) * star (fourierMode κ y)) := by
      ext y
      simp only [Matrix.mulVec, dotProduct, spectralKernel_apply, fourierMode_spatial_sub,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
      ring
    rw [hexpand]
    exact integrable_finsetSum _ fun κ _ ↦ integrable_finsetSum _ fun c' _ ↦
      (integrableOn_channel_mul_star_fourierMode hv κ c').const_mul _
  ext c
  rw [eval_integral hint_coord]
  have hexpand : (fun y ↦ (spectralKernel kMax R (x - y) *ᵥ fun c' ↦ (v y c' : ℂ)) c) =
      fun y ↦ ∑ κ ∈ lowFreqModes d kMax, ∑ c' : Fin C,
        (R κ c c' * fourierMode κ x) * ((v y c' : ℂ) * star (fourierMode κ y)) := by
    ext y
    simp only [Matrix.mulVec, dotProduct, spectralKernel_apply, fourierMode_spatial_sub,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
    ring
  rw [hexpand, integral_finsetSum _ fun κ _ ↦ integrable_finsetSum _ fun c' _ ↦
    (integrableOn_channel_mul_star_fourierMode hv κ c').const_mul _]
  rw [spectralConvComplex_apply]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [integral_finsetSum _ fun c' _ ↦
    (integrableOn_channel_mul_star_fourierMode hv κ c').const_mul _]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [integral_const_mul, cubeFourierCoeff_apply]
  ring

/-- Real-part corollary of the global spatial convolution theorem for `spectralConvOp`. -/
theorem spectralConvOp_eq_re_integral_spectralKernel {d C : ℕ} (kMax : ℕ)
    (R : (Fin d → ℤ) → Matrix (Fin C) (Fin C) ℂ)
    {v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ)} (hv : IntegrableOn v (unitCube d))
    (x : EuclideanSpace ℝ (Fin d)) (c : Fin C) :
    spectralConvOp kMax R v x c =
      ((∫ y in unitCube d, spectralKernel kMax R (x - y) *ᵥ fun c' ↦ (v y c' : ℂ)) c).re := by
  rw [spectralConvOp_apply, spectralConvComplex_eq_integral_spectralKernel kMax R hv x]

/-- Under conjugate symmetry $R(-\kappa) = \overline{R(\kappa)}$ across the retained mode box,
the complex spectral convolution of any real-valued channel field has vanishing imaginary part. -/
theorem im_spectralConvComplex_eq_zero_of_conj_symm {d C : ℕ} (kMax : ℕ)
    {R : (Fin d → ℤ) → Matrix (Fin C) (Fin C) ℂ}
    (hR : ∀ κ ∈ lowFreqModes d kMax, R (-κ) = (R κ).map star)
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (c : Fin C) :
    (spectralConvComplex kMax R v x c).im = 0 := by
  suffices hconj : star (spectralConvComplex kMax R v x c) = spectralConvComplex kMax R v x c by
    exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)
  rw [spectralConvComplex_apply, star_sum]
  have hterm : ∀ κ ∈ lowFreqModes d kMax,
      star ((R κ *ᵥ cubeFourierCoeff v κ) c * fourierMode κ x) =
        (R (-κ) *ᵥ cubeFourierCoeff v (-κ)) c * fourierMode (-κ) x := by
    intro κ hκ
    rw [hR κ hκ, fourierMode_neg_eq_conj]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, star_mul', star_sum,
      cubeFourierCoeff_neg]
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_nbij (fun κ ↦ -κ) (fun _ hκ ↦ neg_mem_lowFreqModes_iff.mpr hκ) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro κ₁ _ κ₂ _ hneg
    exact neg_inj.mp hneg
  · intro μ hμ
    exact ⟨-μ, neg_mem_lowFreqModes_iff.mpr hμ, neg_neg μ⟩

/-- Under conjugate symmetry $R(-\kappa) = \overline{R(\kappa)}$, the unprojected complex spectral
convolution coincides identically with the real-valued operator `spectralConvOp`. -/
theorem spectralConvComplex_eq_ofReal_spectralConvOp_of_conj_symm {d C : ℕ} (kMax : ℕ)
    {R : (Fin d → ℤ) → Matrix (Fin C) (Fin C) ℂ}
    (hR : ∀ κ ∈ lowFreqModes d kMax, R (-κ) = (R κ).map star)
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (c : Fin C) :
    spectralConvComplex kMax R v x c = (spectralConvOp kMax R v x c : ℂ) := by
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    exact im_spectralConvComplex_eq_zero_of_conj_symm kMax hR v x c

end SpectralConvolution

/-! ### 3. FNO & MscaleFNO Architectures and Complex Two-Channel Output -/

section Architectures

/-- A single continuous Fourier layer on $\mathbb{R}^d$ with $C$ feature channels, combining a
pointwise spatial affine transformation $(W_t, b_t)$ with a truncated spectral convolution of mode
cutoff $k_{\max}$ and a pointwise nonlinearity $\sigma$. -/
@[ext]
structure FourierLayer (d C : ℕ) where
  /-- Symmetric Fourier mode cutoff $k_{\max}$ along each coordinate axis. -/
  kMax : ℕ
  /-- Pointwise spatial linear channel-mixing weight $W_t \in \mathbb{R}^{C \times C}$. -/
  localWeight : Matrix (Fin C) (Fin C) ℝ
  /-- Pointwise spatial channel bias $b_t \in \mathbb{R}^C$. -/
  localBias : Fin C → ℝ
  /-- Complex mode-dependent channel weight tensor $R_t(\kappa) \in \mathbb{C}^{C \times C}$. -/
  spectralWeight : (Fin d → ℤ) → Matrix (Fin C) (Fin C) ℂ
  /-- Pointwise scalar activation function $\sigma : \mathbb{R} \to \mathbb{R}$. -/
  act : ℝ → ℝ

/-- Evaluation of a `FourierLayer` on a $C$-channel feature field $v : \mathbb{R}^d \to
\mathbb{R}^C$. -/
noncomputable def FourierLayer.eval {d C : ℕ} (L : FourierLayer d C)
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : Fin C → ℝ :=
  fun c ↦ L.act ((L.localWeight *ᵥ v x) c + L.localBias c +
    spectralConvOp L.kMax L.spectralWeight v x c)

/-- Definitional expansion of `FourierLayer.eval`. -/
theorem FourierLayer.eval_def {d C : ℕ} (L : FourierLayer d C)
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    L.eval v x =
      fun c ↦ L.act ((L.localWeight *ᵥ v x) c + L.localBias c +
        spectralConvOp L.kMax L.spectralWeight v x c) :=
  rfl

@[simp, grind =]
theorem FourierLayer.eval_apply {d C : ℕ} (L : FourierLayer d C)
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (c : Fin C) :
    L.eval v x c = L.act ((L.localWeight *ᵥ v x) c + L.localBias c +
      spectralConvOp L.kMax L.spectralWeight v x c) :=
  rfl

/-- Concatenation of a $d_{\mathrm{in}}$-channel input field $a(x)$ with the spatial coordinate
vector $x \in \mathbb{R}^d$ into a $(d_{\mathrm{in}} + d)$-channel positional representation
$[a(x), x]$. -/
def concatCoord {d dIn : ℕ} (a : EuclideanSpace ℝ (Fin d) → (Fin dIn → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : Fin (dIn + d) → ℝ :=
  Fin.append (a x) (fun j : Fin d ↦ x j)

/-- Definitional expansion of `concatCoord`. -/
theorem concatCoord_def {d dIn : ℕ} (a : EuclideanSpace ℝ (Fin d) → (Fin dIn → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    concatCoord a x = Fin.append (a x) (fun j : Fin d ↦ x j) :=
  rfl

@[simp, grind =]
theorem concatCoord_castAdd {d dIn : ℕ} (a : EuclideanSpace ℝ (Fin d) → (Fin dIn → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin dIn) :
    concatCoord a x (Fin.castAdd d i) = a x i := by
  simp [concatCoord_def]

@[simp, grind =]
theorem concatCoord_natAdd {d dIn : ℕ} (a : EuclideanSpace ℝ (Fin d) → (Fin dIn → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    concatCoord a x (Fin.natAdd dIn j) = x j := by
  simp [concatCoord_def]

/-- Complete Fourier Neural Operator architecture $G_\theta$ mapping a $d_{\mathrm{in}}$-channel
spatial function (concatenated with $d$ spatial coordinates) through a lifting layer $P$, a finite
list of Fourier layers, and a projection layer $Q$ to $d_{\mathrm{out}}$ output channels. -/
@[ext]
structure FNOArch (d dIn C dOut : ℕ) where
  /-- Pointwise lifting matrix $P \in \mathbb{R}^{C \times (d_{\mathrm{in}} + d)}$. -/
  liftWeight : Matrix (Fin C) (Fin (dIn + d)) ℝ
  /-- Pointwise lifting bias in $\mathbb{R}^C$. -/
  liftBias : Fin C → ℝ
  /-- Ordered sequence of hidden Fourier layers. -/
  layers : List (FourierLayer d C)
  /-- Pointwise output projection matrix $Q \in \mathbb{R}^{d_{\mathrm{out}} \times C}$. -/
  projWeight : Matrix (Fin dOut) (Fin C) ℝ
  /-- Pointwise output projection bias in $\mathbb{R}^{d_{\mathrm{out}}}$. -/
  projBias : Fin dOut → ℝ

/-- Pointwise lifting operator $v_0(x) = P(\mathrm{inp}(x))$ of an `FNOArch`. -/
def FNOArch.lift {d dIn C dOut : ℕ} (net : FNOArch d dIn C dOut)
    (inp : EuclideanSpace ℝ (Fin d) → (Fin (dIn + d) → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : Fin C → ℝ :=
  net.liftWeight *ᵥ inp x + net.liftBias

/-- Definitional expansion of `FNOArch.lift`. -/
theorem FNOArch.lift_def {d dIn C dOut : ℕ} (net : FNOArch d dIn C dOut)
    (inp : EuclideanSpace ℝ (Fin d) → (Fin (dIn + d) → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    net.lift inp x = net.liftWeight *ᵥ inp x + net.liftBias :=
  rfl

/-- Sequential composition of a list of `FourierLayer`s on a $C$-channel field. -/
noncomputable def FNOArch.evalLayers {d C : ℕ} (layers : List (FourierLayer d C))
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ)) :
    EuclideanSpace ℝ (Fin d) → (Fin C → ℝ) :=
  layers.foldl (fun u L ↦ L.eval u) v

@[simp]
theorem FNOArch.evalLayers_nil {d C : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ)) :
    FNOArch.evalLayers ([] : List (FourierLayer d C)) v = v :=
  rfl

@[simp]
theorem FNOArch.evalLayers_cons {d C : ℕ} (L : FourierLayer d C)
    (Ls : List (FourierLayer d C)) (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ)) :
    FNOArch.evalLayers (L :: Ls) v = FNOArch.evalLayers Ls (L.eval v) :=
  rfl

/-- Pointwise projection operator $u(x) = Q(v_T(x))$ of an `FNOArch`. -/
def FNOArch.project {d dIn C dOut : ℕ} (net : FNOArch d dIn C dOut)
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : Fin dOut → ℝ :=
  net.projWeight *ᵥ v x + net.projBias

/-- Definitional expansion of `FNOArch.project`. -/
theorem FNOArch.project_def {d dIn C dOut : ℕ} (net : FNOArch d dIn C dOut)
    (v : EuclideanSpace ℝ (Fin d) → (Fin C → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    net.project v x = net.projWeight *ᵥ v x + net.projBias :=
  rfl

/-- Evaluation of an `FNOArch` on an already-concatenated $(d_{\mathrm{in}} + d)$-channel field. -/
noncomputable def FNOArch.evalConcat {d dIn C dOut : ℕ} (net : FNOArch d dIn C dOut)
    (inp : EuclideanSpace ℝ (Fin d) → (Fin (dIn + d) → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : Fin dOut → ℝ :=
  net.project (FNOArch.evalLayers net.layers (net.lift inp)) x

/-- Definitional expansion of `FNOArch.evalConcat`. -/
theorem FNOArch.evalConcat_def {d dIn C dOut : ℕ} (net : FNOArch d dIn C dOut)
    (inp : EuclideanSpace ℝ (Fin d) → (Fin (dIn + d) → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    net.evalConcat inp x = net.project (FNOArch.evalLayers net.layers (net.lift inp)) x :=
  rfl

/-- Evaluation $u(x) = G_\theta(a(x), x)$ of an `FNOArch` on an input field $a$. -/
noncomputable def FNOArch.eval {d dIn C dOut : ℕ} (net : FNOArch d dIn C dOut)
    (a : EuclideanSpace ℝ (Fin d) → (Fin dIn → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : Fin dOut → ℝ :=
  net.evalConcat (concatCoord a) x

/-- Definitional expansion of `FNOArch.eval`. -/
theorem FNOArch.eval_def {d dIn C dOut : ℕ} (net : FNOArch d dIn C dOut)
    (a : EuclideanSpace ℝ (Fin d) → (Fin dIn → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    net.eval a x = net.evalConcat (concatCoord a) x :=
  rfl

/-- Recombination of a two-channel real output $(u_{\mathrm{real}}, u_{\mathrm{imag}}) \in
\mathbb{R}^2$ into the complex wavefield value $u_{\mathrm{real}} + i\,u_{\mathrm{imag}} \in
\mathbb{C}$. -/
def twoChannelToComplex (w : Fin 2 → ℝ) : ℂ :=
  ⟨w 0, w 1⟩

/-- Definitional expansion of `twoChannelToComplex`. -/
theorem twoChannelToComplex_def (w : Fin 2 → ℝ) :
    twoChannelToComplex w = ⟨w 0, w 1⟩ :=
  rfl

@[simp, grind =]
theorem re_twoChannelToComplex (w : Fin 2 → ℝ) :
    (twoChannelToComplex w).re = w 0 :=
  rfl

@[simp, grind =]
theorem im_twoChannelToComplex (w : Fin 2 → ℝ) :
    (twoChannelToComplex w).im = w 1 :=
  rfl

/-- Rectangular decomposition $u_{\mathrm{real}} + i\,u_{\mathrm{imag}}$ of
`twoChannelToComplex`. -/
theorem twoChannelToComplex_eq_add_mul_I (w : Fin 2 → ℝ) :
    twoChannelToComplex w = (w 0 : ℂ) + (w 1 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

@[simp]
theorem twoChannelToComplex_zero : twoChannelToComplex 0 = 0 := by
  apply Complex.ext <;> simp

/-- `twoChannelToComplex` is additive. -/
theorem twoChannelToComplex_add (v w : Fin 2 → ℝ) :
    twoChannelToComplex (v + w) = twoChannelToComplex v + twoChannelToComplex w := by
  apply Complex.ext <;> simp

/-- `twoChannelToComplex` commutes with real scalar multiplication. -/
theorem twoChannelToComplex_smul (r : ℝ) (w : Fin 2 → ℝ) :
    twoChannelToComplex (r • w) = (r : ℂ) * twoChannelToComplex w := by
  apply Complex.ext <;> simp

/-- `twoChannelToComplex` commutes with finite sums. -/
theorem twoChannelToComplex_sum {ι : Type*} (s : Finset ι) (w : ι → Fin 2 → ℝ) :
    twoChannelToComplex (∑ i ∈ s, w i) = ∑ i ∈ s, twoChannelToComplex (w i) := by
  apply Complex.ext <;> simp

/-- Squared Euclidean modulus $\|u_{\mathrm{real}} + i\,u_{\mathrm{imag}}\|^2 =
u_{\mathrm{real}}^2 + u_{\mathrm{imag}}^2$. -/
theorem norm_sq_twoChannelToComplex (w : Fin 2 → ℝ) :
    ‖twoChannelToComplex w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

/-- Two-channel Helmholtz input field $x \mapsto (\alpha(x), f(x))$ pairing medium perturbation
$\alpha$ and real-valued source profile $f$. -/
def helmholtzInput {d : ℕ} (α f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin 2 → ℝ :=
  ![α x, f x]

/-- Definitional expansion of `helmholtzInput`. -/
theorem helmholtzInput_def {d : ℕ} (α f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzInput α f x = ![α x, f x] :=
  rfl

/-- Scaled $(2 + d)$-channel input $[c\,\alpha(x), c\,f(x), c\,x]$ fed to branch $i$ of an
MscaleFNO with scale factor $c \in \mathbb{R}$. -/
def scaledHelmholtzConcat {d : ℕ} (c : ℝ) (α f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin (2 + d) → ℝ :=
  c • concatCoord (helmholtzInput α f) x

/-- Definitional expansion of `scaledHelmholtzConcat`. -/
theorem scaledHelmholtzConcat_def {d : ℕ} (c : ℝ) (α f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scaledHelmholtzConcat c α f x = c • concatCoord (helmholtzInput α f) x :=
  rfl

@[simp]
theorem scaledHelmholtzConcat_one {d : ℕ} (α f : EuclideanSpace ℝ (Fin d) → ℝ) :
    scaledHelmholtzConcat (1 : ℝ) α f = concatCoord (helmholtzInput α f) := by
  ext x j
  simp [scaledHelmholtzConcat_def]

/-- Multiscale Fourier Neural Operator (MscaleFNO) forward surrogate $\mathcal{K}_\theta :
(\alpha, f) \mapsto u$ with $B$ parallel scale branches, branch scale factors $c_i \in \mathbb{R}$,
branch weights $\gamma_i \in \mathbb{R}$, and two-channel complex wavefield recombination. -/
@[ext]
structure MscaleFNOArch (d B C : ℕ) where
  /-- Input scaling factors $c_i \in \mathbb{R}$ for branches $i \in \{0, \dots, B - 1\}$. -/
  scaleFactors : Fin B → ℝ
  /-- Learnable linear combination weights $\gamma_i \in \mathbb{R}$ across branches. -/
  branchWeights : Fin B → ℝ
  /-- Parallel FNO sub-networks $\mathrm{FNO}_i$ with $C$ hidden channels and $2$ output channels
  $(\mathrm{Re}\,u, \mathrm{Im}\,u)$. -/
  branches : Fin B → FNOArch d 2 C 2

/-- Evaluation $u(x) = \sum_{i=1}^B \gamma_i\,\mathrm{FNO}_i([c_i\alpha(x), c_i f(x), c_i x])$ of
an `MscaleFNOArch` recombined into a complex wavefield value in $\mathbb{C}$. -/
noncomputable def MscaleFNOArch.eval {d B C : ℕ} (M : MscaleFNOArch d B C)
    (α f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  twoChannelToComplex
    (∑ i : Fin B, M.branchWeights i •
      (M.branches i).evalConcat (scaledHelmholtzConcat (M.scaleFactors i) α f) x)

/-- Definitional expansion of `MscaleFNOArch.eval`. -/
theorem MscaleFNOArch.eval_def {d B C : ℕ} (M : MscaleFNOArch d B C)
    (α f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    M.eval α f x =
      twoChannelToComplex
        (∑ i : Fin B, M.branchWeights i •
          (M.branches i).evalConcat (scaledHelmholtzConcat (M.scaleFactors i) α f) x) :=
  rfl

/-- Complex-sum expansion of `MscaleFNOArch.eval` across its $B$ branches. -/
theorem MscaleFNOArch.eval_eq_sum_complex {d B C : ℕ} (M : MscaleFNOArch d B C)
    (α f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    M.eval α f x =
      ∑ i : Fin B, (M.branchWeights i : ℂ) *
        twoChannelToComplex
          ((M.branches i).evalConcat (scaledHelmholtzConcat (M.scaleFactors i) α f) x) := by
  rw [MscaleFNOArch.eval_def, twoChannelToComplex_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact twoChannelToComplex_smul _ _

/-- Single-branch unit-scale reduction: an `MscaleFNOArch` with $B = 1$, $c_0 = 1$, and
$\gamma_0 = 1$ reduces identically to a standard single-scale `FNOArch` followed by
`twoChannelToComplex`. -/
theorem MscaleFNOArch.eval_single_unit_scale {d C : ℕ} (M : MscaleFNOArch d 1 C)
    (hc : M.scaleFactors 0 = 1) (hγ : M.branchWeights 0 = 1)
    (α f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    M.eval α f x = twoChannelToComplex ((M.branches 0).eval (helmholtzInput α f) x) := by
  rw [MscaleFNOArch.eval_def, Fin.sum_univ_one, hc, hγ, one_smul, scaledHelmholtzConcat_one,
    FNOArch.eval_def]

end Architectures

end Papers.arxiv_2606_08448
