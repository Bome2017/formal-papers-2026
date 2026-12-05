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

public import Papers.arxiv_2604_14812.HybridCoordinates
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Hydrogen Atom in a Linearly Polarized Laser Field: First-Order Factorization & Small-r Analysis

This module formalizes the hydrogen ground state, hybrid-coordinate gauge operator, first-order
factorization `eq:factorization` / `eq:first`, and small-`r` indicial selection rule of
del Valle, Bergold, and Kropielnicka (`arXiv:2604.14812v2`, `TDLPT-revised_v2.tex`, Section 4.2
and Section 4.2.1, lines 783--885):

* Hydrogen ground state `hydrogenPsi0`, logarithmic phase `hydrogenPhi0Fun`, `L²(ℝ³)`
  normalization `hydrogenPsi0_normalized`, Coulomb eigenvalue equation `hydrogenPsi0_eigen_eq`,
  and hybrid-coordinate gauge operator `hydrogen_gaugeOp_hybrid` (and axisymmetric reduction).
* First-order factorization `Φ₁(r, z, t) = (z e^r / r²) Φ₁,₁(r, t)` (`Phi1OfPhi11`) and exact
  equivalence `hydrogen_firstOrder_factorization_iff` reducing `eq:H_first` to the driven
  radial `p`-state equation `eq:first`.
* Small-`r` indicial equation `small_r_indicial_coeff` (`α ∈ {2, -1}`) and 1D/3D
  `L²`-normalizability selection `small_r_normalizable_selects_two` and
  `small_r_3d_normalizable_selects_two` (`α = 2`), justifying `Φ₁,₁(0, t) = 0`.
-/

public section

namespace Papers.arxiv_2604_14812

open MeasureTheory Filter Set
open scoped Interval Topology

section GroundStateAndHybridGaugeOperator

/-- Unperturbed hydrogen atom ground-state wave function `ψ₀(x) = π^(-1/2) exp(-‖x‖)`. -/
noncomputable def hydrogenPsi0 (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-‖x‖) / Real.sqrt Real.pi

theorem hydrogenPsi0_def :
    hydrogenPsi0 = fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖) / Real.sqrt Real.pi :=
  (rfl)

@[simp]
theorem hydrogenPsi0_apply (x : EuclideanSpace ℝ (Fin 3)) :
    hydrogenPsi0 x = Real.exp (-‖x‖) / Real.sqrt Real.pi :=
  (rfl)

theorem hydrogenPsi0_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < hydrogenPsi0 x :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr Real.pi_pos)

/-- Hydrogen ground-state logarithmic phase spatial part `φ₀(x) = ‖x‖ + (1 / 2) log π`
matching `ψ₀ = e^{-φ₀}` (`TDLPT-revised_v2.tex`, line 809). -/
noncomputable def hydrogenPhi0Fun (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖x‖ + Real.log Real.pi / 2

theorem hydrogenPhi0Fun_def :
    hydrogenPhi0Fun = fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ + Real.log Real.pi / 2 :=
  (rfl)

@[simp]
theorem hydrogenPhi0Fun_apply (x : EuclideanSpace ℝ (Fin 3)) :
    hydrogenPhi0Fun x = ‖x‖ + Real.log Real.pi / 2 :=
  (rfl)

/-- Zeroth-order hydrogen phase `Φ₀(x, t) = -φ₀(x) + i (1 / 2) t` (corresponding to ground-state
energy `E₀ = -1 / 2`). -/
noncomputable def hydrogenPhi0 (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℂ :=
  -(hydrogenPhi0Fun x : ℂ) + Complex.I * (1 / 2 : ℂ) * (t : ℂ)

theorem hydrogenPhi0_def :
    hydrogenPhi0 = fun (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦
      -(hydrogenPhi0Fun x : ℂ) + Complex.I * (1 / 2 : ℂ) * (t : ℂ) :=
  (rfl)

@[simp]
theorem hydrogenPhi0_apply (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    hydrogenPhi0 x t = -(hydrogenPhi0Fun x : ℂ) + Complex.I * (1 / 2 : ℂ) * (t : ℂ) :=
  (rfl)

/-- Exact exponential identity `ψ₀(x) = exp(-φ₀(x))` for the hydrogen ground state. -/
theorem hydrogenPsi0_eq_exp_neg (x : EuclideanSpace ℝ (Fin 3)) :
    hydrogenPsi0 x = Real.exp (-hydrogenPhi0Fun x) := by
  rw [hydrogenPsi0_apply, hydrogenPhi0Fun_apply, neg_add, Real.exp_add, div_eq_mul_inv]
  congr 1
  have hsq : Real.sqrt Real.pi = Real.exp (Real.log Real.pi / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos]
    congr 1
    ring
  rw [hsq, Real.exp_neg]

private lemma integrable_poly_mul_exp_neg_norm (c : ℝ) (hc : 0 < c) (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ k * Real.exp (-c * ‖x‖)) := by
  have hbase : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-((c / 2) * ‖x‖))) :=
    TauCeti.integrable_exp_neg_mul_norm volume (half_pos hc)
  have hm : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ k * Real.exp (-c * ‖x‖)) volume :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  let C : ℝ := (k.factorial : ℝ) / (c / 2) ^ k
  refine (hbase.const_mul C).mono' hm (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ ‖x‖ ^ k * Real.exp (-c * ‖x‖) :=
    mul_nonneg (pow_nonneg (norm_nonneg x) k) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn]
  have hc2 : 0 < c / 2 := half_pos hc
  have hpow := Real.pow_div_factorial_le_exp (c / 2 * ‖x‖) (mul_nonneg hc2.le (norm_nonneg x)) k
  have hle : ‖x‖ ^ k ≤ C * Real.exp ((c / 2) * ‖x‖) := by
    dsimp only [C]
    rw [mul_pow] at hpow
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hpowc : (0 : ℝ) < (c / 2) ^ k := pow_pos hc2 k
    rw [div_le_iff₀ hfac] at hpow
    calc
      ‖x‖ ^ k = ((c / 2) ^ k * ‖x‖ ^ k) / (c / 2) ^ k := by
        rw [mul_div_cancel_left₀ _ hpowc.ne']
      _ ≤ (Real.exp ((c / 2) * ‖x‖) * (k.factorial : ℝ)) / (c / 2) ^ k := by gcongr
      _ = ((k.factorial : ℝ) / (c / 2) ^ k) * Real.exp ((c / 2) * ‖x‖) := by ring
  calc
    ‖x‖ ^ k * Real.exp (-c * ‖x‖)
      ≤ (C * Real.exp ((c / 2) * ‖x‖)) * Real.exp (-c * ‖x‖) := by
        gcongr
    _ = C * Real.exp (-((c / 2) * ‖x‖)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- Square-integrability of `hydrogenPsi0` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integrable_hydrogenPsi0_sq :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ hydrogenPsi0 x ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ hydrogenPsi0 x ^ 2) =
      fun x ↦ Real.pi⁻¹ * (‖x‖ ^ 0 * Real.exp (-(2 : ℝ) * ‖x‖)) := by
    funext x
    rw [hydrogenPsi0_apply, div_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul]
    simp only [pow_zero, one_mul, Nat.cast_ofNat]
    ring_nf
  rw [heq]
  exact (integrable_poly_mul_exp_neg_norm 2 two_pos 0).const_mul _

/-- `L²(ℝ³)` normalization `∫ x, hydrogenPsi0 x ^ 2 dx = 1`. -/
theorem hydrogenPsi0_normalized :
    ∫ x : EuclideanSpace ℝ (Fin 3), hydrogenPsi0 x ^ 2 = 1 := by
  rw [integral_euclidean3_eq_hybrid integrable_hydrogenPsi0_sq]
  have hinner_r : ∀ r : ℝ, 0 < r →
      (∫ φ in Set.Ioo (-Real.pi) Real.pi,
        ∫ z in Set.Ioo (-r) r, r • hydrogenPsi0 (hybridToCart r φ z) ^ 2) =
        4 * (r ^ 2 * Real.exp (-(2 * r))) := by
    intro r hr
    have hconst : ∀ φ ∈ Set.Ioo (-Real.pi) Real.pi,
        (∫ z in Set.Ioo (-r) r, r • hydrogenPsi0 (hybridToCart r φ z) ^ 2) =
          (2 * r) * (r * Real.exp (-(2 * r)) / Real.pi) := by
      intro φ _
      have hz_eq : Set.EqOn
          (fun z ↦ r • hydrogenPsi0 (hybridToCart r φ z) ^ 2)
          (fun _ ↦ r * Real.exp (-(2 * r)) / Real.pi) (Set.Ioo (-r) r) := by
        intro z hz
        dsimp only
        have habs : |z| ≤ r := (abs_lt.mpr hz).le
        rw [smul_eq_mul, hydrogenPsi0_apply, norm_hybridToCart habs, div_pow,
          Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul]
        push_cast
        ring_nf
      rw [setIntegral_congr_fun measurableSet_Ioo hz_eq, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le (by linarith)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hconst, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner_r, integral_const_mul,
    TauCeti.integral_pow_mul_exp_neg_mul_Ioi 2 two_pos]
  norm_num

private lemma innerSL_stdBasis (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (innerSL ℝ y) (stdBasis i) = y i := by
  simp [stdBasis_def, EuclideanSpace.inner_single_right]

private lemma sum_sq_euclidean3 (x : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3, x i ^ 2) = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma hasFDerivAt_exp_neg_norm {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (Real.exp (-‖y‖) : ℂ))
      ((-Real.exp (-‖x‖) / ‖x‖ : ℂ) •
        (Complex.ofRealCLM.comp (innerSL ℝ x))) x := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := TauCeti.hasFDerivAt_norm_of_ne hx
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-‖x‖)) ‖x‖ :=
    ((Real.hasDerivAt_exp (-‖x‖)).comp ‖x‖ (hasDerivAt_neg ‖x‖)).congr_deriv (by ring)
  have hreal : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖y‖))
      ((-Real.exp (-‖x‖)) • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    hexp.comp_hasFDerivAt x hnorm
  have hcx := Complex.ofRealCLM.hasFDerivAt.comp x hreal
  refine hcx.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  push_cast
  ring

private lemma partialDir_exp_neg_norm {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (i : Fin 3) :
    partialDir i (fun y : EuclideanSpace ℝ (Fin 3) ↦ (Real.exp (-‖y‖) : ℂ)) x =
      -((x i / ‖x‖ : ℝ) : ℂ) * (Real.exp (-‖x‖) : ℂ) := by
  rw [partialDir_def, (hasFDerivAt_exp_neg_norm hx).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_stdBasis, smul_eq_mul]
  push_cast
  ring

private lemma partialDir_partialDir_exp_neg_norm {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (i : Fin 3) :
    partialDir i (partialDir i (fun y : EuclideanSpace ℝ (Fin 3) ↦ (Real.exp (-‖y‖) : ℂ))) x =
      ((-‖x‖⁻¹ + x i ^ 2 / ‖x‖ ^ 3 + x i ^ 2 / ‖x‖ ^ 2 : ℝ) : ℂ) *
        (Real.exp (-‖x‖) : ℂ) := by
  have hev : partialDir i (fun y : EuclideanSpace ℝ (Fin 3) ↦ (Real.exp (-‖y‖) : ℂ)) =ᶠ[nhds x]
      fun y ↦ -((y i * ‖y‖⁻¹ : ℝ) : ℂ) * (Real.exp (-‖y‖) : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [partialDir_exp_neg_norm hy i, div_eq_mul_inv]
  rw [partialDir_congr_eventuallyEq hev]
  have hxi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := TauCeti.hasFDerivAt_norm_of_ne hx
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖⁻¹)
      (-(‖x‖ ^ 2)⁻¹ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    (hasDerivAt_inv hnx).comp_hasFDerivAt x hnorm
  have hdiv := (hxi.fun_mul hinv).fun_neg
  have hc1 := Complex.ofRealCLM.hasFDerivAt.comp x hdiv
  have hc2 := hasFDerivAt_exp_neg_norm hx
  have hmul := hc1.fun_mul hc2
  have hfun_eq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      -((y i * ‖y‖⁻¹ : ℝ) : ℂ) * (Real.exp (-‖y‖) : ℂ)) =
      fun y ↦ (Complex.ofRealCLM ∘ fun z ↦ -(z i * ‖z‖⁻¹)) y * (Real.exp (-‖y‖) : ℂ) := by
    funext y
    simp [Complex.ofRealCLM_apply]
  rw [partialDir_def, hfun_eq, hmul.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    Function.comp_apply, Complex.ofRealCLM_apply, innerSL_stdBasis, smul_eq_mul]
  have h1 : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (stdBasis i) = 1 := by
    simp [stdBasis_def]
  rw [h1]
  push_cast
  have hnx_c : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnx
  field_simp [hnx_c]
  ring

/-- Hydrogen ground-state Coulomb eigenvalue equation `H₀ ψ₀ = (-1 / 2) ψ₀` away from `0`. -/
theorem hydrogenPsi0_eigen_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    schrodingerOp (fun y ↦ -‖y‖⁻¹) (fun y ↦ (hydrogenPsi0 y : ℂ)) x =
      (-1 / 2 : ℂ) * (hydrogenPsi0 x : ℂ) := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (hydrogenPsi0 y : ℂ)) =
      fun y ↦ ((Real.sqrt Real.pi : ℂ)⁻¹) * (Real.exp (-‖y‖) : ℂ) := by
    funext y
    rw [hydrogenPsi0_apply]
    push_cast
    rw [div_eq_inv_mul]
  have hlap_exp : laplacian (fun y : EuclideanSpace ℝ (Fin 3) ↦ (Real.exp (-‖y‖) : ℂ)) x =
      ((-2 / ‖x‖ + 1 : ℝ) : ℂ) * (Real.exp (-‖x‖) : ℂ) := by
    rw [laplacian_def]
    simp_rw [partialDir_partialDir_exp_neg_norm hx]
    rw [← Finset.sum_mul]
    congr 1
    simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_div,
      Complex.ofReal_pow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.sum_div]
    have hsum_c : (∑ i : Fin 3, (x i : ℂ) ^ 2) = (‖x‖ : ℂ) ^ 2 := by
      exact_mod_cast sum_sq_euclidean3 x
    rw [hsum_c]
    have hnx_c : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    push_cast
    field_simp [hnx_c]
    ring
  have hdiff_ev : ∀ᶠ y in nhds x,
      DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ (Real.exp (-‖z‖) : ℂ)) y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (hasFDerivAt_exp_neg_norm hy).differentiableAt
  have hdiff2 : ∀ i : Fin 3,
      DifferentiableAt ℝ
        (partialDir i (fun y : EuclideanSpace ℝ (Fin 3) ↦ (Real.exp (-‖y‖) : ℂ))) x := by
    intro i
    have hev : partialDir i (fun y : EuclideanSpace ℝ (Fin 3) ↦ (Real.exp (-‖y‖) : ℂ)) =ᶠ[nhds x]
        fun y ↦ -((y i * ‖y‖⁻¹ : ℝ) : ℂ) * (Real.exp (-‖y‖) : ℂ) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      rw [partialDir_exp_neg_norm hy i, div_eq_mul_inv]
    refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev)
    have hxi : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt
    have hnorm : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x :=
      (TauCeti.hasFDerivAt_norm_of_ne hx).differentiableAt
    have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ -(y i * ‖y‖⁻¹)) x :=
      (hxi.fun_mul (hnorm.fun_inv (norm_ne_zero_iff.mpr hx))).fun_neg
    have hfun_eq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
        -((y i * ‖y‖⁻¹ : ℝ) : ℂ) * (Real.exp (-‖y‖) : ℂ)) =
        fun y ↦ (Complex.ofRealCLM ∘ fun z ↦ -(z i * ‖z‖⁻¹)) y * (Real.exp (-‖y‖) : ℂ) := by
      funext y
      simp [Complex.ofRealCLM_apply]
    rw [hfun_eq]
    exact (Complex.ofRealCLM.differentiableAt.comp x h1).fun_mul
      (hasFDerivAt_exp_neg_norm hx).differentiableAt
  rw [schrodingerOp_def, hfun, laplacian_const_smul _ hdiff_ev hdiff2, hlap_exp, hydrogenPsi0_apply]
  have hnx_c : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  push_cast
  field_simp [hnx_c]
  ring

/-- Axisymmetric hybrid-coordinate expression for the hydrogen gauge operator `ℒ̂`
(`TDLPT-revised_v2.tex`, lines 823--827 without `∂_φ²`). -/
noncomputable def hydrogenAxisymGaugeOp (U : ℝ → ℝ → ℂ) (r z : ℝ) : ℂ :=
  -(1 / 2 : ℂ) *
      (deriv (fun r' ↦ deriv (fun s ↦ U s z) r') r +
        (2 / r : ℂ) * deriv (fun r' ↦ U r' z) r +
        (2 * z / r : ℂ) * deriv (fun r' ↦ deriv (fun z' ↦ U r' z') z) r +
        deriv (fun z' ↦ deriv (fun s ↦ U r s) z') z) +
    deriv (fun r' ↦ U r' z) r + (z / r : ℂ) * deriv (fun z' ↦ U r z') z

theorem hydrogenAxisymGaugeOp_def :
    hydrogenAxisymGaugeOp = fun (U : ℝ → ℝ → ℂ) (r z : ℝ) ↦
      -(1 / 2 : ℂ) *
          (deriv (fun r' ↦ deriv (fun s ↦ U s z) r') r +
            (2 / r : ℂ) * deriv (fun r' ↦ U r' z) r +
            (2 * z / r : ℂ) * deriv (fun r' ↦ deriv (fun z' ↦ U r' z') z) r +
            deriv (fun z' ↦ deriv (fun s ↦ U r s) z') z) +
        deriv (fun r' ↦ U r' z) r + (z / r : ℂ) * deriv (fun z' ↦ U r z') z :=
  (rfl)

@[simp]
theorem hydrogenAxisymGaugeOp_apply (U : ℝ → ℝ → ℂ) (r z : ℝ) :
    hydrogenAxisymGaugeOp U r z =
      -(1 / 2 : ℂ) *
          (deriv (fun r' ↦ deriv (fun s ↦ U s z) r') r +
            (2 / r : ℂ) * deriv (fun r' ↦ U r' z) r +
            (2 * z / r : ℂ) * deriv (fun r' ↦ deriv (fun z' ↦ U r' z') z) r +
            deriv (fun z' ↦ deriv (fun s ↦ U r s) z') z) +
        deriv (fun r' ↦ U r' z) r + (z / r : ℂ) * deriv (fun z' ↦ U r z') z :=
  (rfl)

private lemma differentiableAt_hydrogenPhi0Fun_hybrid {r φ z : ℝ} (hr : 0 < r) (hz : |z| < r) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (hydrogenPhi0Fun y : ℂ))
      (hybridToCart r φ z) := by
  have hx0 : hybridToCart r φ z ≠ 0 := by
    rw [ne_eq, ← norm_eq_zero, norm_hybridToCart hz.le]
    exact hr.ne'
  have hnorm : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖)
      (hybridToCart r φ z) := (TauCeti.hasFDerivAt_norm_of_ne hx0).differentiableAt
  have hphi : DifferentiableAt ℝ hydrogenPhi0Fun (hybridToCart r φ z) := by
    rw [hydrogenPhi0Fun_def]
    exact hnorm.add_const (Real.log Real.pi / 2)
  exact Complex.ofRealCLM.differentiableAt.comp _ hphi

private lemma gradDot_hydrogenPhi0Fun_hybrid {f : EuclideanSpace ℝ (Fin 3) → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r) (hf : DifferentiableAt ℝ f (hybridToCart r φ z)) :
    gradDot (fun y ↦ (hydrogenPhi0Fun y : ℂ)) f (hybridToCart r φ z) =
      partialR (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z +
        (z / r : ℂ) * partialZ (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z := by
  have hdiff0 := differentiableAt_hydrogenPhi0Fun_hybrid (φ := φ) hr hz
  rw [gradDot_hybrid hr hz hdiff0 hf]
  have hphi_eq : ∀ r' φ' z', 0 < r' → |z'| < r' →
      ((hydrogenPhi0Fun (hybridToCart r' φ' z') : ℝ) : ℂ) =
        ((r' + Real.log Real.pi / 2 : ℝ) : ℂ) := by
    intro r' φ' z' _ hz'
    rw [hydrogenPhi0Fun_apply, norm_hybridToCart hz'.le]
  have hR : partialR (fun r' φ' z' ↦ (hydrogenPhi0Fun (hybridToCart r' φ' z') : ℂ)) r φ z = 1 := by
    have hev : (fun r' ↦ (hydrogenPhi0Fun (hybridToCart r' φ z) : ℂ)) =ᶠ[nhds r]
        fun r' ↦ ((r' + Real.log Real.pi / 2 : ℝ) : ℂ) := by
      have hmem : {r' : ℝ | 0 < r' ∧ |z| < r'} ∈ nhds r :=
        (isOpen_lt continuous_zero continuous_id |>.inter
          (isOpen_lt continuous_const continuous_id)).mem_nhds ⟨hr, hz⟩
      filter_upwards [hmem] with r' hr'
      exact hphi_eq r' φ z hr'.1 hr'.2
    rw [partialR_def, hev.deriv_eq]
    have hd : HasDerivAt (fun r' : ℝ ↦ ((r' + Real.log Real.pi / 2 : ℝ) : ℂ)) 1 r := by
      simpa using ((hasDerivAt_id r).add_const (Real.log Real.pi / 2)).ofReal_comp
    exact hd.deriv
  have hZ : partialZ (fun r' φ' z' ↦ (hydrogenPhi0Fun (hybridToCart r' φ' z') : ℂ)) r φ z = 0 := by
    have hev : (fun z' ↦ (hydrogenPhi0Fun (hybridToCart r φ z') : ℂ)) =ᶠ[nhds z]
        fun _ ↦ ((r + Real.log Real.pi / 2 : ℝ) : ℂ) := by
      have hmem : {z' : ℝ | |z'| < r} ∈ nhds z :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds hz
      filter_upwards [hmem] with z' hz'
      exact hphi_eq r φ z' hr hz'
    rw [partialZ_def, hev.deriv_eq, deriv_const]
  have hP :
      partialPhi (fun r' φ' z' ↦ (hydrogenPhi0Fun (hybridToCart r' φ' z') : ℂ)) r φ z = 0 := by
    have hev : (fun φ' ↦ (hydrogenPhi0Fun (hybridToCart r φ' z) : ℂ)) =
        fun _ ↦ ((r + Real.log Real.pi / 2 : ℝ) : ℂ) := by
      funext φ'
      exact hphi_eq r φ' z hr hz
    rw [partialPhi_def, hev, deriv_const]
  rw [hR, hZ, hP]
  ring

/-- Hydrogen gauge operator `gaugeOp hydrogenPhi0Fun f` in hybrid coordinates `(r, φ, z)`
(`TDLPT-revised_v2.tex`, line 823). -/
theorem hydrogen_gaugeOp_hybrid {f : EuclideanSpace ℝ (Fin 3) → ℂ} {r φ z : ℝ}
    (hr : 0 < r) (hz : |z| < r) (hf : ContDiffAt ℝ 2 f (hybridToCart r φ z)) :
    gaugeOp hydrogenPhi0Fun f (hybridToCart r φ z) =
      -(1 / 2 : ℂ) *
          (partialRR (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z +
            (2 / r : ℂ) * partialR (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z +
            (2 * z / r : ℂ) * partialRZ (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z +
            partialZZ (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z +
            ((r ^ 2 - z ^ 2 : ℝ)⁻¹ : ℂ) *
              partialPhiPhi (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z) +
        partialR (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z +
        (z / r : ℂ) * partialZ (fun r' φ' z' ↦ f (hybridToCart r' φ' z')) r φ z := by
  rw [gaugeOp_def, laplacian_hybrid hr hz hf,
    gradDot_hydrogenPhi0Fun_hybrid hr hz (hf.differentiableAt (by decide))]
  ring

/-- Axisymmetric (`φ`-independent) reduction of `hydrogen_gaugeOp_hybrid` (`TDLPT-revised_v2.tex`,
line 827 and `eq:H_first`, line 837). -/
theorem hydrogen_gaugeOp_hybrid_axisymmetric {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    {U : ℝ → ℝ → ℂ} {r φ z : ℝ} (hr : 0 < r) (hz : |z| < r)
    (hf : ContDiffAt ℝ 2 f (hybridToCart r φ z))
    (hU : ∀ r' φ' z', 0 < r' → |z'| < r' → f (hybridToCart r' φ' z') = U r' z') :
    gaugeOp hydrogenPhi0Fun f (hybridToCart r φ z) = hydrogenAxisymGaugeOp U r z := by
  have hdiff_f := hf.differentiableAt (by decide)
  have hdiff0 := differentiableAt_hydrogenPhi0Fun_hybrid (φ := φ) hr hz
  have hphi_eq : ∀ r' φ' z', 0 < r' → |z'| < r' →
      ((hydrogenPhi0Fun (hybridToCart r' φ' z') : ℝ) : ℂ) =
        ((r' + Real.log Real.pi / 2 : ℝ) : ℂ) := by
    intro r' φ' z' _ hz'
    rw [hydrogenPhi0Fun_apply, norm_hybridToCart hz'.le]
  have hgd : gradDot (fun y ↦ (hydrogenPhi0Fun y : ℂ)) f (hybridToCart r φ z) =
      deriv (fun r' ↦ U r' z) r + (z / r : ℂ) * deriv (fun z' ↦ U r z') z := by
    rw [gradDot_hybrid_axisymmetric hr hz hdiff0 hdiff_f hphi_eq hU]
    have hdR : deriv (fun r' : ℝ ↦ ((r' + Real.log Real.pi / 2 : ℝ) : ℂ)) r = 1 := by
      simpa using ((hasDerivAt_id r).add_const (Real.log Real.pi / 2)).ofReal_comp.deriv
    have hdZ : deriv (fun _ : ℝ ↦ ((r + Real.log Real.pi / 2 : ℝ) : ℂ)) z = 0 := deriv_const z _
    rw [hdR, hdZ]
    ring
  rw [gaugeOp_def, laplacian_hybrid_axisymmetric hr hz hf hU, hgd, hydrogenAxisymGaugeOp_apply]
  ring

end GroundStateAndHybridGaugeOperator

section FirstOrderFactorization

/-- Reduced first-order radial `p`-state operator
`(L_r v)(r) = -(1 / 2) v''(r) + (-1 / r + 1 / r² + 1 / 2) v(r)` (`eq:first`, lines 860 and 893). -/
noncomputable def hydrogenRadialOp1 (v : ℝ → ℂ) (r : ℝ) : ℂ :=
  -(1 / 2 : ℂ) * deriv (deriv v) r + ((-1 / r + 1 / r ^ 2 + 1 / 2 : ℝ) : ℂ) * v r

theorem hydrogenRadialOp1_def :
    hydrogenRadialOp1 = fun (v : ℝ → ℂ) (r : ℝ) ↦
      -(1 / 2 : ℂ) * deriv (deriv v) r + ((-1 / r + 1 / r ^ 2 + 1 / 2 : ℝ) : ℂ) * v r :=
  (rfl)

@[simp]
theorem hydrogenRadialOp1_apply (v : ℝ → ℂ) (r : ℝ) :
    hydrogenRadialOp1 v r =
      -(1 / 2 : ℂ) * deriv (deriv v) r + ((-1 / r + 1 / r ^ 2 + 1 / 2 : ℝ) : ℂ) * v r :=
  (rfl)

/-- First-order hydrogen factorization `Φ₁(r, z, t) = (z e^r / r²) Φ₁,₁(r, t)`
(`eq:factorization`). -/
noncomputable def Phi1OfPhi11 (u : ℝ → ℝ → ℂ) (r z t : ℝ) : ℂ :=
  ((z : ℂ) * Complex.exp (r : ℂ) / ((r ^ 2 : ℝ) : ℂ)) * u r t

theorem Phi1OfPhi11_def :
    Phi1OfPhi11 = fun (u : ℝ → ℝ → ℂ) (r z t : ℝ) ↦
      ((z : ℂ) * Complex.exp (r : ℂ) / ((r ^ 2 : ℝ) : ℂ)) * u r t :=
  (rfl)

@[simp]
theorem Phi1OfPhi11_apply (u : ℝ → ℝ → ℂ) (r z t : ℝ) :
    Phi1OfPhi11 u r z t = ((z : ℂ) * Complex.exp (r : ℂ) / ((r ^ 2 : ℝ) : ℂ)) * u r t :=
  (rfl)

private lemma differentiableAt_of_contDiffAt_two {v : ℝ → ℂ} {r : ℝ} (hv : ContDiffAt ℝ 2 v r) :
    ∀ᶠ r' in nhds r, DifferentiableAt ℝ v r' :=
  (hv.eventually (by decide)).mono fun _ hr' ↦ hr'.differentiableAt (by decide)

private lemma differentiableAt_deriv_of_contDiffAt_two {v : ℝ → ℂ} {r : ℝ}
    (hv : ContDiffAt ℝ 2 v r) : DifferentiableAt ℝ (deriv v) r := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ v) r :=
    (hv.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hfun : deriv v = fun s ↦ fderiv ℝ v s 1 := by
    funext s
    exact fderiv_apply_one_eq_deriv.symm
  rw [hfun]
  exact hfd.clm_apply (differentiableAt_const 1)

private noncomputable def kernel1 (r : ℝ) : ℂ :=
  Complex.exp (r : ℂ) / ((r ^ 2 : ℝ) : ℂ)

private lemma hasDerivAt_kernel1 {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt kernel1 (kernel1 r * (1 - 2 / (r : ℂ))) r := by
  have hexp : HasDerivAt (fun r' : ℝ ↦ Complex.exp (r' : ℂ)) (Complex.exp (r : ℂ)) r := by
    simpa using (Complex.hasDerivAt_exp (r : ℂ)).comp_ofReal
  have hpow : HasDerivAt (fun r' : ℝ ↦ ((r' ^ 2 : ℝ) : ℂ)) (2 * (r : ℂ)) r := by
    have h1 : HasDerivAt (fun r' : ℝ ↦ r' ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    simpa using h1.ofReal_comp
  have hr2 : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hr
  have hdiv := hexp.div hpow hr2
  refine hdiv.congr_deriv ?_
  dsimp only [kernel1]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  push_cast
  field_simp [hrc]

private lemma hasDerivAt_kernel1_deriv {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r' ↦ deriv kernel1 r')
      (kernel1 r * (1 - 4 / (r : ℂ) + 6 / (r : ℂ) ^ 2)) r := by
  have hev : (fun r' ↦ deriv kernel1 r') =ᶠ[nhds r]
      fun r' ↦ kernel1 r' * (1 - 2 / (r' : ℂ)) := by
    filter_upwards [isOpen_ne.mem_nhds hr] with r' hr'
    exact (hasDerivAt_kernel1 hr').deriv
  have h1 := hasDerivAt_kernel1 hr
  have hrc' : HasDerivAt (fun r' : ℝ ↦ (r' : ℂ)) 1 r := by
    simpa using (hasDerivAt_id r).ofReal_comp
  have hinv : HasDerivAt (fun r' : ℝ ↦ (r' : ℂ)⁻¹) (-((r : ℂ) ^ 2)⁻¹) r :=
    (hrc'.inv (Complex.ofReal_ne_zero.mpr hr)).congr_deriv (by ring)
  have hfac : HasDerivAt (fun r' : ℝ ↦ 1 - 2 / (r' : ℂ)) (2 / (r : ℂ) ^ 2) r := by
    have hfun : (fun r' : ℝ ↦ 1 - 2 / (r' : ℂ)) = fun r' : ℝ ↦ 1 - 2 * (r' : ℂ)⁻¹ := by
      funext r'; simp [div_eq_mul_inv]
    rw [hfun]
    exact ((hasDerivAt_const r (1 : ℂ)).sub (hinv.const_mul 2)).congr_deriv (by ring)
  have hmul := h1.mul hfac
  refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  field_simp [hrc]
  ring

/-- Purely radial--`z` identity reducing `hydrogenAxisymGaugeOp` on `Phi1OfPhi11 u` to
`hydrogenRadialOp1`. -/
theorem hydrogenAxisymGaugeOp_Phi1OfPhi11 {u : ℝ → ℝ → ℂ} {r z t : ℝ} (hr : 0 < r)
    (hu : ContDiffAt ℝ 2 (fun r' ↦ u r' t) r) :
    hydrogenAxisymGaugeOp (fun r' z' ↦ Phi1OfPhi11 u r' z' t) r z =
      ((z : ℂ) * Complex.exp (r : ℂ) / ((r ^ 2 : ℝ) : ℂ)) *
        hydrogenRadialOp1 (fun r' ↦ u r' t) r := by
  let v : ℝ → ℂ := fun r' ↦ u r' t
  let f : ℝ → ℂ := fun r' ↦ kernel1 r' * v r'
  have hv_ev : ∀ᶠ r' in nhds r, DifferentiableAt ℝ v r' :=
    differentiableAt_of_contDiffAt_two hu
  have hv_da : DifferentiableAt ℝ v r := hv_ev.self_of_nhds
  have hv2 : DifferentiableAt ℝ (deriv v) r := differentiableAt_deriv_of_contDiffAt_two hu
  have hk_ev : ∀ᶠ r' in nhds r, HasDerivAt kernel1 (kernel1 r' * (1 - 2 / (r' : ℂ))) r' := by
    filter_upwards [isOpen_ne.mem_nhds hr.ne'] with r' hr'
    exact hasDerivAt_kernel1 hr'
  have hf_ev : (fun r' ↦ deriv f r') =ᶠ[nhds r]
      fun r' ↦ kernel1 r' * (1 - 2 / (r' : ℂ)) * v r' + kernel1 r' * deriv v r' := by
    filter_upwards [hk_ev, hv_ev] with r' hkr' hvr'
    exact (hkr'.mul hvr'.hasDerivAt).deriv
  have hf1 : deriv f r = kernel1 r * (1 - 2 / (r : ℂ)) * v r + kernel1 r * deriv v r :=
    hf_ev.self_of_nhds
  have hf2 : deriv (deriv f) r =
      kernel1 r * (1 - 4 / (r : ℂ) + 6 / (r : ℂ) ^ 2) * v r +
        2 * (kernel1 r * (1 - 2 / (r : ℂ))) * deriv v r +
        kernel1 r * deriv (deriv v) r := by
    have hk1 : HasDerivAt kernel1 (kernel1 r * (1 - 2 / (r : ℂ))) r := hasDerivAt_kernel1 hr.ne'
    have hk2 : HasDerivAt (fun r' ↦ kernel1 r' * (1 - 2 / (r' : ℂ)))
        (kernel1 r * (1 - 4 / (r : ℂ) + 6 / (r : ℂ) ^ 2)) r := by
      have hev2 : (fun r' ↦ deriv kernel1 r') =ᶠ[nhds r]
          fun r' ↦ kernel1 r' * (1 - 2 / (r' : ℂ)) := by
        filter_upwards [isOpen_ne.mem_nhds hr.ne'] with r' hr'
        exact (hasDerivAt_kernel1 hr').deriv
      exact (hasDerivAt_kernel1_deriv hr.ne').congr_of_eventuallyEq hev2.symm
    have hprod := (hk2.fun_mul hv_da.hasDerivAt).fun_add (hk1.fun_mul hv2.hasDerivAt)
    rw [hf_ev.deriv_eq, hprod.deriv]
    ring
  have hPhi_eq : ∀ r' z', Phi1OfPhi11 u r' z' t = (z' : ℂ) * f r' := by
    intro r' z'
    simp only [Phi1OfPhi11_apply, f, kernel1, v]
    ring
  have h_r : deriv (fun r' ↦ Phi1OfPhi11 u r' z t) r = (z : ℂ) * deriv f r := by
    simp_rw [hPhi_eq]
    exact deriv_const_mul_field (z : ℂ)
  have h_rr : deriv (fun r' ↦ deriv (fun s ↦ Phi1OfPhi11 u s z t) r') r =
      (z : ℂ) * deriv (deriv f) r := by
    have hev : (fun r' ↦ deriv (fun s ↦ Phi1OfPhi11 u s z t) r') =
        fun r' ↦ (z : ℂ) * deriv f r' := by
      funext r'
      simp_rw [hPhi_eq]
      exact deriv_const_mul_field (z : ℂ)
    rw [hev]
    exact deriv_const_mul_field (z : ℂ)
  have h_z : deriv (fun z' ↦ Phi1OfPhi11 u r z' t) z = f r := by
    simp_rw [hPhi_eq]
    have hd : HasDerivAt (fun z' : ℝ ↦ (z' : ℂ) * f r) (f r) z := by
      simpa using ((hasDerivAt_id z).ofReal_comp).mul_const (f r)
    exact hd.deriv
  have h_zz : deriv (fun z' ↦ deriv (fun s ↦ Phi1OfPhi11 u r s t) z') z = 0 := by
    have hev : (fun z' ↦ deriv (fun s ↦ Phi1OfPhi11 u r s t) z') = fun _ ↦ f r := by
      funext z'
      simp_rw [hPhi_eq]
      have hd : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * f r) (f r) z' := by
        simpa using ((hasDerivAt_id z').ofReal_comp).mul_const (f r)
      exact hd.deriv
    rw [hev, deriv_const]
  have h_rz : deriv (fun r' ↦ deriv (fun z' ↦ Phi1OfPhi11 u r' z' t) z) r = deriv f r := by
    have hev : (fun r' ↦ deriv (fun z' ↦ Phi1OfPhi11 u r' z' t) z) = f := by
      funext r'
      simp_rw [hPhi_eq]
      have hd : HasDerivAt (fun z' : ℝ ↦ (z' : ℂ) * f r') (f r') z := by
        simpa using ((hasDerivAt_id z).ofReal_comp).mul_const (f r')
      exact hd.deriv
    rw [hev]
  rw [hydrogenAxisymGaugeOp_apply, h_r, h_rr, h_z, h_zz, h_rz, hf1, hf2, hydrogenRadialOp1_apply]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  dsimp only [f, kernel1, v]
  push_cast
  field_simp [hrc]
  ring

private lemma contDiffAt_Phi1OfPhi11_cart {u : ℝ → ℝ → ℂ} {r φ z t : ℝ} (hr : 0 < r)
    (hz : |z| < r) (hu : ContDiffAt ℝ 2 (fun r' ↦ u r' t) r) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ Phi1OfPhi11 u ‖y‖ (y 2) t)
      (hybridToCart r φ z) := by
  let x := hybridToCart r φ z
  have hnx : ‖x‖ = r := norm_hybridToCart hz.le
  have hx0 : x ≠ 0 := by
    rw [ne_eq, ← norm_eq_zero, hnx]
    exact hr.ne'
  have hnorm : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x :=
    contDiffAt_norm ℝ hx0
  have hz_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2 : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  have hnorm_c : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hnorm
  have hexp : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ Complex.exp (‖y‖ : ℂ)) x :=
    hnorm_c.cexp
  have hinv : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ (((‖y‖ ^ 2 : ℝ) : ℂ)⁻¹)) x := by
    have hsq : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x (hnorm.pow 2)
    refine hsq.inv ?_
    rw [hnx]
    exact_mod_cast pow_ne_zero 2 hr.ne'
  have hu_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ u ‖y‖ t) x := by
    have hu' : ContDiffAt ℝ 2 (fun r' ↦ u r' t) ‖x‖ := by rwa [hnx]
    exact hu'.comp x hnorm
  have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ Phi1OfPhi11 u ‖y‖ (y 2) t) =
      fun y ↦ ((y 2 : ℂ) * Complex.exp (‖y‖ : ℂ) * (((‖y‖ ^ 2 : ℝ) : ℂ)⁻¹)) * u ‖y‖ t := by
    funext y
    simp [Phi1OfPhi11_apply, div_eq_mul_inv]
  rw [hfun]
  exact ((hz_cd.mul hexp).mul hinv).mul hu_cd

/-- Equivalence between the 3D gauge PDE `i ∂_t Φ₁ = ℒ̂ Φ₁ - g(t) z` in hybrid coordinates
(`eq:H_first`) and the radial `p`-state equation `eq:first` under `Phi1OfPhi11` (`z ≠ 0`). -/
theorem hydrogen_firstOrder_factorization_iff {u : ℝ → ℝ → ℂ} {g : ℝ → ℝ}
    {r φ z t : ℝ} (hr : 0 < r) (hz : |z| < r) (hz0 : z ≠ 0)
    (hu : ContDiffAt ℝ 2 (fun r' ↦ u r' t) r) :
    Complex.I * deriv (fun s ↦ Phi1OfPhi11 u r z s) t =
        gaugeOp hydrogenPhi0Fun
          (fun y ↦ Phi1OfPhi11 u ‖y‖ (y 2) t) (hybridToCart r φ z) -
          (g t : ℂ) * (z : ℂ) ↔
      Complex.I * deriv (fun s ↦ u r s) t =
        hydrogenRadialOp1 (fun r' ↦ u r' t) r -
          ((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * (g t : ℂ) := by
  have hcd := contDiffAt_Phi1OfPhi11_cart (φ := φ) hr hz hu
  have hU : ∀ r' φ' z', 0 < r' → |z'| < r' →
      Phi1OfPhi11 u ‖hybridToCart r' φ' z'‖ (hybridToCart r' φ' z' 2) t =
        Phi1OfPhi11 u r' z' t := by
    intro r' φ' z' _ hz'
    rw [norm_hybridToCart hz'.le, hybridToCart_apply_two]
  rw [hydrogen_gaugeOp_hybrid_axisymmetric hr hz hcd hU,
    hydrogenAxisymGaugeOp_Phi1OfPhi11 hr hu]
  have hdt : deriv (fun s ↦ Phi1OfPhi11 u r z s) t =
      ((z : ℂ) * Complex.exp (r : ℂ) / ((r ^ 2 : ℝ) : ℂ)) *
        deriv (fun s ↦ u r s) t := by
    simp_rw [Phi1OfPhi11_apply]
    exact deriv_const_mul_field _
  rw [hdt]
  let c : ℂ := (z : ℂ) * Complex.exp (r : ℂ) / ((r ^ 2 : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact div_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hz0) (Complex.exp_ne_zero _))
      (by exact_mod_cast pow_ne_zero 2 hr.ne')
  have hfac : (g t : ℂ) * (z : ℂ) = c * (((r ^ 2 * Real.exp (-r) : ℝ) : ℂ) * (g t : ℂ)) := by
    dsimp only [c]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    push_cast
    rw [Complex.exp_neg]
    field_simp [hrc, Complex.exp_ne_zero (r : ℂ)]
  rw [hfac, show Complex.I * (c * deriv (fun s ↦ u r s) t) =
      c * (Complex.I * deriv (fun s ↦ u r s) t) by ring, ← mul_sub]
  exact mul_right_inj' hc

end FirstOrderFactorization

section SmallRIndicialAnalysis

/-- Exact evaluation of `hydrogenRadialOp1` on a power ansatz `r ↦ a * r ^ α` for `0 < r`
(`eq:small_r`). -/
theorem hydrogenRadialOp1_rpow (a : ℂ) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    hydrogenRadialOp1 (fun r' ↦ a * ((r' ^ α : ℝ) : ℂ)) r =
      ((1 - α * (α - 1) / 2 : ℝ) : ℂ) * a * ((r ^ (α - 2) : ℝ) : ℂ) +
        a * ((-r ^ (α - 1) + r ^ α / 2 : ℝ) : ℂ) := by
  have hd1_ev : deriv (fun r' : ℝ ↦ a * ((r' ^ α : ℝ) : ℂ)) =ᶠ[nhds r]
      fun r' ↦ a * ((α * r' ^ (α - 1) : ℝ) : ℂ) := by
    filter_upwards [isOpen_lt continuous_zero continuous_id |>.mem_nhds hr] with r' hr'
    have h1 := (Real.hasDerivAt_rpow_const (Or.inl hr'.ne') (p := α)).ofReal_comp.const_mul a
    exact h1.deriv
  have hd2 : deriv (deriv (fun r' : ℝ ↦ a * ((r' ^ α : ℝ) : ℂ))) r =
      a * ((α * (α - 1) * r ^ (α - 2) : ℝ) : ℂ) := by
    rw [hd1_ev.deriv_eq]
    have h2 :=
      ((Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := α - 1)).const_mul α).ofReal_comp.const_mul
        a
    rw [h2.deriv, show α - 1 - 1 = α - 2 by ring]
    push_cast
    ring
  rw [hydrogenRadialOp1_apply, hd2]
  have h1 : r ^ α / r ^ 2 = r ^ (α - 2) := by
    rw [← Real.rpow_two r, ← Real.rpow_sub hr]
  have h2 : r ^ α / r = r ^ (α - 1) := by
    simpa [Real.rpow_one] using (Real.rpow_sub hr α 1).symm
  have hreal : -(1 / 2 : ℝ) * (α * (α - 1) * r ^ (α - 2)) +
      (-1 / r + 1 / r ^ 2 + 1 / 2) * r ^ α =
      (1 - α * (α - 1) / 2) * r ^ (α - 2) + (-r ^ (α - 1) + r ^ α / 2) := by
    calc
      -(1 / 2 : ℝ) * (α * (α - 1) * r ^ (α - 2)) + (-1 / r + 1 / r ^ 2 + 1 / 2) * r ^ α
        = -(1 / 2 : ℝ) * (α * (α - 1) * r ^ (α - 2)) - (r ^ α / r) + (r ^ α / r ^ 2) +
            r ^ α / 2 := by ring
      _ = -(1 / 2 : ℝ) * (α * (α - 1) * r ^ (α - 2)) - r ^ (α - 1) + r ^ (α - 2) +
            r ^ α / 2 := by rw [h1, h2]
      _ = (1 - α * (α - 1) / 2) * r ^ (α - 2) + (-r ^ (α - 1) + r ^ α / 2) := by ring
  have hcx := congrArg (fun x : ℝ ↦ a * (x : ℂ)) hreal
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow,
    mul_add, mul_assoc, mul_left_comm, mul_comm] using hcx

/-- The leading `r^(α - 2)` indicial coefficient of `hydrogenRadialOp1 (a * r^α)` vanishes
(for `a ≠ 0`) if and only if `α = 2` or `α = -1` (`TDLPT-revised_v2.tex`, Section 4.2.1,
line 884). -/
theorem small_r_indicial_coeff {a : ℂ} (ha : a ≠ 0) (α : ℝ) :
    ((1 - α * (α - 1) / 2 : ℝ) : ℂ) * a = 0 ↔ α = 2 ∨ α = -1 := by
  rw [mul_eq_zero, or_iff_left ha, Complex.ofReal_eq_zero]
  have hfac : 1 - α * (α - 1) / 2 = -(α - 2) * (α + 1) / 2 := by ring
  rw [hfac]
  constructor
  · intro h
    have hmul : (α - 2) * (α + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- Power functions `r ^ p` with `p ≤ -1` are not integrable on `(0, 1)`. -/
theorem not_integrableOn_rpow_Ioo_of_le_neg_one {p : ℝ} (hp : p ≤ -1) :
    ¬ IntegrableOn (fun r : ℝ ↦ r ^ p) (Set.Ioo (0 : ℝ) 1) := by
  intro hint
  let C : ℝ := ∫ r in Set.Ioo (0 : ℝ) 1, r ^ p
  let ε : ℝ := min (1 / 2) (Real.exp (-(|C| + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
  have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsub : Set.Ioo ε 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨hε_pos.trans hx.1, hx.2⟩
  have hint_sub : IntegrableOn (fun r : ℝ ↦ r ^ p) (Set.Ioo ε 1) := hint.mono_set hsub
  have hint_inv : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume ε 1 := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le hε_lt1.le] at hx
    exact continuousAt_inv₀ (hε_pos.trans_le hx.1).ne' |>.continuousWithinAt
  have hle_int : ∫ r in Set.Ioo ε 1, r⁻¹ ≤ ∫ r in Set.Ioo ε 1, r ^ p := by
    refine setIntegral_mono_on (hint_inv.1.mono_set Set.Ioo_subset_Ioc_self)
      hint_sub measurableSet_Ioo fun r hr ↦ ?_
    have hr_pos : 0 < r := hε_pos.trans hr.1
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr.2.le hp
  have hle_full : ∫ r in Set.Ioo ε 1, r ^ p ≤ C := by
    refine setIntegral_mono_set hint ?_ (ae_of_all _ fun _ hx ↦ hsub hx)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact Real.rpow_nonneg hr.1.le p
  have heval : ∫ r in Set.Ioo ε 1, r⁻¹ = -Real.log ε := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hε_lt1.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log) (fun x hx ↦ ?_) hint_inv]
    · simp
    · rw [Set.uIcc_of_le hε_lt1.le] at hx
      exact Real.hasDerivAt_log (hε_pos.trans_le hx.1).ne'
  have hlog : |C| + 1 ≤ -Real.log ε := by
    have hε_le : ε ≤ Real.exp (-(|C| + 1)) := min_le_right _ _
    have hlog_le : Real.log ε ≤ -(|C| + 1) := by
      rw [← Real.log_exp (-(|C| + 1))]
      exact Real.log_le_log hε_pos hε_le
    linarith
  have hC : -Real.log ε ≤ |C| := by
    calc
      -Real.log ε = ∫ r in Set.Ioo ε 1, r⁻¹ := heval.symm
      _ ≤ ∫ r in Set.Ioo ε 1, r ^ p := hle_int
      _ ≤ C := hle_full
      _ ≤ |C| := le_abs_self C
  linarith

/-- Weighted radial normalizability near `r = 0` selects `α = 2` over `α = -1`, justifying the
boundary condition `Φ₁,₁(0, t) = 0` (`eq:boundary`, `TDLPT-revised_v2.tex`, line 871). -/
theorem small_r_normalizable_selects_two {α : ℝ} (hα : α = 2 ∨ α = -1) :
    IntegrableOn
        (fun r : ℝ ↦ ((Real.exp r / r ^ 2) * r ^ α) ^ 2 * Real.exp (-2 * r) * r ^ 2)
        (Set.Ioo (0 : ℝ) 1) ↔
      α = 2 := by
  have heq : Set.EqOn
      (fun r : ℝ ↦ ((Real.exp r / r ^ 2) * r ^ α) ^ 2 * Real.exp (-2 * r) * r ^ 2)
      (fun r : ℝ ↦ r ^ (2 * α - 2)) (Set.Ioo (0 : ℝ) 1) := by
    intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    have hexp : Real.exp r ^ 2 * Real.exp (-2 * r) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      simp
    have hpow : r ^ (2 * α) = (r ^ α) ^ 2 := by
      rw [mul_comm, Real.rpow_mul hr.1.le, Real.rpow_two]
    calc
      ((Real.exp r / r ^ 2) * r ^ α) ^ 2 * Real.exp (-2 * r) * r ^ 2
        = (Real.exp r ^ 2 * Real.exp (-2 * r)) * ((r ^ α) ^ 2 * r ^ 2 / r ^ 4) := by ring
      _ = 1 * (r ^ (2 * α) / r ^ 2) := by
        rw [hexp, hpow]
        field_simp [hr0]
      _ = r ^ (2 * α - 2) := by
        rw [one_mul, ← Real.rpow_two r, ← Real.rpow_sub hr.1]
  rw [integrableOn_congr_fun heq measurableSet_Ioo]
  rcases hα with rfl | rfl
  · constructor
    · intro _; rfl
    · intro _
      have heq2 : Set.EqOn (fun r : ℝ ↦ r ^ (2 * (2 : ℝ) - 2)) (fun r : ℝ ↦ r ^ 2)
          (Set.Ioo (0 : ℝ) 1) := fun r _ ↦ by
        norm_num
      rw [integrableOn_congr_fun heq2 measurableSet_Ioo]
      exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
  · constructor
    · intro hint
      have heq4 : Set.EqOn (fun r : ℝ ↦ r ^ (2 * (-1 : ℝ) - 2)) (fun r : ℝ ↦ r ^ (-4 : ℝ))
          (Set.Ioo (0 : ℝ) 1) := fun r _ ↦ by norm_num
      rw [integrableOn_congr_fun heq4 measurableSet_Ioo] at hint
      exact absurd hint (not_integrableOn_rpow_Ioo_of_le_neg_one (by norm_num))
    · intro h; norm_num at h

/-- Full 3D `L²` normalizability on `Metric.ball 0 1` of the first-order wave-function perturbation
`ψ₀(x) * Φ₁(r, z, 0)` (including the `z` factor from `Phi1OfPhi11`) for `u(r, t) = a * r^α`
(`a ≠ 0`, `α ∈ {2, -1}`) selects `α = 2` over `α = -1`, justifying `Φ₁,₁(0, t) = 0`
(`TDLPT-revised_v2.tex`, Section 4.2.1, lines 871--885). -/
theorem small_r_3d_normalizable_selects_two {a : ℂ} (ha : a ≠ 0) {α : ℝ}
    (hα : α = 2 ∨ α = -1) :
    IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          ‖(hydrogenPsi0 x : ℂ) *
            Phi1OfPhi11 (fun r' _ ↦ a * ((r' ^ α : ℝ) : ℂ)) ‖x‖ (x 2) 0‖ ^ 2)
        (Metric.ball 0 1) ↔
      α = 2 := by
  let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    ‖(hydrogenPsi0 x : ℂ) *
      Phi1OfPhi11 (fun r' _ ↦ a * ((r' ^ α : ℝ) : ℂ)) ‖x‖ (x 2) 0‖ ^ 2
  rcases hα with rfl | rfl
  · refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
    have hF_eq : F = fun x : EuclideanSpace ℝ (Fin 3) ↦ (‖a‖ ^ 2 / Real.pi) * x 2 ^ 2 := by
      funext x
      dsimp only [F]
      by_cases hx : x = 0
      · simp [hx]
      · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        have hnx_c : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnx
        have hpow2 : (‖x‖ ^ (2 : ℝ) : ℝ) = ‖x‖ ^ 2 := Real.rpow_two ‖x‖
        have hprod : (hydrogenPsi0 x : ℂ) *
            Phi1OfPhi11 (fun r' _ ↦ a * ((r' ^ (2 : ℝ) : ℝ) : ℂ)) ‖x‖ (x 2) 0 =
            a * ((x 2 / Real.sqrt Real.pi : ℝ) : ℂ) := by
          rw [hydrogenPsi0_apply, Phi1OfPhi11_apply, hpow2]
          have hexp_c : Complex.exp (-(‖x‖ : ℂ)) * Complex.exp (‖x‖ : ℂ) = 1 := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
          push_cast [Complex.ofReal_exp]
          calc
            Complex.exp (-(‖x‖ : ℂ)) / (Real.sqrt Real.pi : ℂ) *
                ((x 2 : ℂ) * Complex.exp (‖x‖ : ℂ) / (‖x‖ : ℂ) ^ 2 *
                  (a * (‖x‖ : ℂ) ^ 2))
              = a * ((x 2 : ℂ) / (Real.sqrt Real.pi : ℂ)) *
                  (Complex.exp (-(‖x‖ : ℂ)) * Complex.exp (‖x‖ : ℂ)) *
                  ((‖x‖ : ℂ) ^ 2 / (‖x‖ : ℂ) ^ 2) := by ring
            _ = a * ((x 2 : ℂ) / (Real.sqrt Real.pi : ℂ)) := by
                rw [hexp_c, div_self (pow_ne_zero 2 hnx_c), mul_one, mul_one]
        rw [hprod, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
          Real.sq_sqrt Real.pi_pos.le]
        ring
    change IntegrableOn F (Metric.ball 0 1)
    rw [hF_eq]
    have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ ‖a‖ ^ 2 / Real.pi)
        (Metric.ball 0 1) :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    refine hconst_int.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hnx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hx2_le : |x 2| ≤ 1 := (PiLp.norm_apply_le x 2).trans hnx1.le
    have hnn : 0 ≤ (‖a‖ ^ 2 / Real.pi) * x 2 ^ 2 := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hx2_sq : x 2 ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_abs (x 2), abs_nonneg (x 2), hx2_le]
    calc
      (‖a‖ ^ 2 / Real.pi) * x 2 ^ 2 ≤ (‖a‖ ^ 2 / Real.pi) * 1 ^ 2 := by gcongr
      _ = ‖a‖ ^ 2 / Real.pi := by ring
  · refine ⟨fun hint ↦ ?_, fun h ↦ by norm_num at h⟩
    exfalso
    let C : ℝ := ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, F x
    let K : ℝ := 4 * ‖a‖ ^ 2 / 3
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hK_pos : 0 < K := by positivity
    let ε : ℝ := min (1 / 2) (1 / (2 + 2 * |C| / K))
    have hε_pos : 0 < ε := by positivity
    have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let A : Set (EuclideanSpace ℝ (Fin 3)) := {x | ε < ‖x‖ ∧ ‖x‖ < 1}
    have hA_open : IsOpen A :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hA_meas : MeasurableSet A := hA_open.measurableSet
    have hA_sub : A ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x hx ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hx.2
    have hGε_int : Integrable (A.indicator F) :=
      (integrable_indicator_iff hA_meas).mpr (hint.mono_set hA_sub)
    have hG_int : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator F) :=
      (integrable_indicator_iff measurableSet_ball).mpr hint
    have hle_C : ∫ x : EuclideanSpace ℝ (Fin 3), A.indicator F x ≤ C := by
      have hle_pt : ∀ x, A.indicator F x ≤
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator F x := fun x ↦ by
        by_cases hx : x ∈ A
        · simp [hx, hA_sub hx]
        · rw [Set.indicator_of_notMem hx]
          exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
      calc
        ∫ x, A.indicator F x
          ≤ ∫ x, (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator F x :=
            integral_mono hGε_int hG_int hle_pt
        _ = C := integral_indicator measurableSet_ball
    have hhyb : ∫ x : EuclideanSpace ℝ (Fin 3), A.indicator F x = K * (ε⁻¹ - 1) := by
      rw [integral_euclidean3_eq_hybrid hGε_int]
      have hinner_r : ∀ r : ℝ, 0 < r →
          (∫ φ in Set.Ioo (-Real.pi) Real.pi,
            ∫ z in Set.Ioo (-r) r, r • (A.indicator F (hybridToCart r φ z))) =
            (Set.Ioo ε 1).indicator (fun r' ↦ K * (r' ^ 2)⁻¹) r := by
        intro r hr
        by_cases hr_mem : r ∈ Set.Ioo ε 1
        · rw [Set.indicator_of_mem hr_mem]
          have hconst : ∀ φ ∈ Set.Ioo (-Real.pi) Real.pi,
              (∫ z in Set.Ioo (-r) r, r • (A.indicator F (hybridToCart r φ z))) =
                (2 * ‖a‖ ^ 2 / (3 * Real.pi)) * (r ^ 2)⁻¹ := by
            intro φ _
            have hz_eq : Set.EqOn
                (fun z ↦ r • (A.indicator F (hybridToCart r φ z)))
                (fun z ↦ (‖a‖ ^ 2 / (Real.pi * r ^ 5)) * z ^ 2) (Set.Ioo (-r) r) := by
              intro z hz
              have hnorm : ‖hybridToCart r φ z‖ = r := norm_hybridToCart (abs_lt.mpr hz).le
              have hxA : hybridToCart r φ z ∈ A := by
                simp only [A, Set.mem_ofPred_eq, hnorm]
                exact hr_mem
              dsimp only
              rw [smul_eq_mul, Set.indicator_of_mem hxA]
              dsimp only [F]
              rw [hydrogenPsi0_apply, Phi1OfPhi11_apply, hnorm, hybridToCart_apply_two,
                Real.rpow_neg_one]
              have hr_ne : r ≠ 0 := hr.ne'
              have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
              have hprod : ((Real.exp (-r) / Real.sqrt Real.pi : ℝ) : ℂ) *
                  (((z : ℂ) * Complex.exp (r : ℂ) / ((r ^ 2 : ℝ) : ℂ)) *
                    (a * ((r⁻¹ : ℝ) : ℂ))) =
                  a * ((z / (Real.sqrt Real.pi * r ^ 3) : ℝ) : ℂ) := by
                have hexp_c : Complex.exp (-(r : ℂ)) * Complex.exp (r : ℂ) = 1 := by
                  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
                push_cast [Complex.ofReal_exp]
                calc
                  Complex.exp (-(r : ℂ)) / (Real.sqrt Real.pi : ℂ) *
                      ((z : ℂ) * Complex.exp (r : ℂ) / (r : ℂ) ^ 2 * (a * (r : ℂ)⁻¹))
                    = a * ((z : ℂ) / ((Real.sqrt Real.pi : ℂ) * (r : ℂ) ^ 3)) *
                        (Complex.exp (-(r : ℂ)) * Complex.exp (r : ℂ)) := by
                      field_simp [hrc]
                  _ = a * ((z : ℂ) / ((Real.sqrt Real.pi : ℂ) * (r : ℂ) ^ 3)) := by
                      rw [hexp_c, mul_one]
              rw [hprod, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
                mul_pow, Real.sq_sqrt Real.pi_pos.le]
              field_simp [hr_ne, Real.pi_ne_zero]
            rw [setIntegral_congr_fun measurableSet_Ioo hz_eq, integral_const_mul,
              setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith),
              integral_pow]
            field_simp [Real.pi_ne_zero, hr.ne']
            ring
          rw [setIntegral_congr_fun measurableSet_Ioo hconst, setIntegral_const, smul_eq_mul,
            Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
          dsimp only [K]
          field_simp [Real.pi_ne_zero]
          ring
        · rw [Set.indicator_of_notMem hr_mem]
          have hφ : ∀ φ ∈ Set.Ioo (-Real.pi) Real.pi,
              (∫ z in Set.Ioo (-r) r, r • (A.indicator F (hybridToCart r φ z))) = 0 := by
            intro φ _
            have hz_zero : Set.EqOn
                (fun z ↦ r • (A.indicator F (hybridToCart r φ z)))
                (fun _ ↦ 0) (Set.Ioo (-r) r) := by
              intro z hz
              have hnorm : ‖hybridToCart r φ z‖ = r := norm_hybridToCart (abs_lt.mpr hz).le
              have hx_nmem : hybridToCart r φ z ∉ A := by
                simp only [A, Set.mem_ofPred_eq, hnorm]
                exact hr_mem
              dsimp only
              rw [Set.indicator_of_notMem hx_nmem, smul_zero]
            rw [setIntegral_congr_fun measurableSet_Ioo hz_zero, MeasureTheory.integral_zero]
          rw [setIntegral_congr_fun measurableSet_Ioo hφ, MeasureTheory.integral_zero]
      have hint_rpow : IntervalIntegrable (fun r' : ℝ ↦ (r' ^ 2)⁻¹) volume ε 1 := by
        apply ContinuousOn.intervalIntegrable
        intro x hx
        rw [Set.uIcc_of_le hε_lt1.le] at hx
        exact ((continuousAt_id.pow 2).inv₀
          (pow_ne_zero 2 (hε_pos.trans_le hx.1).ne')).continuousWithinAt
      have heval : ∫ r in Set.Ioo ε 1, (r ^ 2)⁻¹ = ε⁻¹ - 1 := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hε_lt1.le]
        have hd : ∀ x ∈ Set.uIcc ε 1, HasDerivAt (fun s : ℝ ↦ -s⁻¹) (x ^ 2)⁻¹ x := by
          intro x hx
          rw [Set.uIcc_of_le hε_lt1.le] at hx
          have hx0 : x ≠ 0 := (hε_pos.trans_le hx.1).ne'
          exact ((hasDerivAt_inv hx0).neg).congr_deriv (neg_neg _)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_rpow]
        ring
      have hsub_ioi : Set.Ioo ε 1 ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ hε_pos.trans hx.1
      rw [setIntegral_congr_fun measurableSet_Ioi hinner_r,
        setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr hsub_ioi, integral_const_mul, heval]
    have hbig : C < K * (ε⁻¹ - 1) := by
      have hε_le : ε ≤ (2 + 2 * |C| / K)⁻¹ :=
        (min_le_right _ _).trans_eq (one_div _)
      have hden_pos : 0 < 2 + 2 * |C| / K := by positivity
      have hinv : 2 + 2 * |C| / K ≤ ε⁻¹ := (le_inv_comm₀ hε_pos hden_pos).mp hε_le
      have hdiff : 1 + 2 * |C| / K ≤ ε⁻¹ - 1 := by linarith
      have hmul : K + 2 * |C| ≤ K * (ε⁻¹ - 1) := by
        calc
          K + 2 * |C| = K * (1 + 2 * |C| / K) := by field_simp [hK_pos.ne']
          _ ≤ K * (ε⁻¹ - 1) := mul_le_mul_of_nonneg_left hdiff hK_pos.le
      linarith [le_abs_self C, abs_nonneg C]
    linarith

end SmallRIndicialAnalysis

end Papers.arxiv_2604_14812
