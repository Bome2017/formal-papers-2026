module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Polynomial

/-!
# Heat Equation Core: Nulltemperature Predicate and Complexified Heat Kernel

This module provides the foundational definitions and $C^\infty$ gluing infrastructure for the
heat-equation subsection of Section 6 (`sec_ghosts`, L1105–1144) of Fontinha–Buescu–Ramalho
(`arXiv:2604.04162`):
- `IsNulltemperature`: $C^\infty$ solutions to $\partial_t H = \partial_x^2 H$ on
  $\mathbb{R} \times [0, +\infty)$ with $H(x, 0) = 0$ (`eq:cauchy`),
- `heatKernelK`: complexified heat kernel and its spatial/temporal derivatives,
- `IsLocalHeatFamily` and `isNulltemperature_of_local_heat_family`: gluing across $t = 0$.

All theorems use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

/-! ### Nulltemperature Functions (`eq:cauchy`) -/

/-- A function $H : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$ is a *nulltemperature function*
if it is $C^\infty$-smooth on $\mathbb{R} \times [0, +\infty)$, satisfies the heat equation
$\partial_t H(x, t) = \partial_x^2 H(x, t)$ for all $(x, t) \in \mathbb{R} \times [0, +\infty)$,
and vanishes at $t = 0$ (`eq:cauchy`). -/
def IsNulltemperature (H : ℝ → ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ H p.1 p.2) (Set.univ ×ˢ Set.Ici (0 : ℝ)) ∧
    (∀ x : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
      derivWithin (fun τ : ℝ ↦ H x τ) (Set.Ici 0) t =
        iteratedDeriv 2 (fun ξ : ℝ ↦ H ξ t) x) ∧
    ∀ x : ℝ, H x 0 = 0

/-- Function-level unfolding of `IsNulltemperature`. -/
theorem isNulltemperature_def :
    IsNulltemperature = fun H : ℝ → ℝ → ℂ ↦
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ H p.1 p.2) (Set.univ ×ˢ Set.Ici (0 : ℝ)) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
          derivWithin (fun τ : ℝ ↦ H x τ) (Set.Ici 0) t =
            iteratedDeriv 2 (fun ξ : ℝ ↦ H ξ t) x) ∧
        ∀ x : ℝ, H x 0 = 0 := by
  unfold IsNulltemperature; rfl

/-- Pointwise characterization of `IsNulltemperature`. -/
@[simp, grind =]
theorem isNulltemperature_iff (H : ℝ → ℝ → ℂ) :
    IsNulltemperature H ↔
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ H p.1 p.2) (Set.univ ×ˢ Set.Ici (0 : ℝ)) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Ici (0 : ℝ),
          derivWithin (fun τ : ℝ ↦ H x τ) (Set.Ici 0) t =
            iteratedDeriv 2 (fun ξ : ℝ ↦ H ξ t) x) ∧
        ∀ x : ℝ, H x 0 = 0 := Iff.rfl

/-! ### Shared Heat Kernel Differentiation and Gluing Across `t = 0` -/

private noncomputable def heatDxMap : ℂ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℂ) :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.fst ℝ ℝ ℝ)
private noncomputable def heatDtMap : ℂ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℂ) :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma smul_heatDxMap (a c : ℂ) : a • heatDxMap c = heatDxMap (a * c) :=
  ContinuousLinearMap.ext fun _ ↦ by
    simp [heatDxMap, ContinuousLinearMap.smulRightL_apply_apply, Complex.real_smul]; ring

private lemma smul_heatDtMap (a c : ℂ) : a • heatDtMap c = heatDtMap (a * c) :=
  ContinuousLinearMap.ext fun _ ↦ by
    simp [heatDtMap, ContinuousLinearMap.smulRightL_apply_apply, Complex.real_smul]; ring

private lemma norm_heatDxMap_add_heatDtMap_le (c₁ c₂ : ℂ) :
    ‖heatDxMap c₁ + heatDtMap c₂‖ ≤ ‖c₁‖ + ‖c₂‖ :=
  have hb (L : ℝ × ℝ →L[ℝ] ℝ) (hL : ∀ v, ‖L v‖ ≤ ‖v‖) (c : ℂ) :
      ‖ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ L c‖ ≤ ‖c‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
      simp only [ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
        Complex.real_smul, norm_mul, Complex.norm_real]
      exact (mul_le_mul_of_nonneg_right (hL v) (norm_nonneg c)).trans_eq (mul_comm _ _)
  (norm_add_le _ _).trans (add_le_add (hb _ norm_fst_le c₁) (hb _ norm_snd_le c₂))

private noncomputable def cPoly (c : ℂ) : Polynomial (Polynomial ℂ) :=
  Polynomial.C (Polynomial.C c)
private noncomputable def tPoly : Polynomial (Polynomial ℂ) := Polynomial.C Polynomial.X
private noncomputable def heatPolyDt (P : Polynomial (Polynomial ℂ)) :
    Polynomial (Polynomial ℂ) := ∑ i ∈ P.support, Polynomial.monomial i (P.coeff i).derivative

private lemma coeff_heatPolyDt (P : Polynomial (Polynomial ℂ)) (k : ℕ) :
    (heatPolyDt P).coeff k = (P.coeff k).derivative := by
  classical
  simp only [heatPolyDt, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with h <;> [rfl; rw [not_not.1 h, Polynomial.derivative_zero]]

private lemma heatPolyDt_C_mul (c : Polynomial ℂ) (P : Polynomial (Polynomial ℂ)) :
    heatPolyDt (Polynomial.C c * P) =
      Polynomial.C c.derivative * P + Polynomial.C c * heatPolyDt P := by
  ext k; simp [coeff_heatPolyDt, Polynomial.derivative_mul]

private noncomputable def heatPoly : ℕ → Polynomial (Polynomial ℂ)
  | 0 => 1
  | m + 1 => cPoly Complex.I * tPoly * (heatPoly m).derivative +
      cPoly (Complex.I / 2) * Polynomial.X * heatPoly m

private lemma heatPoly_succ_succ (m : ℕ) :
    heatPoly (m + 2) = cPoly (-(m + 1 / 2 : ℂ)) * tPoly * heatPoly m -
      cPoly (1 / 4 : ℂ) * Polynomial.X ^ 2 * heatPoly m +
      tPoly ^ 2 * heatPolyDt (heatPoly m) := by
  have hdt_add {P Q} : heatPolyDt (P + Q) = heatPolyDt P + heatPolyDt Q := by
    ext k; simp [coeff_heatPolyDt]
  have hdt_X {P} : heatPolyDt (Polynomial.X * P) = Polynomial.X * heatPolyDt P := by
    ext k; cases k <;> simp [coeff_heatPolyDt]
  have hdt_der {P} : heatPolyDt P.derivative = (heatPolyDt P).derivative := by
    ext k; simp [coeff_heatPolyDt, Polynomial.coeff_derivative]
  induction m with
  | zero =>
    have hI : cPoly Complex.I * cPoly (Complex.I / 2) = cPoly (-(1 / 2 : ℂ)) := by
      simp only [cPoly, ← Polynomial.C_mul]; congr 2; rw [mul_div_assoc', Complex.I_mul_I]; ring
    have hh : cPoly (Complex.I / 2) * cPoly (Complex.I / 2) = -cPoly (1 / 4 : ℂ) := by
      simp only [cPoly, ← Polynomial.C_mul, ← Polynomial.C_neg]; congr 2
      rw [div_mul_div_comm, Complex.I_mul_I]; ring
    have hd1 : heatPolyDt (1 : Polynomial (Polynomial ℂ)) = 0 := by
      ext k n; rw [coeff_heatPolyDt, Polynomial.coeff_one]; split_ifs <;> simp
    rw [show heatPoly 2 = cPoly Complex.I * tPoly * cPoly (Complex.I / 2) +
        cPoly (Complex.I / 2) * Polynomial.X * (cPoly (Complex.I / 2) * Polynomial.X) from by
          simp [heatPoly, cPoly],
      show heatPoly 0 = 1 from rfl, hd1, mul_zero, add_zero, Nat.cast_zero, zero_add]
    linear_combination Polynomial.X ^ 2 * hh + tPoly * hI
  | succ m ih =>
    have hdt_step : heatPolyDt (heatPoly (m + 1)) = cPoly Complex.I * (heatPoly m).derivative +
        cPoly Complex.I * tPoly * (heatPolyDt (heatPoly m)).derivative +
        cPoly (Complex.I / 2) * Polynomial.X * heatPolyDt (heatPoly m) := by
      rw [heatPoly, hdt_add, mul_assoc (cPoly Complex.I), mul_assoc (cPoly (Complex.I / 2))]
      simp only [cPoly, tPoly, heatPolyDt_C_mul, Polynomial.derivative_C, Polynomial.C_0,
        zero_mul, zero_add, Polynomial.derivative_X, Polynomial.C_1, one_mul, hdt_der, hdt_X]
      ring
    have h14 : cPoly (1 / 4 : ℂ) * (2 : Polynomial (Polynomial ℂ)) = cPoly (1 / 2 : ℂ) := by
      simp only [cPoly, ← Polynomial.C_ofNat, ← Polynomial.C_mul]; congr 2; norm_num
    have hder : (heatPoly (m + 2)).derivative =
        cPoly (-(m + 1 / 2 : ℂ)) * tPoly * (heatPoly m).derivative -
          (cPoly (1 / 2 : ℂ) * Polynomial.X * heatPoly m +
            cPoly (1 / 4 : ℂ) * Polynomial.X ^ 2 * (heatPoly m).derivative) +
          tPoly ^ 2 * (heatPolyDt (heatPoly m)).derivative := by
      rw [ih, Polynomial.derivative_add, Polynomial.derivative_sub,
        show (tPoly ^ 2 * heatPolyDt (heatPoly m)).derivative =
          tPoly ^ 2 * (heatPolyDt (heatPoly m)).derivative from by
            rw [tPoly, ← Polynomial.C_pow, Polynomial.derivative_C_mul]]
      simp only [cPoly, tPoly, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
        zero_add, Polynomial.derivative_X_pow, Nat.cast_ofNat, Polynomial.C_ofNat]
      dsimp only [cPoly] at h14
      linear_combination -(Polynomial.X * heatPoly m) * h14
    change cPoly Complex.I * tPoly * (heatPoly (m + 2)).derivative +
        cPoly (Complex.I / 2) * Polynomial.X * heatPoly (m + 2) = _
    rw [hder, ih, hdt_step, heatPoly,
      show cPoly (-((m + 1 : ℕ) + 1 / 2 : ℂ)) = cPoly (-(m + 1 / 2 : ℂ)) - 1 from by
        simp [cPoly]; ring,
      show cPoly (Complex.I / 2) = cPoly Complex.I * cPoly (1 / 2 : ℂ) from by
        simp only [cPoly, ← Polynomial.C_mul]; congr 2; ring]; ring

private noncomputable def heatPolyEval (P : Polynomial (Polynomial ℂ)) (z t : ℂ) : ℂ :=
  (P.map (Polynomial.evalRingHom t)).eval z

private lemma heatPolyEval_eq_sum (P : Polynomial (Polynomial ℂ)) (z t : ℂ) :
    heatPolyEval P z t = ∑ i ∈ P.support, (P.coeff i).eval t * z ^ i := by
  rw [heatPolyEval, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]; rfl

private lemma hasFDerivAt_zVar (s : ℂ) (x t : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ s + (p.1 : ℂ) * Complex.I) (heatDxMap Complex.I) (x, t) :=
  (((Complex.ofRealCLM.hasFDerivAt.comp (x, t)
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).mul_const Complex.I).const_add s).congr_fderiv <|
    ContinuousLinearMap.ext fun _ ↦ by
      simp [heatDxMap, ContinuousLinearMap.smulRightL_apply_apply, Complex.real_smul, mul_comm]

private lemma hasFDerivAt_heatPolyEval (P : Polynomial (Polynomial ℂ)) (s : ℂ) (x t : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ heatPolyEval P (s + (p.1 : ℂ) * Complex.I) (p.2 : ℂ))
      (heatDxMap (Complex.I * heatPolyEval P.derivative (s + (x : ℂ) * Complex.I) (t : ℂ)) +
        heatDtMap (heatPolyEval (heatPolyDt P) (s + (x : ℂ) * Complex.I) (t : ℂ))) (x, t) := by
  let z : ℝ × ℝ → ℂ := fun p ↦ s + (p.1 : ℂ) * Complex.I; let z₀ : ℂ := z (x, t)
  have htVar : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) (heatDtMap 1) (x, t) :=
    (Complex.ofRealCLM.hasFDerivAt.comp (x, t)
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv <| ContinuousLinearMap.ext fun _ ↦
        by simp [heatDtMap, ContinuousLinearMap.smulRightL_apply_apply, Complex.real_smul]
  have hterm (i : ℕ) (_ : i ∈ P.support) : HasFDerivAt
      (fun p : ℝ × ℝ ↦ (P.coeff i).eval (p.2 : ℂ) * (z p) ^ i)
      (heatDxMap (Complex.I * ((P.coeff i).eval (t : ℂ) * ((i : ℂ) * z₀ ^ (i - 1)))) +
        heatDtMap ((P.coeff i).derivative.eval (t : ℂ) * z₀ ^ i)) (x, t) := by
    have hc := ((P.coeff i).hasDerivAt (t : ℂ)).comp_hasFDerivAt (x, t) htVar
    have hp := (hasDerivAt_pow i z₀).comp_hasFDerivAt (x, t) (hasFDerivAt_zVar s x t)
    rw [smul_heatDtMap, mul_one] at hc; rw [smul_heatDxMap] at hp
    have hm := hc.mul hp; rw [smul_heatDxMap, smul_heatDtMap] at hm
    exact hm.congr_fderiv <| congrArg₂ (· + ·)
      (congrArg heatDxMap (by dsimp only [Function.comp_def, z]; ring))
      (congrArg heatDtMap (by dsimp only [Function.comp_def, z]; ring))
  have hx_sum : ∑ i ∈ P.support, (P.coeff i).eval (t : ℂ) * ((i : ℂ) * z₀ ^ (i - 1)) =
      heatPolyEval P.derivative z₀ (t : ℂ) := by
    have h1 : HasDerivAt (fun w ↦ ∑ i ∈ P.support, (P.coeff i).eval (t : ℂ) * w ^ i)
        (∑ i ∈ P.support, (P.coeff i).eval (t : ℂ) * ((i : ℂ) * z₀ ^ (i - 1))) z₀ :=
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pow i z₀).const_mul _
    have h2 : HasDerivAt (fun w ↦ heatPolyEval P w (t : ℂ))
        (heatPolyEval P.derivative z₀ (t : ℂ)) z₀ := by
      simpa only [heatPolyEval, Polynomial.derivative_map] using
        (P.map (Polynomial.evalRingHom (t : ℂ))).hasDerivAt z₀
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦
      heatPolyEval_eq_sum P w (t : ℂ))).unique h2
  have hdt_eval : heatPolyEval (heatPolyDt P) z₀ (t : ℂ) =
      ∑ i ∈ P.support, (P.coeff i).derivative.eval (t : ℂ) * z₀ ^ i := by
    rw [heatPolyDt, heatPolyEval, Polynomial.map_sum]
    change (Polynomial.evalRingHom z₀) _ = _; rw [map_sum]; simp [Polynomial.coe_evalRingHom]
  rw [show (fun p : ℝ × ℝ ↦ heatPolyEval P (z p) (p.2 : ℂ)) = fun p : ℝ × ℝ ↦
      ∑ i ∈ P.support, (P.coeff i).eval (p.2 : ℂ) * (z p) ^ i from
      funext fun p ↦ heatPolyEval_eq_sum P (z p) (p.2 : ℂ)]
  convert HasFDerivAt.fun_sum hterm using 1
  rw [Finset.sum_add_distrib, ← map_sum heatDxMap, ← map_sum heatDtMap, ← hx_sum, Finset.mul_sum,
    hdt_eval]

/-- $m$-th spatial derivative of the complexified heat kernel evaluated at $(s, x, t)$. -/
noncomputable def heatKernelK (m : ℕ) (s : ℂ) (x t : ℝ) : ℂ :=
  (Real.sqrt (4 * Real.pi * t) : ℂ)⁻¹ * ((t : ℂ) ^ m)⁻¹ *
    heatPolyEval (heatPoly m) (s + (x : ℂ) * Complex.I) (t : ℂ) *
    Complex.exp ((s + (x : ℂ) * Complex.I) ^ 2 / (4 * (t : ℂ)))

private lemma hasFDerivAt_heatKernelK (s : ℂ) (m : ℕ) {x t : ℝ} (ht : 0 < t) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ heatKernelK m s p.1 p.2)
      (heatDxMap (heatKernelK (m + 1) s x t) + heatDtMap (heatKernelK (m + 2) s x t)) (x, t) := by
  let z : ℝ × ℝ → ℂ := fun p ↦ s + (p.1 : ℂ) * Complex.I; let z₀ := z (x, t)
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have h4pit : 0 < 4 * Real.pi * t := by positivity
  have hsqrt_ne : (Real.sqrt (4 * Real.pi * t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h4pit).ne'
  have hsnd {f : ℝ → ℂ} {d : ℂ} (hf : HasDerivAt f d t) :
      HasFDerivAt (fun p : ℝ × ℝ ↦ f p.2) (heatDtMap d) (x, t) :=
    (hf.hasFDerivAt.comp (x, t) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by
        simp [heatDtMap, ContinuousLinearMap.smulRightL_apply_apply, Complex.real_smul, mul_comm])
  have h1inv : HasDerivAt (fun τ : ℝ ↦ (Real.sqrt (4 * Real.pi * τ) : ℂ)⁻¹)
      (-(1 / 2 : ℂ) * (Real.sqrt (4 * Real.pi * t) : ℂ)⁻¹ * (t : ℂ)⁻¹) t := by
    refine (((hasDerivAt_id' t).const_mul (4 * Real.pi)).sqrt h4pit.ne' |>.ofReal_comp.inv
      hsqrt_ne).congr_deriv ?_
    have hsq : (Real.sqrt (4 * Real.pi * t) : ℂ) ^ 2 = (4 * Real.pi * t : ℂ) := by
      norm_cast; exact Real.sq_sqrt h4pit.le
    push_cast; rw [hsq]; field_simp [hsqrt_ne, ht_ne, Real.pi_ne_zero]
  have h2inv : HasDerivAt (fun τ : ℝ ↦ ((τ : ℂ) ^ m)⁻¹)
      (-(m : ℂ) * ((t : ℂ) ^ (m + 1))⁻¹) t := by
    rcases m with _ | m
    · simpa using hasDerivAt_const t (1 : ℂ)
    · refine ((hasDerivAt_pow (m + 1) (t : ℂ)).comp_ofReal.inv
        (pow_ne_zero (m + 1) ht_ne)).congr_deriv ?_; push_cast [pow_succ]; field_simp [ht_ne]
  have hA := hsnd (show HasDerivAt
      (fun τ : ℝ ↦ (Real.sqrt (4 * Real.pi * τ) : ℂ)⁻¹ * ((τ : ℂ) ^ m)⁻¹)
      (-((m : ℂ) + 1 / 2) * ((Real.sqrt (4 * Real.pi * t) : ℂ)⁻¹ * ((t : ℂ) ^ (m + 1))⁻¹))
      t from by convert h1inv.mul h2inv using 1; rw [pow_succ (t : ℂ) m]; ring)
  have hE : HasFDerivAt (fun p : ℝ × ℝ ↦ Complex.exp ((z p) ^ 2 / (4 * (p.2 : ℂ))))
      (heatDxMap (Complex.exp (z₀ ^ 2 / (4 * (t : ℂ))) * (Complex.I * z₀ / (2 * (t : ℂ)))) +
        heatDtMap (Complex.exp (z₀ ^ 2 / (4 * (t : ℂ))) * (-z₀ ^ 2 / (4 * (t : ℂ) ^ 2))))
      (x, t) := by
    have hz2 := (hasDerivAt_pow 2 z₀).comp_hasFDerivAt (x, t) (hasFDerivAt_zVar s x t)
    rw [smul_heatDxMap] at hz2
    have h4t := hsnd (show HasDerivAt (fun τ : ℝ ↦ (4 * (τ : ℂ))⁻¹)
        (-(4 * (t : ℂ) ^ 2)⁻¹) t from by
      refine ((hasDerivAt_inv (mul_ne_zero (by norm_num) ht_ne)).comp t
        (Complex.ofRealCLM.hasDerivAt.const_mul 4)).congr_deriv ?_; simp; field_simp [ht_ne])
    have hm := ((hz2.mul h4t).cexp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    simp only [smul_heatDxMap, smul_heatDtMap, smul_add] at hm
    refine hm.congr_fderiv ?_; rw [add_comm (heatDtMap _)]
    refine congrArg₂ (· + ·) (congrArg heatDxMap ?_) (congrArg heatDtMap ?_)
    · simp only [Pi.mul_apply, Function.comp_def, z₀, z, ← div_eq_mul_inv]
      norm_num; field_simp [ht_ne]; ring
    · simp only [Pi.mul_apply, Function.comp_def, z₀, z, ← div_eq_mul_inv]
      norm_num; field_simp [ht_ne]
  have hprod := (hA.mul (hasFDerivAt_heatPolyEval (heatPoly m) s x t)).mul hE
  simp only [smul_add, smul_heatDxMap, smul_heatDtMap] at hprod
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  rw [show ∀ x₁ t₁ x₂ t₂ t₃ : ℂ,
      (heatDxMap x₁ + heatDtMap t₁) + ((heatDxMap x₂ + heatDtMap t₂) + heatDtMap t₃) =
        heatDxMap (x₁ + x₂) + heatDtMap (t₁ + (t₂ + t₃)) from fun _ _ _ _ _ ↦ by
      simp only [map_add]; abel]
  refine congrArg₂ (· + ·) (congrArg heatDxMap ?_) (congrArg heatDtMap ?_)
  · rw [heatKernelK, heatPoly]
    simp only [heatPolyEval, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, cPoly, tPoly, Polynomial.coe_evalRingHom, Pi.mul_apply, z, z₀,
      pow_succ (t : ℂ) m]; field_simp [hsqrt_ne, ht_ne]; ring
  · rw [heatKernelK, heatPoly_succ_succ]
    simp only [heatPolyEval, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, cPoly, tPoly, Polynomial.coe_evalRingHom, Pi.mul_apply, z, z₀,
      pow_succ (t : ℂ) (m + 1), pow_succ (t : ℂ) m]; field_simp [hsqrt_ne, ht_ne]; ring

private lemma norm_heatKernelK_le (m : ℕ) {T α : ℝ} (hT : 0 < T) (hα : 0 < α) :
    ∃ C > 0, ∃ d : ℕ, ∀ (s : ℂ) (x : ℝ) {t : ℝ}, 0 < t → t ≤ T →
      ((s + (x : ℂ) * Complex.I) ^ 2).re ≤ -α → ‖heatKernelK m s x t‖ ≤
        C * (1 + ‖s‖ + |x|) ^ d * (Real.sqrt t)⁻¹ * t⁻¹ ^ m * Real.exp (-α / (8 * t)) *
          Real.exp (((s + (x : ℂ) * Complex.I) ^ 2).re / (8 * T)) := by
  let P := heatPoly m
  let Cc : ℕ → ℝ := fun i ↦ ∑ j ∈ (P.coeff i).support, ‖(P.coeff i).coeff j‖ * T ^ j
  let Cp : ℝ := (∑ i ∈ P.support, Cc i) + 1
  refine ⟨(Real.sqrt (4 * Real.pi))⁻¹ * Cp, by positivity, P.natDegree,
    fun s x t ht0 htT hre ↦ ?_⟩
  have h1z : 1 ≤ 1 + ‖s‖ + |x| := by linarith [norm_nonneg s, abs_nonneg x]
  have hzn : ‖s + (x : ℂ) * Complex.I‖ ≤ 1 + ‖s‖ + |x| := (norm_add_le _ _).trans (by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; linarith)
  have hP_bd : ‖heatPolyEval P (s + (x : ℂ) * Complex.I) (t : ℂ)‖ ≤
      Cp * (1 + ‖s‖ + |x|) ^ P.natDegree := by
    rw [heatPolyEval_eq_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun i ↦ Cc i * (1 + ‖s‖ + |x|) ^ P.natDegree) fun i hi ↦ ?_).trans ?_)
    · rw [norm_mul, norm_pow, Polynomial.eval_eq_sum]
      have hci : ‖∑ j ∈ (P.coeff i).support, (P.coeff i).coeff j * (t : ℂ) ^ j‖ ≤ Cc i :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0.le]
          gcongr)
      exact mul_le_mul hci ((pow_le_pow_left₀ (norm_nonneg _) hzn i).trans
        (pow_le_pow_right₀ h1z (Polynomial.le_natDegree_of_mem_supp i hi)))
        (pow_nonneg (norm_nonneg _) _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    · rw [← Finset.sum_mul]; gcongr; linarith
  let r : ℝ := ((s + (x : ℂ) * Complex.I) ^ 2).re
  have h2 : r / (8 * t) ≤ r / (8 * T) := by
    have hd := div_le_div_of_nonneg_left (by linarith : 0 ≤ -r) (by positivity)
      (mul_le_mul_of_nonneg_left htT (by positivity) : 8 * t ≤ 8 * T)
    rw [neg_div, neg_div] at hd; linarith
  have hexp_split : r / (4 * t) ≤ -α / (8 * t) + r / (8 * T) := by
    have h1 : r / (8 * t) ≤ -α / (8 * t) := by gcongr
    linarith [show r / (4 * t) = r / (8 * t) + r / (8 * t) by ring]
  have hexp_re : ((s + (x : ℂ) * Complex.I) ^ 2 / (4 * (t : ℂ))).re = r / (4 * t) := by
    rw [show (4 * (t : ℂ)) = ((4 * t : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
  rw [heatKernelK, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht0, Complex.norm_exp, hexp_re, Real.sqrt_mul (by positivity) t, mul_inv,
    ← inv_pow]
  have he := (Real.exp_le_exp.2 hexp_split).trans_eq (Real.exp_add _ _)
  exact (by gcongr : _ ≤ ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt t)⁻¹) * t⁻¹ ^ m *
    (Cp * (1 + ‖s‖ + |x|) ^ P.natDegree) * (Real.exp (-α / (8 * t)) * Real.exp (r / (8 * T))))
    |>.trans_eq (by ring)

private lemma norm_heatKernelK_le_sq (m : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∃ d : ℕ, ∀ (s : ℂ) (x : ℝ) {t : ℝ}, 0 < t → t ≤ 1 →
      ((s + (x : ℂ) * Complex.I) ^ 2).re ≤ -α → ‖heatKernelK m s x t‖ ≤
        C * (1 + ‖s‖ + |x|) ^ d * t ^ 2 * Real.exp (((s + (x : ℂ) * Complex.I) ^ 2).re / 8) := by
  obtain ⟨C₀, _, d, hbd⟩ := norm_heatKernelK_le m zero_lt_one hα
  let K : ℝ := ((m + 3).factorial : ℝ) / (α / 8) ^ (m + 3)
  refine ⟨C₀ * K, by positivity, d, fun s x t ht0 ht1 hre ↦ ?_⟩
  have hfact := Real.pow_div_factorial_le_exp ((α / 8) / t) (by positivity) (m + 3)
  have hexp : Real.exp (-α / (8 * t)) ≤ K * t ^ (m + 3) := by
    rw [show -α / (8 * t) = -((α / 8) / t) by ring, Real.exp_neg, inv_eq_one_div,
      div_le_iff₀ (Real.exp_pos _)]
    have ha8 : α / 8 ≠ 0 := by positivity
    exact (mul_le_mul_of_nonneg_left hfact (by positivity)).trans_eq' (by
      dsimp [K]; rw [div_pow (α / 8) t]; field_simp [ha8, ht0.ne', (Nat.factorial_pos _).ne'])
  have hsqrt_t : (Real.sqrt t)⁻¹ ≤ t⁻¹ := inv_anti₀ ht0 (Real.le_sqrt_of_sq_le (by nlinarith))
  have hpow : (Real.sqrt t)⁻¹ * t⁻¹ ^ m * Real.exp (-α / (8 * t)) ≤ K * t ^ 2 :=
    (by gcongr : _ ≤ t⁻¹ * t⁻¹ ^ m * (K * t ^ (m + 3))).trans_eq
      (by rw [inv_pow]; field_simp [ht0.ne']; ring)
  exact (by simpa only [mul_assoc, mul_one] using hbd s x ht0 ht1 hre :
    ‖heatKernelK m s x t‖ ≤ C₀ * (1 + ‖s‖ + |x|) ^ d *
      ((Real.sqrt t)⁻¹ * t⁻¹ ^ m * Real.exp (-α / (8 * t))) *
      Real.exp (((s + (x : ℂ) * Complex.I) ^ 2).re / 8)).trans
    ((by gcongr : _ ≤ C₀ * (1 + ‖s‖ + |x|) ^ d * (K * t ^ 2) *
      Real.exp (((s + (x : ℂ) * Complex.I) ^ 2).re / 8)).trans_eq (by ring))

/-- Algebraic identity $-((x : \mathbb{C}) - i \zeta)^2 = (\zeta + i x)^2$. -/
theorem neg_sq_sub_I_mul_eq (ζ : ℂ) (x : ℝ) :
    -((x : ℂ) - Complex.I * ζ) ^ 2 = (ζ + (x : ℂ) * Complex.I) ^ 2 := by
  linear_combination -((ζ ^ 2 + (x : ℂ) ^ 2) * Complex.I_sq)

/-- Explicit formula for the $0$-th heat kernel `heatKernelK 0 ζ x t`. -/
theorem heatKernelK_zero (ζ : ℂ) (x t : ℝ) :
    heatKernelK 0 ζ x t = (Real.sqrt (4 * Real.pi * t) : ℂ)⁻¹ *
      Complex.exp (-((x : ℂ) - Complex.I * ζ) ^ 2 / (4 * (t : ℂ))) := by
  simp [heatKernelK, heatPoly, heatPolyEval, neg_sq_sub_I_mul_eq]

/-- Real part identity
$\mathrm{Re}((z + i x)^2) = (\mathrm{Re}\, z)^2 - (x + \mathrm{Im}\, z)^2$. -/
theorem re_sq_add_mul_I (z : ℂ) (x : ℝ) :
    ((z + (x : ℂ) * Complex.I) ^ 2).re = z.re ^ 2 - (x + z.im) ^ 2 := by
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

/-- Norm of `heatKernelK 0 (σ + i y) x t` for `0 < t`. -/
theorem norm_heatKernelK_zero (σ y x : ℝ) {t : ℝ} (_ht : 0 < t) :
    ‖heatKernelK 0 ((σ : ℂ) + (y : ℂ) * Complex.I) x t‖ =
      (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (σ ^ 2 / (4 * t)) *
        Real.exp (-(1 / (4 * t)) * (y + x) ^ 2) := by
  have hre : (((σ : ℂ) + (y : ℂ) * Complex.I + (x : ℂ) * Complex.I) ^ 2 / (4 * (t : ℂ))).re =
      σ ^ 2 / (4 * t) + -(1 / (4 * t)) * (y + x) ^ 2 := by
    rw [show (4 * (t : ℂ)) = ((4 * t : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re,
      re_sq_add_mul_I]; simp; ring
  simp only [heatKernelK, heatPoly, heatPolyEval, Polynomial.map_one, Polynomial.eval_one,
    pow_zero, inv_one, mul_one, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp, hre, Real.exp_add]; ring

/-- Gaussian integrability in $y$ of $\exp(-(y + x)^2 / (4t))$ for $0 < t$. -/
theorem integrable_inv_four_t_sq (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : ℝ ↦ Real.exp (-(1 / (4 * t)) * (y + x) ^ 2)) volume :=
  ((measurePreserving_add_right volume x).integrable_comp_emb
    (MeasurableEquiv.addRight x).measurableEmbedding).mpr
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * t)))

private lemma hasFDerivAt_zero_of_le_sq {F : ℝ × ℝ → ℂ} {x₀ : ℝ}
    (h0 : ∀ x ∈ Ioo (x₀ - 1) (x₀ + 1), ∀ t ≤ (0 : ℝ), F (x, t) = 0)
    (hbd : ∃ C ≥ (0 : ℝ), ∀ x ∈ Ioo (x₀ - 1) (x₀ + 1), ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖F (x, t)‖ ≤ C * t ^ 2)
    {x : ℝ} (hx : x ∈ Ioo (x₀ - 1) (x₀ + 1)) : HasFDerivAt (𝕜 := ℝ) F 0 (x, 0) := by
  obtain ⟨C, hC0, hC⟩ := hbd
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_apply, sub_zero, h0 x hx 0 le_rfl]
  let δ : ℝ := min (min (x - (x₀ - 1)) ((x₀ + 1) - x)) 1
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)) zero_lt_one
  have hO : (fun v : ℝ × ℝ ↦ F ((x, 0) + v)) =O[𝓝 0] (fun v : ℝ × ℝ ↦ ‖v‖ ^ 2) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ] with v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hv1 : |v.1| < δ := by simpa using (norm_fst_le v).trans_lt hv
    have hv2 : |v.2| < δ := by simpa using (norm_snd_le v).trans_lt hv
    have hxv : x + v.1 ∈ Ioo (x₀ - 1) (x₀ + 1) :=
      ⟨by linarith [abs_lt.1 (hv1.trans_le (min_le_of_left_le (min_le_left _ _)))],
       by linarith [abs_lt.1 (hv1.trans_le (min_le_of_left_le (min_le_right _ _)))]⟩
    rw [Real.norm_of_nonneg (sq_nonneg _),
      show (x, (0 : ℝ)) + v = (x + v.1, v.2) by ext <;> simp]
    have hv2_sq : v.2 ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (norm_nonneg v)]
      exact (Real.norm_eq_abs v.2).symm.trans_le (norm_snd_le v)
    refine (?_ : ‖F (x + v.1, v.2)‖ ≤ C * v.2 ^ 2).trans
      (mul_le_mul_of_nonneg_left hv2_sq hC0)
    rcases le_or_gt v.2 0 with hv_le | hv_gt
    · rw [h0 (x + v.1) hxv v.2 hv_le, norm_zero]; positivity
    · exact hC (x + v.1) hxv v.2
        ⟨hv_gt, (le_abs_self v.2).trans_lt (hv2.trans_le (min_le_right _ _))⟩
  refine hO.trans_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hc] with v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  simpa [sq, Real.norm_of_nonneg (sq_nonneg _)] using
    mul_le_mul_of_nonneg_right hv.le (norm_nonneg v)

/-- Local family $(H_m)_{m \ge 0}$ satisfying the heat derivative hierarchy
$\partial_x H_m = H_{m+1}$, $\partial_t H_m = H_{m+2}$ and $O(t^2)$ gluing at $t = 0$. -/
def IsLocalHeatFamily (x₀ : ℝ) (Hloc : ℕ → ℝ → ℝ → ℂ) : Prop :=
  (∀ m : ℕ, ∀ x ∈ Ioo (x₀ - 1) (x₀ + 1), ∀ t ≤ (0 : ℝ), Hloc m x t = 0) ∧
  (∀ m : ℕ, ∀ x ∈ Ioo (x₀ - 1) (x₀ + 1), ∀ t : ℝ, 0 < t →
    HasFDerivAt (fun p : ℝ × ℝ ↦ Hloc m p.1 p.2)
      (heatDxMap (Hloc (m + 1) x t) + heatDtMap (Hloc (m + 2) x t)) (x, t)) ∧
  (∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ x ∈ Ioo (x₀ - 1) (x₀ + 1),
    ∀ t ∈ Ioo (0 : ℝ) 1, ‖Hloc m x t‖ ≤ C * t ^ 2)

/-- Sum of two local heat families on `(x₀ - 1, x₀ + 1)`. -/
theorem IsLocalHeatFamily.add {x₀ : ℝ} {H₁ H₂ : ℕ → ℝ → ℝ → ℂ}
    (h₁ : IsLocalHeatFamily x₀ H₁) (h₂ : IsLocalHeatFamily x₀ H₂) :
    IsLocalHeatFamily x₀ (fun m x t ↦ H₁ m x t + H₂ m x t) :=
  ⟨fun m x hx t ht ↦ by dsimp only; rw [h₁.1 m x hx t ht, h₂.1 m x hx t ht, add_zero],
   fun m x hx t ht ↦ by
     convert (h₁.2.1 m x hx t ht).add (h₂.2.1 m x hx t ht) using 1; simp only [map_add]; abel,
   fun m ↦ let ⟨C₁, _, b₁⟩ := h₁.2.2 m; let ⟨C₂, _, b₂⟩ := h₂.2.2 m
     ⟨C₁ + C₂, by positivity, fun x hx t ht ↦
       (norm_add_le _ _).trans (by linarith [b₁ x hx t ht, b₂ x hx t ht])⟩⟩

/-- Negation of a local heat family on `(x₀ - 1, x₀ + 1)`. -/
theorem IsLocalHeatFamily.neg {x₀ : ℝ} {H₁ : ℕ → ℝ → ℝ → ℂ}
    (h₁ : IsLocalHeatFamily x₀ H₁) : IsLocalHeatFamily x₀ (fun m x t ↦ -H₁ m x t) :=
  ⟨fun m x hx t ht ↦ by dsimp only; rw [h₁.1 m x hx t ht, neg_zero],
   fun m x hx t ht ↦ by convert (h₁.2.1 m x hx t ht).neg using 1; simp only [map_neg]; abel,
   fun m ↦ let ⟨C₁, hC₁, b₁⟩ := h₁.2.2 m
     ⟨C₁, hC₁, fun x hx t ht ↦ by dsimp only; rw [norm_neg]; exact b₁ x hx t ht⟩⟩

/-- Smoothness ($C^\infty$) of a function patched from local heat families. -/
theorem contDiff_of_local_heat_family {H : ℝ → ℝ → ℂ}
    (hloc : ∀ x₀ : ℝ, ∃ Hloc : ℕ → ℝ → ℝ → ℂ,
      (∀ x ∈ Ioo (x₀ - 1) (x₀ + 1), ∀ t : ℝ, Hloc 0 x t = H x t) ∧ IsLocalHeatFamily x₀ Hloc) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ H p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]; intro ⟨x₀, t₀⟩
  obtain ⟨Hloc, h0, hle0, hfderiv_pos, hbd⟩ := hloc x₀
  let U : Set (ℝ × ℝ) := Ioo (x₀ - 1) (x₀ + 1) ×ˢ univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hfderiv_all (m : ℕ) : ∀ p ∈ U, HasFDerivAt (fun q : ℝ × ℝ ↦ Hloc m q.1 q.2)
      (heatDxMap (Hloc (m + 1) p.1 p.2) + heatDtMap (Hloc (m + 2) p.1 p.2)) p := by
    intro ⟨x, t⟩ ⟨hx, _⟩; rcases lt_trichotomy t 0 with hneg | rfl | hpos
    · have hev : (fun q : ℝ × ℝ ↦ Hloc m q.1 q.2) =ᶠ[𝓝 (x, t)] fun _ ↦ (0 : ℂ) :=
        ((isOpen_Ioo.prod isOpen_Iio).eventually_mem ⟨hx, hneg⟩).mono fun ⟨ξ, τ⟩ ⟨hξ, hτ⟩ ↦
          hle0 m ξ hξ τ hτ.le
      rw [hle0 (m + 1) x hx t hneg.le, hle0 (m + 2) x hx t hneg.le, map_zero, map_zero, add_zero]
      exact (hasFDerivAt_const (0 : ℂ) (x, t)).congr_of_eventuallyEq hev
    · rw [hle0 (m + 1) x hx 0 le_rfl, hle0 (m + 2) x hx 0 le_rfl, map_zero, map_zero, add_zero]
      exact hasFDerivAt_zero_of_le_sq (hle0 m) (hbd m) hx
    · exact hfderiv_pos m x hx t hpos
  have hsmooth (n : ℕ) : ∀ m : ℕ, ∀ p ∈ U,
      ContDiffAt ℝ (n : ℕ∞ω) (fun q : ℝ × ℝ ↦ Hloc m q.1 q.2) p := by
    induction n with
    | zero =>
      intro m p hp; rw [Nat.cast_zero, contDiffAt_zero]
      exact ⟨U, hU.mem_nhds hp, fun q hq ↦ (hfderiv_all m q hq).continuousAt.continuousWithinAt⟩
    | succ n ih =>
      intro m p hp; rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
      exact ⟨_, ⟨U, hU.mem_nhds hp, fun q hq ↦ hfderiv_all m q hq⟩,
        (heatDxMap.contDiff.contDiffAt.comp p (ih (m + 1) p hp)).add
          (heatDtMap.contDiff.contDiffAt.comp p (ih (m + 2) p hp))⟩
  have hx₀ : x₀ ∈ Ioo (x₀ - 1) (x₀ + 1) := ⟨sub_lt_self x₀ zero_lt_one, lt_add_one x₀⟩
  have hev0 : (fun q : ℝ × ℝ ↦ Hloc 0 q.1 q.2) =ᶠ[𝓝 (x₀, t₀)] fun q : ℝ × ℝ ↦ H q.1 q.2 :=
    (hU.eventually_mem ⟨hx₀, trivial⟩).mono fun ⟨ξ, τ⟩ ⟨hξ, _⟩ ↦ h0 ξ hξ τ
  rw [contDiffAt_infty]
  exact fun n ↦ (hsmooth n 0 (x₀, t₀) ⟨hx₀, trivial⟩).congr_of_eventuallyEq hev0.symm

/-- A function vanishing for $t \le 0$ and patched from local heat families is nulltemperature. -/
theorem isNulltemperature_of_local_heat_family {H : ℝ → ℝ → ℂ}
    (hH_le : ∀ x : ℝ, ∀ t ≤ (0 : ℝ), H x t = 0)
    (hloc : ∀ x₀ : ℝ, ∃ Hloc : ℕ → ℝ → ℝ → ℂ,
      (∀ x ∈ Ioo (x₀ - 1) (x₀ + 1), ∀ t : ℝ, Hloc 0 x t = H x t) ∧ IsLocalHeatFamily x₀ Hloc) :
    IsNulltemperature H := by
  have hsmooth := contDiff_of_local_heat_family hloc
  have hfst (x t : ℝ) : HasDerivAt (fun ξ : ℝ ↦ (ξ, t)) (1, 0) x :=
    hasDerivAt_iff_hasFDerivAt.2 <| ((hasFDerivAt_id x).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) t x)).congr_fderiv <| ContinuousLinearMap.ext_ring (by simp)
  have hsnd (x t : ℝ) : HasDerivAt (fun τ : ℝ ↦ (x, τ)) (0, 1) t :=
    hasDerivAt_iff_hasFDerivAt.2 <| ((hasFDerivAt_const (𝕜 := ℝ) x t).prodMk
      (hasFDerivAt_id t)).congr_fderiv <| ContinuousLinearMap.ext_ring (by simp)
  rw [isNulltemperature_iff]
  refine ⟨hsmooth.contDiffOn, fun x t ht ↦ ?_, fun x ↦ hH_le x 0 le_rfl⟩
  have hx : x ∈ Ioo (x - 1) (x + 1) := ⟨sub_lt_self x zero_lt_one, lt_add_one x⟩
  rcases eq_or_lt_of_le (ht : 0 ≤ t) with rfl | ht_pos
  · have hderiv_t0 : HasDerivAt (fun τ : ℝ ↦ H x τ) 0 0 := by
      obtain ⟨Hloc, h0, hle0, _, hbd⟩ := hloc x
      have hev : (fun q : ℝ × ℝ ↦ H q.1 q.2) =ᶠ[𝓝 (x, 0)] fun q : ℝ × ℝ ↦ Hloc 0 q.1 q.2 :=
        ((isOpen_Ioo.prod isOpen_univ).eventually_mem ⟨hx, trivial⟩).mono fun ⟨ξ, τ⟩ ⟨hξ, _⟩ ↦
          (h0 ξ hξ τ).symm
      have h0_eq : fderiv ℝ (fun p : ℝ × ℝ ↦ H p.1 p.2) (x, 0) = 0 :=
        ((hasFDerivAt_zero_of_le_sq (F := fun q : ℝ × ℝ ↦ Hloc 0 q.1 q.2)
          (hle0 0) (hbd 0) hx).congr_of_eventuallyEq hev).fderiv
      have hcomp := ((hsmooth.differentiable (by simp)) (x, 0)).hasFDerivAt
      rw [h0_eq] at hcomp; convert hcomp.comp_hasDerivAt (0 : ℝ) (hsnd x 0); simp
    rw [(hderiv_t0.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ici 0),
      show (fun ξ : ℝ ↦ H ξ 0) = fun _ ↦ (0 : ℂ) from funext fun ξ ↦ hH_le ξ 0 le_rfl]; simp
  · obtain ⟨Hloc, h0, _, hfderiv_pos, _⟩ := hloc x
    have hfd_t := (hfderiv_pos 0 x hx t ht_pos).comp_hasDerivAt t (hsnd x t)
    have hdw : derivWithin (fun τ : ℝ ↦ H x τ) (Set.Ici 0) t = Hloc 2 x t := by
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht_pos)]
      simpa [heatDxMap, heatDtMap] using (hfd_t.congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ (h0 x hx τ).symm)).deriv
    have hev1 : deriv (fun η : ℝ ↦ H η t) =ᶠ[𝓝 x] fun η ↦ Hloc 1 η t :=
      (isOpen_Ioo.eventually_mem hx).mono fun ξ hξ ↦ by
        have hfd_x := (hfderiv_pos 0 ξ hξ t ht_pos).comp_hasDerivAt ξ (hfst ξ t)
        simpa [heatDxMap, heatDtMap] using (hfd_x.congr_of_eventuallyEq
          ((isOpen_Ioo.eventually_mem hξ).mono fun η hη ↦ (h0 η hη t).symm)).deriv
    have hderiv2 := ((hfderiv_pos 1 x hx t ht_pos).comp_hasDerivAt x
      (hfst x t)).congr_of_eventuallyEq hev1
    rw [hdw, iteratedDeriv_succ, iteratedDeriv_one]
    simpa [heatDxMap, heatDtMap] using hderiv2.deriv.symm

private lemma exists_bound_one_add_abs_pow_mul_exp_neg_sq (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ v : ℝ, (1 + |v|) ^ d * Real.exp (-(c * v ^ 2)) ≤ K := by
  refine ⟨(2 : ℝ) ^ d * (1 + (d.factorial : ℝ) / c ^ d), by positivity, fun v ↦ ?_⟩
  rcases le_total |v| 1 with hle | hge
  · have hpow : (1 + |v|) ^ d ≤ (2 : ℝ) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    have hexp : Real.exp (-(c * v ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    exact ((mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)).trans_eq
      (mul_one _)).trans (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (by positivity)))
  · have h1 : (1 + |v|) ^ d ≤ (2 : ℝ) ^ d * (v ^ 2) ^ d :=
      (pow_le_pow_left₀ (by positivity) (by linarith) d).trans_eq (mul_pow 2 |v| d) |>.trans
        (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hge (by omega : d ≤ 2 * d)).trans_eq
          (by rw [pow_mul, sq_abs])) (by positivity))
    have hfact := Real.pow_div_factorial_le_exp (c * v ^ 2) (by positivity) d
    have hv2 : (v ^ 2) ^ d * Real.exp (-(c * v ^ 2)) ≤ (d.factorial : ℝ) / c ^ d := by
      rw [le_div_iff₀ (pow_pos hc d)]
      have hf := (div_le_iff₀ (by positivity : (0 : ℝ) < d.factorial)).1 hfact
      rw [mul_pow] at hf
      calc (v ^ 2) ^ d * Real.exp (-(c * v ^ 2)) * c ^ d
          = (c ^ d * (v ^ 2) ^ d) * Real.exp (-(c * v ^ 2)) := by ring
        _ ≤ (Real.exp (c * v ^ 2) * d.factorial) * Real.exp (-(c * v ^ 2)) :=
            mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
        _ = d.factorial := by
            rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    exact ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq (mul_assoc _ _ _)).trans
      (mul_le_mul_of_nonneg_left (hv2.trans (by linarith)) (by positivity))

/-- Continuity of `s ↦ heatKernelK m s x t` on `ℂ`. -/
theorem continuous_heatKernelK_s (m : ℕ) (x t : ℝ) :
    Continuous (fun s : ℂ ↦ heatKernelK m s x t) :=
  (continuous_const.mul (((heatPoly m).map (Polynomial.evalRingHom (t : ℂ))).continuous.comp
    (continuous_id.add continuous_const))).mul (by fun_prop)

private lemma exp_re_sq_split {s : ℂ} {U A x T : ℝ} (hT : 0 < T) (hs : |s.re| ≤ U)
    (hx : |x| ≤ A) : Real.exp (((s + (x : ℂ) * Complex.I) ^ 2).re / (8 * T)) ≤
      Real.exp ((U ^ 2 + A ^ 2) / (8 * T)) * Real.exp (-((1 / (16 * T)) * s.im ^ 2)) := by
  have hs2 : s.re ^ 2 ≤ U ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg ((abs_nonneg _).trans hs)])
  have hx2 : x ^ 2 ≤ A ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg ((abs_nonneg _).trans hx)])
  have hsq : s.im ^ 2 / 2 ≤ (x + s.im) ^ 2 + x ^ 2 := by nlinarith [sq_nonneg (2 * x + s.im)]
  rw [← Real.exp_add, Real.exp_le_exp, re_sq_add_mul_I,
    show (U ^ 2 + A ^ 2) / (8 * T) + -(1 / (16 * T) * s.im ^ 2) =
      (U ^ 2 + A ^ 2 - s.im ^ 2 / 2) / (8 * T) by ring]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma aestronglyMeasurable_norm_mul_poly_exp {μ : Measure ℝ} {w s : ℝ → ℂ}
    (hw : AEStronglyMeasurable w μ) (hs : AEStronglyMeasurable s μ) (d : ℕ) (c : ℝ) :
    AEStronglyMeasurable
      (fun a : ℝ ↦ ‖w a‖ * (1 + |(s a).im|) ^ d * Real.exp (-(c * (s a).im ^ 2))) μ :=
  (hw.norm.mul ((((continuous_const.add Complex.continuous_im.abs).pow d).mul
    (Real.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_im.pow 2)).neg))).comp_aestronglyMeasurable
    hs)).congr (ae_of_all _ fun _ ↦ (mul_assoc _ _ _).symm)

private lemma isLocalHeatFamily_of_integral {μ : Measure ℝ} {w s : ℝ → ℂ} {x₀ α U : ℝ}
    (hα : 0 < α) (_hU : 0 ≤ U) (hw : AEStronglyMeasurable w μ) (hs : AEStronglyMeasurable s μ)
    (hre : ∀ᵐ a ∂μ, |((s a).re)| ≤ U ∧
      ∀ x ∈ Ioo (x₀ - 1) (x₀ + 1), ((s a + (x : ℂ) * Complex.I) ^ 2).re ≤ -α)
    (hint : ∀ (d : ℕ) (c : ℝ), 0 < c → Integrable
      (fun a : ℝ ↦ ‖w a‖ * (1 + |(s a).im|) ^ d * Real.exp (-(c * (s a).im ^ 2))) μ) :
    IsLocalHeatFamily x₀
      (fun m x t ↦ if t ≤ 0 then 0 else ∫ a : ℝ, w a * heatKernelK m (s a) x t ∂μ) := by
  let A : ℝ := |x₀| + 1
  have hxiA {ξ : ℝ} (hξ : ξ ∈ Ioo (x₀ - 1) (x₀ + 1)) : |ξ| ≤ A :=
    abs_le.2 ⟨by linarith [hξ.1, neg_abs_le x₀], by linarith [hξ.2, le_abs_self x₀]⟩
  have h1s (a : ℝ) (hua : |((s a).re)| ≤ U) {ξ : ℝ} (hξ : ξ ∈ Ioo (x₀ - 1) (x₀ + 1)) :
      1 + ‖s a‖ + |ξ| ≤ (1 + U + A) * (1 + |(s a).im|) := by
    have := hxiA hξ; have := Complex.norm_le_abs_re_add_abs_im (s a)
    nlinarith [abs_nonneg (s a).im, abs_nonneg (s a).re, abs_nonneg ξ]
  have hmeas (m : ℕ) (x t : ℝ) :
      AEStronglyMeasurable (fun a : ℝ ↦ w a * heatKernelK m (s a) x t) μ :=
    hw.mul ((continuous_heatKernelK_s m x t).comp_aestronglyMeasurable hs)
  have hkern_dom (m : ℕ) {t₀ T : ℝ} (ht₀ : 0 < t₀) (htT : t₀ ≤ T) :
      ∃ K ≥ (0 : ℝ), ∃ d : ℕ, ∀ (a : ℝ), |((s a).re)| ≤ U →
        ∀ x ∈ Ioo (x₀ - 1) (x₀ + 1), ∀ t : ℝ, t₀ ≤ t → t ≤ T →
        ((s a + (x : ℂ) * Complex.I) ^ 2).re ≤ -α → ‖w a * heatKernelK m (s a) x t‖ ≤
          K * (‖w a‖ * (1 + |(s a).im|) ^ d * Real.exp (-((1 / (16 * T)) * (s a).im ^ 2))) := by
    obtain ⟨C, _, d, hbd⟩ := norm_heatKernelK_le m (ht₀.trans_le htT) hα
    let K :=
      C * (1 + U + A) ^ d * (Real.sqrt t₀)⁻¹ * t₀⁻¹ ^ m * Real.exp ((U ^ 2 + A ^ 2) / (8 * T))
    refine ⟨K, by positivity, d, fun a hua x hx t htl htu hre_a ↦ ?_⟩
    have ht : 0 < t := ht₀.trans_le htl
    have h1 := hbd (s a) x ht htu hre_a
    have h2 : Real.exp (-α / (8 * t)) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hα.le) (by positivity))
    have h3 := exp_re_sq_split (ht₀.trans_le htT) hua (hxiA hx)
    have hsq := inv_anti₀ (Real.sqrt_pos.2 ht₀) (Real.sqrt_le_sqrt htl)
    have hin : t⁻¹ ^ m ≤ t₀⁻¹ ^ m := pow_le_pow_left₀ (inv_nonneg.2 ht.le) (inv_anti₀ ht₀ htl) m
    have hns_pow : (1 + ‖s a‖ + |x|) ^ d ≤ (1 + U + A) ^ d * (1 + |(s a).im|) ^ d :=
      (pow_le_pow_left₀ (by positivity) (h1s a hua hx) d).trans_eq (mul_pow _ _ d)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans
      ((by gcongr : ‖w a‖ * (C * (1 + ‖s a‖ + |x|) ^ d * (Real.sqrt t)⁻¹ * t⁻¹ ^ m *
        Real.exp (-α / (8 * t)) * Real.exp (((s a + (x : ℂ) * Complex.I) ^ 2).re / (8 * T))) ≤
        ‖w a‖ * (C * ((1 + U + A) ^ d * (1 + |(s a).im|) ^ d) * (Real.sqrt t₀)⁻¹ * t₀⁻¹ ^ m *
          1 * (Real.exp ((U ^ 2 + A ^ 2) / (8 * T)) *
            Real.exp (-((1 / (16 * T)) * (s a).im ^ 2))))).trans_eq (by dsimp [K]; ring))
  have hint_pos (m : ℕ) (x : ℝ) (hx : x ∈ Ioo (x₀ - 1) (x₀ + 1)) (t : ℝ) (ht : 0 < t) :
      Integrable (fun a : ℝ ↦ w a * heatKernelK m (s a) x t) μ := by
    obtain ⟨K, _, d, hbd⟩ := hkern_dom m ht (lt_add_one t).le
    refine ((hint d (1 / (16 * (t + 1))) (by positivity)).const_mul K).mono' (hmeas m x t) ?_
    filter_upwards [hre] with a ⟨hua, hre_a⟩
    exact hbd a hua x hx t le_rfl (lt_add_one t).le (hre_a x hx)
  refine ⟨fun _ _ _ _ ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h, fun m x hx t ht ↦ ?_,
    fun m ↦ ?_⟩
  · let δ : ℝ := min (t / 2) (min (x - (x₀ - 1)) ((x₀ + 1) - x)); let T : ℝ := t + t / 2
    have hδ : 0 < δ := lt_min (half_pos ht) (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2))
    obtain ⟨K₁, hK₁, d₁, hbd₁⟩ :=
      hkern_dom (m + 1) (T := T) (half_pos ht) (by dsimp [T]; linarith)
    obtain ⟨K₂, hK₂, d₂, hbd₂⟩ :=
      hkern_dom (m + 2) (T := T) (half_pos ht) (by dsimp [T]; linarith)
    let D : ℕ := max d₁ d₂
    let F' : ℝ × ℝ → ℝ → ((ℝ × ℝ) →L[ℝ] ℂ) := fun p a ↦
      heatDxMap (w a * heatKernelK (m + 1) (s a) p.1 p.2) +
        heatDtMap (w a * heatKernelK (m + 2) (s a) p.1 p.2)
    have hball p (hp : p ∈ Metric.ball (x, t) δ) :
        p.1 ∈ Ioo (x₀ - 1) (x₀ + 1) ∧ t / 2 ≤ p.2 ∧ p.2 ≤ T := by
      rw [Metric.mem_ball, dist_eq_norm] at hp
      have hp1 : |p.1 - x| < δ := by
        simpa [Prod.fst_sub] using (norm_fst_le (p - (x, t))).trans_lt hp
      have hp2 : |p.2 - t| < δ := by
        simpa [Prod.snd_sub] using (norm_snd_le (p - (x, t))).trans_lt hp
      exact ⟨⟨by linarith [abs_lt.1 (hp1.trans_le (min_le_of_right_le (min_le_left _ _)))],
          by linarith [abs_lt.1 (hp1.trans_le (min_le_of_right_le (min_le_right _ _)))]⟩,
        by linarith [abs_lt.1 (hp2.trans_le (min_le_left _ _))],
        by dsimp [T]; linarith [abs_lt.1 (hp2.trans_le (min_le_left _ _))]⟩
    have h_bd : ∀ᵐ a ∂μ, ∀ p ∈ Metric.ball (x, t) δ, ‖F' p a‖ ≤ (K₁ + K₂) *
        (‖w a‖ * (1 + |(s a).im|) ^ D * Real.exp (-((1 / (16 * T)) * (s a).im ^ 2))) := by
      filter_upwards [hre] with a ⟨hua, hre_a⟩ p hp
      obtain ⟨hp1, hlo, hhi⟩ := hball p hp
      have hb {z : ℂ} {K : ℝ} {d : ℕ} (hK : 0 ≤ K) (hd : d ≤ D)
          (hz : ‖z‖ ≤ K * (‖w a‖ * (1 + |(s a).im|) ^ d *
            Real.exp (-((1 / (16 * T)) * (s a).im ^ 2)))) :
          ‖z‖ ≤ K * (‖w a‖ * (1 + |(s a).im|) ^ D *
            Real.exp (-((1 / (16 * T)) * (s a).im ^ 2))) :=
        hz.trans <| mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith [abs_nonneg (s a).im]) hd) (norm_nonneg _))
          (Real.exp_pos _).le) hK
      exact (norm_heatDxMap_add_heatDtMap_le _ _).trans ((add_le_add
        (hb hK₁ (le_max_left _ _) (hbd₁ a hua p.1 hp1 p.2 hlo hhi (hre_a p.1 hp1)))
        (hb hK₂ (le_max_right _ _) (hbd₂ a hua p.1 hp1 p.2 hlo hhi (hre_a p.1 hp1)))).trans_eq
          (by ring))
    have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds (x, t) hδ) (Eventually.of_forall fun p ↦ hmeas m p.1 p.2)
      (hint_pos m x hx t ht) ((heatDxMap.continuous.comp_aestronglyMeasurable
        (hmeas (m + 1) x t)).add (heatDtMap.continuous.comp_aestronglyMeasurable
          (hmeas (m + 2) x t))) h_bd ((hint D (1 / (16 * T)) (by positivity)).const_mul (K₁ + K₂))
      (ae_of_all _ fun a p hp ↦ by
        have hk := (hasFDerivAt_heatKernelK (s a) m
          ((half_pos ht).trans_le (hball p hp).2.1) (x := p.1)).const_mul (w a)
        rwa [smul_add, smul_heatDxMap, smul_heatDtMap] at hk)
    have hswap : (∫ a : ℝ, F' (x, t) a ∂μ) =
        heatDxMap (∫ a : ℝ, w a * heatKernelK (m + 1) (s a) x t ∂μ) +
          heatDtMap (∫ a : ℝ, w a * heatKernelK (m + 2) (s a) x t ∂μ) := by
      dsimp only [F']
      rw [integral_add (heatDxMap.integrable_comp (hint_pos (m + 1) x hx t ht))
          (heatDtMap.integrable_comp (hint_pos (m + 2) x hx t ht)),
        heatDxMap.integral_comp_comm (hint_pos (m + 1) x hx t ht),
        heatDtMap.integral_comp_comm (hint_pos (m + 2) x hx t ht)]
    have hev : (fun p : ℝ × ℝ ↦
        if p.2 ≤ 0 then (0 : ℂ) else ∫ a : ℝ, w a * heatKernelK m (s a) p.1 p.2 ∂μ) =ᶠ[𝓝 (x, t)]
        fun p : ℝ × ℝ ↦ ∫ a : ℝ, w a * heatKernelK m (s a) p.1 p.2 ∂μ :=
      ((isOpen_Ioi (a := (0 : ℝ))).preimage continuous_snd |>.eventually_mem ht).mono fun _ hp ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hp)
    convert (by rwa [hswap] at hder : HasFDerivAt _ _ (x, t)).congr_of_eventuallyEq hev using 1
    simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 ht)]
  · obtain ⟨C, _, d, hbd⟩ := norm_heatKernelK_le_sq m hα
    let K := C * (1 + U + A) ^ d * Real.exp ((U ^ 2 + A ^ 2) / 8)
    refine ⟨K * ∫ a : ℝ, ‖w a‖ * (1 + |(s a).im|) ^ d * Real.exp (-((1 / 16) * (s a).im ^ 2)) ∂μ,
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity), fun x hx t ht ↦ ?_⟩
    dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 ht.1)]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) ((hint d (1 / 16) (by positivity)).const_mul
        (K * t ^ 2)) ?_).trans_eq (by rw [integral_const_mul]; ring))
    filter_upwards [hre] with a ⟨hua, hre_a⟩
    have hk := hbd (s a) x ht.1 ht.2.le (hre_a x hx)
    have hexp := exp_re_sq_split one_pos hua (hxiA hx); norm_num at hexp
    have hns_pow : (1 + ‖s a‖ + |x|) ^ d ≤ (1 + U + A) ^ d * (1 + |(s a).im|) ^ d :=
      (pow_le_pow_left₀ (by positivity) (h1s a hua hx) d).trans_eq (mul_pow _ _ d)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hk (norm_nonneg _)).trans
      ((by gcongr : ‖w a‖ * (C * (1 + ‖s a‖ + |x|) ^ d * t ^ 2 *
        Real.exp (((s a + (x : ℂ) * Complex.I) ^ 2).re / 8)) ≤
        ‖w a‖ * (C * ((1 + U + A) ^ d * (1 + |(s a).im|) ^ d) * t ^ 2 *
          (Real.exp ((U ^ 2 + A ^ 2) / 8) * Real.exp (-(1 / 16 * (s a).im ^ 2))))).trans_eq
        (by dsimp [K]; ring))

/-- Local heat family generated by an $L^1$ weight against `heatKernelK`. -/
theorem isLocalHeatFamily_of_norm {μ : Measure ℝ} {w s : ℝ → ℂ} {x₀ α U : ℝ}
    (hα : 0 < α) (hU : 0 ≤ U) (hw : AEStronglyMeasurable w μ) (hs : AEStronglyMeasurable s μ)
    (hw_int : Integrable (fun a : ℝ ↦ ‖w a‖) μ)
    (hre : ∀ᵐ a ∂μ, |((s a).re)| ≤ U ∧
      ∀ x ∈ Ioo (x₀ - 1) (x₀ + 1), ((s a + (x : ℂ) * Complex.I) ^ 2).re ≤ -α) :
    IsLocalHeatFamily x₀
      (fun m x t ↦ if t ≤ 0 then 0 else ∫ a : ℝ, w a * heatKernelK m (s a) x t ∂μ) := by
  refine isLocalHeatFamily_of_integral hα hU hw hs hre fun d c hc ↦ ?_
  obtain ⟨K, _, hK⟩ := exists_bound_one_add_abs_pow_mul_exp_neg_sq d hc
  exact (hw_int.const_mul K).mono' (aestronglyMeasurable_norm_mul_poly_exp hw hs d c)
    (ae_of_all _ fun a ↦ by
      rw [Real.norm_of_nonneg (by positivity), mul_comm K, mul_assoc ‖w a‖]
      exact mul_le_mul_of_nonneg_left (hK (s a).im) (norm_nonneg _))

/-- Local heat family generated by a bounded weight with Gaussian tail integrability. -/
theorem isLocalHeatFamily_of_bound {μ : Measure ℝ} {w s : ℝ → ℂ} {x₀ α U B : ℝ}
    (hα : 0 < α) (hU : 0 ≤ U) (hw : AEStronglyMeasurable w μ) (hs : AEStronglyMeasurable s μ)
    (hw_bd : ∀ᵐ a ∂μ, ‖w a‖ ≤ B)
    (hre : ∀ᵐ a ∂μ, |((s a).re)| ≤ U ∧
      ∀ x ∈ Ioo (x₀ - 1) (x₀ + 1), ((s a + (x : ℂ) * Complex.I) ^ 2).re ≤ -α)
    (hs_int : ∀ c : ℝ, 0 < c → Integrable (fun a : ℝ ↦ Real.exp (-(c * (s a).im ^ 2))) μ) :
    IsLocalHeatFamily x₀
      (fun m x t ↦ if t ≤ 0 then 0 else ∫ a : ℝ, w a * heatKernelK m (s a) x t ∂μ) := by
  refine isLocalHeatFamily_of_integral hα hU hw hs hre fun d c hc ↦ ?_
  obtain ⟨K, _, hK⟩ := exists_bound_one_add_abs_pow_mul_exp_neg_sq d (half_pos hc)
  refine ((hs_int (c / 2) (half_pos hc)).const_mul (max B 0 * K)).mono'
    (aestronglyMeasurable_norm_mul_poly_exp hw hs d c) ?_
  filter_upwards [hw_bd] with a ha
  have hbd_a : (1 + |(s a).im|) ^ d * Real.exp (-(c * (s a).im ^ 2)) ≤
      K * Real.exp (-(c / 2 * (s a).im ^ 2)) :=
    calc (1 + |(s a).im|) ^ d * Real.exp (-(c * (s a).im ^ 2))
        = ((1 + |(s a).im|) ^ d * Real.exp (-(c / 2 * (s a).im ^ 2))) *
            Real.exp (-(c / 2 * (s a).im ^ 2)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ K * Real.exp (-(c / 2 * (s a).im ^ 2)) :=
            mul_le_mul_of_nonneg_right (hK (s a).im) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (by positivity), mul_assoc]
  exact (mul_le_mul (ha.trans (le_max_left B 0)) hbd_a (by positivity)
    (le_max_right B 0)).trans_eq (mul_assoc _ _ _).symm


/-- Entire differentiability of `z ↦ heatKernelK 0 z x t` in `ℂ`. -/
theorem differentiable_heatKernelK_zero (x t : ℝ) :
    Differentiable ℂ (fun z : ℂ ↦ heatKernelK 0 z x t) := by
  simp_rw [heatKernelK_zero]
  exact (Differentiable.cexp ((((differentiable_const _).sub
    (differentiable_id.const_mul _)).pow 2).neg.div_const _)).const_mul _

end Papers.arxiv_2604_04162
