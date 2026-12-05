module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang, "Liquid
   Random Feature Methods for Time-Dependent Partial Differential Equations", arXiv:2606.15571
   (v1), https://arxiv.org/abs/2606.15571v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_15571/README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Temporal Exponential Density and Spatial Tanh Ridge Approximation (`arXiv:2606.15571v1`)

This module formalizes the temporal exponential density lemma and the spatial $\tanh$ ridge
universal approximation and affine chart invariance lemmas underlying the trial-space density proof
in Jiale Linghu and Yangshuai Wang, *Liquid Random Feature Methods for Time-Dependent Partial
Differential Equations* (`arXiv:2606.15571v1`), under standard Lean axioms:

- **Temporal exponential density**: uniform density of
  $\mathrm{span}\{t \mapsto e^{-\alpha t} : \alpha \in [\alpha_0, \alpha_1]\}$ in
  $C([0, T], \mathbb{R})$ via Hahn–Banach separation, the entire Laplace functional
  `laplaceDualEntire`, the analytic identity principle, moment vanishing, and Weierstrass
  polynomial approximation, together with the relaxation-time corollary for
  $\tau \in [\tau_{\min}, \tau_{\max}]$.
- **Spatial $\tanh$ ridge density and affine invariance**: compact-set uniform approximation by
  finite linear combinations of $\tanh(\langle \mathbf{a}, \mathbf{x} \rangle + b)$ profiles and
  exact reparameterization invariance under invertible affine coordinate charts on $\mathbb{R}^d$.

## Main declarations

- `Papers.arxiv_2606_15571.expDecayContMap`, `Papers.arxiv_2606_15571.invTauExpContMap`
- `Papers.arxiv_2606_15571.laplaceDualEntire`,
  `Papers.arxiv_2606_15571.analyticOnNhd_laplaceDualEntire`
- `Papers.arxiv_2606_15571.temporal_exp_span_topologicalClosure_eq_top`,
  `Papers.arxiv_2606_15571.dense_temporal_exp_span`,
  `Papers.arxiv_2606_15571.dense_invTau_exp_span`
- `Papers.arxiv_2606_15571.exists_tanh_ridge_approx_compact`,
  `Papers.arxiv_2606_15571.exists_affineEquiv_inner_add_eq`

## Source correspondence

- `sections/08_appendix.tex`:
  `expDecayContMap`, `powMulExpContMap`, `invTauExpContMap`, `laplaceDualEntire`,
  `analyticOnNhd_laplaceDualEntire`, `laplaceDualEntire_eq_zero_of_vanish_Icc`,
  `apply_powMulExpContMap_eq_zero`, `temporal_exp_span_topologicalClosure_eq_top`,
  `dense_temporal_exp_span`, `invTau_exp_span_topologicalClosure_eq_top`, `dense_invTau_exp_span`,
  `sigmoid_eq_half_tanh_add_half`, `exists_tanh_ridge_approx_compact`,
  `exists_affineEquiv_inner_add_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_15571

open scoped BigOperators RealInnerProductSpace Topology

/-! ### 1. Temporal Exponential Span Density via Complexified Laplace Duals -/

/-- Bundled temporal exponential decay profile $t \mapsto e^{-\alpha t}$ in
$C([0, T], \mathbb{R})$. -/
noncomputable def expDecayContMap (T α : ℝ) : C(Set.Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ Real.exp (-α * t.1),
    Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)⟩

lemma expDecayContMap_def (T α : ℝ) :
    expDecayContMap T α = ⟨fun t ↦ Real.exp (-α * t.1),
      Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)⟩ := rfl

@[simp, grind =] lemma expDecayContMap_apply (T α : ℝ) (t : Set.Icc (0 : ℝ) T) :
    expDecayContMap T α t = Real.exp (-α * t.1) := rfl

/-- Weighted monomial-exponential profile $t \mapsto t^m e^{-\alpha t}$ in
$C([0, T], \mathbb{R})$. -/
noncomputable def powMulExpContMap (T : ℝ) (m : ℕ) (α : ℝ) : C(Set.Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ t.1 ^ m * Real.exp (-α * t.1), (continuous_subtype_val.pow m).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val))⟩

@[simp, grind =] lemma powMulExpContMap_apply (T : ℝ) (m : ℕ) (α : ℝ) (t : Set.Icc (0 : ℝ) T) :
    powMulExpContMap T m α t = t.1 ^ m * Real.exp (-α * t.1) := rfl

/-- Relaxation-time parameterized exponential $t \mapsto e^{-t / \tau}$ in
$C([0, T], \mathbb{R})$. -/
noncomputable def invTauExpContMap (T τ : ℝ) : C(Set.Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ Real.exp (-t.1 / τ), Real.continuous_exp.comp (continuous_subtype_val.neg.div_const τ)⟩

@[simp, grind =] lemma invTauExpContMap_apply (T τ : ℝ) (t : Set.Icc (0 : ℝ) T) :
    invTauExpContMap T τ t = Real.exp (-t.1 / τ) := rfl

/-- Entire Laplace transform $z \mapsto \Lambda(\mathrm{Re}\,e^{-z t}) +
\mathrm{i}\,\Lambda(\mathrm{Im}\,e^{-z t})$ of $\Lambda \in C([0, T], \mathbb{R})^*$. -/
noncomputable def laplaceDualEntire (T : ℝ) (Λ : C(Set.Icc (0 : ℝ) T, ℝ) →L[ℝ] ℝ) (z : ℂ) : ℂ :=
  (Λ ⟨fun t ↦ (Complex.exp (-z * (t.1 : ℂ))).re, Complex.continuous_re.comp
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val)))⟩ : ℂ) +
    Complex.I * (Λ ⟨fun t ↦ (Complex.exp (-z * (t.1 : ℂ))).im, Complex.continuous_im.comp
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val)))⟩ : ℂ)

/-- On the real axis, `laplaceDualEntire T Λ` agrees with `Λ (expDecayContMap T α)`. -/
@[simp, grind =] theorem laplaceDualEntire_ofReal (T : ℝ)
    (Λ : C(Set.Icc (0 : ℝ) T, ℝ) →L[ℝ] ℝ) (α : ℝ) :
    laplaceDualEntire T Λ (α : ℂ) = (Λ (expDecayContMap T α) : ℂ) := by
  have hcast : ∀ t : Set.Icc (0 : ℝ) T, -(α : ℂ) * (t.1 : ℂ) = ((-α * t.1 : ℝ) : ℂ) :=
    fun _ ↦ by push_cast; ring
  have hre : (⟨fun t : Set.Icc (0 : ℝ) T ↦ (Complex.exp (-(α : ℂ) * (t.1 : ℂ))).re,
      Complex.continuous_re.comp (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val)))⟩ :
      C(Set.Icc (0 : ℝ) T, ℝ)) = expDecayContMap T α := by
    ext t; simp only [ContinuousMap.coe_mk, expDecayContMap_apply]
    rw [hcast t, ← Complex.ofReal_exp, Complex.ofReal_re]
  have him : (⟨fun t : Set.Icc (0 : ℝ) T ↦ (Complex.exp (-(α : ℂ) * (t.1 : ℂ))).im,
      Complex.continuous_im.comp (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val)))⟩ :
      C(Set.Icc (0 : ℝ) T, ℝ)) = 0 := by
    ext t; simp only [ContinuousMap.coe_mk, ContinuousMap.zero_apply]
    rw [hcast t, ← Complex.ofReal_exp, Complex.ofReal_im]
  simp only [laplaceDualEntire, hre, him, map_zero, Complex.ofReal_zero, mul_zero, add_zero]

private noncomputable def complexifyDual (T : ℝ) (Λ : C(Set.Icc (0 : ℝ) T, ℝ) →L[ℝ] ℝ) :
    C(Set.Icc (0 : ℝ) T, ℂ) →L[ℂ] ℂ :=
  let reM : C(Set.Icc (0 : ℝ) T, ℂ) → C(Set.Icc (0 : ℝ) T, ℝ) :=
    fun g ↦ ⟨fun t ↦ (g t).re, Complex.continuous_re.comp g.continuous⟩
  let imM : C(Set.Icc (0 : ℝ) T, ℂ) → C(Set.Icc (0 : ℝ) T, ℝ) :=
    fun g ↦ ⟨fun t ↦ (g t).im, Complex.continuous_im.comp g.continuous⟩
  LinearMap.mkContinuous
    { toFun := fun g ↦ (Λ (reM g) : ℂ) + Complex.I * (Λ (imM g) : ℂ)
      map_add' := fun f g ↦ by
        have h1 : reM (f + g) = reM f + reM g := by ext; rfl
        have h2 : imM (f + g) = imM f + imM g := by ext; rfl
        rw [h1, h2, map_add, map_add]; push_cast; ring
      map_smul' := fun c g ↦ by
        have h1 : reM (c • g) = c.re • reM g - c.im • imM g := by ext; exact Complex.mul_re c _
        have h2 : imM (c • g) = c.re • imM g + c.im • reM g := by ext; exact Complex.mul_im c _
        rw [h1, h2, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        simp only [smul_eq_mul, RingHom.id_apply]
        rw [← Complex.re_add_im c]; push_cast; ring_nf; simp [Complex.I_sq]; ring }
    (2 * ‖Λ‖) fun g ↦ by
      have hr : ‖reM g‖ ≤ ‖g‖ := ContinuousMap.norm_le _ (norm_nonneg g) |>.mpr fun t ↦
        (Complex.abs_re_le_norm (g t)).trans (ContinuousMap.norm_coe_le_norm g t)
      have hi : ‖imM g‖ ≤ ‖g‖ := ContinuousMap.norm_le _ (norm_nonneg g) |>.mpr fun t ↦
        (Complex.abs_im_le_norm (g t)).trans (ContinuousMap.norm_coe_le_norm g t)
      calc
        ‖(Λ (reM g) : ℂ) + Complex.I * (Λ (imM g) : ℂ)‖
          ≤ ‖(Λ (reM g) : ℂ)‖ + ‖Complex.I * (Λ (imM g) : ℂ)‖ := norm_add_le _ _
        _ = ‖Λ (reM g)‖ + ‖Λ (imM g)‖ := by simp [Complex.norm_real]
        _ ≤ ‖Λ‖ * ‖reM g‖ + ‖Λ‖ * ‖imM g‖ := add_le_add (Λ.le_opNorm _) (Λ.le_opNorm _)
        _ ≤ 2 * ‖Λ‖ * ‖g‖ := by nlinarith [norm_nonneg Λ]

private noncomputable def complexPowExpContMap (T : ℝ) (m : ℕ) (z₀ : ℂ) :
    C(Set.Icc (0 : ℝ) T, ℂ) :=
  ⟨fun t ↦ ((-1 : ℂ) ^ m / (m.factorial : ℂ)) * (t.1 : ℂ) ^ m * Complex.exp (-z₀ * (t.1 : ℂ)),
    by fun_prop⟩

private lemma hasSum_complexPowExpContMap (T : ℝ) (z₀ w : ℂ) :
    HasSum (fun m : ℕ ↦ w ^ m • complexPowExpContMap T m z₀)
      ⟨fun t ↦ Complex.exp (-(z₀ + w) * (t.1 : ℂ)), by fun_prop⟩ := by
  have hbound : ∀ m : ℕ, ‖w ^ m • complexPowExpContMap T m z₀‖ ≤
      Real.exp (‖z₀‖ * |T|) * ((‖w‖ * |T|) ^ m / (m.factorial : ℝ)) := fun m ↦ by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    have ht : |t.1| ≤ |T| := (abs_of_nonneg t.2.1).trans_le (t.2.2.trans (le_abs_self T))
    have hexp : ‖Complex.exp (-z₀ * (t.1 : ℂ))‖ ≤ Real.exp (‖z₀‖ * |T|) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ht (norm_nonneg z₀)
    simp only [ContinuousMap.smul_apply, complexPowExpContMap, ContinuousMap.coe_mk, smul_eq_mul,
      norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs]
    have hpow : (‖w‖ * |t.1|) ^ m / (m.factorial : ℝ) ≤ (‖w‖ * |T|) ^ m / (m.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left ht (norm_nonneg w)) m) (Nat.cast_nonneg _)
    calc
      ‖w‖ ^ m * (1 / (m.factorial : ℝ) * |t.1| ^ m * ‖Complex.exp (-z₀ * (t.1 : ℂ))‖)
        = (‖w‖ * |t.1|) ^ m / (m.factorial : ℝ) * ‖Complex.exp (-z₀ * (t.1 : ℂ))‖ := by
          rw [mul_pow]; ring
      _ ≤ Real.exp (‖z₀‖ * |T|) * ((‖w‖ * |T|) ^ m / (m.factorial : ℝ)) := by
          nlinarith [mul_le_mul hpow hexp (norm_nonneg _) (by positivity)]
  have hsumm : Summable (fun m : ℕ ↦ w ^ m • complexPowExpContMap T m z₀) :=
    Summable.of_norm_bounded ((Real.summable_pow_div_factorial (‖w‖ * |T|)).mul_left _) hbound
  have htsum : ∑' m : ℕ, w ^ m • complexPowExpContMap T m z₀ =
      ⟨fun t ↦ Complex.exp (-(z₀ + w) * (t.1 : ℂ)), by fun_prop⟩ := by
    ext t; change ContinuousMap.evalCLM ℂ t (∑' m : ℕ, _) = _
    rw [(ContinuousMap.evalCLM ℂ t).map_tsum hsumm]
    have hterm : (fun m : ℕ ↦ ContinuousMap.evalCLM ℂ t (w ^ m • complexPowExpContMap T m z₀)) =
        fun m : ℕ ↦ ((-w * (t.1 : ℂ)) ^ m / (m.factorial : ℂ)) *
          Complex.exp (-z₀ * (t.1 : ℂ)) := by
      ext m; simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
        complexPowExpContMap, ContinuousMap.coe_mk, smul_eq_mul]
      rw [show -w * (t.1 : ℂ) = (-1 : ℂ) * w * (t.1 : ℂ) by ring, mul_pow, mul_pow]; ring
    rw [hterm, tsum_mul_right, ← congrFun NormedSpace.exp_eq_tsum_div (-w * (t.1 : ℂ)),
      ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add]; simp only [ContinuousMap.coe_mk]; congr 1; ring
  exact htsum ▸ hsumm.hasSum

/-- The complexified Laplace functional `laplaceDualEntire T Λ` is entire on $\mathbb{C}$. -/
theorem analyticOnNhd_laplaceDualEntire (T : ℝ) (Λ : C(Set.Icc (0 : ℝ) T, ℝ) →L[ℝ] ℝ) :
    AnalyticOnNhd ℂ (laplaceDualEntire T Λ) Set.univ := fun z₀ _ ↦ by
  refine HasFPowerSeriesAt.analyticAt (p := FormalMultilinearSeries.ofScalars ℂ
    (fun m ↦ complexifyDual T Λ (complexPowExpContMap T m z₀))) ?_
  rw [hasFPowerSeriesAt_iff]
  refine Filter.Eventually.of_forall fun w ↦ ?_
  simp only [FormalMultilinearSeries.coeff_ofScalars]
  have hmap := (hasSum_complexPowExpContMap T z₀ w).map (complexifyDual T Λ)
    (complexifyDual T Λ).continuous
  have hval : complexifyDual T Λ ⟨fun t ↦ Complex.exp (-(z₀ + w) * (t.1 : ℂ)), by fun_prop⟩ =
      laplaceDualEntire T Λ (z₀ + w) := rfl
  rw [hval] at hmap
  exact hmap.congr_fun fun n ↦ by simp [Function.comp_apply, map_smul]

/-- Real uniform power-series expansion of `expDecayContMap T (α_star + h)` around
$\alpha_\star > 0$ in $C([0, T], \mathbb{R})$. -/
theorem hasSum_expDecayContMap_shift {T α_star : ℝ} (hα_star : 0 < α_star) (h : ℝ) :
    HasSum (fun m : ℕ ↦ ((-h) ^ m / (m.factorial : ℝ)) • powMulExpContMap T m α_star)
      (expDecayContMap T (α_star + h)) := by
  have hbound : ∀ m : ℕ, ‖((-h) ^ m / (m.factorial : ℝ)) • powMulExpContMap T m α_star‖ ≤
      (|h| * |T|) ^ m / (m.factorial : ℝ) := fun m ↦ by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    have ht : |t.1| ≤ |T| := (abs_of_nonneg t.2.1).trans_le (t.2.2.trans (le_abs_self T))
    have hexp : Real.exp (-α_star * t.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.2.1])
    simp only [ContinuousMap.smul_apply, powMulExpContMap_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_div, abs_pow, abs_neg, Nat.abs_cast, abs_of_pos (Real.exp_pos _)]
    calc
      |h| ^ m / (m.factorial : ℝ) * (|t.1| ^ m * Real.exp (-α_star * t.1))
        ≤ |h| ^ m / (m.factorial : ℝ) * (|T| ^ m * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht m) hexp
            (Real.exp_pos _).le (by positivity)) (by positivity)
      _ = (|h| * |T|) ^ m / (m.factorial : ℝ) := by rw [mul_pow]; ring
  have hsumm : Summable (fun m : ℕ ↦
      ((-h) ^ m / (m.factorial : ℝ)) • powMulExpContMap T m α_star) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial (|h| * |T|)) hbound
  have htsum : ∑' m : ℕ, ((-h) ^ m / (m.factorial : ℝ)) • powMulExpContMap T m α_star =
      expDecayContMap T (α_star + h) := by
    ext t; change ContinuousMap.evalCLM ℝ t (∑' m : ℕ, _) = _
    rw [(ContinuousMap.evalCLM ℝ t).map_tsum hsumm]
    have hterm : (fun m : ℕ ↦ ContinuousMap.evalCLM ℝ t
        (((-h) ^ m / (m.factorial : ℝ)) • powMulExpContMap T m α_star)) =
        fun m : ℕ ↦ ((-h * t.1) ^ m / (m.factorial : ℝ)) * Real.exp (-α_star * t.1) := by
      ext m
      simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, powMulExpContMap_apply,
        smul_eq_mul, mul_pow]
      ring
    rw [hterm, tsum_mul_right, ← congrFun NormedSpace.exp_eq_tsum_div (-h * t.1),
      ← Real.exp_eq_exp_ℝ, ← Real.exp_add, expDecayContMap_apply]; congr 1; ring
  exact htsum ▸ hsumm.hasSum

/-- Identity-theorem step: if $\Lambda(e^{-\alpha \cdot}) = 0$ on $[\alpha_0, \alpha_1]$ with
$\alpha_0 < \alpha_1$, then `laplaceDualEntire T Λ` vanishes identically on $\mathbb{C}$. -/
theorem laplaceDualEntire_eq_zero_of_vanish_Icc {T α₀ α₁ : ℝ} (hα : α₀ < α₁)
    {Λ : C(Set.Icc (0 : ℝ) T, ℝ) →L[ℝ] ℝ}
    (hvan : ∀ α ∈ Set.Icc α₀ α₁, Λ (expDecayContMap T α) = 0) :
    ∀ z : ℂ, laplaceDualEntire T Λ z = 0 := by
  let α_star : ℝ := (α₀ + α₁) / 2
  let seq : ℕ → ℂ := fun n ↦ ((α_star + (α₁ - α₀) / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ)
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds (α_star : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp <| by
      simpa [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          (zero_lt_two : (0 : ℝ) < 2)))
  have hseq_ne : ∀ n : ℕ, seq n ≠ (α_star : ℂ) := fun n h ↦ by
    have hpos : 0 < (α₁ - α₀) / (2 * ((n : ℝ) + 1)) := div_pos (by linarith) (by positivity)
    linarith [Complex.ofReal_injective h]
  have hseq_zero : ∀ n : ℕ, laplaceDualEntire T Λ (seq n) = 0 := fun n ↦ by
    have hpos : 0 < (α₁ - α₀) / (2 * ((n : ℝ) + 1)) := div_pos (by linarith) (by positivity)
    have hle : (α₁ - α₀) / (2 * ((n : ℝ) + 1)) ≤ (α₁ - α₀) / 2 := div_le_div_of_nonneg_left
      (by linarith) (zero_lt_two : (0 : ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hmem : α_star + (α₁ - α₀) / (2 * ((n : ℝ) + 1)) ∈ Set.Icc α₀ α₁ :=
      ⟨by dsimp [α_star]; linarith, by dsimp [α_star]; linarith⟩
    dsimp only [seq]; rw [laplaceDualEntire_ofReal, hvan _ hmem, Complex.ofReal_zero]
  have hnhds : Filter.Tendsto seq Filter.atTop (nhdsWithin (α_star : ℂ) {(α_star : ℂ)}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hseq_tendsto, Filter.Eventually.of_forall hseq_ne⟩
  intro z
  exact (analyticOnNhd_laplaceDualEntire T Λ).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ (α_star : ℂ))
    (hnhds.frequently ((Filter.Eventually.of_forall hseq_zero).frequently)) (Set.mem_univ z)

/-- Vanishing of $\Lambda$ on $[\alpha_0, \alpha_1]$ with $0 < \alpha_0 < \alpha_1$ implies
$\Lambda(t^m e^{-\alpha_\star t}) = 0$ at $\alpha_\star = (\alpha_0 + \alpha_1)/2$ for all $m$. -/
theorem apply_powMulExpContMap_eq_zero {T α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα : α₀ < α₁)
    {Λ : C(Set.Icc (0 : ℝ) T, ℝ) →L[ℝ] ℝ}
    (hvan : ∀ α ∈ Set.Icc α₀ α₁, Λ (expDecayContMap T α) = 0) (m : ℕ) :
    Λ (powMulExpContMap T m ((α₀ + α₁) / 2)) = 0 := by
  let α_star : ℝ := (α₀ + α₁) / 2
  have hα_star_pos : 0 < α_star := by dsimp [α_star]; linarith
  have hreal_ps : HasFPowerSeriesAt (fun h : ℝ ↦ Λ (expDecayContMap T (α_star + h)))
      (FormalMultilinearSeries.ofScalars ℝ
        (fun n ↦ ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * Λ (powMulExpContMap T n α_star))) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Filter.Eventually.of_forall fun h ↦ ?_
    simp only [FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul]
    convert (hasSum_expDecayContMap_shift (T := T) hα_star_pos h).map Λ Λ.continuous using 2 with n
    simp only [Function.comp_apply, map_smul, smul_eq_mul]
    rw [show (-h) ^ n = (-1 : ℝ) ^ n * h ^ n by rw [← mul_pow]; ring]; ring
  have hfun_zero : (fun h : ℝ ↦ Λ (expDecayContMap T (α_star + h))) = 0 := by
    ext h; have hc := laplaceDualEntire_eq_zero_of_vanish_Icc hα hvan ((α_star + h : ℝ) : ℂ)
    rw [laplaceDualEntire_ofReal] at hc; exact Complex.ofReal_eq_zero.mp hc
  rw [hfun_zero] at hreal_ps
  have hcoeff :=
    congrFun ((FormalMultilinearSeries.ofScalars_series_eq_zero ℝ).mp hreal_ps.eq_zero) m
  have hfac_ne : (-1 : ℝ) ^ m / (m.factorial : ℝ) ≠ 0 :=
    div_ne_zero (pow_ne_zero m (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  exact (mul_eq_zero.mp hcoeff).resolve_left hfac_ne

private lemma dual_eq_zero_of_vanish_Icc {T α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα : α₀ < α₁)
    {Λ : C(Set.Icc (0 : ℝ) T, ℝ) →L[ℝ] ℝ}
    (hvan : ∀ α ∈ Set.Icc α₀ α₁, Λ (expDecayContMap T α) = 0) : Λ = 0 := by
  let α_star : ℝ := (α₀ + α₁) / 2
  have hmom := apply_powMulExpContMap_eq_zero hα₀ hα hvan
  have hpoly : ∀ p ∈ polynomialFunctions (Set.Icc (0 : ℝ) T),
      Λ (p * expDecayContMap T α_star) = 0 := by
    intro p hp; rw [← SetLike.mem_coe, polynomialFunctions_coe] at hp; rcases hp with ⟨P, rfl⟩
    refine Polynomial.induction_on' P (fun _ _ h₁ h₂ ↦ by rw [map_add, add_mul, map_add, h₁, h₂,
      add_zero]) fun n a ↦ ?_
    have hmon : Polynomial.toContinuousMapOnAlgHom (Set.Icc (0 : ℝ) T) (Polynomial.monomial n a) *
        expDecayContMap T α_star = a • powMulExpContMap T n α_star := by ext t; simp [mul_assoc]
    rw [hmon, map_smul, hmom n, smul_zero]
  ext g; simp only [zero_apply]
  let φ : C(Set.Icc (0 : ℝ) T, ℝ) → ℝ := fun q ↦ Λ (q * expDecayContMap T α_star)
  have hclosed : IsClosed {q : C(Set.Icc (0 : ℝ) T, ℝ) | φ q = 0} :=
    isClosed_eq (Λ.continuous.comp (continuous_id.mul continuous_const)) continuous_const
  let q₀ : C(Set.Icc (0 : ℝ) T, ℝ) := g * expDecayContMap T (-α_star)
  have hq₀ : q₀ ∈ (polynomialFunctions (Set.Icc (0 : ℝ) T)).topologicalClosure := by
    rw [polynomialFunctions_closure_eq_top 0 T]; trivial
  have hφ0 : φ q₀ = 0 := (closure_minimal (fun p hp ↦ hpoly p hp) hclosed) hq₀
  have hinv : q₀ * expDecayContMap T α_star = g := by
    ext t; simp only [q₀, ContinuousMap.mul_apply, expDecayContMap_apply, mul_assoc, ← Real.exp_add]
    rw [show - -α_star * t.1 + -α_star * t.1 = 0 by ring, Real.exp_zero, mul_one]
  simpa [φ, hinv] using hφ0

/-- Topological closure of $\mathrm{span}\{t \mapsto e^{-\alpha t} :
\alpha \in [\alpha_0, \alpha_1]\}$ equals $\top$ in $C([0, T], \mathbb{R})$ for
$0 < \alpha_0 < \alpha_1$. -/
theorem temporal_exp_span_topologicalClosure_eq_top {α₀ α₁ T : ℝ} (hα₀ : 0 < α₀)
    (hα : α₀ < α₁) :
    (Submodule.span ℝ (expDecayContMap T '' Set.Icc α₀ α₁)).topologicalClosure = ⊤ := by
  let K := Submodule.span ℝ (expDecayContMap T '' Set.Icc α₀ α₁)
  by_contra hne
  have hex : ∃ f : C(Set.Icc (0 : ℝ) T, ℝ), f ∉ K.topologicalClosure := by
    by_contra hall; push Not at hall; exact hne (Submodule.eq_top_iff'.mpr hall)
  rcases hex with ⟨f, hf⟩
  obtain ⟨Λ, u, hfu, huK⟩ := geometric_hahn_banach_point_closed K.topologicalClosure.convex
    K.isClosed_topologicalClosure hf
  have hu_neg : u < 0 := by simpa using huK 0 K.topologicalClosure.zero_mem
  have hΛ_K : ∀ g ∈ K, Λ g = 0 := fun g hg ↦ by
    by_contra hg0
    have hsmul := huK (((u - 1) / Λ g) • g)
      (K.le_topologicalClosure (K.smul_mem ((u - 1) / Λ g) hg))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hg0] at hsmul; linarith
  have hΛ0 : Λ = 0 := dual_eq_zero_of_vanish_Icc hα₀ hα fun α hα_m ↦
    hΛ_K _ (Submodule.subset_span ⟨α, hα_m, rfl⟩)
  rw [hΛ0] at hfu; simp only [zero_apply] at hfu; linarith

/-- Uniform density of $\mathrm{span}\{t \mapsto e^{-\alpha t} : \alpha \in [\alpha_0, \alpha_1]\}$
in $C([0, T], \mathbb{R})$ for $0 < \alpha_0 < \alpha_1$. -/
theorem dense_temporal_exp_span {α₀ α₁ T : ℝ} (hα₀ : 0 < α₀) (hα : α₀ < α₁) :
    Dense ((Submodule.span ℝ (expDecayContMap T '' Set.Icc α₀ α₁) :
      Set C(Set.Icc (0 : ℝ) T, ℝ))) := by
  rw [dense_iff_closure_eq]
  exact congrArg SetLike.coe (temporal_exp_span_topologicalClosure_eq_top hα₀ hα)

/-- Topological closure of $\mathrm{span}\{t \mapsto e^{-t / \tau} :
\tau \in [\tau_{\min}, \tau_{\max}]\}$ equals $\top$ in $C([0, T], \mathbb{R})$ for
$0 < \tau_{\min} < \tau_{\max}$. -/
theorem invTau_exp_span_topologicalClosure_eq_top {tauMin tauMax T : ℝ}
    (htau_pos : 0 < tauMin) (htau_lt : tauMin < tauMax) :
    (Submodule.span ℝ (invTauExpContMap T '' Set.Icc tauMin tauMax)).topologicalClosure = ⊤ := by
  have himg : invTauExpContMap T '' Set.Icc tauMin tauMax =
      expDecayContMap T '' Set.Icc tauMax⁻¹ tauMin⁻¹ := by
    ext g; simp only [Set.mem_image]; constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ⁻¹, ⟨inv_anti₀ (lt_of_lt_of_le htau_pos hτ.1) hτ.2, inv_anti₀ htau_pos hτ.1⟩,
        by ext t; simp [div_eq_inv_mul]⟩
    · rintro ⟨α, hα, rfl⟩
      have hmax : 0 < tauMax := htau_pos.trans htau_lt
      have hα_pos : 0 < α := lt_of_lt_of_le (inv_pos.mpr hmax) hα.1
      exact ⟨α⁻¹, ⟨by simpa using inv_anti₀ hα_pos hα.2,
        by simpa using inv_anti₀ (inv_pos.mpr hmax) hα.1⟩, by ext t; simp [div_eq_inv_mul]⟩
  rw [himg]
  exact temporal_exp_span_topologicalClosure_eq_top (inv_pos.mpr (htau_pos.trans htau_lt))
    (inv_strictAnti₀ htau_pos htau_lt)

/-- Uniform density of $\mathrm{span}\{t \mapsto e^{-t / \tau} :
\tau \in [\tau_{\min}, \tau_{\max}]\}$ in $C([0, T], \mathbb{R})$ for
$0 < \tau_{\min} < \tau_{\max}$. -/
theorem dense_invTau_exp_span {tauMin tauMax T : ℝ} (htau_pos : 0 < tauMin)
    (htau_lt : tauMin < tauMax) :
    Dense ((Submodule.span ℝ (invTauExpContMap T '' Set.Icc tauMin tauMax) :
      Set C(Set.Icc (0 : ℝ) T, ℝ))) := by
  rw [dense_iff_closure_eq]
  exact congrArg SetLike.coe (invTau_exp_span_topologicalClosure_eq_top htau_pos htau_lt)

/-! ### 2. Spatial Tanh Ridge Density and Affine Reparameterization -/

/-- Exact affine rescaling identity $\sigma(y) = \tfrac{1}{2}\tanh(y/2) + \tfrac{1}{2}$. -/
theorem sigmoid_eq_half_tanh_add_half (y : ℝ) :
    Real.sigmoid y = 2⁻¹ * Real.tanh (y / 2) + 2⁻¹ := by
  rw [Real.sigmoid_def, Real.tanh_eq, show -y = -(y / 2) + -(y / 2) by ring,
    Real.exp_add, Real.exp_neg]
  have hexp_pos : 0 < Real.exp (y / 2) := Real.exp_pos _
  field_simp [hexp_pos.ne', show Real.exp (y / 2) + (Real.exp (y / 2))⁻¹ ≠ 0 by positivity,
    show 1 + (Real.exp (y / 2))⁻¹ * (Real.exp (y / 2))⁻¹ ≠ 0 by positivity]
  ring

/-- `Real.tanh 1` is nonzero, allowing constants to be represented as bias-only `Real.tanh`
units. -/
theorem tanh_one_ne_zero : Real.tanh (1 : ℝ) ≠ 0 := by
  rw [Real.tanh_eq]
  exact (div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) (by positivity)).ne'

/-- Uniform approximation of any continuous function on a compact set
$X \subseteq \mathbb{R}^d$ by a finite bias-free linear combination of $\tanh$ ridge profiles. -/
theorem exists_tanh_ridge_approx_compact {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsCompact X) (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (a : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ),
      ∀ x : X, |f x - ∑ i : Fin N, c i * Real.tanh (⟪a i, x.1⟫ + b i)| < ε := by
  classical
  let fExt : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ if hy : y ∈ X then f ⟨y, hy⟩ else 0
  have hfExt_on : ContinuousOn fExt X := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hdom : X.domRestrict fExt = f := by ext x; simp [fExt, x.2]
    rw [hdom]; exact f.continuous
  obtain ⟨M, W₁, b₁, w₂, b₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hX hfExt_on hε
  let cConst : ℝ := b₂ + ∑ k : Fin M, 2⁻¹ * w₂ k
  let c : Fin (M + 1) → ℝ := Fin.lastCases (cConst / Real.tanh 1) (fun k ↦ 2⁻¹ * w₂ k)
  let a : Fin (M + 1) → EuclideanSpace ℝ (Fin d) :=
    Fin.lastCases 0 (fun k ↦ (2⁻¹ : ℝ) • WithLp.toLp 2 (W₁ k))
  let b : Fin (M + 1) → ℝ := Fin.lastCases 1 (fun k ↦ b₁ k / 2)
  refine ⟨M + 1, c, a, b, fun x ↦ ?_⟩
  have hmul : ∀ k : Fin M, (W₁.mulVec x.1.ofLp) k = ⟪WithLp.toLp 2 (W₁ k), x.1⟫ := fun k ↦ by
    simp only [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsum_eq : ∑ i : Fin (M + 1), c i * Real.tanh (⟪a i, x.1⟫ + b i) =
      (NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar
        Real.sigmoid rfl rfl x.1 := by
    rw [Fin.sum_univ_castSucc, NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer]
    simp only [c, a, b, Fin.lastCases_last, Fin.lastCases_castSucc, inner_zero_left, zero_add,
      div_mul_cancel₀ _ tanh_one_ne_zero, inner_smul_left, RCLike.conj_to_real]
    have hlin : ∀ k : Fin M, 2⁻¹ * ⟪WithLp.toLp 2 (W₁ k), x.1⟫ + b₁ k / 2 =
        ((W₁.mulVec x.1.ofLp) k + b₁ k) / 2 := fun k ↦ by rw [hmul k]; ring
    have hstep : (∑ k : Fin M, 2⁻¹ * w₂ k * Real.tanh (((W₁.mulVec x.1.ofLp) k + b₁ k) / 2)) +
        (b₂ + ∑ k : Fin M, 2⁻¹ * w₂ k) =
        (∑ k : Fin M, w₂ k * (2⁻¹ * Real.tanh (((W₁.mulVec x.1.ofLp) k + b₁ k) / 2) + 2⁻¹)) +
          b₂ := by
      rw [← add_assoc, add_right_comm _ b₂, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [hlin, cConst, hstep, ← sigmoid_eq_half_tanh_add_half]
  rw [hsum_eq, abs_sub_comm]
  simpa [fExt, x.2] using happrox x.1 x.2

/-- Exact invariance of affine inner-product profiles $\mathbf{x} \mapsto \langle \mathbf{a},
\mathbf{x} \rangle + b$ under any invertible affine equivalence $\zeta$ on $\mathbb{R}^d$. -/
theorem exists_affineEquiv_inner_add_eq {d : ℕ}
    (ζ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ∃ (a' : EuclideanSpace ℝ (Fin d)) (b' : ℝ), ∀ x, ⟪a', ζ x⟫ + b' = ⟪a, x⟫ + b := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := ζ.symm.linear.toLinearMap
  let z0 : EuclideanSpace ℝ (Fin d) := 0
  refine ⟨LinearMap.adjoint L a, ⟪a, ζ.symm z0⟫ + b, fun x ↦ ?_⟩
  have hx : x = L (ζ x) + ζ.symm z0 := by
    calc
      x = ζ.symm (ζ x) := (ζ.symm_apply_apply x).symm
      _ = ζ.symm ((ζ x -ᵥ z0) +ᵥ z0) := by rw [vsub_vadd]
      _ = ζ.symm.linear (ζ x -ᵥ z0) +ᵥ ζ.symm z0 := ζ.symm.map_vadd z0 (ζ x -ᵥ z0)
      _ = L (ζ x) + ζ.symm z0 := by simp [L, z0, vsub_eq_sub, vadd_eq_add]
  rw [LinearMap.adjoint_inner_left L (ζ x) a, ← add_assoc, ← inner_add_right, ← hx]

end Papers.arxiv_2606_15571
