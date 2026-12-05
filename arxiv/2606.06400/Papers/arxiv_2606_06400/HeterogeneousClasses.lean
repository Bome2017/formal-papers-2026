module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henk Mulder, "Analytic patch trees: branch
   interface inheritance and fractal dimension fields", arXiv:2606.06400 (v1),
   https://arxiv.org/abs/2606.06400v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06400.Conformal
public import Papers.arxiv_2606_06400.Defs
public import Papers.arxiv_2606_06400.Foliation
public import Papers.arxiv_2606_06400.UniformClasses
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.PDE.FrobeniusSystem.ParametricODE
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interface-Modifying Patch Tree Evolution

Formalization of Section 4.2 (`\label{sec:heterogeneous}`, interface-modifying evolution,
`\eqref{eq:rho_nonuniform}`–`\eqref{eq:interface_evolution_nonuniform}`) of Henk Mulder,
*Analytic patch trees: branch interface inheritance and fractal dimension fields*
(`arXiv:2606.06400v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `heterogeneousRho`, `sinusoidalRho₀Deriv`, `hasDerivAt_sinusoidalRho₀`,
  `analyticOnNhd_sinusoidalRho₀Deriv`, `heterogeneousRho_pos`, `analyticOnNhd_heterogeneousRho`:
  spatially varying progression field $\rho(s_1, s_2) = \rho_b(s_1)\, A^{s_2}$ with sinusoidal
  profile $\rho_b(s_1)$, its transverse derivative, strict positivity, and global real-analyticity.
- `heterogeneousTheta`, `analyticOnNhd_heterogeneousTheta`, `heterogeneousDisplacementVector`,
  `heterogeneousDisplacementVector_eq_complex`, `heterogeneousDisplacementVector_ne_zero`,
  `heterogeneousDisplacementVector_zero_omega`: linearly rotating angle field
  $\theta(s_2) = \theta_0 + \omega s_2$, longitudinal displacement vector $v$, closed-form complex
  evaluation, and unconditional non-vanishing for $A \in (0, 1)$ and $L > 0$.
- `heterogeneousRealisation`, `baseInterface_heterogeneousRealisation`,
  `heterogeneousRealisation_eq_add_smul`, `hasDerivAt_heterogeneousRealisation_snd`,
  `heterogeneousTipInterface`, `heterogeneousTipInterface_eq_add_smul`: patch realisation,
  factorization $\gamma(s_1, s_2) = \Gamma_0(s_1) + \rho_b(s_1)\, v(s_2)$, and evolved tip
  interface $\Gamma_1(s_1) = \Gamma_0(s_1) + \rho_b(s_1)\, v$.
- `heterogeneousGeneratorSystem`, `compatible_heterogeneousGeneratorSystem`,
  `heterogeneousPatchState`, `heterogeneousAnalyticPatchTree`,
  `heterogeneousAnalyticPatchTree_interfaceEvolution`: Frobenius-compatible accumulative generator
  system and `AnalyticPatchTree N 2 2` instance across recursive branch words.
- `heterogeneousTipInterface_midpoint_defect`, `heterogeneousTipInterface_not_affine_image`:
  collinearity defect at $s_1 = W / 2$ proving that the evolved tip interface is not the image of
  the straight base interface under any affine map on $\mathbb{R}^2$.

## Source correspondence

- `AG2_final.tex` (`arXiv:2606.06400v1`):
  - Section 4.2, `\eqref{eq:rho_nonuniform}`–
    `\eqref{eq:interface_evolution_nonuniform}`, and Figure 2: `heterogeneousRho`,
    `sinusoidalRho₀Deriv`,
    `heterogeneousTheta`, `heterogeneousDisplacementVector`,
    `heterogeneousDisplacementVector_ne_zero`, `heterogeneousRealisation`,
    `heterogeneousTipInterface`, `heterogeneousGeneratorSystem`, `heterogeneousPatchState`,
    `heterogeneousAnalyticPatchTree`, `heterogeneousAnalyticPatchTree_interfaceEvolution`,
    `heterogeneousTipInterface_midpoint_defect`, `heterogeneousTipInterface_not_affine_image`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_06400

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Section 1: Private Coordinate and Integral Helpers -/

section Helpers

private lemma vec2_eq_smul_add_smul (a b : ℝ) :
    !₂[a, b] = a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private lemma analyticAt_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ : E → ℝ} {x : E} (h₀ : AnalyticAt ℝ f₀ x) (h₁ : AnalyticAt ℝ f₁ x) :
    AnalyticAt ℝ (fun y ↦ !₂[f₀ y, f₁ y]) x := by
  have hEq : (fun y ↦ !₂[f₀ y, f₁ y]) = fun y ↦
      f₀ y • EuclideanSpace.single 0 (1 : ℝ) + f₁ y • EuclideanSpace.single 1 (1 : ℝ) :=
    funext fun y ↦ vec2_eq_smul_add_smul _ _
  rw [hEq]; exact (h₀.smul analyticAt_const).add (h₁.smul analyticAt_const)

private lemma continuous_vec2_cos_sin {f : ℝ → ℝ} {U : Set ℝ} (hf : ContinuousOn f U) :
    ContinuousOn (fun t ↦ !₂[Real.cos (f t), Real.sin (f t)]) U := by
  have hEq : (fun t ↦ !₂[Real.cos (f t), Real.sin (f t)]) = fun t ↦
      Real.cos (f t) • EuclideanSpace.single 0 (1 : ℝ) +
        Real.sin (f t) • EuclideanSpace.single 1 (1 : ℝ) :=
    funext fun t ↦ vec2_eq_smul_add_smul _ _
  rw [hEq]
  exact ((Real.continuous_cos.comp_continuousOn hf).smul continuousOn_const).add
    ((Real.continuous_sin.comp_continuousOn hf).smul continuousOn_const)

private lemma complexToEuclidean2_exp_I_mul (α : ℝ) :
    complexToEuclidean2 (Complex.exp (Complex.I * α)) = !₂[Real.cos α, Real.sin α] := by
  rw [mul_comm Complex.I, Complex.exp_mul_I]
  ext i; fin_cases i <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma fderiv_one_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {v : F} {x : ℝ} (hd : HasDerivAt f v x) : fderiv ℝ f x 1 = v := by
  simp [hd.hasFDerivAt.fderiv]

private lemma analyticOnNhd_intervalIntegral_zero {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {U : Set ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (h0 : (0 : ℝ) ∈ U) (hφ : AnalyticOnNhd ℝ φ U) :
    AnalyticOnNhd ℝ (fun t ↦ ∫ u in (0 : ℝ)..t, φ u) U := fun t₀ ht₀ ↦ by
  let toFin := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  let ofFin := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  have hf : AnalyticAt ℝ (fun q : (Fin 0 → ℝ) × ℝ × (Fin 2 → ℝ) ↦ toFin (φ q.2.1))
      ((0 : Fin 0 → ℝ), t₀, (0 : Fin 2 → ℝ)) := (toFin.analyticAt _).comp_of_eq
    ((hφ t₀ ht₀).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl) rfl
  obtain ⟨δ, hδ_pos, r, hr_pos, Y, hY_an, hY_init, hY_ode⟩ :=
    PDE.exists_analyticAt_parametric_ode hf analyticAt_const
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  let G : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ofFin (Y (t, 0))
  have hG_an : AnalyticAt ℝ G t₀ := (ofFin.analyticAt _).comp_of_eq
    ((hY_an (t₀, 0) ⟨Metric.mem_ball_self hδ_pos, Metric.mem_ball_self hr_pos⟩).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl) rfl
  have hG_init : G t₀ = 0 := by
    rw [show G t₀ = ofFin (Y (t₀, 0)) from rfl, hY_init 0 (Metric.mem_ball_self hr_pos), map_zero]
  have hEq : (fun t ↦ ∫ u in (0 : ℝ)..t, φ u) =ᶠ[𝓝 t₀]
      fun t ↦ (∫ u in (0 : ℝ)..t₀, φ u) + G t := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ (lt_min hδ_pos hε_pos)) fun t ht ↦ ?_
    have h0t₀ : IntervalIntegrable φ volume 0 t₀ :=
      (hφ.continuousOn.mono (hconv.ordConnected.uIcc_subset h0 ht₀)).intervalIntegrable
    have ht₀t : IntervalIntegrable φ volume t₀ t :=
      (hφ.continuousOn.mono (hconv.ordConnected.uIcc_subset ht₀
        (hε_sub (ht.trans_le (min_le_right δ ε))))).intervalIntegrable
    have huIcc : Set.uIcc t₀ t ⊆ Metric.ball t₀ (min δ ε) :=
      (convex_ball t₀ (min δ ε)).ordConnected.uIcc_subset
        (Metric.mem_ball_self (lt_min hδ_pos hε_pos)) ht
    have hG_deriv : ∀ τ ∈ Set.uIcc t₀ t, HasDerivAt G (φ τ) τ := fun τ hτ ↦ by
      have hd := ofFin.hasFDerivAt.comp_hasDerivAt τ
        (hY_ode τ ((huIcc hτ).trans_le (min_le_left δ ε)) 0 (Metric.mem_ball_self hr_pos))
      have hval : ofFin (toFin (φ τ)) = φ τ :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm_apply_apply (φ τ)
      simpa [G, Function.comp_def, hval] using hd
    have hftc : ∫ u in t₀..t, φ u = G t - G t₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv ht₀t
    dsimp only; rw [← intervalIntegral.integral_add_adjacent_intervals h0t₀ ht₀t,
      hftc, hG_init, sub_zero]
  exact (analyticAt_const.add hG_an).congr hEq.symm

end Helpers

/-! ### Section 2: Interface-Modifying Evolution -/

section HeterogeneousEvolution

/-- Spatially varying progression field $\rho(s_1, s_2) = \rho_b(s_1)\, A^{s_2}$. -/
def heterogeneousRho (W ρ_min ρ_max A : ℝ) (s : ℝ × ℝ) : ℝ :=
  sinusoidalRho₀ W ρ_min ρ_max s.1 * A ^ s.2

/-- Definitional unfolding of `heterogeneousRho`. -/
lemma heterogeneousRho_def (W ρ_min ρ_max A : ℝ) (s : ℝ × ℝ) :
    heterogeneousRho W ρ_min ρ_max A s = sinusoidalRho₀ W ρ_min ρ_max s.1 * A ^ s.2 := by rfl

/-- Pointwise evaluation of `heterogeneousRho`. -/
@[simp, grind =] lemma heterogeneousRho_apply (W ρ_min ρ_max A : ℝ) (s : ℝ × ℝ) :
    heterogeneousRho W ρ_min ρ_max A s = sinusoidalRho₀ W ρ_min ρ_max s.1 * A ^ s.2 := by rfl

/-- Transverse derivative of `sinusoidalRho₀ W ρ_min ρ_max`. -/
def sinusoidalRho₀Deriv (W ρ_min ρ_max c : ℝ) : ℝ := (ρ_max - ρ_min) *
  (2 * Real.sin (Real.pi * c / W) * Real.cos (Real.pi * c / W) * (Real.pi / W))

/-- Pointwise evaluation of `sinusoidalRho₀Deriv`. -/
@[simp, grind =] lemma sinusoidalRho₀Deriv_apply (W ρ_min ρ_max c : ℝ) :
    sinusoidalRho₀Deriv W ρ_min ρ_max c = (ρ_max - ρ_min) *
      (2 * Real.sin (Real.pi * c / W) * Real.cos (Real.pi * c / W) * (Real.pi / W)) := by rfl

/-- `HasDerivAt` for `sinusoidalRho₀ W ρ_min ρ_max` everywhere on `ℝ`. -/
theorem hasDerivAt_sinusoidalRho₀ (W ρ_min ρ_max c : ℝ) :
    HasDerivAt (sinusoidalRho₀ W ρ_min ρ_max) (sinusoidalRho₀Deriv W ρ_min ρ_max c) c := by
  have harg0 : HasDerivAt (fun x : ℝ ↦ (Real.pi / W) * x) (Real.pi / W) c := by
    simpa using (hasDerivAt_id c).const_mul (Real.pi / W)
  have harg : HasDerivAt (fun x : ℝ ↦ Real.pi * x / W) (Real.pi / W) c :=
    harg0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by ring)
  refine (((harg.sin.pow 2).const_mul (ρ_max - ρ_min)).const_add ρ_min).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [sinusoidalRho₀_apply]) |>.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, sinusoidalRho₀Deriv_apply]; ring

/-- Global real-analyticity of `sinusoidalRho₀Deriv W ρ_min ρ_max`. -/
theorem analyticOnNhd_sinusoidalRho₀Deriv (W ρ_min ρ_max : ℝ) :
    AnalyticOnNhd ℝ (sinusoidalRho₀Deriv W ρ_min ρ_max) Set.univ := by
  rw [funext (sinusoidalRho₀Deriv_apply W ρ_min ρ_max)]
  have harg : AnalyticOnNhd ℝ (fun c : ℝ ↦ Real.pi * c / W) Set.univ :=
    (analyticOnNhd_const.mul analyticOnNhd_id).div_const
  exact analyticOnNhd_const.mul
    (((analyticOnNhd_const.mul (Real.analyticOnNhd_sin.comp harg (Set.mapsTo_univ _ _))).mul
      (Real.analyticOnNhd_cos.comp harg (Set.mapsTo_univ _ _))).mul analyticOnNhd_const)

/-- Strict positivity of `heterogeneousRho` when `0 < ρ_min < ρ_max` and `0 < A`. -/
theorem heterogeneousRho_pos {W ρ_min ρ_max A : ℝ} (hρ_min : 0 < ρ_min)
    (hρ_lt : ρ_min < ρ_max) (hA : 0 < A) (s : ℝ × ℝ) :
    0 < heterogeneousRho W ρ_min ρ_max A s :=
  mul_pos (hρ_min.trans_le (sinusoidalRho₀_mem_Icc W hρ_lt s.1).1) (Real.rpow_pos_of_pos hA s.2)

/-- Global real-analyticity of `heterogeneousRho W ρ_min ρ_max A` when `0 < A`. -/
theorem analyticOnNhd_heterogeneousRho {W ρ_min ρ_max A : ℝ} (hA : 0 < A) :
    AnalyticOnNhd ℝ (heterogeneousRho W ρ_min ρ_max A) Set.univ := fun s _ ↦ by
  have h1 := ((analyticOnNhd_sinusoidalRho₀ W ρ_min ρ_max) s.1
    (Set.mem_univ _)).comp_of_eq analyticAt_fst rfl
  have h2 : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ Real.exp (Real.log A * q.2)) s :=
    (analyticAt_const.mul analyticAt_snd).rexp'
  have hEq : heterogeneousRho W ρ_min ρ_max A =
      fun q : ℝ × ℝ ↦ sinusoidalRho₀ W ρ_min ρ_max q.1 * Real.exp (Real.log A * q.2) := by
    ext q; rw [heterogeneousRho_apply, Real.rpow_def_of_pos hA, mul_comm (Real.log A) q.2]
  rw [hEq]; exact h1.mul h2

/-- Linearly rotating longitudinal angle field $\theta(s_2) = \theta_0 + \omega s_2$. -/
def heterogeneousTheta (θ₀ ω s₂ : ℝ) : ℝ := θ₀ + ω * s₂

/-- Definitional unfolding of `heterogeneousTheta`. -/
lemma heterogeneousTheta_def (θ₀ ω s₂ : ℝ) : heterogeneousTheta θ₀ ω s₂ = θ₀ + ω * s₂ := by rfl

/-- Pointwise evaluation of `heterogeneousTheta`. -/
@[simp, grind =] lemma heterogeneousTheta_apply (θ₀ ω s₂ : ℝ) :
    heterogeneousTheta θ₀ ω s₂ = θ₀ + ω * s₂ := by rfl

/-- Global real-analyticity of `heterogeneousTheta θ₀ ω`. -/
theorem analyticOnNhd_heterogeneousTheta (θ₀ ω : ℝ) :
    AnalyticOnNhd ℝ (heterogeneousTheta θ₀ ω) Set.univ :=
  analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)

/-- Displacement vector $v = \int_0^L A^{s_2}(\cos(\theta_0 + \omega s_2),
\sin(\theta_0 + \omega s_2))^T\,ds_2$. -/
def heterogeneousDisplacementVector (A L θ₀ ω : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∫ s₂ in (0 : ℝ)..L,
    A ^ s₂ • !₂[Real.cos (heterogeneousTheta θ₀ ω s₂), Real.sin (heterogeneousTheta θ₀ ω s₂)]

/-- Definitional unfolding of `heterogeneousDisplacementVector`. -/
lemma heterogeneousDisplacementVector_def (A L θ₀ ω : ℝ) :
    heterogeneousDisplacementVector A L θ₀ ω = ∫ s₂ in (0 : ℝ)..L, A ^ s₂ •
      !₂[Real.cos (heterogeneousTheta θ₀ ω s₂), Real.sin (heterogeneousTheta θ₀ ω s₂)] := by rfl

/-- Pointwise evaluation of `heterogeneousDisplacementVector`. -/
@[simp, grind =] lemma heterogeneousDisplacementVector_apply (A L θ₀ ω : ℝ) :
    heterogeneousDisplacementVector A L θ₀ ω = ∫ s₂ in (0 : ℝ)..L, A ^ s₂ •
      !₂[Real.cos (heterogeneousTheta θ₀ ω s₂), Real.sin (heterogeneousTheta θ₀ ω s₂)] := by rfl

/-- Exact complex evaluation of `heterogeneousDisplacementVector A L θ₀ ω` for `A ∈ (0, 1)`. -/
theorem heterogeneousDisplacementVector_eq_complex {A : ℝ} (hA : A ∈ Set.Ioo 0 1) (L θ₀ ω : ℝ) :
    heterogeneousDisplacementVector A L θ₀ ω = complexToEuclidean2 (Complex.exp (Complex.I * θ₀) *
      (Complex.exp ((Real.log A + Complex.I * ω) * L) - 1) / (Real.log A + Complex.I * ω)) := by
  let lam : ℂ := Real.log A + Complex.I * ω
  have hlogA : Real.log A < 0 := Real.log_neg hA.1 hA.2
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [lam, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.zero_re] at hre; linarith
  let g : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * θ₀) * Complex.exp (lam * t)
  have hg_vec : ∀ t : ℝ, complexToEuclidean2 (g t) =
      A ^ t • !₂[Real.cos (heterogeneousTheta θ₀ ω t), Real.sin (heterogeneousTheta θ₀ ω t)] := by
    intro t
    have hsplit : Complex.I * θ₀ + lam * t =
        ((Real.log A * t : ℝ) : ℂ) + Complex.I * ((θ₀ + ω * t : ℝ) : ℂ) := by
      dsimp [lam]; push_cast; ring
    have hpow : Complex.exp ((Real.log A * t : ℝ) : ℂ) = ((A ^ t : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, ← Real.rpow_def_of_pos hA.1]
    have hg_eq : g t = (A ^ t : ℝ) • Complex.exp (Complex.I * ((θ₀ + ω * t : ℝ) : ℂ)) := by
      dsimp [g]; rw [← Complex.exp_add, hsplit, Complex.exp_add, hpow, ← Complex.real_smul]
    rw [hg_eq, map_smul, complexToEuclidean2_exp_I_mul, heterogeneousTheta_apply]
  have hcomm : ∫ t in (0 : ℝ)..L, complexToEuclidean2 (g t) =
      complexToEuclidean2 (∫ t in (0 : ℝ)..L, g t) :=
    complexToEuclidean2.toLinearIsometry.intervalIntegral_comp_comm g
  have hprim : ∀ t ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * θ₀) * (Complex.exp (lam * x) / lam))
        (g t) t := fun t _ ↦ by
    have hexp := (Complex.hasDerivAt_exp (lam * t)).comp t
      (by simpa using (hasDerivAt_id t).ofReal_comp.const_mul lam)
    refine ((hexp.div_const lam).const_mul (Complex.exp (Complex.I * θ₀))).congr_deriv ?_
    dsimp [g]; rw [mul_div_assoc, div_self hlam_ne, mul_one]
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    (hg_cont.intervalIntegrable (μ := volume) 0 L)
  rw [heterogeneousDisplacementVector_apply,
    intervalIntegral.integral_congr (fun t _ ↦ (hg_vec t).symm), hcomm, hftc]
  congr 1; dsimp [lam]; simp only [mul_zero, Complex.exp_zero]; ring

/-- Unconditional non-vanishing of `heterogeneousDisplacementVector A L θ₀ ω` for
$A \in (0, 1)$, $L > 0$. -/
theorem heterogeneousDisplacementVector_ne_zero {A L : ℝ} (hA : A ∈ Set.Ioo 0 1) (hL : 0 < L)
    (θ₀ ω : ℝ) : heterogeneousDisplacementVector A L θ₀ ω ≠ 0 := by
  rw [heterogeneousDisplacementVector_eq_complex hA L θ₀ ω]; intro h0
  have hcomplex := complexToEuclidean2.injective
    (h0.trans (LinearIsometryEquiv.map_zero complexToEuclidean2).symm)
  have hlogA : Real.log A < 0 := Real.log_neg hA.1 hA.2
  have hlam_ne : (Real.log A + Complex.I * ω : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.zero_re] at hre; linarith
  have hnum := (div_eq_zero_iff.mp hcomplex).resolve_right hlam_ne
  have hexp_ne1 : Complex.exp ((Real.log A + Complex.I * ω) * L) - 1 ≠ 0 := fun hsub ↦ by
    have h1 := sub_eq_zero.mp hsub
    have hre : ((Real.log A + Complex.I * ω) * L).re = Real.log A * L := by simp
    have hnorm : ‖Complex.exp ((Real.log A + Complex.I * ω) * L)‖ = A ^ L := by
      rw [Complex.norm_exp, hre, ← Real.rpow_def_of_pos hA.1]
    have hlt := hnorm.symm ▸ Real.rpow_lt_one hA.1.le hA.2 hL
    rw [h1, norm_one] at hlt; exact lt_irrefl 1 hlt
  exact mul_ne_zero (Complex.exp_ne_zero _) hexp_ne1 hnum

/-- Zero-rotation specialization $\omega = 0$ of `heterogeneousDisplacementVector`. -/
theorem heterogeneousDisplacementVector_zero_omega (A L θ₀ : ℝ) :
    heterogeneousDisplacementVector A L θ₀ 0 =
      (∫ s₂ in (0 : ℝ)..L, A ^ s₂) • !₂[Real.cos θ₀, Real.sin θ₀] := by
  rw [heterogeneousDisplacementVector_apply]
  have hEq : (fun s₂ : ℝ ↦ A ^ s₂ • !₂[Real.cos (heterogeneousTheta θ₀ 0 s₂),
        Real.sin (heterogeneousTheta θ₀ 0 s₂)]) =
      fun s₂ : ℝ ↦ A ^ s₂ • !₂[Real.cos θ₀, Real.sin θ₀] := by
    ext s₂ i; simp [heterogeneousTheta_apply]
  rw [hEq]
  exact intervalIntegral.integral_smul_const (fun s₂ ↦ A ^ s₂) !₂[Real.cos θ₀, Real.sin θ₀]

/-- Realised patch map for the heterogeneous interface-modifying generator fields. -/
def heterogeneousRealisation (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (W ρ_min ρ_max A θ₀ ω : ℝ) (s : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Γ₀ s.1 + ∫ t in (0 : ℝ)..s.2, heterogeneousRho W ρ_min ρ_max A (s.1, t) •
    !₂[Real.cos (heterogeneousTheta θ₀ ω t), Real.sin (heterogeneousTheta θ₀ ω t)]

/-- Definitional unfolding of `heterogeneousRealisation`. -/
lemma heterogeneousRealisation_def (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (W ρ_min ρ_max A θ₀ ω : ℝ) (s : ℝ × ℝ) :
    heterogeneousRealisation Γ₀ W ρ_min ρ_max A θ₀ ω s = Γ₀ s.1 + ∫ t in (0 : ℝ)..s.2,
      heterogeneousRho W ρ_min ρ_max A (s.1, t) •
        !₂[Real.cos (heterogeneousTheta θ₀ ω t), Real.sin (heterogeneousTheta θ₀ ω t)] := by rfl

/-- Pointwise evaluation of `heterogeneousRealisation`. -/
@[simp, grind =] lemma heterogeneousRealisation_apply (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (W ρ_min ρ_max A θ₀ ω : ℝ) (s : ℝ × ℝ) :
    heterogeneousRealisation Γ₀ W ρ_min ρ_max A θ₀ ω s = Γ₀ s.1 + ∫ t in (0 : ℝ)..s.2,
      heterogeneousRho W ρ_min ρ_max A (s.1, t) •
        !₂[Real.cos (heterogeneousTheta θ₀ ω t), Real.sin (heterogeneousTheta θ₀ ω t)] := by rfl

/-- Base interface recovery for `heterogeneousRealisation`. -/
theorem baseInterface_heterogeneousRealisation (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (W ρ_min ρ_max A θ₀ ω s₁ : ℝ) :
    baseInterface (heterogeneousRealisation Γ₀ W ρ_min ρ_max A θ₀ ω) s₁ = Γ₀ s₁ := by
  simp [baseInterface_apply, heterogeneousRealisation_apply]

/-- Factorization $\gamma(s_1, s_2) = \Gamma_0(s_1) + \rho_b(s_1)\, v(s_2)$. -/
theorem heterogeneousRealisation_eq_add_smul (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (W ρ_min ρ_max A θ₀ ω : ℝ) (s : ℝ × ℝ) :
    heterogeneousRealisation Γ₀ W ρ_min ρ_max A θ₀ ω s =
      Γ₀ s.1 + sinusoidalRho₀ W ρ_min ρ_max s.1 •
        heterogeneousDisplacementVector A s.2 θ₀ ω := by
  rw [heterogeneousRealisation_apply, heterogeneousDisplacementVector_apply,
    ← intervalIntegral.integral_smul]
  refine congrArg (Γ₀ s.1 + ·) (intervalIntegral.integral_congr fun t _ ↦ ?_)
  rw [heterogeneousRho_apply, mul_smul]

/-- Longitudinal partial derivative $\partial_{s_2}\gamma$ for `0 < A`. -/
theorem hasDerivAt_heterogeneousRealisation_snd (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    {W ρ_min ρ_max A θ₀ ω : ℝ} (hA : 0 < A) (s : ℝ × ℝ) :
    HasDerivAt (fun t ↦ heterogeneousRealisation Γ₀ W ρ_min ρ_max A θ₀ ω (s.1, t))
      (heterogeneousRho W ρ_min ρ_max A s •
        !₂[Real.cos (heterogeneousTheta θ₀ ω s.2), Real.sin (heterogeneousTheta θ₀ ω s.2)])
      s.2 := by
  let ψ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ heterogeneousRho W ρ_min ρ_max A (s.1, t) •
    !₂[Real.cos (heterogeneousTheta θ₀ ω t), Real.sin (heterogeneousTheta θ₀ ω t)]
  have hcont : Continuous ψ := by
    have hρ_all : Continuous (heterogeneousRho W ρ_min ρ_max A) :=
      continuousOn_univ.mp (analyticOnNhd_heterogeneousRho (W := W) (ρ_min := ρ_min)
        (ρ_max := ρ_max) hA).continuousOn
    have hρc : Continuous (fun t : ℝ ↦ heterogeneousRho W ρ_min ρ_max A (s.1, t)) :=
      hρ_all.comp (continuous_const.prodMk continuous_id)
    have hthc : Continuous (heterogeneousTheta θ₀ ω) :=
      continuousOn_univ.mp (analyticOnNhd_heterogeneousTheta θ₀ ω).continuousOn
    exact hρc.smul (continuousOn_univ.mp (continuous_vec2_cos_sin (U := Set.univ)
      hthc.continuousOn))
  simpa only [heterogeneousRealisation_apply, ψ] using
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s.2)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add (Γ₀ s.1)

/-- Tip interface $\Gamma_1(s_1) = \gamma(s_1, L)$ of the heterogeneous patch realisation. -/
def heterogeneousTipInterface (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (W ρ_min ρ_max A L θ₀ ω s₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  heterogeneousRealisation Γ₀ W ρ_min ρ_max A θ₀ ω (s₁, L)

/-- Definitional unfolding of `heterogeneousTipInterface`. -/
lemma heterogeneousTipInterface_def (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (W ρ_min ρ_max A L θ₀ ω s₁ : ℝ) :
    heterogeneousTipInterface Γ₀ W ρ_min ρ_max A L θ₀ ω s₁ =
      heterogeneousRealisation Γ₀ W ρ_min ρ_max A θ₀ ω (s₁, L) := by rfl

/-- Pointwise evaluation of `heterogeneousTipInterface`. -/
@[simp, grind =] lemma heterogeneousTipInterface_apply (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (W ρ_min ρ_max A L θ₀ ω s₁ : ℝ) :
    heterogeneousTipInterface Γ₀ W ρ_min ρ_max A L θ₀ ω s₁ =
      heterogeneousRealisation Γ₀ W ρ_min ρ_max A θ₀ ω (s₁, L) := by rfl

/-- Identification of `heterogeneousTipInterface` with `branchInterface` at depth `L`. -/
theorem heterogeneousTipInterface_eq_branchInterface (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (W ρ_min ρ_max A L θ₀ ω : ℝ) : heterogeneousTipInterface Γ₀ W ρ_min ρ_max A L θ₀ ω =
      branchInterface (heterogeneousRealisation Γ₀ W ρ_min ρ_max A θ₀ ω) L := by rfl

/-- Factorized displacement representation of `heterogeneousTipInterface`. -/
theorem heterogeneousTipInterface_eq_add_smul (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (W ρ_min ρ_max A L θ₀ ω s₁ : ℝ) :
    heterogeneousTipInterface Γ₀ W ρ_min ρ_max A L θ₀ ω s₁ =
      Γ₀ s₁ + sinusoidalRho₀ W ρ_min ρ_max s₁ • heterogeneousDisplacementVector A L θ₀ ω :=
  heterogeneousRealisation_eq_add_smul Γ₀ W ρ_min ρ_max A θ₀ ω (s₁, L)

/-- Generator system at tree depth `m` for the accumulative heterogeneous patch tree. -/
def heterogeneousGeneratorSystem (u : EuclideanSpace ℝ (Fin 2))
    (W ρ_min ρ_max A L θ₀ ω : ℝ) (m : ℕ) : PatchGeneratorSystem 2 where
  V₁ := fun s _ ↦ u +
    ((m : ℝ) • (sinusoidalRho₀Deriv W ρ_min ρ_max s.1 •
        heterogeneousDisplacementVector A L θ₀ ω) +
      sinusoidalRho₀Deriv W ρ_min ρ_max s.1 • heterogeneousDisplacementVector A s.2 θ₀ ω)
  V₂ := fun s _ ↦ heterogeneousRho W ρ_min ρ_max A s •
    !₂[Real.cos (heterogeneousTheta θ₀ ω s.2), Real.sin (heterogeneousTheta θ₀ ω s.2)]

/-- Transverse generator field of `heterogeneousGeneratorSystem`. -/
@[simp, grind =] lemma heterogeneousGeneratorSystem_V₁ (u : EuclideanSpace ℝ (Fin 2))
    (W ρ_min ρ_max A L θ₀ ω : ℝ) (m : ℕ) (s : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (heterogeneousGeneratorSystem u W ρ_min ρ_max A L θ₀ ω m).V₁ s x = u +
      ((m : ℝ) • (sinusoidalRho₀Deriv W ρ_min ρ_max s.1 •
          heterogeneousDisplacementVector A L θ₀ ω) +
        sinusoidalRho₀Deriv W ρ_min ρ_max s.1 • heterogeneousDisplacementVector A s.2 θ₀ ω) := by
  rfl

/-- Longitudinal generator field of `heterogeneousGeneratorSystem`. -/
@[simp, grind =] lemma heterogeneousGeneratorSystem_V₂ (u : EuclideanSpace ℝ (Fin 2))
    (W ρ_min ρ_max A L θ₀ ω : ℝ) (m : ℕ) (s : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (heterogeneousGeneratorSystem u W ρ_min ρ_max A L θ₀ ω m).V₂ s x =
      heterogeneousRho W ρ_min ρ_max A s •
        !₂[Real.cos (heterogeneousTheta θ₀ ω s.2), Real.sin (heterogeneousTheta θ₀ ω s.2)] := by rfl

/-- Accumulative generation-`w` patch state for the heterogeneous patch tree. -/
def heterogeneousPatchState {N : ℕ} (p₀ u : EuclideanSpace ℝ (Fin 2))
    (W ρ_min ρ_max A L θ₀ ω : ℝ) (b : Fin N → EuclideanSpace ℝ (Fin 2))
    (w : Dynamics.Word (Fin N)) (s : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  straightBaseInterface p₀ u s.1 + (w.length : ℝ) •
      (sinusoidalRho₀ W ρ_min ρ_max s.1 • heterogeneousDisplacementVector A L θ₀ ω) +
    (w.map b).sum + sinusoidalRho₀ W ρ_min ρ_max s.1 • heterogeneousDisplacementVector A s.2 θ₀ ω

/-- Definitional unfolding of `heterogeneousPatchState`. -/
lemma heterogeneousPatchState_def {N : ℕ} (p₀ u : EuclideanSpace ℝ (Fin 2))
    (W ρ_min ρ_max A L θ₀ ω : ℝ) (b : Fin N → EuclideanSpace ℝ (Fin 2))
    (w : Dynamics.Word (Fin N)) (s : ℝ × ℝ) :
    heterogeneousPatchState p₀ u W ρ_min ρ_max A L θ₀ ω b w s = straightBaseInterface p₀ u s.1 +
      (w.length : ℝ) • (sinusoidalRho₀ W ρ_min ρ_max s.1 •
        heterogeneousDisplacementVector A L θ₀ ω) + (w.map b).sum +
      sinusoidalRho₀ W ρ_min ρ_max s.1 • heterogeneousDisplacementVector A s.2 θ₀ ω := by rfl

/-- Pointwise evaluation of `heterogeneousPatchState`. -/
@[simp, grind =] lemma heterogeneousPatchState_apply {N : ℕ} (p₀ u : EuclideanSpace ℝ (Fin 2))
    (W ρ_min ρ_max A L θ₀ ω : ℝ) (b : Fin N → EuclideanSpace ℝ (Fin 2))
    (w : Dynamics.Word (Fin N)) (s : ℝ × ℝ) :
    heterogeneousPatchState p₀ u W ρ_min ρ_max A L θ₀ ω b w s = straightBaseInterface p₀ u s.1 +
      (w.length : ℝ) • (sinusoidalRho₀ W ρ_min ρ_max s.1 •
        heterogeneousDisplacementVector A L θ₀ ω) + (w.map b).sum +
      sinusoidalRho₀ W ρ_min ρ_max s.1 • heterogeneousDisplacementVector A s.2 θ₀ ω := by rfl

/-- Root patch of `heterogeneousPatchState` coincides with `heterogeneousRealisation`. -/
theorem heterogeneousPatchState_nil {N : ℕ} (p₀ u : EuclideanSpace ℝ (Fin 2))
    (W ρ_min ρ_max A L θ₀ ω : ℝ) (b : Fin N → EuclideanSpace ℝ (Fin 2)) (s : ℝ × ℝ) :
    heterogeneousPatchState p₀ u W ρ_min ρ_max A L θ₀ ω b [] s =
      heterogeneousRealisation (straightBaseInterface p₀ u) W ρ_min ρ_max A θ₀ ω s := by
  simp only [heterogeneousPatchState_apply, List.length_nil, Nat.cast_zero, zero_smul,
    add_zero, List.map_nil, List.sum_nil]
  exact (heterogeneousRealisation_eq_add_smul (straightBaseInterface p₀ u)
    W ρ_min ρ_max A θ₀ ω s).symm

private lemma analyticOnNhd_heterogeneousDisplacement {A θ₀ ω : ℝ} (hA : 0 < A) :
    AnalyticOnNhd ℝ (fun s₂ : ℝ ↦ heterogeneousDisplacementVector A s₂ θ₀ ω) Set.univ := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s₂ ↦
    A ^ s₂ • !₂[Real.cos (heterogeneousTheta θ₀ ω s₂), Real.sin (heterogeneousTheta θ₀ ω s₂)]
  have hφ_an : AnalyticOnNhd ℝ φ Set.univ := fun t _ ↦ by
    have hpow : AnalyticAt ℝ (fun x : ℝ ↦ Real.exp (Real.log A * x)) t :=
      (analyticAt_const.mul analyticAt_id).rexp'
    have hpow_eq : (fun x : ℝ ↦ A ^ x) = fun x : ℝ ↦ Real.exp (Real.log A * x) :=
      funext fun x ↦ by rw [Real.rpow_def_of_pos hA, mul_comm]
    have hp : AnalyticAt ℝ (fun x : ℝ ↦ A ^ x) t := by rw [hpow_eq]; exact hpow
    have hcos := Real.analyticOnNhd_cos.comp (analyticOnNhd_heterogeneousTheta θ₀ ω)
      (Set.mapsTo_univ _ _) t (Set.mem_univ _)
    have hsin := Real.analyticOnNhd_sin.comp (analyticOnNhd_heterogeneousTheta θ₀ ω)
      (Set.mapsTo_univ _ _) t (Set.mem_univ _)
    exact hp.smul (analyticAt_vec2 hcos hsin)
  exact analyticOnNhd_intervalIntegral_zero isOpen_univ convex_univ (Set.mem_univ 0) hφ_an

private lemma hasDerivAt_heterogeneousDisplacement {A θ₀ ω : ℝ} (hA : 0 < A) (s₂ : ℝ) :
    HasDerivAt (fun t ↦ heterogeneousDisplacementVector A t θ₀ ω)
      (A ^ s₂ • !₂[Real.cos (heterogeneousTheta θ₀ ω s₂), Real.sin (heterogeneousTheta θ₀ ω s₂)])
      s₂ := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    A ^ t • !₂[Real.cos (heterogeneousTheta θ₀ ω t), Real.sin (heterogeneousTheta θ₀ ω t)]
  have hφ_cont : Continuous φ := by
    have hpow_eq : (fun t : ℝ ↦ A ^ t) = fun t : ℝ ↦ Real.exp (Real.log A * t) :=
      funext fun t ↦ by rw [Real.rpow_def_of_pos hA, mul_comm]
    have hpow_c : Continuous (fun t : ℝ ↦ A ^ t) := by rw [hpow_eq]; fun_prop
    have hthc : Continuous (heterogeneousTheta θ₀ ω) :=
      continuousOn_univ.mp (analyticOnNhd_heterogeneousTheta θ₀ ω).continuousOn
    exact hpow_c.smul (continuousOn_univ.mp (continuous_vec2_cos_sin (U := Set.univ)
      hthc.continuousOn))
  simpa only [heterogeneousDisplacementVector_apply, φ] using
    intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 s₂)
      (hφ_cont.stronglyMeasurableAtFilter _ _) hφ_cont.continuousAt

/-- Frobenius commutator compatibility of `heterogeneousGeneratorSystem` on `ℝ² × ℝ²`. -/
theorem compatible_heterogeneousGeneratorSystem (u : EuclideanSpace ℝ (Fin 2))
    {W ρ_min ρ_max A : ℝ} (hA : 0 < A) (L θ₀ ω : ℝ) (m : ℕ) :
    IsFrobeniusCompatible2DOn (heterogeneousGeneratorSystem u W ρ_min ρ_max A L θ₀ ω m)
      (Set.univ ×ˢ Set.univ) := fun p _ ↦ by
  dsimp only [heterogeneousGeneratorSystem]
  have hd₁ : HasDerivAt (fun t : ℝ ↦ u + ((m : ℝ) • (sinusoidalRho₀Deriv W ρ_min ρ_max p.1.1 •
        heterogeneousDisplacementVector A L θ₀ ω) +
      sinusoidalRho₀Deriv W ρ_min ρ_max p.1.1 • heterogeneousDisplacementVector A t θ₀ ω))
      (sinusoidalRho₀Deriv W ρ_min ρ_max p.1.1 • (A ^ p.1.2 •
        !₂[Real.cos (heterogeneousTheta θ₀ ω p.1.2),
          Real.sin (heterogeneousTheta θ₀ ω p.1.2)])) p.1.2 :=
    ((((hasDerivAt_heterogeneousDisplacement (θ₀ := θ₀) (ω := ω) hA p.1.2).const_smul
      (sinusoidalRho₀Deriv W ρ_min ρ_max p.1.1)).const_add
      ((m : ℝ) • (sinusoidalRho₀Deriv W ρ_min ρ_max p.1.1 •
        heterogeneousDisplacementVector A L θ₀ ω))).const_add u).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hd_rho : HasDerivAt (fun t : ℝ ↦ heterogeneousRho W ρ_min ρ_max A (t, p.1.2))
      (sinusoidalRho₀Deriv W ρ_min ρ_max p.1.1 * A ^ p.1.2) p.1.1 := by
    simpa [heterogeneousRho_apply] using
      (hasDerivAt_sinusoidalRho₀ W ρ_min ρ_max p.1.1).mul_const (A ^ p.1.2)
  have hd₂ := hd_rho.smul_const
    !₂[Real.cos (heterogeneousTheta θ₀ ω p.1.2), Real.sin (heterogeneousTheta θ₀ ω p.1.2)]
  simp only [fderiv_const_apply, zero_apply, add_zero]
  rw [fderiv_one_of_hasDerivAt hd₁, fderiv_one_of_hasDerivAt hd₂, mul_smul]

private lemma sol_heterogeneousPatchState {N : ℕ} (p₀ u : EuclideanSpace ℝ (Fin 2))
    (W ρ_min ρ_max : ℝ) {A : ℝ} (hA : 0 < A) (L θ₀ ω : ℝ)
    (b : Fin N → EuclideanSpace ℝ (Fin 2)) (w : Dynamics.Word (Fin N)) :
    IsPatchGeneratorSolOn (heterogeneousGeneratorSystem u W ρ_min ρ_max A L θ₀ ω w.length)
      (heterogeneousPatchState p₀ u W ρ_min ρ_max A L θ₀ ω b w) Set.univ := fun s _ ↦ by
  refine ⟨?_, ?_⟩
  · have hsum := (((hasDerivAt_straightBaseInterface p₀ u s.1).add
      (((hasDerivAt_sinusoidalRho₀ W ρ_min ρ_max s.1).smul_const
        (heterogeneousDisplacementVector A L θ₀ ω)).const_smul (w.length : ℝ))).add_const
      (w.map b).sum).add ((hasDerivAt_sinusoidalRho₀ W ρ_min ρ_max s.1).smul_const
        (heterogeneousDisplacementVector A s.2 θ₀ ω))
    exact (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      simp only [heterogeneousPatchState_apply, Pi.add_apply, Pi.smul_apply])).congr_deriv
      (by dsimp only [heterogeneousGeneratorSystem]; abel)
  · have hd := ((hasDerivAt_heterogeneousDisplacement (θ₀ := θ₀) (ω := ω) hA s.2).const_smul
      (sinusoidalRho₀ W ρ_min ρ_max s.1)).const_add (straightBaseInterface p₀ u s.1 +
        (w.length : ℝ) •
          (sinusoidalRho₀ W ρ_min ρ_max s.1 • heterogeneousDisplacementVector A L θ₀ ω) +
        (w.map b).sum)
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      simp only [heterogeneousPatchState_apply, Pi.smul_apply])).congr_deriv
      (by dsimp only [heterogeneousGeneratorSystem]; rw [heterogeneousRho_apply, mul_smul])

/-- Genuine `AnalyticPatchTree N 2 2` instance for the accumulative sinusoidal heterogeneous
interface-modifying evolution. -/
def heterogeneousAnalyticPatchTree {N : ℕ} (W L : ℝ) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (p₀ u : EuclideanSpace ℝ (Fin 2)) (ρ_min ρ_max : ℝ) {A : ℝ} (hA : 0 < A) (θ₀ ω : ℝ)
    (b : Fin N → EuclideanSpace ℝ (Fin 2)) : AnalyticPatchTree N 2 2 where
  W := W; L := L; hW := hW; hL := hL
  sys := fun w ↦ heterogeneousGeneratorSystem u W ρ_min ρ_max A L θ₀ ω w.length
  transport := fun _ k x ↦ x + b k; proj := id
  state := heterogeneousPatchState p₀ u W ρ_min ρ_max A L θ₀ ω b
  sol_state := fun w ↦
    (sol_heterogeneousPatchState p₀ u W ρ_min ρ_max hA L θ₀ ω b w).mono (Set.subset_univ _)
  inherited_state := fun w k s₁ _ ↦ by
    simp only [heterogeneousPatchState_apply, List.length_append, List.length_singleton,
      Nat.cast_add, Nat.cast_one, add_smul, one_smul, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, heterogeneousDisplacementVector_apply,
      intervalIntegral.integral_same, smul_zero, add_zero]
    abel
  domNbhd := fun _ ↦ Set.univ; stateNbhd := fun _ ↦ Set.univ
  isOpen_domNbhd := fun _ ↦ isOpen_univ; patchDomain_subset := fun _ ↦ Set.subset_univ _
  isOpen_stateNbhd := fun _ ↦ isOpen_univ
  analytic_V₁ := fun w p _ ↦ by
    have hder := (analyticOnNhd_sinusoidalRho₀Deriv W ρ_min ρ_max p.1.1
      (Set.mem_univ _)).comp_of_eq (analyticAt_fst.comp analyticAt_fst) rfl
    have hdisp := (analyticOnNhd_heterogeneousDisplacement (θ₀ := θ₀) (ω := ω) hA p.1.2
      (Set.mem_univ _)).comp_of_eq (analyticAt_snd.comp analyticAt_fst) rfl
    have h1 : AnalyticAt ℝ (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) ↦ (w.length : ℝ) •
        (sinusoidalRho₀Deriv W ρ_min ρ_max q.1.1 • heterogeneousDisplacementVector A L θ₀ ω)) p :=
      (analyticAt_const (v := (w.length : ℝ))).smul
        (hder.smul (analyticAt_const (v := heterogeneousDisplacementVector A L θ₀ ω)))
    exact (analyticAt_const (v := u)).add (h1.add (hder.smul hdisp))
  analytic_V₂ := fun _ p _ ↦ by
    have hrho := (analyticOnNhd_heterogeneousRho (W := W) (ρ_min := ρ_min) (ρ_max := ρ_max) hA
      p.1 (Set.mem_univ _)).comp_of_eq analyticAt_fst rfl
    have hth := (analyticOnNhd_heterogeneousTheta θ₀ ω p.1.2 (Set.mem_univ _)).comp_of_eq
      (analyticAt_snd.comp analyticAt_fst) rfl
    exact hrho.smul (analyticAt_vec2 (Real.analyticAt_cos.comp_of_eq hth rfl)
      (Real.analyticAt_sin.comp_of_eq hth rfl))
  compatible := fun w ↦ compatible_heterogeneousGeneratorSystem u hA L θ₀ ω w.length
  analytic_transport := fun _ _ ↦ analyticOnNhd_id.add analyticOnNhd_const
  analytic_state := fun w s _ ↦ by
    have h1 := ((analyticOnNhd_straightBaseInterface p₀ u) s.1 (Set.mem_univ _)).comp_of_eq
      analyticAt_fst rfl
    have hρb := ((analyticOnNhd_sinusoidalRho₀ W ρ_min ρ_max) s.1 (Set.mem_univ _)).comp_of_eq
      analyticAt_fst rfl
    have hdisp := (analyticOnNhd_heterogeneousDisplacement (θ₀ := θ₀) (ω := ω) hA s.2
      (Set.mem_univ _)).comp_of_eq analyticAt_snd rfl
    have hacc : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (w.length : ℝ) •
        (sinusoidalRho₀ W ρ_min ρ_max q.1 • heterogeneousDisplacementVector A L θ₀ ω)) s :=
      (analyticAt_const (v := (w.length : ℝ))).smul
        (hρb.smul (analyticAt_const (v := heterogeneousDisplacementVector A L θ₀ ω)))
    exact ((h1.add hacc).add (analyticAt_const (v := (w.map b).sum))).add (hρb.smul hdisp)
  sol_state_nbhd := sol_heterogeneousPatchState p₀ u W ρ_min ρ_max hA L θ₀ ω b
  analytic_proj := analyticOnNhd_id

/-- Transverse width field of `heterogeneousAnalyticPatchTree`. -/
@[simp, grind =] lemma heterogeneousAnalyticPatchTree_W {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (p₀ u : EuclideanSpace ℝ (Fin 2)) (ρ_min ρ_max : ℝ) {A : ℝ} (hA : 0 < A)
    (θ₀ ω : ℝ) (b : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (heterogeneousAnalyticPatchTree W L hW hL p₀ u ρ_min ρ_max hA θ₀ ω b).W = W := by rfl

/-- Longitudinal depth field of `heterogeneousAnalyticPatchTree`. -/
@[simp, grind =] lemma heterogeneousAnalyticPatchTree_L {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (p₀ u : EuclideanSpace ℝ (Fin 2)) (ρ_min ρ_max : ℝ) {A : ℝ} (hA : 0 < A)
    (θ₀ ω : ℝ) (b : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (heterogeneousAnalyticPatchTree W L hW hL p₀ u ρ_min ρ_max hA θ₀ ω b).L = L := by rfl

/-- Generator system field of `heterogeneousAnalyticPatchTree`. -/
@[simp, grind =] lemma heterogeneousAnalyticPatchTree_sys {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (p₀ u : EuclideanSpace ℝ (Fin 2)) (ρ_min ρ_max : ℝ) {A : ℝ} (hA : 0 < A)
    (θ₀ ω : ℝ) (b : Fin N → EuclideanSpace ℝ (Fin 2)) (w : Dynamics.Word (Fin N)) :
    (heterogeneousAnalyticPatchTree W L hW hL p₀ u ρ_min ρ_max hA θ₀ ω b).sys w =
      heterogeneousGeneratorSystem u W ρ_min ρ_max A L θ₀ ω w.length := by rfl

/-- Branch transport field of `heterogeneousAnalyticPatchTree`. -/
@[simp, grind =] lemma heterogeneousAnalyticPatchTree_transport {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (p₀ u : EuclideanSpace ℝ (Fin 2)) (ρ_min ρ_max : ℝ) {A : ℝ} (hA : 0 < A)
    (θ₀ ω : ℝ) (b : Fin N → EuclideanSpace ℝ (Fin 2)) (w : Dynamics.Word (Fin N)) (k : Fin N)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (heterogeneousAnalyticPatchTree W L hW hL p₀ u ρ_min ρ_max hA θ₀ ω b).transport w k x =
      x + b k := by rfl

/-- Realisation projection field of `heterogeneousAnalyticPatchTree`. -/
@[simp, grind =] lemma heterogeneousAnalyticPatchTree_proj {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (p₀ u : EuclideanSpace ℝ (Fin 2)) (ρ_min ρ_max : ℝ) {A : ℝ} (hA : 0 < A)
    (θ₀ ω : ℝ) (b : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (heterogeneousAnalyticPatchTree W L hW hL p₀ u ρ_min ρ_max hA θ₀ ω b).proj = id := by rfl

/-- Patch state field of `heterogeneousAnalyticPatchTree`. -/
@[simp, grind =] lemma heterogeneousAnalyticPatchTree_state {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (p₀ u : EuclideanSpace ℝ (Fin 2)) (ρ_min ρ_max : ℝ) {A : ℝ} (hA : 0 < A)
    (θ₀ ω : ℝ) (b : Fin N → EuclideanSpace ℝ (Fin 2)) (w : Dynamics.Word (Fin N)) :
    (heterogeneousAnalyticPatchTree W L hW hL p₀ u ρ_min ρ_max hA θ₀ ω b).state w =
      heterogeneousPatchState p₀ u W ρ_min ρ_max A L θ₀ ω b w := by rfl

/-- Domain neighborhood field of `heterogeneousAnalyticPatchTree`. -/
@[simp, grind =] lemma heterogeneousAnalyticPatchTree_domNbhd {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (p₀ u : EuclideanSpace ℝ (Fin 2)) (ρ_min ρ_max : ℝ) {A : ℝ} (hA : 0 < A)
    (θ₀ ω : ℝ) (b : Fin N → EuclideanSpace ℝ (Fin 2)) (w : Dynamics.Word (Fin N)) :
    (heterogeneousAnalyticPatchTree W L hW hL p₀ u ρ_min ρ_max hA θ₀ ω b).domNbhd w = Set.univ :=
  by rfl

/-- Interface evolution on `heterogeneousAnalyticPatchTree` shifts every generation by
$\rho_b(s_1)\, v$. -/
theorem heterogeneousAnalyticPatchTree_interfaceEvolution {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (p₀ u : EuclideanSpace ℝ (Fin 2)) (ρ_min ρ_max : ℝ) {A : ℝ} (hA : 0 < A)
    (θ₀ ω : ℝ) (b : Fin N → EuclideanSpace ℝ (Fin 2)) (w : Dynamics.Word (Fin N)) (s₁ : ℝ) :
    let T := heterogeneousAnalyticPatchTree W L hW hL p₀ u ρ_min ρ_max hA θ₀ ω b
    interfaceEvolutionOp T.proj T.L (T.state w) s₁ =
      baseInterface (T.realised w) s₁ +
        sinusoidalRho₀ W ρ_min ρ_max s₁ • heterogeneousDisplacementVector A L θ₀ ω := by
  simp [heterogeneousPatchState_apply, heterogeneousDisplacementVector_apply]

/-- Midpoint collinearity defect of `heterogeneousTipInterface` for a straight base interface. -/
theorem heterogeneousTipInterface_midpoint_defect (p₀ u : EuclideanSpace ℝ (Fin 2))
    {W : ℝ} (hW : W ≠ 0) (ρ_min ρ_max A L θ₀ ω : ℝ) :
    let Γ₀ := straightBaseInterface p₀ u
    let Γ₁ := heterogeneousTipInterface Γ₀ W ρ_min ρ_max A L θ₀ ω
    Γ₁ (W / 2) - (1 / 2 : ℝ) • (Γ₁ 0 + Γ₁ W) =
      (ρ_max - ρ_min) • heterogeneousDisplacementVector A L θ₀ ω := by
  have hΓW : sinusoidalRho₀ W ρ_min ρ_max W = ρ_min := by
    rw [sinusoidalRho₀_apply, mul_div_cancel_right₀ _ hW, Real.sin_pi]; ring
  simp only [heterogeneousTipInterface_eq_add_smul, sinusoidalRho₀_zero, sinusoidalRho₀_half_W hW,
    hΓW, straightBaseInterface_apply]; module

/-- When `0 < W`, `0 < L`, `A ∈ (0, 1)`, and `ρ_min < ρ_max`, `heterogeneousTipInterface` is not
the image of the straight base interface $\Gamma_0$ under any affine map $x \mapsto M x + c$. -/
theorem heterogeneousTipInterface_not_affine_image (p₀ u : EuclideanSpace ℝ (Fin 2))
    {W L A ρ_min ρ_max : ℝ} (hW : 0 < W) (hL : 0 < L) (hA : A ∈ Set.Ioo 0 1)
    (hρ_lt : ρ_min < ρ_max) (θ₀ ω : ℝ)
    (M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    ¬ ∀ s₁ ∈ Set.Icc 0 W,
        heterogeneousTipInterface (straightBaseInterface p₀ u) W ρ_min ρ_max A L θ₀ ω s₁ =
          M (straightBaseInterface p₀ u s₁) + c := by
  intro haff
  let Γ₀ := straightBaseInterface p₀ u
  let Γ₁ := heterogeneousTipInterface Γ₀ W ρ_min ρ_max A L θ₀ ω
  have hdef0 : Γ₁ (W / 2) - (1 / 2 : ℝ) • (Γ₁ 0 + Γ₁ W) = 0 := by
    dsimp only [Γ₁, Γ₀]
    rw [haff 0 (Set.left_mem_Icc.mpr hW.le), haff W (Set.right_mem_Icc.mpr hW.le),
      haff (W / 2) ⟨by linarith, by linarith⟩, straightBaseInterface_midpoint, map_smul, map_add]
    module
  rw [heterogeneousTipInterface_midpoint_defect p₀ u hW.ne' ρ_min ρ_max A L θ₀ ω] at hdef0
  rcases smul_eq_zero.mp hdef0 with hcoeff | hv0
  · linarith
  · exact heterogeneousDisplacementVector_ne_zero hA hL θ₀ ω hv0

end HeterogeneousEvolution

end

end

end Papers.arxiv_2606_06400
