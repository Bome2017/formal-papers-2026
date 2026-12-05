module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumita Datta, "Melnikov Analysis of
   Deterministic and Stochastic Manifold Splitting in the Kuramoto--Sivashinsky Equation",
   arXiv:2604.13099, https://arxiv.org/abs/2604.13099. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.Isochrons
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Dynamics.Flow.Stable

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Kuramoto--Sivashinsky Dynamics, Linearization, Adjoint Conservation, and Tangent Evolution

This module formalizes the dynamical-systems framework, periodic $L^2_{\mathrm{per}}([0, L])$
phase space, Kuramoto--Sivashinsky (KS) differential operator, Fr\'echet / G\^ateaux linearization,
periodic integration by parts and adjoint operator derivation, bilinear adjoint conservation, and
the repaired tangent-evolution identity for Sumita Datta's paper *Melnikov Analysis of Deterministic
and Stochastic Manifold Splitting in the Kuramoto--Sivashinsky Equation*.

## Main declarations

- **Invariant Manifolds and Homoclinic Orbits**:
  `IsHomoclinicOrbit`, `isHomoclinicOrbit_def`, `isHomoclinicOrbit_iff`,
  `IsHomoclinicOrbit.mem_stableSet_inter_unstableSet`, `IsHomoclinicOrbit.fixed`,
  `IsHomoclinicOrbit.generator_eq_zero`, and the concrete Hilbert-space homoclinic flow witness
  `cayleyHilbertFlow` with `isHomoclinicOrbit_cayleyHilbertOrbit`.
- **KS Operator and $L^2_{\mathrm{per}}([0, L])$ Phase Space**:
  `KSHilbert`, `periodicToCircle`, `periodicContinuousMap`, `toKSHilbert`,
  `inner_toKSHilbert_eq_integral`, `norm_toKSHilbert_le_sqrt_mul_sup`, `ksOp`, `ksLin`,
  `ksAdjoint`, periodicity/regularity preservation (`ksOp_periodic`, `ksLin_periodic`,
  `ksAdjoint_periodic`, `contDiff_ksOp`, `contDiff_ksLin`, `contDiff_ksAdjoint`), and
  $\mathbb{R}$-linearity of `ksLin` and `ksAdjoint`.
- **Fr\'echet / G\^ateaux Linearization**:
  `ksOp_add_sub_self_sub_ksLin`, `hasDerivAt_ksOp_pointwise`,
  `toKSHilbert_ksOp_add_sub_norm_le`, `hasDerivAt_toKSHilbert_ksOp`.
- **Periodic Integration by Parts and Adjoint Derivation**:
  `intervalIntegral_mul_deriv_periodic`, `intervalIntegral_mul_iteratedDeriv_two_periodic`,
  `intervalIntegral_mul_iteratedDeriv_four_periodic`, `intervalIntegral_ksLin_eq_ksAdjoint`,
  `inner_toKSHilbert_ksLin_eq_ksAdjoint`.
- **Adjoint Conservation and Repaired Tangent Evolution**:
  `ks_adjoint_inner_eq_const_L2`, `intervalIntegral_ks_adjoint_eq_const`,
  `hasDerivAt_deriv_of_hasDerivAt_comp`, `ks_tangent_evolution_pointwise`, and the non-kernel
  witness `duffing_tangent_not_in_kernel`.

## Source correspondence

- Section 2 (background on invariant manifolds and homoclinic orbits): `IsHomoclinicOrbit` and
  its consequences using `Flow.stableSet`, `Flow.unstableSet`, `Flow.fixed_of_mem_stableSet`,
  and `Flow.fixed_of_mem_unstableSet`.
- Section 3 (setup) and Section 3.1: `KSHilbert`, `periodicToCircle`, `toKSHilbert`,
  `inner_toKSHilbert_eq_integral`, `ksOp`, `ksOp_zero`.
- Section 3.2 and Appendix B.1: `ksLin`, `ksOp_add_sub_self_sub_ksLin`,
  `hasDerivAt_ksOp_pointwise`, `toKSHilbert_ksOp_add_sub_norm_le`, `hasDerivAt_toKSHilbert_ksOp`.
- Section 3.3 and Appendix B.3: `ksAdjoint`, `intervalIntegral_mul_deriv_periodic`,
  `intervalIntegral_mul_iteratedDeriv_two_periodic`,
  `intervalIntegral_mul_iteratedDeriv_four_periodic`, `intervalIntegral_ksLin_eq_ksAdjoint`,
  `inner_toKSHilbert_ksLin_eq_ksAdjoint`.
- Appendix B.2 and B.4: `ks_adjoint_inner_eq_const_L2`, `intervalIntegral_ks_adjoint_eq_const`.
- Appendix B.5 (repaired): `hasDerivAt_deriv_of_hasDerivAt_comp`,
  `ks_tangent_evolution_pointwise`, `duffing_tangent_not_in_kernel`.

## Formalization Notes

In Appendix B.5 of `KS-F11.tex`, the paper asserts that time
translation gives $\dot{u}_h(t) \in \ker L(t)$, i.e. $L(t)\dot{u}_h(t) = 0$. Differentiating
$\dot{u}_h(t) = \mathcal{K}(u_h(t))$ with respect to $t$ actually yields
$\frac{d}{dt}\dot{u}_h(t) = D\mathcal{K}(u_h(t))\dot{u}_h(t) = L(t)\dot{u}_h(t)$, so $\dot{u}_h$
solves the nonautonomous linearized equation $(\partial_t - L(t))\dot{u}_h = 0$ rather than lying
in $\ker L(t)$ pointwise. The repaired tangent evolution identity is formalized in
`hasDerivAt_deriv_of_hasDerivAt_comp` and `ks_tangent_evolution_pointwise`, and
`duffing_tangent_not_in_kernel` provides an explicit homoclinic orbit counterexample where
$L(0)\dot{u}_h(0) \neq 0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_13099

open Filter Function MeasureTheory Set Topology intervalIntegral
open scoped ContDiff InnerProductSpace RealInnerProductSpace

/-! ### 1. Invariant Manifolds and Homoclinic Orbits -/

section HomoclinicOrbits

/-- A curve `u_h : ℝ → H` is a **homoclinic orbit** to `u_s : H` under a real flow `Φ` if it
follows the flow (`Φ s (u_h t) = u_h (t + s)`) and converges to `u_s` in both forward and
backward time (`t → ±∞`). -/
def IsHomoclinicOrbit {H : Type*} [TopologicalSpace H]
    (Φ : Flow ℝ H) (u_s : H) (u_h : ℝ → H) : Prop :=
  (∀ s t : ℝ, Φ s (u_h t) = u_h (t + s)) ∧
    Tendsto u_h atTop (𝓝 u_s) ∧ Tendsto u_h atBot (𝓝 u_s)

theorem isHomoclinicOrbit_def {H : Type*} [TopologicalSpace H]
    (Φ : Flow ℝ H) (u_s : H) (u_h : ℝ → H) :
    IsHomoclinicOrbit Φ u_s u_h =
      ((∀ s t : ℝ, Φ s (u_h t) = u_h (t + s)) ∧
        Tendsto u_h atTop (𝓝 u_s) ∧ Tendsto u_h atBot (𝓝 u_s)) :=
  rfl

@[simp]
theorem isHomoclinicOrbit_iff {H : Type*} [TopologicalSpace H]
    (Φ : Flow ℝ H) (u_s : H) (u_h : ℝ → H) :
    IsHomoclinicOrbit Φ u_s u_h ↔
      (∀ s t : ℝ, Φ s (u_h t) = u_h (t + s)) ∧
        Tendsto u_h atTop (𝓝 u_s) ∧ Tendsto u_h atBot (𝓝 u_s) :=
  Iff.rfl

/-- Every point on a homoclinic orbit lies in `Flow.stableSet Φ u_s ∩ Flow.unstableSet Φ u_s`. -/
theorem IsHomoclinicOrbit.mem_stableSet_inter_unstableSet {H : Type*} [TopologicalSpace H]
    {Φ : Flow ℝ H} {u_s : H} {u_h : ℝ → H}
    (h : IsHomoclinicOrbit Φ u_s u_h) (t : ℝ) :
    u_h t ∈ Flow.stableSet Φ u_s ∩ Flow.unstableSet Φ u_s := by
  have horb : (fun s : ℝ ↦ Φ s (u_h t)) = fun s : ℝ ↦ u_h (t + s) := funext fun s ↦ h.1 s t
  refine ⟨?_, ?_⟩
  · rw [Flow.mem_stableSet, horb]
    exact h.2.1.comp (tendsto_atTop_add_const_left atTop t tendsto_id)
  · rw [Flow.mem_unstableSet, horb]
    exact h.2.2.comp (tendsto_atBot_add_const_left atBot t tendsto_id)

/-- The asymptotic limit `u_s` of a homoclinic orbit is a fixed point of the flow. -/
theorem IsHomoclinicOrbit.fixed {H : Type*} [TopologicalSpace H] [T2Space H]
    {Φ : Flow ℝ H} {u_s : H} {u_h : ℝ → H}
    (h : IsHomoclinicOrbit Φ u_s u_h) (t : ℝ) :
    Φ t u_s = u_s :=
  Flow.fixed_of_mem_stableSet (h.mem_stableSet_inter_unstableSet 0).1 t

/-- If `Φ` has infinitesimal generator `K` at the homoclinic limit `u_s`, then `K u_s = 0`. -/
theorem IsHomoclinicOrbit.generator_eq_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Φ : Flow ℝ H} {u_s : H} {u_h : ℝ → H} {K : H → H}
    (h : IsHomoclinicOrbit Φ u_s u_h)
    (hgen : HasDerivAt (fun s : ℝ ↦ Φ s u_s) (K u_s) 0) :
    K u_s = 0 := by
  have hconst : (fun s : ℝ ↦ Φ s u_s) = fun _ : ℝ ↦ u_s := funext h.fixed
  have h0 : HasDerivAt (fun _ : ℝ ↦ u_s) 0 0 := hasDerivAt_const (0 : ℝ) u_s
  rw [hconst] at hgen
  exact hgen.unique h0

/-! #### Non-vacuity witness: a genuine nontrivial homoclinic orbit in a Hilbert space -/

/-- Stereographic (Cayley) step on the unit circle in `ℂ`, fixing `-1` and moving `1` along
the circle toward `-1`. -/
def cayleyStep (s : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ = 1 then
    (2 * z + Complex.I * s * (z + 1)) / (2 - Complex.I * s * (z + 1))
  else
    z

private lemma cayley_denom_ne_zero (s : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (2 : ℂ) - Complex.I * s * (z + 1) ≠ 0 := by
  intro h
  have hsq : Complex.normSq ((2 : ℂ) - Complex.I * s * (z + 1)) = 0 := by
    rw [h, Complex.normSq_zero]
  have hzsq : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  have hcalc : Complex.normSq ((2 : ℂ) - Complex.I * s * (z + 1)) =
      (2 + s * z.im) ^ 2 + (s * (z.re + 1)) ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    norm_num
    ring
  rw [hcalc] at hsq
  have h1 : 2 + s * z.im = 0 := by
    nlinarith [sq_nonneg (2 + s * z.im), sq_nonneg (s * (z.re + 1))]
  have h2 : s * (z.re + 1) = 0 := by
    nlinarith [sq_nonneg (2 + s * z.im), sq_nonneg (s * (z.re + 1))]
  have hs0 : s ≠ 0 := by rintro rfl; simp at h1
  have hzre : z.re = -1 := by
    have : z.re + 1 = 0 := (mul_eq_zero.mp h2).resolve_left hs0
    linarith
  have hzim : z.im = 0 := by
    have : z.re ^ 2 + z.im ^ 2 = 1 := by simpa [Complex.normSq_apply, sq] using hzsq
    nlinarith
  linarith [show s * z.im = 0 by rw [hzim, mul_zero]]

private lemma norm_cayleyStep_of_norm_eq_one (s : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖cayleyStep s z‖ = 1 := by
  rw [cayleyStep]; split_ifs
  have hd : (2 : ℂ) - Complex.I * s * (z + 1) ≠ 0 := cayley_denom_ne_zero s hz
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hd)]
  have hzsq : z.re ^ 2 = 1 - z.im ^ 2 := by
    have hns := Complex.normSq_eq_norm_sq z
    rw [hz, one_pow, Complex.normSq_apply] at hns
    linarith
  have hsq : Complex.normSq (2 * z + Complex.I * s * (z + 1)) =
      Complex.normSq ((2 : ℂ) - Complex.I * s * (z + 1)) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    norm_num
    ring_nf
    rw [hzsq]
    ring
  have hnsq : ‖2 * z + Complex.I * s * (z + 1)‖ ^ 2 =
      ‖(2 : ℂ) - Complex.I * s * (z + 1)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hsq]
  nlinarith [norm_nonneg (2 * z + Complex.I * s * (z + 1)),
    norm_nonneg ((2 : ℂ) - Complex.I * s * (z + 1))]

private lemma cayleyStep_add (s₁ s₂ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    cayleyStep s₁ (cayleyStep s₂ z) = cayleyStep (s₁ + s₂) z := by
  have hz₂ : ‖cayleyStep s₂ z‖ = 1 := norm_cayleyStep_of_norm_eq_one s₂ hz
  have hd₂ : (2 : ℂ) - Complex.I * s₂ * (z + 1) ≠ 0 := cayley_denom_ne_zero s₂ hz
  have hd₁₂ : (2 : ℂ) - Complex.I * ((s₁ : ℂ) + (s₂ : ℂ)) * (z + 1) ≠ 0 := by
    simpa [Complex.ofReal_add] using cayley_denom_ne_zero (s₁ + s₂) hz
  rw [cayleyStep]; split_ifs
  have hcalc : cayleyStep s₂ z = (2 * z + Complex.I * s₂ * (z + 1)) /
      (2 - Complex.I * s₂ * (z + 1)) := by
    rw [cayleyStep]; split_ifs; rfl
  rw [hcalc, cayleyStep]; split_ifs
  have hnum : 2 * ((2 * z + Complex.I * s₂ * (z + 1)) / (2 - Complex.I * s₂ * (z + 1))) +
      Complex.I * s₁ *
        ((2 * z + Complex.I * s₂ * (z + 1)) / (2 - Complex.I * s₂ * (z + 1)) + 1) =
      2 * (2 * z + Complex.I * ((s₁ : ℂ) + s₂) * (z + 1)) / (2 - Complex.I * s₂ * (z + 1)) := by
    field_simp [hd₂]; ring
  have hden : 2 - Complex.I * s₁ *
        ((2 * z + Complex.I * s₂ * (z + 1)) / (2 - Complex.I * s₂ * (z + 1)) + 1) =
      2 * (2 - Complex.I * ((s₁ : ℂ) + s₂) * (z + 1)) / (2 - Complex.I * s₂ * (z + 1)) := by
    field_simp [hd₂]; ring
  rw [hnum, hden]; push_cast; field_simp [hd₂, hd₁₂]

/-- Radial extension of `cayleyStep` from the unit circle to all of `ℂ`, fixing `0`. -/
def cayleyHilbertFun (s : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else ‖z‖ • cayleyStep s ((‖z‖⁻¹ : ℝ) • z)

private lemma cayleyHilbertFun_apply_ne {s : ℝ} {z : ℂ} (hz : z ≠ 0) :
    cayleyHilbertFun s z = ‖z‖ • cayleyStep s ((‖z‖⁻¹ : ℝ) • z) := by
  rw [cayleyHilbertFun]
  split_ifs with h0
  · exact absurd h0 hz
  · rfl

private lemma norm_inv_smul_eq_one {z : ℂ} (hz : z ≠ 0) : ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private lemma cayleyHilbertFun_norm {s : ℝ} {z : ℂ} : ‖cayleyHilbertFun s z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [cayleyHilbertFun, hz]
  · rw [cayleyHilbertFun_apply_ne hz, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg z),
      norm_cayleyStep_of_norm_eq_one s (norm_inv_smul_eq_one hz), mul_one]

lemma cayleyHilbertFun_zero (z : ℂ) : cayleyHilbertFun 0 z = z := by
  by_cases hz : z = 0
  · simp [cayleyHilbertFun, hz]
  · rw [cayleyHilbertFun_apply_ne hz, cayleyStep]
    split_ifs with h1
    · simp [Complex.real_smul, norm_ne_zero_iff.mpr hz]
    · exact absurd (norm_inv_smul_eq_one hz) h1

lemma cayleyHilbertFun_add (s₁ s₂ : ℝ) (z : ℂ) :
    cayleyHilbertFun s₁ (cayleyHilbertFun s₂ z) = cayleyHilbertFun (s₁ + s₂) z := by
  by_cases hz : z = 0
  · simp [cayleyHilbertFun, hz]
  · have hnorm : ‖cayleyHilbertFun s₂ z‖ = ‖z‖ := cayleyHilbertFun_norm
    have hne : cayleyHilbertFun s₂ z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnorm; exact hz (norm_eq_zero.mp hnorm.symm)
    have hunit : (‖z‖⁻¹ : ℝ) • cayleyHilbertFun s₂ z =
        cayleyStep s₂ ((‖z‖⁻¹ : ℝ) • z) := by
      rw [cayleyHilbertFun_apply_ne hz, smul_smul,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
    rw [cayleyHilbertFun_apply_ne hne, hnorm, hunit,
      cayleyStep_add s₁ s₂ (norm_inv_smul_eq_one hz), ← cayleyHilbertFun_apply_ne hz]

lemma continuous_cayleyHilbertFun :
    Continuous (fun p : ℝ × ℂ ↦ cayleyHilbertFun p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, z₀⟩
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    have h0 : cayleyHilbertFun s₀ 0 = 0 := by simp [cayleyHilbertFun]
    rw [ContinuousAt, h0, Metric.tendsto_nhds]
    intro ε hε
    refine Filter.Eventually.mono (continuous_snd.continuousAt.tendsto
      (Metric.ball_mem_nhds 0 hε)) ?_
    rintro ⟨s, z⟩ hz
    rw [mem_ball_zero_iff] at hz
    simpa [dist_zero_right, cayleyHilbertFun_norm] using hz
  · have hopen : {p : ℝ × ℂ | p.2 ≠ 0} ∈ 𝓝 (s₀, z₀) :=
      (isOpen_ne.preimage continuous_snd).mem_nhds hz₀
    have hunit : ContinuousOn (fun p : ℝ × ℂ ↦ (‖p.2‖⁻¹ : ℝ) • p.2) {p : ℝ × ℂ | p.2 ≠ 0} :=
      ((continuous_norm.comp continuous_snd).continuousOn.inv₀
        fun _ hp ↦ norm_ne_zero_iff.mpr hp).smul continuous_snd.continuousOn
    have hsC : ContinuousOn (fun p : ℝ × ℂ ↦ (p.1 : ℂ)) {p : ℝ × ℂ | p.2 ≠ 0} :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn
    have hden : ContinuousOn
        (fun p : ℝ × ℂ ↦ (2 : ℂ) - Complex.I * (p.1 : ℂ) * ((‖p.2‖⁻¹ : ℝ) • p.2 + 1))
        {p : ℝ × ℂ | p.2 ≠ 0} :=
      continuousOn_const.sub ((continuousOn_const.mul hsC).mul (hunit.add continuousOn_const))
    have hnum : ContinuousOn
        (fun p : ℝ × ℂ ↦ 2 * ((‖p.2‖⁻¹ : ℝ) • p.2) +
          Complex.I * (p.1 : ℂ) * ((‖p.2‖⁻¹ : ℝ) • p.2 + 1))
        {p : ℝ × ℂ | p.2 ≠ 0} :=
      (continuousOn_const.mul hunit).add
        ((continuousOn_const.mul hsC).mul (hunit.add continuousOn_const))
    have hq : ContinuousOn
        (fun p : ℝ × ℂ ↦ ‖p.2‖ •
          ((2 * ((‖p.2‖⁻¹ : ℝ) • p.2) + Complex.I * (p.1 : ℂ) * ((‖p.2‖⁻¹ : ℝ) • p.2 + 1)) /
            ((2 : ℂ) - Complex.I * (p.1 : ℂ) * ((‖p.2‖⁻¹ : ℝ) • p.2 + 1))))
        {p : ℝ × ℂ | p.2 ≠ 0} :=
      (continuous_norm.comp continuous_snd).continuousOn.smul
        (hnum.div hden fun p hp ↦ cayley_denom_ne_zero p.1 (norm_inv_smul_eq_one hp))
    have heq : (fun p : ℝ × ℂ ↦ cayleyHilbertFun p.1 p.2) =ᶠ[𝓝 (s₀, z₀)]
        fun p : ℝ × ℂ ↦ ‖p.2‖ •
          ((2 * ((‖p.2‖⁻¹ : ℝ) • p.2) + Complex.I * (p.1 : ℂ) * ((‖p.2‖⁻¹ : ℝ) • p.2 + 1)) /
            ((2 : ℂ) - Complex.I * (p.1 : ℂ) * ((‖p.2‖⁻¹ : ℝ) • p.2 + 1))) := by
      filter_upwards [hopen] with p hp
      rw [cayleyHilbertFun_apply_ne hp, cayleyStep]
      split_ifs with h1
      · rfl
      · exact absurd (norm_inv_smul_eq_one hp) h1
    exact (hq.continuousAt hopen).congr heq.symm

/-- A concrete continuous flow on the Hilbert space `ℂ` obtained by extending the stereographic
(Cayley) homoclinic flow on the unit circle radially to `ℂ`. -/
def cayleyHilbertFlow : Flow ℝ ℂ where
  toFun := cayleyHilbertFun
  cont' := continuous_cayleyHilbertFun
  map_add' s₁ s₂ z := (cayleyHilbertFun_add s₁ s₂ z).symm
  map_zero' z := cayleyHilbertFun_zero z

/-- Explicit homoclinic trajectory `t ↦ (1 + i t) / (1 - i t)` in `ℂ` approaching `-1` as
`t → ±∞`. -/
def cayleyHilbertOrbit (t : ℝ) : ℂ :=
  (1 + Complex.I * t) / (1 - Complex.I * t)

theorem cayleyHilbertOrbit_eq_flow (t : ℝ) :
    cayleyHilbertOrbit t = cayleyHilbertFlow t 1 := by
  have hflow : cayleyHilbertFlow t 1 = cayleyHilbertFun t 1 := rfl
  rw [hflow, cayleyHilbertOrbit, cayleyHilbertFun_apply_ne one_ne_zero, norm_one, inv_one,
    one_smul, one_smul, cayleyStep]
  split_ifs with h1
  · have hd : (2 : ℂ) - Complex.I * t * (1 + 1) ≠ 0 := cayley_denom_ne_zero t norm_one
    have hd' : (1 : ℂ) - Complex.I * t ≠ 0 := by
      intro h; apply hd; linear_combination 2 * h
    field_simp [hd, hd']; ring
  · exact absurd norm_one h1

private lemma tendsto_cayleyHilbertOrbit_atTop :
    Tendsto cayleyHilbertOrbit atTop (𝓝 (-1 : ℂ)) := by
  have hinv_real : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinv : Tendsto (fun t : ℝ ↦ ((t : ℂ)⁻¹)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hinv_real
  have hrew : ∀ᶠ t : ℝ in atTop, cayleyHilbertOrbit t =
      ((t : ℂ)⁻¹ + Complex.I) / ((t : ℂ)⁻¹ - Complex.I) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have h1 : (1 : ℂ) - Complex.I * t ≠ 0 := by
      intro h; apply cayley_denom_ne_zero t norm_one; linear_combination 2 * h
    have h2 : (t : ℂ)⁻¹ - Complex.I ≠ 0 := by
      intro h
      have hmul := congrArg (· * (t : ℂ)) h
      rw [sub_mul, inv_mul_cancel₀ htC, zero_mul] at hmul
      exact h1 hmul
    rw [cayleyHilbertOrbit]; field_simp [htC, h1, h2]
  have hlim : Tendsto (fun t : ℝ ↦ ((t : ℂ)⁻¹ + Complex.I) / ((t : ℂ)⁻¹ - Complex.I))
      atTop (𝓝 ((0 + Complex.I) / (0 - Complex.I))) :=
    (hinv.add tendsto_const_nhds).div (hinv.sub tendsto_const_nhds) (by simp [Complex.I_ne_zero])
  have heval : (0 + Complex.I) / (0 - Complex.I) = (-1 : ℂ) := by
    rw [zero_add, zero_sub, div_neg_eq_neg_div, div_self Complex.I_ne_zero]
  rw [heval] at hlim
  exact hlim.congr' (EventuallyEq.symm hrew)

private lemma tendsto_cayleyHilbertOrbit_atBot :
    Tendsto cayleyHilbertOrbit atBot (𝓝 (-1 : ℂ)) := by
  have heq : (fun t : ℝ ↦ (cayleyHilbertOrbit (-t))⁻¹) = cayleyHilbertOrbit := by
    ext t
    have hd1 : (1 : ℂ) - Complex.I * t ≠ 0 := by
      intro h; apply cayley_denom_ne_zero t norm_one; linear_combination 2 * h
    have hc1 : (1 : ℂ) - Complex.I * ((-t : ℝ) : ℂ) = 1 + Complex.I * (t : ℂ) := by
      push_cast; ring
    have hc2 : (1 : ℂ) + Complex.I * ((-t : ℝ) : ℂ) = 1 - Complex.I * (t : ℂ) := by
      push_cast; ring
    simp only [cayleyHilbertOrbit, inv_div, hc1, hc2]
  have hlim : Tendsto (fun t : ℝ ↦ (cayleyHilbertOrbit t)⁻¹) atTop (𝓝 ((-1 : ℂ)⁻¹)) :=
    tendsto_cayleyHilbertOrbit_atTop.inv₀ (by norm_num)
  have hcomp := hlim.comp tendsto_neg_atBot_atTop
  change Tendsto (fun t : ℝ ↦ (cayleyHilbertOrbit (-t))⁻¹) atBot (𝓝 ((-1 : ℂ)⁻¹)) at hcomp
  rw [heq, inv_neg, inv_one] at hcomp
  exact hcomp

/-- Non-vacuity witness: `cayleyHilbertOrbit` is a nontrivial homoclinic orbit to `-1` under
`cayleyHilbertFlow` in the Hilbert space `ℂ` (with `cayleyHilbertOrbit 0 = 1 ≠ -1`). -/
theorem isHomoclinicOrbit_cayleyHilbertOrbit :
    IsHomoclinicOrbit cayleyHilbertFlow (-1 : ℂ) cayleyHilbertOrbit ∧
      cayleyHilbertOrbit 0 ≠ (-1 : ℂ) := by
  refine ⟨⟨fun s t ↦ ?_, tendsto_cayleyHilbertOrbit_atTop, tendsto_cayleyHilbertOrbit_atBot⟩, ?_⟩
  · rw [cayleyHilbertOrbit_eq_flow t, cayleyHilbertOrbit_eq_flow (t + s),
      ← cayleyHilbertFlow.map_add, add_comm]
  · simp [cayleyHilbertOrbit]; norm_num

end HomoclinicOrbits

/-! ### 2. KS Operator and $L^2_{\mathrm{per}}([0, L])$ Phase Space -/

section KSPhaseSpace

/-- Canonical periodic phase space $L^2_{\mathrm{per}}([0, L]) := L^2(\mathbb{R}/L\mathbb{Z},
\mathbb{R})$ equipped with Lebesgue/Haar measure of total mass `L`. -/
abbrev KSHilbert (L : ℝ) [Fact (0 < L)] :=
  Lp ℝ 2 (volume : Measure (AddCircle L))

/-- Lift an `L`-periodic function `u : ℝ → ℝ` to a function on `AddCircle L`. -/
def periodicToCircle (L : ℝ) (u : ℝ → ℝ) (hu : Periodic u L) : AddCircle L → ℝ :=
  hu.lift

theorem periodicToCircle_def (L : ℝ) (u : ℝ → ℝ) (hu : Periodic u L) :
    periodicToCircle L u hu = hu.lift :=
  rfl

@[simp]
theorem periodicToCircle_coe (L : ℝ) (u : ℝ → ℝ) (hu : Periodic u L) (x : ℝ) :
    periodicToCircle L u hu (x : AddCircle L) = u x :=
  rfl

/-- Bundled continuous map on `AddCircle L` associated to a continuous `L`-periodic function. -/
def periodicContinuousMap (L : ℝ) (u : ℝ → ℝ)
    (hu_cont : Continuous u) (hu_per : Periodic u L) : C(AddCircle L, ℝ) where
  toFun := periodicToCircle L u hu_per
  continuous_toFun := continuous_coinduced_dom.mpr hu_cont

@[simp]
theorem periodicContinuousMap_apply (L : ℝ) (u : ℝ → ℝ)
    (hu_cont : Continuous u) (hu_per : Periodic u L) (x : ℝ) :
    periodicContinuousMap L u hu_cont hu_per (x : AddCircle L) = u x :=
  rfl

/-- Canonical embedding of a continuous `L`-periodic function `u : ℝ → ℝ` into `KSHilbert L`. -/
def toKSHilbert (L : ℝ) [Fact (0 < L)] (u : ℝ → ℝ)
    (hu_cont : Continuous u) (hu_per : Periodic u L) : KSHilbert L :=
  ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ
    (periodicContinuousMap L u hu_cont hu_per)

theorem toKSHilbert_def (L : ℝ) [Fact (0 < L)] (u : ℝ → ℝ)
    (hu_cont : Continuous u) (hu_per : Periodic u L) :
    toKSHilbert L u hu_cont hu_per =
      ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ
        (periodicContinuousMap L u hu_cont hu_per) :=
  rfl

theorem toKSHilbert_ae_eq (L : ℝ) [Fact (0 < L)] (u : ℝ → ℝ)
    (hu_cont : Continuous u) (hu_per : Periodic u L) :
    (toKSHilbert L u hu_cont hu_per : AddCircle L → ℝ) =ᵐ[volume]
      periodicContinuousMap L u hu_cont hu_per :=
  ContinuousMap.coeFn_toLp _ _

theorem toKSHilbert_zero (L : ℝ) [Fact (0 < L)] :
    toKSHilbert L (0 : ℝ → ℝ) continuous_zero (fun _ ↦ rfl) = 0 := by
  have h0 : periodicContinuousMap L (0 : ℝ → ℝ) continuous_zero (fun _ ↦ rfl) = 0 := by
    ext x; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x; rfl
  exact (congrArg (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ) h0).trans
    (map_zero _)

theorem toKSHilbert_add (L : ℝ) [Fact (0 < L)] {u v : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_per : Periodic u L)
    (hv_cont : Continuous v) (hv_per : Periodic v L) :
    toKSHilbert L (u + v) (hu_cont.add hv_cont) (hu_per.add hv_per) =
      toKSHilbert L u hu_cont hu_per + toKSHilbert L v hv_cont hv_per := by
  have hadd : periodicContinuousMap L (u + v) (hu_cont.add hv_cont) (hu_per.add hv_per) =
      periodicContinuousMap L u hu_cont hu_per +
        periodicContinuousMap L v hv_cont hv_per := by
    ext x; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x; rfl
  rw [toKSHilbert_def, hadd, map_add, ← toKSHilbert_def, ← toKSHilbert_def]

theorem toKSHilbert_neg (L : ℝ) [Fact (0 < L)] {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_per : Periodic u L) :
    toKSHilbert L (-u) hu_cont.neg (fun x ↦ by simp [hu_per x]) =
      -toKSHilbert L u hu_cont hu_per := by
  have hneg : periodicContinuousMap L (-u) hu_cont.neg (fun x ↦ by simp [hu_per x]) =
      -periodicContinuousMap L u hu_cont hu_per := by
    ext x; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x; rfl
  simp only [toKSHilbert, hneg, map_neg]

theorem toKSHilbert_sub (L : ℝ) [Fact (0 < L)] {u v : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_per : Periodic u L)
    (hv_cont : Continuous v) (hv_per : Periodic v L) :
    toKSHilbert L (u - v) (hu_cont.sub hv_cont) (hu_per.sub hv_per) =
      toKSHilbert L u hu_cont hu_per - toKSHilbert L v hv_cont hv_per := by
  have hsub : periodicContinuousMap L (u - v) (hu_cont.sub hv_cont) (hu_per.sub hv_per) =
      periodicContinuousMap L u hu_cont hu_per -
        periodicContinuousMap L v hv_cont hv_per := by
    ext x; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x; rfl
  rw [toKSHilbert_def, hsub, map_sub, ← toKSHilbert_def, ← toKSHilbert_def]

theorem toKSHilbert_smul (L : ℝ) [Fact (0 < L)] (c : ℝ) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_per : Periodic u L) :
    toKSHilbert L (c • u) (continuous_const.smul hu_cont) (hu_per.smul c) =
      c • toKSHilbert L u hu_cont hu_per := by
  have hsmul : periodicContinuousMap L (c • u) (continuous_const.smul hu_cont) (hu_per.smul c) =
      c • periodicContinuousMap L u hu_cont hu_per := by
    ext x; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x; rfl
  rw [toKSHilbert_def, hsmul, map_smul, ← toKSHilbert_def]

theorem toKSHilbert_congr (L : ℝ) [Fact (0 < L)] {u v : ℝ → ℝ}
    (huv : u = v) (hu_cont : Continuous u) (hu_per : Periodic u L)
    (hv_cont : Continuous v) (hv_per : Periodic v L) :
    toKSHilbert L u hu_cont hu_per = toKSHilbert L v hv_cont hv_per := by
  subst huv; rfl

/-- The `KSHilbert L` inner product of two continuous `L`-periodic functions equals the interval
integral $\int_0^L u(x) v(x)\,dx$. -/
theorem inner_toKSHilbert_eq_integral (L : ℝ) [Fact (0 < L)] {u v : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_per : Periodic u L)
    (hv_cont : Continuous v) (hv_per : Periodic v L) :
    ⟪toKSHilbert L u hu_cont hu_per, toKSHilbert L v hv_cont hv_per⟫_ℝ =
      ∫ x in (0 : ℝ)..L, u x * v x := by
  rw [toKSHilbert_def, toKSHilbert_def, ContinuousMap.inner_toLp]
  have hprod : (fun z : AddCircle L ↦
      periodicContinuousMap L v hv_cont hv_per z *
        (starRingEnd ℝ) (periodicContinuousMap L u hu_cont hu_per z)) =
      fun z : AddCircle L ↦
        periodicContinuousMap L u hu_cont hu_per z *
          periodicContinuousMap L v hv_cont hv_per z := by
    ext z; simp [mul_comm]
  rw [hprod, ← AddCircle.intervalIntegral_preimage L 0, zero_add]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp

/-- Uniform sup-bound on `[0, L]` controls the `KSHilbert L` norm by `√L * M`. -/
theorem norm_toKSHilbert_le_sqrt_mul_of_le (L : ℝ) [Fact (0 < L)] {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_per : Periodic u L)
    {M : ℝ} (hM_nonneg : 0 ≤ M) (hM : ∀ x ∈ Icc (0 : ℝ) L, |u x| ≤ M) :
    ‖toKSHilbert L u hu_cont hu_per‖ ≤ Real.sqrt L * M := by
  have hL : (0 : ℝ) < L := Fact.out
  have hnorm_sq : ‖toKSHilbert L u hu_cont hu_per‖ ^ 2 = ∫ x in (0 : ℝ)..L, u x * u x := by
    rw [← real_inner_self_eq_norm_sq, inner_toKSHilbert_eq_integral]
  have hint_le : ∫ x in (0 : ℝ)..L, u x * u x ≤ ∫ _ in (0 : ℝ)..L, M ^ 2 := by
    refine intervalIntegral.integral_mono_on hL.le
      ((hu_cont.mul hu_cont).intervalIntegrable 0 L) intervalIntegrable_const fun x hx ↦ ?_
    have hax : |u x| ≤ M := hM x hx
    calc
      u x * u x = |u x| ^ 2 := by rw [sq_abs, sq]
      _ ≤ M ^ 2 := sq_le_sq' (by linarith [abs_nonneg (u x)]) hax
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
  have hrhs : (Real.sqrt L * M) ^ 2 = L * M ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hL.le]
  rw [← hrhs, ← hnorm_sq] at hint_le
  exact le_of_sq_le_sq hint_le (mul_nonneg (Real.sqrt_nonneg L) hM_nonneg)

/-- Supremum norm of `|u|` on `[0, L]`. -/
def supNormOnIcc (L : ℝ) (u : ℝ → ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ |u x|) '' Icc 0 L)

theorem supNormOnIcc_nonneg (L : ℝ) (u : ℝ → ℝ) :
    0 ≤ supNormOnIcc L u :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _

theorem abs_le_supNormOnIcc {L : ℝ} {u : ℝ → ℝ} (hu : Continuous u)
    {x : ℝ} (hx : x ∈ Icc 0 L) : |u x| ≤ supNormOnIcc L u :=
  le_csSup (isCompact_Icc.image hu.abs).bddAbove ⟨x, hx, rfl⟩

/-- The `KSHilbert L` norm of a continuous `L`-periodic function is bounded by
`√L * sup_[0,L] |u|`. -/
theorem norm_toKSHilbert_le_sqrt_mul_sup (L : ℝ) [Fact (0 < L)] {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_per : Periodic u L) :
    ‖toKSHilbert L u hu_cont hu_per‖ ≤ Real.sqrt L * supNormOnIcc L u :=
  norm_toKSHilbert_le_sqrt_mul_of_le L hu_cont hu_per
    (supNormOnIcc_nonneg L u) fun _ hx ↦ abs_le_supNormOnIcc hu_cont hx

end KSPhaseSpace

/-! ### 3. Kuramoto--Sivashinsky Differential Operators -/

section KSOperators

/-- The nonlinear Kuramoto--Sivashinsky operator
$\mathcal{K}(u)(x) = -u''(x) - u^{(4)}(x) - u(x) u'(x)$. -/
def ksOp (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(iteratedDeriv 2 u x) - iteratedDeriv 4 u x - u x * deriv u x

theorem ksOp_def (u : ℝ → ℝ) (x : ℝ) :
    ksOp u x = -(iteratedDeriv 2 u x) - iteratedDeriv 4 u x - u x * deriv u x :=
  rfl

@[simp, grind =]
theorem ksOp_apply (u : ℝ → ℝ) (x : ℝ) :
    ksOp u x = -(iteratedDeriv 2 u x) - iteratedDeriv 4 u x - u x * deriv u x :=
  rfl

/-- The zero function is a steady state of the Kuramoto--Sivashinsky operator. -/
theorem ksOp_zero (x : ℝ) : ksOp (0 : ℝ → ℝ) x = 0 := by
  simp [ksOp_apply]

/-- Every constant profile is a steady state of the Kuramoto--Sivashinsky operator. -/
theorem ksOp_const (c x : ℝ) : ksOp (fun _ : ℝ ↦ c) x = 0 := by
  simp [ksOp_apply, iteratedDeriv_const]

/-- The linearized Kuramoto--Sivashinsky operator around `u`:
$D\mathcal{K}(u) v(x) = -v''(x) - v^{(4)}(x) - (u v)'(x)$. -/
def ksLin (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(iteratedDeriv 2 v x) - iteratedDeriv 4 v x - deriv (fun y ↦ u y * v y) x

theorem ksLin_def (u v : ℝ → ℝ) (x : ℝ) :
    ksLin u v x = -(iteratedDeriv 2 v x) - iteratedDeriv 4 v x - deriv (fun y ↦ u y * v y) x :=
  rfl

@[simp, grind =]
theorem ksLin_apply (u v : ℝ → ℝ) (x : ℝ) :
    ksLin u v x = -(iteratedDeriv 2 v x) - iteratedDeriv 4 v x - deriv (fun y ↦ u y * v y) x :=
  rfl

/-- The formal $L^2$-adjoint of `ksLin u`:
$L^\dagger(u) \psi(x) = -\psi''(x) - \psi^{(4)}(x) + u(x) \psi'(x)$. -/
def ksAdjoint (u ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(iteratedDeriv 2 ψ x) - iteratedDeriv 4 ψ x + u x * deriv ψ x

theorem ksAdjoint_def (u ψ : ℝ → ℝ) (x : ℝ) :
    ksAdjoint u ψ x = -(iteratedDeriv 2 ψ x) - iteratedDeriv 4 ψ x + u x * deriv ψ x :=
  rfl

@[simp, grind =]
theorem ksAdjoint_apply (u ψ : ℝ → ℝ) (x : ℝ) :
    ksAdjoint u ψ x = -(iteratedDeriv 2 ψ x) - iteratedDeriv 4 ψ x + u x * deriv ψ x :=
  rfl

theorem ksOp_periodic {u : ℝ → ℝ} {L : ℝ} (hu : Periodic u L) :
    Periodic (ksOp u) L := by
  intro x
  rw [ksOp_apply, ksOp_apply, hu.iteratedDeriv 2 x, hu.iteratedDeriv 4 x, hu x, hu.deriv x]

theorem ksLin_periodic {u v : ℝ → ℝ} {L : ℝ} (hu : Periodic u L) (hv : Periodic v L) :
    Periodic (ksLin u v) L := by
  intro x
  rw [ksLin_apply, ksLin_apply, hv.iteratedDeriv 2 x, hv.iteratedDeriv 4 x]
  have hmul : Periodic (fun y ↦ u y * v y) L := hu.mul hv
  rw [hmul.deriv x]

theorem ksAdjoint_periodic {u ψ : ℝ → ℝ} {L : ℝ} (hu : Periodic u L) (hψ : Periodic ψ L) :
    Periodic (ksAdjoint u ψ) L := by
  intro x
  rw [ksAdjoint_apply, ksAdjoint_apply, hψ.iteratedDeriv 2 x, hψ.iteratedDeriv 4 x, hu x,
    hψ.deriv x]

private lemma contDiff_iteratedDeriv_of_add {f : ℝ → ℝ} {m k : ℕ}
    (hf : ContDiff ℝ ((m + k : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) := by
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv' m k hf

theorem contDiff_ksOp {u : ℝ → ℝ} {n : ℕ}
    (hu : ContDiff ℝ ((n + 4 : ℕ) : WithTop ℕ∞) u) :
    ContDiff ℝ (n : WithTop ℕ∞) (ksOp u) := by
  have h2 : ContDiff ℝ (n : WithTop ℕ∞) (iteratedDeriv 2 u) :=
    contDiff_iteratedDeriv_of_add (hu.of_le (by exact_mod_cast (by omega : n + 2 ≤ n + 4)))
  have h4 : ContDiff ℝ (n : WithTop ℕ∞) (iteratedDeriv 4 u) :=
    contDiff_iteratedDeriv_of_add hu
  have h1 : ContDiff ℝ (n : WithTop ℕ∞) (deriv u) := by
    rw [← iteratedDeriv_one]
    exact contDiff_iteratedDeriv_of_add (hu.of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 4)))
  have h0 : ContDiff ℝ (n : WithTop ℕ∞) u :=
    hu.of_le (by exact_mod_cast (by omega : n ≤ n + 4))
  exact (h2.neg.sub h4).sub (h0.mul h1)

theorem continuous_ksOp {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u) : Continuous (ksOp u) :=
  (contDiff_ksOp (n := 0) hu).continuous

theorem contDiff_ksLin {u v : ℝ → ℝ} {n : ℕ}
    (hu : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) u)
    (hv : ContDiff ℝ ((n + 4 : ℕ) : WithTop ℕ∞) v) :
    ContDiff ℝ (n : WithTop ℕ∞) (ksLin u v) := by
  have h2 : ContDiff ℝ (n : WithTop ℕ∞) (iteratedDeriv 2 v) :=
    contDiff_iteratedDeriv_of_add (hv.of_le (by exact_mod_cast (by omega : n + 2 ≤ n + 4)))
  have h4 : ContDiff ℝ (n : WithTop ℕ∞) (iteratedDeriv 4 v) :=
    contDiff_iteratedDeriv_of_add hv
  have hv1 : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) v :=
    hv.of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 4))
  have huv : ContDiff ℝ (n : WithTop ℕ∞) (deriv fun y ↦ u y * v y) := by
    rw [← iteratedDeriv_one]
    exact contDiff_iteratedDeriv_of_add (hu.mul hv1)
  exact (h2.neg.sub h4).sub huv

theorem continuous_ksLin {u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 4 v) :
    Continuous (ksLin u v) :=
  (contDiff_ksLin (n := 0) hu hv).continuous

theorem contDiff_ksAdjoint {u ψ : ℝ → ℝ} {n : ℕ}
    (hu : ContDiff ℝ (n : WithTop ℕ∞) u)
    (hψ : ContDiff ℝ ((n + 4 : ℕ) : WithTop ℕ∞) ψ) :
    ContDiff ℝ (n : WithTop ℕ∞) (ksAdjoint u ψ) := by
  have h2 : ContDiff ℝ (n : WithTop ℕ∞) (iteratedDeriv 2 ψ) :=
    contDiff_iteratedDeriv_of_add (hψ.of_le (by exact_mod_cast (by omega : n + 2 ≤ n + 4)))
  have h4 : ContDiff ℝ (n : WithTop ℕ∞) (iteratedDeriv 4 ψ) :=
    contDiff_iteratedDeriv_of_add hψ
  have hψ1 : ContDiff ℝ (n : WithTop ℕ∞) (deriv ψ) := by
    rw [← iteratedDeriv_one]
    exact contDiff_iteratedDeriv_of_add (hψ.of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 4)))
  exact (h2.neg.sub h4).add (hu.mul hψ1)

theorem continuous_ksAdjoint {u ψ : ℝ → ℝ} (hu : Continuous u) (hψ : ContDiff ℝ 4 ψ) :
    Continuous (ksAdjoint u ψ) :=
  (contDiff_ksAdjoint (n := 0) (contDiff_zero.mpr hu) hψ).continuous

theorem ksLin_zero_right (u : ℝ → ℝ) (x : ℝ) : ksLin u 0 x = 0 := by
  simp [ksLin_apply]

theorem ksAdjoint_zero_right (u : ℝ → ℝ) (x : ℝ) : ksAdjoint u 0 x = 0 := by
  simp [ksAdjoint_apply]

theorem ksLin_add_right {u v₁ v₂ : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x)
    (hv₁ : ContDiffAt ℝ 4 v₁ x) (hv₂ : ContDiffAt ℝ 4 v₂ x) :
    ksLin u (v₁ + v₂) x = ksLin u v₁ x + ksLin u v₂ x := by
  have hv₁d : DifferentiableAt ℝ v₁ x := hv₁.differentiableAt (by norm_num)
  have hv₂d : DifferentiableAt ℝ v₂ x := hv₂.differentiableAt (by norm_num)
  have hmul : (fun y ↦ u y * (v₁ + v₂) y) = (fun y ↦ u y * v₁ y) + (fun y ↦ u y * v₂ y) := by
    ext y; simp [mul_add]
  have hd_mul : deriv ((fun y ↦ u y * v₁ y) + (fun y ↦ u y * v₂ y)) x =
      deriv (fun y ↦ u y * v₁ y) x + deriv (fun y ↦ u y * v₂ y) x :=
    deriv_add (hu.mul hv₁d) (hu.mul hv₂d)
  have hid2 : iteratedDeriv 2 (v₁ + v₂) x = iteratedDeriv 2 v₁ x + iteratedDeriv 2 v₂ x :=
    iteratedDeriv_add (hv₁.of_le (m := 2) (by norm_num)) (hv₂.of_le (m := 2) (by norm_num))
  have hid4 : iteratedDeriv 4 (v₁ + v₂) x = iteratedDeriv 4 v₁ x + iteratedDeriv 4 v₂ x :=
    iteratedDeriv_add hv₁ hv₂
  simp only [ksLin_apply, hid2, hid4, hmul, hd_mul]
  ring

theorem ksLin_smul_right {u v : ℝ → ℝ} (c : ℝ) (x : ℝ) :
    ksLin u (c • v) x = c * ksLin u v x := by
  have hmul : (fun y ↦ u y * (c • v) y) = c • (fun y ↦ u y * v y) := by
    ext y; simp [smul_eq_mul]; ring
  rw [ksLin_apply, ksLin_apply, iteratedDeriv_const_smul_field, iteratedDeriv_const_smul_field,
    hmul, deriv_const_smul_field, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

theorem ksLin_neg_right (u v : ℝ → ℝ) (x : ℝ) :
    ksLin u (-v) x = -ksLin u v x := by
  simpa using ksLin_smul_right (u := u) (v := v) (-1) x

theorem ksAdjoint_add_right {u ψ₁ ψ₂ : ℝ → ℝ} {x : ℝ}
    (hψ₁ : ContDiffAt ℝ 4 ψ₁ x) (hψ₂ : ContDiffAt ℝ 4 ψ₂ x) :
    ksAdjoint u (ψ₁ + ψ₂) x = ksAdjoint u ψ₁ x + ksAdjoint u ψ₂ x := by
  have hψ₁d : DifferentiableAt ℝ ψ₁ x := hψ₁.differentiableAt (by norm_num)
  have hψ₂d : DifferentiableAt ℝ ψ₂ x := hψ₂.differentiableAt (by norm_num)
  have hid2 : iteratedDeriv 2 (ψ₁ + ψ₂) x = iteratedDeriv 2 ψ₁ x + iteratedDeriv 2 ψ₂ x :=
    iteratedDeriv_add (hψ₁.of_le (m := 2) (by norm_num)) (hψ₂.of_le (m := 2) (by norm_num))
  have hid4 : iteratedDeriv 4 (ψ₁ + ψ₂) x = iteratedDeriv 4 ψ₁ x + iteratedDeriv 4 ψ₂ x :=
    iteratedDeriv_add hψ₁ hψ₂
  simp only [ksAdjoint_apply, hid2, hid4, deriv_add hψ₁d hψ₂d]
  ring

theorem ksAdjoint_smul_right {u ψ : ℝ → ℝ} (c : ℝ) (x : ℝ) :
    ksAdjoint u (c • ψ) x = c * ksAdjoint u ψ x := by
  rw [ksAdjoint_apply, ksAdjoint_apply, iteratedDeriv_const_smul_field,
    iteratedDeriv_const_smul_field, deriv_const_smul_field, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

theorem ksAdjoint_neg_right (u ψ : ℝ → ℝ) (x : ℝ) :
    ksAdjoint u (-ψ) x = -ksAdjoint u ψ x := by
  simpa using ksAdjoint_smul_right (u := u) (ψ := ψ) (-1) x

end KSOperators

/-! ### 4. Fr\'echet / G\^ateaux Linearization -/

section Linearization

/-- Exact algebraic remainder identity for the Kuramoto--Sivashinsky operator:
$\mathcal{K}(u + v)(x) - \mathcal{K}(u)(x) - D\mathcal{K}(u)v(x) = -v(x) v'(x)$. -/
theorem ksOp_add_sub_self_sub_ksLin {u v : ℝ → ℝ} {x : ℝ}
    (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v) :
    ksOp (u + v) x - ksOp u x - ksLin u v x = -(v x * deriv v x) := by
  have hux : ContDiffAt ℝ 4 u x := hu.contDiffAt
  have hvx : ContDiffAt ℝ 4 v x := hv.contDiffAt
  have hud : DifferentiableAt ℝ u x := hux.differentiableAt (by norm_num)
  have hvd : DifferentiableAt ℝ v x := hvx.differentiableAt (by norm_num)
  have hd_add : deriv (u + v) x = deriv u x + deriv v x := deriv_add hud hvd
  have huv_deriv : deriv (fun y ↦ u y * v y) x = deriv u x * v x + u x * deriv v x :=
    deriv_mul hud hvd
  have hid2 : iteratedDeriv 2 (u + v) x = iteratedDeriv 2 u x + iteratedDeriv 2 v x :=
    iteratedDeriv_add (hux.of_le (m := 2) (by norm_num)) (hvx.of_le (m := 2) (by norm_num))
  have hid4 : iteratedDeriv 4 (u + v) x = iteratedDeriv 4 u x + iteratedDeriv 4 v x :=
    iteratedDeriv_add hux hvx
  simp only [ksOp_apply, ksLin_apply, Pi.add_apply, hd_add, huv_deriv, hid2, hid4]
  ring

/-- Pointwise directional derivative of the Kuramoto--Sivashinsky operator:
$\left.\frac{d}{d\eta}\right|_{\eta=0} \mathcal{K}(u + \eta v)(x) = D\mathcal{K}(u)v(x)$. -/
theorem hasDerivAt_ksOp_pointwise {u v : ℝ → ℝ} (x : ℝ)
    (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v) :
    HasDerivAt (fun η : ℝ ↦ ksOp (u + η • v) x) (ksLin u v x) 0 := by
  have hpoly : (fun η : ℝ ↦ ksOp (u + η • v) x) =
      fun η : ℝ ↦ ksOp u x + η * ksLin u v x - η ^ 2 * (v x * deriv v x) := by
    ext η
    have hsmv : ContDiff ℝ 4 (η • v) := contDiff_const.smul hv
    have hrem := ksOp_add_sub_self_sub_ksLin hu hsmv (x := x)
    rw [ksLin_smul_right] at hrem
    have hsm : (η • v) x * deriv (η • v) x = η ^ 2 * (v x * deriv v x) := by
      simp only [Pi.smul_apply, smul_eq_mul, deriv_const_smul_field]; ring
    linarith
  rw [hpoly]
  have hd : HasDerivAt (fun η : ℝ ↦ ksOp u x + η * ksLin u v x - η ^ 2 * (v x * deriv v x))
      (0 + 1 * ksLin u v x - (2 * 0) * (v x * deriv v x)) 0 := by
    refine ((hasDerivAt_const 0 (ksOp u x)).add ((hasDerivAt_id 0).mul_const (ksLin u v x))).sub ?_
    exact (((hasDerivAt_id 0).pow 2).mul_const (v x * deriv v x)).congr_deriv (by simp)
  simpa using hd

/-- Quadratic $L^2$ Fr\'echet remainder bound in `KSHilbert L`:
$\|\mathcal{K}(u + v) - \mathcal{K}(u) - D\mathcal{K}(u)v\|_{L^2} \le
  \sqrt{L} \cdot (\sup_{[0,L]} |v| \cdot \sup_{[0,L]} |v'|)$. -/
theorem toKSHilbert_ksOp_add_sub_norm_le (L : ℝ) [Fact (0 < L)] {u v : ℝ → ℝ}
    (hu_cont : ContDiff ℝ 4 u) (hu_per : Periodic u L)
    (hv_cont : ContDiff ℝ 4 v) (hv_per : Periodic v L) :
    ‖toKSHilbert L (ksOp (u + v)) (continuous_ksOp (ContDiff.add hu_cont hv_cont))
        (ksOp_periodic (hu_per.add hv_per)) -
      toKSHilbert L (ksOp u) (continuous_ksOp hu_cont) (ksOp_periodic hu_per) -
      toKSHilbert L (ksLin u v)
        (continuous_ksLin (hu_cont.of_le (by norm_num)) hv_cont)
        (ksLin_periodic hu_per hv_per)‖ ≤
      Real.sqrt L * (supNormOnIcc L v * supNormOnIcc L (deriv v)) := by
  have hdiff_eq : ksOp (u + v) - ksOp u - ksLin u v = fun x ↦ -(v x * deriv v x) := by
    ext x; exact ksOp_add_sub_self_sub_ksLin hu_cont hv_cont
  have hrem_cont : Continuous (fun x ↦ -(v x * deriv v x)) :=
    ((hv_cont.continuous).mul (hv_cont.continuous_deriv (by norm_num))).neg
  have hrem_per : Periodic (fun x ↦ -(v x * deriv v x)) L := fun x ↦ by
    simp only [hv_per x, hv_per.deriv x]
  have huv_cont : ContDiff ℝ 4 (u + v) := ContDiff.add hu_cont hv_cont
  have h1c : Continuous (ksOp (u + v)) := continuous_ksOp huv_cont
  have h1p : Periodic (ksOp (u + v)) L := ksOp_periodic (hu_per.add hv_per)
  have h2c : Continuous (ksOp u) := continuous_ksOp hu_cont
  have h2p : Periodic (ksOp u) L := ksOp_periodic hu_per
  have h3c : Continuous (ksLin u v) := continuous_ksLin (hu_cont.of_le (by norm_num)) hv_cont
  have h3p : Periodic (ksLin u v) L := ksLin_periodic hu_per hv_per
  have hvec_eq :
      toKSHilbert L (ksOp (u + v)) h1c h1p - toKSHilbert L (ksOp u) h2c h2p -
        toKSHilbert L (ksLin u v) h3c h3p =
      toKSHilbert L (fun x ↦ -(v x * deriv v x)) hrem_cont hrem_per := by
    rw [← toKSHilbert_sub L h1c h1p h2c h2p,
      ← toKSHilbert_sub L (h1c.sub h2c) (h1p.sub h2p) h3c h3p]
    exact toKSHilbert_congr L hdiff_eq (h1c.sub h2c |>.sub h3c) ((h1p.sub h2p).sub h3p)
      hrem_cont hrem_per
  rw [hvec_eq]
  refine norm_toKSHilbert_le_sqrt_mul_of_le L hrem_cont hrem_per
    (mul_nonneg (supNormOnIcc_nonneg L v) (supNormOnIcc_nonneg L (deriv v))) ?_
  intro x hx
  rw [abs_neg, abs_mul]
  exact mul_le_mul (abs_le_supNormOnIcc hv_cont.continuous hx)
    (abs_le_supNormOnIcc (hv_cont.continuous_deriv (by norm_num)) hx)
    (abs_nonneg _) (supNormOnIcc_nonneg L v)

/-- Directional derivative of `ksOp` in the Hilbert space `KSHilbert L` at `η = 0`. -/
theorem hasDerivAt_toKSHilbert_ksOp (L : ℝ) [Fact (0 < L)] {u v : ℝ → ℝ}
    (hu_cont : ContDiff ℝ 4 u) (hu_per : Periodic u L)
    (hv_cont : ContDiff ℝ 4 v) (hv_per : Periodic v L) :
    HasDerivAt
      (fun η : ℝ ↦
        toKSHilbert L (ksOp (u + η • v))
          (continuous_ksOp (hu_cont.add (hv_cont.const_smul η)))
          (ksOp_periodic (hu_per.add (hv_per.smul η))))
      (toKSHilbert L (ksLin u v)
        (continuous_ksLin (hu_cont.of_le (by norm_num)) hv_cont)
        (ksLin_periodic hu_per hv_per))
      0 := by
  let q : ℝ → ℝ := fun x ↦ v x * deriv v x
  have hq_cont : Continuous q := hv_cont.continuous.mul (hv_cont.continuous_deriv (by norm_num))
  have hq_per : Periodic q L := fun x ↦ by simp only [q, hv_per x, hv_per.deriv x]
  have hK0_cont : Continuous (ksOp u) := continuous_ksOp hu_cont
  have hK0_per : Periodic (ksOp u) L := ksOp_periodic hu_per
  have hL0_cont : Continuous (ksLin u v) :=
    continuous_ksLin (hu_cont.of_le (by norm_num)) hv_cont
  have hL0_per : Periodic (ksLin u v) L := ksLin_periodic hu_per hv_per
  let K0 : KSHilbert L := toKSHilbert L (ksOp u) hK0_cont hK0_per
  let L0 : KSHilbert L := toKSHilbert L (ksLin u v) hL0_cont hL0_per
  let Q0 : KSHilbert L := toKSHilbert L q hq_cont hq_per
  have hfun : (fun η : ℝ ↦
      toKSHilbert L (ksOp (u + η • v))
        (continuous_ksOp (hu_cont.add (hv_cont.const_smul η)))
        (ksOp_periodic (hu_per.add (hv_per.smul η)))) =
      fun η : ℝ ↦ K0 + η • L0 - (η ^ 2) • Q0 := by
    ext η
    have hpt : ksOp (u + η • v) = ksOp u + η • ksLin u v - (η ^ 2) • q := by
      ext x
      have hsmv : ContDiff ℝ 4 (η • v) := contDiff_const.smul hv_cont
      have hrem := ksOp_add_sub_self_sub_ksLin hu_cont hsmv (x := x)
      rw [ksLin_smul_right] at hrem
      have hsm : (η • v) x * deriv (η • v) x = η ^ 2 * q x := by
        simp only [q, Pi.smul_apply, smul_eq_mul, deriv_const_smul_field]; ring
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have h1c : Continuous (η • ksLin u v) := continuous_const.smul hL0_cont
    have h1p : Periodic (η • ksLin u v) L := hL0_per.smul η
    have h2c : Continuous (ksOp u + η • ksLin u v) := hK0_cont.add h1c
    have h2p : Periodic (ksOp u + η • ksLin u v) L := hK0_per.add h1p
    have h3c : Continuous ((η ^ 2) • q) := continuous_const.smul hq_cont
    have h3p : Periodic ((η ^ 2) • q) L := hq_per.smul (η ^ 2)
    have hK := toKSHilbert_congr L hpt
      (continuous_ksOp (hu_cont.add (hv_cont.const_smul η)))
      (ksOp_periodic (hu_per.add (hv_per.smul η)))
      (h2c.sub h3c) (h2p.sub h3p)
    rw [hK, toKSHilbert_sub L h2c h2p h3c h3p, toKSHilbert_add L hK0_cont hK0_per h1c h1p,
      toKSHilbert_smul L η hL0_cont hL0_per, toKSHilbert_smul L (η ^ 2) hq_cont hq_per]
  rw [hfun]
  have hd : HasDerivAt (fun η : ℝ ↦ K0 + η • L0 - (η ^ 2) • Q0)
      ((0 : KSHilbert L) + (1 : ℝ) • L0 - (2 * 0 : ℝ) • Q0) 0 := by
    refine ((hasDerivAt_const 0 K0).add ((hasDerivAt_id 0).smul_const L0)).sub ?_
    exact (((hasDerivAt_id 0).pow 2).smul_const Q0).congr_deriv (by simp)
  simpa using hd

end Linearization

/-! ### 5. Periodic Integration by Parts and Adjoint Operator -/

section PeriodicIBP

/-- Periodic integration by parts: for `C¹` `L`-periodic functions `f, g : ℝ → ℝ`,
$\int_0^L f(x) g'(x)\,dx = -\int_0^L f'(x) g(x)\,dx$. -/
theorem intervalIntegral_mul_deriv_periodic {L : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_per : Periodic f L)
    (hg : ContDiff ℝ 1 g) (hg_per : Periodic g L) :
    ∫ x in (0 : ℝ)..L, f x * deriv g x = -∫ x in (0 : ℝ)..L, deriv f x * g x := by
  have hf_diff : ∀ x ∈ uIcc 0 L, HasDerivAt f (deriv f x) x :=
    fun x _ ↦ (hf.differentiable one_ne_zero x).hasDerivAt
  have hg_diff : ∀ x ∈ uIcc 0 L, HasDerivAt g (deriv g x) x :=
    fun x _ ↦ (hg.differentiable one_ne_zero x).hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf_diff hg_diff
    (hf.continuous_deriv_one.intervalIntegrable 0 L)
    (hg.continuous_deriv_one.intervalIntegrable 0 L)
  have hfL : f L = f 0 := by simpa using hf_per 0
  have hgL : g L = g 0 := by simpa using hg_per 0
  rw [hfL, hgL, sub_self, zero_sub] at hibp
  exact hibp

/-- Second-order symmetric periodic integration by parts:
$\int_0^L \psi(x) v''(x)\,dx = \int_0^L \psi''(x) v(x)\,dx$. -/
theorem intervalIntegral_mul_iteratedDeriv_two_periodic {L : ℝ} {ψ v : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψ_per : Periodic ψ L)
    (hv : ContDiff ℝ 2 v) (hv_per : Periodic v L) :
    ∫ x in (0 : ℝ)..L, ψ x * iteratedDeriv 2 v x =
      ∫ x in (0 : ℝ)..L, iteratedDeriv 2 ψ x * v x := by
  have hv1 : ContDiff ℝ 1 (deriv v) := by
    rw [← iteratedDeriv_one]
    exact contDiff_iteratedDeriv_of_add (m := 1) (k := 1) (hv.of_le (by norm_num))
  have hψ1 : ContDiff ℝ 1 (deriv ψ) := by
    rw [← iteratedDeriv_one]
    exact contDiff_iteratedDeriv_of_add (m := 1) (k := 1) (hψ.of_le (by norm_num))
  have h2v : iteratedDeriv 2 v = deriv (deriv v) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h2ψ : iteratedDeriv 2 ψ = deriv (deriv ψ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hstep1 :=
    intervalIntegral_mul_deriv_periodic (hψ.of_le (by norm_num)) hψ_per hv1 hv_per.deriv
  have hstep2 :=
    intervalIntegral_mul_deriv_periodic hψ1 hψ_per.deriv (hv.of_le (by norm_num)) hv_per
  rw [h2v, h2ψ, hstep1, hstep2, neg_neg]

/-- Fourth-order symmetric periodic integration by parts:
$\int_0^L \psi(x) v^{(4)}(x)\,dx = \int_0^L \psi^{(4)}(x) v(x)\,dx$. -/
theorem intervalIntegral_mul_iteratedDeriv_four_periodic {L : ℝ} {ψ v : ℝ → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (hψ_per : Periodic ψ L)
    (hv : ContDiff ℝ 4 v) (hv_per : Periodic v L) :
    ∫ x in (0 : ℝ)..L, ψ x * iteratedDeriv 4 v x =
      ∫ x in (0 : ℝ)..L, iteratedDeriv 4 ψ x * v x := by
  have hψ2 : ContDiff ℝ 2 (iteratedDeriv 2 ψ) :=
    contDiff_iteratedDeriv_of_add (m := 2) (k := 2) hψ
  have hv2 : ContDiff ℝ 2 (iteratedDeriv 2 v) :=
    contDiff_iteratedDeriv_of_add (m := 2) (k := 2) hv
  have h4v : iteratedDeriv 4 v = iteratedDeriv 2 (iteratedDeriv 2 v) := by
    ext x; simp [iteratedDeriv_eq_iterate]
  have h4ψ : iteratedDeriv 4 ψ = iteratedDeriv 2 (iteratedDeriv 2 ψ) := by
    ext x; simp [iteratedDeriv_eq_iterate]
  rw [h4v, intervalIntegral_mul_iteratedDeriv_two_periodic (hψ.of_le (by norm_num)) hψ_per hv2
      (hv_per.iteratedDeriv 2),
    intervalIntegral_mul_iteratedDeriv_two_periodic hψ2 (hψ_per.iteratedDeriv 2)
      (hv.of_le (by norm_num)) hv_per, ← h4ψ]

/-- Formal $L^2$-adjoint identity on `[0, L]`:
$\int_0^L \psi(x) (D\mathcal{K}(u) v)(x)\,dx = \int_0^L (L^\dagger(u)\psi)(x) v(x)\,dx$. -/
theorem intervalIntegral_ksLin_eq_ksAdjoint {L : ℝ} {u v ψ : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_per : Periodic u L)
    (hv : ContDiff ℝ 4 v) (hv_per : Periodic v L)
    (hψ : ContDiff ℝ 4 ψ) (hψ_per : Periodic ψ L) :
    ∫ x in (0 : ℝ)..L, ψ x * ksLin u v x =
      ∫ x in (0 : ℝ)..L, ksAdjoint u ψ x * v x := by
  have huv : ContDiff ℝ 1 (fun y ↦ u y * v y) := hu.mul (hv.of_le (by norm_num))
  have huv_per : Periodic (fun y ↦ u y * v y) L := hu_per.mul hv_per
  have h2i : IntervalIntegrable (fun x ↦ ψ x * iteratedDeriv 2 v x) volume 0 L :=
    (hψ.continuous.mul ((contDiff_iteratedDeriv_of_add (m := 0) (k := 2)
      (hv.of_le (by norm_num))).continuous)).intervalIntegrable 0 L
  have h4i : IntervalIntegrable (fun x ↦ ψ x * iteratedDeriv 4 v x) volume 0 L :=
    (hψ.continuous.mul ((contDiff_iteratedDeriv_of_add (m := 0) (k := 4)
      hv).continuous)).intervalIntegrable 0 L
  have hdi : IntervalIntegrable (fun x ↦ ψ x * deriv (fun y ↦ u y * v y) x) volume 0 L :=
    (hψ.continuous.mul huv.continuous_deriv_one).intervalIntegrable 0 L
  have h2a : IntervalIntegrable (fun x ↦ iteratedDeriv 2 ψ x * v x) volume 0 L :=
    ((contDiff_iteratedDeriv_of_add (m := 0) (k := 2)
      (hψ.of_le (by norm_num))).continuous.mul hv.continuous).intervalIntegrable 0 L
  have h4a : IntervalIntegrable (fun x ↦ iteratedDeriv 4 ψ x * v x) volume 0 L :=
    ((contDiff_iteratedDeriv_of_add (m := 0) (k := 4) hψ).continuous.mul
      hv.continuous).intervalIntegrable 0 L
  have hda : IntervalIntegrable (fun x ↦ (u x * deriv ψ x) * v x) volume 0 L :=
    ((hu.continuous.mul (hψ.of_le (by norm_num)).continuous_deriv_one).mul
      hv.continuous).intervalIntegrable 0 L
  have hlhs : ∫ x in (0 : ℝ)..L, ψ x * ksLin u v x =
      -(∫ x in (0 : ℝ)..L, ψ x * iteratedDeriv 2 v x) -
        (∫ x in (0 : ℝ)..L, ψ x * iteratedDeriv 4 v x) -
        (∫ x in (0 : ℝ)..L, ψ x * deriv (fun y ↦ u y * v y) x) := by
    have hsplit : (fun x ↦ ψ x * ksLin u v x) =
        fun x ↦ (-(ψ x * iteratedDeriv 2 v x) - ψ x * iteratedDeriv 4 v x) -
          ψ x * deriv (fun y ↦ u y * v y) x := by
      ext x; simp only [ksLin_apply]; ring
    have h2n : IntervalIntegrable (fun x ↦ -(ψ x * iteratedDeriv 2 v x)) volume 0 L := h2i.neg
    have h24 : IntervalIntegrable
        (fun x ↦ -(ψ x * iteratedDeriv 2 v x) - ψ x * iteratedDeriv 4 v x) volume 0 L :=
      h2n.sub h4i
    have e1 := intervalIntegral.integral_sub h24 hdi
    have e2 := intervalIntegral.integral_sub h2n h4i
    have e3 : ∫ x in (0 : ℝ)..L, -(ψ x * iteratedDeriv 2 v x) =
        -∫ x in (0 : ℝ)..L, ψ x * iteratedDeriv 2 v x := intervalIntegral.integral_neg
    rw [hsplit]
    exact e1.trans (congrArg (· - _) (e2.trans (congrArg (· - _) e3)))
  have hrhs : ∫ x in (0 : ℝ)..L, ksAdjoint u ψ x * v x =
      -(∫ x in (0 : ℝ)..L, iteratedDeriv 2 ψ x * v x) -
        (∫ x in (0 : ℝ)..L, iteratedDeriv 4 ψ x * v x) +
        (∫ x in (0 : ℝ)..L, (u x * deriv ψ x) * v x) := by
    have hsplit : (fun x ↦ ksAdjoint u ψ x * v x) =
        fun x ↦ (-(iteratedDeriv 2 ψ x * v x) - iteratedDeriv 4 ψ x * v x) +
          (u x * deriv ψ x) * v x := by
      ext x; simp only [ksAdjoint_apply]; ring
    have h2n : IntervalIntegrable (fun x ↦ -(iteratedDeriv 2 ψ x * v x)) volume 0 L := h2a.neg
    have h24 : IntervalIntegrable
        (fun x ↦ -(iteratedDeriv 2 ψ x * v x) - iteratedDeriv 4 ψ x * v x) volume 0 L :=
      h2n.sub h4a
    have e1 := intervalIntegral.integral_add h24 hda
    have e2 := intervalIntegral.integral_sub h2n h4a
    have e3 : ∫ x in (0 : ℝ)..L, -(iteratedDeriv 2 ψ x * v x) =
        -∫ x in (0 : ℝ)..L, iteratedDeriv 2 ψ x * v x := intervalIntegral.integral_neg
    rw [hsplit]
    exact e1.trans (congrArg (· + _) (e2.trans (congrArg (· - _) e3)))
  rw [hlhs, hrhs,
    intervalIntegral_mul_iteratedDeriv_two_periodic (hψ.of_le (by norm_num)) hψ_per
      (hv.of_le (by norm_num)) hv_per,
    intervalIntegral_mul_iteratedDeriv_four_periodic hψ hψ_per hv hv_per]
  have hibp := intervalIntegral_mul_deriv_periodic (hψ.of_le (by norm_num)) hψ_per huv huv_per
  have hprod : (fun x ↦ deriv ψ x * (u x * v x)) = fun x ↦ (u x * deriv ψ x) * v x := by
    ext x; ring
  rw [hprod] at hibp
  linarith

/-- Hilbert-space inner product form of the KS adjoint identity:
$\langle \psi, D\mathcal{K}(u) v \rangle_{L^2} = \langle L^\dagger(u)\psi, v \rangle_{L^2}$. -/
theorem inner_toKSHilbert_ksLin_eq_ksAdjoint (L : ℝ) [Fact (0 < L)] {u v ψ : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_per : Periodic u L)
    (hv : ContDiff ℝ 4 v) (hv_per : Periodic v L)
    (hψ : ContDiff ℝ 4 ψ) (hψ_per : Periodic ψ L) :
    ⟪toKSHilbert L ψ hψ.continuous hψ_per,
      toKSHilbert L (ksLin u v) (continuous_ksLin hu hv) (ksLin_periodic hu_per hv_per)⟫_ℝ =
      ⟪toKSHilbert L (ksAdjoint u ψ) (continuous_ksAdjoint hu.continuous hψ)
        (ksAdjoint_periodic hu_per hψ_per),
        toKSHilbert L v hv.continuous hv_per⟫_ℝ := by
  rw [inner_toKSHilbert_eq_integral, inner_toKSHilbert_eq_integral]
  exact intervalIntegral_ksLin_eq_ksAdjoint hu hu_per hv hv_per hψ hψ_per

end PeriodicIBP

/-! ### 6. Adjoint Bilinear Conservation and Repaired Tangent Evolution -/

section AdjointAndTangent

/-- Bilinear conservation in `KSHilbert L`: if `v` solves the linearized KS equation
$\dot{v}(t) = D\mathcal{K}(u_h(t)) v(t)$ and `ψ` solves the adjoint KS equation
$\dot{\psi}(t) = -L^\dagger(u_h(t)) \psi(t)$, then $\langle \psi(t), v(t) \rangle_{L^2}$ is
constant in time. Proved via `HasDerivAt.inner_adjoint_eq_zero`
(`PaperLib.Dynamics.PhaseReduction.Isochrons`). -/
theorem ks_adjoint_inner_eq_const_L2 (L : ℝ) [Fact (0 < L)]
    {u_h v_fun ψ_fun : ℝ → ℝ → ℝ}
    (hu : ∀ t, ContDiff ℝ 1 (u_h t)) (hu_per : ∀ t, Periodic (u_h t) L)
    (hv_reg : ∀ t, ContDiff ℝ 4 (v_fun t)) (hv_per : ∀ t, Periodic (v_fun t) L)
    (hψ_reg : ∀ t, ContDiff ℝ 4 (ψ_fun t)) (hψ_per : ∀ t, Periodic (ψ_fun t) L)
    (v ψ : ℝ → KSHilbert L)
    (hv_eq : ∀ t, v t = toKSHilbert L (v_fun t) (hv_reg t).continuous (hv_per t))
    (hψ_eq : ∀ t, ψ t = toKSHilbert L (ψ_fun t) (hψ_reg t).continuous (hψ_per t))
    (hv_deriv : ∀ t, HasDerivAt v
      (toKSHilbert L (ksLin (u_h t) (v_fun t))
        (continuous_ksLin (hu t) (hv_reg t)) (ksLin_periodic (hu_per t) (hv_per t))) t)
    (hψ_deriv : ∀ t, HasDerivAt ψ
      (-toKSHilbert L (ksAdjoint (u_h t) (ψ_fun t))
        (continuous_ksAdjoint (hu t).continuous (hψ_reg t))
        (ksAdjoint_periodic (hu_per t) (hψ_per t))) t)
    (t : ℝ) :
    ⟪ψ t, v t⟫_ℝ = ⟪ψ 0, v 0⟫_ℝ := by
  let L_rhs : ℝ → KSHilbert L := fun s ↦
    toKSHilbert L (ksLin (u_h s) (v_fun s))
      (continuous_ksLin (hu s) (hv_reg s)) (ksLin_periodic (hu_per s) (hv_per s))
  let Ldag_rhs : ℝ → KSHilbert L := fun s ↦
    toKSHilbert L (ksAdjoint (u_h s) (ψ_fun s))
      (continuous_ksAdjoint (hu s).continuous (hψ_reg s)) (ksAdjoint_periodic (hu_per s) (hψ_per s))
  have hadj_sv : ∀ s, ⟪ψ s, L_rhs s⟫_ℝ = ⟪Ldag_rhs s, v s⟫_ℝ := fun s ↦ by
    rw [hψ_eq s, hv_eq s]
    exact inner_toKSHilbert_ksLin_eq_ksAdjoint L (hu s) (hu_per s)
      (hv_reg s) (hv_per s) (hψ_reg s) (hψ_per s)
  have hd : ∀ s, HasDerivAt (fun τ ↦ ⟪ψ τ, v τ⟫_ℝ) 0 s := by
    intro s
    by_cases hψs : ψ s = 0
    · have hinner := (hψ_deriv s).inner ℝ (hv_deriv s)
      have h0 : ⟪ψ s, L_rhs s⟫_ℝ + ⟪-Ldag_rhs s, v s⟫_ℝ = 0 := by
        have h1 : ⟪ψ s, L_rhs s⟫_ℝ = 0 := by rw [hψs, inner_zero_left]
        have h2 : ⟪-Ldag_rhs s, v s⟫_ℝ = 0 := by
          rw [inner_neg_left, ← hadj_sv s, h1, neg_zero]
        rw [h1, h2, add_zero]
      exact hinner.congr_deriv h0
    · have hnorm_ne : ⟪ψ s, ψ s⟫_ℝ ≠ 0 := fun h ↦ hψs (inner_self_eq_zero.mp h)
      let J : ℝ → KSHilbert L → KSHilbert L := fun τ y ↦
        L_rhs τ + ((⟪Ldag_rhs τ, y⟫_ℝ - ⟪ψ τ, L_rhs τ⟫_ℝ) / ⟪ψ τ, ψ τ⟫_ℝ) • ψ τ
      have hJ_self : J s (v s) = L_rhs s := by
        simp only [J, ← hadj_sv s, sub_self, zero_div, zero_smul, add_zero]
      have hV' : HasDerivAt v ((1 : ℝ) • J s (v s)) s := by
        simpa only [one_smul, hJ_self] using hv_deriv s
      have hadj : ∀ y, ⟪-Ldag_rhs s, y⟫_ℝ = -(1 * ⟪ψ s, J s y⟫_ℝ) := fun y ↦ by
        simp only [J, inner_add_right, inner_smul_right, one_mul, div_mul_cancel₀ _ hnorm_ne,
          add_sub_cancel, inner_neg_left]
      exact (hψ_deriv s).inner_adjoint_eq_zero hV' hadj
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0

/-- Classical space-time Leibniz conservation for the KS linearized and adjoint equations on
`[0, L]`: under spatial `C¹`/`C⁴` periodicity, joint continuity, and pointwise time equations
$v_t = D\mathcal{K}(u_h) v$ and $\psi_t = -L^\dagger(u_h)\psi$, the pairing
$\int_0^L \psi(x, t) v(x, t)\,dx$ is independent of `t`. -/
theorem intervalIntegral_ks_adjoint_eq_const (L : ℝ)
    {u_h v ψ : ℝ → ℝ → ℝ}
    (hu_reg : ∀ t, ContDiff ℝ 1 (u_h t)) (hu_per : ∀ t, Periodic (u_h t) L)
    (hv_reg : ∀ t, ContDiff ℝ 4 (v t)) (hv_per : ∀ t, Periodic (v t) L)
    (hψ_reg : ∀ t, ContDiff ℝ 4 (ψ t)) (hψ_per : ∀ t, Periodic (ψ t) L)
    (hv_cont : Continuous (fun p : ℝ × ℝ ↦ v p.1 p.2))
    (hψ_cont : Continuous (fun p : ℝ × ℝ ↦ ψ p.1 p.2))
    (hv_rhs_cont : Continuous (fun p : ℝ × ℝ ↦ ksLin (u_h p.1) (v p.1) p.2))
    (hψ_rhs_cont : Continuous (fun p : ℝ × ℝ ↦ ksAdjoint (u_h p.1) (ψ p.1) p.2))
    (hv_t : ∀ t x, HasDerivAt (fun s ↦ v s x) (ksLin (u_h t) (v t) x) t)
    (hψ_t : ∀ t x, HasDerivAt (fun s ↦ ψ s x) (-ksAdjoint (u_h t) (ψ t) x) t)
    (t : ℝ) :
    ∫ x in (0 : ℝ)..L, ψ t x * v t x = ∫ x in (0 : ℝ)..L, ψ 0 x * v 0 x := by
  let F : ℝ → ℝ → ℝ := fun s x ↦ ψ s x * v s x
  let F' : ℝ → ℝ → ℝ := fun s x ↦
    (-ksAdjoint (u_h s) (ψ s) x) * v s x + ψ s x * ksLin (u_h s) (v s) x
  have hF_cont : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2) := hψ_cont.mul hv_cont
  have hF'_cont : Continuous (fun p : ℝ × ℝ ↦ F' p.1 p.2) :=
    (hψ_rhs_cont.neg.mul hv_cont).add (hψ_cont.mul hv_rhs_cont)
  have hd : ∀ s, HasDerivAt (fun τ ↦ ∫ x in (0 : ℝ)..L, F τ x) 0 s := by
    intro s
    let K : Set (ℝ × ℝ) := Icc (s - 1) (s + 1) ×ˢ uIcc 0 L
    have hK : IsCompact K := isCompact_Icc.prod isCompact_uIcc
    let M : ℝ := sSup ((fun p : ℝ × ℝ ↦ ‖F' p.1 p.2‖) '' K)
    have h_le : ∀ τ ∈ Ioo (s - 1) (s + 1), ∀ x ∈ uIcc 0 L, ‖F' τ x‖ ≤ M := fun τ hτ x hx ↦
      le_csSup (hK.image hF'_cont.norm).bddAbove
        ⟨(τ, x), ⟨Ioo_subset_Icc_self hτ, hx⟩, rfl⟩
    have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := 0) (b := L)
      (F := F) (F' := F') (x₀ := s) (s := Ioo (s - 1) (s + 1)) (bound := fun _ ↦ M)
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Filter.Eventually.of_forall fun τ ↦
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 L)
      (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x hx τ hτ ↦ h_le τ hτ x (uIoc_subset_uIcc hx))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun x _ τ _ ↦ (hψ_t τ x).mul (hv_t τ x))
    have hint1 : IntervalIntegrable (fun x ↦ -(ksAdjoint (u_h s) (ψ s) x * v s x)) volume 0 L :=
      ((hψ_rhs_cont.comp (continuous_const.prodMk continuous_id)).mul
        (hv_cont.comp (continuous_const.prodMk continuous_id))).neg.intervalIntegrable 0 L
    have hint2 : IntervalIntegrable (fun x ↦ ψ s x * ksLin (u_h s) (v s) x) volume 0 L :=
      ((hψ_cont.comp (continuous_const.prodMk continuous_id)).mul
        (hv_rhs_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 L
    have hzero : ∫ x in (0 : ℝ)..L, F' s x = 0 := by
      have hsum : (fun x ↦ F' s x) =
          fun x ↦ -(ksAdjoint (u_h s) (ψ s) x * v s x) + ψ s x * ksLin (u_h s) (v s) x := by
        ext x; simp only [F']; ring
      have e1 := intervalIntegral.integral_add hint1 hint2
      have e2 : ∫ x in (0 : ℝ)..L, -(ksAdjoint (u_h s) (ψ s) x * v s x) =
          -∫ x in (0 : ℝ)..L, ksAdjoint (u_h s) (ψ s) x * v s x := intervalIntegral.integral_neg
      rw [hsum, e1, e2, intervalIntegral_ksLin_eq_ksAdjoint (hu_reg s) (hu_per s)
        (hv_reg s) (hv_per s) (hψ_reg s) (hψ_per s), neg_add_cancel]
    exact hmain.2.congr_deriv hzero
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0

/-- **Repaired tangent evolution identity in a normed space**: if $u_h : \mathbb{R} \to E$
solves $\dot{u}_h(s) = \mathcal{K}(u_h(s))$ for all $s$ and $\mathcal{K}$ has Fr\'echet
derivative $L(t)$ at $u_h(t)$, then $v(s) := \dot{u}_h(s)$ satisfies the nonautonomous linearized
equation $\dot{v}(t) = L(t) v(t)$, i.e., $(\partial_t - L(t)) \dot{u}_h = 0$. -/
theorem hasDerivAt_deriv_of_hasDerivAt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u_h : ℝ → E} {K : E → E} {L : ℝ → (E →L[ℝ] E)} {t : ℝ}
    (hu_eq : ∀ s : ℝ, HasDerivAt u_h (K (u_h s)) s)
    (hK : HasFDerivAt K (L t) (u_h t)) :
    HasDerivAt (deriv u_h) (L t (deriv u_h t)) t := by
  have hfn : deriv u_h = K ∘ u_h := funext fun s ↦ (hu_eq s).deriv
  have hcomp := hK.comp_hasDerivAt t (hu_eq t)
  have heval : K (u_h t) = deriv u_h t := (hu_eq t).deriv.symm
  rw [← hfn, heval] at hcomp
  exact hcomp

private noncomputable def spaceDiff (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ F p (0, 1)

private noncomputable def timeDiff (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ F p (1, 0)

private lemma contDiff_spaceDiff {F : ℝ × ℝ → ℝ} {m : ℕ}
    (hF : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) F) :
    ContDiff ℝ (m : WithTop ℕ∞) (spaceDiff F) :=
  (hF.fderiv_right (le_refl _)).clm_apply contDiff_const

private lemma contDiff_timeDiff {F : ℝ × ℝ → ℝ} {m : ℕ}
    (hF : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) F) :
    ContDiff ℝ (m : WithTop ℕ∞) (timeDiff F) :=
  (hF.fderiv_right (le_refl _)).clm_apply contDiff_const

private lemma deriv_spaceSlice_eq_spaceDiff {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (s x : ℝ) :
    deriv (fun y ↦ F (s, y)) x = spaceDiff F (s, x) := by
  have h1 : HasFDerivAt (fun y : ℝ ↦ (s, y)) (ContinuousLinearMap.inr ℝ ℝ ℝ) x :=
    (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
  have h2 := (hF.differentiable one_ne_zero (s, x)).hasFDerivAt.comp x h1
  simpa [spaceDiff, Function.comp_def] using h2.hasDerivAt.deriv

private lemma hasDerivAt_timeSlice_timeDiff {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (t x : ℝ) :
    HasDerivAt (fun s ↦ F (s, x)) (timeDiff F (t, x)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hF.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t h1

private lemma timeDiff_spaceDiff_comm {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (p : ℝ × ℝ) :
    timeDiff (spaceDiff F) p = spaceDiff (timeDiff F) p := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p
  have h1 : fderiv ℝ (spaceDiff F) p (1, 0) = fderiv ℝ (fderiv ℝ F) p (1, 0) (0, 1) := by
    have ha := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p)).fderiv
    change fderiv ℝ (fun q ↦ fderiv ℝ F q (0, 1)) p (1, 0) = _
    rw [ha]; simp
  have h2 : fderiv ℝ (timeDiff F) p (0, 1) = fderiv ℝ (fderiv ℝ F) p (0, 1) (1, 0) := by
    have ha := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p)).fderiv
    change fderiv ℝ (fun q ↦ fderiv ℝ F q (1, 0)) p (0, 1) = _
    rw [ha]; simp
  rw [timeDiff, spaceDiff, h1, h2]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma contDiff_iterate_spaceDiff {F : ℝ × ℝ → ℝ} (m k : ℕ)
    (hF : ContDiff ℝ ((m + k : ℕ) : WithTop ℕ∞) F) :
    ContDiff ℝ (m : WithTop ℕ∞) (spaceDiff^[k] F) := by
  induction k generalizing F with
  | zero => exact hF
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h' : ContDiff ℝ (((m + k : ℕ) + 1 : ℕ) : WithTop ℕ∞) F := by convert hF using 2
    exact ih (contDiff_spaceDiff h')

private lemma iteratedDeriv_eq_iterate_spaceDiff {F : ℝ × ℝ → ℝ} (k : ℕ)
    (hF : ContDiff ℝ (k : WithTop ℕ∞) F) (s x : ℝ) :
    iteratedDeriv k (fun y ↦ F (s, y)) x = (spaceDiff^[k] F) (s, x) := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1))
    have hfun : deriv (fun y ↦ F (s, y)) = fun y ↦ spaceDiff F (s, y) :=
      funext fun y ↦ deriv_spaceSlice_eq_spaceDiff hF1 s y
    rw [hfun]; exact ih (contDiff_spaceDiff hF)

private lemma timeDiff_iterate_spaceDiff {F : ℝ × ℝ → ℝ} (k : ℕ)
    (hF : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) F) (p : ℝ × ℝ) :
    timeDiff (spaceDiff^[k] F) p = (spaceDiff^[k] (timeDiff F)) p := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hF2 : ContDiff ℝ 2 F := hF.of_le (by exact_mod_cast (by omega : 2 ≤ k + 2))
    have hstep := ih (contDiff_spaceDiff hF)
    have hcomm : timeDiff (spaceDiff F) = spaceDiff (timeDiff F) :=
      funext fun q ↦ timeDiff_spaceDiff_comm hF2 q
    rw [hstep, hcomm]

private lemma hasDerivAt_time_iteratedDeriv {u_h : ℝ → ℝ → ℝ} {k : ℕ}
    (hu : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry u_h)) (t x : ℝ) :
    HasDerivAt (fun s ↦ iteratedDeriv k (u_h s) x)
      (iteratedDeriv k (fun y ↦ deriv (fun s ↦ u_h s y) t) x) t := by
  let F := Function.uncurry u_h
  have hFk : ContDiff ℝ (k : WithTop ℕ∞) F := hu.of_le (by exact_mod_cast (by omega : k ≤ k + 1))
  have hF1 : ContDiff ℝ 1 F := hu.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1))
  have hlhs : (fun s ↦ iteratedDeriv k (u_h s) x) = fun s ↦ (spaceDiff^[k] F) (s, x) :=
    funext fun s ↦ iteratedDeriv_eq_iterate_spaceDiff k hFk s x
  have hSk1 : ContDiff ℝ 1 (spaceDiff^[k] F) :=
    contDiff_iterate_spaceDiff 1 k (by convert hu using 2; rw [add_comm])
  have hdt := hasDerivAt_timeSlice_timeDiff hSk1 t x
  rw [timeDiff_iterate_spaceDiff k hu (t, x)] at hdt
  have hrhs1 : (spaceDiff^[k] (timeDiff F)) (t, x) =
      iteratedDeriv k (fun y ↦ timeDiff F (t, y)) x :=
    (iteratedDeriv_eq_iterate_spaceDiff k (contDiff_timeDiff hu) t x).symm
  have hrhs2 : (fun y ↦ timeDiff F (t, y)) = fun y ↦ deriv (fun s ↦ u_h s y) t :=
    funext fun y ↦ (hasDerivAt_timeSlice_timeDiff hF1 t y).deriv.symm
  rw [hlhs]; rwa [hrhs1, hrhs2] at hdt

/-- **Repaired pointwise tangent evolution for the Kuramoto--Sivashinsky equation**: if `u_h`
is jointly $C^5$ and solves $\partial_t u_h(t, x) = \mathcal{K}(u_h(t))(x)$, then the time
derivative $v(t, x) := \partial_t u_h(t, x)$ solves the linearized KS equation
$\partial_t v(t, x) = D\mathcal{K}(u_h(t)) v(t)(x)$. -/
theorem ks_tangent_evolution_pointwise {u_h : ℝ → ℝ → ℝ}
    (hu_reg : ContDiff ℝ 5 (Function.uncurry u_h))
    (hu_eq : ∀ s x : ℝ, HasDerivAt (fun τ ↦ u_h τ x) (ksOp (u_h s) x) s)
    (t x : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun τ ↦ u_h τ x) s)
      (ksLin (u_h t) (fun y ↦ deriv (fun τ ↦ u_h τ y) t) x) t := by
  let v : ℝ → ℝ → ℝ := fun s y ↦ deriv (fun τ ↦ u_h τ y) s
  have hv_eq : ∀ s y : ℝ, v s y = ksOp (u_h s) y := fun s y ↦ (hu_eq s y).deriv
  have hfn : (fun s ↦ v s x) = fun s ↦ ksOp (u_h s) x := funext fun s ↦ hv_eq s x
  have hd0 : HasDerivAt (fun s ↦ u_h s x) (v t x) t := by rw [hv_eq t x]; exact hu_eq t x
  have hd1 : HasDerivAt (fun s ↦ deriv (u_h s) x) (deriv (v t) x) t := by
    simpa only [iteratedDeriv_one] using
      hasDerivAt_time_iteratedDeriv (k := 1) (hu_reg.of_le (by norm_num)) t x
  have hd2 := hasDerivAt_time_iteratedDeriv (k := 2) (hu_reg.of_le (by norm_num)) t x
  have hd4 := hasDerivAt_time_iteratedDeriv (k := 4) hu_reg t x
  have hks_raw := ((hd2.neg.sub hd4).sub (hd0.mul hd1))
  have hks_fun : ((-fun s ↦ iteratedDeriv 2 (u_h s) x) - fun s ↦ iteratedDeriv 4 (u_h s) x) -
      (fun s ↦ u_h s x * deriv (u_h s) x) = fun s ↦ ksOp (u_h s) x := by
    ext s; simp only [Pi.sub_apply, Pi.neg_apply, ksOp_apply]
  have hks : HasDerivAt (fun s ↦ ksOp (u_h s) x)
      (-(iteratedDeriv 2 (v t) x) - iteratedDeriv 4 (v t) x -
        (v t x * deriv (u_h t) x + u_h t x * deriv (v t) x)) t := by
    rw [← hks_fun]; exact hks_raw
  have hut_diff : DifferentiableAt ℝ (u_h t) x :=
    ((hu_reg.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)).differentiable
      one_ne_zero x
  have hvt_diff : DifferentiableAt ℝ (v t) x := by
    have hv_cont2 : ContDiff ℝ 2 (fun y ↦ timeDiff (Function.uncurry u_h) (t, y)) :=
      (contDiff_timeDiff (hu_reg.of_le (by norm_num))).comp (contDiff_const.prodMk contDiff_id)
    have hveq : v t = fun y ↦ timeDiff (Function.uncurry u_h) (t, y) :=
      funext fun y ↦ (hasDerivAt_timeSlice_timeDiff (hu_reg.of_le (by norm_num)) t y).deriv
    rw [hveq]; exact hv_cont2.differentiable (by norm_num) x
  have huv_deriv : deriv (fun y ↦ u_h t y * v t y) x =
      deriv (u_h t) x * v t x + u_h t x * deriv (v t) x :=
    deriv_mul hut_diff hvt_diff
  have hval : -(iteratedDeriv 2 (v t) x) - iteratedDeriv 4 (v t) x -
      (v t x * deriv (u_h t) x + u_h t x * deriv (v t) x) = ksLin (u_h t) (v t) x := by
    rw [ksLin_apply, huv_deriv]; ring
  rw [hfn]; exact hks.congr_deriv hval

private lemma tendsto_inv_cosh_atTop :
    Tendsto (fun t : ℝ ↦ (Real.cosh t)⁻¹) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ 2 / Real.exp t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_exp_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
    (fun t ↦ (inv_pos.mpr (Real.cosh_pos t)).le) (fun t ↦ ?_)
  have hle : Real.exp t / 2 ≤ Real.cosh t := by
    rw [Real.cosh_eq]; linarith [(Real.exp_pos (-t)).le]
  calc
    (Real.cosh t)⁻¹ ≤ (Real.exp t / 2)⁻¹ := inv_anti₀ (by positivity) hle
    _ = 2 / Real.exp t := by rw [inv_div]

/-- **Counterexample to the Appendix B.5 kernel claim**: the explicit Duffing homoclinic orbit
$u_h(t) = (\sqrt{2}\,\mathrm{sech}\,t,\, -\sqrt{2}\,\mathrm{sech}\,t\tanh t)$ satisfies
$\dot{u}_h(t) = K(u_h(t))$ and $u_h(t) \to (0, 0)$ as $t \to \pm\infty$, and its time-translation
tangent $\dot{u}_h$ solves the repaired linearized equation $\frac{d}{dt}\dot{u}_h(t) =
L(t)\dot{u}_h(t)$, yet $L(0)\dot{u}_h(0) \neq 0$, so $\dot{u}_h(0) \notin \ker L(0)$. -/
theorem duffing_tangent_not_in_kernel :
    let K : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, p.1 - p.1 ^ 3)
    let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun p ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((1 - 3 * p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)
    let u_h : ℝ → ℝ × ℝ := fun t ↦
      (Real.sqrt 2 / Real.cosh t, -(Real.sqrt 2 * Real.sinh t) / Real.cosh t ^ 2)
    (∀ t : ℝ, HasDerivAt u_h (K (u_h t)) t) ∧
      Tendsto u_h atTop (𝓝 (0, 0)) ∧
      Tendsto u_h atBot (𝓝 (0, 0)) ∧
      (∀ t : ℝ, HasFDerivAt K (L (u_h t)) (u_h t)) ∧
      (∀ t : ℝ, HasDerivAt (deriv u_h) (L (u_h t) (deriv u_h t)) t) ∧
      L (u_h 0) (deriv u_h 0) ≠ 0 := by
  intro K L u_h
  have hcosh_ne : ∀ t : ℝ, Real.cosh t ≠ 0 := fun t ↦ (Real.cosh_pos t).ne'
  have hderiv_u : ∀ t : ℝ, HasDerivAt u_h (K (u_h t)) t := by
    intro t
    have hc := Real.hasDerivAt_cosh t
    have hs := Real.hasDerivAt_sinh t
    have hq : HasDerivAt (fun τ ↦ Real.sqrt 2 / Real.cosh τ)
        (-(Real.sqrt 2 * Real.sinh t) / Real.cosh t ^ 2) t := by
      convert (hasDerivAt_const t (Real.sqrt 2)).div hc (hcosh_ne t) using 1; ring
    have hp : HasDerivAt (fun τ ↦ -(Real.sqrt 2 * Real.sinh τ) / Real.cosh τ ^ 2)
        (Real.sqrt 2 / Real.cosh t - (Real.sqrt 2 / Real.cosh t) ^ 3) t := by
      have hnum : HasDerivAt (fun τ ↦ -(Real.sqrt 2 * Real.sinh τ))
          (-(Real.sqrt 2 * Real.cosh t)) t := by
        simpa only [neg_mul] using hs.const_mul (-Real.sqrt 2)
      have hden : HasDerivAt (fun τ ↦ Real.cosh τ ^ 2) (2 * Real.cosh t * Real.sinh t) t := by
        have hm : HasDerivAt (fun τ ↦ Real.cosh τ * Real.cosh τ)
            (Real.sinh t * Real.cosh t + Real.cosh t * Real.sinh t) t := hc.mul hc
        have hm2 := hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ sq (Real.cosh τ))
        exact hm2.congr_deriv (by ring)
      have hdiv := hnum.div hden (pow_ne_zero 2 (hcosh_ne t))
      have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
      have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      refine hdiv.congr_deriv ?_
      field_simp [hcosh_ne t]
      rw [show Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 by linarith, hsqrt]
      ring
    exact hq.prodMk hp
  have hK_fderiv : ∀ p : ℝ × ℝ, HasFDerivAt K (L p) p := by
    intro p
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 - q.1 ^ 3)
        ((1 - 3 * p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have hpow : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 3)
          ((3 * p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        simpa [Nat.cast_ofNat] using hfst.pow 3
      have hsub := hfst.sub hpow
      have heqL : ContinuousLinearMap.fst ℝ ℝ ℝ - (3 * p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ =
          (1 - 3 * p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
        apply ContinuousLinearMap.ext; intro w
        change w.1 - (3 * p.1 ^ 2) * w.1 = (1 - 3 * p.1 ^ 2) * w.1; ring
      rwa [heqL] at hsub
    exact h1.prodMk h2
  have hlim_top : Tendsto u_h atTop (𝓝 (0, 0)) := by
    have hq_top : Tendsto (fun t : ℝ ↦ Real.sqrt 2 / Real.cosh t) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := Real.sqrt 2)).mul tendsto_inv_cosh_atTop
    have hp_top : Tendsto (fun t : ℝ ↦ -(Real.sqrt 2 * Real.sinh t) / Real.cosh t ^ 2)
        atTop (𝓝 0) := by
      have hnorm : ∀ t : ℝ,
          ‖-(Real.sqrt 2 * Real.sinh t) / Real.cosh t ^ 2‖ ≤ Real.sqrt 2 * (Real.cosh t)⁻¹ := by
        intro t
        have hsc : |Real.sinh t| ≤ Real.cosh t := by
          rw [abs_le, Real.sinh_eq, Real.cosh_eq]
          constructor <;> linarith [Real.exp_pos t, Real.exp_pos (-t)]
        have hcpos : 0 < Real.cosh t := Real.cosh_pos t
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_pow,
          abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), abs_of_pos hcpos]
        calc Real.sqrt 2 * |Real.sinh t| / Real.cosh t ^ 2
            ≤ Real.sqrt 2 * Real.cosh t / Real.cosh t ^ 2 := by gcongr
          _ = Real.sqrt 2 * (Real.cosh t)⁻¹ := by
            rw [sq, mul_div_mul_right _ _ hcpos.ne', div_eq_mul_inv]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds ?_ (fun t ↦ norm_nonneg _) hnorm)
      simpa using (tendsto_const_nhds (x := Real.sqrt 2)).mul tendsto_inv_cosh_atTop
    simpa [u_h, nhds_prod_eq] using hq_top.prodMk hp_top
  have hlim_bot : Tendsto u_h atBot (𝓝 (0, 0)) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ (p.1, -p.2)) :=
      continuous_fst.prodMk continuous_snd.neg
    have hlim2 : Tendsto (fun t : ℝ ↦ ((u_h t).1, -(u_h t).2)) atTop (𝓝 (0, 0)) := by
      simpa [Function.comp_def] using hcont.continuousAt.tendsto.comp hlim_top
    have hrew : (fun t : ℝ ↦ ((u_h (-t)).1, -(u_h (-t)).2)) = u_h := by
      ext t <;> simp [u_h, Real.cosh_neg, Real.sinh_neg, neg_div]
    simpa [Function.comp_def, hrew] using hlim2.comp tendsto_neg_atBot_atTop
  have htan : ∀ t : ℝ, HasDerivAt (deriv u_h) (L (u_h t) (deriv u_h t)) t := fun t ↦
    hasDerivAt_deriv_of_hasDerivAt_comp (L := fun s ↦ L (u_h s)) hderiv_u (hK_fderiv (u_h t))
  have hne : L (u_h 0) (deriv u_h 0) ≠ 0 := by
    rw [(hderiv_u 0).deriv, show u_h 0 = (Real.sqrt 2, 0) by
      simp [u_h, Real.cosh_zero, Real.sinh_zero]]
    intro hzero
    have hfst := congrArg Prod.fst hzero
    change Real.sqrt 2 - Real.sqrt 2 ^ 3 = 0 at hfst
    have hpow3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      rw [pow_succ, Real.sq_sqrt (by norm_num)]
    rw [hpow3] at hfst
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  exact ⟨hderiv_u, hlim_top, hlim_bot, fun t ↦ hK_fderiv (u_h t), htan, hne⟩

end AdjointAndTangent

end Papers.arxiv_2604_13099
