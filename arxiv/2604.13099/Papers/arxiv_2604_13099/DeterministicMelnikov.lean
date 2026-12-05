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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2604_13099.KuramotoSivashinsky

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deterministic Melnikov Theory for the Kuramoto--Sivashinsky Equation and ODEs

This module formalizes the deterministic Melnikov theory for Sumita Datta's paper
*Melnikov Analysis of Deterministic and Stochastic Manifold Splitting in the
Kuramoto--Sivashinsky Equation* (`arXiv:2604.13099`), covering equilibrium spectral instability,
first-order variational manifold splitting in real Hilbert spaces, the periodic
Kuramoto--Sivashinsky (KS) PDE, and finite-dimensional ODEs, transverse intersection persistence
via simple zeros, harmonic decomposition under periodic forcing, real-analytic ($C^\omega$) and
$C^\infty$ frequency dependence under exponential decay, finite-window convergence with
exponential tail bounds, and a joint non-vacuity witness on the periodic KS domain $L = 22$.

## Main declarations

- **Spectral Instability**:
  `linearized_unstable_of_pos_eigenvalue`, `linearized_unstable_of_pos_eigenvalue_complex`.
- **Variational Melnikov Splitting**:
  `melnikovFunctional`, `melnikovFunctional_def`, `melnikovFunctional_apply`,
  `melnikovFunctional_eq_variational_splitting`, `hasDerivAt_perturbed_manifold_splitting`,
  `ks_melnikov_eq_variational_splitting`, `ode_melnikov_eq_variational_splitting`,
  `inner_adjoint_tangent_eq_zero_of_bounded`.
- **Transverse Intersection Persistence**:
  `HasSimpleZero`, `hasSimpleZero_def`, `hasSimpleZero_iff`,
  `sub_eq_mul_integral_deriv_unitInterval`, `exists_perturbed_zero_of_simpleZero`.
- **Periodic Forcing Decomposition & Repaired Simple-Zero Criterion**:
  `melnikovPeriodicA`, `melnikovPeriodicA_def`, `melnikovPeriodicA_apply`,
  `melnikovPeriodicB`, `melnikovPeriodicB_def`, `melnikovPeriodicB_apply`,
  `melnikovFunctional_periodic`, `ks_melnikov_periodic`,
  `harmonicMelnikov_abs_le`, `harmonicMelnikov_eq_phase`,
  `harmonicMelnikov_hasSimpleZero_iff`, `harmonicMelnikov_infinitely_many_simpleZeros`,
  `harmonicMelnikov_not_hasSimpleZero_of_omega_zero`.
- **Exponential Decay & Smooth Frequency Dependence**:
  `DecaysExponentially`, `decaysExponentially_def`, `decaysExponentially_iff`,
  `DecaysExponentially.tendsto_zero_atTop`, `DecaysExponentially.tendsto_zero_atBot`,
  `DecaysExponentially.integrable`, `integrable_pow_mul_of_decaysExponentially`,
  `hasDerivAt_melnikovPeriodicA`, `hasDerivAt_melnikovPeriodicB`,
  `contDiff_infty_melnikovPeriodicA`, `contDiff_infty_melnikovPeriodicB`.
- **Finite-Window Convergence & Joint Witness**:
  `melnikovWindow`, `melnikovWindow_def`, `melnikovWindow_apply`,
  `tendsto_melnikovWindow`, `abs_melnikovWindow_sub_le_exp`, `table3_melnikov_witness`.

## Source correspondence

- Section 2.2: `linearized_unstable_of_pos_eigenvalue`,
  `linearized_unstable_of_pos_eigenvalue_complex`.
- Sections 3.4--3.5: `melnikovFunctional`, `melnikovFunctional_eq_variational_splitting`,
  `hasDerivAt_perturbed_manifold_splitting`, `ks_melnikov_eq_variational_splitting`.
- Section 3.6 & Appendix A.5: `HasSimpleZero`, `sub_eq_mul_integral_deriv_unitInterval`,
  `exists_perturbed_zero_of_simpleZero`.
- Sections 3.7--3.9 (repaired): `melnikovPeriodicA`, `melnikovPeriodicB`,
  `melnikovFunctional_periodic`, `ks_melnikov_periodic`, `harmonicMelnikov_abs_le`,
  `harmonicMelnikov_eq_phase`, `harmonicMelnikov_hasSimpleZero_iff`,
  `harmonicMelnikov_infinitely_many_simpleZeros`.
- Section 3.10: `DecaysExponentially`, `integrable_pow_mul_of_decaysExponentially`,
  `hasDerivAt_melnikovPeriodicA`, `hasDerivAt_melnikovPeriodicB`,
  `contDiff_infty_melnikovPeriodicA`, `contDiff_infty_melnikovPeriodicB`.
- Section 5.4: `melnikovWindow`, `tendsto_melnikovWindow`, `abs_melnikovWindow_sub_le_exp`.
- Table 3 (`L = 22`, `G(x) = sin(qx)`, `ω = 1/2`): `table3_melnikov_witness`.
- Appendix A: `ode_melnikov_eq_variational_splitting`.

## Formalization Notes

- **Section 3.9 ($\omega \neq 0$ omitted from the simple-zero criterion)**: The paper asserts
  that $M(t_0) = A \cos(\omega t_0) + B \sin(\omega t_0)$ has simple zeros whenever
  $A^2 + B^2 \neq 0$. At $\omega = 0$, $M(t_0) = A$ is constant with $M'(t_0) = 0$ everywhere,
  so no simple zeros exist even when $A^2 + B^2 \neq 0$
  (`harmonicMelnikov_not_hasSimpleZero_of_omega_zero`). The sharp iff criterion requires
  $\omega \neq 0$ (`harmonicMelnikov_hasSimpleZero_iff`).
- **Section 5.3, Section 6, Appendix A.4, and Appendix B.5 (incompatible adjoint normalization
  $\langle \psi(t), \dot{u}_h(t) \rangle = 1$ along decaying homoclinic orbits)**: Because a
  solution $v(t) = \dot{u}_h(t)$ of the linearized equation along a homoclinic orbit satisfies
  $v(t) \to 0$ as $t \to \pm\infty$ while $\langle \psi(t), v(t) \rangle$ is constant in time,
  any bounded or decaying adjoint solution $\psi(t)$ necessarily satisfies
  $\langle \psi(t), v(t) \rangle = 0$ everywhere (`inner_adjoint_tangent_eq_zero_of_bounded`),
  contradicting $\langle \psi(t), \dot{u}_h(t) \rangle = 1$. The variational and Melnikov theorems
  here therefore omit that inconsistent normalization.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_13099

open Filter Function MeasureTheory Set Topology intervalIntegral
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Spectral Instability of Equilibrium Linearization -/

section SpectralInstability

/-- Real equilibrium spectral instability: if a bounded linear operator `L : H →L[ℝ] H` admits a
positive real eigenvalue `0 < μ` with nonzero eigenvector `v₀`, then `t ↦ Real.exp (μ * t) • v₀`
solves the linearized equation `v'(t) = L(v(t))` and its norm diverges to `+∞` as `t → +∞`. -/
theorem linearized_unstable_of_pos_eigenvalue
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : H →L[ℝ] H) {μ : ℝ} (hμ : 0 < μ) {v₀ : H} (hv₀ : v₀ ≠ 0)
    (heig : L v₀ = μ • v₀) :
    let v : ℝ → H := fun t ↦ Real.exp (μ * t) • v₀
    (∀ t : ℝ, HasDerivAt v (L (v t)) t) ∧ Tendsto (fun t : ℝ ↦ ‖v t‖) atTop atTop := by
  intro v
  refine ⟨fun t ↦ ?_, ?_⟩
  · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (Real.exp (μ * t) * μ) t := by
      simpa using ((hasDerivAt_id t).const_mul μ).exp
    refine (hexp.smul_const v₀).congr_deriv ?_
    rw [mul_smul, ← heig, ← map_smul]
  · rw [show (fun t : ℝ ↦ ‖v t‖) = fun t : ℝ ↦ Real.exp (μ * t) * ‖v₀‖ from funext fun t ↦ by
      simp only [v, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]]
    exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hμ)).atTop_mul_const
      (norm_pos_iff.mpr hv₀)

/-- Complex equilibrium spectral instability: if a bounded linear operator `L : H →L[ℂ] H` admits
an eigenvalue `μ : ℂ` with `0 < μ.re` and nonzero eigenvector `v₀`, then
`t ↦ Complex.exp (μ * (t : ℂ)) • v₀` solves the linearized equation `v'(t) = L(v(t))` and its
norm diverges to `+∞` as `t → +∞`. -/
theorem linearized_unstable_of_pos_eigenvalue_complex
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (L : H →L[ℂ] H) {μ : ℂ} (hμ : 0 < μ.re) {v₀ : H} (hv₀ : v₀ ≠ 0)
    (heig : L v₀ = μ • v₀) :
    let v : ℝ → H := fun t ↦ Complex.exp (μ * (t : ℂ)) • v₀
    (∀ t : ℝ, HasDerivAt v (L (v t)) t) ∧ Tendsto (fun t : ℝ ↦ ‖v t‖) atTop atTop := by
  intro v
  refine ⟨fun t ↦ ?_, ?_⟩
  · have ht : HasDerivAt (fun s : ℝ ↦ μ * (s : ℂ)) μ t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul μ
    refine (ht.cexp.smul_const v₀).congr_deriv ?_
    rw [mul_smul, ← heig, ← map_smul]
  · rw [show (fun t : ℝ ↦ ‖v t‖) = fun t : ℝ ↦ Real.exp (μ.re * t) * ‖v₀‖ from funext fun t ↦ by
      simp only [v, norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]]
    exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hμ)).atTop_mul_const
      (norm_pos_iff.mpr hv₀)

end SpectralInstability

/-! ### 2. Variational Melnikov Splitting Formula -/

section VariationalMelnikov

/-- The real Hilbert-space Melnikov functional at phase shift `t₀`:
`M(t₀) = ∫ t, ⟪ψ t, F (t + t₀)⟫_ℝ`. -/
def melnikovFunctional {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ F : ℝ → H) (t₀ : ℝ) : ℝ :=
  ∫ t : ℝ, ⟪ψ t, F (t + t₀)⟫_ℝ

theorem melnikovFunctional_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ F : ℝ → H) (t₀ : ℝ) :
    melnikovFunctional ψ F t₀ = ∫ t : ℝ, ⟪ψ t, F (t + t₀)⟫_ℝ :=
  rfl

@[simp, grind =]
theorem melnikovFunctional_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ F : ℝ → H) (t₀ : ℝ) :
    melnikovFunctional ψ F t₀ = ∫ t : ℝ, ⟪ψ t, F (t + t₀)⟫_ℝ :=
  rfl

private theorem variational_splitting_of_paired_ops
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ ψ' w_u w_s L_u L_s g : ℝ → H} {τ : ℝ}
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t)
    (hw_u : ∀ t ≤ τ, HasDerivAt w_u (L_u t + g t) t)
    (hw_s : ∀ t ≥ τ, HasDerivAt w_s (L_s t + g t) t)
    (hadj_u : ∀ t ≤ τ, ⟪ψ' t, w_u t⟫_ℝ = -⟪ψ t, L_u t⟫_ℝ)
    (hadj_s : ∀ t ≥ τ, ⟪ψ' t, w_s t⟫_ℝ = -⟪ψ t, L_s t⟫_ℝ)
    (hbot : Tendsto (fun t ↦ ⟪ψ t, w_u t⟫_ℝ) atBot (𝓝 0))
    (htop : Tendsto (fun t ↦ ⟪ψ t, w_s t⟫_ℝ) atTop (𝓝 0))
    (hint : Integrable (fun t ↦ ⟪ψ t, g t⟫_ℝ)) :
    ⟪ψ τ, w_u τ - w_s τ⟫_ℝ = ∫ t : ℝ, ⟪ψ t, g t⟫_ℝ := by
  have hd_u : ∀ t ∈ Iic τ, HasDerivAt (fun s ↦ ⟪ψ s, w_u s⟫_ℝ) ⟪ψ t, g t⟫_ℝ t := fun t ht ↦ by
    refine ((hψ t).inner ℝ (hw_u t ht)).congr_deriv ?_
    rw [inner_add_right, hadj_u t ht]; ring
  have hd_s : ∀ t ∈ Ici τ, HasDerivAt (fun s ↦ ⟪ψ s, w_s s⟫_ℝ) ⟪ψ t, g t⟫_ℝ t := fun t ht ↦ by
    refine ((hψ t).inner ℝ (hw_s t ht)).congr_deriv ?_
    rw [inner_add_right, hadj_s t ht]; ring
  have hIic : ∫ t in Iic τ, ⟪ψ t, g t⟫_ℝ = ⟪ψ τ, w_u τ⟫_ℝ := by
    simpa only [sub_zero] using integral_Iic_of_hasDerivAt_of_tendsto' hd_u hint.integrableOn hbot
  have hIoi : ∫ t in Ioi τ, ⟪ψ t, g t⟫_ℝ = -⟪ψ τ, w_s τ⟫_ℝ := by
    simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto' hd_s hint.integrableOn htop
  have hsplit : ∫ t : ℝ, ⟪ψ t, g t⟫_ℝ =
      (∫ t in Iic τ, ⟪ψ t, g t⟫_ℝ) + ∫ t in Ioi τ, ⟪ψ t, g t⟫_ℝ := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := τ),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn]
  rw [hsplit, hIic, hIoi, inner_sub_right]; ring

/-- **Hilbert-space variational Melnikov splitting formula**: if `ψ` solves the adjoint equation
`⟪ψ' t, v⟫ = -⟪ψ t, L t v⟫`, while `w_u` (on `t ≤ τ`) and `w_s` (on `t ≥ τ`) solve the forced
linearized equation `w' = L t w + F (t + t₀)` with decaying pairings at `∓∞`, then the projected
splitting `⟪ψ τ, w_u τ - w_s τ⟫_ℝ` equals `melnikovFunctional ψ F t₀`. -/
theorem melnikovFunctional_eq_variational_splitting
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : ℝ → (H → H)) (ψ ψ' w_u w_s F : ℝ → H) (τ t₀ : ℝ)
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t)
    (hadj : ∀ t v, ⟪ψ' t, v⟫_ℝ = -⟪ψ t, L t v⟫_ℝ)
    (hw_u : ∀ t ≤ τ, HasDerivAt w_u (L t (w_u t) + F (t + t₀)) t)
    (hw_s : ∀ t ≥ τ, HasDerivAt w_s (L t (w_s t) + F (t + t₀)) t)
    (hbot : Tendsto (fun t ↦ ⟪ψ t, w_u t⟫_ℝ) atBot (𝓝 0))
    (htop : Tendsto (fun t ↦ ⟪ψ t, w_s t⟫_ℝ) atTop (𝓝 0))
    (hint : Integrable (fun t ↦ ⟪ψ t, F (t + t₀)⟫_ℝ)) :
    ⟪ψ τ, w_u τ - w_s τ⟫_ℝ = melnikovFunctional ψ F t₀ :=
  variational_splitting_of_paired_ops hψ hw_u hw_s
    (fun t _ ↦ hadj t (w_u t)) (fun t _ ↦ hadj t (w_s t)) hbot htop hint

/-- **First-order perturbed manifold splitting**: if perturbed unstable and stable manifold curves
`u_u, u_s` coincide at `ε = 0` (`u_u 0 τ = u_s 0 τ`) and have `ε`-derivatives `w_u τ, w_s τ`
satisfying the variational hypotheses, then `ε ↦ ⟪ψ τ, u_u ε τ - u_s ε τ⟫_ℝ` has derivative
`melnikovFunctional ψ F t₀` at `ε = 0`; in particular, `melnikovFunctional ψ F t₀ ≠ 0` implies
manifold splitting `u_u ε τ ≠ u_s ε τ` for all sufficiently small nonzero `ε`. -/
theorem hasDerivAt_perturbed_manifold_splitting
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : ℝ → (H → H)) (ψ ψ' w_u w_s F : ℝ → H) (u_u u_s : ℝ → ℝ → H) (τ t₀ : ℝ)
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t)
    (hadj : ∀ t v, ⟪ψ' t, v⟫_ℝ = -⟪ψ t, L t v⟫_ℝ)
    (hw_u : ∀ t ≤ τ, HasDerivAt w_u (L t (w_u t) + F (t + t₀)) t)
    (hw_s : ∀ t ≥ τ, HasDerivAt w_s (L t (w_s t) + F (t + t₀)) t)
    (hbot : Tendsto (fun t ↦ ⟪ψ t, w_u t⟫_ℝ) atBot (𝓝 0))
    (htop : Tendsto (fun t ↦ ⟪ψ t, w_s t⟫_ℝ) atTop (𝓝 0))
    (hint : Integrable (fun t ↦ ⟪ψ t, F (t + t₀)⟫_ℝ))
    (hu_u : HasDerivAt (fun ε ↦ u_u ε τ) (w_u τ) 0)
    (hu_s : HasDerivAt (fun ε ↦ u_s ε τ) (w_s τ) 0)
    (h0 : u_u 0 τ = u_s 0 τ) :
    HasDerivAt (fun ε ↦ ⟪ψ τ, u_u ε τ - u_s ε τ⟫_ℝ) (melnikovFunctional ψ F t₀) 0 ∧
      (melnikovFunctional ψ F t₀ ≠ 0 →
        ∃ δ > 0, ∀ ε, 0 < |ε| → |ε| < δ → u_u ε τ ≠ u_s ε τ) := by
  have hsplit := melnikovFunctional_eq_variational_splitting L ψ ψ' w_u w_s F τ t₀
    hψ hadj hw_u hw_s hbot htop hint
  have hd : HasDerivAt (fun ε ↦ ⟪ψ τ, u_u ε τ - u_s ε τ⟫_ℝ) (melnikovFunctional ψ F t₀) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) (ψ τ)).inner ℝ (hu_u.sub hu_s)).congr_deriv ?_
    rw [inner_zero_left, add_zero, hsplit]
  refine ⟨hd, fun hne ↦ ?_⟩
  let g : ℝ → ℝ := fun ε ↦ ⟪ψ τ, u_u ε τ - u_s ε τ⟫_ℝ
  have hlim : Tendsto (fun ε : ℝ ↦ ε⁻¹ * g ε) (𝓝[≠] 0) (𝓝 (melnikovFunctional ψ F t₀)) := by
    refine hd.tendsto_slope_zero.congr (fun ε ↦ ?_)
    simp only [g, h0, sub_self, inner_zero_right, zero_add, sub_zero, smul_eq_mul]
  have hev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ε⁻¹ * g ε ≠ 0 := hlim.eventually_ne hne
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hmem⟩ := hev
  refine ⟨δ, hδ, fun ε hε_pos hε_lt heq ↦ ?_⟩
  apply hmem (by simpa [Metric.mem_ball, Real.dist_eq] using hε_lt) (abs_pos.mp hε_pos)
  simp [g, heq]

/-- **Kuramoto--Sivashinsky PDE variational Melnikov splitting formula**: for `L²_per([0, L])`
curves `w_u, w_s, ψ` represented by `C⁴` `L`-periodic spatial functions solving the forced
linearized KS equation (on `t ≤ τ` and `t ≥ τ` respectively) and the adjoint KS equation, the
projected splitting equals the space-time Melnikov integral
`∫ t : ℝ, ∫ x in (0 : ℝ)..L, ψ_fn t x * F_fn (t + t₀) x`. -/
theorem ks_melnikov_eq_variational_splitting (L : ℝ) [Fact (0 < L)]
    {u_h w_u_fn w_s_fn ψ_fn F_fn : ℝ → ℝ → ℝ} {τ t₀ : ℝ}
    (hu_reg : ∀ t, ContDiff ℝ 1 (u_h t)) (hu_per : ∀ t, Periodic (u_h t) L)
    (hwu_reg : ∀ t ≤ τ, ContDiff ℝ 4 (w_u_fn t))
    (hwu_per : ∀ t ≤ τ, Periodic (w_u_fn t) L)
    (hws_reg : ∀ t ≥ τ, ContDiff ℝ 4 (w_s_fn t))
    (hws_per : ∀ t ≥ τ, Periodic (w_s_fn t) L)
    (hψ_reg : ∀ t, ContDiff ℝ 4 (ψ_fn t)) (hψ_per : ∀ t, Periodic (ψ_fn t) L)
    (hF_cont : ∀ t, Continuous (F_fn t)) (hF_per : ∀ t, Periodic (F_fn t) L)
    (w_u w_s ψ : ℝ → KSHilbert L)
    (hwu_eq : ∀ t (ht : t ≤ τ),
      w_u t = toKSHilbert L (w_u_fn t) (hwu_reg t ht).continuous (hwu_per t ht))
    (hws_eq : ∀ t (ht : t ≥ τ),
      w_s t = toKSHilbert L (w_s_fn t) (hws_reg t ht).continuous (hws_per t ht))
    (hψ_eq : ∀ t, ψ t = toKSHilbert L (ψ_fn t) (hψ_reg t).continuous (hψ_per t))
    (hw_u : ∀ t (ht : t ≤ τ), HasDerivAt w_u
      (toKSHilbert L (ksLin (u_h t) (w_u_fn t))
        (continuous_ksLin (hu_reg t) (hwu_reg t ht))
        (ksLin_periodic (hu_per t) (hwu_per t ht)) +
       toKSHilbert L (F_fn (t + t₀)) (hF_cont (t + t₀)) (hF_per (t + t₀))) t)
    (hw_s : ∀ t (ht : t ≥ τ), HasDerivAt w_s
      (toKSHilbert L (ksLin (u_h t) (w_s_fn t))
        (continuous_ksLin (hu_reg t) (hws_reg t ht))
        (ksLin_periodic (hu_per t) (hws_per t ht)) +
       toKSHilbert L (F_fn (t + t₀)) (hF_cont (t + t₀)) (hF_per (t + t₀))) t)
    (hψ : ∀ t, HasDerivAt ψ
      (-toKSHilbert L (ksAdjoint (u_h t) (ψ_fn t))
        (continuous_ksAdjoint (hu_reg t).continuous (hψ_reg t))
        (ksAdjoint_periodic (hu_per t) (hψ_per t))) t)
    (hbot : Tendsto (fun t ↦ ⟪ψ t, w_u t⟫_ℝ) atBot (𝓝 0))
    (htop : Tendsto (fun t ↦ ⟪ψ t, w_s t⟫_ℝ) atTop (𝓝 0))
    (hint : Integrable (fun t ↦ ∫ x in (0 : ℝ)..L, ψ_fn t x * F_fn (t + t₀) x)) :
    ⟪ψ τ, w_u τ - w_s τ⟫_ℝ =
      ∫ t : ℝ, ∫ x in (0 : ℝ)..L, ψ_fn t x * F_fn (t + t₀) x := by
  let ψ' : ℝ → KSHilbert L := fun t ↦
    -toKSHilbert L (ksAdjoint (u_h t) (ψ_fn t))
      (continuous_ksAdjoint (hu_reg t).continuous (hψ_reg t))
      (ksAdjoint_periodic (hu_per t) (hψ_per t))
  let L_u : ℝ → KSHilbert L := fun t ↦
    if ht : t ≤ τ then
      toKSHilbert L (ksLin (u_h t) (w_u_fn t))
        (continuous_ksLin (hu_reg t) (hwu_reg t ht))
        (ksLin_periodic (hu_per t) (hwu_per t ht))
    else 0
  let L_s : ℝ → KSHilbert L := fun t ↦
    if ht : t ≥ τ then
      toKSHilbert L (ksLin (u_h t) (w_s_fn t))
        (continuous_ksLin (hu_reg t) (hws_reg t ht))
        (ksLin_periodic (hu_per t) (hws_per t ht))
    else 0
  let F_ks : ℝ → KSHilbert L := fun t ↦
    toKSHilbert L (F_fn (t + t₀)) (hF_cont (t + t₀)) (hF_per (t + t₀))
  have hadj_u : ∀ t ≤ τ, ⟪ψ' t, w_u t⟫_ℝ = -⟪ψ t, L_u t⟫_ℝ := by
    intro t ht
    simp only [ψ', L_u, ht, ↓reduceDIte, inner_neg_left, hwu_eq t ht, hψ_eq t]
    rw [inner_toKSHilbert_ksLin_eq_ksAdjoint L (hu_reg t) (hu_per t)
      (hwu_reg t ht) (hwu_per t ht) (hψ_reg t) (hψ_per t)]
  have hadj_s : ∀ t ≥ τ, ⟪ψ' t, w_s t⟫_ℝ = -⟪ψ t, L_s t⟫_ℝ := by
    intro t ht
    simp only [ψ', L_s, ht, ↓reduceDIte, inner_neg_left, hws_eq t ht, hψ_eq t]
    rw [inner_toKSHilbert_ksLin_eq_ksAdjoint L (hu_reg t) (hu_per t)
      (hws_reg t ht) (hws_per t ht) (hψ_reg t) (hψ_per t)]
  have hinner_eq : (fun t ↦ ⟪ψ t, F_ks t⟫_ℝ) =
      fun t ↦ ∫ x in (0 : ℝ)..L, ψ_fn t x * F_fn (t + t₀) x := by
    ext t
    rw [hψ_eq t]
    exact inner_toKSHilbert_eq_integral L (hψ_reg t).continuous (hψ_per t)
      (hF_cont (t + t₀)) (hF_per (t + t₀))
  have hint' : Integrable (fun t ↦ ⟪ψ t, F_ks t⟫_ℝ) := by simpa only [hinner_eq] using hint
  rw [variational_splitting_of_paired_ops hψ
    (fun t ht ↦ by simpa only [L_u, F_ks, ht, ↓reduceDIte] using hw_u t ht)
    (fun t ht ↦ by simpa only [L_s, F_ks, ht, ↓reduceDIte] using hw_s t ht)
    hadj_u hadj_s hbot htop hint', hinner_eq]

/-- **Finite-dimensional ODE Melnikov formula**: on `EuclideanSpace ℝ (Fin n)`, if `ψ` solves the
adjoint variational equation `ψ'(t) = -(Df(x_h(t)))† ψ(t)` while `w_u` (on `t ≤ τ`) and `w_s`
(on `t ≥ τ`) solve `w'(t) = Df(x_h(t)) w(t) + g(x_h(t), t + t₀)` with decaying boundary pairings,
then `⟪ψ τ, w_u τ - w_s τ⟫_ℝ = ∫ t : ℝ, ⟪ψ t, g (x_h t) (t + t₀)⟫_ℝ`. -/
theorem ode_melnikov_eq_variational_splitting {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x_h w_u w_s ψ : ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (τ t₀ : ℝ)
    (hψ : ∀ t, HasDerivAt ψ (-(fderiv ℝ f (x_h t)).adjoint (ψ t)) t)
    (hw_u : ∀ t ≤ τ,
      HasDerivAt w_u (fderiv ℝ f (x_h t) (w_u t) + g (x_h t) (t + t₀)) t)
    (hw_s : ∀ t ≥ τ,
      HasDerivAt w_s (fderiv ℝ f (x_h t) (w_s t) + g (x_h t) (t + t₀)) t)
    (hbot : Tendsto (fun t ↦ ⟪ψ t, w_u t⟫_ℝ) atBot (𝓝 0))
    (htop : Tendsto (fun t ↦ ⟪ψ t, w_s t⟫_ℝ) atTop (𝓝 0))
    (hint : Integrable (fun t ↦ ⟪ψ t, g (x_h t) (t + t₀)⟫_ℝ)) :
    ⟪ψ τ, w_u τ - w_s τ⟫_ℝ = ∫ t : ℝ, ⟪ψ t, g (x_h t) (t + t₀)⟫_ℝ := by
  refine variational_splitting_of_paired_ops hψ hw_u hw_s (fun t _ ↦ ?_) (fun t _ ↦ ?_)
    hbot htop hint <;>
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]

/-- **Incompatibility of unit normalization with homoclinic decay**: if `⟪ψ t, v t⟫_ℝ` is constant
in time, `ψ` is bounded, and `v t → 0` as `t → +∞`, then `⟪ψ t, v t⟫_ℝ = 0` everywhere (and
hence cannot equal `1`). -/
theorem inner_adjoint_tangent_eq_zero_of_bounded
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ v : ℝ → H} (hconst : ∀ t, ⟪ψ t, v t⟫_ℝ = ⟪ψ 0, v 0⟫_ℝ)
    {C : ℝ} (hC : ∀ t, ‖ψ t‖ ≤ C) (hv : Tendsto v atTop (𝓝 0)) (t : ℝ) :
    ⟪ψ t, v t⟫_ℝ = 0 := by
  have hnorm_tendsto : Tendsto (fun s ↦ ‖⟪ψ s, v s⟫_ℝ‖) atTop (𝓝 0) := by
    have hle : ∀ s, ‖⟪ψ s, v s⟫_ℝ‖ ≤ C * ‖v s‖ := fun s ↦
      (abs_real_inner_le_norm (ψ s) (v s)).trans
        (mul_le_mul_of_nonneg_right (hC s) (norm_nonneg _))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle
      (by simpa only [norm_zero, mul_zero] using hv.norm.const_mul C)
  have h0 : ⟪ψ 0, v 0⟫_ℝ = 0 := by
    have hconst_norm : Tendsto (fun _ : ℝ ↦ ‖⟪ψ 0, v 0⟫_ℝ‖) atTop (𝓝 0) := by
      simpa only [hconst] using hnorm_tendsto
    exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst_norm)
  rw [hconst t, h0]

end VariationalMelnikov

/-! ### 3. Transverse Intersection Persistence -/

section TransversePersistence

/-- A scalar function `M : ℝ → ℝ` has a **simple zero** at `t₀` when `M t₀ = 0` and
`deriv M t₀ ≠ 0`. -/
def HasSimpleZero (M : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  M t₀ = 0 ∧ deriv M t₀ ≠ 0

theorem hasSimpleZero_def (M : ℝ → ℝ) (t₀ : ℝ) :
    HasSimpleZero M t₀ = (M t₀ = 0 ∧ deriv M t₀ ≠ 0) :=
  rfl

@[simp, grind =]
theorem hasSimpleZero_iff (M : ℝ → ℝ) (t₀ : ℝ) :
    HasSimpleZero M t₀ ↔ M t₀ = 0 ∧ deriv M t₀ ≠ 0 :=
  Iff.rfl

/-- Exact integral remainder factorization on `[0, 1]`: if `f : ℝ → ℝ` is differentiable on
`uIcc 0 ε` with derivative `f'` continuous on `uIcc 0 ε`, then
`f ε - f 0 = ε * ∫ θ in (0 : ℝ)..1, f' (θ * ε)`. -/
theorem sub_eq_mul_integral_deriv_unitInterval {f f' : ℝ → ℝ} {ε : ℝ}
    (hf : ∀ s ∈ uIcc 0 ε, HasDerivAt f (f' s) s) (hf' : ContinuousOn f' (uIcc 0 ε)) :
    f ε - f 0 = ε * ∫ θ in (0 : ℝ)..1, f' (θ * ε) := by
  have hmem : ∀ θ ∈ Icc (0 : ℝ) 1, θ * ε ∈ uIcc 0 ε := by
    intro θ hθ
    rcases le_total 0 ε with hε | hε
    · rw [uIcc_of_le hε]
      exact ⟨mul_nonneg hθ.1 hε, by nlinarith [hθ.2]⟩
    · rw [uIcc_of_ge hε]
      exact ⟨by nlinarith [hθ.2], mul_nonpos_of_nonneg_of_nonpos hθ.1 hε⟩
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ f (s * ε)) (ε * f' (θ * ε)) θ := by
    intro θ hθ
    rw [uIcc_of_le zero_le_one] at hθ
    have hmul : HasDerivAt (fun s : ℝ ↦ s * ε) ε θ := by
      simpa using (hasDerivAt_id θ).mul_const ε
    simpa [Function.comp_def, mul_comm] using (hf (θ * ε) (hmem θ hθ)).comp θ hmul
  have hcont : ContinuousOn (fun θ : ℝ ↦ ε * f' (θ * ε)) (uIcc 0 1) := by
    refine continuousOn_const.mul (hf'.comp (continuous_id.mul continuous_const).continuousOn ?_)
    intro θ hθ
    rw [uIcc_of_le zero_le_one] at hθ
    exact hmem θ hθ
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have h01 : f (1 * ε) - f (0 * ε) = f ε - f 0 := by simp
  rw [h01, intervalIntegral.integral_const_mul] at hint
  exact hint.symm

private lemma ball_prod_of_eventually {P : ℝ × ℝ → Prop} {x₀ y₀ : ℝ}
    (hP : ∀ᶠ p in 𝓝 (x₀, y₀), P p) :
    ∃ r > 0, ∀ p ∈ Metric.ball x₀ r ×ˢ Metric.ball y₀ r, P p := by
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hP
  obtain ⟨A, hA, B, hB, hAB⟩ := hP
  obtain ⟨rA, hrA, hArA⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨rB, hrB, hBrB⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨min rA rB, lt_min hrA hrB, fun p hp ↦ ?_⟩
  exact hAB (hArA (Metric.ball_subset_ball (min_le_left _ _) hp.1))
    (hBrB (Metric.ball_subset_ball (min_le_right _ _) hp.2))

private lemma exists_perturbed_zero_of_pos_deriv {d : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (hd : ContDiffAt ℝ 2 (Function.uncurry d) (0, t₀))
    (hd0 : ∀ t, d 0 t = 0)
    (hM0 : deriv (fun ε ↦ d ε t₀) 0 = 0)
    (hM_pos : 0 < deriv (fun t ↦ deriv (fun ε ↦ d ε t) 0) t₀) :
    ∀ η > 0, ∃ δ > 0, ∀ ε, 0 < |ε| → |ε| < δ →
      ∃ t ∈ Ioo (t₀ - η) (t₀ + η), d ε t = 0 ∧ deriv (d ε) t ≠ 0 := by
  let F : ℝ × ℝ → ℝ := Function.uncurry d
  let d₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F p (1, 0)
  let d₁₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ d₁ p (0, 1)
  obtain ⟨r₁, hr₁, hbox₁⟩ := ball_prod_of_eventually ((contDiffWithinAt_univ.mp hd).eventually
    (by simp))
  have hd₁_at : ∀ p ∈ Metric.ball (0 : ℝ) r₁ ×ˢ Metric.ball t₀ r₁, ContDiffAt ℝ 1 d₁ p :=
    fun p hp ↦ ((hbox₁ p hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hd_eps : ∀ p ∈ Metric.ball (0 : ℝ) r₁ ×ˢ Metric.ball t₀ r₁,
      HasDerivAt (fun s ↦ d s p.2) (d₁ p) p.1 := fun p hp ↦ by
    have hf : DifferentiableAt ℝ F p := (hbox₁ p hp).differentiableAt (by norm_num)
    exact hf.hasFDerivAt.comp_hasDerivAt p.1
      (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))
  have hd₁_t : ∀ p ∈ Metric.ball (0 : ℝ) r₁ ×ˢ Metric.ball t₀ r₁,
      HasDerivAt (fun t ↦ d₁ (p.1, t)) (d₁₂ p) p.2 := fun p hp ↦ by
    have hf : DifferentiableAt ℝ d₁ p := (hd₁_at p hp).differentiableAt (by norm_num)
    exact hf.hasFDerivAt.comp_hasDerivAt p.2
      (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
  let M : ℝ → ℝ := fun t ↦ deriv (fun ε ↦ d ε t) 0
  have hM_eq : ∀ t ∈ Metric.ball t₀ r₁, M t = d₁ (0, t) := fun t ht ↦
    (hd_eps (0, t) ⟨Metric.mem_ball_self hr₁, ht⟩).deriv
  have hM_deriv : deriv M t₀ = d₁₂ (0, t₀) := by
    have hMeq : M =ᶠ[𝓝 t₀] fun t ↦ d₁ (0, t) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hr₁) hM_eq
    rw [hMeq.deriv_eq, (hd₁_t (0, t₀) ⟨Metric.mem_ball_self hr₁, Metric.mem_ball_self hr₁⟩).deriv]
  let a : ℝ := d₁₂ (0, t₀)
  have ha_pos : 0 < a := by simpa only [a, ← hM_deriv] using hM_pos
  have hd₁₂_cont : ContinuousAt d₁₂ (0, t₀) :=
    (((hd₁_at (0, t₀) ⟨Metric.mem_ball_self hr₁, Metric.mem_ball_self hr₁⟩).fderiv_right
      (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
  obtain ⟨r₂, hr₂, hbox₂⟩ := ball_prod_of_eventually
    (hd₁₂_cont.tendsto.eventually (Metric.ball_mem_nhds a (half_pos ha_pos)))
  let r₀ : ℝ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  have hbox₀ : ∀ p ∈ Metric.ball (0 : ℝ) r₀ ×ˢ Metric.ball t₀ r₀, a / 2 < d₁₂ p := fun p hp ↦ by
    have hdiff := hbox₂ p ⟨Metric.ball_subset_ball (min_le_right _ _) hp.1,
      Metric.ball_subset_ball (min_le_right _ _) hp.2⟩
    rw [Real.dist_eq] at hdiff; linarith [(abs_lt.mp hdiff).1]
  have hbox₀_sub : ∀ {p : ℝ × ℝ}, p ∈ Metric.ball (0 : ℝ) r₀ ×ˢ Metric.ball t₀ r₀ →
      p ∈ Metric.ball (0 : ℝ) r₁ ×ˢ Metric.ball t₀ r₁ := fun hp ↦
    ⟨Metric.ball_subset_ball (min_le_left _ _) hp.1, Metric.ball_subset_ball (min_le_left _ _) hp.2⟩
  have hθ_mem : ∀ (ε θ : ℝ), |ε| < r₀ → θ ∈ Icc (0 : ℝ) 1 → θ * ε ∈ Metric.ball (0 : ℝ) r₀ :=
    fun ε θ hε hθ ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans_lt hε
  let G : ℝ → ℝ → ℝ := fun ε t ↦ ∫ θ in (0 : ℝ)..1, d₁ (θ * ε, t)
  have hd_eq : ∀ {ε t : ℝ}, |ε| < r₀ → t ∈ Metric.ball t₀ r₀ → d ε t = ε * G ε t := by
    intro ε t hε ht
    have hseg : ∀ s ∈ uIcc 0 ε, s ∈ Metric.ball (0 : ℝ) r₁ := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      rcases le_total 0 ε with hle | hle
      · rw [uIcc_of_le hle] at hs
        exact (by rw [abs_of_nonneg hs.1, abs_of_nonneg hle]; exact hs.2 : |s| ≤ |ε|).trans_lt
          (hε.trans_le (min_le_left _ _))
      · rw [uIcc_of_ge hle] at hs
        exact (by rw [abs_of_nonpos hs.2, abs_of_nonpos hle]; linarith [hs.1] :
          |s| ≤ |ε|).trans_lt (hε.trans_le (min_le_left _ _))
    have hrem := sub_eq_mul_integral_deriv_unitInterval
      (f := fun s ↦ d s t) (f' := fun s ↦ d₁ (s, t))
      (fun s hs ↦ hd_eps (s, t) ⟨hseg s hs, Metric.ball_subset_ball (min_le_left _ _) ht⟩)
      (fun s hs ↦ (((hd₁_at (s, t) ⟨hseg s hs, Metric.ball_subset_ball (min_le_left _ _)
        ht⟩).continuousAt.comp (f := fun s' ↦ (s', t))
          (continuousAt_id.prodMk continuousAt_const))).continuousWithinAt)
    rwa [hd0 t, sub_zero] at hrem
  have hG_deriv : ∀ {ε t : ℝ}, |ε| < r₀ → t ∈ Metric.ball t₀ r₀ →
      HasDerivAt (G ε) (∫ θ in (0 : ℝ)..1, d₁₂ (θ * ε, t)) t := by
    intro ε t hε ht
    have hcd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ d₁ (q.2 * ε, q.1))
        (Metric.ball t₀ r₀ ×ˢ uIcc (0 : ℝ) 1) := fun q hq ↦ by
      have hq₂ : q.2 ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hq.2
      exact ((hd₁_at (q.2 * ε, q.1) (hbox₀_sub ⟨hθ_mem ε q.2 hε hq₂, hq.1⟩)).comp q
        ((contDiffAt_snd.mul contDiffAt_const).prodMk contDiffAt_fst)).contDiffWithinAt
    have hfderiv := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (f := fun t' θ ↦ d₁ (θ * ε, t')) (Metric.isOpen_ball.mem_nhds ht) hcd).hasDerivAt
    refine hfderiv.congr_deriv ?_
    have hcongr : ∫ θ in (0 : ℝ)..1, fderiv ℝ (fun t' ↦ d₁ (θ * ε, t')) t =
        (∫ θ in (0 : ℝ)..1, d₁₂ (θ * ε, t)) • (1 : ℝ →L[ℝ] ℝ) := by
      calc ∫ θ in (0 : ℝ)..1, fderiv ℝ (fun t' ↦ d₁ (θ * ε, t')) t
          = ∫ θ in (0 : ℝ)..1, d₁₂ (θ * ε, t) • (1 : ℝ →L[ℝ] ℝ) := by
            refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
            rw [uIcc_of_le zero_le_one] at hθ
            have hp : (θ * ε, t) ∈ Metric.ball (0 : ℝ) r₁ ×ˢ Metric.ball t₀ r₁ :=
              hbox₀_sub ⟨hθ_mem ε θ hε hθ, ht⟩
            ext
            simp [(hd₁_t (θ * ε, t) hp).hasFDerivAt.fderiv]
        _ = (∫ θ in (0 : ℝ)..1, d₁₂ (θ * ε, t)) • (1 : ℝ →L[ℝ] ℝ) := by
            simp only [intervalIntegral.integral_of_le zero_le_one, _root_.integral_smul_const]
    rw [hcongr]
    simp
  have hG_deriv_pos : ∀ {ε t : ℝ}, |ε| < r₀ → t ∈ Metric.ball t₀ r₀ →
      a / 2 ≤ ∫ θ in (0 : ℝ)..1, d₁₂ (θ * ε, t) := by
    intro ε t hε ht
    have hcont : ContinuousOn (fun θ ↦ d₁₂ (θ * ε, t)) (uIcc 0 1) := fun θ hθ ↦ by
      rw [uIcc_of_le zero_le_one] at hθ
      have hp : (θ * ε, t) ∈ Metric.ball (0 : ℝ) r₁ ×ˢ Metric.ball t₀ r₁ :=
        hbox₀_sub ⟨hθ_mem ε θ hε hθ, ht⟩
      have hc : ContinuousAt d₁₂ (θ * ε, t) :=
        (((hd₁_at (θ * ε, t) hp).fderiv_right (m := 0) (by norm_num)).clm_apply
          contDiffAt_const).continuousAt
      exact (hc.comp (f := fun θ' ↦ (θ' * ε, t))
        ((continuousAt_id.mul continuousAt_const).prodMk continuousAt_const)).continuousWithinAt
    have hconst : ∫ _ in (0 : ℝ)..1, (a / 2) = a / 2 := by simp
    rw [← hconst]
    exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      hcont.intervalIntegrable fun θ hθ ↦ (hbox₀ (θ * ε, t) ⟨hθ_mem ε θ hε hθ, ht⟩).le
  intro η hη
  let η' : ℝ := min (η / 2) (r₀ / 2)
  have hη' : 0 < η' := lt_min (half_pos hη) (half_pos hr₀)
  let t₁ : ℝ := t₀ - η'
  let t₂ : ℝ := t₀ + η'
  have hIcc_ball : ∀ t ∈ Icc t₁ t₂, t ∈ Metric.ball t₀ r₀ := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : η' ≤ r₀ / 2 := min_le_right _ _
    constructor <;> linarith [ht.1, ht.2]
  have ht₁_ball : t₁ ∈ Metric.ball t₀ r₀ := hIcc_ball t₁ ⟨le_rfl, by linarith⟩
  have ht₂_ball : t₂ ∈ Metric.ball t₀ r₀ := hIcc_ball t₂ ⟨by linarith, le_rfl⟩
  have hM_G0 : ∀ t ∈ Metric.ball t₀ r₀, M t = G 0 t := fun t ht ↦ by
    simp only [G, mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    exact hM_eq t (Metric.ball_subset_ball (min_le_left _ _) ht)
  have hG_cont_eps : ∀ t ∈ Metric.ball t₀ r₀, ContinuousAt (fun ε ↦ G ε t) 0 := fun t ht ↦ by
    have hcd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ d₁ (q.2 * q.1, t))
        (Metric.ball (0 : ℝ) r₀ ×ˢ uIcc (0 : ℝ) 1) := fun q hq ↦ by
      have hq₂ : q.2 ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hq.2
      have hq₁ : |q.1| < r₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hq.1
      have hp : (q.2 * q.1, t) ∈ Metric.ball (0 : ℝ) r₁ ×ˢ Metric.ball t₀ r₁ :=
        hbox₀_sub ⟨hθ_mem q.1 q.2 hq₁ hq₂, ht⟩
      exact ((hd₁_at (q.2 * q.1, t) hp).comp q
        ((contDiffAt_snd.mul contDiffAt_fst).prodMk contDiffAt_const)).contDiffWithinAt
    exact ((hcd.parametric_intervalIntegral Metric.isOpen_ball).continuousOn 0
      (Metric.mem_ball_self hr₀)).continuousAt (Metric.ball_mem_nhds 0 hr₀)
  have hderiv_M : ∀ t ∈ Metric.ball t₀ r₀, HasDerivAt M (∫ _ in (0 : ℝ)..1, d₁₂ (0, t)) t :=
    fun t ht ↦ ((hG_deriv (ε := 0) (by simpa using hr₀) ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun s hs ↦
        hM_G0 s hs)).congr_deriv (by simp)
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope M (fun t ↦ ∫ _ in (0 : ℝ)..1, d₁₂ (0, t))
    (by linarith [hη'] : t₁ < t₀)
    (fun t ht ↦
      (hderiv_M t (hIcc_ball t ⟨ht.1, ht.2.trans (by linarith)⟩)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv_M t (hIcc_ball t ⟨ht.1.le, ht.2.le.trans (by linarith)⟩))
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope M (fun t ↦ ∫ _ in (0 : ℝ)..1, d₁₂ (0, t))
    (by linarith [hη'] : t₀ < t₂)
    (fun t ht ↦ (hderiv_M t (hIcc_ball t ⟨(by linarith : t₁ ≤ t₀).trans ht.1,
      ht.2⟩)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv_M t (hIcc_ball t ⟨(by linarith : t₁ ≤ t₀).trans ht.1.le, ht.2.le⟩))
  have hs1 := hG_deriv_pos (ε := 0) (by simpa using hr₀)
    (hIcc_ball c₁ ⟨hc₁.1.le, hc₁.2.le.trans (by linarith [hη'])⟩)
  have hs2 := hG_deriv_pos (ε := 0) (by simpa using hr₀)
    (hIcc_ball c₂ ⟨(by linarith [hη'] : t₁ ≤ t₀).trans hc₂.1.le, hc₂.2.le⟩)
  simp only [mul_zero] at hs1 hs2
  have hMt₀ : M t₀ = 0 := hM0
  rw [hMt₀, zero_sub, show t₀ - t₁ = η' by ring] at hslope₁
  rw [hMt₀, sub_zero, show t₂ - t₀ = η' by ring] at hslope₂
  have hMt₁ : M t₁ < 0 := by
    have hd1 : 0 < (-M t₁) / η' := hslope₁ ▸ (half_pos ha_pos).trans_le hs1
    linarith [(div_pos_iff_of_pos_right hη').mp hd1]
  have hMt₂ : 0 < M t₂ := by
    have hd2 : 0 < M t₂ / η' := hslope₂ ▸ (half_pos ha_pos).trans_le hs2
    exact (div_pos_iff_of_pos_right hη').mp hd2
  have ht1 : ∀ᶠ ε in 𝓝 (0 : ℝ), G ε t₁ < 0 := (hG_cont_eps t₁ ht₁_ball).tendsto.eventually
    (gt_mem_nhds (by simpa only [← hM_G0 t₁ ht₁_ball] using hMt₁))
  have ht2 : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < G ε t₂ := (hG_cont_eps t₂ ht₂_ball).tendsto.eventually
    (lt_mem_nhds (by simpa only [← hM_G0 t₂ ht₂_ball] using hMt₂))
  obtain ⟨δ₀, hδ₀, hmem₀⟩ := Metric.eventually_nhds_iff.mp (ht1.and ht2)
  refine ⟨min r₀ δ₀, lt_min hr₀ hδ₀, fun ε hε_pos hε_lt ↦ ?_⟩
  have hε_r₀ : |ε| < r₀ := hε_lt.trans_le (min_le_left _ _)
  have hsigns := hmem₀ (y := ε) (by
    rw [Real.dist_eq, sub_zero]; exact hε_lt.trans_le (min_le_right _ _))
  obtain ⟨t, ht_Icc, hGt⟩ := intermediate_value_Icc (by linarith [hη'] : t₁ ≤ t₂)
    (fun t ht ↦ (hG_deriv hε_r₀ (hIcc_ball t ht)).continuousAt.continuousWithinAt)
    ⟨hsigns.1.le, hsigns.2.le⟩
  have ht_ball : t ∈ Metric.ball t₀ r₀ := hIcc_ball t ht_Icc
  have hdeq : d ε =ᶠ[𝓝 t] fun s ↦ ε * G ε s :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht_ball) fun s hs ↦ hd_eq hε_r₀ hs
  have hderiv_d := ((hG_deriv hε_r₀ ht_ball).const_mul ε).congr_of_eventuallyEq hdeq
  refine ⟨t, ⟨by linarith [ht_Icc.1, min_le_left (η / 2) (r₀ / 2)],
    by linarith [ht_Icc.2, min_le_left (η / 2) (r₀ / 2)]⟩,
    by rw [hd_eq hε_r₀ ht_ball, hGt, mul_zero], ?_⟩
  rw [hderiv_d.deriv]
  exact mul_ne_zero (abs_pos.mp hε_pos)
    ((half_pos ha_pos).trans_le (hG_deriv_pos hε_r₀ ht_ball)).ne'

/-- **Transverse intersection persistence**: if `d : ℝ → ℝ → ℝ` is `C²` near `(0, t₀)`, vanishes
identically at `ε = 0`, and `M t := deriv (fun ε ↦ d ε t) 0` has a simple zero at `t₀`, then for
every sufficiently small `η > 0` (and in fact every `η > 0`) there exists `δ > 0` such that for all
`ε` with `0 < |ε| < δ`, `d ε` has a simple zero `t ∈ Ioo (t₀ - η) (t₀ + η)`. -/
theorem exists_perturbed_zero_of_simpleZero {d : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (hd : ContDiffAt ℝ 2 (Function.uncurry d) (0, t₀))
    (hd0 : ∀ t, d 0 t = 0)
    (hsimple : HasSimpleZero (fun t ↦ deriv (fun ε ↦ d ε t) 0) t₀) :
    ∀ η > 0, ∃ δ > 0, ∀ ε, 0 < |ε| → |ε| < δ →
      ∃ t ∈ Ioo (t₀ - η) (t₀ + η), d ε t = 0 ∧ deriv (d ε) t ≠ 0 := by
  rcases lt_or_gt_of_ne hsimple.2 with hneg | hpos
  · have hM_neg : (fun t ↦ deriv (fun ε ↦ -d ε t) 0) = fun t ↦ -deriv (fun ε ↦ d ε t) 0 := by
      ext t; exact deriv.neg
    have hM0 : deriv (fun ε ↦ d ε t₀) 0 = 0 := hsimple.1
    have hM0_neg : deriv (fun ε ↦ -d ε t₀) 0 = 0 := by
      rw [show (fun ε ↦ -d ε t₀) = -(fun ε ↦ d ε t₀) from rfl, deriv.neg, hM0, neg_zero]
    have hres := exists_perturbed_zero_of_pos_deriv (d := fun ε t ↦ -d ε t) hd.neg
      (fun t ↦ by simp [hd0 t]) hM0_neg (by simpa [hM_neg] using hneg)
    intro η hη
    obtain ⟨δ, hδ, hmem⟩ := hres η hη
    refine ⟨δ, hδ, fun ε hε₁ hε₂ ↦ ?_⟩
    obtain ⟨t, ht_Ioo, h0, hne⟩ := hmem ε hε₁ hε₂
    refine ⟨t, ht_Ioo, neg_eq_zero.mp h0, fun hder ↦ hne ?_⟩
    rw [show (fun s ↦ -d ε s) = -(d ε) from rfl, deriv.neg, hder, neg_zero]
  · exact exists_perturbed_zero_of_pos_deriv hd hd0 hsimple.1 hpos

end TransversePersistence

/-! ### 4. Periodic Forcing Decomposition and Repaired Simple-Zero Criterion -/

section PeriodicMelnikov

/-- Cosine Melnikov Fourier coefficient `A(ω) = ∫ t, cos(ω * t) * ⟪ψ t, G⟫_ℝ`. -/
def melnikovPeriodicA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : ℝ → H) (G : H) (ω : ℝ) : ℝ :=
  ∫ t : ℝ, Real.cos (ω * t) * ⟪ψ t, G⟫_ℝ

theorem melnikovPeriodicA_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : ℝ → H) (G : H) (ω : ℝ) :
    melnikovPeriodicA ψ G ω = ∫ t : ℝ, Real.cos (ω * t) * ⟪ψ t, G⟫_ℝ :=
  rfl

@[simp, grind =]
theorem melnikovPeriodicA_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : ℝ → H) (G : H) (ω : ℝ) :
    melnikovPeriodicA ψ G ω = ∫ t : ℝ, Real.cos (ω * t) * ⟪ψ t, G⟫_ℝ :=
  rfl

/-- Sine Melnikov Fourier coefficient `B(ω) = -∫ t, sin(ω * t) * ⟪ψ t, G⟫_ℝ`. -/
def melnikovPeriodicB {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : ℝ → H) (G : H) (ω : ℝ) : ℝ :=
  -(∫ t : ℝ, Real.sin (ω * t) * ⟪ψ t, G⟫_ℝ)

theorem melnikovPeriodicB_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : ℝ → H) (G : H) (ω : ℝ) :
    melnikovPeriodicB ψ G ω = -(∫ t : ℝ, Real.sin (ω * t) * ⟪ψ t, G⟫_ℝ) :=
  rfl

@[simp, grind =]
theorem melnikovPeriodicB_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : ℝ → H) (G : H) (ω : ℝ) :
    melnikovPeriodicB ψ G ω = -(∫ t : ℝ, Real.sin (ω * t) * ⟪ψ t, G⟫_ℝ) :=
  rfl

/-- Harmonic decomposition of the Melnikov functional for separable time-periodic forcing
`F t = Real.cos (ω * t) • G`:
`M(t₀) = melnikovPeriodicA ψ G ω * cos(ω * t₀) + melnikovPeriodicB ψ G ω * sin(ω * t₀)`. -/
theorem melnikovFunctional_periodic
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : ℝ → H) (G : H) (ω t₀ : ℝ)
    (hint : Integrable (fun t ↦ ⟪ψ t, G⟫_ℝ)) :
    melnikovFunctional ψ (fun t ↦ Real.cos (ω * t) • G) t₀ =
      melnikovPeriodicA ψ G ω * Real.cos (ω * t₀) +
        melnikovPeriodicB ψ G ω * Real.sin (ω * t₀) := by
  have hint_cos : Integrable (fun t : ℝ ↦ Real.cos (ω * t) * ⟪ψ t, G⟫_ℝ) :=
    hint.bdd_mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (ω * t))
  have hint_sin : Integrable (fun t : ℝ ↦ Real.sin (ω * t) * ⟪ψ t, G⟫_ℝ) :=
    hint.bdd_mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (ω * t))
  have hsplit : (fun t : ℝ ↦ ⟪ψ t, Real.cos (ω * (t + t₀)) • G⟫_ℝ) =
      fun t : ℝ ↦
        (Real.cos (ω * t) * ⟪ψ t, G⟫_ℝ) * Real.cos (ω * t₀) -
          (Real.sin (ω * t) * ⟪ψ t, G⟫_ℝ) * Real.sin (ω * t₀) := by
    ext t
    rw [inner_smul_right, mul_add, Real.cos_add]
    ring
  rw [melnikovFunctional_apply, hsplit,
    integral_sub (hint_cos.mul_const _) (hint_sin.mul_const _),
    MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const,
    melnikovPeriodicA_apply, melnikovPeriodicB_apply]
  ring

/-- Spatial KS periodic forcing corollary: for `F(x, t) = G(x) * cos(ω * t)` on `[0, L]`, the
space-time Melnikov integral decomposes harmonically into `melnikovPeriodicA ψ g ω * cos(ω * t₀) +
melnikovPeriodicB ψ g ω * sin(ω * t₀)`. -/
theorem ks_melnikov_periodic (L : ℝ) [Fact (0 < L)]
    {ψ_fn : ℝ → ℝ → ℝ} (hψ_cont : ∀ t, Continuous (ψ_fn t)) (hψ_per : ∀ t, Periodic (ψ_fn t) L)
    {G_fn : ℝ → ℝ} (hG_cont : Continuous G_fn) (hG_per : Periodic G_fn L)
    (ω t₀ : ℝ)
    (hint : Integrable (fun t ↦ ∫ x in (0 : ℝ)..L, ψ_fn t x * G_fn x)) :
    let ψ : ℝ → KSHilbert L := fun t ↦ toKSHilbert L (ψ_fn t) (hψ_cont t) (hψ_per t)
    let g : KSHilbert L := toKSHilbert L G_fn hG_cont hG_per
    (∫ t : ℝ, ∫ x in (0 : ℝ)..L, ψ_fn t x * (G_fn x * Real.cos (ω * (t + t₀)))) =
      melnikovPeriodicA ψ g ω * Real.cos (ω * t₀) +
        melnikovPeriodicB ψ g ω * Real.sin (ω * t₀) := by
  intro ψ g
  have hinner_G : (fun t ↦ ⟪ψ t, g⟫_ℝ) = fun t ↦ ∫ x in (0 : ℝ)..L, ψ_fn t x * G_fn x :=
    funext fun t ↦ inner_toKSHilbert_eq_integral L (hψ_cont t) (hψ_per t) hG_cont hG_per
  have hinner_F : (fun t ↦ ⟪ψ t, Real.cos (ω * (t + t₀)) • g⟫_ℝ) =
      fun t ↦ ∫ x in (0 : ℝ)..L, ψ_fn t x * (G_fn x * Real.cos (ω * (t + t₀))) := by
    ext t
    have hsm : Real.cos (ω * (t + t₀)) • g =
        toKSHilbert L (fun x ↦ G_fn x * Real.cos (ω * (t + t₀)))
          (hG_cont.mul continuous_const) (fun x ↦ by simp [hG_per x]) := by
      rw [← toKSHilbert_smul L (Real.cos (ω * (t + t₀))) hG_cont hG_per]
      exact toKSHilbert_congr L (funext fun x ↦ by simp [smul_eq_mul, mul_comm]) _ _ _ _
    rw [hsm]
    exact inner_toKSHilbert_eq_integral L (hψ_cont t) (hψ_per t)
      (hG_cont.mul continuous_const) (fun x ↦ by simp [hG_per x])
  rw [← hinner_F]
  exact melnikovFunctional_periodic ψ g ω t₀ (by rwa [hinner_G])

/-- Envelope bound on harmonic Melnikov separation:
`|A * cos(ω * t₀) + B * sin(ω * t₀)| ≤ √(A ^ 2 + B ^ 2)`. -/
theorem harmonicMelnikov_abs_le (A B ω t₀ : ℝ) :
    |A * Real.cos (ω * t₀) + B * Real.sin (ω * t₀)| ≤ Real.sqrt (A ^ 2 + B ^ 2) := by
  have hsq : (A * Real.cos (ω * t₀) + B * Real.sin (ω * t₀)) ^ 2 ≤ A ^ 2 + B ^ 2 := by
    nlinarith [sq_nonneg (A * Real.sin (ω * t₀) - B * Real.cos (ω * t₀)),
      Real.sin_sq_add_cos_sq (ω * t₀)]
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq

/-- Phase-amplitude representation of harmonic Melnikov separation:
there exists `θ : ℝ` such that for all `t₀`,
`A * cos(ω * t₀) + B * sin(ω * t₀) = √(A ^ 2 + B ^ 2) * cos(ω * t₀ - θ)`. -/
theorem harmonicMelnikov_eq_phase (A B ω : ℝ) :
    ∃ θ : ℝ, ∀ t₀ : ℝ,
      A * Real.cos (ω * t₀) + B * Real.sin (ω * t₀) =
        Real.sqrt (A ^ 2 + B ^ 2) * Real.cos (ω * t₀ - θ) := by
  by_cases h0 : A = 0 ∧ B = 0
  · exact ⟨0, fun t₀ ↦ by simp [h0.1, h0.2]⟩
  · let z : ℂ := ⟨A, B⟩
    have hz : z ≠ 0 := fun h ↦ h0 ⟨congrArg Complex.re h, congrArg Complex.im h⟩
    have hnorm : ‖z‖ = Real.sqrt (A ^ 2 + B ^ 2) := by
      have hsq : ‖z‖ ^ 2 = A ^ 2 + B ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z, sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg z)]
    have hr : Real.sqrt (A ^ 2 + B ^ 2) ≠ 0 := hnorm ▸ norm_ne_zero_iff.mpr hz
    have hA : A = Real.sqrt (A ^ 2 + B ^ 2) * Real.cos z.arg := by
      rw [Complex.cos_arg hz, hnorm]
      change A = Real.sqrt (A ^ 2 + B ^ 2) * (A / Real.sqrt (A ^ 2 + B ^ 2))
      rw [mul_div_cancel₀ _ hr]
    have hB : B = Real.sqrt (A ^ 2 + B ^ 2) * Real.sin z.arg := by
      rw [Complex.sin_arg z, hnorm]
      change B = Real.sqrt (A ^ 2 + B ^ 2) * (B / Real.sqrt (A ^ 2 + B ^ 2))
      rw [mul_div_cancel₀ _ hr]
    refine ⟨z.arg, fun t₀ ↦ ?_⟩
    calc A * Real.cos (ω * t₀) + B * Real.sin (ω * t₀)
        = Real.sqrt (A ^ 2 + B ^ 2) * Real.cos z.arg * Real.cos (ω * t₀) +
            Real.sqrt (A ^ 2 + B ^ 2) * Real.sin z.arg * Real.sin (ω * t₀) := by rw [← hA, ← hB]
      _ = Real.sqrt (A ^ 2 + B ^ 2) * Real.cos (ω * t₀ - z.arg) := by rw [Real.cos_sub]; ring

/-- **Repaired simple-zero criterion for harmonic Melnikov functions**: when `ω ≠ 0`,
`M(t) = A * cos(ω * t) + B * sin(ω * t)` admits a simple zero if and only if
`A ^ 2 + B ^ 2 ≠ 0`. -/
theorem harmonicMelnikov_hasSimpleZero_iff {A B ω : ℝ} (hω : ω ≠ 0) :
    (∃ t₀ : ℝ, HasSimpleZero (fun t ↦ A * Real.cos (ω * t) + B * Real.sin (ω * t)) t₀) ↔
      A ^ 2 + B ^ 2 ≠ 0 := by
  let M : ℝ → ℝ := fun t ↦ A * Real.cos (ω * t) + B * Real.sin (ω * t)
  change (∃ t₀ : ℝ, HasSimpleZero M t₀) ↔ A ^ 2 + B ^ 2 ≠ 0
  constructor
  · rintro ⟨t₀, _, hd⟩ hsum
    have hA : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    have hB : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    have hM0 : M = 0 := by ext t; simp [M, hA, hB]
    rw [hM0] at hd; simp at hd
  · intro hne
    obtain ⟨θ, hphase⟩ := harmonicMelnikov_eq_phase A B ω
    let r : ℝ := Real.sqrt (A ^ 2 + B ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hne.symm)
    let t₀ : ℝ := (θ + Real.pi / 2) / ω
    have hM_eq : M = fun t ↦ r * Real.cos (ω * t - θ) := funext hphase
    have hd_at : HasDerivAt M (-r * ω * Real.sin (ω * t₀ - θ)) t₀ := by
      rw [hM_eq]
      have hlin : HasDerivAt (fun t : ℝ ↦ ω * t - θ) ω t₀ := by
        simpa using ((hasDerivAt_id t₀).const_mul ω).sub_const θ
      exact ((hlin.cos).const_mul r).congr_deriv (by ring)
    have harg : ω * t₀ - θ = Real.pi / 2 := by dsimp [t₀]; field_simp [hω]; ring
    refine ⟨t₀, by dsimp [M]; rw [hphase t₀, harg, Real.cos_pi_div_two, mul_zero], ?_⟩
    rw [hd_at.deriv, harg, Real.sin_pi_div_two, mul_one]
    exact mul_ne_zero (neg_ne_zero.mpr hr_pos.ne') hω

/-- **Infinite sequence of transverse zeros**: when `ω ≠ 0` and `A ^ 2 + B ^ 2 ≠ 0`, there exists
a base phase `t₀` such that every `t₀ + k * (π / ω)` (`k : ℤ`) is a simple zero of
`A * cos(ω * t) + B * sin(ω * t)`. -/
theorem harmonicMelnikov_infinitely_many_simpleZeros {A B ω : ℝ}
    (hω : ω ≠ 0) (hne : A ^ 2 + B ^ 2 ≠ 0) :
    ∃ t₀ : ℝ, ∀ k : ℤ,
      HasSimpleZero (fun t ↦ A * Real.cos (ω * t) + B * Real.sin (ω * t))
        (t₀ + (k : ℝ) * (Real.pi / ω)) := by
  obtain ⟨θ, hphase⟩ := harmonicMelnikov_eq_phase A B ω
  let r : ℝ := Real.sqrt (A ^ 2 + B ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hne.symm)
  let t₀ : ℝ := (θ + Real.pi / 2) / ω
  let M : ℝ → ℝ := fun t ↦ A * Real.cos (ω * t) + B * Real.sin (ω * t)
  refine ⟨t₀, fun k ↦ ?_⟩
  let tk : ℝ := t₀ + (k : ℝ) * (Real.pi / ω)
  have harg : ω * tk - θ = Real.pi / 2 + (k : ℝ) * Real.pi := by
    dsimp [tk, t₀]; field_simp [hω]; ring
  have hcos0 : Real.cos (ω * tk - θ) = 0 := by
    rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_int_mul_pi]; ring
  have hsin_ne : Real.sin (ω * tk - θ) ≠ 0 := fun h0 ↦ by
    have hsq := Real.sin_sq_add_cos_sq (ω * tk - θ)
    rw [h0, hcos0] at hsq; norm_num at hsq
  have hd_at : HasDerivAt M (-r * ω * Real.sin (ω * tk - θ)) tk := by
    rw [show M = fun t ↦ r * Real.cos (ω * t - θ) from funext hphase]
    have hlin : HasDerivAt (fun t : ℝ ↦ ω * t - θ) ω tk := by
      simpa using ((hasDerivAt_id tk).const_mul ω).sub_const θ
    exact ((hlin.cos).const_mul r).congr_deriv (by ring)
  refine ⟨by change M tk = 0; dsimp [M]; rw [hphase tk, hcos0, mul_zero], ?_⟩
  change deriv M tk ≠ 0
  rw [hd_at.deriv]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hr_pos.ne') hω) hsin_ne

/-- **Counterexample for zero frequency (`ω = 0`)**: when `ω = 0`, `M(t) = A * cos(0) + B * sin(0)
= A` is constant with zero derivative everywhere, so `M` has no simple zeros even when
`A ^ 2 + B ^ 2 ≠ 0` (e.g. `A = 1, B = 0`). -/
theorem harmonicMelnikov_not_hasSimpleZero_of_omega_zero (A B : ℝ) :
    ¬ ∃ t₀ : ℝ,
      HasSimpleZero (fun t ↦ A * Real.cos ((0 : ℝ) * t) + B * Real.sin ((0 : ℝ) * t)) t₀ := by
  rintro ⟨t₀, _, hd⟩
  have hconst : (fun t : ℝ ↦ A * Real.cos ((0 : ℝ) * t) + B * Real.sin ((0 : ℝ) * t)) =
      fun _ ↦ A := by
    ext t; simp
  rw [hconst, deriv_const'] at hd
  exact hd rfl

end PeriodicMelnikov

/-! ### 5. Exponential Decay and Analytic / Smooth Frequency Dependence -/

section ExponentialDecayAndSmoothness

/-- A curve `f : ℝ → E` **decays exponentially** if there exist `C ≥ 0` and `α > 0` such that
`‖f t‖ ≤ C * Real.exp (-α * |t|)` for all `t : ℝ`. -/
def DecaysExponentially {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) : Prop :=
  ∃ C ≥ (0 : ℝ), ∃ α > (0 : ℝ), ∀ t : ℝ, ‖f t‖ ≤ C * Real.exp (-α * |t|)

theorem decaysExponentially_def {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    DecaysExponentially f =
      (∃ C ≥ (0 : ℝ), ∃ α > (0 : ℝ), ∀ t : ℝ, ‖f t‖ ≤ C * Real.exp (-α * |t|)) :=
  rfl

@[simp, grind =]
theorem decaysExponentially_iff {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    DecaysExponentially f ↔
      ∃ C ≥ (0 : ℝ), ∃ α > (0 : ℝ), ∀ t : ℝ, ‖f t‖ ≤ C * Real.exp (-α * |t|) :=
  Iff.rfl

/-- Exponentially decaying functions converge to `0` as `t → +∞`. -/
theorem DecaysExponentially.tendsto_zero_atTop {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : DecaysExponentially f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, _, α, hα, hbound⟩ := hf
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-α * |t|)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hα)
      (tendsto_abs_atTop_atTop.comp tendsto_id))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_)
  simpa only [mul_zero] using hlim.const_mul C

/-- Exponentially decaying functions converge to `0` as `t → -∞`. -/
theorem DecaysExponentially.tendsto_zero_atBot {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : DecaysExponentially f) : Tendsto f atBot (𝓝 0) := by
  obtain ⟨C, _, α, hα, hbound⟩ := hf
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-α * |t|)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hα)
      (tendsto_abs_atBot_atTop.comp tendsto_id))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_)
  simpa only [mul_zero] using hlim.const_mul C

private lemma integrable_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ ↦ Real.exp (-α * |t|)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine (integrableOn_exp_mul_Iic hα 0).congr_fun (fun t ht ↦ ?_) measurableSet_Iic
    rw [abs_of_nonpos ht]; ring_nf
  · refine (integrableOn_exp_mul_Ioi (by linarith : -α < 0) 0).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos ht]

/-- Any `AEStronglyMeasurable` function that decays exponentially is Bochner integrable on `ℝ`. -/
theorem DecaysExponentially.integrable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : DecaysExponentially f) (hmeas : AEStronglyMeasurable f volume) : Integrable f := by
  obtain ⟨C, _, α, hα, hbound⟩ := hf
  exact ((integrable_exp_neg_mul_abs hα).const_mul C).mono' hmeas
    (Filter.Eventually.of_forall hbound)

private lemma integrable_abs_pow_mul_exp_neg {α : ℝ} (hα : 0 < α) (n : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ n * Real.exp (-α * |t|)) := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ |t| ^ n * Real.exp (-α * |t|)) (Ioi 0) := by
    have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (n : ℝ))
      (b := α) (by linarith [Nat.cast_nonneg (α := ℝ) n]) one_pos hα
    refine hbase.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast, Real.rpow_one, abs_of_pos hx]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hIoi⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, abs_neg, neg_preimage, neg_Iio, neg_zero] using hIoi

/-- All polynomial moments `|t| ^ n * ‖f t‖` of an exponentially decaying `AEStronglyMeasurable`
function are integrable on `ℝ`. -/
theorem integrable_pow_mul_of_decaysExponentially
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hmeas : AEStronglyMeasurable f volume) (hf : DecaysExponentially f) (n : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ n * ‖f t‖) := by
  obtain ⟨C, _, α, hα, hbound⟩ := hf
  refine ((integrable_abs_pow_mul_exp_neg hα n).const_mul C).mono'
    ((continuous_abs.pow n).aestronglyMeasurable.mul hmeas.norm)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) n) (norm_nonneg (f t)))]
  exact (mul_le_mul_of_nonneg_left (hbound t) (pow_nonneg (abs_nonneg t) n)).trans_eq (by ring)

private lemma aestronglyMeasurable_inner_const
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : ℝ → H} (hmeas : AEStronglyMeasurable ψ volume) (G : H) :
    AEStronglyMeasurable (fun t : ℝ ↦ ⟪ψ t, G⟫_ℝ) volume := by
  rw [show (fun t : ℝ ↦ ⟪ψ t, G⟫_ℝ) = (innerSL ℝ G) ∘ ψ by ext t; exact real_inner_comm G (ψ t)]
  exact (innerSL ℝ G).continuous.comp_aestronglyMeasurable hmeas

private lemma hasDerivAt_integral_trig_inner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : ℝ → H} (hmeas : AEStronglyMeasurable ψ volume) (hdecay : DecaysExponentially ψ)
    (G : H) (ω₀ : ℝ) (trig trig' : ℝ → ℝ)
    (htrig_cont : Continuous trig) (htrig'_cont : Continuous trig')
    (htrig_deriv : ∀ u : ℝ, HasDerivAt trig (trig' u) u)
    (htrig_bound : ∀ u : ℝ, |trig u| ≤ 1) (htrig'_bound : ∀ u : ℝ, |trig' u| ≤ 1) :
    HasDerivAt (fun ω : ℝ ↦ ∫ t : ℝ, trig (ω * t) * ⟪ψ t, G⟫_ℝ)
      (∫ t : ℝ, t * trig' (ω₀ * t) * ⟪ψ t, G⟫_ℝ) ω₀ := by
  have hm_in := aestronglyMeasurable_inner_const hmeas G
  have hbound_int : Integrable (fun t : ℝ ↦ |t| ^ 1 * ‖ψ t‖ * ‖G‖) :=
    (integrable_pow_mul_of_decaysExponentially hmeas hdecay 1).mul_const ‖G‖
  have h0_int : Integrable (fun t : ℝ ↦ trig (ω₀ * t) * ⟪ψ t, G⟫_ℝ) := by
    refine ((integrable_pow_mul_of_decaysExponentially hmeas hdecay 0).mul_const ‖G‖).mono'
      ((htrig_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hm_in)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (htrig_bound _) (abs_real_inner_le_norm _ _) (abs_nonneg _)
      zero_le_one).trans_eq (by simp)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume) (s := Set.univ)
    (F := fun ω t ↦ trig (ω * t) * ⟪ψ t, G⟫_ℝ)
    (F' := fun ω t ↦ t * trig' (ω * t) * ⟪ψ t, G⟫_ℝ)
    (bound := fun t ↦ |t| ^ 1 * ‖ψ t‖ * ‖G‖)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun ω ↦
      (htrig_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hm_in)
    h0_int
    ((continuous_id.mul (htrig'_cont.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable.mul hm_in)
    (Filter.Eventually.of_forall fun t ω _ ↦ ?_)
    hbound_int
    (Filter.Eventually.of_forall fun t ω _ ↦ ?_)).2
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, pow_one]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (htrig'_bound _) (abs_nonneg _))
      (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · have hcomp := (htrig_deriv (ω * t)).comp ω (by simpa using (hasDerivAt_id ω).mul_const t)
    exact (hcomp.mul_const ⟪ψ t, G⟫_ℝ).congr_deriv (by ring)

/-- First derivative of `ω ↦ melnikovPeriodicA ψ G ω` under exponential decay of `ψ`. -/
theorem hasDerivAt_melnikovPeriodicA
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : ℝ → H} (hmeas : AEStronglyMeasurable ψ volume) (hdecay : DecaysExponentially ψ)
    (G : H) (ω₀ : ℝ) :
    HasDerivAt (melnikovPeriodicA ψ G)
      (-(∫ t : ℝ, t * Real.sin (ω₀ * t) * ⟪ψ t, G⟫_ℝ)) ω₀ := by
  have hd := hasDerivAt_integral_trig_inner hmeas hdecay G ω₀ Real.cos (fun u ↦ -Real.sin u)
    Real.continuous_cos Real.continuous_sin.neg Real.hasDerivAt_cos
    Real.abs_cos_le_one (fun u ↦ by simpa only [abs_neg] using Real.abs_sin_le_one u)
  rw [← MeasureTheory.integral_neg]
  exact hd.congr_deriv (congrArg (fun f ↦ ∫ t : ℝ, f t) (funext fun t ↦ by ring))

/-- First derivative of `ω ↦ melnikovPeriodicB ψ G ω` under exponential decay of `ψ`. -/
theorem hasDerivAt_melnikovPeriodicB
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : ℝ → H} (hmeas : AEStronglyMeasurable ψ volume) (hdecay : DecaysExponentially ψ)
    (G : H) (ω₀ : ℝ) :
    HasDerivAt (melnikovPeriodicB ψ G)
      (-(∫ t : ℝ, t * Real.cos (ω₀ * t) * ⟪ψ t, G⟫_ℝ)) ω₀ :=
  (hasDerivAt_integral_trig_inner hmeas hdecay G ω₀ Real.sin Real.cos
    Real.continuous_sin Real.continuous_cos Real.hasDerivAt_sin
    Real.abs_sin_le_one Real.abs_cos_le_one).neg

private lemma norm_cexp_pm_mul_I_le (z : ℂ) (t : ℝ) :
    ‖Complex.exp (z * (t : ℂ) * Complex.I)‖ ≤ Real.exp (|z.im| * |t|) ∧
      ‖Complex.exp (-(z * (t : ℂ)) * Complex.I)‖ ≤ Real.exp (|z.im| * |t|) := by
  refine ⟨?_, ?_⟩ <;>
  · rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.I_re, Complex.I_im, mul_one, zero_sub, Complex.mul_im, neg_neg]
    first | linarith [neg_le_abs (z.im * t), abs_mul z.im t]
          | linarith [le_abs_self (z.im * t), abs_mul z.im t]

private lemma norm_ccos_mul_ofReal_le (z : ℂ) (t : ℝ) :
    ‖Complex.cos (z * (t : ℂ))‖ ≤ Real.exp (|z.im| * |t|) := by
  rw [Complex.cos]
  have ⟨h1, h2⟩ := norm_cexp_pm_mul_I_le z t
  calc
    ‖(Complex.exp (z * (t : ℂ) * Complex.I) + Complex.exp (-(z * (t : ℂ)) * Complex.I)) / 2‖
        = ‖Complex.exp (z * (t : ℂ) * Complex.I) +
            Complex.exp (-(z * (t : ℂ)) * Complex.I)‖ / 2 := by
          rw [norm_div, Complex.norm_ofNat]
    _ ≤ (Real.exp (|z.im| * |t|) + Real.exp (|z.im| * |t|)) / 2 := by
          gcongr; exact (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = Real.exp (|z.im| * |t|) := by ring

private lemma norm_csin_mul_ofReal_le (z : ℂ) (t : ℝ) :
    ‖Complex.sin (z * (t : ℂ))‖ ≤ Real.exp (|z.im| * |t|) := by
  rw [Complex.sin]
  have ⟨h1, h2⟩ := norm_cexp_pm_mul_I_le z t
  calc
    ‖(Complex.exp (-(z * (t : ℂ)) * Complex.I) - Complex.exp (z * (t : ℂ) * Complex.I)) *
          Complex.I / 2‖
        = ‖Complex.exp (-(z * (t : ℂ)) * Complex.I) -
            Complex.exp (z * (t : ℂ) * Complex.I)‖ / 2 := by
          rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (Real.exp (|z.im| * |t|) + Real.exp (|z.im| * |t|)) / 2 := by
          gcongr; exact (norm_sub_le _ _).trans (add_le_add h2 h1)
    _ = Real.exp (|z.im| * |t|) := by ring

private lemma contDiff_top_integral_trig
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : ℝ → H} (hmeas : AEStronglyMeasurable ψ volume) (hdecay : DecaysExponentially ψ)
    (G : H) (trig trig' : ℂ → ℂ)
    (htrig_cont : Continuous trig) (htrig'_cont : Continuous trig')
    (htrig_deriv : ∀ w : ℂ, HasDerivAt trig (trig' w) w)
    (htrig_bound : ∀ z : ℂ, ∀ t : ℝ, ‖trig (z * (t : ℂ))‖ ≤ Real.exp (|z.im| * |t|))
    (htrig'_bound : ∀ z : ℂ, ∀ t : ℝ, ‖trig' (z * (t : ℂ))‖ ≤ Real.exp (|z.im| * |t|)) :
    ContDiff ℝ ⊤ (fun ω : ℝ ↦ (∫ t : ℝ, trig ((ω : ℂ) * (t : ℂ)) * (⟪ψ t, G⟫_ℝ : ℂ)).re) := by
  obtain ⟨C, _, α, hα, hbound⟩ := hdecay
  have hC_nonneg : 0 ≤ C := by
    have := (norm_nonneg (ψ 0)).trans (hbound 0)
    simpa using this
  have hm_inC : AEStronglyMeasurable (fun t : ℝ ↦ (⟪ψ t, G⟫_ℝ : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (aestronglyMeasurable_inner_const hmeas G)
  let F_C : ℂ → ℂ := fun z ↦ ∫ t : ℝ, trig (z * (t : ℂ)) * (⟪ψ t, G⟫_ℝ : ℂ)
  let S : Set ℂ := {z : ℂ | |z.im| < α}
  have hS_open : IsOpen S := isOpen_Iio.preimage Complex.continuous_im.abs
  have hdiff_FC : DifferentiableOn ℂ F_C S := by
    intro z₀ hz₀
    have hz₀_lt : |z₀.im| < α := hz₀
    let r : ℝ := (α - |z₀.im|) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr hz₀_lt)
    have hball_im : ∀ z ∈ Metric.ball z₀ r, |z.im| ≤ α - r := fun z hz ↦ by
      have him : |z.im - z₀.im| ≤ r :=
        (Complex.abs_im_le_norm (z - z₀)).trans
          (by simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hz).le)
      linarith [abs_sub_abs_le_abs_sub z.im z₀.im, show r = (α - |z₀.im|) / 2 from rfl]
    have hF_int : Integrable (fun t : ℝ ↦ trig (z₀ * (t : ℂ)) * (⟪ψ t, G⟫_ℝ : ℂ)) := by
      have hdom : Integrable (fun t : ℝ ↦ C * ‖G‖ * Real.exp (-r * |t|)) :=
        (integrable_exp_neg_mul_abs hr).const_mul (C * ‖G‖)
      refine hdom.mono' ((htrig_cont.comp (continuous_const.mul
        Complex.continuous_ofReal)).aestronglyMeasurable.mul hm_inC)
        (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hz₀_le := hball_im z₀ (Metric.mem_ball_self hr)
      calc ‖trig (z₀ * (t : ℂ))‖ * |⟪ψ t, G⟫_ℝ|
          ≤ Real.exp (|z₀.im| * |t|) * (C * Real.exp (-α * |t|) * ‖G‖) :=
            mul_le_mul (htrig_bound z₀ t) ((abs_real_inner_le_norm (ψ t) G).trans
              (mul_le_mul_of_nonneg_right (hbound t) (norm_nonneg G)))
              (abs_nonneg _) (Real.exp_pos _).le
        _ = C * ‖G‖ * (Real.exp (|z₀.im| * |t|) * Real.exp (-α * |t|)) := by ring
        _ ≤ C * ‖G‖ * Real.exp (-r * |t|) := by
            gcongr; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [abs_nonneg t]
    have hbound_int : Integrable (fun t : ℝ ↦ C * ‖G‖ * (|t| ^ 1 * Real.exp (-r * |t|))) :=
      (integrable_abs_pow_mul_exp_neg hr 1).const_mul (C * ‖G‖)
    have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
      (F := fun z t ↦ trig (z * (t : ℂ)) * (⟪ψ t, G⟫_ℝ : ℂ))
      (F' := fun z t ↦ (t : ℂ) * trig' (z * (t : ℂ)) * (⟪ψ t, G⟫_ℝ : ℂ))
      (bound := fun t ↦ C * ‖G‖ * (|t| ^ 1 * Real.exp (-r * |t|))) (Metric.ball_mem_nhds z₀ hr)
      (Filter.Eventually.of_forall fun z ↦ (htrig_cont.comp (continuous_const.mul
        Complex.continuous_ofReal)).aestronglyMeasurable.mul hm_inC) hF_int
      ((Complex.continuous_ofReal.mul (htrig'_cont.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable.mul hm_inC)
      (Filter.Eventually.of_forall fun t z hz ↦ ?_) hbound_int
      (Filter.Eventually.of_forall fun t z _ ↦ ?_)).2
    · exact hderiv.differentiableAt.differentiableWithinAt
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, pow_one]
      have hz_le := hball_im z hz
      calc |t| * ‖trig' (z * (t : ℂ))‖ * |⟪ψ t, G⟫_ℝ|
          ≤ |t| * Real.exp (|z.im| * |t|) * (C * Real.exp (-α * |t|) * ‖G‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (htrig'_bound z t) (abs_nonneg _))
              ((abs_real_inner_le_norm (ψ t) G).trans
                (mul_le_mul_of_nonneg_right (hbound t) (norm_nonneg G)))
              (abs_nonneg _) (by positivity)
        _ = C * ‖G‖ * (|t| * (Real.exp (|z.im| * |t|) * Real.exp (-α * |t|))) := by ring
        _ ≤ C * ‖G‖ * (|t| * Real.exp (-r * |t|)) := by
            gcongr; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [abs_nonneg t]
    · have hcomp := (htrig_deriv (z * (t : ℂ))).comp z
        (by simpa using (hasDerivAt_id z).mul_const (t : ℂ))
      exact (hcomp.mul_const (⟪ψ t, G⟫_ℝ : ℂ)).congr_deriv (by ring)
  have hana_C : AnalyticOnNhd ℂ F_C S := hdiff_FC.analyticOnNhd hS_open
  rw [contDiff_iff_contDiffAt]
  intro ω
  have hω_mem : (ω : ℂ) ∈ S := by simpa [S] using hα
  exact ((Complex.reCLM.analyticAt _).comp
    (((hana_C (ω : ℂ) hω_mem).restrictScalars).comp (Complex.ofRealCLM.analyticAt ω))).contDiffAt

/-- Under exponential decay of `ψ`, `ω ↦ melnikovPeriodicA ψ G ω` is real-analytic (`ContDiff ℝ ⊤`,
and hence `C^∞`). -/
theorem contDiff_infty_melnikovPeriodicA
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : ℝ → H} (hmeas : AEStronglyMeasurable ψ volume) (hdecay : DecaysExponentially ψ)
    (G : H) :
    ContDiff ℝ ⊤ (melnikovPeriodicA ψ G) := by
  have hcd := contDiff_top_integral_trig hmeas hdecay G Complex.cos (fun w ↦ -Complex.sin w)
    Complex.continuous_cos Complex.continuous_sin.neg Complex.hasDerivAt_cos
    norm_ccos_mul_ofReal_le (fun z t ↦ by rw [norm_neg]; exact norm_csin_mul_ofReal_le z t)
  have hre : (fun ω : ℝ ↦ (∫ t : ℝ, Complex.cos ((ω : ℂ) * (t : ℂ)) * (⟪ψ t, G⟫_ℝ : ℂ)).re) =
      melnikovPeriodicA ψ G := by
    ext ω
    have hpt : (fun t : ℝ ↦ Complex.cos ((ω : ℂ) * (t : ℂ)) * (⟪ψ t, G⟫_ℝ : ℂ)) =
        fun t : ℝ ↦ ((Real.cos (ω * t) * ⟪ψ t, G⟫_ℝ : ℝ) : ℂ) := by
      ext t; rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_mul]
    rw [hpt, integral_complex_ofReal, Complex.ofReal_re]; rfl
  rwa [← hre]

/-- Under exponential decay of `ψ`, `ω ↦ melnikovPeriodicB ψ G ω` is real-analytic (`ContDiff ℝ ⊤`,
and hence `C^∞`). -/
theorem contDiff_infty_melnikovPeriodicB
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : ℝ → H} (hmeas : AEStronglyMeasurable ψ volume) (hdecay : DecaysExponentially ψ)
    (G : H) :
    ContDiff ℝ ⊤ (melnikovPeriodicB ψ G) := by
  have hcd := contDiff_top_integral_trig hmeas hdecay G Complex.sin Complex.cos
    Complex.continuous_sin Complex.continuous_cos Complex.hasDerivAt_sin
    norm_csin_mul_ofReal_le norm_ccos_mul_ofReal_le
  have hre : (fun ω : ℝ ↦
      -(∫ t : ℝ, Complex.sin ((ω : ℂ) * (t : ℂ)) * (⟪ψ t, G⟫_ℝ : ℂ)).re) =
      melnikovPeriodicB ψ G := by
    ext ω
    have hpt : (fun t : ℝ ↦ Complex.sin ((ω : ℂ) * (t : ℂ)) * (⟪ψ t, G⟫_ℝ : ℂ)) =
        fun t : ℝ ↦ ((Real.sin (ω * t) * ⟪ψ t, G⟫_ℝ : ℝ) : ℂ) := by
      ext t; rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_mul]
    rw [hpt, integral_complex_ofReal, Complex.ofReal_re]; rfl
  rw [← hre]
  exact hcd.neg

end ExponentialDecayAndSmoothness

/-! ### 6. Finite-Window Convergence and Tail Bound -/

section FiniteWindow

/-- Finite-window truncation of the Melnikov functional over `[-T, T]`:
`M_T(t₀) = ∫ t in (-T)..T, ⟪ψ t, F (t + t₀)⟫_ℝ`. -/
def melnikovWindow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ F : ℝ → H) (T t₀ : ℝ) : ℝ :=
  ∫ t in (-T)..T, ⟪ψ t, F (t + t₀)⟫_ℝ

theorem melnikovWindow_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ F : ℝ → H) (T t₀ : ℝ) :
    melnikovWindow ψ F T t₀ = ∫ t in (-T)..T, ⟪ψ t, F (t + t₀)⟫_ℝ :=
  rfl

@[simp, grind =]
theorem melnikovWindow_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ F : ℝ → H) (T t₀ : ℝ) :
    melnikovWindow ψ F T t₀ = ∫ t in (-T)..T, ⟪ψ t, F (t + t₀)⟫_ℝ :=
  rfl

/-- Finite-window convergence: `melnikovWindow ψ F T t₀ → melnikovFunctional ψ F t₀` as
`T → +∞` whenever `t ↦ ⟪ψ t, F (t + t₀)⟫_ℝ` is integrable on `ℝ`. -/
theorem tendsto_melnikovWindow
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ F : ℝ → H) (t₀ : ℝ) (hint : Integrable (fun t ↦ ⟪ψ t, F (t + t₀)⟫_ℝ)) :
    Tendsto (fun T ↦ melnikovWindow ψ F T t₀) atTop (𝓝 (melnikovFunctional ψ F t₀)) :=
  intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id

/-- Quantitative exponential tail bound for finite-window truncation: if `0 ≤ T`, `0 < α`,
`‖ψ t‖ ≤ C * exp(-α * |t|)`, `‖F s‖ ≤ B`, and `t ↦ ⟪ψ t, F (t + t₀)⟫_ℝ` is measurable, then
`|melnikovWindow ψ F T t₀ - melnikovFunctional ψ F t₀| ≤ (2 * C * B / α) * exp(-α * T)`. -/
theorem abs_melnikovWindow_sub_le_exp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ F : ℝ → H} {T t₀ C B α : ℝ} (hT : 0 ≤ T) (hα : 0 < α)
    (hψ_decay : ∀ t : ℝ, ‖ψ t‖ ≤ C * Real.exp (-α * |t|))
    (hF_bound : ∀ s : ℝ, ‖F s‖ ≤ B)
    (hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ⟪ψ t, F (t + t₀)⟫_ℝ) volume) :
    |melnikovWindow ψ F T t₀ - melnikovFunctional ψ F t₀| ≤
      (2 * C * B / α) * Real.exp (-α * T) := by
  let φ : ℝ → ℝ := fun t ↦ ⟪ψ t, F (t + t₀)⟫_ℝ
  have hC_nonneg : 0 ≤ C := by
    have := (norm_nonneg (ψ 0)).trans (hψ_decay 0)
    simpa using this
  have hB_nonneg : 0 ≤ B := (norm_nonneg (F 0)).trans (hF_bound 0)
  have hφ_bound : ∀ t : ℝ, ‖φ t‖ ≤ (C * B) * Real.exp (-α * |t|) := fun t ↦ by
    rw [Real.norm_eq_abs]
    calc
      |⟪ψ t, F (t + t₀)⟫_ℝ| ≤ ‖ψ t‖ * ‖F (t + t₀)‖ := abs_real_inner_le_norm (ψ t) (F (t + t₀))
      _ ≤ (C * Real.exp (-α * |t|)) * B :=
          mul_le_mul (hψ_decay t) (hF_bound (t + t₀)) (norm_nonneg _)
            (mul_nonneg hC_nonneg (Real.exp_pos _).le)
      _ = (C * B) * Real.exp (-α * |t|) := by ring
  have hint : Integrable φ :=
    ((integrable_exp_neg_mul_abs hα).const_mul (C * B)).mono' hmeas
      (Filter.Eventually.of_forall hφ_bound)
  have hwin : melnikovWindow ψ F T t₀ = ∫ t in Ioc (-T) T, φ t := by
    rw [melnikovWindow_apply]
    exact intervalIntegral.integral_of_le (by linarith)
  have hIicT : ∫ t in Iic T, φ t = (∫ t in Iic (-T), φ t) + ∫ t in Ioc (-T) T, φ t := by
    rw [← Iic_union_Ioc_eq_Iic (by linarith : -T ≤ T),
      setIntegral_union (Iic_disjoint_Ioc (le_refl _)) measurableSet_Ioc
        hint.integrableOn hint.integrableOn]
  have huniv : ∫ t : ℝ, φ t = (∫ t in Iic T, φ t) + ∫ t in Ioi T, φ t := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := T),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn]
  have hdiff : melnikovWindow ψ F T t₀ - melnikovFunctional ψ F t₀ =
      -((∫ t in Iic (-T), φ t) + ∫ t in Ioi T, φ t) := by
    rw [hwin, melnikovFunctional_apply]
    dsimp only [φ] at hIicT huniv ⊢
    linarith [hIicT, huniv]
  have hIoi_bound : |∫ t in Ioi T, φ t| ≤ (C * B / α) * Real.exp (-α * T) := by
    rw [← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_on hint.norm.integrableOn
      ((integrableOn_exp_mul_Ioi (by linarith : -α < 0) T).const_mul (C * B))
      measurableSet_Ioi fun t ht ↦ ?_).trans_eq ?_
    · simpa only [abs_of_nonneg (hT.trans ht.out.le), neg_mul] using hφ_bound t
    · rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith : -α < 0) T]
      field_simp [hα.ne']
  have hIic_bound : |∫ t in Iic (-T), φ t| ≤ (C * B / α) * Real.exp (-α * T) := by
    rw [← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_on hint.norm.integrableOn
      ((integrableOn_exp_mul_Iic hα (-T)).const_mul (C * B))
      measurableSet_Iic fun t ht ↦ ?_).trans_eq ?_
    · have hb := hφ_bound t
      rwa [abs_of_nonpos (ht.out.trans (neg_nonpos.mpr hT)), neg_mul, mul_neg, neg_neg] at hb
    · rw [MeasureTheory.integral_const_mul, integral_exp_mul_Iic hα (-T)]
      field_simp [hα.ne']
  rw [hdiff, abs_neg]
  calc
    |(∫ t in Iic (-T), φ t) + ∫ t in Ioi T, φ t|
        ≤ |∫ t in Iic (-T), φ t| + |∫ t in Ioi T, φ t| :=
          abs_add_le (∫ t in Iic (-T), φ t) (∫ t in Ioi T, φ t)
    _ ≤ (C * B / α) * Real.exp (-α * T) + (C * B / α) * Real.exp (-α * T) :=
        add_le_add hIic_bound hIoi_bound
    _ = (2 * C * B / α) * Real.exp (-α * T) := by ring

end FiniteWindow

/-! ### 7. Joint Non-Vacuity Witness (Table 3, L = 22, G(x) = sin(qx), ω = 1/2) -/

section Table3Witness

private lemma inv_cosh_le_two_exp_neg_abs (t : ℝ) :
    (Real.cosh t)⁻¹ ≤ 2 * Real.exp (-|t|) := by
  have hle : Real.exp |t| / 2 ≤ Real.cosh t := by
    rw [← Real.cosh_abs, Real.cosh_eq]; linarith [(Real.exp_pos (-|t|)).le]
  calc
    (Real.cosh t)⁻¹ ≤ (Real.exp |t| / 2)⁻¹ := inv_anti₀ (by positivity) hle
    _ = 2 * Real.exp (-|t|) := by rw [inv_div, Real.exp_neg]; ring

private lemma intervalIntegral_sin_sq_period22 :
    ∫ x in (0 : ℝ)..22, Real.sin (2 * Real.pi / 22 * x) ^ 2 = 11 := by
  let q : ℝ := 2 * Real.pi / 22
  have hq : q ≠ 0 := by positivity [Real.pi_pos]
  let F : ℝ → ℝ := fun x ↦ x / 2 - Real.sin (2 * q * x) / (4 * q)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 22, HasDerivAt F (Real.sin (q * x) ^ 2) x := fun x _ ↦ by
    have h2l : HasDerivAt (fun y : ℝ ↦ 2 * q * y) (2 * q) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * q)
    refine (((hasDerivAt_id x).div_const (2 : ℝ)).sub (h2l.sin.div_const (4 * q))).congr_deriv ?_
    have hcos : Real.cos (2 * q * x) = 1 - 2 * Real.sin (q * x) ^ 2 := by
      rw [show 2 * q * x = 2 * (q * x) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (q * x)]
    rw [hcos]; field_simp [hq]; ring
  have hcont : Continuous (fun x : ℝ ↦ Real.sin (q * x) ^ 2) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 22)]
  have hsin22 : Real.sin (2 * q * 22) = 0 := by
    rw [show 2 * q * 22 = (4 : ℤ) * Real.pi by dsimp [q]; push_cast; ring, Real.sin_int_mul_pi]
  simp only [F, hsin22, zero_div, sub_zero, mul_zero, Real.sin_zero]; norm_num

private lemma integral_cos_half_div_cosh_pos :
    0 < ∫ t : ℝ, Real.cos ((1 / 2 : ℝ) * t) * (Real.cosh t)⁻¹ := by
  let f : ℝ → ℝ := fun t ↦ Real.cos ((1 / 2 : ℝ) * t) * (Real.cosh t)⁻¹
  have hf_cont : Continuous f :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cosh.inv₀ fun t ↦ (Real.cosh_pos t).ne')
  have hf_bound : ∀ t : ℝ, ‖f t‖ ≤ 2 * Real.exp (-|t|) := fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (Real.cosh_pos t))]
    exact (mul_le_mul (Real.abs_cos_le_one _) (inv_cosh_le_two_exp_neg_abs t)
      (inv_pos.mpr (Real.cosh_pos t)).le zero_le_one).trans_eq (one_mul _)
  have hint_f : Integrable f :=
    ((integrable_exp_neg_mul_abs one_pos).const_mul 2).mono' hf_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by simpa only [one_mul, neg_mul] using hf_bound t)
  have hIcc_lower : ∀ t ∈ Icc (-1 : ℝ) 1, (1 / 4 : ℝ) ≤ f t := fun t ht ↦ by
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos ((1 / 2 : ℝ) * t) := by
      have hpi3 : |((1 / 2 : ℝ) * t)| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [abs_le.mpr ht, Real.pi_gt_three]
      calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
        _ ≤ Real.cos |1 / 2 * t| :=
          Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hpi3
        _ = Real.cos (1 / 2 * t) := Real.cos_abs _
    have hcosh_lt : Real.cosh t < 2 := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      have hexp1 := (Real.exp_le_exp.mpr (abs_le.mpr ht)).trans_lt
        (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 2.8))
      have hexp2 : Real.exp (-|t|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg t))
      linarith
    have hinv_gt : (1 / 2 : ℝ) < (Real.cosh t)⁻¹ := by
      rw [one_div]; exact inv_strictAnti₀ (Real.cosh_pos t) hcosh_lt
    exact (by norm_num : (1 / 4 : ℝ) = 1 / 2 * (1 / 2)).trans_le
      (mul_le_mul hcos_ge hinv_gt.le (by norm_num) (by linarith))
  have hIoc_one : (1 / 2 : ℝ) ≤ ∫ t in Ioc (-1 : ℝ) 1, f t := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hconst : ∫ _ in (-1 : ℝ)..1, (1 / 4 : ℝ) = 1 / 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hf_cont.intervalIntegrable (-1) 1) hIcc_lower
  have hIoc_pi : (1 / 2 : ℝ) ≤ ∫ t in Ioc (-Real.pi) Real.pi, f t := by
    refine hIoc_one.trans (setIntegral_mono_set hint_f.integrableOn ?_ ?_)
    · exact eventually_of_mem (ae_restrict_mem measurableSet_Ioc) fun t ht ↦ mul_nonneg
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (inv_pos.mpr (Real.cosh_pos t)).le
    · exact Eventually.of_forall fun t ht ↦
        ⟨by linarith [Real.pi_gt_three, ht.1], by linarith [Real.pi_gt_three, ht.2]⟩
  have htail :
      |(∫ t in Ioc (-Real.pi) Real.pi, f t) - ∫ t : ℝ, f t| ≤ 4 * Real.exp (-Real.pi) := by
    have hwin := abs_melnikovWindow_sub_le_exp (H := ℝ) (ψ := f) (F := fun _ ↦ (1 : ℝ))
      (T := Real.pi) (t₀ := 0) (C := 2) (B := 1) (α := 1) Real.pi_pos.le one_pos
      (fun t ↦ by simpa only [neg_one_mul] using hf_bound t) (fun _ ↦ by norm_num)
      (by simpa only [RCLike.inner_apply, conj_trivial, one_mul] using hf_cont.aestronglyMeasurable)
    have hwin_eq : melnikovWindow f (fun _ ↦ (1 : ℝ)) Real.pi 0 =
        ∫ t in Ioc (-Real.pi) Real.pi, f t := by
      simp only [melnikovWindow_apply, RCLike.inner_apply, conj_trivial, one_mul]
      exact intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
    have hfunc_eq : melnikovFunctional f (fun _ ↦ (1 : ℝ)) 0 = ∫ t : ℝ, f t := by
      simp only [melnikovFunctional_apply, RCLike.inner_apply, conj_trivial, one_mul]
    rw [hwin_eq, hfunc_eq] at hwin
    refine hwin.trans_eq ?_; rw [neg_one_mul]; ring
  have htail_lt : 4 * Real.exp (-Real.pi) < 1 / 2 := by
    have hexp3 : (8 : ℝ) < Real.exp 3 := by
      have h1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      nlinarith [sq_nonneg (Real.exp 1 - 2)]
    have hexp_pi : Real.exp (-Real.pi) < 1 / 8 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 8)]
      norm_num; exact hexp3.trans (Real.exp_lt_exp.mpr Real.pi_gt_three)
    linarith
  linarith [(abs_le.mp htail).2]

/-- Joint non-vacuity witness on the periodic KS domain `L = 22` with spatial forcing
`G(x) = sin(2π x / 22)` and forcing frequency `ω = 1 / 2`: the exponentially decaying curve
`ψ t = toKSHilbert 22 (fun x ↦ (Real.cosh t)⁻¹ * G x)` satisfies `DecaysExponentially ψ`,
analytic frequency dependence `ContDiff ℝ ⊤ (melnikovPeriodicA ψ g)`, strictly positive cosine
Melnikov coefficient `0 < melnikovPeriodicA ψ g (1 / 2)`, nonvanishing harmonic amplitude
`A ^ 2 + B ^ 2 ≠ 0`, and existence of simple zeros of `M(t₀)` at `ω = 1 / 2`. -/
theorem table3_melnikov_witness :
    let inst22 : Fact ((0 : ℝ) < 22) := ⟨by norm_num⟩
    let G : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi / 22 * x)
    let hG_cont : Continuous G :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    let hG_per : Periodic G 22 := fun x ↦ by
      dsimp [G]
      rw [show 2 * Real.pi / 22 * (x + 22) = 2 * Real.pi / 22 * x + 2 * Real.pi by ring,
        Real.sin_add_two_pi]
    let ψ_fn : ℝ → ℝ → ℝ := fun t x ↦ (Real.cosh t)⁻¹ * G x
    let hψ_cont : ∀ t, Continuous (ψ_fn t) := fun t ↦ continuous_const.mul hG_cont
    let hψ_per : ∀ t, Periodic (ψ_fn t) 22 := fun t x ↦ by simp [ψ_fn, hG_per x]
    let ψ : ℝ → KSHilbert 22 := fun t ↦ toKSHilbert 22 (ψ_fn t) (hψ_cont t) (hψ_per t)
    let g : KSHilbert 22 := toKSHilbert 22 G hG_cont hG_per
    let A : ℝ := melnikovPeriodicA ψ g (1 / 2)
    let B : ℝ := melnikovPeriodicB ψ g (1 / 2)
    DecaysExponentially ψ ∧
      ContDiff ℝ ⊤ (melnikovPeriodicA ψ g) ∧
      0 < A ∧
      A ^ 2 + B ^ 2 ≠ 0 ∧
      ∃ t₀ : ℝ, HasSimpleZero
        (melnikovFunctional ψ (fun t ↦ Real.cos ((1 / 2 : ℝ) * t) • g)) t₀ := by
  intro inst22 G hG_cont hG_per ψ_fn hψ_cont hψ_per ψ g A B
  have hψ_eq : ∀ t : ℝ, ψ t = (Real.cosh t)⁻¹ • g := fun t ↦ by
    dsimp [ψ, g]
    rw [← toKSHilbert_smul 22 (Real.cosh t)⁻¹ hG_cont hG_per]
    exact toKSHilbert_congr 22 rfl _ _ _ _
  have hg_norm_sq : ‖g‖ ^ 2 = 11 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp [g]
    rw [inner_toKSHilbert_eq_integral 22 hG_cont hG_per hG_cont hG_per]
    simpa [G, sq] using intervalIntegral_sin_sq_period22
  have hg_norm : ‖g‖ = Real.sqrt 11 := by rw [← hg_norm_sq, Real.sqrt_sq (norm_nonneg g)]
  have hdecay : DecaysExponentially ψ := by
    refine ⟨2 * Real.sqrt 11, by positivity, 1, one_pos, fun t ↦ ?_⟩
    rw [hψ_eq t, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (Real.cosh_pos t)).le, hg_norm,
      neg_one_mul]
    exact (mul_le_mul_of_nonneg_right (inv_cosh_le_two_exp_neg_abs t)
      (Real.sqrt_nonneg 11)).trans_eq (by ring)
  have hmeas : AEStronglyMeasurable ψ volume := by
    rw [show ψ = fun t ↦ (Real.cosh t)⁻¹ • g from funext hψ_eq]
    exact ((Real.continuous_cosh.inv₀ fun t ↦ (Real.cosh_pos t).ne').smul
      continuous_const).aestronglyMeasurable
  have hcd : ContDiff ℝ ⊤ (melnikovPeriodicA ψ g) := contDiff_infty_melnikovPeriodicA hmeas hdecay g
  have hA_eq : A = 11 * ∫ t : ℝ, Real.cos ((1 / 2 : ℝ) * t) * (Real.cosh t)⁻¹ := by
    dsimp [A]
    have hintegrand : (fun t : ℝ ↦ Real.cos ((1 / 2 : ℝ) * t) * ⟪ψ t, g⟫_ℝ) =
        fun t : ℝ ↦ 11 * (Real.cos ((1 / 2 : ℝ) * t) * (Real.cosh t)⁻¹) := by
      ext t; rw [hψ_eq t, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        hg_norm_sq]; ring
    rw [hintegrand, MeasureTheory.integral_const_mul]
  have hA_pos : 0 < A := hA_eq ▸ mul_pos (by norm_num) integral_cos_half_div_cosh_pos
  have hAB : A ^ 2 + B ^ 2 ≠ 0 := by positivity
  have hint_in : Integrable (fun t ↦ ⟪ψ t, g⟫_ℝ) :=
    ((hdecay.integrable hmeas).norm.mul_const ‖g‖).mono' (aestronglyMeasurable_inner_const hmeas g)
      (Filter.Eventually.of_forall fun t ↦ abs_real_inner_le_norm (ψ t) g)
  have hM_eq : (melnikovFunctional ψ (fun t ↦ Real.cos ((1 / 2 : ℝ) * t) • g)) =
      fun t₀ ↦ A * Real.cos ((1 / 2 : ℝ) * t₀) + B * Real.sin ((1 / 2 : ℝ) * t₀) :=
    funext fun t₀ ↦ melnikovFunctional_periodic ψ g (1 / 2) t₀ hint_in
  obtain ⟨t₀, ht₀⟩ :=
    (harmonicMelnikov_hasSimpleZero_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)).mpr hAB
  exact ⟨hdecay, hcd, hA_pos, hAB, t₀, hM_eq ▸ ht₀⟩

end Table3Witness

end Papers.arxiv_2604_13099
