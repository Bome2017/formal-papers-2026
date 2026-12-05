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

public import Papers.arxiv_2604_13099.Galerkin
public import Papers.arxiv_2604_13099.KuramotoSivashinsky
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples and Impossibility Theorems for Source Discrepancies

This module formalizes concrete counterexamples and general impossibility theorems on genuine
dynamical-systems and Hilbert-space carriers backing the compiled-source discrepancies identified in
`KS-F11.tex`, under standard Lean axioms.

## Main declarations

- **Homoclinic tangent kernel impossibility**:
  `Papers.arxiv_2604_13099.homoclinic_tangent_in_kernel_implies_const`,
  `Papers.arxiv_2604_13099.duffing_homoclinic_tangent_counterexample`.
- **Bounded adjoint vs. unit tangent normalization impossibility**:
  `Papers.arxiv_2604_13099.inner_bounded_adjoint_tangent_eq_zero`,
  `Papers.arxiv_2604_13099.adjoint_unit_pairing_unbounded`,
  `Papers.arxiv_2604_13099.duffing_bounded_adjoint_orthogonal`,
  `Papers.arxiv_2604_13099.ks_bounded_adjoint_tangent_eq_zero`,
  `Papers.arxiv_2604_13099.ks_bounded_adjoint_homoclinic_deriv_eq_zero`.
- **Zero-frequency periodic Melnikov counterexample**:
  `Papers.arxiv_2604_13099.periodicMelnikov_omega_zero_counterexample`.
- **Complex Fourier Galerkin transpose vs. conjugate-transpose counterexample**:
  `Papers.arxiv_2604_13099.galerkin_transpose_counterexample`.

## Source correspondence

- Appendix B.5 ($\dot{u}_h(t) \in \ker L(t)$):
  `homoclinic_tangent_in_kernel_implies_const`, `duffing_homoclinic_tangent_counterexample`.
- Sections 3.3, 5.3, Appendices A and B.5 (bounded adjoint solution vs.
  $\langle \psi(t), \dot{u}_h(t) \rangle = 1$):
  `inner_bounded_adjoint_tangent_eq_zero`, `adjoint_unit_pairing_unbounded`,
  `duffing_bounded_adjoint_orthogonal`, `ks_bounded_adjoint_tangent_eq_zero`.
- Section 3.9 and Table 4 ($A^2 + B^2 \neq 0$ implies simple zeros without $\omega \neq 0$, while
  Table 4 includes $0 \le \omega \le 2$): `periodicMelnikov_omega_zero_counterexample`.
- Section 5.3 ($\dot{\boldsymbol{\psi}} = -J(t)^\top \boldsymbol{\psi}$ vs.
  $-J(t)^* \boldsymbol{\psi}$ for complex Fourier Galerkin modes):
  `galerkin_transpose_counterexample`.

## Formalization Notes

All four items correspond to discrepancies in `KS-F11.tex`:
1. Appendix B.5 asserts $\dot{u}_h(t) \in \ker L(t)$, which forces any homoclinic orbit to be
   constant (`homoclinic_tangent_in_kernel_implies_const`) and fails on the Duffing homoclinic
   orbit (`duffing_homoclinic_tangent_counterexample`).
2. Sections 3.3, 5.3, and Appendices A and B.5 assume a bounded adjoint solution $\psi$ normalized
   by $\langle \psi(t), \dot{u}_h(t) \rangle = 1$, which is impossible whenever
   $\dot{u}_h(t) \to 0$ (`inner_bounded_adjoint_tangent_eq_zero`, `adjoint_unit_pairing_unbounded`,
   `duffing_bounded_adjoint_orthogonal`, `ks_bounded_adjoint_tangent_eq_zero`).
3. Section 3.9 asserts that $A^2 + B^2 \neq 0$ implies simple zeros of $M(t_0)$ without excluding
   $\omega = 0$ (while Table 4 sweeps $0 \le \omega \le 2$); at $\omega = 0$ on
   $L^2_{\mathrm{per}}([0, 22])$ with Table 3 forcing $G(x) = \sin(2\pi x / 22)$, $A^2 + B^2 > 0$
   yet $M$ is a nonzero constant with zero derivative
   (`periodicMelnikov_omega_zero_counterexample`).
4. Section 5.3 writes $\dot{\boldsymbol{\psi}} = -J(t)^\top \boldsymbol{\psi}$ instead of the
   Hermitian adjoint $-J(t)^* \boldsymbol{\psi}$ for complex Fourier modes; on explicit real-mode
   states at $N = 1$, $L = 2\pi$, $-J^\top$ breaks inner-product conservation with nonzero
   derivative $4\pi$ (`galerkin_transpose_counterexample`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_13099

open Filter Function MeasureTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Homoclinic Tangent Kernel Impossibility -/

section TangentKernel

/-- If a homoclinic orbit `u_h` of `u' = K(u)` in a real normed space `E` satisfies
`L t (deriv u_h t) = 0` for every `t : ℝ`, where `L t` is the Fr\'echet derivative of `K` at
`u_h t`, then `u_h` is identically equal to its equilibrium limit `u_s`. -/
theorem homoclinic_tangent_in_kernel_implies_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u_h : ℝ → E} {K : E → E} {L : ℝ → (E →L[ℝ] E)} {u_s : E}
    (hu_eq : ∀ t : ℝ, HasDerivAt u_h (K (u_h t)) t)
    (hK : ∀ t : ℝ, HasFDerivAt K (L t) (u_h t))
    (hu_top : Tendsto u_h atTop (𝓝 u_s))
    (hu_bot : Tendsto u_h atBot (𝓝 u_s))
    (hker : ∀ t : ℝ, L t (deriv u_h t) = 0) :
    ∀ t : ℝ, u_h t = u_s := by
  have hdt : ∀ t : ℝ, HasDerivAt (deriv u_h) 0 t := fun t ↦ by
    simpa only [hker t] using hasDerivAt_deriv_of_hasDerivAt_comp hu_eq (hK t)
  have hconst_deriv : ∀ t : ℝ, deriv u_h t = deriv u_h 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hdt s).differentiableAt) (fun s ↦ (hdt s).deriv) t 0
  set c : E := deriv u_h 0
  have hu_c : ∀ s : ℝ, HasDerivAt u_h c s := fun s ↦ by
    have heq : K (u_h s) = c := by rw [← (hu_eq s).deriv, hconst_deriv s]
    simpa only [heq] using hu_eq s
  have hdiff_sub : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ u_h τ - τ • c) 0 s := fun s ↦ by
    have hs := (hu_c s).sub ((hasDerivAt_id s).smul_const c)
    change HasDerivAt (fun τ : ℝ ↦ u_h τ - τ • c) (c - (1 : ℝ) • c) s at hs
    simpa only [one_smul, sub_self] using hs
  have hlin : ∀ t : ℝ, u_h t = u_h 0 + t • c := fun t ↦ by
    have h := is_const_of_deriv_eq_zero (fun s ↦ (hdiff_sub s).differentiableAt)
      (fun s ↦ (hdiff_sub s).deriv) t 0
    simp only [zero_smul, sub_zero] at h
    calc
      u_h t = (u_h t - t • c) + t • c := (sub_add_cancel (u_h t) (t • c)).symm
      _ = u_h 0 + t • c := by rw [h]
  have hc1 : Tendsto (fun t : ℝ ↦ t⁻¹ • u_h t) atTop (𝓝 0) := by
    simpa only [zero_smul] using tendsto_inv_atTop_zero.smul hu_top
  have hc2 : Tendsto (fun t : ℝ ↦ t⁻¹ • u_h t) atTop (𝓝 c) := by
    have hrew : (fun t : ℝ ↦ t⁻¹ • u_h t) =ᶠ[atTop] fun t : ℝ ↦ t⁻¹ • u_h 0 + c := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [hlin t, smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • u_h 0 + c) atTop (𝓝 c) := by
      have hinv0 : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
      have hsm := (hinv0.smul_const (u_h 0)).add (tendsto_const_nhds (x := c))
      simpa only [zero_smul, zero_add] using hsm
    exact hlim.congr' hrew.symm
  have hc0 : c = 0 := tendsto_nhds_unique hc2 hc1
  have hu_const : ∀ t : ℝ, u_h t = u_h 0 := fun t ↦ by
    simp only [hlin t, hc0, smul_zero, add_zero]
  have h0s : u_h 0 = u_s := by
    have hconst_bot : Tendsto u_h atBot (𝓝 (u_h 0)) := by
      have heq : u_h = fun _ : ℝ ↦ u_h 0 := funext hu_const
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hconst_bot hu_bot
  exact fun t ↦ (hu_const t).trans h0s

/-- Concrete counterexample on the planar Duffing homoclinic orbit: `u_h` solves `u_h' = K(u_h)`
and approaches `(0, 0)` as `t → ±∞`, yet `u_h 0 ≠ (0, 0)`, `L (u_h 0) (deriv u_h 0) ≠ 0`, and
`deriv u_h` cannot lie everywhere in `ker L (u_h t)`. -/
theorem duffing_homoclinic_tangent_counterexample :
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
      u_h 0 ≠ (0, 0) ∧
      L (u_h 0) (deriv u_h 0) ≠ 0 ∧
      ¬ (∀ t : ℝ, L (u_h t) (deriv u_h t) = 0) := by
  intro K L u_h
  rcases duffing_tangent_not_in_kernel with ⟨hderiv, htop, hbot, hK, htan, hne⟩
  have hu0 : u_h 0 ≠ (0, 0) := by
    intro h0
    have hfst := congrArg Prod.fst h0
    simp only [u_h, Real.cosh_zero, div_one] at hfst
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hnotker : ¬ (∀ t : ℝ, L (u_h t) (deriv u_h t) = 0) := fun hker ↦
    hu0 (homoclinic_tangent_in_kernel_implies_const hderiv hK htop hbot hker 0)
  exact ⟨hderiv, htop, hbot, hK, htan, hu0, hne, hnotker⟩

end TangentKernel

/-! ### 2. Bounded Adjoint Solutions vs. Unit Tangent Normalization -/

section BoundedAdjoint

/-- In any real inner product space, if `⟪ψ t, v t⟫_ℝ` is constant in `t`, `ψ` is bounded on
`[0, ∞)`, and `v t → 0` as `t → +∞`, then `⟪ψ t, v t⟫_ℝ = 0` for all `t : ℝ`. -/
theorem inner_bounded_adjoint_tangent_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v ψ : ℝ → H}
    (hcons : ∀ t : ℝ, ⟪ψ t, v t⟫_ℝ = ⟪ψ 0, v 0⟫_ℝ)
    (hψ_bdd : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖ψ t‖ ≤ C)
    (hv_top : Tendsto v atTop (𝓝 0)) :
    ∀ t : ℝ, ⟪ψ t, v t⟫_ℝ = 0 := by
  obtain ⟨C, hC⟩ := hψ_bdd
  have hle : ∀ᶠ t : ℝ in atTop, |⟪ψ 0, v 0⟫_ℝ| ≤ C * ‖v t‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    calc
      |⟪ψ 0, v 0⟫_ℝ| = |⟪ψ t, v t⟫_ℝ| := by rw [hcons t]
      _ ≤ ‖ψ t‖ * ‖v t‖ := abs_real_inner_le_norm (ψ t) (v t)
      _ ≤ C * ‖v t‖ := mul_le_mul_of_nonneg_right (hC t ht) (norm_nonneg (v t))
  have hlim : Tendsto (fun t : ℝ ↦ C * ‖v t‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C)).mul (tendsto_zero_iff_norm_tendsto_zero.mp hv_top)
  have h0_le : |⟪ψ 0, v 0⟫_ℝ| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hle
  have h0 : ⟪ψ 0, v 0⟫_ℝ = 0 := abs_nonpos_iff.mp h0_le
  exact fun t ↦ (hcons t).trans h0

/-- Conversely, if `⟪ψ t, v t⟫_ℝ = 1` for all `t : ℝ` and `v t → 0` as `t → +∞`, then
`‖ψ t‖ → +∞` as `t → +∞`, so `ψ` is unbounded. -/
theorem adjoint_unit_pairing_unbounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v ψ : ℝ → H}
    (hpair : ∀ t : ℝ, ⟪ψ t, v t⟫_ℝ = 1)
    (hv_top : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ‖ψ t‖) atTop atTop := by
  have hv_pos : ∀ t : ℝ, 0 < ‖v t‖ := by
    intro t
    refine norm_pos_iff.mpr fun hv0 ↦ ?_
    have h1 := hpair t
    rw [hv0, inner_zero_right] at h1
    exact zero_ne_one h1
  have hge : ∀ t : ℝ, (‖v t‖)⁻¹ ≤ ‖ψ t‖ := by
    intro t
    have hcs : (1 : ℝ) ≤ ‖ψ t‖ * ‖v t‖ := by
      calc
        (1 : ℝ) = |⟪ψ t, v t⟫_ℝ| := by rw [hpair t, abs_one]
        _ ≤ ‖ψ t‖ * ‖v t‖ := abs_real_inner_le_norm (ψ t) (v t)
    exact (inv_le_iff_one_le_mul₀ (hv_pos t)).mpr hcs
  have hnorm_gt : Tendsto (fun t : ℝ ↦ ‖v t‖) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_zero_iff_norm_tendsto_zero.mp hv_top) (Filter.Eventually.of_forall hv_pos)
  have hinv : Tendsto (fun t : ℝ ↦ (‖v t‖)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hnorm_gt
  exact tendsto_atTop_mono hge hinv

private def prodToEuc2 : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p.1, p.2]
  invFun p := (p 0, p 1)
  left_inv p := rfl
  right_inv p := by
    ext i
    fin_cases i <;> rfl
  map_add' p q := by
    ext i
    fin_cases i <;> rfl
  map_smul' c p := by
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    have hpi : Continuous (fun p : ℝ × ℝ ↦ ![p.1, p.2]) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi
  continuous_invFun :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

/-- Concrete planar Duffing homoclinic system on `EuclideanSpace ℝ (Fin 2)` with explicit
symplectic adjoint solution `ψ(t) = (-(deriv u_h t 1), deriv u_h t 0)`: `ψ` is nonzero, solves
the exact adjoint ODE `ψ' = -(L t)† ψ`, decays to `0` as `t → ±∞`, and stays bounded, yet
`⟪ψ t, deriv u_h t⟫_ℝ = 0` identically rather than `1`. -/
theorem duffing_bounded_adjoint_orthogonal :
    let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ !₂[p 1, p 0 - p 0 ^ 3]
    let u_h : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      !₂[Real.sqrt 2 / Real.cosh t, -(Real.sqrt 2 * Real.sinh t) / Real.cosh t ^ 2]
    let L : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun t ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![EuclideanSpace.proj 1,
          (1 - 3 * (u_h t 0) ^ 2) • EuclideanSpace.proj 0])
    let ψ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[-(deriv u_h t 1), deriv u_h t 0]
    (∀ t : ℝ, HasDerivAt u_h (K (u_h t)) t) ∧
      Tendsto u_h atTop (𝓝 0) ∧
      Tendsto u_h atBot (𝓝 0) ∧
      u_h 0 ≠ 0 ∧
      (∀ t : ℝ, HasFDerivAt K (L t) (u_h t)) ∧
      (∀ t : ℝ, HasDerivAt ψ (-(L t).adjoint (ψ t)) t) ∧
      ψ 0 ≠ 0 ∧
      Tendsto ψ atTop (𝓝 0) ∧
      Tendsto ψ atBot (𝓝 0) ∧
      (∃ C : ℝ, ∀ t : ℝ, ‖ψ t‖ ≤ C) ∧
      (∀ t : ℝ, ⟪ψ t, deriv u_h t⟫_ℝ = 0) := by
  intro K u_h L ψ
  rcases duffing_tangent_not_in_kernel with ⟨hderiv0, htop0, hbot0, hK0, _, _⟩
  let K0 : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, p.1 - p.1 ^ 3)
  let L0 : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun p ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((1 - 3 * p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  let u_h0 : ℝ → ℝ × ℝ := fun t ↦
    (Real.sqrt 2 / Real.cosh t, -(Real.sqrt 2 * Real.sinh t) / Real.cosh t ^ 2)
  have hu_eq : u_h = fun t ↦ prodToEuc2 (u_h0 t) := by
    ext t i
    fin_cases i <;> rfl
  have hK_eq : K = fun p ↦ prodToEuc2 (K0 (prodToEuc2.symm p)) := by
    ext p i
    fin_cases i <;> rfl
  have hL_eq : ∀ t : ℝ, L t =
      prodToEuc2.toContinuousLinearMap.comp
        ((L0 (u_h0 t)).comp prodToEuc2.symm.toContinuousLinearMap) := by
    intro t
    ext w i
    fin_cases i
    · rfl
    · change (1 - 3 * (u_h t 0) ^ 2) * w 0 = (1 - 3 * (u_h0 t).1 ^ 2) * w 0
      rfl
  have hderiv : ∀ t : ℝ, HasDerivAt u_h (K (u_h t)) t := by
    intro t
    have hcomp := prodToEuc2.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hderiv0 t)
    change HasDerivAt (fun s ↦ prodToEuc2 (u_h0 s)) (prodToEuc2 (K0 (u_h0 t))) t at hcomp
    have hrhs : prodToEuc2 (K0 (u_h0 t)) = K (u_h t) := by
      rw [hK_eq, hu_eq]
      dsimp only
      rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [← hu_eq, hrhs] at hcomp
    exact hcomp
  have hzero_eq : prodToEuc2 ((0 : ℝ), (0 : ℝ)) = 0 := map_zero prodToEuc2
  have htop : Tendsto u_h atTop (𝓝 0) := by
    have hlim := prodToEuc2.continuous.continuousAt.tendsto.comp htop0
    change Tendsto (fun t ↦ prodToEuc2 (u_h0 t)) atTop (𝓝 (prodToEuc2 ((0 : ℝ), (0 : ℝ)))) at hlim
    rw [← hu_eq, hzero_eq] at hlim
    exact hlim
  have hbot : Tendsto u_h atBot (𝓝 0) := by
    have hlim := prodToEuc2.continuous.continuousAt.tendsto.comp hbot0
    change Tendsto (fun t ↦ prodToEuc2 (u_h0 t)) atBot (𝓝 (prodToEuc2 ((0 : ℝ), (0 : ℝ)))) at hlim
    rw [← hu_eq, hzero_eq] at hlim
    exact hlim
  have hu0 : u_h 0 ≠ 0 := by
    intro h0
    have hfst : u_h 0 0 = 0 := by rw [h0]; rfl
    change Real.sqrt 2 / Real.cosh 0 = 0 at hfst
    rw [Real.cosh_zero, div_one] at hfst
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hK_fderiv : ∀ t : ℝ, HasFDerivAt K (L t) (u_h t) := by
    intro t
    have hsymm : prodToEuc2.symm (u_h t) = u_h0 t := by
      rw [hu_eq, ContinuousLinearEquiv.symm_apply_apply]
    have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ K0 (prodToEuc2.symm p))
        ((L0 (u_h0 t)).comp prodToEuc2.symm.toContinuousLinearMap) (u_h t) := by
      have hk : HasFDerivAt K0 (L0 (u_h0 t)) (u_h0 t) := hK0 t
      rw [← hsymm] at hk
      exact hk.comp (u_h t) prodToEuc2.symm.toContinuousLinearMap.hasFDerivAt
    have h2 := prodToEuc2.toContinuousLinearMap.hasFDerivAt.comp (u_h t) h1
    change HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ prodToEuc2 (K0 (prodToEuc2.symm p)))
      (prodToEuc2.toContinuousLinearMap.comp
        ((L0 (u_h0 t)).comp prodToEuc2.symm.toContinuousLinearMap)) (u_h t) at h2
    rw [← hK_eq, ← hL_eq t] at h2
    exact h2
  have htan : ∀ t : ℝ, HasDerivAt (deriv u_h) (L t (deriv u_h t)) t := fun t ↦
    hasDerivAt_deriv_of_hasDerivAt_comp hderiv (hK_fderiv t)
  let rot : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![-EuclideanSpace.proj 1, EuclideanSpace.proj 0])
  have hrot_apply : ∀ v : EuclideanSpace ℝ (Fin 2), rot v = !₂[-(v 1), v 0] := by
    intro v
    ext i
    fin_cases i <;> rfl
  have hψ_eq : ψ = fun t ↦ rot (deriv u_h t) := funext fun t ↦ (hrot_apply (deriv u_h t)).symm
  have hadj_rot : ∀ t : ℝ, ∀ v : EuclideanSpace ℝ (Fin 2),
      rot (L t v) = -(L t).adjoint (rot v) := by
    intro t v
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, hrot_apply]
    have hLv0 : L t v 0 = v 1 := rfl
    have hLv1 : L t v 1 = (1 - 3 * (u_h t 0) ^ 2) * v 0 := rfl
    have hLw0 : L t w 0 = w 1 := rfl
    have hLw1 : L t w 1 = (1 - 3 * (u_h t 0) ^ 2) * w 0 := rfl
    change w 0 * -(L t v 1) + w 1 * L t v 0 = -(L t w 0 * -(v 1) + L t w 1 * v 0)
    rw [hLv0, hLv1, hLw0, hLw1]
    ring
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (-(L t).adjoint (ψ t)) t := by
    intro t
    have hc := rot.hasFDerivAt.comp_hasDerivAt t (htan t)
    change HasDerivAt (fun s ↦ rot (deriv u_h s)) (rot (L t (deriv u_h t))) t at hc
    rw [hadj_rot t (deriv u_h t)] at hc
    have hc2 : HasDerivAt ψ (-(L t).adjoint (rot (deriv u_h t))) t := by
      rwa [← hψ_eq] at hc
    have heval : rot (deriv u_h t) = ψ t := congrFun hψ_eq.symm t
    rwa [heval] at hc2
  have hψ0 : ψ 0 ≠ 0 := by
    intro h0
    have hfst : ψ 0 0 = 0 := by rw [h0]; rfl
    have hder0 : deriv u_h 0 = K (u_h 0) := (hderiv 0).deriv
    have hu0_val : u_h 0 = !₂[Real.sqrt 2, 0] := by
      ext i
      fin_cases i
      · change Real.sqrt 2 / Real.cosh 0 = Real.sqrt 2
        rw [Real.cosh_zero, div_one]
      · change -(Real.sqrt 2 * Real.sinh 0) / Real.cosh 0 ^ 2 = 0
        rw [Real.sinh_zero, mul_zero, neg_zero, zero_div]
    have hK0_val : K (u_h 0) 1 = Real.sqrt 2 - Real.sqrt 2 ^ 3 := by
      rw [hu0_val]
      rfl
    have hψ0_0 : ψ 0 0 = -(deriv u_h 0 1) := rfl
    rw [hder0, hK0_val] at hψ0_0
    rw [hψ0_0] at hfst
    have hpow3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      rw [pow_succ, Real.sq_sqrt (by norm_num)]
    rw [hpow3] at hfst
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hcont_K : Continuous K := by
    have heq : K = fun p ↦ !₂[p 1, p 0 - p 0 ^ 3] := rfl
    rw [heq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    · have hp0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      exact hp0.sub (hp0.pow 3)
  have hK_zero : K 0 = 0 := by
    ext i
    fin_cases i
    · rfl
    · change (0 : ℝ) - 0 ^ 3 = 0; norm_num
  have hdu_top : Tendsto (deriv u_h) atTop (𝓝 0) := by
    have heq : deriv u_h = fun t ↦ K (u_h t) := funext fun t ↦ (hderiv t).deriv
    rw [heq, ← hK_zero]
    exact hcont_K.continuousAt.tendsto.comp htop
  have hdu_bot : Tendsto (deriv u_h) atBot (𝓝 0) := by
    have heq : deriv u_h = fun t ↦ K (u_h t) := funext fun t ↦ (hderiv t).deriv
    rw [heq, ← hK_zero]
    exact hcont_K.continuousAt.tendsto.comp hbot
  have hψ_top : Tendsto ψ atTop (𝓝 0) := by
    have h0 : rot 0 = 0 := map_zero rot
    simpa only [hψ_eq, Function.comp_def, h0] using rot.continuous.continuousAt.tendsto.comp hdu_top
  have hψ_bot : Tendsto ψ atBot (𝓝 0) := by
    have h0 : rot 0 = 0 := map_zero rot
    simpa only [hψ_eq, Function.comp_def, h0] using rot.continuous.continuousAt.tendsto.comp hdu_bot
  have hψ_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖ψ t‖ ≤ C := by
    have hsc : ∀ t : ℝ, |Real.sinh t| ≤ Real.cosh t := fun t ↦ by
      rw [abs_le, Real.sinh_eq, Real.cosh_eq]
      constructor <;> linarith [Real.exp_pos t, Real.exp_pos (-t)]
    have hcosh_ge : ∀ t : ℝ, 1 ≤ Real.cosh t := Real.one_le_cosh
    have hu_b0 : ∀ t : ℝ, |u_h t 0| ≤ Real.sqrt 2 := fun t ↦ by
      change |Real.sqrt 2 / Real.cosh t| ≤ Real.sqrt 2
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
        abs_of_pos (Real.cosh_pos t)]
      exact div_le_self (Real.sqrt_nonneg 2) (hcosh_ge t)
    have hu_b1 : ∀ t : ℝ, |u_h t 1| ≤ Real.sqrt 2 := fun t ↦ by
      change |-(Real.sqrt 2 * Real.sinh t) / Real.cosh t ^ 2| ≤ Real.sqrt 2
      rw [abs_div, abs_neg, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
        abs_pow, abs_of_pos (Real.cosh_pos t)]
      calc
        Real.sqrt 2 * |Real.sinh t| / Real.cosh t ^ 2
            ≤ Real.sqrt 2 * Real.cosh t / Real.cosh t ^ 2 := by gcongr; exact hsc t
        _ = Real.sqrt 2 / Real.cosh t := by
            rw [sq, mul_div_mul_right _ _ (Real.cosh_pos t).ne']
        _ ≤ Real.sqrt 2 := div_le_self (Real.sqrt_nonneg 2) (hcosh_ge t)
    refine ⟨Real.sqrt 2 + 2 * Real.sqrt 2 + Real.sqrt 2, fun t ↦ ?_⟩
    have hder : deriv u_h t = K (u_h t) := (hderiv t).deriv
    have hψ_comp0 : |ψ t 0| ≤ Real.sqrt 2 + 2 * Real.sqrt 2 := by
      have e0 : ψ t 0 = -(u_h t 0 - u_h t 0 ^ 3) := by
        change -(deriv u_h t 1) = -(u_h t 0 - u_h t 0 ^ 3)
        rw [hder]
        rfl
      have hpow : |u_h t 0 ^ 3| ≤ 2 * Real.sqrt 2 := by
        rw [abs_pow]
        calc
          |u_h t 0| ^ 3 ≤ Real.sqrt 2 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hu_b0 t) 3
          _ = 2 * Real.sqrt 2 := by rw [pow_succ, Real.sq_sqrt (by norm_num)]
      rw [e0, abs_neg]
      calc
        |u_h t 0 - u_h t 0 ^ 3| ≤ |u_h t 0| + |u_h t 0 ^ 3| := abs_sub _ _
        _ ≤ Real.sqrt 2 + 2 * Real.sqrt 2 := add_le_add (hu_b0 t) hpow
    have hψ_comp1 : |ψ t 1| ≤ Real.sqrt 2 := by
      have e1 : ψ t 1 = u_h t 1 := by
        change deriv u_h t 0 = u_h t 1
        rw [hder]
        rfl
      rw [e1]
      exact hu_b1 t
    have hsq : ‖ψ t‖ ^ 2 ≤ (Real.sqrt 2 + 2 * Real.sqrt 2 + Real.sqrt 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h0sq : ψ t 0 ^ 2 ≤ (Real.sqrt 2 + 2 * Real.sqrt 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hψ_comp0 2
      have h1sq : ψ t 1 ^ 2 ≤ Real.sqrt 2 ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hψ_comp1 2
      nlinarith [Real.sqrt_nonneg 2]
    exact le_of_sq_le_sq hsq (by positivity)
  have horth : ∀ t : ℝ, ⟪ψ t, deriv u_h t⟫_ℝ = 0 := by
    intro t
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    have e0 : ψ t 0 = -(deriv u_h t 1) := rfl
    have e1 : ψ t 1 = deriv u_h t 0 := rfl
    rw [e0, e1]
    ring
  exact ⟨hderiv, htop, hbot, hu0, hK_fderiv, hψ_deriv, hψ0, hψ_top, hψ_bot, hψ_bdd, horth⟩

/-- Infinite-dimensional `KSHilbert L` impossibility theorem: for any `C¹`/`C⁴` `L`-periodic
linearized and adjoint KS solutions `v` and `ψ` in `KSHilbert L`, if `ψ` is bounded on `[0, ∞)`
and `v t → 0` in `KSHilbert L` as `t → +∞`, then `⟪ψ t, v t⟫_ℝ = 0` for all `t : ℝ`. -/
theorem ks_bounded_adjoint_tangent_eq_zero (L : ℝ) [Fact (0 < L)]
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
    (hψ_bdd : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖ψ t‖ ≤ C)
    (hv_top : Tendsto v atTop (𝓝 0)) :
    ∀ t : ℝ, ⟪ψ t, v t⟫_ℝ = 0 :=
  inner_bounded_adjoint_tangent_eq_zero
    (ks_adjoint_inner_eq_const_L2 L hu hu_per hv_reg hv_per hψ_reg hψ_per
      v ψ hv_eq hψ_eq hv_deriv hψ_deriv)
    hψ_bdd hv_top

/-- Corollary for a homoclinic curve `U : ℝ → KSHilbert L` whose time derivative `deriv U` solves
the linearized KS equation and decays to `0` in `KSHilbert L` as `t → +∞`: any bounded adjoint
solution `ψ` satisfies `⟪ψ t, deriv U t⟫_ℝ = 0` for all `t : ℝ`. -/
theorem ks_bounded_adjoint_homoclinic_deriv_eq_zero (L : ℝ) [Fact (0 < L)]
    {u_h v_fun ψ_fun : ℝ → ℝ → ℝ}
    (hu : ∀ t, ContDiff ℝ 1 (u_h t)) (hu_per : ∀ t, Periodic (u_h t) L)
    (hv_reg : ∀ t, ContDiff ℝ 4 (v_fun t)) (hv_per : ∀ t, Periodic (v_fun t) L)
    (hψ_reg : ∀ t, ContDiff ℝ 4 (ψ_fun t)) (hψ_per : ∀ t, Periodic (ψ_fun t) L)
    (U v ψ : ℝ → KSHilbert L)
    (hU_deriv : ∀ t, HasDerivAt U (v t) t)
    (hv_eq : ∀ t, v t = toKSHilbert L (v_fun t) (hv_reg t).continuous (hv_per t))
    (hψ_eq : ∀ t, ψ t = toKSHilbert L (ψ_fun t) (hψ_reg t).continuous (hψ_per t))
    (hv_deriv : ∀ t, HasDerivAt v
      (toKSHilbert L (ksLin (u_h t) (v_fun t))
        (continuous_ksLin (hu t) (hv_reg t)) (ksLin_periodic (hu_per t) (hv_per t))) t)
    (hψ_deriv : ∀ t, HasDerivAt ψ
      (-toKSHilbert L (ksAdjoint (u_h t) (ψ_fun t))
        (continuous_ksAdjoint (hu t).continuous (hψ_reg t))
        (ksAdjoint_periodic (hu_per t) (hψ_per t))) t)
    (hψ_bdd : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖ψ t‖ ≤ C)
    (hU_top : Tendsto (deriv U) atTop (𝓝 0)) :
    ∀ t : ℝ, ⟪ψ t, deriv U t⟫_ℝ = 0 := by
  have hv_eq_deriv : deriv U = v := funext fun t ↦ (hU_deriv t).deriv
  have hv_top : Tendsto v atTop (𝓝 0) := by rwa [← hv_eq_deriv]
  intro t
  rw [hv_eq_deriv]
  exact ks_bounded_adjoint_tangent_eq_zero L hu hu_per hv_reg hv_per hψ_reg hψ_per
    v ψ hv_eq hψ_eq hv_deriv hψ_deriv hψ_bdd hv_top t

end BoundedAdjoint

/-! ### 3. Zero-Frequency Periodic Melnikov Counterexample -/

section PeriodicMelnikovOmegaZero

private lemma tendsto_inv_cosh_atTop :
    Tendsto (fun t : ℝ ↦ (Real.cosh t)⁻¹) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ 2 / Real.exp t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_exp_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
    (fun t ↦ (inv_pos.mpr (Real.cosh_pos t)).le) (fun t ↦ ?_)
  have hle : Real.exp t / 2 ≤ Real.cosh t := by
    rw [Real.cosh_eq]
    linarith [(Real.exp_pos (-t)).le]
  calc
    (Real.cosh t)⁻¹ ≤ (Real.exp t / 2)⁻¹ := inv_anti₀ (by positivity) hle
    _ = 2 / Real.exp t := by rw [inv_div]

private lemma tendsto_inv_cosh_atBot :
    Tendsto (fun t : ℝ ↦ (Real.cosh t)⁻¹) atBot (𝓝 0) := by
  have heq : (fun t : ℝ ↦ (Real.cosh (-t))⁻¹) = fun t : ℝ ↦ (Real.cosh t)⁻¹ := by
    ext t
    rw [Real.cosh_neg]
  rw [← heq]
  exact tendsto_inv_cosh_atTop.comp tendsto_neg_atBot_atTop

private lemma integral_inv_cosh :
    Integrable (fun t : ℝ ↦ (Real.cosh t)⁻¹) ∧ ∫ t : ℝ, (Real.cosh t)⁻¹ = Real.pi := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.arctan (Real.sinh s)) (Real.cosh t)⁻¹ t := by
    intro t
    have hcomp := (Real.hasDerivAt_arctan (Real.sinh t)).comp t (Real.hasDerivAt_sinh t)
    have hcs : 1 + Real.sinh t ^ 2 = Real.cosh t ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq t]
    refine hcomp.congr_deriv ?_
    rw [hcs, one_div, sq, mul_inv, mul_assoc, inv_mul_cancel₀ (Real.cosh_pos t).ne', mul_one]
  have hsinh_top : Tendsto Real.sinh atTop atTop := by
    have heq : Real.sinh = fun t : ℝ ↦ (Real.exp t - Real.exp (-t)) * (2 : ℝ)⁻¹ := by
      ext t
      rw [Real.sinh_eq, div_eq_mul_inv]
    rw [heq]
    have hsub : Tendsto (fun t : ℝ ↦ Real.exp t - Real.exp (-t)) atTop atTop := by
      simpa only [sub_eq_add_neg] using
        Real.tendsto_exp_atTop.atTop_add Real.tendsto_exp_neg_atTop_nhds_zero.neg
    exact hsub.atTop_mul_const (by norm_num)
  have hsinh_bot : Tendsto Real.sinh atBot atBot := by
    have heq : Real.sinh = fun t : ℝ ↦ -Real.sinh (-t) := by
      ext t
      rw [Real.sinh_neg, neg_neg]
    rw [heq]
    exact tendsto_neg_atTop_atBot.comp (hsinh_top.comp tendsto_neg_atBot_atTop)
  have htop : Tendsto (fun t : ℝ ↦ Real.arctan (Real.sinh t)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hsinh_top
  have hbot : Tendsto (fun t : ℝ ↦ Real.arctan (Real.sinh t)) atBot (𝓝 (-(Real.pi / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hsinh_bot
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ (Real.cosh t)⁻¹) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (g := fun t : ℝ ↦ Real.arctan (Real.sinh t))
      (g' := fun t : ℝ ↦ (Real.cosh t)⁻¹) (fun t _ ↦ hderiv t)
      (fun t _ ↦ (inv_pos.mpr (Real.cosh_pos t)).le) htop
  have hint_Iio : IntegrableOn (fun t : ℝ ↦ (Real.cosh t)⁻¹) (Iio 0) := by
    have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) := by
      ext x
      simp
    have hcomp : ((fun t : ℝ ↦ (Real.cosh t)⁻¹) ∘ Neg.neg) =
        fun t : ℝ ↦ (Real.cosh t)⁻¹ := by
      ext t
      simp [Real.cosh_neg]
    have hint_pre :=
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).mpr hint_Ioi
    rwa [hpre, hcomp] at hint_pre
  have hint_Iic : IntegrableOn (fun t : ℝ ↦ (Real.cosh t)⁻¹) (Iic 0) :=
    hint_Iio.congr_set_ae Iio_ae_eq_Iic.symm
  have hint : Integrable (fun t : ℝ ↦ (Real.cosh t)⁻¹) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_Iic.union hint_Ioi
  refine ⟨hint, ?_⟩
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]
  ring

private lemma continuous_forcing22 :
    Continuous (fun x : ℝ ↦ Real.sin (2 * Real.pi / 22 * x)) :=
  Real.continuous_sin.comp (continuous_const.mul continuous_id)

private lemma periodic_forcing22 :
    Periodic (fun x : ℝ ↦ Real.sin (2 * Real.pi / 22 * x)) 22 := by
  intro x
  simp only [mul_add]
  rw [show (2 * Real.pi / 22 * 22 : ℝ) = 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- Counterexample showing that `A^2 + B^2 ≠ 0` does not imply simple zeros of the periodic
Melnikov integral `M(t₀)` without excluding `ω = 0`: on `KSHilbert 22` with spatial forcing
`G(x) = sin(2π x / 22)` and decaying adjoint curve `ψ(t, x) = sech(t) G(x)` at `ω = 0`, one has
`A > 0` and `B = 0` (so `A^2 + B^2 ≠ 0`), yet `M(t₀) = A ≠ 0` and `deriv M t₀ = 0` for every
`t₀ : ℝ`. -/
theorem periodicMelnikov_omega_zero_counterexample :
    let _ : Fact ((0 : ℝ) < 22) := ⟨by norm_num⟩
    let G : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi / 22 * x)
    let g : KSHilbert 22 :=
      toKSHilbert 22 G (Real.continuous_sin.comp (continuous_const.mul continuous_id))
        (by
          intro x
          dsimp only [G]
          rw [mul_add, show (2 * Real.pi / 22 * 22 : ℝ) = 2 * Real.pi by ring,
            Real.sin_add_two_pi])
    let ψ_fn : ℝ → ℝ → ℝ := fun t x ↦ (Real.cosh t)⁻¹ * G x
    let ψ : ℝ → KSHilbert 22 := fun t ↦
      toKSHilbert 22 (ψ_fn t)
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
        (by
          intro x
          simp only [ψ_fn, G]
          rw [mul_add, show (2 * Real.pi / 22 * 22 : ℝ) = 2 * Real.pi by ring,
            Real.sin_add_two_pi])
    let ω : ℝ := 0
    let A : ℝ := ∫ t : ℝ, Real.cos (ω * t) * ⟪ψ t, g⟫_ℝ
    let B : ℝ := -∫ t : ℝ, Real.sin (ω * t) * ⟪ψ t, g⟫_ℝ
    let M : ℝ → ℝ := fun t₀ ↦ ∫ t : ℝ, ⟪ψ t, Real.cos (ω * (t + t₀)) • g⟫_ℝ
    0 < A ∧ B = 0 ∧ A ^ 2 + B ^ 2 ≠ 0 ∧
      Tendsto ψ atTop (𝓝 0) ∧ Tendsto ψ atBot (𝓝 0) ∧
      (∀ t₀ : ℝ, M t₀ = A ∧ M t₀ ≠ 0 ∧ deriv M t₀ = 0) := by
  intro _ G g ψ_fn ψ ω A B M
  have hψ_smul : ∀ t : ℝ, ψ t = (Real.cosh t)⁻¹ • g := fun t ↦
    toKSHilbert_smul 22 (Real.cosh t)⁻¹ continuous_forcing22 periodic_forcing22
  have hinner_psi : ∀ t : ℝ, ⟪ψ t, g⟫_ℝ = (Real.cosh t)⁻¹ * ⟪g, g⟫_ℝ := fun t ↦ by
    rw [hψ_smul t, inner_smul_left, conj_trivial]
  have hgg_pos : 0 < ⟪g, g⟫_ℝ := by
    rw [inner_toKSHilbert_eq_integral 22 continuous_forcing22 periodic_forcing22
      continuous_forcing22 periodic_forcing22]
    refine intervalIntegral.integral_pos (by norm_num)
      (continuous_forcing22.mul continuous_forcing22).continuousOn
      (fun x _ ↦ mul_self_nonneg (G x)) ⟨11 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hG : G (11 / 2) = 1 := by
      change Real.sin (2 * Real.pi / 22 * (11 / 2)) = 1
      rw [show (2 * Real.pi / 22 * (11 / 2) : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    change 0 < G (11 / 2) * G (11 / 2)
    rw [hG, mul_one]
    norm_num
  have hA_val : A = Real.pi * ⟪g, g⟫_ℝ := by
    have hfun : (fun t : ℝ ↦ Real.cos (ω * t) * ⟪ψ t, g⟫_ℝ) =
        fun t : ℝ ↦ (Real.cosh t)⁻¹ * ⟪g, g⟫_ℝ := by
      ext t
      simp only [ω, zero_mul, Real.cos_zero, one_mul, hinner_psi t]
    change ∫ t : ℝ, Real.cos (ω * t) * ⟪ψ t, g⟫_ℝ = Real.pi * ⟪g, g⟫_ℝ
    rw [hfun, integral_mul_const, integral_inv_cosh.2]
  have hA_pos : 0 < A := by
    rw [hA_val]
    exact mul_pos Real.pi_pos hgg_pos
  have hB_zero : B = 0 := by
    have hfun : (fun t : ℝ ↦ Real.sin (ω * t) * ⟪ψ t, g⟫_ℝ) = fun _ ↦ 0 := by
      ext t
      simp [ω]
    change -∫ t : ℝ, Real.sin (ω * t) * ⟪ψ t, g⟫_ℝ = 0
    rw [hfun, integral_zero, neg_zero]
  have hAB_ne : A ^ 2 + B ^ 2 ≠ 0 := by
    rw [hB_zero, zero_pow two_ne_zero, add_zero]
    exact pow_ne_zero 2 hA_pos.ne'
  have hψ_top : Tendsto ψ atTop (𝓝 0) := by
    have heq : ψ = fun t : ℝ ↦ (Real.cosh t)⁻¹ • g := funext hψ_smul
    rw [heq]
    simpa only [zero_smul] using tendsto_inv_cosh_atTop.smul_const g
  have hψ_bot : Tendsto ψ atBot (𝓝 0) := by
    have heq : ψ = fun t : ℝ ↦ (Real.cosh t)⁻¹ • g := funext hψ_smul
    rw [heq]
    simpa only [zero_smul] using tendsto_inv_cosh_atBot.smul_const g
  have hM_eq : ∀ t₀ : ℝ, M t₀ = A := fun t₀ ↦ by
    have hfun : (fun t : ℝ ↦ ⟪ψ t, Real.cos (ω * (t + t₀)) • g⟫_ℝ) =
        fun t : ℝ ↦ Real.cos (ω * t) * ⟪ψ t, g⟫_ℝ := by
      ext t
      simp only [ω, zero_mul, Real.cos_zero, one_smul, one_mul]
    change ∫ t : ℝ, ⟪ψ t, Real.cos (ω * (t + t₀)) • g⟫_ℝ =
      ∫ t : ℝ, Real.cos (ω * t) * ⟪ψ t, g⟫_ℝ
    rw [hfun]
  have hM_fun : M = fun _ : ℝ ↦ A := funext hM_eq
  refine ⟨hA_pos, hB_zero, hAB_ne, hψ_top, hψ_bot, fun t₀ ↦ ?_⟩
  refine ⟨hM_eq t₀, ?_, ?_⟩
  · rw [hM_eq t₀]
    exact hA_pos.ne'
  · rw [hM_fun, deriv_const]

end PeriodicMelnikovOmegaZero

/-! ### 4. Complex Fourier Galerkin Transpose Counterexample -/

section GalerkinTranspose

private def fin3EquivMode1 : Fin 3 ≃ GalerkinMode 1 where
  toFun := ![⟨-1, by omega⟩, 0, ⟨1, by omega⟩]
  invFun k := if k.1 = -1 then 0 else if k.1 = 0 then 1 else 2
  left_inv i := by
    fin_cases i <;> rfl
  right_inv k := by
    obtain ⟨v, hv1, hv2⟩ := k
    interval_cases v <;> rfl

private lemma sum_galerkinMode_one (f : GalerkinMode 1 → ℂ) :
    ∑ k : GalerkinMode 1, f k =
      f ⟨-1, by omega⟩ + f (0 : GalerkinMode 1) + f ⟨1, by omega⟩ := by
  rw [← Fintype.sum_equiv fin3EquivMode1 (fun i ↦ f (fin3EquivMode1 i)) f (fun _ ↦ rfl),
    Fin.sum_univ_three]
  rfl

private lemma hasDerivAt_galerkinInner {L : ℝ} {N : ℕ} {v ψ : ℝ → GalerkinState N}
    {v' ψ' : GalerkinState N} {t : ℝ}
    (hv : HasDerivAt v v' t) (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun s : ℝ ↦ galerkinInner L (ψ s) (v s))
      (galerkinInner L ψ' (v t) + galerkinInner L (ψ t) v') t := by
  have hv_k : ∀ k : GalerkinMode N, HasDerivAt (fun s : ℝ ↦ v s k) (v' k) t := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : GalerkinMode N ↦ ℂ)
      k).hasFDerivAt.comp_hasDerivAt t hv
  have hψ_k : ∀ k : GalerkinMode N, HasDerivAt (fun s : ℝ ↦ ψ s k) (ψ' k) t := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : GalerkinMode N ↦ ℂ)
      k).hasFDerivAt.comp_hasDerivAt t hψ
  have hterm : ∀ k : GalerkinMode N,
      HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (ψ s k) * v s k)
        (starRingEnd ℂ (ψ' k) * v t k + starRingEnd ℂ (ψ t k) * v' k) t := fun k ↦
    (hψ_k k).star.mul (hv_k k)
  have hsum :
      HasDerivAt (fun s : ℝ ↦ ∑ k : GalerkinMode N, starRingEnd ℂ (ψ s k) * v s k)
        (∑ k : GalerkinMode N, (starRingEnd ℂ (ψ' k) * v t k + starRingEnd ℂ (ψ t k) * v' k))
        t := by
    convert HasDerivAt.sum fun k _ ↦ hterm k using 1
    ext s
    simp
  have hinner := hsum.const_mul (L : ℂ)
  have heq : (fun s : ℝ ↦ (L : ℂ) * ∑ k : GalerkinMode N, starRingEnd ℂ (ψ s k) * v s k) =
      fun s : ℝ ↦ galerkinInner L (ψ s) (v s) := by
    ext s
    exact (galerkinInner_def L (ψ s) (v s)).symm
  have hd_eq :
      (L : ℂ) * ∑ k : GalerkinMode N,
          (starRingEnd ℂ (ψ' k) * v t k + starRingEnd ℂ (ψ t k) * v' k) =
        galerkinInner L ψ' (v t) + galerkinInner L (ψ t) v' := by
    rw [Finset.sum_add_distrib, mul_add, ← galerkinInner_def, ← galerkinInner_def]
  rw [heq, hd_eq] at hinner
  exact hinner

private lemma isRealModes_a_h1 :
    IsRealModes (fun k : GalerkinMode 1 ↦ if k.1 = 0 then (0 : ℂ) else 1) := by
  rw [isRealModes_iff]
  intro k
  obtain ⟨v, hv1, hv2⟩ := k
  interval_cases v
  · simp [galerkinMode_val_neg]
  · simp [galerkinMode_val_neg]
  · simp [galerkinMode_val_neg]

private lemma isRealModes_psi0 :
    IsRealModes (fun k : GalerkinMode 1 ↦
      if k.1 = 1 then -Complex.I / 2 else if k.1 = -1 then Complex.I / 2 else 0) := by
  rw [isRealModes_iff]
  intro k
  obtain ⟨v, hv1, hv2⟩ := k
  interval_cases v
  · simp [galerkinMode_val_neg, Complex.conj_I, map_ofNat]
  · simp [galerkinMode_val_neg]
  · simp [galerkinMode_val_neg, Complex.conj_I, map_ofNat]

private lemma isRealModes_v0 :
    IsRealModes (fun k : GalerkinMode 1 ↦ if k.1 = 0 then (1 : ℂ) else 0) := by
  rw [isRealModes_iff]
  intro k
  obtain ⟨v, hv1, hv2⟩ := k
  interval_cases v
  · simp [galerkinMode_val_neg]
  · simp [galerkinMode_val_neg]
  · simp [galerkinMode_val_neg]

private lemma galerkin_jv_m1 (a_h v₀ : GalerkinState 1)
    (ha : a_h = fun k ↦ if k.1 = 0 then 0 else 1)
    (hv : v₀ = fun k ↦ if k.1 = 0 then 1 else 0) :
    galerkinJacobian (2 * Real.pi) 1 a_h v₀ ⟨-1, by omega⟩ = Complex.I := by
  subst ha; subst hv
  have hq : (waveNumber (2 * Real.pi) : ℂ) = 1 := by
    rw [waveNumber_def]
    simp only [div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero), Complex.ofReal_one]
  rw [galerkinJacobian_apply, hq, sum_galerkinMode_one]
  simp only [galerkinMode_val_zero, Int.cast_neg, Int.cast_one, one_pow, mul_one, even_two,
    Even.neg_pow, sub_self]
  norm_num

private lemma galerkin_jv_0 (a_h v₀ : GalerkinState 1) :
    galerkinJacobian (2 * Real.pi) 1 a_h v₀ 0 = 0 := by
  rw [galerkinJacobian_apply]
  simp [galerkinMode_val_zero]

private lemma galerkin_jv_p1 (a_h v₀ : GalerkinState 1)
    (ha : a_h = fun k ↦ if k.1 = 0 then 0 else 1)
    (hv : v₀ = fun k ↦ if k.1 = 0 then 1 else 0) :
    galerkinJacobian (2 * Real.pi) 1 a_h v₀ ⟨1, by omega⟩ = -Complex.I := by
  subst ha; subst hv
  have hq : (waveNumber (2 * Real.pi) : ℂ) = 1 := by
    rw [waveNumber_def]
    simp only [div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero), Complex.ofReal_one]
  rw [galerkinJacobian_apply, hq, sum_galerkinMode_one]
  simp only [galerkinMode_val_zero, Int.cast_one, one_pow, mul_one, sub_self]
  norm_num

private lemma galerkin_inner_jv (a_h ψ₀ v₀ : GalerkinState 1)
    (ha : a_h = fun k ↦ if k.1 = 0 then 0 else 1)
    (hψ : ψ₀ = fun k ↦ if k.1 = 1 then -Complex.I / 2 else if k.1 = -1 then Complex.I / 2 else 0)
    (hv : v₀ = fun k ↦ if k.1 = 0 then 1 else 0) :
    galerkinInner (2 * Real.pi) ψ₀ (galerkinJacobian (2 * Real.pi) 1 a_h v₀) = 2 * Real.pi := by
  rw [galerkinInner_def, sum_galerkinMode_one, galerkin_jv_m1 a_h v₀ ha hv,
    galerkin_jv_0 a_h v₀, galerkin_jv_p1 a_h v₀ ha hv]
  subst hψ
  have hψ_m1 : starRingEnd ℂ
      (if (⟨-1, by omega⟩ : GalerkinMode 1).1 = 1 then -Complex.I / 2 else
        if (⟨-1, by omega⟩ : GalerkinMode 1).1 = -1 then Complex.I / 2 else 0) =
      -Complex.I / 2 := by
    simp [map_div₀, Complex.conj_I, map_ofNat]
  have hψ_0 : starRingEnd ℂ
      (if (0 : GalerkinMode 1).1 = 1 then -Complex.I / 2 else
        if (0 : GalerkinMode 1).1 = -1 then Complex.I / 2 else 0) = 0 := by
    rw [galerkinMode_val_zero]
    simp
  have hψ_p1 : starRingEnd ℂ
      (if (⟨1, by omega⟩ : GalerkinMode 1).1 = 1 then -Complex.I / 2 else
        if (⟨1, by omega⟩ : GalerkinMode 1).1 = -1 then Complex.I / 2 else 0) =
      Complex.I / 2 := by
    simp [map_div₀, Complex.conj_I, map_ofNat]
  dsimp only
  rw [hψ_m1, hψ_0, hψ_p1]
  have hsum1 : (-Complex.I / 2) * Complex.I + 0 * 0 + (Complex.I / 2) * (-Complex.I) = 1 := by
    calc
      (-Complex.I / 2) * Complex.I + 0 * 0 + (Complex.I / 2) * (-Complex.I)
          = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I]; norm_num
  rw [hsum1, mul_one]
  push_cast
  ring

private lemma galerkin_jt_0 (a_h ψ₀ : GalerkinState 1)
    (ha : a_h = fun k ↦ if k.1 = 0 then 0 else 1)
    (hψ : ψ₀ = fun k ↦
      if k.1 = 1 then -Complex.I / 2 else if k.1 = -1 then Complex.I / 2 else 0) :
    galerkinJacobianTranspose (2 * Real.pi) 1 a_h ψ₀ 0 = -1 := by
  subst ha; subst hψ
  have hq : (waveNumber (2 * Real.pi) : ℂ) = 1 := by
    rw [waveNumber_def]
    simp only [div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero), Complex.ofReal_one]
  rw [galerkinJacobianTranspose_apply, hq, sum_galerkinMode_one]
  simp only [galerkinMode_val_zero, Int.cast_zero, zero_pow two_ne_zero, zero_mul, sub_self,
    zero_sub, Int.cast_neg, Int.cast_one, mul_one]
  norm_num
  calc
    Complex.I * (-(Complex.I / 2) + -Complex.I / 2) = -(Complex.I * Complex.I) := by ring
    _ = 1 := by rw [Complex.I_mul_I]; norm_num

private lemma galerkin_inner_jt (a_h ψ₀ v₀ : GalerkinState 1)
    (ha : a_h = fun k ↦ if k.1 = 0 then 0 else 1)
    (hψ : ψ₀ = fun k ↦ if k.1 = 1 then -Complex.I / 2 else if k.1 = -1 then Complex.I / 2 else 0)
    (hv : v₀ = fun k ↦ if k.1 = 0 then 1 else 0) :
    galerkinInner (2 * Real.pi) (galerkinJacobianTranspose (2 * Real.pi) 1 a_h ψ₀) v₀ =
      -(2 * Real.pi) := by
  rw [galerkinInner_def, sum_galerkinMode_one, galerkin_jt_0 a_h ψ₀ ha hψ]
  subst hv
  have hv_m1 : (if (⟨-1, by omega⟩ : GalerkinMode 1).1 = 0 then (1 : ℂ) else 0) = 0 := by
    norm_num
  have hv_0 : (if (0 : GalerkinMode 1).1 = 0 then (1 : ℂ) else 0) = 1 := by
    rw [galerkinMode_val_zero]
    norm_num
  have hv_p1 : (if (⟨1, by omega⟩ : GalerkinMode 1).1 = 0 then (1 : ℂ) else 0) = 0 := by
    norm_num
  dsimp only
  rw [hv_m1, hv_0, hv_p1]
  simp only [map_neg, map_one, mul_zero, zero_add, add_zero, mul_one]
  push_cast
  ring

private lemma galerkin_forall_jt (L : ℝ) (a_h ψ₀ v₀ : GalerkinState 1)
    (hinner_Jv : galerkinInner L ψ₀ (galerkinJacobian L 1 a_h v₀) = 2 * Real.pi)
    (hinner_JT : galerkinInner L (galerkinJacobianTranspose L 1 a_h ψ₀) v₀ = -(2 * Real.pi))
    (v ψ : ℝ → GalerkinState 1) (hv0 : v 0 = v₀) (hψ0 : ψ 0 = ψ₀)
    (hv : HasDerivAt v (galerkinJacobian L 1 a_h (v 0)) 0)
    (hψ : HasDerivAt ψ (-galerkinJacobianTranspose L 1 a_h (ψ 0)) 0) :
    HasDerivAt (fun t ↦ galerkinInner L (ψ t) (v t)) (4 * Real.pi) 0 := by
  refine (hasDerivAt_galerkinInner (L := L) hv hψ).congr_deriv ?_
  rw [hv0, hψ0, galerkinInner_neg_left, hinner_JT, hinner_Jv]
  ring

private lemma galerkin_forall_adj (L : ℝ) (a_h : GalerkinState 1)
    (v ψ : ℝ → GalerkinState 1)
    (hv : HasDerivAt v (galerkinJacobian L 1 a_h (v 0)) 0)
    (hψ : HasDerivAt ψ (-galerkinJacobianAdjoint L 1 a_h (ψ 0)) 0) :
    HasDerivAt (fun t ↦ galerkinInner L (ψ t) (v t)) 0 0 :=
  hasDerivAt_galerkinInner_of_adjoint (a_h := fun _ ↦ a_h) hv hψ

private lemma isRealModes_real_smul {N : ℕ} (t : ℝ) {a : GalerkinState N} (ha : IsRealModes a) :
    IsRealModes (t • a) := by
  intro k
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, ha k]

private lemma galerkinInner_real_smul_left (L : ℝ) {N : ℕ} (t : ℝ) (ψ v : GalerkinState N) :
    galerkinInner L (t • ψ) v = (t : ℂ) * galerkinInner L ψ v := by
  simp only [galerkinInner_def, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
    mul_assoc, ← Finset.mul_sum]
  ring

private lemma galerkinInner_real_smul_right (L : ℝ) {N : ℕ} (t : ℝ) (ψ v : GalerkinState N) :
    galerkinInner L ψ (t • v) = (t : ℂ) * galerkinInner L ψ v := by
  simp only [galerkinInner_def, Pi.smul_apply, Complex.real_smul]
  have hsum :
      (∑ k : GalerkinMode N, starRingEnd ℂ (ψ k) * ((t : ℂ) * v k)) =
        (t : ℂ) * ∑ k : GalerkinMode N, starRingEnd ℂ (ψ k) * v k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  ring

private lemma waveNumber_two_pi : (waveNumber (2 * Real.pi) : ℂ) = 1 := by
  rw [waveNumber_def]
  simp only [div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero), Complex.ofReal_one]

private lemma isRealModes_jv0 (a_h v₀ : GalerkinState 1)
    (ha : a_h = fun k ↦ if k.1 = 0 then 0 else 1)
    (hv : v₀ = fun k ↦ if k.1 = 0 then 1 else 0) :
    IsRealModes (galerkinJacobian (2 * Real.pi) 1 a_h v₀) := by
  rw [isRealModes_iff]
  intro k
  obtain ⟨v, hv1, hv2⟩ := k
  interval_cases v
  · have hneg : -(⟨-1, by omega⟩ : GalerkinMode 1) = ⟨1, by omega⟩ := by ext; rfl
    rw [hneg, galerkin_jv_p1 a_h v₀ ha hv, galerkin_jv_m1 a_h v₀ ha hv, Complex.conj_I]
  · have h0 : (⟨0, by omega⟩ : GalerkinMode 1) = 0 := rfl
    rw [h0, galerkinMode_neg_zero, galerkin_jv_0, map_zero]
  · have hneg : -(⟨1, by omega⟩ : GalerkinMode 1) = ⟨-1, by omega⟩ := by ext; rfl
    rw [hneg, galerkin_jv_m1 a_h v₀ ha hv, galerkin_jv_p1 a_h v₀ ha hv, map_neg, Complex.conj_I,
      neg_neg]

private lemma galerkin_j_jv0 (a_h v₀ : GalerkinState 1)
    (ha : a_h = fun k ↦ if k.1 = 0 then 0 else 1) :
    galerkinJacobian (2 * Real.pi) 1 a_h (galerkinJacobian (2 * Real.pi) 1 a_h v₀) = 0 := by
  ext k
  obtain ⟨v, hv1, hv2⟩ := k
  interval_cases v
  · subst ha
    rw [Pi.zero_apply, galerkinJacobian_apply, waveNumber_two_pi, sum_galerkinMode_one,
      galerkin_jv_0]
    simp only [Int.cast_neg, Int.cast_one, one_pow, mul_one, even_two, Even.neg_pow, sub_self]
    norm_num
  · exact galerkin_jv_0 a_h (galerkinJacobian (2 * Real.pi) 1 a_h v₀)
  · subst ha
    rw [Pi.zero_apply, galerkinJacobian_apply, waveNumber_two_pi, sum_galerkinMode_one,
      galerkin_jv_0]
    simp only [Int.cast_one, one_pow, mul_one, sub_self, zero_mul, zero_sub]
    norm_num

private lemma galerkin_jt_eq_neg_v0 (a_h ψ₀ v₀ : GalerkinState 1)
    (ha : a_h = fun k ↦ if k.1 = 0 then 0 else 1)
    (hψ : ψ₀ = fun k ↦
      if k.1 = 1 then -Complex.I / 2 else if k.1 = -1 then Complex.I / 2 else 0)
    (hv : v₀ = fun k ↦ if k.1 = 0 then 1 else 0) :
    galerkinJacobianTranspose (2 * Real.pi) 1 a_h ψ₀ = -v₀ := by
  ext m
  obtain ⟨u, hu1, hu2⟩ := m
  interval_cases u
  · subst ha; subst hv
    rw [Pi.neg_apply, galerkinJacobianTranspose_apply, waveNumber_two_pi, sum_galerkinMode_one]
    simp only [galerkinMode_val_zero, Int.cast_neg, Int.cast_one, one_pow, mul_one, even_two,
      Even.neg_pow, sub_self]
    norm_num
  · have hm0 : (⟨0, by omega⟩ : GalerkinMode 1) = 0 := rfl
    rw [hm0, galerkin_jt_0 a_h ψ₀ ha hψ, Pi.neg_apply]
    subst hv
    simp [galerkinMode_val_zero]
  · subst ha; subst hv
    rw [Pi.neg_apply, galerkinJacobianTranspose_apply, waveNumber_two_pi, sum_galerkinMode_one]
    simp only [galerkinMode_val_zero, Int.cast_one, one_pow, mul_one, sub_self, zero_mul, zero_sub]
    norm_num

private lemma galerkin_jt_v0 (a_h v₀ : GalerkinState 1)
    (ha : a_h = fun k ↦ if k.1 = 0 then 0 else 1)
    (hv : v₀ = fun k ↦ if k.1 = 0 then 1 else 0) :
    galerkinJacobianTranspose (2 * Real.pi) 1 a_h v₀ = 0 := by
  subst ha; subst hv
  ext m
  obtain ⟨u, hu1, hu2⟩ := m
  interval_cases u
  · rw [Pi.zero_apply, galerkinJacobianTranspose_apply, waveNumber_two_pi, sum_galerkinMode_one]
    simp only [galerkinMode_val_zero, Int.cast_neg, Int.cast_one, one_pow, mul_one, even_two,
      Even.neg_pow, sub_self]
    norm_num
  · rw [Pi.zero_apply, galerkinJacobianTranspose_apply, waveNumber_two_pi, sum_galerkinMode_one]
    simp only [galerkinMode_val_zero, Int.cast_zero, zero_pow two_ne_zero, zero_mul, sub_self,
      zero_sub]
    norm_num
  · rw [Pi.zero_apply, galerkinJacobianTranspose_apply, waveNumber_two_pi, sum_galerkinMode_one]
    simp only [galerkinMode_val_zero, Int.cast_one, one_pow, mul_one, sub_self, zero_mul, zero_sub]
    norm_num

private lemma galerkin_inner_psi0_v0 (L : ℝ) (ψ₀ v₀ : GalerkinState 1)
    (hψ : ψ₀ = fun k ↦
      if k.1 = 1 then -Complex.I / 2 else if k.1 = -1 then Complex.I / 2 else 0)
    (hv : v₀ = fun k ↦ if k.1 = 0 then 1 else 0) :
    galerkinInner L ψ₀ v₀ = 0 := by
  subst hψ; subst hv
  rw [galerkinInner_def, sum_galerkinMode_one]
  simp [galerkinMode_val_zero]

private lemma galerkin_inner_jt_jv (a_h ψ₀ v₀ : GalerkinState 1)
    (ha : a_h = fun k ↦ if k.1 = 0 then 0 else 1)
    (hψ : ψ₀ = fun k ↦
      if k.1 = 1 then -Complex.I / 2 else if k.1 = -1 then Complex.I / 2 else 0)
    (hv : v₀ = fun k ↦ if k.1 = 0 then 1 else 0) :
    galerkinInner (2 * Real.pi) (galerkinJacobianTranspose (2 * Real.pi) 1 a_h ψ₀)
      (galerkinJacobian (2 * Real.pi) 1 a_h v₀) = 0 := by
  rw [galerkin_jt_eq_neg_v0 a_h ψ₀ v₀ ha hψ hv, galerkinInner_neg_left, galerkinInner_def,
    sum_galerkinMode_one, galerkin_jv_0]
  subst hv
  simp

private lemma galerkin_witness (L : ℝ) (a_h ψ₀ v₀ : GalerkinState 1)
    (hreal_ψ₀ : IsRealModes ψ₀) (hreal_v₀ : IsRealModes v₀)
    (hreal_Jv : IsRealModes (galerkinJacobian L 1 a_h v₀))
    (hreal_JT : IsRealModes (galerkinJacobianTranspose L 1 a_h ψ₀))
    (hJ2 : galerkinJacobian L 1 a_h (galerkinJacobian L 1 a_h v₀) = 0)
    (hJT2 :
      galerkinJacobianTranspose L 1 a_h (galerkinJacobianTranspose L 1 a_h ψ₀) = 0)
    (hinner_0 : galerkinInner L ψ₀ v₀ = 0)
    (hinner_Jv : galerkinInner L ψ₀ (galerkinJacobian L 1 a_h v₀) = 2 * Real.pi)
    (hinner_JT : galerkinInner L (galerkinJacobianTranspose L 1 a_h ψ₀) v₀ = -(2 * Real.pi))
    (hinner_quad :
      galerkinInner L (galerkinJacobianTranspose L 1 a_h ψ₀)
        (galerkinJacobian L 1 a_h v₀) = 0)
    (hforall_JT : ∀ v ψ : ℝ → GalerkinState 1, v 0 = v₀ → ψ 0 = ψ₀ →
      HasDerivAt v (galerkinJacobian L 1 a_h (v 0)) 0 →
      HasDerivAt ψ (-galerkinJacobianTranspose L 1 a_h (ψ 0)) 0 →
      HasDerivAt (fun t ↦ galerkinInner L (ψ t) (v t)) (4 * Real.pi) 0) :
    ∃ v ψ : ℝ → GalerkinState 1, v 0 = v₀ ∧ ψ 0 = ψ₀ ∧
      (∀ t : ℝ, IsRealModes (v t) ∧ IsRealModes (ψ t)) ∧
      (∀ t : ℝ, HasDerivAt v (galerkinJacobian L 1 a_h (v t)) t) ∧
      (∀ t : ℝ, HasDerivAt ψ (-galerkinJacobianTranspose L 1 a_h (ψ t)) t) ∧
      (∀ t : ℝ, galerkinInner L (ψ t) (v t) = 4 * Real.pi * (t : ℂ)) ∧
      HasDerivAt (fun t ↦ galerkinInner L (ψ t) (v t)) (4 * Real.pi) 0 := by
  let v : ℝ → GalerkinState 1 := fun t ↦ v₀ + t • galerkinJacobian L 1 a_h v₀
  let ψ : ℝ → GalerkinState 1 := fun t ↦ ψ₀ + t • (-galerkinJacobianTranspose L 1 a_h ψ₀)
  have hv0_eq : v 0 = v₀ := by dsimp [v]; rw [zero_smul, add_zero]
  have hψ0_eq : ψ 0 = ψ₀ := by dsimp [ψ]; rw [zero_smul, add_zero]
  have hreal : ∀ t : ℝ, IsRealModes (v t) ∧ IsRealModes (ψ t) := fun t ↦
    ⟨isRealModes_add hreal_v₀ (isRealModes_real_smul t hreal_Jv),
      isRealModes_add hreal_ψ₀ (isRealModes_real_smul t (isRealModes_neg hreal_JT))⟩
  have hv_der : ∀ t : ℝ, HasDerivAt v (galerkinJacobian L 1 a_h (v t)) t := by
    intro t
    have hlin : galerkinJacobian L 1 a_h (v t) = galerkinJacobian L 1 a_h v₀ := by
      have hsmul : t • galerkinJacobian L 1 a_h v₀ = (t : ℂ) • galerkinJacobian L 1 a_h v₀ :=
        funext fun _ ↦ Complex.real_smul
      dsimp [v]
      rw [map_add, hsmul, map_smul, hJ2, smul_zero, add_zero]
    rw [hlin]
    refine ((hasDerivAt_const t v₀).add
      ((hasDerivAt_id t).smul_const (galerkinJacobian L 1 a_h v₀))).congr_deriv ?_
    rw [zero_add, one_smul]
  have hψ_der : ∀ t : ℝ, HasDerivAt ψ (-galerkinJacobianTranspose L 1 a_h (ψ t)) t := by
    intro t
    have hlin :
        -galerkinJacobianTranspose L 1 a_h (ψ t) = -galerkinJacobianTranspose L 1 a_h ψ₀ := by
      have hsmul : t • (-galerkinJacobianTranspose L 1 a_h ψ₀) =
          (t : ℂ) • (-galerkinJacobianTranspose L 1 a_h ψ₀) :=
        funext fun _ ↦ Complex.real_smul
      dsimp [ψ]
      rw [map_add, hsmul, map_smul, map_neg, hJT2, neg_zero, smul_zero, add_zero]
    rw [hlin]
    refine ((hasDerivAt_const t ψ₀).add
      ((hasDerivAt_id t).smul_const (-galerkinJacobianTranspose L 1 a_h ψ₀))).congr_deriv ?_
    rw [zero_add, one_smul]
  have hinner_eq : ∀ t : ℝ, galerkinInner L (ψ t) (v t) = 4 * Real.pi * (t : ℂ) := by
    intro t
    dsimp [v, ψ]
    rw [galerkinInner_add_left, galerkinInner_add_right, galerkinInner_add_right,
      galerkinInner_real_smul_left, galerkinInner_real_smul_left,
      galerkinInner_real_smul_right, galerkinInner_real_smul_right,
      galerkinInner_neg_left, galerkinInner_neg_left,
      hinner_0, hinner_Jv, hinner_JT, hinner_quad]
    ring
  have hinner_der0 : HasDerivAt (fun t ↦ galerkinInner L (ψ t) (v t)) (4 * Real.pi) 0 := by
    refine hforall_JT v ψ hv0_eq hψ0_eq ?_ ?_
    · simpa only [hv0_eq] using hv_der 0
    · simpa only [hψ0_eq] using hψ_der 0
  exact ⟨v, ψ, hv0_eq, hψ0_eq, hreal, hv_der, hψ_der, hinner_eq, hinner_der0⟩

/-- Explicit counterexample for the complex Fourier Galerkin adjoint ODE: on `GalerkinState 1`
with `L = 2π`, the explicit `IsRealModes` states `a_h` (representing `2 cos x`), `ψ₀`
(representing `sin x`), and `v₀` (representing `1`) satisfy `⟨ψ₀, J(a_h) v₀⟩ = 2π` and
`⟨J(a_h)* ψ₀, v₀⟩ = 2π`, whereas the un-conjugated transpose gives `⟨J(a_h)ᵀ ψ₀, v₀⟩ = -2π`.
Any solutions starting at `(v₀, ψ₀)` have inner-product derivative `4π ≠ 0` at `t = 0` (whereas
the conjugate-transpose adjoint `-J(a_h)*` preserves `⟨ψ(t), v(t)⟩`), and there exist global
`IsRealModes` trajectories `(v, ψ)` solving `v' = J(a_h) v` and `ψ' = -J(a_h)ᵀ ψ` for all
`t : ℝ` with `galerkinInner L (ψ t) (v t) = 4π t` and derivative `4π` at `t = 0`. -/
theorem galerkin_transpose_counterexample :
    let L : ℝ := 2 * Real.pi
    let a_h : GalerkinState 1 := fun k ↦ if k.1 = 0 then 0 else 1
    let ψ₀ : GalerkinState 1 := fun k ↦
      if k.1 = 1 then -Complex.I / 2 else if k.1 = -1 then Complex.I / 2 else 0
    let v₀ : GalerkinState 1 := fun k ↦ if k.1 = 0 then 1 else 0
    IsRealModes a_h ∧ IsRealModes ψ₀ ∧ IsRealModes v₀ ∧
      galerkinInner L ψ₀ (galerkinJacobian L 1 a_h v₀) = 2 * Real.pi ∧
      galerkinInner L (galerkinJacobianAdjoint L 1 a_h ψ₀) v₀ = 2 * Real.pi ∧
      galerkinInner L (galerkinJacobianTranspose L 1 a_h ψ₀) v₀ = -(2 * Real.pi) ∧
      (∀ v ψ : ℝ → GalerkinState 1, v 0 = v₀ → ψ 0 = ψ₀ →
        HasDerivAt v (galerkinJacobian L 1 a_h (v 0)) 0 →
        HasDerivAt ψ (-galerkinJacobianTranspose L 1 a_h (ψ 0)) 0 →
        HasDerivAt (fun t ↦ galerkinInner L (ψ t) (v t)) (4 * Real.pi) 0) ∧
      (4 * (Real.pi : ℂ) ≠ 0) ∧
      (∀ v ψ : ℝ → GalerkinState 1,
        HasDerivAt v (galerkinJacobian L 1 a_h (v 0)) 0 →
        HasDerivAt ψ (-galerkinJacobianAdjoint L 1 a_h (ψ 0)) 0 →
        HasDerivAt (fun t ↦ galerkinInner L (ψ t) (v t)) 0 0) ∧
      (∃ v ψ : ℝ → GalerkinState 1, v 0 = v₀ ∧ ψ 0 = ψ₀ ∧
        (∀ t : ℝ, IsRealModes (v t) ∧ IsRealModes (ψ t)) ∧
        (∀ t : ℝ, HasDerivAt v (galerkinJacobian L 1 a_h (v t)) t) ∧
        (∀ t : ℝ, HasDerivAt ψ (-galerkinJacobianTranspose L 1 a_h (ψ t)) t) ∧
        (∀ t : ℝ, galerkinInner L (ψ t) (v t) = 4 * Real.pi * (t : ℂ)) ∧
        HasDerivAt (fun t ↦ galerkinInner L (ψ t) (v t)) (4 * Real.pi) 0) := by
  intro L a_h ψ₀ v₀
  have hinner_Jv : galerkinInner L ψ₀ (galerkinJacobian L 1 a_h v₀) = 2 * Real.pi :=
    galerkin_inner_jv a_h ψ₀ v₀ rfl rfl rfl
  have hinner_adj :
      galerkinInner L (galerkinJacobianAdjoint L 1 a_h ψ₀) v₀ = 2 * Real.pi := by
    rw [← galerkinInner_jacobian_eq, hinner_Jv]
  have hinner_JT :
      galerkinInner L (galerkinJacobianTranspose L 1 a_h ψ₀) v₀ = -(2 * Real.pi) :=
    galerkin_inner_jt a_h ψ₀ v₀ rfl rfl rfl
  have hforall_JT := galerkin_forall_jt L a_h ψ₀ v₀ hinner_Jv hinner_JT
  have h4pi_ne : 4 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hforall_adj := galerkin_forall_adj L a_h
  have hreal_Jv : IsRealModes (galerkinJacobian L 1 a_h v₀) :=
    isRealModes_jv0 a_h v₀ rfl rfl
  have hreal_JT : IsRealModes (galerkinJacobianTranspose L 1 a_h ψ₀) := by
    change IsRealModes (galerkinJacobianTranspose (2 * Real.pi) 1 a_h ψ₀)
    rw [galerkin_jt_eq_neg_v0 a_h ψ₀ v₀ rfl rfl rfl]
    exact isRealModes_neg isRealModes_v0
  have hJ2 : galerkinJacobian L 1 a_h (galerkinJacobian L 1 a_h v₀) = 0 :=
    galerkin_j_jv0 a_h v₀ rfl
  have hJT2 :
      galerkinJacobianTranspose L 1 a_h (galerkinJacobianTranspose L 1 a_h ψ₀) = 0 := by
    change galerkinJacobianTranspose (2 * Real.pi) 1 a_h
      (galerkinJacobianTranspose (2 * Real.pi) 1 a_h ψ₀) = 0
    rw [galerkin_jt_eq_neg_v0 a_h ψ₀ v₀ rfl rfl rfl, map_neg, galerkin_jt_v0 a_h v₀ rfl rfl,
      neg_zero]
  have hinner_0 : galerkinInner L ψ₀ v₀ = 0 := galerkin_inner_psi0_v0 L ψ₀ v₀ rfl rfl
  have hinner_quad :
      galerkinInner L (galerkinJacobianTranspose L 1 a_h ψ₀)
        (galerkinJacobian L 1 a_h v₀) = 0 :=
    galerkin_inner_jt_jv a_h ψ₀ v₀ rfl rfl rfl
  have hwitness := galerkin_witness L a_h ψ₀ v₀ isRealModes_psi0 isRealModes_v0 hreal_Jv hreal_JT
    hJ2 hJT2 hinner_0 hinner_Jv hinner_JT hinner_quad hforall_JT
  exact ⟨isRealModes_a_h1, isRealModes_psi0, isRealModes_v0, hinner_Jv, hinner_adj, hinner_JT,
    hforall_JT, h4pi_ne, hforall_adj, hwitness⟩

end GalerkinTranspose

end Papers.arxiv_2604_13099
