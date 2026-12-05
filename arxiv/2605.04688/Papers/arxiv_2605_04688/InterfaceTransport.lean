module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqian Li, Enrique Zuazua, "Hamiltonian
   Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing",
   arXiv:2605.04688, https://arxiv.org/abs/2605.04688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04688.FlowInvariance
public import TauCeti.MeasureTheory.Function.MetricDerivative.Variation

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Interface Variational ODE, Arc-Length Formula, and Zero-Contour Transport

Proposition `prop:interface_ode` (Section 2: smooth variational tangent ODE and geometric
arc-length identity `eq:length`) and Proposition `prop:zero_contour` (Section 3.1: Lagrangian
transport of the Eulerian scalar zero level set under the Carathéodory Hamiltonian flow).

## Main declarations

* `Papers.arxiv_2605_04688.interface_ode_smooth`: Proposition `prop:interface_ode` (smooth
  stream-function case), deriving $\partial_t a = J\nabla_x^2 \psi(t, X)\,a$ via Schwarz symmetry.
* `Papers.arxiv_2605_04688.interface_length_eq_eVariationOn`: geometric arc-length formula
  (`eq:length`) equating total variation of an absolutely continuous curve to $\int_0^1 |a(s)|\,ds$.
* `Papers.arxiv_2605_04688.transport_zero_contour`: Proposition `prop:zero_contour`, proving
  $\{x \in \overline{\Omega} : \theta(t, x) = 0\} = \Phi_\psi(t; \Gamma_0)$ for $C^1$ transport
  solutions driven by any $u \in L^2(0, T; \mathbb{R}^N)$.

## Source correspondence

* `arXiv:2605.04688`, `main.tex`:
  - Section 2: `interface_ode_smooth`,
    `interface_length_eq_eVariationOn`.
  - Section 3.1: `transport_zero_contour`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_04688

section InterfaceAndZeroContour

/-- **Proposition `prop:interface_ode`** (Section 2, smooth case): if $X \in C^2(\mathbb{R}^2;
\mathbb{R}^2)$ satisfies the Hamiltonian ODE $\partial_t X(t, s) = J\nabla_x \psi(t, X(t, s))$ for
a $C^2$ stream function $\psi(t, \cdot)$, then the tangent vector $a(t, s) := \partial_s X(t, s)$
satisfies the linearized variational ODE
$\partial_t a(t, s) = J\nabla_x^2 \psi(t, X(t, s))\,a(t, s)$. -/
theorem interface_ode_smooth {ψ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {X : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {t s : ℝ}
    (hX_smooth : ContDiffAt ℝ 2 X (t, s))
    (hψ_smooth : ContDiffAt ℝ 2 (ψ t) (X (t, s)))
    (hode : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, s),
      HasDerivAt (fun τ ↦ X (τ, p.2)) (streamVelocity (ψ p.1) (X p)) p.1) :
    HasDerivAt (fun τ ↦ deriv (fun σ ↦ X (τ, σ)) s)
      (symplecticJ (fderiv ℝ (gradient (ψ t)) (X (t, s)) (deriv (fun σ ↦ X (t, σ)) s))) t := by
  have hsymm := hX_smooth.isSymmSndFDerivAt (by simp)
  have hX_fd : ContDiffAt ℝ 1 (fderiv ℝ X) (t, s) :=
    hX_smooth.fderiv_right (m := 1) (by norm_num)
  have hpart_s : ∀ᶠ τ in 𝓝 t,
      deriv (fun σ ↦ X (τ, σ)) s = fderiv ℝ X (τ, s) (0, 1) := by
    have hX_diff : ∀ᶠ p in 𝓝 (t, s), DifferentiableAt ℝ X p :=
      (hX_smooth.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hX_diff] with τ hτ
    have hcomp : HasDerivAt (fun σ ↦ X (τ, σ)) (fderiv ℝ X (τ, s) (0, 1)) s := by
      have h1 : HasDerivAt (fun σ : ℝ ↦ (τ, σ)) ((0 : ℝ), (1 : ℝ)) s :=
        (hasDerivAt_const s τ).prodMk (hasDerivAt_id s)
      exact hτ.hasFDerivAt.comp_hasDerivAt s h1
    exact hcomp.deriv
  have hpart_t : ∀ᶠ σ in 𝓝 s,
      streamVelocity (ψ t) (X (t, σ)) = fderiv ℝ X (t, σ) (1, 0) := by
    have hX_diff : ∀ᶠ p in 𝓝 (t, s), DifferentiableAt ℝ X p :=
      (hX_smooth.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually (hX_diff.and hode)]
      with σ ⟨hdiff, hdt⟩
    have hcomp : HasDerivAt (fun τ ↦ X (τ, σ)) (fderiv ℝ X (t, σ) (1, 0)) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (τ, σ)) ((1 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t σ)
      exact hdiff.hasFDerivAt.comp_hasDerivAt t h1
    exact hdt.unique hcomp
  have hd_dt_ds : HasDerivAt (fun τ ↦ fderiv ℝ X (τ, s) (0, 1))
      (fderiv ℝ (fderiv ℝ X) (t, s) (1, 0) (0, 1)) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (τ, s)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
    have h2 : HasDerivAt (fun τ ↦ fderiv ℝ X (τ, s)) (fderiv ℝ (fderiv ℝ X) (t, s) (1, 0)) t :=
      (hX_fd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t h1
    exact ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
      ((0 : ℝ), (1 : ℝ))).hasFDerivAt).comp_hasDerivAt t h2
  have hd_ds_dt : HasDerivAt (fun σ ↦ fderiv ℝ X (t, σ) (1, 0))
      (fderiv ℝ (fderiv ℝ X) (t, s) (0, 1) (1, 0)) s := by
    have h1 : HasDerivAt (fun σ : ℝ ↦ (t, σ)) ((0 : ℝ), (1 : ℝ)) s :=
      (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
    have h2 : HasDerivAt (fun σ ↦ fderiv ℝ X (t, σ)) (fderiv ℝ (fderiv ℝ X) (t, s) (0, 1)) s :=
      (hX_fd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s h1
    exact ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
      ((1 : ℝ), (0 : ℝ))).hasFDerivAt).comp_hasDerivAt s h2
  have hd_rhs : HasDerivAt (fun σ ↦ streamVelocity (ψ t) (X (t, σ)))
      (symplecticJ (fderiv ℝ (gradient (ψ t)) (X (t, s)) (deriv (fun σ ↦ X (t, σ)) s))) s := by
    have hgrad_diff : DifferentiableAt ℝ (gradient (ψ t)) (X (t, s)) :=
      (((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.contDiffAt).comp
        (X (t, s)) (hψ_smooth.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
    have hXs_diff : DifferentiableAt ℝ (fun σ ↦ X (t, σ)) s :=
      (hX_smooth.differentiableAt (by norm_num)).comp s
        (differentiableAt_const t |>.prodMk differentiableAt_id)
    have hcomp := (symplecticJ.hasFDerivAt.comp (X (t, s)) hgrad_diff.hasFDerivAt).comp_hasDerivAt
      s hXs_diff.hasDerivAt
    have hfun : (fun σ ↦ streamVelocity (ψ t) (X (t, σ))) =
        fun σ ↦ symplecticJ (gradient (ψ t) (X (t, σ))) :=
      funext fun σ ↦ streamVelocity_def (ψ t) (X (t, σ))
    rw [hfun]
    exact hcomp
  have heq_deriv : fderiv ℝ (fderiv ℝ X) (t, s) (0, 1) (1, 0) =
      symplecticJ (fderiv ℝ (gradient (ψ t)) (X (t, s)) (deriv (fun σ ↦ X (t, σ)) s)) :=
    (hd_ds_dt.congr_of_eventuallyEq hpart_t).unique hd_rhs
  have hschwarz : fderiv ℝ (fderiv ℝ X) (t, s) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ X) (t, s) (0, 1) (1, 0) :=
    hsymm.eq (1, 0) (0, 1)
  rw [← heq_deriv, ← hschwarz]
  exact hd_dt_ds.congr_of_eventuallyEq hpart_s

/-- **Arc-length formula** (`eq:length` of Proposition `prop:interface_ode`): for any absolutely
continuous parameterized interface $s \mapsto X(s)$ on $[0, 1]$, its geometric length (total
variation) equals $\int_0^1 |a(s)|\,ds$ where $a(s) = \partial_s X(s)$. -/
theorem interface_length_eq_eVariationOn {X a : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hX_ac : AbsolutelyContinuousOnInterval X 0 1)
    (ha : ∀ᵐ s ∂volume.restrict (Icc 0 1), HasDerivAt X (a s) s) :
    (eVariationOn X (Icc 0 1)).toReal = ∫ s in (0 : ℝ)..1, ‖a s‖ := by
  have hvar := hX_ac.integral_norm_deriv_eq_eVariationOn_toReal zero_le_one
  rw [uIcc_of_le zero_le_one] at hvar
  rw [← hvar, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  rw [ae_restrict_iff' measurableSet_Icc] at ha
  filter_upwards [ha] with s hs hIoc
  rw [(hs (Ioc_subset_Icc_self hIoc)).deriv]

/-- **Proposition `prop:zero_contour`** (Transport of the reference interface): if $\theta$ is
$C^1$ on an open neighborhood of $[0, T] \times \overline{\Omega}$ and solves the linear transport
equation $\partial_t \theta + \mathbf{v} \cdot \nabla_x \theta = 0$ on $[0, T] \times
\overline{\Omega}$ for $\mathbf{v} = J\nabla_x \psi$ with $\psi = \sum_k u_k h_k$ and initial
datum $\theta(0, \cdot) = \theta_0$, then for every $t \in [0, T]$ the zero level set is
transported by the Hamiltonian flow:
$$\{x \in \overline{\Omega} : \theta(t, x) = 0\} =
  \Phi_\psi\bigl(t;\,\{x \in \overline{\Omega} : \theta_0(x) = 0\}\bigr).$$ -/
theorem transport_zero_contour {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    {O : Set (ℝ × EuclideanSpace ℝ (Fin 2))}
    {θ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} {θ₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T)
    (hO_open : IsOpen O) (hO_sub : Icc 0 T ×ˢ closure Ω ⊆ O)
    (hθ_smooth : ContDiffOn ℝ 1 θ O)
    (hθ_init : ∀ x ∈ closure Ω, θ (0, x) = θ₀ x)
    (hθ_pde : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x ∈ closure Ω,
      fderiv ℝ θ (t, x) (1, ∑ k : Fin N, u t k • streamVelocity (h k) x) = 0) :
    ∀ t ∈ Icc 0 T,
      {x ∈ closure Ω | θ (t, x) = 0} =
        hamiltonianFlow hΩ hb hT u t '' {x ∈ closure Ω | θ₀ x = 0} := by
  have hchar : ∀ x₀ ∈ closure Ω, ∀ t ∈ Icc 0 T,
      θ (t, hamiltonianFlow hΩ hb hT u t x₀) = θ₀ x₀ := by
    intro x₀ hx₀
    let γ : ℝ → ℝ × EuclideanSpace ℝ (Fin 2) := fun t ↦ (t, hamiltonianFlow hΩ hb hT u t x₀)
    have hγ_ac : AbsolutelyContinuousOnInterval γ 0 T :=
      (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).prodMk
        (absolutelyContinuousOnInterval_hamiltonianFlow hΩ hb hT u x₀)
    have hθγ_ac : AbsolutelyContinuousOnInterval (fun t ↦ θ (γ t)) 0 T := by
      refine hγ_ac.comp_of_contDiffAt ?_
      rintro p ⟨t, ht, rfl⟩
      rw [uIcc_of_le hT] at ht
      exact hθ_smooth.contDiffAt (hO_open.mem_nhds (hO_sub
        ⟨ht, hamiltonianFlow_mem_closure hΩ hb hT u hx₀ ht⟩))
    have hderiv_zero : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt (fun τ ↦ θ (γ τ)) 0 t := by
      have hae_flow := (ae_restrict_iff' measurableSet_Icc).mp
        (ae_hasDerivAt_hamiltonianFlow hΩ hb hT u hx₀)
      have hae_pde := (ae_restrict_iff' measurableSet_Icc).mp hθ_pde
      filter_upwards [hae_flow, hae_pde] with t hflow hpde ht
      rw [uIcc_of_le hT] at ht
      have hmem : hamiltonianFlow hΩ hb hT u t x₀ ∈ closure Ω :=
        hamiltonianFlow_mem_closure hΩ hb hT u hx₀ ht
      have hθ_diff : DifferentiableAt ℝ θ (γ t) :=
        (hθ_smooth.contDiffAt (hO_open.mem_nhds (hO_sub ⟨ht, hmem⟩))).differentiableAt one_ne_zero
      have hγ_deriv : HasDerivAt γ
          (1, ∑ k : Fin N, u t k • streamVelocity (h k) (hamiltonianFlow hΩ hb hT u t x₀)) t :=
        (hasDerivAt_id t).prodMk (hflow ht)
      have hcomp := hθ_diff.hasFDerivAt.comp_hasDerivAt t hγ_deriv
      rwa [hpde ht _ hmem] at hcomp
    obtain ⟨c, hc⟩ := hθγ_ac.const_of_ae_hasDerivAt_zero hderiv_zero
    have hc0 : c = θ₀ x₀ := by
      have h0 := hc 0 (uIcc_of_le hT ▸ left_mem_Icc.mpr hT)
      simpa only [γ, hamiltonianFlow_zero, hθ_init x₀ hx₀] using h0.symm
    intro t ht
    rw [hc t (uIcc_of_le hT ▸ ht), hc0]
  intro t ht
  ext x
  constructor
  · rintro ⟨hx_cl, hx_zero⟩
    let x₀ := hamiltonianFlowInv hΩ hb hT u ht x
    have hx₀_cl : x₀ ∈ closure Ω := hamiltonianFlowInv_mem_closure hΩ hb hT u ht hx_cl
    have hfx₀ : hamiltonianFlow hΩ hb hT u t x₀ = x :=
      hamiltonianFlow_hamiltonianFlowInv hΩ hb hT u ht x
    refine ⟨x₀, ⟨hx₀_cl, ?_⟩, hfx₀⟩
    rw [← hchar x₀ hx₀_cl t ht, hfx₀, hx_zero]
  · rintro ⟨x₀, ⟨hx₀_cl, hx₀_zero⟩, rfl⟩
    exact ⟨hamiltonianFlow_mem_closure hΩ hb hT u hx₀_cl ht,
      (hchar x₀ hx₀_cl t ht).trans hx₀_zero⟩

end InterfaceAndZeroContour

end Papers.arxiv_2605_04688
