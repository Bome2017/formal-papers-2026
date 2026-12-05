module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boumediene Hamzi, Houman Owhadi, Umesh Vaidya, "Kernel Methods for Some Transport Equations with
Application to Learning Kernels for the Approximation of Koopman Eigenfunctions: A Unified Approach
via Variational Methods, Green's Functions and the Method of Characteristics", arXiv:2603.06872
(2026-03-06, v1), https://arxiv.org/abs/2603.06872v1. Original paper copyright (c) 2026 Boumediene
Hamzi, Houman Owhadi, Umesh Vaidya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
proofs, and formalization notes translated into Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import Papers.arxiv_2603_06872.KernelGallery
public import Papers.arxiv_2603_06872.KernelUnification

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extensions to Linear Advection, Continuity, Liouville, and Damped Transport Equations

Formalization under standard Lean axioms of the transport-PDE extensions (linear advection,
continuity, Hamiltonian Liouville, and damped transport) and the compact-flow `L²` resolvent Dirac
counterexample from `arXiv:2603.06872v1`.

## Main declarations
* `advectionFlow`, `isSemiflow_advectionFlow`, `measurePreserving_advectionFlow`,
  `advectionSolution`, `advection_pde_solution`, `advectionEigenfunction`,
  `advectionEigenfunction_ode`, `integral_constSpeedGreenSection_neg_transportOp`,
  `integral_constSpeedGreenSection_adjoint`, `integral_constSpeedGreenSection_eq_laplaceKernel`,
  `posSemidef_advectionSymmKernel`, `advectionRetardedGreen`,
  `integral_advectionRetardedGreen_transportOp`, `advectionGreen_literal_counterexample`.
* `pointwiseDiv_smul`, `pointwiseDiv_smul_of_div_eq_zero`, `pointwiseDiv_smul_of_divergenceFreeOn`,
  `continuityOp_eq_transportOp_of_divergenceFreeOn`, `continuity_characteristic_attenuation`,
  `continuity_pde_iff_transport_of_divergenceFreeOn`, `continuity_planarShearVelocity_witness`,
  `continuity_compressible_discrepancy_counterexample`.
* `liouville_poissonBracket_eq_fderiv`, `liouville_operator_eq_transportOp`,
  `liouville_pde_iff_transport`, `hamiltonian_energy_conservation`,
  `liouville_characteristics_hypersurface_recovery`, `liouville_resolvent_along_flow_shifted`,
  `liouville_characteristics_hypersurface_recovery_real`, `harmonicOscillatorHamiltonian`,
  `harmonicOscillatorFlow`, `harmonicOscillatorMode`, `hamiltonianVectorField_harmonicOscillator`,
  `hasDerivAt_harmonicOscillatorFlow`, `harmonicOscillator_energy_conservation`,
  `harmonicOscillatorMode_eigenfunction`.
* `dampedKoopman`, `dampedKoopman_zero`, `dampedKoopman_add`, `dampedKoopman_pde`,
  `damped_eigenvalue_iff_transportOp`, `damped_steadyState_iff_transportOp`,
  `damped_characteristics_hypersurface_recovery_real`, `damped_resolvent_along_flow`,
  `not_exists_l2_resolvent_stationary_compact_flow`.

## Source correspondence
* `main_koopman.tex` (`arXiv:2603.06872v1`): Section 5 (lines
  1796–1956: Sections 5.1–5.4) and Section 3.1 (`\label{lem:resolvent}`, line 531).

## Formalization Notes
* Section 5.1 (`arXiv:2603.06872v1`, line 1823): `H(x - ξ) exp(-(λ / c)(x - ξ))` has negated
  exponent on `ξ < x` and omits `c⁻¹` (`advectionGreen_literal_counterexample`,
  `advectionRetardedGreen`, `constSpeedGreenSection`).
* Section 5.2 (`arXiv:2603.06872v1`, lines 1852–1856): `∇ · (ρ f) = f · ∇ ρ + ρ (∇ · f)`
  (`pointwiseDiv_smul`, `continuityOp_eq_transportOp_of_divergenceFreeOn`,
  `continuity_compressible_discrepancy_counterexample`, `continuity_characteristic_attenuation`).
* Section 3.1 (`\label{lem:resolvent}`, `arXiv:2603.06872v1`, line 531): compact flow invariance in
  `Ω` does not imply `K_α(·, y) ∈ L²(Ω)` (`not_exists_l2_resolvent_stationary_compact_flow`).
-/

public section
noncomputable section
namespace Papers.arxiv_2603_06872
open Dynamics.Semigroup Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal
private lemma hd_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E)
    {f : ℝ → E} {f' : E} {t : ℝ} (h : HasDerivAt f f' t) (heq : ∀ r : ℝ, g r = f r) :
    HasDerivAt g f' t := h.congr_of_eventuallyEq (Eventually.of_forall heq)

/-! ### 1. Linear Advection Equation -/
section LinearAdvection
/-- Straight-line characteristic flow `s_t(x) = x + c * t` of constant-speed 1D advection. -/
def advectionFlow (c t x : ℝ) : ℝ := x + c * t
/-- Unfolding formula for `advectionFlow`. -/
theorem advectionFlow_def (c t x : ℝ) : advectionFlow c t x = x + c * t := by rfl
@[simp, grind =] theorem advectionFlow_apply (c t x : ℝ) : advectionFlow c t x = x + c * t := by rfl
/-- Initial-time identity `advectionFlow c 0 x = x`. -/
theorem advectionFlow_zero (c x : ℝ) : advectionFlow c 0 x = x := by simp
/-- Additive one-parameter flow law `advectionFlow c (s + t) x = advectionFlow c s (...)`. -/
theorem advectionFlow_add (c s t x : ℝ) :
    advectionFlow c (s + t) x = advectionFlow c s (advectionFlow c t x) := by simp; ring
/-- Left-inverse identity for `advectionFlow c (-t)` and `advectionFlow c t`. -/
theorem advectionFlow_neg_apply (c t x : ℝ) :
    advectionFlow c (-t) (advectionFlow c t x) = x := by simp
/-- Right-inverse identity for `advectionFlow c t` and `advectionFlow c (-t)`. -/
theorem advectionFlow_apply_neg (c t x : ℝ) :
    advectionFlow c t (advectionFlow c (-t) x) = x := by simp
/-- Constant-speed straight-line advection defines a semiflow on `ℝ`. -/
theorem isSemiflow_advectionFlow (c : ℝ) : IsSemiflow (advectionFlow c) :=
  isSemiflow_iff.mpr ⟨advectionFlow_zero c, fun _ _ _ _ x ↦ advectionFlow_add c _ _ x⟩
/-- Characteristic ODE `d/dt (advectionFlow c t x) = c` for constant-speed advection. -/
theorem hasDerivAt_advectionFlow (c x t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ advectionFlow c r x) c t := by
  have h := (hasDerivAt_const t x).add ((hasDerivAt_id t).const_mul c)
  rw [zero_add, mul_one] at h; exact hd_congr _ h fun _ ↦ rfl
/-- Translation invariance of Lebesgue measure under `advectionFlow c t`. -/
theorem measurePreserving_advectionFlow (c t : ℝ) :
    MeasurePreserving (advectionFlow c t) volume volume :=
  measurePreserving_add_right volume (c * t)
/-- Traveling-wave solution `u(t, x) = u₀(x - c * t)` of the linear advection PDE. -/
def advectionSolution (u₀ : ℝ → ℝ) (c t x : ℝ) : ℝ := u₀ (x - c * t)
/-- Unfolding formula for `advectionSolution`. -/
theorem advectionSolution_def (u₀ : ℝ → ℝ) (c t x : ℝ) :
    advectionSolution u₀ c t x = u₀ (x - c * t) := by rfl
@[simp, grind =] theorem advectionSolution_apply (u₀ : ℝ → ℝ) (c t x : ℝ) :
    advectionSolution u₀ c t x = u₀ (x - c * t) := by rfl
/-- Initial-value recovery `advectionSolution u₀ c 0 x = u₀ x`. -/
theorem advectionSolution_zero (u₀ : ℝ → ℝ) (c x : ℝ) : advectionSolution u₀ c 0 x = u₀ x := by simp
/-- Invariance of `advectionSolution u₀ c` along characteristic lines `advectionFlow c t x`. -/
theorem advectionSolution_comp_advectionFlow (u₀ : ℝ → ℝ) (c t x : ℝ) :
    advectionSolution u₀ c t (advectionFlow c t x) = u₀ x := by simp
/-- **Linear advection PDE**: `u(t, x) = u₀(x - c t)` solves `∂_t u + c ∂_x u = 0` on `ℝ × ℝ`. -/
theorem advection_pde_solution {u₀ : ℝ → ℝ} (hu₀ : Differentiable ℝ u₀) (c t x : ℝ) :
    deriv (fun s : ℝ ↦ advectionSolution u₀ c s x) t +
      c * deriv (fun y : ℝ ↦ advectionSolution u₀ c t y) x = 0 := by
  have ht0 := (hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c)
  rw [zero_sub, mul_one] at ht0
  have ht := hd_congr (fun s ↦ advectionSolution u₀ c s x)
    ((hu₀ (x - c * t)).hasDerivAt.comp t (hd_congr (fun s ↦ x - c * s) ht0 fun _ ↦ rfl)) fun _ ↦ rfl
  have hx0 := (hu₀ (x - c * t)).hasDerivAt.comp x
    (hd_congr (fun y ↦ y - c * t) ((hasDerivAt_id x).sub_const (c * t)) fun _ ↦ rfl)
  rw [mul_one] at hx0
  rw [ht.deriv, (hd_congr (fun y ↦ advectionSolution u₀ c t y) hx0 fun _ ↦ rfl).deriv]; ring
/-- Characteristic eigenfunction `φ(x) = exp((lam / c) * (x - x₀)) * g₀` of 1D advection. -/
def advectionEigenfunction (c lam x₀ g₀ x : ℝ) : ℝ := Real.exp ((lam / c) * (x - x₀)) * g₀
/-- Unfolding formula for `advectionEigenfunction`. -/
theorem advectionEigenfunction_def (c lam x₀ g₀ x : ℝ) :
    advectionEigenfunction c lam x₀ g₀ x = Real.exp ((lam / c) * (x - x₀)) * g₀ := by rfl
@[simp, grind =] theorem advectionEigenfunction_apply (c lam x₀ g₀ x : ℝ) :
    advectionEigenfunction c lam x₀ g₀ x = Real.exp ((lam / c) * (x - x₀)) * g₀ := by rfl
/-- **Characteristic advection eigenfunction theorem**: for `c ≠ 0`, `advectionEigenfunction`
matches `g₀` at `x₀`, solves `c * φ' - lam * φ = 0`, and evolves exponentially along `s_t`. -/
theorem advectionEigenfunction_ode {c : ℝ} (hc : c ≠ 0) (lam x₀ g₀ : ℝ) :
    let φ := advectionEigenfunction c lam x₀ g₀
    φ x₀ = g₀ ∧ (∀ x : ℝ, c * deriv φ x - lam * φ x = 0) ∧
      (∀ x : ℝ, transportOp (fun _ ↦ c) lam φ x = 0) ∧
      (∀ t x : ℝ, φ (advectionFlow c t x) = Real.exp (lam * t) * φ x) := by
  intro φ
  have hd (x : ℝ) : HasDerivAt φ (Real.exp ((lam / c) * (x - x₀)) * (lam / c) * g₀) x := by
    have h0 := ((hasDerivAt_id x).sub_const x₀).const_mul (lam / c)
    rw [mul_one] at h0
    exact hd_congr φ (((Real.hasDerivAt_exp _).comp x
      (hd_congr (fun y ↦ (lam / c) * (y - x₀)) h0 fun _ ↦ rfl)).mul_const g₀) fun _ ↦ rfl
  have hode (x : ℝ) : c * deriv φ x - lam * φ x = 0 := by
    rw [(hd x).deriv]; dsimp only [φ]; rw [advectionEigenfunction_apply]; field_simp [hc]; ring
  refine ⟨by simp [φ], hode, fun x ↦ ?_, fun t x ↦ ?_⟩
  · rw [transportOp_apply, (hd x).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, ← (hd x).deriv]; exact hode x
  · simp only [φ, advectionEigenfunction_apply, advectionFlow_apply]
    rw [← mul_assoc, ← Real.exp_add]; congr 2; field_simp [hc]; ring
private lemma support_subset_tsupport_of_linear_deriv {ψ : ℝ → ℝ} (a b : ℝ) :
    Function.support (fun ξ : ℝ ↦ a * ψ ξ + b * deriv ψ ξ) ⊆ tsupport ψ := by
  intro ξ hξ; by_contra hnot
  have hev : ψ =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hd0 : deriv ψ ξ = 0 := by simpa only [deriv_const] using hev.deriv_eq
  exact hξ (by simp [hev.self_of_nhds, hd0])
/-- **Right-inverse Green integral for `constSpeedGreenSection`** on `C_c¹(ℝ)` for `c ≠ 0`. -/
theorem integral_constSpeedGreenSection_neg_transportOp {c : ℝ} (hc : c ≠ 0) (lam : ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) (x : ℝ) :
    (∫ ξ : ℝ, constSpeedGreenSection c lam x ξ * (lam * ψ ξ - c * deriv ψ ξ)) = ψ x := by
  let F : ℝ → ℝ := fun ξ ↦ -Real.exp (-(lam / c) * (ξ - x)) * ψ ξ
  let f : ℝ → ℝ := fun ξ ↦ c⁻¹ * Real.exp (-(lam / c) * (ξ - x)) * (lam * ψ ξ - c * deriv ψ ξ)
  have hcompl : ∀ ξ ∉ Ici x,
      constSpeedGreenSection c lam x ξ * (lam * ψ ξ - c * deriv ψ ξ) = 0 := fun ξ hξ ↦ by
    rw [mem_Ici] at hξ; simp [constSpeedGreenSection_apply, hξ]
  have hsplit : (∫ ξ : ℝ, constSpeedGreenSection c lam x ξ * (lam * ψ ξ - c * deriv ψ ξ)) =
      ∫ ξ in Ioi x, f ξ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Ici_eq_integral_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ by
      simp [f, constSpeedGreenSection_apply, le_of_lt hξ]
  have hderiv : ∀ ξ ∈ Ici x, HasDerivAt F (f ξ) ξ := fun ξ _ ↦ by
    have h0 := ((hasDerivAt_id ξ).sub_const x).const_mul (-(lam / c))
    rw [mul_one] at h0
    have hexp := hd_congr (fun r ↦ -Real.exp (-(lam / c) * (r - x))) (((Real.hasDerivAt_exp _).comp
      ξ (hd_congr (fun r ↦ -(lam / c) * (r - x)) h0 fun _ ↦ rfl)).neg) fun _ ↦ rfl
    refine hd_congr F ((hexp.mul ((hψ.differentiable one_ne_zero) ξ).hasDerivAt).congr_deriv ?_)
      fun _ ↦ rfl
    dsimp only [f]; field_simp [hc]; ring
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
      ((Function.support_mul_subset_right _ _).trans (by
        simpa only [sub_eq_add_neg, neg_mul] using
          support_subset_tsupport_of_linear_deriv lam (-c)))
  have hf_cont : Continuous f :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).mul
      ((continuous_const.mul hψ.continuous).sub (continuous_const.mul (hψ.continuous_deriv le_rfl)))
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have htend : Tendsto F atTop (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop (max R 0)] with ξ hξ
    have hnot : ξ ∉ tsupport ψ := fun hm ↦ by
      have hle := mem_closedBall_zero_iff.mp (hR hm)
      rw [Real.norm_eq_abs, abs_of_nonneg ((le_max_right R 0).trans hξ.le)] at hle
      linarith [le_max_left R 0]
    simp [F, image_eq_zero_of_notMem_tsupport hnot])
  rw [hsplit]
  simpa only [F, sub_self, mul_zero, Real.exp_zero, neg_one_mul, zero_sub, neg_neg] using
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (hf_cont.integrable_of_hasCompactSupport hf_supp).integrableOn htend
/-- **Distributional PDE pairing for `constSpeedGreenSection`** against `(lam + c ∂_y) ψ`. -/
theorem integral_constSpeedGreenSection_adjoint {c : ℝ} (hc : c ≠ 0) (lam : ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) (ξ : ℝ) :
    (∫ y : ℝ, constSpeedGreenSection c lam y ξ * (lam * ψ y + c * deriv ψ y)) = ψ ξ := by
  let ψ_neg : ℝ → ℝ := ψ ∘ Neg.neg
  have hd_neg (η : ℝ) : deriv ψ_neg η = -deriv ψ (-η) := by
    simpa only [ψ_neg, mul_neg, mul_one] using
      (((hψ.differentiable one_ne_zero) (-η)).hasDerivAt.comp η (hasDerivAt_neg η)).deriv
  have hsymm (η : ℝ) :
      constSpeedGreenSection c lam (-η) ξ * (lam * ψ (-η) + c * deriv ψ (-η)) =
        constSpeedGreenSection c lam (-ξ) η * (lam * ψ_neg η - c * deriv ψ_neg η) := by
    have hle : (-η ≤ ξ) ↔ (-ξ ≤ η) := neg_le
    simp only [constSpeedGreenSection_apply, hle, sub_neg_eq_add, add_comm ξ η, ψ_neg,
      Function.comp_apply, hd_neg, mul_neg, sub_neg_eq_add]
  calc (∫ y : ℝ, constSpeedGreenSection c lam y ξ * (lam * ψ y + c * deriv ψ y))
      = ∫ η : ℝ, constSpeedGreenSection c lam (-η) ξ * (lam * ψ (-η) + c * deriv ψ (-η)) :=
        (integral_neg_eq_self _ volume).symm
    _ = ∫ η : ℝ, constSpeedGreenSection c lam (-ξ) η * (lam * ψ_neg η - c * deriv ψ_neg η) :=
        integral_congr_ae (Eventually.of_forall hsymm)
    _ = ψ ξ := by
        simpa only [ψ_neg, Function.comp_apply, neg_neg] using
          integral_constSpeedGreenSection_neg_transportOp hc lam (hψ.comp contDiff_neg)
            (hsupp.comp_homeomorph (Homeomorph.neg ℝ)) (-ξ)
/-- **Exact bridge from 1D advection Green symmetrization to `laplaceKernel`**. -/
theorem integral_constSpeedGreenSection_eq_laplaceKernel {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (x y : ℝ) :
    (∫ ξ : ℝ, constSpeedGreenSection c lam x ξ * constSpeedGreenSection c lam y ξ) =
      (2 * c * lam)⁻¹ * laplaceKernel (Real.sqrt (c / lam)) x y := by
  rw [integral_constSpeedGreenSection_mul hc hlam x y, laplaceKernel_apply, Real.norm_eq_abs,
    Real.sq_sqrt (div_nonneg hc.le hlam.le)]; congr 2; field_simp [hc.ne', hlam.ne']
/-- Positive semidefiniteness of `(x, y) ↦ (2 * c * lam)⁻¹ * Real.exp (-(lam / c) * |x - y|)`. -/
theorem posSemidef_advectionSymmKernel {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    Matrix.PosSemidef fun x y : ℝ ↦ (2 * c * lam)⁻¹ * Real.exp (-(lam / c) * |x - y|) := by
  have hpsd := (posSemidef_laplaceKernel (E := ℝ) (Real.sqrt (c / lam))).smul
    (by positivity : 0 ≤ (2 * c * lam)⁻¹)
  refine (show (fun x y : ℝ ↦ (2 * c * lam)⁻¹ * laplaceKernel (Real.sqrt (c / lam)) x y) =
      fun x y : ℝ ↦ (2 * c * lam)⁻¹ * Real.exp (-(lam / c) * |x - y|) from ?_) ▸ hpsd
  ext x y; rw [laplaceKernel_apply, Real.norm_eq_abs, Real.sq_sqrt (div_nonneg hc.le hlam.le)]
  congr 2; field_simp [hc.ne', hlam.ne']
/-- Repaired causal Green function `if ξ ≤ x then c⁻¹ * exp((lam / c) * (x - ξ)) else 0`. -/
def advectionRetardedGreen (c lam x ξ : ℝ) : ℝ :=
  if ξ ≤ x then c⁻¹ * Real.exp ((lam / c) * (x - ξ)) else 0
/-- Unfolding formula for `advectionRetardedGreen`. -/
theorem advectionRetardedGreen_def (c lam x ξ : ℝ) : advectionRetardedGreen c lam x ξ =
    if ξ ≤ x then c⁻¹ * Real.exp ((lam / c) * (x - ξ)) else 0 := by rfl
@[simp, grind =] theorem advectionRetardedGreen_apply (c lam x ξ : ℝ) :
    advectionRetardedGreen c lam x ξ =
      if ξ ≤ x then c⁻¹ * Real.exp ((lam / c) * (x - ξ)) else 0 := by rfl
/-- Repaired retarded Green inversion against `(c * deriv ψ ξ - lam * ψ ξ)` for `c ≠ 0`. -/
theorem integral_advectionRetardedGreen_transportOp {c : ℝ} (hc : c ≠ 0) (lam : ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) (x : ℝ) :
    (∫ ξ : ℝ, advectionRetardedGreen c lam x ξ * (c * deriv ψ ξ - lam * ψ ξ)) = ψ x := by
  have heq (ξ : ℝ) : advectionRetardedGreen c lam x ξ * (c * deriv ψ ξ - lam * ψ ξ) =
      constSpeedGreenSection c (-lam) ξ x * ((-lam) * ψ ξ + c * deriv ψ ξ) := by
    by_cases h : ξ ≤ x
    · simp only [advectionRetardedGreen_apply, constSpeedGreenSection_apply, h, ↓reduceIte]
      rw [show (lam / c) * (x - ξ) = -(-lam / c) * (x - ξ) by ring]; ring
    · simp [advectionRetardedGreen_apply, constSpeedGreenSection_apply, h]
  rw [integral_congr_ae (Eventually.of_forall heq)]
  exact integral_constSpeedGreenSection_adjoint hc (-lam) hψ hsupp x
private def advectionBump0 : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
/-- **Literal 1D advection Green formula counterexample**: `G_lit` fails `(c ∂_x - lam) G = 0` at
`(2, 2, 1, 0)` (`-4 * exp(-1) ≠ 0`) and fails unit Dirac jump at `(2, 0)` (`2 ≠ 1`). -/
theorem advectionGreen_literal_counterexample :
    let G_lit : ℝ → ℝ → ℝ → ℝ → ℝ := fun c lam x ξ ↦
      if ξ ≤ x then Real.exp (-(lam / c) * (x - ξ)) else 0
    2 * deriv (fun y : ℝ ↦ advectionRetardedGreen 2 2 y 0) 1 -
        2 * advectionRetardedGreen 2 2 1 0 = 0 ∧
      2 * deriv (fun y : ℝ ↦ G_lit 2 2 y 0) 1 - 2 * G_lit 2 2 1 0 = -4 * Real.exp (-1) ∧
      2 * deriv (fun y : ℝ ↦ G_lit 2 2 y 0) 1 - 2 * G_lit 2 2 1 0 ≠ 0 ∧
      ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ ψ 0 = 1 ∧
        (∫ ξ : ℝ, G_lit 2 0 0 ξ * (2 * deriv ψ ξ - 0 * ψ ξ)) = 2 ∧
        (∫ ξ : ℝ, G_lit 2 0 0 ξ * (2 * deriv ψ ξ - 0 * ψ ξ)) ≠ ψ 0 := by
  intro G_lit
  have hev_rep : (fun y : ℝ ↦ advectionRetardedGreen 2 2 y 0) =ᶠ[𝓝 (1 : ℝ)]
      fun y : ℝ ↦ (2 : ℝ)⁻¹ * Real.exp y := by
    filter_upwards [lt_mem_nhds zero_lt_one] with y hy; simp [advectionRetardedGreen_apply, hy.le]
  have hd_rep : deriv (fun y : ℝ ↦ advectionRetardedGreen 2 2 y 0) 1 = (2 : ℝ)⁻¹ * Real.exp 1 := by
    rw [hev_rep.deriv_eq]; exact ((Real.hasDerivAt_exp 1).const_mul (2 : ℝ)⁻¹).deriv
  have hev_lit : (fun y : ℝ ↦ G_lit 2 2 y 0) =ᶠ[𝓝 (1 : ℝ)] fun y : ℝ ↦ Real.exp (-y) := by
    filter_upwards [lt_mem_nhds zero_lt_one] with y hy; simp [G_lit, hy.le]
  have hd_lit : deriv (fun y : ℝ ↦ G_lit 2 2 y 0) 1 = -Real.exp (-1) := by
    rw [hev_lit.deriv_eq]; simpa only [Function.comp_def, mul_neg, mul_one] using
      ((Real.hasDerivAt_exp (-1)).comp 1 (hasDerivAt_neg 1)).deriv
  have hres : 2 * deriv (fun y : ℝ ↦ G_lit 2 2 y 0) 1 - 2 * G_lit 2 2 1 0 = -4 * Real.exp (-1) := by
    rw [hd_lit]; simp [G_lit]; ring
  have hb0 : advectionBump0 0 = 1 :=
    advectionBump0.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
  have hjump :
      (∫ ξ : ℝ, G_lit 2 0 0 ξ * (2 * deriv advectionBump0 ξ - 0 * advectionBump0 ξ)) = 2 := by
    have hcongr (ξ : ℝ) : G_lit 2 0 0 ξ * (2 * deriv advectionBump0 ξ - 0 * advectionBump0 ξ) =
        2 * (advectionRetardedGreen 2 0 0 ξ *
          (2 * deriv advectionBump0 ξ - 0 * advectionBump0 ξ)) := by
      by_cases h : ξ ≤ 0 <;> simp [G_lit, advectionRetardedGreen_apply, h]
    rw [integral_congr_ae (Eventually.of_forall hcongr), integral_const_mul,
      integral_advectionRetardedGreen_transportOp two_ne_zero 0 advectionBump0.contDiff
        advectionBump0.hasCompactSupport 0, hb0, mul_one]
  refine ⟨by rw [hd_rep]; simp [advectionRetardedGreen_apply], hres,
    by rw [hres]; exact mul_ne_zero (by norm_num) (Real.exp_pos _).ne',
    advectionBump0, advectionBump0.contDiff (n := (⊤ : ℕ∞)), advectionBump0.hasCompactSupport,
    hb0, hjump, by rw [hjump, hb0]; norm_num⟩
end LinearAdvection

/-! ### 2. Continuity Equation and Compressibility Correction -/
section ContinuityEquation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- **Divergence product rule**: `div (ρ • f) x = fderiv ℝ ρ x (f x) + ρ x * div f x`. -/
theorem pointwiseDiv_smul {ρ : E → ℝ} {f : E → E} {x : E}
    (hρ : DifferentiableAt ℝ ρ x) (hf : DifferentiableAt ℝ f x) :
    TauCeti.PDE.pointwiseDiv (fun y : E ↦ ρ y • f y) x =
      fderiv ℝ ρ x (f x) + ρ x * TauCeti.PDE.pointwiseDiv f x := by
  have hfd : fderiv ℝ (fun y : E ↦ ρ y • f y) x =
      ρ x • fderiv ℝ f x + (fderiv ℝ ρ x).smulRight (f x) :=
    (hρ.hasFDerivAt.smul hf.hasFDerivAt).fderiv
  let b := stdOrthonormalBasis ℝ E
  have htr : LinearMap.trace ℝ E ((((fderiv ℝ ρ x).smulRight (f x)) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      fderiv ℝ ρ x (f x) := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    calc ∑ i, ⟪b i, ((fderiv ℝ ρ x).smulRight (f x)) (b i)⟫_ℝ
        = ∑ i, fderiv ℝ ρ x (⟪b i, f x⟫_ℝ • b i) := Finset.sum_congr rfl fun i _ ↦ by
          rw [ContinuousLinearMap.smulRight_apply, real_inner_smul_right, map_smul, smul_eq_mul,
            mul_comm]
      _ = fderiv ℝ ρ x (∑ i, ⟪b i, f x⟫_ℝ • b i) := (map_sum (fderiv ℝ ρ x) _ _).symm
      _ = fderiv ℝ ρ x (f x) := by rw [b.sum_repr' (f x)]
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply, hfd,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add, map_smul,
    smul_eq_mul, htr, add_comm]
/-- Pointwise solenoidal simplification: if `div f x = 0`, then `div (ρ • f) x = Dρ(x)(f(x))`. -/
theorem pointwiseDiv_smul_of_div_eq_zero {ρ : E → ℝ} {f : E → E} {x : E}
    (hρ : DifferentiableAt ℝ ρ x) (hf : DifferentiableAt ℝ f x)
    (hdiv : TauCeti.PDE.pointwiseDiv f x = 0) :
    TauCeti.PDE.pointwiseDiv (fun y : E ↦ ρ y • f y) x = fderiv ℝ ρ x (f x) := by
  rw [pointwiseDiv_smul hρ hf, hdiv, mul_zero, add_zero]
/-- On an open set `Ω` where `f` is divergence-free, `div (ρ • f) x = Dρ(x)(f(x))` for `x ∈ Ω`. -/
theorem pointwiseDiv_smul_of_divergenceFreeOn {Ω : Set E} (hΩ : IsOpen Ω) {ρ : E → ℝ} {f : E → E}
    (hf : TauCeti.PDE.IsClassicalDivergenceFreeOn Ω f) {x : E} (hx : x ∈ Ω)
    (hρ : DifferentiableAt ℝ ρ x) :
    TauCeti.PDE.pointwiseDiv (fun y : E ↦ ρ y • f y) x = fderiv ℝ ρ x (f x) :=
  pointwiseDiv_smul_of_div_eq_zero hρ (hf.differentiableOn.differentiableAt (hΩ.mem_nhds hx))
    (hf.pointwiseDiv_eq_zero hx)
/-- **Solenoidal continuity-to-Koopman operator reduction** on an open divergence-free domain. -/
theorem continuityOp_eq_transportOp_of_divergenceFreeOn {Ω : Set E} (hΩ : IsOpen Ω) {φ : E → ℝ}
    {f : E → E} (hf : TauCeti.PDE.IsClassicalDivergenceFreeOn Ω f) (lam : ℝ) {x : E} (hx : x ∈ Ω)
    (hφ : DifferentiableAt ℝ φ x) :
    TauCeti.PDE.pointwiseDiv (fun y : E ↦ φ y • f y) x - lam * φ x = transportOp f lam φ x := by
  rw [pointwiseDiv_smul_of_divergenceFreeOn hΩ hf hx hφ, transportOp_apply]
/-- Equivalence of `∂_t ρ + div (ρ f) = 0` and `∂_t ρ + f · ∇ ρ = 0` when `div f = 0` on `Ω`. -/
theorem continuity_pde_iff_transport_of_divergenceFreeOn {Ω : Set E} (hΩ : IsOpen Ω)
    {ρ : ℝ → E → ℝ} {f : E → E} (hf : TauCeti.PDE.IsClassicalDivergenceFreeOn Ω f) (t : ℝ)
    {x : E} (hx : x ∈ Ω) (hρx : DifferentiableAt ℝ (ρ t) x) :
    deriv (fun s : ℝ ↦ ρ s x) t + TauCeti.PDE.pointwiseDiv (fun y : E ↦ ρ t y • f y) x = 0 ↔
      deriv (fun s : ℝ ↦ ρ s x) t + fderiv ℝ (ρ t) x (f x) = 0 := by
  rw [pointwiseDiv_smul_of_divergenceFreeOn hΩ hf hx hρx]
omit [FiniteDimensional ℝ E] in
/-- **Compressible Lagrangian characteristic attenuation**: `exp(-∫_0^t div f) * ρ₀ x` solves
`ρ_traj' = -(div f) * ρ_traj` and preserves `exp(∫_0^t div f) * ρ_traj = ρ₀ x`. -/
theorem continuity_characteristic_attenuation {s : ℝ → E → E} {f : E → E} (ρ₀ : E → ℝ) (x : E)
    (hdiv_cont : Continuous (fun r : ℝ ↦ TauCeti.PDE.pointwiseDiv f (s r x))) :
    let ρ_traj : ℝ → ℝ := fun t ↦
      Real.exp (-∫ r in (0 : ℝ)..t, TauCeti.PDE.pointwiseDiv f (s r x)) * ρ₀ x
    ρ_traj 0 = ρ₀ x ∧
      (∀ t : ℝ, HasDerivAt ρ_traj (-TauCeti.PDE.pointwiseDiv f (s t x) * ρ_traj t) t) ∧
      (∀ t : ℝ, Real.exp (∫ r in (0 : ℝ)..t, TauCeti.PDE.pointwiseDiv f (s r x)) * ρ_traj t =
        ρ₀ x) ∧
      (∀ t : ℝ, HasDerivAt (fun r : ℝ ↦
        Real.exp (∫ u in (0 : ℝ)..r, TauCeti.PDE.pointwiseDiv f (s u x)) * ρ_traj r) 0 t) := by
  intro ρ_traj
  have hinv (t : ℝ) :
      Real.exp (∫ r in (0 : ℝ)..t, TauCeti.PDE.pointwiseDiv f (s r x)) * ρ_traj t = ρ₀ x := by
    dsimp only [ρ_traj]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  refine ⟨by simp [ρ_traj], fun t ↦ ?_, hinv, fun t ↦ hd_congr _ (hasDerivAt_const t (ρ₀ x)) hinv⟩
  have hint := intervalIntegral.integral_hasDerivAt_right (hdiv_cont.intervalIntegrable 0 t)
    (hdiv_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hdiv_cont.continuousAt
  refine hd_congr ρ_traj ((((Real.hasDerivAt_exp _).comp t
    (hd_congr (fun u ↦ -∫ r in (0 : ℝ)..u, TauCeti.PDE.pointwiseDiv f (s r x)) hint.neg
      fun _ ↦ rfl)).mul_const (ρ₀ x)).congr_deriv (by dsimp only [ρ_traj]; ring)) fun _ ↦ rfl
/-- **Compressible continuity-operator discrepancy counterexample** on `ℝ²` (`f = id`, `φ = 1`). -/
theorem continuity_compressible_discrepancy_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    ¬ TauCeti.PDE.IsClassicalDivergenceFreeOn univ f ∧
      TauCeti.PDE.pointwiseDiv (fun x ↦ φ x • f x) 0 = 2 ∧ fderiv ℝ φ 0 (f 0) = 0 ∧
      TauCeti.PDE.pointwiseDiv (fun x ↦ φ x • f x) 0 - 0 * φ 0 ≠ transportOp f (0 : ℝ) φ 0 := by
  intro f φ
  have hdiv : TauCeti.PDE.pointwiseDiv (fun x ↦ φ x • f x) 0 = 2 := by
    simpa only [φ, f, one_smul] using TauCeti.PDE.pointwiseDiv_id_euclideanFinTwo 0
  exact ⟨TauCeti.PDE.not_isClassicalDivergenceFreeOn_id_euclideanFinTwo univ_nonempty, hdiv,
    by simp [φ], by rw [hdiv, transportOp_apply]; simp [φ]⟩
/-- Concrete solenoidal witness on `ℝ²` via `TauCeti.PDE.planarShearVelocity ψ`. -/
theorem continuity_planarShearVelocity_witness {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : Differentiable ℝ φ) (lam : ℝ) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn univ (TauCeti.PDE.planarShearVelocity ψ) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        TauCeti.PDE.pointwiseDiv (fun y ↦ φ y • TauCeti.PDE.planarShearVelocity ψ y) x -
          lam * φ x = transportOp (TauCeti.PDE.planarShearVelocity ψ) lam φ x := by
  have hdiv := TauCeti.PDE.isClassicalDivergenceFreeOn_planarShearVelocity hψ univ
  exact ⟨hdiv, fun x ↦
    continuityOp_eq_transportOp_of_divergenceFreeOn isOpen_univ hdiv lam (mem_univ x) (hφ x)⟩
end ContinuityEquation

/-! ### 3. Liouville Equation in Hamiltonian Phase Space -/
section LiouvilleEquation
section AbstractSymplectic
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
/-- Directional-derivative representation `ω₀.poissonBracket ρ H z = Dρ(z)(X_H(z))`. -/
theorem liouville_poissonBracket_eq_fderiv (ω₀ : TauCeti.SymplecticForm V) (ρ H : V → ℝ) (z : V) :
    ω₀.poissonBracket ρ H z = fderiv ℝ ρ z (ω₀.hamiltonianVectorField H z) :=
  ω₀.poissonBracket_eq_fderiv ρ H z
/-- Exact identity `{φ, H} - lam * φ = transportOp (ω₀.hamiltonianVectorField H) lam φ`. -/
theorem liouville_operator_eq_transportOp (ω₀ : TauCeti.SymplecticForm V) (H φ : V → ℝ) (lam : ℝ)
    (z : V) :
    ω₀.poissonBracket φ H z - lam * φ z = transportOp (ω₀.hamiltonianVectorField H) lam φ z := by
  rw [ω₀.poissonBracket_eq_fderiv, transportOp_apply]
/-- **Liouville–Koopman PDE equivalence**: `∂_t ρ + {ρ, H} = 0` iff `∂_t ρ + X_H · ∇ ρ = 0`. -/
theorem liouville_pde_iff_transport (ω₀ : TauCeti.SymplecticForm V) (H : V → ℝ) (ρ : ℝ → V → ℝ)
    (t : ℝ) (z : V) :
    deriv (fun s : ℝ ↦ ρ s z) t + ω₀.poissonBracket (ρ t) H z = 0 ↔
      deriv (fun s : ℝ ↦ ρ s z) t + fderiv ℝ (ρ t) z (ω₀.hamiltonianVectorField H z) = 0 := by
  rw [ω₀.poissonBracket_eq_fderiv]
/-- **Hamiltonian energy conservation**: `H (s t z) = H z` along trajectories of `X_H`. -/
theorem hamiltonian_energy_conservation (ω₀ : TauCeti.SymplecticForm V) {H : V → ℝ}
    (hH : Differentiable ℝ H) {s : ℝ → V → V} {z : V} (hs0 : s 0 z = z)
    (hs_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ s r z) (ω₀.hamiltonianVectorField H (s t z)) t)
    (t : ℝ) : H (s t z) = H z := by
  have hd (r : ℝ) : HasDerivAt (fun u : ℝ ↦ H (s u z)) 0 r := by
    have h0 := (hH (s r z)).hasFDerivAt.comp_hasDerivAt r (hs_ode r)
    rw [ω₀.fderiv_apply_hamiltonianVectorField] at h0; exact hd_congr _ h0 fun _ ↦ rfl
  exact (is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) t
    0).trans (congrArg H hs0)
/-- Complex backward-characteristic recovery for Liouville eigenfunctions from hypersurface `S`. -/
theorem liouville_characteristics_hypersurface_recovery (ω₀ : TauCeti.SymplecticForm V) {H : V → ℝ}
    {s : ℝ → V → V} {S : Set V} {φ g₀ : V → ℂ} {T : V → ℝ} {lam : ℂ} {z : V} (hs0 : s 0 z = z)
    (hs_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ s r z) (ω₀.hamiltonianVectorField H (s t z)) t)
    (hφ : ∀ t : ℝ, DifferentiableAt ℝ φ (s t z))
    (hpde : ∀ t : ℝ, fderiv ℝ φ (s t z) (ω₀.hamiltonianVectorField H (s t z)) = lam * φ (s t z))
    (hg₀ : ∀ w ∈ S, φ w = g₀ w) (hT : s (-T z) z ∈ S) :
    φ z = Complex.exp (lam * T z) * g₀ (s (-T z) z) :=
  characteristics_hypersurface_recovery
    (fun t ↦ (characteristics_solution hs0 hs_ode hφ hpde t).1) hg₀ hT
/-- Real Poisson-bracket backward-characteristic recovery for `{φ, H} = lam * φ` from `S`. -/
theorem liouville_characteristics_hypersurface_recovery_real (ω₀ : TauCeti.SymplecticForm V)
    {H : V → ℝ} {s : ℝ → V → V} {S : Set V} {φ g₀ : V → ℝ} {T : V → ℝ} {lam : ℝ} {z : V}
    (hs0 : s 0 z = z)
    (hs_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ s r z) (ω₀.hamiltonianVectorField H (s t z)) t)
    (hφ : ∀ t : ℝ, DifferentiableAt ℝ φ (s t z))
    (hpde : ∀ t : ℝ, ω₀.poissonBracket φ H (s t z) = lam * φ (s t z))
    (hg₀ : ∀ w ∈ S, φ w = g₀ w) (hT : s (-T z) z ∈ S) :
    φ z = Real.exp (lam * T z) * g₀ (s (-T z) z) :=
  characteristics_hypersurface_recovery_real
    (fun t ↦ (characteristics_solution_real hs0 hs_ode hφ
      (fun r ↦ by rw [← ω₀.poissonBracket_eq_fderiv]; exact hpde r) t).1) hg₀ hT
/-- Shifted Laplace resolvent identity along Hamiltonian phase-space flows for `lam.re < α`. -/
theorem liouville_resolvent_along_flow_shifted (ω₀ : TauCeti.SymplecticForm V) {H : V → ℝ}
    {α : ℝ} {lam : ℂ} (hα : lam.re < α) {s : ℝ → V → V} {ψ : V → ℂ} {z : V} (hs0 : s 0 z = z)
    (hs_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ s r z) (ω₀.hamiltonianVectorField H (s t z)) t)
    (hψ_diff : ∀ t : ℝ, DifferentiableAt ℝ ψ (s t z))
    (hψ_cont : Continuous (fun t : ℝ ↦ fderiv ℝ ψ (s t z) (ω₀.hamiltonianVectorField H (s t z))))
    (hψ_bdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖ψ (s t z)‖ ≤ M)
    (hψ_dbdd : ∃ M' : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖fderiv ℝ ψ (s t z) (ω₀.hamiltonianVectorField H (s t z))‖ ≤ M') :
    ∫ t in Ioi (0 : ℝ),
      Complex.exp (-((α : ℂ) - lam) * t) * (((α : ℂ) - lam) * ψ (s t z) -
        fderiv ℝ ψ (s t z) (ω₀.hamiltonianVectorField H (s t z))) = ψ z :=
  resolvent_along_flow_shifted hα hs0 hs_ode hψ_diff hψ_cont hψ_bdd hψ_dbdd
end AbstractSymplectic

section HarmonicOscillatorWitness
/-- Planar harmonic-oscillator Hamiltonian `H(q, p) = (q² + p²) / 2` on `ℝ × ℝ`. -/
def harmonicOscillatorHamiltonian (z : ℝ × ℝ) : ℝ := (z.1 ^ 2 + z.2 ^ 2) / 2
/-- Unfolding formula for `harmonicOscillatorHamiltonian`. -/
theorem harmonicOscillatorHamiltonian_def (z : ℝ × ℝ) :
    harmonicOscillatorHamiltonian z = (z.1 ^ 2 + z.2 ^ 2) / 2 := by rfl
@[simp, grind =] theorem harmonicOscillatorHamiltonian_apply (z : ℝ × ℝ) :
    harmonicOscillatorHamiltonian z = (z.1 ^ 2 + z.2 ^ 2) / 2 := by rfl
/-- Symplectic rotation flow `s_t(q, p) = (cos t * q + sin t * p, -sin t * q + cos t * p)`. -/
def harmonicOscillatorFlow (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos t * z.1 + Real.sin t * z.2, -Real.sin t * z.1 + Real.cos t * z.2)
/-- Unfolding formula for `harmonicOscillatorFlow`. -/
theorem harmonicOscillatorFlow_def (t : ℝ) (z : ℝ × ℝ) : harmonicOscillatorFlow t z =
    (Real.cos t * z.1 + Real.sin t * z.2, -Real.sin t * z.1 + Real.cos t * z.2) := by rfl
@[simp, grind =] theorem harmonicOscillatorFlow_apply (t : ℝ) (z : ℝ × ℝ) :
    harmonicOscillatorFlow t z =
      (Real.cos t * z.1 + Real.sin t * z.2, -Real.sin t * z.1 + Real.cos t * z.2) := by rfl
/-- Complex ladder Koopman mode `φ(q, p) = q + i p` of the planar harmonic oscillator. -/
def harmonicOscillatorMode (z : ℝ × ℝ) : ℂ := (z.1 : ℂ) + Complex.I * (z.2 : ℂ)
/-- Unfolding formula for `harmonicOscillatorMode`. -/
theorem harmonicOscillatorMode_def (z : ℝ × ℝ) :
    harmonicOscillatorMode z = (z.1 : ℂ) + Complex.I * (z.2 : ℂ) := by rfl
@[simp, grind =] theorem harmonicOscillatorMode_apply (z : ℝ × ℝ) :
    harmonicOscillatorMode z = (z.1 : ℂ) + Complex.I * (z.2 : ℂ) := by rfl
private lemma hasFDerivAt_harmonicOscillatorHamiltonian (z : ℝ × ℝ) :
    HasFDerivAt harmonicOscillatorHamiltonian ((innerSL ℝ z.1).coprod (innerSL ℝ z.2)) z := by
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) _ z := hasFDerivAt_fst (𝕜 := ℝ)
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) _ z := hasFDerivAt_snd (𝕜 := ℝ)
  have hsum : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 * w.1 + w.2 * w.2) _ z :=
    ((hfst.mul hfst).add (hsnd.mul hsnd)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hhalf : HasFDerivAt harmonicOscillatorHamiltonian _ z :=
    (hsum.const_mul (2 : ℝ)⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp [harmonicOscillatorHamiltonian_apply, sq, div_eq_inv_mul])
  exact hhalf.congr_fderiv (ContinuousLinearMap.ext fun p ↦ by
    simp [ContinuousLinearMap.coprod_apply, innerSL_apply_apply]; ring)
/-- Canonical Hamiltonian vector field `X_H(q, p) = (p, -q)` of `harmonicOscillatorHamiltonian`. -/
theorem hamiltonianVectorField_harmonicOscillator (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      harmonicOscillatorHamiltonian z = (z.2, -z.1) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_harmonicOscillatorHamiltonian z)
/-- `harmonicOscillatorFlow` solves Hamilton's equations under `TauCeti.stdSymplecticForm`. -/
theorem hasDerivAt_harmonicOscillatorFlow (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ harmonicOscillatorFlow r z)
      ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        harmonicOscillatorHamiltonian (harmonicOscillatorFlow t z)) t := by
  rw [hamiltonianVectorField_harmonicOscillator]
  have h1 := hd_congr (fun r ↦ Real.cos r * z.1 + Real.sin r * z.2)
    (((Real.hasDerivAt_cos t).mul_const z.1).add
      ((Real.hasDerivAt_sin t).mul_const z.2)) fun _ ↦ rfl
  have h2 := hd_congr (fun r ↦ -Real.sin r * z.1 + Real.cos r * z.2)
    ((((Real.hasDerivAt_sin t).neg.mul_const z.1).add
      ((Real.hasDerivAt_cos t).mul_const z.2)).congr_deriv
      (show -Real.cos t * z.1 + -Real.sin t * z.2 = -(Real.cos t * z.1 + Real.sin t * z.2)
        by ring)) fun _ ↦ rfl
  exact h1.prodMk h2
/-- Energy conservation `H(s_t(z)) = H(z)` along `harmonicOscillatorFlow`. -/
theorem harmonicOscillator_energy_conservation (t : ℝ) (z : ℝ × ℝ) :
    harmonicOscillatorHamiltonian (harmonicOscillatorFlow t z) =
      harmonicOscillatorHamiltonian z :=
  hamiltonian_energy_conservation (TauCeti.stdSymplecticForm (V := ℝ))
    (fun w ↦ (hasFDerivAt_harmonicOscillatorHamiltonian w).differentiableAt)
    (by simp [harmonicOscillatorFlow_apply]) (hasDerivAt_harmonicOscillatorFlow z) t
/-- **Harmonic-oscillator Liouville–Koopman eigenfunction witness** (`λ = -i`, `φ = q + i p`). -/
theorem harmonicOscillatorMode_eigenfunction (t : ℝ) (z : ℝ × ℝ) :
    let X_H := (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      harmonicOscillatorHamiltonian
    transportOp X_H (-Complex.I) harmonicOscillatorMode z = 0 ∧
      harmonicOscillatorMode (harmonicOscillatorFlow t z) =
        Complex.exp (-Complex.I * t) * harmonicOscillatorMode z := by
  intro X_H
  let L : ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hL (w : ℝ × ℝ) : HasFDerivAt harmonicOscillatorMode L w := by
    have hfun : (fun p : ℝ × ℝ ↦ ⇑L p) = harmonicOscillatorMode := by
      ext p; simp [L, harmonicOscillatorMode_apply]
    simpa only [hfun] using L.hasFDerivAt (x := w)
  have hpde (w : ℝ × ℝ) : fderiv ℝ harmonicOscillatorMode w (X_H w) =
      -Complex.I * harmonicOscillatorMode w := by
    rw [(hL w).fderiv]; dsimp only [X_H]; rw [hamiltonianVectorField_harmonicOscillator]
    simp [L, harmonicOscillatorMode_apply]; ring_nf; rw [Complex.I_sq]; ring
  exact ⟨transportOp_eq_zero_iff.mpr (hpde z), (characteristics_solution
    (by simp [harmonicOscillatorFlow_apply]) (hasDerivAt_harmonicOscillatorFlow z)
    (fun _ ↦ (hL _).differentiableAt) (fun _ ↦ hpde _) t).1⟩
end HarmonicOscillatorWitness
end LiouvilleEquation

/-! ### 4. Transport Equation with Decay and Compact-Flow `L²` Resolvent Obstruction -/
section DampedTransport
/-- Damped backward-characteristic evolution `exp(-γ * t) * u₀(s_{-t}(x))`. -/
def dampedKoopman {E : Type*} (γ : ℝ) (s : ℝ → E → E) (t : ℝ) (u₀ : E → ℝ) (x : E) : ℝ :=
  Real.exp (-γ * t) * u₀ (s (-t) x)
/-- Unfolding formula for `dampedKoopman`. -/
theorem dampedKoopman_def {E : Type*} (γ : ℝ) (s : ℝ → E → E) (t : ℝ) (u₀ : E → ℝ) (x : E) :
    dampedKoopman γ s t u₀ x = Real.exp (-γ * t) * u₀ (s (-t) x) := by rfl
@[simp, grind =] theorem dampedKoopman_apply {E : Type*} (γ : ℝ) (s : ℝ → E → E) (t : ℝ)
    (u₀ : E → ℝ) (x : E) : dampedKoopman γ s t u₀ x = Real.exp (-γ * t) * u₀ (s (-t) x) := by rfl
/-- Initial-time identity `dampedKoopman γ s 0 u₀ x = u₀ x` when `s 0 x = x`. -/
theorem dampedKoopman_zero {E : Type*} (γ : ℝ) {s : ℝ → E → E} (hs0 : ∀ x : E, s 0 x = x)
    (u₀ : E → ℝ) (x : E) : dampedKoopman γ s 0 u₀ x = u₀ x := by simp [hs0 x]
/-- Semigroup law for `dampedKoopman γ s` along a two-sided additive flow `s`. -/
theorem dampedKoopman_add {E : Type*} (γ : ℝ) {s : ℝ → E → E}
    (hs_add : ∀ r₁ r₂ : ℝ, ∀ x : E, s (r₁ + r₂) x = s r₁ (s r₂ x))
    (t₁ t₂ : ℝ) (u₀ : E → ℝ) (x : E) :
    dampedKoopman γ s (t₁ + t₂) u₀ x = dampedKoopman γ s t₁ (dampedKoopman γ s t₂ u₀) x := by
  simp only [dampedKoopman_apply, ← hs_add (-t₂) (-t₁) x, show -t₂ + -t₁ = -(t₁ + t₂) by ring]
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
/-- **Damped transport PDE**: `dampedKoopman γ s t u₀` solves `∂_t u + f · ∇ u = -γ u`. -/
theorem dampedKoopman_pde {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (γ : ℝ)
    {s : ℝ → E → E} {f : E → E} (hs0 : ∀ y : E, s 0 y = y)
    (hs_add : ∀ r₁ r₂ : ℝ, ∀ y : E, s (r₁ + r₂) y = s r₁ (s r₂ y))
    (hs_ode : ∀ r : ℝ, ∀ y : E, HasDerivAt (fun τ : ℝ ↦ s τ y) (f (s r y)) r)
    (hs_diff : ∀ r : ℝ, Differentiable ℝ (s r)) {u₀ : E → ℝ} (hu₀ : Differentiable ℝ u₀)
    (t : ℝ) (x : E) : deriv (fun r : ℝ ↦ dampedKoopman γ s r u₀ x) t +
      fderiv ℝ (dampedKoopman γ s t u₀) x (f x) = -γ * dampedKoopman γ s t u₀ x := by
  let D : ℝ := fderiv ℝ u₀ (s (-t) x) (f (s (-t) x))
  have horb_pos (r : ℝ) : HasDerivAt (fun τ ↦ u₀ (s τ x)) (fderiv ℝ u₀ (s r x) (f (s r x))) r :=
    hd_congr _ ((hu₀ (s r x)).hasFDerivAt.comp_hasDerivAt r (hs_ode r x)) fun _ ↦ rfl
  have horb_neg : HasDerivAt (fun r : ℝ ↦ u₀ (s (-r) x)) (-D) t := by
    simpa only [D, Function.comp_def, mul_neg, mul_one] using
      (horb_pos (-t)).comp t (hasDerivAt_neg t)
  have h0 := (Real.hasDerivAt_exp (-γ * t)).comp t ((hasDerivAt_id t).const_mul (-γ))
  rw [mul_one] at h0
  have ht_deriv := hd_congr (fun r ↦ dampedKoopman γ s r u₀ x)
    ((hd_congr (fun r ↦ Real.exp (-γ * r)) h0 fun _ ↦ rfl).mul horb_neg) fun _ ↦ rfl
  have hfx : HasFDerivAt (dampedKoopman γ s t u₀)
      (fderiv ℝ (dampedKoopman γ s t u₀) x) (s 0 x) := by
    rw [hs0 x]; exact (((hu₀.comp (hs_diff (-t))).const_mul (Real.exp (-γ * t))) x).hasFDerivAt
  have hx1 := hd_congr (fun τ ↦ dampedKoopman γ s t u₀ (s τ x))
    (hfx.comp_hasDerivAt 0 ((hs_ode 0 x).congr_deriv (by rw [hs0 x]))) fun _ ↦ rfl
  have hx2 : HasDerivAt (fun τ ↦ dampedKoopman γ s t u₀ (s τ x)) (Real.exp (-γ * t) * D) 0 := by
    have hshift := hd_congr (fun τ ↦ -t + τ) ((hasDerivAt_id (0 : ℝ)).const_add (-t)) fun _ ↦ rfl
    have horb_t0 : HasDerivAt (fun τ : ℝ ↦ u₀ (s τ x)) D (-t + 0) := by
      simpa only [D, add_zero] using horb_pos (-t)
    have hc := (horb_t0.comp (0 : ℝ) hshift).const_mul (Real.exp (-γ * t))
    rw [mul_one] at hc; exact hd_congr _ hc fun τ ↦ by simp [dampedKoopman_apply, hs_add (-t) τ x]
  rw [ht_deriv.deriv, hx1.unique hx2, dampedKoopman_apply]; ring
/-- Spectral-shift equivalence `(f · ∇ + γ) φ = μ φ ↔ transportOp f (μ - γ) φ x = 0`. -/
theorem damped_eigenvalue_iff_transportOp {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [RCLike 𝕜] (f : E → E) (γ μ : 𝕜) (φ : E → 𝕜) (x : E) :
    fderiv ℝ φ x (f x) + γ * φ x = μ * φ x ↔ transportOp f (μ - γ) φ x = 0 := by
  rw [transportOp_eq_zero_iff]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
/-- Steady-state specialization `f · ∇ φ + γ φ = 0 ↔ transportOp f (-γ) φ x = 0`. -/
theorem damped_steadyState_iff_transportOp {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [RCLike 𝕜] (f : E → E) (γ : 𝕜) (φ : E → 𝕜) (x : E) :
    fderiv ℝ φ x (f x) + γ * φ x = 0 ↔ transportOp f (-γ) φ x = 0 := by
  simpa only [zero_mul, zero_sub] using damped_eigenvalue_iff_transportOp f γ 0 φ x
/-- Characteristic hypersurface recovery for `(f · ∇ + γ) φ = μ φ` along `s`. -/
theorem damped_characteristics_hypersurface_recovery_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : ℝ → E → E} {f : E → E} {S : Set E} {φ g₀ : E → ℝ} {T : E → ℝ}
    {γ μ : ℝ} {x : E} (hs0 : s 0 x = x)
    (hs_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ s r x) (f (s t x)) t)
    (hφ : ∀ t : ℝ, DifferentiableAt ℝ φ (s t x))
    (hpde : ∀ t : ℝ, fderiv ℝ φ (s t x) (f (s t x)) + γ * φ (s t x) = μ * φ (s t x))
    (hg₀ : ∀ z ∈ S, φ z = g₀ z) (hT : s (-T x) x ∈ S) :
    φ x = Real.exp ((μ - γ) * T x) * g₀ (s (-T x) x) :=
  characteristics_hypersurface_recovery_real (fun t ↦ (characteristics_solution_real hs0 hs_ode hφ
    (fun r ↦ transportOp_eq_zero_iff.mp
      ((damped_eigenvalue_iff_transportOp f γ μ φ (s r x)).mp (hpde r))) t).1) hg₀ hT
/-- **Damped Laplace resolvent identity** along `s` for `0 < α + γ`. -/
theorem damped_resolvent_along_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α γ : ℝ} (hαγ : 0 < α + γ) {s : ℝ → E → E} {f : E → E} {ψ : E → ℝ} {x : E}
    (hs0 : s 0 x = x) (hs_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ s r x) (f (s t x)) t)
    (hψ_diff : ∀ t : ℝ, DifferentiableAt ℝ ψ (s t x))
    (hψ_cont_deriv : Continuous (fun t : ℝ ↦ fderiv ℝ ψ (s t x) (f (s t x))))
    (hψ_bdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |ψ (s t x)| ≤ M)
    (hψ_deriv_bdd : ∃ M' : ℝ, ∀ t : ℝ, 0 ≤ t → |fderiv ℝ ψ (s t x) (f (s t x))| ≤ M') :
    ∫ t in Ioi (0 : ℝ), Real.exp (-α * t) *
      (Real.exp (-γ * t) * ((α + γ) * ψ (s t x) - fderiv ℝ ψ (s t x) (f (s t x)))) = ψ x := by
  have hcongr (t : ℝ) : Real.exp (-α * t) *
      (Real.exp (-γ * t) * ((α + γ) * ψ (s t x) - fderiv ℝ ψ (s t x) (f (s t x)))) =
      Real.exp (-(α + γ) * t) * ((α + γ) * ψ (s t x) - fderiv ℝ ψ (s t x) (f (s t x))) := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hcongr t]
  exact resolvent_along_flow hαγ hs0 hs_ode hψ_diff hψ_cont_deriv hψ_bdd hψ_deriv_bdd
private def diracBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
private def diracPsiSeq (n : ℕ) (x : ℝ) : ℝ := diracBump ((n + 1 : ℝ) * x)
private lemma support_diracPsiSeq_subset (n : ℕ) :
    Function.support (diracPsiSeq n) ⊆ Icc (-1 : ℝ) 1 := by
  intro x hx; rw [Function.mem_support] at hx; refine abs_le.mp (le_of_lt ?_)
  by_contra h
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hr : diracBump.rOut = 1 := rfl
  refine hx (diracBump.zero_of_le_dist ?_)
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg (zero_le_one.trans hn1), hr]
  exact (not_lt.mp h).trans (le_mul_of_one_le_left (abs_nonneg x) hn1)
/-- **Compact-invariant-flow counterexample to `K_α(·, y) ∈ L²(Ω)`** (`f = 0` on `Ioo (-2) 2`). -/
theorem not_exists_l2_resolvent_stationary_compact_flow :
    let Ω : Set ℝ := Ioo (-2 : ℝ) 2; let K : Set ℝ := Icc (-1 : ℝ) 1; let f : ℝ → ℝ := 0
    let hf : LipschitzWith 0 f := LipschitzWith.const 0
    ContDiff ℝ (⊤ : ℕ∞) f ∧ IsCompact K ∧ K ⊆ Ω ∧ (0 : ℝ) ∈ K ∧
      (∀ t : ℝ, ∀ x ∈ K, globalFlow f hf t x ∈ K) ∧
      ¬ ∃ k : Lp ℝ 2 (volume.restrict Ω),
        ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
          (∫ x in Ω, k x * (1 * ψ x + fderiv ℝ ψ x (f x))) = ψ 0 := by
  intro Ω K f hf
  have hK_sub : K ⊆ Ω := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hflow_id (t x : ℝ) : globalFlow f hf t x = x := by
    have hd (r : ℝ) := hasDerivAt_globalFlow f hf x r
    exact (is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt)
      (fun r ↦ (hd r).deriv) t 0).trans (globalFlow_zero f hf x)
  refine ⟨contDiff_const, isCompact_Icc, hK_sub, ⟨by norm_num, by norm_num⟩,
    fun t x hx ↦ by rwa [hflow_id t x], fun ⟨k, hk⟩ ↦ ?_⟩
  let μ : Measure ℝ := volume.restrict Ω
  have : Fact (volume Ω < ⊤) := ⟨by simp [Ω, Real.volume_Ioo]⟩
  have hk_int : Integrable (fun x : ℝ ↦ (k : ℝ → ℝ) x) μ := (Lp.memLp k).integrable one_le_two
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun x : ℝ ↦ (k : ℝ → ℝ) x * diracPsiSeq n x) μ :=
    (Lp.aestronglyMeasurable k).mul
      (diracBump.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖(k : ℝ → ℝ) x * diracPsiSeq n x‖ ≤ ‖(k : ℝ → ℝ) x‖ :=
    Eventually.of_forall fun x ↦ by
      dsimp only [diracPsiSeq]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (diracBump.nonneg' ((n + 1 : ℝ) * x))]
      exact mul_le_of_le_one_right (abs_nonneg _) diracBump.le_one
  have hae_ne : ∀ᵐ x ∂μ, x ≠ 0 := ae_restrict_of_ae (by
    rw [ae_iff, show {x : ℝ | ¬ x ≠ 0} = {(0 : ℝ)} by ext x; simp, Real.volume_singleton])
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (k : ℝ → ℝ) x * diracPsiSeq n x) atTop (𝓝 0) := by
    filter_upwards [hae_ne] with x hx; refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / |x|)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hpos : 0 < |x| := abs_pos.mpr hx
    have hle : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hn
    have hr : diracBump.rOut = 1 := rfl
    have hdist : diracBump.rOut ≤ dist ((n + 1 : ℝ) * x) 0 := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (le_add_of_nonneg_of_le (Nat.cast_nonneg n) zero_le_one), hr]
      exact ((div_lt_iff₀ hpos).mp hN).le.trans (mul_le_mul_of_nonneg_right hle hpos.le)
    simp [diracPsiSeq, diracBump.zero_of_le_dist hdist]
  have htend := tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ ‖(k : ℝ → ℝ) x‖)
    hmeas hk_int.norm hdom hlim
  have hval (n : ℕ) : (∫ x, (k : ℝ → ℝ) x * diracPsiSeq n x ∂μ) = 1 := by
    have heq := hk (diracPsiSeq n)
      ((diracBump.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.mul contDiff_id))
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support_diracPsiSeq_subset n))
      ((closure_minimal (support_diracPsiSeq_subset n) isClosed_Icc).trans hK_sub)
    simp only [f, Pi.zero_apply, map_zero, add_zero, one_mul] at heq
    refine heq.trans (by
      dsimp only [diracPsiSeq]; rw [mul_zero]
      exact diracBump.one_of_mem_closedBall (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 2)))
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds
    (by simpa only [integral_zero] using htend.congr hval))
end DampedTransport
end Papers.arxiv_2603_06872
