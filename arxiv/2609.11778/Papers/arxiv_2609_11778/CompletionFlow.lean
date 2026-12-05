module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Krantz, Pritpal Matharu, and
Anna-Karin Tornberg, "Tolerance-driven close evaluation of the Stokes double layer potential on
axisymmetric surfaces", arXiv:2609.11778 (v1), https://arxiv.org/abs/2609.11778v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_11778.StressletKernel

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Three-Dimensional Stokeslet, Rotlet, and Multi-Particle Completion Flows

This module formalizes the three-dimensional Stokeslet and rotlet singular kernels and the
multi-particle Power–Miranda completion velocity and pressure fields on `EuclideanSpace ℝ (Fin 3)`
for Stokes mobility and resistance problems (`arXiv:2609.11778v1`, Section 2.1), proved under
standard Lean axioms and bridged directly to `TauCeti.PDE.stokesletVel` and
`TauCeti.PDE.IsHomogeneousStokesOn`.

## Main declarations

* `stokesletTensor`, `stokesletApply`, `inv_eight_pi_smul_stokesletApply`,
  `isHomogeneousStokesOn_inv_eight_pi_stokesletApply`: three-dimensional Stokeslet
  $\mathcal{S}_{ij}(r) = \delta_{ij}/\|r\| + r_i r_j / \|r\|^3$, bridged to
  `TauCeti.PDE.stokesletVel 3 1`.
* `rotletTensor`, `rotletApply`, `isHomogeneousStokesOn_inv_eight_pi_rotletApply`:
  three-dimensional rotlet $\mathcal{R}_{ij}(r) = \varepsilon_{ijk} r_k / \|r\|^3$ with
  homogeneous Stokes PDE satisfaction and far-field decay.
* `completionFlow`, `completionPress`, `completionFlow_apply`, `completionPress_eq`,
  `isHomogeneousStokesOn_completionFlow`, `tendsto_completionFlow_cocompact`,
  `tendsto_completionPress_cocompact`: multi-particle completion flow and pressure solving the
  homogeneous Stokes equations away from interior source points and decaying at infinity.

## Source correspondence

* `\label{eq:compflow}`, `\label{eq:stokeslet_rotlet}` — `stokesletTensor`, `stokesletApply`,
  `inv_eight_pi_smul_stokesletApply`, `rotletTensor`, `rotletApply`,
  `isHomogeneousStokesOn_inv_eight_pi_rotletApply`, `completionFlow`, `completionPress`,
  `completionFlow_apply`, `isHomogeneousStokesOn_completionFlow`,
  `tendsto_completionFlow_cocompact`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_11778

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

private lemma real_inner_fin_three (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]


private def euclidCrossCLM (a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := euclidCross a, map_add' := euclidCross_add_right a,
      map_smul' := fun c v ↦ by simp [euclidCross_smul_right] }

private lemma euclidCrossCLM_apply (a v : EuclideanSpace ℝ (Fin 3)) :
    euclidCrossCLM a v = euclidCross a v := rfl

private lemma trace_euclidCrossCLM (a : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
      (euclidCrossCLM a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 0 := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3)))]
  simp [euclidCrossCLM_apply]

private lemma isOpen_ne_pt (y : EuclideanSpace ℝ (Fin 3)) :
    IsOpen {x : EuclideanSpace ℝ (Fin 3) | x ≠ y} := isOpen_ne

private lemma isHomogeneousStokesOn_congr {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω)
    {ν : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p₁ p₂ : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : EqOn u₁ u₂ Ω) (hp : EqOn p₁ p₂ Ω)
    (h : TauCeti.PDE.IsHomogeneousStokesOn Ω ν u₁ p₁) :
    TauCeti.PDE.IsHomogeneousStokesOn Ω ν u₂ p₂ := by
  rw [TauCeti.PDE.isHomogeneousStokesOn_def, TauCeti.PDE.isClassicalStokesSolutionOn_def] at h ⊢
  refine ⟨h.1.congr hu.symm, h.2.1.congr hp.symm, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hev : u₂ =ᶠ[𝓝 x] u₁ := Filter.eventually_of_mem (hΩ.mem_nhds hx) fun _ hz ↦ (hu hz).symm
    rw [TauCeti.PDE.pointwiseDiv_apply, hev.fderiv_eq, ← TauCeti.PDE.pointwiseDiv_apply]
    exact h.2.2.1 x hx
  · have hev_u : u₂ =ᶠ[𝓝 x] u₁ := Filter.eventually_of_mem (hΩ.mem_nhds hx) fun _ hz ↦ (hu hz).symm
    have hev_p : p₂ =ᶠ[𝓝 x] p₁ := Filter.eventually_of_mem (hΩ.mem_nhds hx) fun _ hz ↦ (hp hz).symm
    have hlap : Δ u₂ x = Δ u₁ x := by
      rw [TauCeti.laplacian_eq_traceL_iteratedFDeriv, TauCeti.laplacian_eq_traceL_iteratedFDeriv,
        (hev_u.iteratedFDeriv ℝ 2).eq_of_nhds]
    rw [TauCeti.PDE.stokesResidual_def, hlap, gradient, hev_p.fderiv_eq, ← gradient,
      ← TauCeti.PDE.stokesResidual_def]
    exact h.2.2.2 x hx

private lemma isHomogeneousStokesOn_sub_right
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ} {ν : ℝ}
    (h : TauCeti.PDE.IsHomogeneousStokesOn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ν u p)
    (y : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.IsHomogeneousStokesOn {x | x ≠ y} ν (fun x ↦ u (x - y)) (fun x ↦ p (x - y)) := by
  rw [TauCeti.PDE.isHomogeneousStokesOn_def, TauCeti.PDE.isClassicalStokesSolutionOn_def] at h ⊢
  have hmaps : MapsTo (fun x : EuclideanSpace ℝ (Fin 3) ↦ x - y) {x | x ≠ y} {0}ᶜ :=
    fun _ hx ↦ mem_compl_singleton_iff.mpr (sub_ne_zero.mpr hx)
  refine ⟨h.1.comp (contDiff_id.sub contDiff_const).contDiffOn hmaps,
    h.2.1.comp (differentiable_id.sub (differentiable_const y)).differentiableOn hmaps,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hud := (h.1.differentiableOn (by norm_num)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (hmaps hx))
    have hfd : fderiv ℝ (fun z ↦ u (z - y)) x = fderiv ℝ u (x - y) := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        (hud.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)).fderiv
    rw [TauCeti.PDE.pointwiseDiv_apply, hfd, ← TauCeti.PDE.pointwiseDiv_apply]
    exact h.2.2.1 (x - y) (hmaps hx)
  · have hpd := h.2.1.differentiableAt (isOpen_compl_singleton.mem_nhds (hmaps hx))
    have hlap : Δ (fun z ↦ u (z - y)) x = Δ u (x - y) := by
      simpa [sub_eq_add_neg] using congrFun (TauCeti.laplacian_comp_add_right u (-y)) x
    have hgrad : ∇ (fun z ↦ p (z - y)) x = ∇ p (x - y) := ext_inner_right ℝ fun v ↦ by
      have hfd : fderiv ℝ (fun z ↦ p (z - y)) x = fderiv ℝ p (x - y) := by
        simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
          (hpd.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)).fderiv
      rw [inner_gradient_left, inner_gradient_left, hfd]
    rw [TauCeti.PDE.stokesResidual_def, hlap, hgrad, ← TauCeti.PDE.stokesResidual_def]
    exact h.2.2.2 (x - y) (hmaps hx)


private lemma tendsto_const_div_norm_sub_pow_cocompact (c : ℝ) {k : ℕ} (hk : k ≠ 0)
    (y : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ c / ‖x - y‖ ^ k)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  have hnorm : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) Filter.atTop :=
    tendsto_atTop_mono (fun x ↦ norm_sub_norm_le x y) <| by
      simpa [sub_eq_add_neg] using
        (tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin 3))).atTop_add tendsto_const_nhds
  simpa [div_eq_mul_inv] using
    (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hk).comp hnorm)).const_mul c

private lemma tendsto_finset_sum_zero_nhds {ι α : Type*} {F : Filter α} {E : Type*}
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) F (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma contDiffOn_norm_compl_zero {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖) {z | z ≠ 0} :=
  ((contDiff_norm_sq ℝ).contDiffOn.sqrt fun _ hz ↦
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)).congr
    fun z _ ↦ (Real.sqrt_sq (norm_nonneg z)).symm

private lemma gradient_norm_rpow_neg_one {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ∇ (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ (-1 : ℝ)) x = -(‖x‖ ^ (-3 : ℝ) • x) :=
  (hasGradientAt_iff_hasFDerivAt.mpr <|
    (TauCeti.hasFDerivAt_norm_rpow_of_ne (-1 : ℝ) hx).congr_fderiv <|
      ContinuousLinearMap.ext fun v ↦ by
        simp only [smul_apply, innerSL_apply_apply, toDual_apply_apply, inner_neg_left,
          real_inner_smul_left, smul_eq_mul, show (-1 : ℝ) - 2 = -3 by norm_num]; ring).gradient


/-! ### Three-dimensional Stokeslet, rotlet, and multi-particle completion flow -/

section StokesletRotletCompletion

/-- Unnormalized Stokeslet tensor
$\mathcal{S}_{ij}(r) = \delta_{ij} / \|r\| + r_i r_j / \|r\|^3$. -/
def stokesletTensor (r : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  (if i = j then 1 else 0) / ‖r‖ + r i * r j / ‖r‖ ^ 3

/-- Definitional unfolding of `stokesletTensor`. -/
theorem stokesletTensor_def (r : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stokesletTensor r i j = (if i = j then 1 else 0) / ‖r‖ + r i * r j / ‖r‖ ^ 3 := rfl

@[simp, grind =] theorem stokesletTensor_zero (i j : Fin 3) : stokesletTensor 0 i j = 0 := by
  simp [stokesletTensor_def]

/-- Symmetry of `stokesletTensor` in $(i, j)$. -/
theorem stokesletTensor_comm (r : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stokesletTensor r j i = stokesletTensor r i j := by
  simp only [stokesletTensor_def, eq_comm (a := j) (b := i)]; ring

@[simp, grind =] theorem stokesletTensor_neg (r : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stokesletTensor (-r) i j = stokesletTensor r i j := by
  simp only [stokesletTensor_def, PiLp.neg_apply, norm_neg]; ring

/-- Contracted Stokeslet action
$\mathcal{S}(r) f = \|r\|^{-1} f + (\langle r, f \rangle / \|r\|^3) r$. -/
def stokesletApply (r f : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖r‖⁻¹ • f + (⟪r, f⟫_ℝ / ‖r‖ ^ 3) • r

/-- Definitional unfolding of `stokesletApply`. -/
theorem stokesletApply_def (r f : EuclideanSpace ℝ (Fin 3)) :
    stokesletApply r f = ‖r‖⁻¹ • f + (⟪r, f⟫_ℝ / ‖r‖ ^ 3) • r := rfl

@[simp, grind =] theorem stokesletApply_zero_left (f : EuclideanSpace ℝ (Fin 3)) :
    stokesletApply 0 f = 0 := by simp [stokesletApply_def]
@[simp, grind =] theorem stokesletApply_zero_right (r : EuclideanSpace ℝ (Fin 3)) :
    stokesletApply r 0 = 0 := by simp [stokesletApply_def]

/-- Coordinate contraction identity $(\mathcal{S}(r) f)_i = \sum_j \mathcal{S}_{ij}(r) f_j$. -/
theorem stokesletApply_apply (r f : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    stokesletApply r f i = ∑ j : Fin 3, stokesletTensor r i j * f j := by
  fin_cases i <;>
    simp [stokesletApply_def, stokesletTensor_def, real_inner_fin_three, Fin.sum_univ_three] <;>
    ring

/-- **Exact bridge to `TauCeti.PDE.stokesletVel`:** $(8\pi)^{-1} \mathcal{S}(r) f$ equals
`stokesletVel 3 1 f r` everywhere on $\mathbb{R}^3$. -/
theorem inv_eight_pi_smul_stokesletApply (r f : EuclideanSpace ℝ (Fin 3)) :
    (8 * Real.pi)⁻¹ • stokesletApply r f = TauCeti.PDE.stokesletVel 3 1 f r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    have hr3 : ‖r‖ ^ (-3 : ℝ) = (‖r‖ ^ 3)⁻¹ := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
    rw [TauCeti.PDE.stokesletVel_three, stokesletApply_def, mul_one, hr3, div_eq_mul_inv]
    congr 1; congr 1; exact congrArg (· • r) (mul_comm _ _)

@[simp, grind =] theorem stokesletApply_neg_left (r f : EuclideanSpace ℝ (Fin 3)) :
    stokesletApply (-r) f = stokesletApply r f := by
  simp only [stokesletApply_def, inner_neg_left, norm_neg, smul_neg]
  congr 1; rw [← neg_smul]; exact congrArg (· • r) (by ring)

/-- Positive dilation homogeneity of degree $-1$ for `stokesletApply` ($t > 0$). -/
theorem stokesletApply_smul_left {t : ℝ} (ht : 0 < t) (r f : EuclideanSpace ℝ (Fin 3)) :
    stokesletApply (t • r) f = t⁻¹ • stokesletApply r f := by
  have hpi : 8 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have heq : ∀ z, stokesletApply z f = (8 * Real.pi) • TauCeti.PDE.stokesletVel 3 1 f z :=
    fun z ↦ by rw [← inv_eight_pi_smul_stokesletApply, smul_smul, mul_inv_cancel₀ hpi, one_smul]
  rw [heq, heq, TauCeti.PDE.stokesletVel_smul_right 3 1 f ht r,
    show (2 : ℝ) - (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one, smul_comm]

/-- Pointwise norm bound $\|\mathcal{S}(r) f\| \le 2 \|f\| / \|r\|$. -/
theorem norm_stokesletApply_le (r f : EuclideanSpace ℝ (Fin 3)) :
    ‖stokesletApply r f‖ ≤ 2 * ‖f‖ / ‖r‖ := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    have hcs := abs_real_inner_le_norm r f
    rw [stokesletApply_def]
    calc ‖‖r‖⁻¹ • f + (⟪r, f⟫_ℝ / ‖r‖ ^ 3) • r‖
        ≤ ‖‖r‖⁻¹ • f‖ + ‖(⟪r, f⟫_ℝ / ‖r‖ ^ 3) • r‖ := norm_add_le _ _
      _ = ‖r‖⁻¹ * ‖f‖ + |⟪r, f⟫_ℝ| / ‖r‖ ^ 3 * ‖r‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_div,
            abs_pow, abs_norm]
      _ ≤ ‖r‖⁻¹ * ‖f‖ + (‖r‖ * ‖f‖) / ‖r‖ ^ 3 * ‖r‖ := by gcongr
      _ = 2 * ‖f‖ / ‖r‖ := by field_simp; ring

/-- Far-field cocompact decay $\mathcal{S}(x - y) f \to 0$ as $\|x\| \to \infty$. -/
theorem tendsto_stokesletApply_cocompact (y f : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun x ↦ stokesletApply (x - y) f)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) :=
  squeeze_zero_norm (fun x ↦ norm_stokesletApply_le (x - y) f)
    (by simpa [pow_one] using tendsto_const_div_norm_sub_pow_cocompact (2 * ‖f‖) one_ne_zero y)

/-- Shifted unit-viscosity Stokeslet PDE satisfaction on $\{x \in \mathbb{R}^3 \mid x \ne y\}$. -/
theorem isHomogeneousStokesOn_inv_eight_pi_stokesletApply (y f : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.IsHomogeneousStokesOn {x | x ≠ y} 1
      (fun x ↦ (8 * Real.pi)⁻¹ • stokesletApply (x - y) f)
      (fun x ↦ TauCeti.PDE.stokesletPress 3 f (x - y)) := by
  rw [show (fun x ↦ (8 * Real.pi)⁻¹ • stokesletApply (x - y) f) =
    fun x ↦ TauCeti.PDE.stokesletVel 3 1 f (x - y) from
      funext fun x ↦ inv_eight_pi_smul_stokesletApply (x - y) f]
  exact isHomogeneousStokesOn_sub_right
    (TauCeti.PDE.isHomogeneousStokesOn_stokeslet (d := 3) le_rfl zero_lt_one f) y

/-- Unnormalized rotlet tensor $\mathcal{R}_{ij}(r) = \sum_k \varepsilon_{ijk} r_k / \|r\|^3$. -/
def rotletTensor (r : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  ∑ k : Fin 3, leviCivita3 i j k * r k / ‖r‖ ^ 3

/-- Definitional unfolding of `rotletTensor`. -/
theorem rotletTensor_def (r : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    rotletTensor r i j = ∑ k : Fin 3, leviCivita3 i j k * r k / ‖r‖ ^ 3 := rfl

@[simp, grind =] theorem rotletTensor_zero (i j : Fin 3) : rotletTensor 0 i j = 0 := by
  simp [rotletTensor_def]

/-- Antisymmetry of `rotletTensor` in $(i, j)$. -/
theorem rotletTensor_anticomm (r : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    rotletTensor r j i = -rotletTensor r i j := by
  simp only [rotletTensor_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [leviCivita3_swap_first_second]; ring

@[simp, grind =] theorem rotletTensor_self (r : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    rotletTensor r i i = 0 := by simp [rotletTensor_def]
@[simp, grind =] theorem rotletTensor_neg (r : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    rotletTensor (-r) i j = -rotletTensor r i j := by
  simp only [rotletTensor_def, PiLp.neg_apply, norm_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Contracted rotlet action $\mathcal{R}(r) t = \|r\|^{-3} (t \times r)$. -/
def rotletApply (r t : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖r‖ ^ 3)⁻¹ • euclidCross t r

/-- Definitional unfolding of `rotletApply`. -/
theorem rotletApply_def (r t : EuclideanSpace ℝ (Fin 3)) :
    rotletApply r t = (‖r‖ ^ 3)⁻¹ • euclidCross t r := rfl

@[simp, grind =] theorem rotletApply_zero_left (t : EuclideanSpace ℝ (Fin 3)) :
    rotletApply 0 t = 0 := by simp [rotletApply_def]
@[simp, grind =] theorem rotletApply_zero_right (r : EuclideanSpace ℝ (Fin 3)) :
    rotletApply r 0 = 0 := by simp [rotletApply_def]

/-- Coordinate contraction identity $(\mathcal{R}(r) t)_i = \sum_j \mathcal{R}_{ij}(r) t_j$. -/
theorem rotletApply_apply (r t : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    rotletApply r t i = ∑ j : Fin 3, rotletTensor r i j * t j := by
  fin_cases i <;> simp [rotletApply_def, rotletTensor_def, Fin.sum_univ_three] <;> ring

@[simp, grind =] theorem rotletApply_neg_left (r t : EuclideanSpace ℝ (Fin 3)) :
    rotletApply (-r) t = -rotletApply r t := by simp [rotletApply_def]

/-- Positive dilation homogeneity of degree $-2$ for `rotletApply` ($s > 0$). -/
theorem rotletApply_smul_left {s : ℝ} (hs : 0 < s) (r t : EuclideanSpace ℝ (Fin 3)) :
    rotletApply (s • r) t = (s ^ 2)⁻¹ • rotletApply r t := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hr_ne : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
    have hs_ne : s ≠ 0 := hs.ne'
    simp only [rotletApply_def, norm_smul, Real.norm_of_nonneg hs.le, euclidCross_smul_right,
      smul_smul]
    exact congrArg (· • euclidCross t r) (by field_simp)

@[simp, grind =] theorem inner_rotletApply_left (r t : EuclideanSpace ℝ (Fin 3)) :
    ⟪rotletApply r t, r⟫_ℝ = 0 := by simp [rotletApply_def, real_inner_smul_left]
@[simp, grind =] theorem inner_rotletApply_right (r t : EuclideanSpace ℝ (Fin 3)) :
    ⟪rotletApply r t, t⟫_ℝ = 0 := by simp [rotletApply_def, real_inner_smul_left]

/-- Pointwise norm bound $\|\mathcal{R}(r) t\| \le \|t\| / \|r\|^2$. -/
theorem norm_rotletApply_le (r t : EuclideanSpace ℝ (Fin 3)) :
    ‖rotletApply r t‖ ≤ ‖t‖ / ‖r‖ ^ 2 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    rw [rotletApply_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_pow, abs_norm]
    calc (‖r‖ ^ 3)⁻¹ * ‖euclidCross t r‖
        ≤ (‖r‖ ^ 3)⁻¹ * (‖t‖ * ‖r‖) := by gcongr; exact norm_euclidCross_le t r
      _ = ‖t‖ / ‖r‖ ^ 2 := by field_simp

/-- Far-field cocompact decay $\mathcal{R}(x - y) t \to 0$ as $\|x\| \to \infty$. -/
theorem tendsto_rotletApply_cocompact (y t : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun x ↦ rotletApply (x - y) t)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) :=
  squeeze_zero_norm (fun x ↦ norm_rotletApply_le (x - y) t)
    (tendsto_const_div_norm_sub_pow_cocompact ‖t‖ (by decide) y)

private lemma isHomogeneousStokesOn_rotlet_origin (t : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.IsHomogeneousStokesOn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 1
      (fun r ↦ rotletApply r t) (fun _ ↦ 0) := by
  let Ω₀ : Set (EuclideanSpace ℝ (Fin 3)) := {0}ᶜ
  have hΩ₀ : IsOpen Ω₀ := isOpen_compl_singleton
  have hcd : ContDiffOn ℝ ⊤ (fun r ↦ rotletApply r t) {r | r ≠ 0} := by
    have hnorm3 : ContDiffOn ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 3) ↦ (‖z‖ ^ 3)⁻¹) {r | r ≠ 0} :=
      (contDiffOn_norm_compl_zero.pow 3).inv fun z hz ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr hz)
    rw [funext fun z ↦ rotletApply_def z t]
    exact hnorm3.smul (euclidCrossCLM t).contDiff.contDiffOn
  rw [TauCeti.PDE.isHomogeneousStokesOn_def, TauCeti.PDE.isClassicalStokesSolutionOn_def]
  refine ⟨hcd.of_le (by simp), differentiableOn_const 0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
    let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ ‖z‖ ^ (-3 : ℝ)
    have hψ_diff := (TauCeti.hasFDerivAt_norm_rpow_of_ne (-3 : ℝ) hx0).differentiableAt
    have hgrad_ψ : ∇ ψ x = ((-3 : ℝ) * ‖x‖ ^ (-5 : ℝ)) • x :=
      (hasGradientAt_iff_hasFDerivAt.mpr <|
        (TauCeti.hasFDerivAt_norm_rpow_of_ne (-3 : ℝ) hx0).congr_fderiv <|
          ContinuousLinearMap.ext fun v ↦ by simp [show (-3 : ℝ) - 2 = -5 by norm_num]).gradient
    have hev : (fun z ↦ rotletApply z t) =ᶠ[𝓝 x] fun z ↦ ψ z • euclidCrossCLM t z := by
      filter_upwards [hΩ₀.mem_nhds hx] with z hz
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (mem_compl_singleton_iff.mp hz)
      simp only [rotletApply_def, ψ, euclidCrossCLM_apply]
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz_pos.le, Real.rpow_natCast]
    have hdiv_lin : TauCeti.PDE.pointwiseDiv (euclidCrossCLM t) x = 0 := by
      rw [TauCeti.PDE.pointwiseDiv_apply, (euclidCrossCLM t).fderiv, trace_euclidCrossCLM]
    rw [TauCeti.PDE.pointwiseDiv_apply, hev.fderiv_eq, ← TauCeti.PDE.pointwiseDiv_apply,
      TauCeti.PDE.pointwiseDiv_smul hψ_diff (euclidCrossCLM t).differentiableAt, hgrad_ψ,
      real_inner_smul_left, euclidCrossCLM_apply, inner_right_euclidCross, hdiv_lin]; ring
  · have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ ‖z‖ ^ (-1 : ℝ)
    have hφ_har : HarmonicAt φ x := by
      have h := TauCeti.harmonicAt_norm_rpow_two_sub_finrank (E := EuclideanSpace ℝ (Fin 3)) hx0
      have hexp : (2 : ℝ) - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = -1 := by
        simp [finrank_euclideanSpace]; norm_num
      rwa [hexp] at h
    have hgrad_har : HarmonicAt (∇ φ) x := hφ_har.gradient
    have hev : (fun z ↦ rotletApply z t) =ᶠ[𝓝 x] (euclidCrossCLM (-t)) ∘ (∇ φ) := by
      filter_upwards [hΩ₀.mem_nhds hx] with z hz
      have hz0 : z ≠ 0 := mem_compl_singleton_iff.mp hz
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      simp only [Function.comp_apply, euclidCrossCLM_apply, rotletApply_def]
      rw [gradient_norm_rpow_neg_one hz0, euclidCross_neg_left, euclidCross_neg_right, neg_neg,
        euclidCross_smul_right, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hz_pos.le, Real.rpow_natCast]
    have hlap : Δ (fun z ↦ rotletApply z t) x = 0 := by
      rw [TauCeti.laplacian_eq_traceL_iteratedFDeriv, (hev.iteratedFDeriv ℝ 2).eq_of_nhds,
        ← TauCeti.laplacian_eq_traceL_iteratedFDeriv,
        hgrad_har.1.laplacian_CLM_comp_left, Function.comp_apply,
        hgrad_har.2.self_of_nhds, Pi.zero_apply, map_zero]
    rw [TauCeti.PDE.stokesResidual_def, hlap]; simp [gradient]

/-- **Classical homogeneous Stokes PDE satisfaction for the $(8\pi)^{-1}$-normalized rotlet** with
zero pressure on $\{x \in \mathbb{R}^3 \mid x \ne y\}$. -/
theorem isHomogeneousStokesOn_inv_eight_pi_rotletApply (y t : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.IsHomogeneousStokesOn {x | x ≠ y} 1
      (fun x ↦ (8 * Real.pi)⁻¹ • rotletApply (x - y) t) (fun _ ↦ 0) := by
  have h := isHomogeneousStokesOn_sub_right (isHomogeneousStokesOn_rotlet_origin t) y
  rw [TauCeti.PDE.isHomogeneousStokesOn_def] at h ⊢
  have hsm := h.smul (isOpen_ne_pt y) (8 * Real.pi)⁻¹
  have hp : ((8 * Real.pi)⁻¹ • fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    funext fun _ ↦ by simp
  rwa [smul_zero, hp] at hsm

/-- Multi-particle Power–Miranda completion velocity field $\mathcal{V}(x)$ on $\mathbb{R}^3$. -/
def completionFlow {m Nsrc : ℕ} (ySrc : Fin m → Fin Nsrc → EuclideanSpace ℝ (Fin 3))
    (force torque : Fin m → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∑ q : Fin m, (Nsrc : ℝ)⁻¹ • ∑ s : Fin Nsrc, (8 * Real.pi)⁻¹ •
    (stokesletApply (x - ySrc q s) (force q) + rotletApply (x - ySrc q s) (torque q))

/-- Definitional unfolding of `completionFlow`. -/
theorem completionFlow_def {m Nsrc : ℕ} (ySrc : Fin m → Fin Nsrc → EuclideanSpace ℝ (Fin 3))
    (force torque : Fin m → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    completionFlow ySrc force torque x =
      ∑ q : Fin m, (Nsrc : ℝ)⁻¹ • ∑ s : Fin Nsrc, (8 * Real.pi)⁻¹ •
        (stokesletApply (x - ySrc q s) (force q) + rotletApply (x - ySrc q s) (torque q)) := rfl

@[simp, grind =] theorem completionFlow_zero_particles {Nsrc : ℕ}
    (ySrc : Fin 0 → Fin Nsrc → EuclideanSpace ℝ (Fin 3))
    (force torque : Fin 0 → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    completionFlow ySrc force torque x = 0 := by simp [completionFlow_def]
@[simp, grind =] theorem completionFlow_zero_sources {m : ℕ}
    (ySrc : Fin m → Fin 0 → EuclideanSpace ℝ (Fin 3))
    (force torque : Fin m → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    completionFlow ySrc force torque x = 0 := by simp [completionFlow_def]
@[simp, grind =] theorem completionFlow_zero_force_torque {m Nsrc : ℕ}
    (ySrc : Fin m → Fin Nsrc → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    completionFlow ySrc 0 0 x = 0 := by simp [completionFlow_def]

/-- Coordinate expansion of `completionFlow` in terms of `stokesletTensor` and `rotletTensor`. -/
theorem completionFlow_apply {m Nsrc : ℕ} (ySrc : Fin m → Fin Nsrc → EuclideanSpace ℝ (Fin 3))
    (force torque : Fin m → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    completionFlow ySrc force torque x i =
      ∑ q : Fin m, (Nsrc : ℝ)⁻¹ * ∑ s : Fin Nsrc, (8 * Real.pi)⁻¹ *
        (∑ j : Fin 3, stokesletTensor (x - ySrc q s) i j * force q j +
          ∑ j : Fin 3, rotletTensor (x - ySrc q s) i j * torque q j) := by
  have hproj : ∀ {α : Type} (S : Finset α) (g : α → EuclideanSpace ℝ (Fin 3)),
      (∑ a ∈ S, g a) i = ∑ a ∈ S, g a i := fun S g ↦ map_sum (EuclideanSpace.proj i) g S
  rw [completionFlow_def, hproj Finset.univ]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, hproj Finset.univ]; congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, stokesletApply_apply, rotletApply_apply]

/-- Multi-particle completion pressure field $p^{\mathcal{V}}(x)$ associated with
`completionFlow`. -/
def completionPress {m Nsrc : ℕ} (ySrc : Fin m → Fin Nsrc → EuclideanSpace ℝ (Fin 3))
    (force : Fin m → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ q : Fin m, (Nsrc : ℝ)⁻¹ * ∑ s : Fin Nsrc,
    TauCeti.PDE.stokesletPress 3 (force q) (x - ySrc q s)

/-- Definitional unfolding of `completionPress`. -/
theorem completionPress_def {m Nsrc : ℕ} (ySrc : Fin m → Fin Nsrc → EuclideanSpace ℝ (Fin 3))
    (force : Fin m → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    completionPress ySrc force x =
      ∑ q : Fin m, (Nsrc : ℝ)⁻¹ * ∑ s : Fin Nsrc,
        TauCeti.PDE.stokesletPress 3 (force q) (x - ySrc q s) := rfl

@[simp, grind =] theorem completionPress_zero_particles {Nsrc : ℕ}
    (ySrc : Fin 0 → Fin Nsrc → EuclideanSpace ℝ (Fin 3))
    (force : Fin 0 → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    completionPress ySrc force x = 0 := by simp [completionPress_def]
@[simp, grind =] theorem completionPress_zero_sources {m : ℕ}
    (ySrc : Fin m → Fin 0 → EuclideanSpace ℝ (Fin 3))
    (force : Fin m → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    completionPress ySrc force x = 0 := by simp [completionPress_def]
@[simp, grind =] theorem completionPress_zero_force {m Nsrc : ℕ}
    (ySrc : Fin m → Fin Nsrc → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    completionPress ySrc 0 x = 0 := by simp [completionPress_def]

/-- Explicit dipole-sum formula for `completionPress`. -/
theorem completionPress_eq {m Nsrc : ℕ} (ySrc : Fin m → Fin Nsrc → EuclideanSpace ℝ (Fin 3))
    (force : Fin m → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    completionPress ySrc force x =
      ∑ q : Fin m, (Nsrc : ℝ)⁻¹ * ∑ s : Fin Nsrc,
        ⟪x - ySrc q s, force q⟫_ℝ / (4 * Real.pi * ‖x - ySrc q s‖ ^ 3) := by
  rw [completionPress_def]
  refine Finset.sum_congr rfl fun q _ ↦ congrArg ((Nsrc : ℝ)⁻¹ * ·) <|
    Finset.sum_congr rfl fun s _ ↦ ?_
  rcases eq_or_ne (x - ySrc q s) 0 with h0 | hne
  · simp [h0]
  · have hpos : 0 < ‖x - ySrc q s‖ := norm_pos_iff.mpr hne
    rw [TauCeti.PDE.stokesletPress_three, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hpos.le, Real.rpow_natCast]; ring

private lemma isHomogeneousStokesOn_finset_sum {α : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω) {ν : ℝ}
    (S : Finset α) (u : α → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : α → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hS : ∀ a ∈ S, TauCeti.PDE.IsHomogeneousStokesOn Ω ν (u a) (p a)) :
    TauCeti.PDE.IsHomogeneousStokesOn Ω ν
      (fun x ↦ ∑ a ∈ S, u a x) (fun x ↦ ∑ a ∈ S, p a x) := by
  classical
  induction S using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using TauCeti.PDE.isHomogeneousStokesOn_const Ω ν 0 0
  | @insert a S ha ih =>
    have ha_sol := hS a (Finset.mem_insert_self a S)
    have hS_sol := ih fun b hb ↦ hS b (Finset.mem_insert_of_mem hb)
    rw [TauCeti.PDE.isHomogeneousStokesOn_def] at ha_sol hS_sol ⊢
    have hadd := ha_sol.add hΩ hS_sol
    have hu_eq : u a + (fun x ↦ ∑ b ∈ S, u b x) = fun x ↦ ∑ b ∈ insert a S, u b x :=
      funext fun x ↦ (Finset.sum_insert (f := fun b ↦ u b x) ha).symm
    have hp_eq : p a + (fun x ↦ ∑ b ∈ S, p b x) = fun x ↦ ∑ b ∈ insert a S, p b x :=
      funext fun x ↦ (Finset.sum_insert (f := fun b ↦ p b x) ha).symm
    rwa [add_zero, hu_eq, hp_eq] at hadd

/-- **Classical homogeneous Stokes PDE satisfaction for the multi-particle completion flow** on
any subset $\Omega \subseteq \mathbb{R}^3$ avoiding all completion source points. -/
theorem isHomogeneousStokesOn_completionFlow {m Nsrc : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (ySrc : Fin m → Fin Nsrc → EuclideanSpace ℝ (Fin 3))
    (force torque : Fin m → EuclideanSpace ℝ (Fin 3)) (hΩ : ∀ q s, ySrc q s ∉ Ω) :
    TauCeti.PDE.IsHomogeneousStokesOn Ω 1
      (completionFlow ySrc force torque) (completionPress ySrc force) := by
  let U : Set (EuclideanSpace ℝ (Fin 3)) := ⋂ q : Fin m, ⋂ s : Fin Nsrc, {x | x ≠ ySrc q s}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun q ↦ isOpen_iInter_of_finite fun s ↦ isOpen_ne_pt (ySrc q s)
  have hΩ_sub : Ω ⊆ U := fun x hx ↦
    mem_iInter.mpr fun q ↦ mem_iInter.mpr fun s ↦ fun hxy ↦ hΩ q s (hxy ▸ hx)
  refine TauCeti.PDE.IsHomogeneousStokesOn.mono ?_ hΩ_sub
  rw [funext (completionFlow_def ySrc force torque), funext (completionPress_def ySrc force)]
  refine isHomogeneousStokesOn_finset_sum hU_open Finset.univ _ _ fun q _ ↦ ?_
  have hinner : TauCeti.PDE.IsHomogeneousStokesOn U 1
      (fun x ↦ ∑ s : Fin Nsrc, (8 * Real.pi)⁻¹ •
        (stokesletApply (x - ySrc q s) (force q) + rotletApply (x - ySrc q s) (torque q)))
      (fun x ↦ ∑ s : Fin Nsrc, TauCeti.PDE.stokesletPress 3 (force q) (x - ySrc q s)) := by
    refine isHomogeneousStokesOn_finset_sum hU_open Finset.univ _ _ fun s _ ↦ ?_
    have hsub_qs : U ⊆ {x | x ≠ ySrc q s} := fun x hx ↦ mem_iInter.mp (mem_iInter.mp hx q) s
    have hst := (isHomogeneousStokesOn_inv_eight_pi_stokesletApply
      (ySrc q s) (force q)).mono hsub_qs
    have hrot := (isHomogeneousStokesOn_inv_eight_pi_rotletApply
      (ySrc q s) (torque q)).mono hsub_qs
    rw [TauCeti.PDE.isHomogeneousStokesOn_def] at hst hrot
    have hsum := hst.add hU_open hrot
    rw [add_zero, ← TauCeti.PDE.isHomogeneousStokesOn_def] at hsum
    exact isHomogeneousStokesOn_congr hU_open
      (fun _ _ ↦ by simp [smul_add]) (fun _ _ ↦ by simp) hsum
  rw [TauCeti.PDE.isHomogeneousStokesOn_def] at hinner ⊢
  have hsm := hinner.smul hU_open (Nsrc : ℝ)⁻¹
  rwa [smul_zero] at hsm

/-- **Far-field cocompact decay of the multi-particle completion flow:** $\mathcal{V}(x) \to 0$. -/
theorem tendsto_completionFlow_cocompact {m Nsrc : ℕ}
    (ySrc : Fin m → Fin Nsrc → EuclideanSpace ℝ (Fin 3))
    (force torque : Fin m → EuclideanSpace ℝ (Fin 3)) :
    Tendsto (completionFlow ySrc force torque)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  rw [funext (completionFlow_def ySrc force torque)]
  refine tendsto_finset_sum_zero_nhds Finset.univ fun q _ ↦ ?_
  have hinner : Tendsto (fun x ↦ ∑ s : Fin Nsrc, (8 * Real.pi)⁻¹ •
      (stokesletApply (x - ySrc q s) (force q) + rotletApply (x - ySrc q s) (torque q)))
      (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) :=
    tendsto_finset_sum_zero_nhds Finset.univ fun s _ ↦ by
      simpa using ((tendsto_stokesletApply_cocompact (ySrc q s) (force q)).add
        (tendsto_rotletApply_cocompact (ySrc q s) (torque q))).const_smul (8 * Real.pi)⁻¹
  simpa using hinner.const_smul (Nsrc : ℝ)⁻¹

/-- **Far-field cocompact decay of the multi-particle completion pressure:**
$p^{\mathcal{V}}(x) \to 0$. -/
theorem tendsto_completionPress_cocompact {m Nsrc : ℕ}
    (ySrc : Fin m → Fin Nsrc → EuclideanSpace ℝ (Fin 3))
    (force : Fin m → EuclideanSpace ℝ (Fin 3)) :
    Tendsto (completionPress ySrc force)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  rw [funext (completionPress_def ySrc force)]
  refine tendsto_finset_sum_zero_nhds Finset.univ fun q _ ↦ ?_
  have hinner : Tendsto (fun x ↦ ∑ s : Fin Nsrc,
      TauCeti.PDE.stokesletPress 3 (force q) (x - ySrc q s))
      (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) :=
    tendsto_finset_sum_zero_nhds Finset.univ fun s _ ↦
      (TauCeti.PDE.tendsto_stokesletPress_cocompact (d := 3) (by decide) (force q)).comp
        (Homeomorph.subRight (ySrc q s)).isClosedEmbedding.tendsto_cocompact
  simpa using hinner.const_mul (Nsrc : ℝ)⁻¹

end StokesletRotletCompletion


end Papers.arxiv_2609_11778

end
