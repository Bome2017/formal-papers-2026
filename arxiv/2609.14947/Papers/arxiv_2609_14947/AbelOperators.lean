module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "The Heavy Chain PDE:
   Rapid Stabilization by Backstepping", arXiv:2609.14947 (v1),
   https://arxiv.org/abs/2609.14947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2609_14947.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Abel Transmutation Operators and Bessel Eigenfunctions

Formalizes Section 2.4 (`\label{sec:explicit}`) of Krstic, *The Heavy Chain PDE: Rapid
Stabilization by Backstepping* (`arXiv:2609.14947v1`): the Abel–Poisson transmutation operators
$\mathcal{P}_0, \mathcal{P}_1$ and inverses $\mathcal{P}_0^{-1}, \mathcal{P}_1^{-1}$, the
intertwining of the 1D wave equation with the radial 2D wave equation, the modified Bessel
identities $\mathcal{P}_0 \cosh(s\cdot) = I_0(s\cdot)$ and $\mathcal{P}_1 \sinh(s\cdot) =
I_1(s\cdot)$, Abel inversion on $C^1[0, 2]$, the kernel-free explicit conjugation of the
backstepping transformation (`\label{prop:explicit}`), the radial eigenfunctions $\Psi_s$
solving $A\Psi_s = s\Psi_s$ and $\mathcal{T}_\lambda \Psi_s = \Psi_{s+\lambda}$, the group and
inverse laws, and the Stone–Weierstrass density of hyperbolic spans on $[0, 2]$ under standard
Lean axioms.

## Main declarations
- `abelP0`, `abelP1`, `abelP0Inv`, `abelP1Inv`: Abel operators and inverses (`eq:PO`–`eq:POinv`).
- `deriv_time_abelP0`, `deriv_space_abelP0`, `abelP0_radial_wave_eq`, `abelP0_cosh`,
  `abelP1_sinh`: wave-to-chain intertwining and Bessel identities (`eq:PPderiv`).
- `integral_abel_kernel`, `abelP0Inv_abelP0_on_Ioo`, `abelP0_abelP0Inv_on_Ioc`,
  `abelP1Inv_abelP1_on_Ioo`, `abelP1_abelP1Inv_on_Icc`: Abel inversion on $C^1[0, 2]$.
- `abelBackstepVel`, `abelBackstepStrain`, `abelBackstepRiemann`, `abelBackstepPair`,
  `riemannSpatialOp`, `radialEigenPsi`, `riemannSpatialOp_radialEigenPsi`,
  `abelBackstepPair_radialEigenPsi`, `abelBackstepPair_comp_on_Icc`: explicit conjugation,
  eigenfunction shift, and group laws (`eq:expl`–`eq:shift`).
- `coshSpanIcc02`, `sinhSpanIcc02`, `dense_coshSpanIcc02`, `closure_sinhSpanIcc02`: uniform
  Stone–Weierstrass density of hyperbolic spans on $[0, 2]$.

-/

public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2609_14947

/-! ### Private calculus and $C^1[0, 2]$ extension helpers -/

private theorem singleton_compl_mem_ae (c : ℝ) : ({c} : Set ℝ)ᶜ ∈ ae volume := by
  rw [mem_ae_iff, compl_compl]; exact measure_singleton c

private theorem continuous_halfPi_integral {F : ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2) :
    Continuous fun x ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), F x θ := by
  simp_rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
  exact (ContDiff.parametric_integral (𝕜 := ℝ) (f := F) (k := Icc 0 (Real.pi / 2)) isCompact_Icc
    Ioc_subset_Icc_self (by simp) (n := 0) (contDiff_zero.mpr hF)).continuous

private theorem hasDerivAt_halfPi_integral {F F' : ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2) (hF' : Continuous fun p : ℝ × ℝ ↦ F' p.1 p.2)
    (hderiv : ∀ x θ, HasDerivAt (fun z ↦ F z θ) (F' x θ) x) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), F x θ)
      (∫ θ in (0 : ℝ)..(Real.pi / 2), F' x₀ θ) x₀ := by
  simp_rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
  set μ : Measure ℝ := volume.restrict (Ioc 0 (Real.pi / 2))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc 0 (Real.pi / 2))).exists_bound_of_continuousOn
    hF'.continuousOn
  have h_bound : ∀ᵐ θ ∂μ, ∀ x ∈ Icc (x₀ - 1) (x₀ + 1), ‖F' x θ‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ x hx
    exact hC (x, θ) ⟨hx, Ioc_subset_Icc_self hθ⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun x ↦ (hF.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
    ((hF.comp (Continuous.prodMk_right x₀)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)
    (hF'.comp (Continuous.prodMk_right x₀)).aestronglyMeasurable
    h_bound (integrable_const C) (Eventually.of_forall fun θ x _ ↦ hderiv x θ)).2

private def extC1Icc02 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then f 0 + derivWithin f (Icc 0 2) 0 * x
  else if 2 < x then f 2 + derivWithin f (Icc 0 2) 2 * (x - 2) else f x

private theorem extC1Icc02_of_mem {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) :
    extC1Icc02 f x = f x := by
  simp only [extC1Icc02]; split_ifs <;> [linarith [hx.1]; linarith [hx.2]; rfl]

private theorem hasDerivAt_extC1Icc02 {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 2)) (x : ℝ) :
    HasDerivAt (extC1Icc02 f)
      (derivWithin f (Icc 0 2) (Set.projIcc (0 : ℝ) 2 zero_le_two x)) x := by
  have hdiff : DifferentiableOn ℝ f (Icc 0 2) := hf.differentiableOn one_ne_zero
  let d0 := derivWithin f (Icc 0 2) 0; let d2 := derivWithin f (Icc 0 2) 2
  have hl : ∀ z : ℝ, HasDerivAt (fun y ↦ f 0 + d0 * y) d0 z := fun z ↦ by
    simpa using (hasDerivAt_id z).const_mul d0 |>.const_add (f 0)
  have hr : ∀ z : ℝ, HasDerivAt (fun y ↦ f 2 + d2 * (y - 2)) d2 z := fun z ↦ by
    simpa using (((hasDerivAt_id z).sub_const 2).const_mul d2 |>.const_add (f 2))
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · rw [congr_arg Subtype.val (Set.projIcc_of_le_left zero_le_two hx0.le)]
    refine (hl x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx0] with y (hy : y < 0)
    simp only [extC1Icc02, ite_eq_left_iff.mpr fun hn ↦ absurd hy hn]; rfl
  · rw [show (Set.projIcc (0 : ℝ) 2 zero_le_two 0 : ℝ) = 0 by simp]
    have h_l : HasDerivWithinAt (extC1Icc02 f) d0 (Iic 0) 0 :=
      (hl 0).hasDerivWithinAt.congr (fun y hy ↦ by
        rcases eq_or_lt_of_le hy with rfl | hlt
        · simp [extC1Icc02]
        · simp only [extC1Icc02, ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn]; rfl)
        (by simp [extC1Icc02])
    have h_r : HasDerivWithinAt (extC1Icc02 f) d0 (Icc 0 2) 0 :=
      ((hdiff 0 ⟨le_rfl, zero_le_two⟩).hasDerivWithinAt).congr
        (fun y hy ↦ extC1Icc02_of_mem hy) (extC1Icc02_of_mem ⟨le_rfl, zero_le_two⟩)
    have hunion : Iic (0 : ℝ) ∪ Icc 0 2 = Iic 2 := by
      ext y; simp only [mem_union, mem_Iic, mem_Icc]
      exact ⟨fun h ↦ by rcases h with h | h <;> linarith,
        fun h ↦ le_or_gt y 0 |>.imp id fun hy ↦ ⟨hy.le, h⟩⟩
    exact (h_l.union h_r).hasDerivAt (hunion ▸ Iic_mem_nhds zero_lt_two)
  · rcases lt_trichotomy x 2 with hx2 | rfl | hx2
    · have hxIcc : x ∈ Icc (0 : ℝ) 2 := ⟨hx0.le, hx2.le⟩
      rw [congr_arg Subtype.val (Set.projIcc_of_mem zero_le_two hxIcc)]
      exact (((hdiff x hxIcc).hasDerivWithinAt).congr (fun y hy ↦ extC1Icc02_of_mem hy)
        (extC1Icc02_of_mem hxIcc)).hasDerivAt (Icc_mem_nhds hx0 hx2)
    · rw [show (Set.projIcc (0 : ℝ) 2 zero_le_two 2 : ℝ) = 2 by simp]
      have h_l : HasDerivWithinAt (extC1Icc02 f) d2 (Icc 0 2) 2 :=
        ((hdiff 2 ⟨zero_le_two, le_rfl⟩).hasDerivWithinAt).congr
          (fun y hy ↦ extC1Icc02_of_mem hy) (extC1Icc02_of_mem ⟨zero_le_two, le_rfl⟩)
      have h_r : HasDerivWithinAt (extC1Icc02 f) d2 (Ici 2) 2 :=
        (hr 2).hasDerivWithinAt.congr (fun y hy ↦ by
          rcases eq_or_lt_of_le hy with rfl | hgt
          · simp [extC1Icc02]
          · simp only [extC1Icc02, d2]; split_ifs <;> first | rfl | linarith)
          (by simp [extC1Icc02])
      have hunion : Icc (0 : ℝ) 2 ∪ Ici 2 = Ici 0 := by
        ext y; simp only [mem_union, mem_Icc, mem_Ici]
        exact ⟨fun h ↦ by rcases h with h | h <;> linarith,
          fun h ↦ le_or_gt y 2 |>.imp (fun hy ↦ ⟨h, hy⟩) le_of_lt⟩
      exact (h_l.union h_r).hasDerivAt (hunion ▸ Ici_mem_nhds zero_lt_two)
    · rw [congr_arg Subtype.val (Set.projIcc_of_right_le zero_le_two hx2.le)]
      refine (hr x).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx2] with y (hy : 2 < y)
      simp only [extC1Icc02, d2]; split_ifs <;> first | rfl | linarith

private theorem contDiff_extC1Icc02 {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 2)) :
    ContDiff ℝ 1 (extC1Icc02 f) := by
  rw [contDiff_one_iff_deriv]; refine ⟨fun x ↦ (hasDerivAt_extC1Icc02 hf x).differentiableAt, ?_⟩
  rw [deriv_eq (hasDerivAt_extC1Icc02 hf)]
  exact (hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_two) le_rfl).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun x ↦ (Set.projIcc 0 2 zero_le_two x).2

/-! ### Abel transmutation operators and coordinate integrals (`eq:PO`–`eq:POinv`) -/

/-- Angular Abel–Poisson operator
$(\mathcal{P}_0 f)(r) = \frac{2}{\pi} \int_0^{\pi/2} f(r \sin\theta)\,d\theta$
(`\label{eq:PO}`). -/
@[expose] def abelP0 (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), f (r * Real.sin θ)

/-- Definitional unfolding of `abelP0`. -/
theorem abelP0_def (f : ℝ → ℝ) (r : ℝ) :
    abelP0 f r = (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), f (r * Real.sin θ) := rfl

@[simp] theorem abelP0_zero (f : ℝ → ℝ) : abelP0 f 0 = f 0 := by
  simp only [abelP0, zero_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

/-- Angular first-order Abel operator
$(\mathcal{P}_1 f)(r) = \frac{2}{\pi} \int_0^{\pi/2} \sin\theta\,f(r \sin\theta)\,d\theta$
(`\label{eq:PO}`). -/
@[expose] def abelP1 (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * f (r * Real.sin θ)

/-- Definitional unfolding of `abelP1`. -/
theorem abelP1_def (f : ℝ → ℝ) (r : ℝ) :
    abelP1 f r =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * f (r * Real.sin θ) := rfl

/-- Algebraic relation $r (\mathcal{P}_1 f)(r) = \mathcal{P}_0(y \mapsto y f(y))(r)$. -/
theorem mul_abelP1 (f : ℝ → ℝ) (r : ℝ) : r * abelP1 f r = abelP0 (fun y ↦ y * f y) r := by
  simp only [abelP1, abelP0]
  rw [← mul_assoc, mul_comm r (2 / Real.pi), mul_assoc, ← intervalIntegral.integral_const_mul]
  exact congr_arg _ (intervalIntegral.integral_congr fun θ _ ↦ by ring)

/-- Relation $(\mathcal{P}_1 f)(r) = \frac{1}{r} \mathcal{P}_0(y \mapsto y f(y))(r)$ for
$r \ne 0$. -/
theorem abelP1_eq_one_div_mul_abelP0 (f : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) :
    abelP1 f r = (1 / r) * abelP0 (fun y ↦ y * f y) r := by
  rw [← mul_abelP1, one_div, inv_mul_cancel_left₀ hr]

/-- Quotient form $(\mathcal{P}_1 f)(r) = \mathcal{P}_0(y \mapsto y f(y))(r) / r$ ($r \ne 0$). -/
theorem abelP1_eq_abelP0_div (f : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) :
    abelP1 f r = abelP0 (fun y ↦ y * f y) r / r := by
  rw [abelP1_eq_one_div_mul_abelP0 f hr, one_div_mul_eq_div]

@[simp] theorem abelP1_zero_of_eq_zero {f : ℝ → ℝ} (hf0 : f 0 = 0) : abelP1 f 0 = 0 := by
  simp [abelP1, hf0]

/-- Inverse Abel operator
$(\mathcal{P}_0^{-1} g)(r) = \frac{d}{dr} \int_0^{\pi/2} r \sin\theta\,g(r \sin\theta)\,d\theta$
(`\label{eq:POinv}`). -/
@[expose] def abelP0Inv (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (fun R ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), R * Real.sin θ * g (R * Real.sin θ)) r

/-- Definitional unfolding of `abelP0Inv`. -/
theorem abelP0Inv_def (g : ℝ → ℝ) (r : ℝ) :
    abelP0Inv g r =
      deriv (fun R ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), R * Real.sin θ * g (R * Real.sin θ)) r := rfl

/-- First-order inverse Abel operator
$(\mathcal{P}_1^{-1} g)(r) = \frac{1}{r} \mathcal{P}_0^{-1}(y \mapsto y g(y))(r)$
(`\label{eq:POinv}`). -/
@[expose] def abelP1Inv (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 / r) * abelP0Inv (fun y ↦ y * g y) r

/-- Definitional unfolding of `abelP1Inv`. -/
theorem abelP1Inv_def (g : ℝ → ℝ) (r : ℝ) :
    abelP1Inv g r = (1 / r) * abelP0Inv (fun y ↦ y * g y) r := rfl

/-- Quotient form $(\mathcal{P}_1^{-1} g)(r) = \mathcal{P}_0^{-1}(y \mapsto y g(y))(r) / r$. -/
theorem abelP1Inv_eq_abelP0Inv_div (g : ℝ → ℝ) (r : ℝ) :
    abelP1Inv g r = abelP0Inv (fun y ↦ y * g y) r / r := one_div_mul_eq_div _ _

/-- Trigonometric substitution $y = r \sin\theta$ transforming $\int_0^{\pi/2} h(r \sin\theta)$
into $\int_0^r \frac{h(y)}{\sqrt{r^2 - y^2}}\,dy$ for $r > 0$. -/
theorem integral_sin_mul_eq_abel_coord (h : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), h (r * Real.sin θ)) =
      ∫ y in (0 : ℝ)..r, h y / √(r ^ 2 - y ^ 2) := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun θ ↦ r * Real.sin θ) (f' := fun θ ↦ r * Real.cos θ)
    (g := fun y ↦ h y / √(r ^ 2 - y ^ 2)) (continuous_const.mul Real.continuous_sin).continuousOn
    (fun θ _ ↦ by simpa using (Real.hasDerivAt_sin θ).const_mul r)
    (fun θ hθ ↦ by
      rw [min_eq_left hpi2, max_eq_right hpi2] at hθ
      exact mul_nonneg hr.le (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).le)
  simp only [Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one] at hsub
  rw [← hsub]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [singleton_compl_mem_ae (Real.pi / 2)] with θ hθ hmem
  rw [uIoc_of_le hpi2] at hmem
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, Real.pi_pos], lt_of_le_of_ne hmem.2 hθ⟩
  have hsq : √(r ^ 2 - (r * Real.sin θ) ^ 2) = r * Real.cos θ := by
    rw [show r ^ 2 - (r * Real.sin θ) ^ 2 = (r * Real.cos θ) ^ 2 by
      nlinarith [Real.sin_sq_add_cos_sq θ], Real.sqrt_sq (mul_pos hr hcos).le]
  simp only [Function.comp_apply, hsq, div_mul_cancel₀ _ (mul_pos hr hcos).ne']

/-- Coordinate representation $(\mathcal{P}_0 f)(r) = \frac{2}{\pi} \int_0^r
\frac{f(y)}{\sqrt{r^2 - y^2}}\,dy$ for $r > 0$ (`\label{eq:PO}`). -/
theorem abelP0_eq_coord_integral (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    abelP0 f r = (2 / Real.pi) * ∫ y in (0 : ℝ)..r, f y / √(r ^ 2 - y ^ 2) := by
  rw [abelP0_def, integral_sin_mul_eq_abel_coord f hr]

/-- Coordinate representation $(\mathcal{P}_1 f)(r) = \frac{2}{\pi r} \int_0^r
\frac{y f(y)}{\sqrt{r^2 - y^2}}\,dy$ for $r > 0$ (`\label{eq:PO}`). -/
theorem abelP1_eq_coord_integral (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    abelP1 f r = (2 / (Real.pi * r)) * ∫ y in (0 : ℝ)..r, y * f y / √(r ^ 2 - y ^ 2) := by
  rw [abelP1_eq_one_div_mul_abelP0 f hr.ne', abelP0_eq_coord_integral _ hr, ← mul_assoc]
  congr 1; ring

/-- Coordinate derivative representation
$(\mathcal{P}_0^{-1} g)(r) = \frac{d}{dr} \int_0^r \frac{y g(y)}{\sqrt{r^2 - y^2}}\,dy$ ($r > 0$,
`\label{eq:POinv}`). -/
theorem abelP0Inv_eq_coord_deriv (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    abelP0Inv g r = deriv (fun R ↦ ∫ y in (0 : ℝ)..R, y * g y / √(R ^ 2 - y ^ 2)) r := by
  rw [abelP0Inv_def]; refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds hr] with R hR
  exact integral_sin_mul_eq_abel_coord (fun y ↦ y * g y) hR

/-- Coordinate derivative representation
$(\mathcal{P}_1^{-1} g)(r) = \frac{1}{r} \frac{d}{dr} \int_0^r
\frac{y^2 g(y)}{\sqrt{r^2 - y^2}}\,dy$ for $r > 0$ (`\label{eq:POinv}`). -/
theorem abelP1Inv_eq_coord_deriv (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    abelP1Inv g r =
      (1 / r) * deriv (fun R ↦ ∫ y in (0 : ℝ)..R, y ^ 2 * g y / √(R ^ 2 - y ^ 2)) r := by
  rw [abelP1Inv_def, abelP0Inv_eq_coord_deriv (fun y ↦ y * g y) hr]
  congr 2; ext R; exact intervalIntegral.integral_congr fun y _ ↦ by ring

/-! ### Wave-to-chain intertwining and Modified Bessel identities (`eq:PPderiv`) -/

/-- Continuity of $\mathcal{P}_0 f$ when $f$ is continuous. -/
theorem continuous_abelP0 {f : ℝ → ℝ} (hf : Continuous f) : Continuous (abelP0 f) :=
  continuous_const.mul <| continuous_halfPi_integral
    (hf.comp (continuous_fst.mul (Real.continuous_sin.comp continuous_snd)))

/-- Continuity of $\mathcal{P}_1 f$ when $f$ is continuous. -/
theorem continuous_abelP1 {f : ℝ → ℝ} (hf : Continuous f) : Continuous (abelP1 f) :=
  continuous_const.mul <| continuous_halfPi_integral
    ((Real.continuous_sin.comp continuous_snd).mul
      (hf.comp (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))))

/-- Spatial derivative of $\mathcal{P}_0 f$ for $f \in C^1(\mathbb{R})$:
$(\mathcal{P}_0 f)'(r) = (\mathcal{P}_1 f')(r)$. -/
theorem hasDerivAt_abelP0 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (r : ℝ) :
    HasDerivAt (abelP0 f) (abelP1 (deriv f) r) r := by
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hint := hasDerivAt_halfPi_integral
    (F := fun R θ ↦ f (R * Real.sin θ)) (F' := fun R θ ↦ Real.sin θ * deriv f (R * Real.sin θ))
    (hf.continuous.comp (continuous_fst.mul (Real.continuous_sin.comp continuous_snd)))
    ((Real.continuous_sin.comp continuous_snd).mul
      ((hf.continuous_deriv le_rfl).comp
        (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))))
    (fun R θ ↦ by
      have h1 : HasDerivAt (fun z ↦ z * Real.sin θ) (Real.sin θ) R := by
        simpa using (hasDerivAt_id R).mul_const (Real.sin θ)
      exact mul_comm (deriv f (R * Real.sin θ)) (Real.sin θ) ▸
        (hf_diff (R * Real.sin θ)).hasDerivAt.comp R h1) r
  exact hint.const_mul (2 / Real.pi)

/-- Spatial derivative identity $(\mathcal{P}_0 f)' = \mathcal{P}_1 f'$ for $f \in C^1$. -/
theorem deriv_abelP0 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (r : ℝ) :
    deriv (abelP0 f) r = abelP1 (deriv f) r :=
  (hasDerivAt_abelP0 hf r).deriv

private theorem integral_sin_mul_eq_add_cos_sq_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (r : ℝ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * g (r * Real.sin θ)) =
      g 0 + r * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * deriv g (r * Real.sin θ) := by
  have hg_diff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hu : ∀ θ ∈ uIcc 0 (Real.pi / 2), HasDerivAt (fun φ ↦ g (r * Real.sin φ))
      (r * Real.cos θ * deriv g (r * Real.sin θ)) θ := fun θ _ ↦ by
    have hc := (hg_diff (r * Real.sin θ)).hasDerivAt.comp θ ((Real.hasDerivAt_sin θ).const_mul r)
    change HasDerivAt (fun φ ↦ g (r * Real.sin φ))
      (deriv g (r * Real.sin θ) * (r * Real.cos θ)) θ at hc
    exact mul_comm (deriv g (r * Real.sin θ)) (r * Real.cos θ) ▸ hc
  have hv : ∀ θ ∈ uIcc 0 (Real.pi / 2), HasDerivAt (fun φ ↦ -Real.cos φ) (Real.sin θ) θ :=
    fun θ _ ↦ neg_neg (Real.sin θ) ▸ (Real.hasDerivAt_cos θ).neg
  have hu' : IntervalIntegrable
      (fun θ ↦ r * Real.cos θ * deriv g (r * Real.sin θ)) volume 0 (Real.pi / 2) :=
    ((continuous_const.mul Real.continuous_cos).mul
      ((hg.continuous_deriv le_rfl).comp
        (continuous_const.mul Real.continuous_sin))).intervalIntegrable _ _
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'
    (Real.continuous_sin.intervalIntegrable _ _)
  rw [intervalIntegral.integral_congr fun θ _ ↦ mul_comm _ _, hparts,
    show g (r * Real.sin (Real.pi / 2)) * (-Real.cos (Real.pi / 2)) -
      g (r * Real.sin 0) * (-Real.cos 0) = g 0 by simp,
    sub_eq_add_neg, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  exact congr_arg (g 0 + ·) (intervalIntegral.integral_congr fun θ _ ↦ by ring)

/-- 1D radial Laplacian intertwining: if $w \in C^2(\mathbb{R})$ satisfies $w'(0) = 0$, then
$u = \mathcal{P}_0 w$ satisfies $u''(r) + u'(r) / r = (\mathcal{P}_0 w'')(r)$ ($r \ne 0$). -/
theorem abelP0_radial_laplacian {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (hw0 : deriv w 0 = 0)
    {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (abelP0 w)) r + deriv (abelP0 w) r / r = abelP0 (deriv (deriv w)) r := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hdw1 : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp hw).2.2
  have hddw_cont : Continuous (deriv (deriv w)) := hdw1.continuous_deriv le_rfl
  rw [funext (deriv_abelP0 hw1)]
  have hderiv_p1 : HasDerivAt (abelP1 (deriv w)) ((2 / Real.pi) *
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * deriv (deriv w) (r * Real.sin θ)) r := by
    have hdw_diff : Differentiable ℝ (deriv w) := hdw1.differentiable one_ne_zero
    exact (hasDerivAt_halfPi_integral
      (F := fun R θ ↦ Real.sin θ * deriv w (R * Real.sin θ))
      (F' := fun R θ ↦ Real.sin θ ^ 2 * deriv (deriv w) (R * Real.sin θ))
      ((Real.continuous_sin.comp continuous_snd).mul
        (hdw1.continuous.comp (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))))
      (((Real.continuous_sin.comp continuous_snd).pow 2).mul
        (hddw_cont.comp (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))))
      (fun R θ ↦ by
        have hc : HasDerivAt (fun z ↦ z * Real.sin θ) (Real.sin θ) R := by
          simpa using (hasDerivAt_id R).mul_const (Real.sin θ)
        have hc2 := ((hdw_diff (R * Real.sin θ)).hasDerivAt.comp R hc).const_mul (Real.sin θ)
        change HasDerivAt (fun z ↦ Real.sin θ * deriv w (z * Real.sin θ))
          (Real.sin θ * (deriv (deriv w) (R * Real.sin θ) * Real.sin θ)) R at hc2
        exact (by ring : Real.sin θ * (deriv (deriv w) (R * Real.sin θ) * Real.sin θ) =
          Real.sin θ ^ 2 * deriv (deriv w) (R * Real.sin θ)) ▸ hc2) r).const_mul (2 / Real.pi)
  rw [hderiv_p1.deriv, abelP1_def, integral_sin_mul_eq_add_cos_sq_deriv hdw1 r, hw0, zero_add]
  have hc_sin : Continuous (fun θ ↦ Real.sin θ ^ 2 * deriv (deriv w) (r * Real.sin θ)) :=
    (Real.continuous_sin.pow 2).mul (hddw_cont.comp (continuous_const.mul Real.continuous_sin))
  have hc_cos : Continuous (fun θ ↦ Real.cos θ ^ 2 * deriv (deriv w) (r * Real.sin θ)) :=
    (Real.continuous_cos.pow 2).mul (hddw_cont.comp (continuous_const.mul Real.continuous_sin))
  rw [show (2 / Real.pi) * (r * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.cos θ ^ 2 * deriv (deriv w) (r * Real.sin θ)) / r = (2 / Real.pi) *
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * deriv (deriv w) (r * Real.sin θ) by
      field_simp [hr],
    ← mul_add, ← intervalIntegral.integral_add
      (hc_sin.intervalIntegrable _ _) (hc_cos.intervalIntegrable _ _), abelP0_def]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [← add_mul, Real.sin_sq_add_cos_sq, one_mul]

/-- Time derivative of $u(r, t) = (\mathcal{P}_0 v(\cdot, t))(r)$ (`\label{eq:PPderiv}`):
$u_t = \mathcal{P}_0 v_t$. -/
theorem deriv_time_abelP0 {v : ℝ → ℝ → ℝ} (hv : ContDiff ℝ 1 (Function.uncurry v)) (r t : ℝ) :
    deriv (fun τ ↦ abelP0 (fun y ↦ v y τ) r) t = abelP0 (fun y ↦ deriv (v y) t) r := by
  have hdf_cont : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry v) p (0, 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp (hv.continuous_fderiv one_ne_zero)
  have hvt_eq : ∀ y τ, HasDerivAt (v y) (fderiv ℝ (Function.uncurry v) (y, τ) (0, 1)) τ :=
    fun y τ ↦ by
      simpa [Function.comp_def, Function.uncurry] using
        ((hv.differentiable one_ne_zero (y, τ)).hasFDerivAt.comp τ
          ((hasFDerivAt_const y τ).prodMk (hasFDerivAt_id τ))).hasDerivAt
  have hmap : Continuous (fun p : ℝ × ℝ ↦ (r * Real.sin p.2, p.1)) :=
    (continuous_const.mul (Real.continuous_sin.comp continuous_snd)).prodMk continuous_fst
  have hint := hasDerivAt_halfPi_integral (F := fun τ θ ↦ v (r * Real.sin θ) τ)
    (F' := fun τ θ ↦ fderiv ℝ (Function.uncurry v) (r * Real.sin θ, τ) (0, 1))
    (hv.continuous.comp hmap) (hdf_cont.comp hmap) (fun τ θ ↦ hvt_eq (r * Real.sin θ) τ) t
  simpa [abelP0, fun y τ ↦ (hvt_eq y τ).deriv] using (hint.const_mul (2 / Real.pi)).deriv

/-- Spatial derivative of $u(r, t) = (\mathcal{P}_0 v(\cdot, t))(r)$ (`\label{eq:PPderiv}`):
$u_r = \mathcal{P}_1 v_r$. -/
theorem deriv_space_abelP0 {v : ℝ → ℝ → ℝ} (hv : ContDiff ℝ 1 (Function.uncurry v)) (r t : ℝ) :
    deriv (fun R ↦ abelP0 (fun y ↦ v y t) R) r = abelP1 (fun y ↦ deriv (fun z ↦ v z t) y) r :=
  deriv_abelP0 (hv.comp (contDiff_id.prodMk contDiff_const)) r

/-- Free-end tension regularity $\lim_{r \to 0^+} r\,u_r(r, t) = 0$ for
$u(r, t) = (\mathcal{P}_0 v(\cdot, t))(r)$. -/
theorem tendsto_mul_deriv_space_abelP0_nhdsGT_zero {v : ℝ → ℝ → ℝ}
    (hv : ContDiff ℝ 1 (Function.uncurry v)) (t : ℝ) :
    Tendsto (fun r ↦ r * deriv (fun R ↦ abelP0 (fun y ↦ v y t) R) r) (𝓝[>] 0) (𝓝 0) := by
  have hw : ContDiff ℝ 1 (fun y ↦ v y t) := hv.comp (contDiff_id.prodMk contDiff_const)
  have hcont : Continuous (fun r ↦ r * deriv (fun R ↦ abelP0 (fun y ↦ v y t) R) r) := by
    rw [show (fun r ↦ r * deriv (fun R ↦ abelP0 (fun y ↦ v y t) R) r) =
      fun r ↦ r * abelP1 (deriv (fun y ↦ v y t)) r from funext fun r ↦
        congr_arg (r * ·) (deriv_space_abelP0 hv r t)]
    exact continuous_id.mul (continuous_abelP1 (hw.continuous_deriv le_rfl))
  have h0 := hcont.continuousAt (x := 0).tendsto
  rw [zero_mul] at h0; exact h0.mono_left nhdsWithin_le_nhds

/-- Wave-to-chain intertwining: if $v \in C^2(\mathbb{R}^2)$ solves $v_{tt} = v_{yy}$ with
$v_y(0, t) = 0$, then $u(r, t) = (\mathcal{P}_0 v(\cdot, t))(r)$ solves
$u_{tt} = u_{rr} + u_r / r$ for $r > 0$. -/
theorem abelP0_radial_wave_eq {v : ℝ → ℝ → ℝ} (hv : ContDiff ℝ 2 (Function.uncurry v))
    {t : ℝ} (hwave : ∀ y, deriv (deriv (v y)) t = deriv (deriv (fun z ↦ v z t)) y)
    (hbc : deriv (fun z ↦ v z t) 0 = 0) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun τ ↦ abelP0 (fun y ↦ v y τ) r)) t =
      deriv (deriv (fun R ↦ abelP0 (fun y ↦ v y t) R)) r +
        deriv (fun R ↦ abelP0 (fun y ↦ v y t) R) r / r := by
  have hv1 : ContDiff ℝ 1 (Function.uncurry v) := hv.of_le (by norm_num)
  have hw : ContDiff ℝ 2 (fun y ↦ v y t) := hv.comp (contDiff_id.prodMk contDiff_const)
  have hvt_c1 : ContDiff ℝ 1 (Function.uncurry fun y τ ↦ deriv (v y) τ) := by
    have heq : (Function.uncurry fun y τ ↦ deriv (v y) τ) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry v) p (0, 1) := by
      ext ⟨y, τ⟩
      have hc := ((hv1.differentiable one_ne_zero (y, τ)).hasFDerivAt.comp τ
        ((hasFDerivAt_const y τ).prodMk (hasFDerivAt_id τ))).hasDerivAt
      exact (by simpa [Function.comp_def, Function.uncurry] using hc : HasDerivAt (v y) _ τ).deriv
    have hv_succ : ContDiff ℝ ((1 : ℕ) + 1) (Function.uncurry v) := hv
    rw [heq]; exact ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff (n := 1)).comp
      (contDiff_succ_iff_fderiv.mp hv_succ).2.2
  rw [funext fun τ ↦ deriv_time_abelP0 hv1 r τ, deriv_time_abelP0 hvt_c1 r t, funext hwave,
    ← abelP0_radial_laplacian hw hbc hr.ne']

/-- Modified Bessel identity $(\mathcal{P}_0 \cosh(s\cdot))(r) = I_0(s r)$
(`\label{eq:PPderiv}`). -/
@[simp] theorem abelP0_cosh (s r : ℝ) :
    abelP0 (fun y ↦ Real.cosh (s * y)) r = Real.besselI 0 (s * r) := by
  suffices hmain : ∀ x : ℝ, abelP0 Real.cosh x = Real.besselI 0 x by
    simpa [abelP0_def, mul_assoc] using hmain (s * r)
  have hpos : ∀ x : ℝ, 0 < x → abelP0 Real.cosh x = Real.besselI 0 x := fun x hx ↦ by
    rw [Real.besselI_eq_poisson_integral_cosh (by norm_num : (-1 : ℝ) / 2 < 0) hx,
      show (x / 2) ^ (0 : ℝ) / (Real.Gamma (0 + 1 / 2) * √Real.pi) = 1 / Real.pi by
        rw [Real.rpow_zero, zero_add, Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le]]
    set G : ℝ → ℝ := fun u ↦ Real.cosh (x * u) * (1 - u ^ 2) ^ ((0 : ℝ) - 1 / 2)
    have hG_int : IntervalIntegrable G volume (-1) 1 := by
      refine (((Real.intervalIntegrable_poissonBesselI (ν := 0) (by norm_num) (-x)).add
        (Real.intervalIntegrable_poissonBesselI (ν := 0) (by norm_num) x)).const_mul
        (1 / 2)).congr fun u _ ↦ ?_
      simp only [G, Real.cosh_eq, neg_mul, neg_neg]; ring
    have hsplit : (∫ u in (-1 : ℝ)..1, G u) = 2 * ∫ u in (0 : ℝ)..1, G u := by
      have h1 : IntervalIntegrable G volume (-1) 0 :=
        hG_int.mono_set (uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
      have h2 : IntervalIntegrable G volume 0 1 :=
        hG_int.mono_set (uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hc := intervalIntegral.integral_comp_neg G (a := 0) (b := 1)
      have heven : (∫ u in (0 : ℝ)..1, G (-u)) = ∫ u in (0 : ℝ)..1, G u :=
        intervalIntegral.integral_congr fun u _ ↦ by simp [G, mul_neg, Real.cosh_neg]
      rw [neg_zero] at hc; rw [← hc, heven, two_mul]
    have hG_coord : (∫ u in (0 : ℝ)..1, G u) =
        ∫ u in (0 : ℝ)..1, Real.cosh (x * u) / √(1 ^ 2 - u ^ 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [singleton_compl_mem_ae 1] with u hu hmem
      rw [uIoc_of_le zero_le_one] at hmem
      have h1u : 0 < 1 - u ^ 2 := by nlinarith [hmem.1, lt_of_le_of_ne hmem.2 hu]
      dsimp only [G]
      rw [zero_sub, Real.rpow_neg h1u.le, ← Real.sqrt_eq_rpow, one_pow, div_eq_mul_inv]
    rw [hsplit, hG_coord, ← integral_sin_mul_eq_abel_coord (fun u ↦ Real.cosh (x * u))
      zero_lt_one, abelP0_def]
    simp only [one_mul]; ring
  intro x; rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hbn := Real.besselI_int_neg 0 (-x); norm_num at hbn
    rw [show abelP0 Real.cosh x = abelP0 Real.cosh (-x) by simp [abelP0_def, neg_mul], hbn]
    exact hpos (-x) (neg_pos.mpr hx)
  · simp [Real.besselI_zero]
  · exact hpos x hx

/-- Modified Bessel identity $(\mathcal{P}_1 \sinh(s\cdot))(r) = I_1(s r)$
(`\label{eq:PPderiv}`). -/
@[simp] theorem abelP1_sinh (s r : ℝ) :
    abelP1 (fun y ↦ Real.sinh (s * y)) r = Real.besselI 1 (s * r) := by
  suffices hmain : ∀ x : ℝ, abelP1 Real.sinh x = Real.besselI 1 x by
    simpa [abelP1_def, mul_assoc] using hmain (s * r)
  intro x
  have h1 : deriv (abelP0 Real.cosh) x = abelP1 Real.sinh x := by
    simpa [Real.deriv_cosh] using deriv_abelP0 (Real.contDiff_cosh.of_le le_top) x
  have h2 : abelP0 Real.cosh = Real.besselI 0 := funext fun z ↦ by simpa using abelP0_cosh 1 z
  have hd := (Real.hasDerivAt_besselI_int 0 x).deriv
  have hn := Real.besselI_neg_int 1 x; norm_num at hd hn
  rw [← h1, h2]; linarith [hd, hn]

/-! ### Abel kernel identity and inversion on $C^1[0, 2]$ -/

private theorem sin_pos_of_mem_Ioo_half_pi {ψ : ℝ} (hψ : ψ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < Real.sin ψ := Real.sin_pos_of_mem_Ioo ⟨hψ.1, by linarith [hψ.2, Real.pi_pos]⟩

private theorem sin_pos_of_mem_Ioc_half_pi {ψ : ℝ} (hψ : ψ ∈ Ioc (0 : ℝ) (Real.pi / 2)) :
    0 < Real.sin ψ := Real.sin_pos_of_mem_Ioo ⟨hψ.1, by linarith [hψ.2, Real.pi_pos]⟩

private theorem r_mul_sin_mem_Ioo_02 {r θ : ℝ} (hr : r ∈ Ioc (0 : ℝ) 2)
    (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) : r * Real.sin θ ∈ Ioo (0 : ℝ) 2 := by
  have hsin : 0 < Real.sin θ := sin_pos_of_mem_Ioo_half_pi hθ
  have hsin_lt : Real.sin θ < 1 := lt_of_le_of_ne (Real.sin_le_one θ) fun heq ↦ by
    have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    nlinarith [Real.sin_sq_add_cos_sq θ, heq]
  exact ⟨mul_pos hr.1 hsin, by nlinarith [hr.1, hr.2, hsin_lt]⟩

private theorem abel_kernel_subst_properties {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r) :
    let y : ℝ → ℝ := fun ψ ↦ √(s ^ 2 * Real.cos ψ ^ 2 + r ^ 2 * Real.sin ψ ^ 2)
    let y' : ℝ → ℝ := fun ψ ↦ (r ^ 2 - s ^ 2) * Real.sin ψ * Real.cos ψ / y ψ
    ContinuousOn y (uIcc 0 (Real.pi / 2)) ∧
    (∀ ψ ∈ Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt y (y' ψ) ψ) ∧
    (∀ ψ ∈ Ioo (0 : ℝ) (Real.pi / 2), 0 ≤ y' ψ) ∧ y 0 = s ∧ y (Real.pi / 2) = r ∧
    ∀ ψ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      (y ψ / √((r ^ 2 - y ψ ^ 2) * (y ψ ^ 2 - s ^ 2))) * y' ψ = 1 := by
  intro y y'; have hr : 0 < r := lt_of_le_of_lt hs hsr
  have hrs2 : 0 < r ^ 2 - s ^ 2 := by nlinarith
  have hy_sq_pos : ∀ ψ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      0 < s ^ 2 * Real.cos ψ ^ 2 + r ^ 2 * Real.sin ψ ^ 2 := fun ψ hψ ↦ by
    have hsin : 0 < Real.sin ψ := sin_pos_of_mem_Ioo_half_pi hψ
    linarith [show 0 ≤ s ^ 2 * Real.cos ψ ^ 2 by positivity,
      show 0 < r ^ 2 * Real.sin ψ ^ 2 by positivity]
  have hy_pos : ∀ ψ ∈ Ioo (0 : ℝ) (Real.pi / 2), 0 < y ψ :=
    fun ψ hψ ↦ Real.sqrt_pos.mpr (hy_sq_pos ψ hψ)
  refine ⟨(Real.continuous_sqrt.comp ((continuous_const.mul (Real.continuous_cos.pow 2)).add
    (continuous_const.mul (Real.continuous_sin.pow 2)))).continuousOn, fun ψ hψ ↦ ?_,
    fun ψ hψ ↦ ?_, by simp [y, Real.sqrt_sq hs], by simp [y, Real.sqrt_sq hr.le], fun ψ hψ ↦ ?_⟩
  · convert (((Real.hasDerivAt_cos ψ).pow 2).const_mul (s ^ 2) |>.add
      (((Real.hasDerivAt_sin ψ).pow 2).const_mul (r ^ 2))).sqrt (hy_sq_pos ψ hψ).ne' using 1
    dsimp [y', y]; ring
  · have hsin : 0 ≤ Real.sin ψ := (sin_pos_of_mem_Ioo_half_pi hψ).le
    have hcos := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hψ.1, Real.pi_pos], hψ.2⟩).le
    have hyp : 0 ≤ y ψ := (hy_pos ψ hψ).le; dsimp [y']; positivity
  · have hsin : 0 < Real.sin ψ := sin_pos_of_mem_Ioo_half_pi hψ
    have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hψ.1, Real.pi_pos], hψ.2⟩
    have hyp : 0 < y ψ := hy_pos ψ hψ
    have hysq := Real.sq_sqrt (hy_sq_pos ψ hψ).le
    have hsc := Real.sin_sq_add_cos_sq ψ
    have hprod : (r ^ 2 - y ψ ^ 2) * (y ψ ^ 2 - s ^ 2) =
        ((r ^ 2 - s ^ 2) * Real.sin ψ * Real.cos ψ) ^ 2 := by
      rw [show r ^ 2 - y ψ ^ 2 = (r ^ 2 - s ^ 2) * Real.cos ψ ^ 2 by nlinarith [hysq, hsc],
        show y ψ ^ 2 - s ^ 2 = (r ^ 2 - s ^ 2) * Real.sin ψ ^ 2 by nlinarith [hysq, hsc]]; ring
    have hnum_pos : 0 < (r ^ 2 - s ^ 2) * Real.sin ψ * Real.cos ψ := by positivity
    dsimp [y']; rw [hprod, Real.sqrt_sq hnum_pos.le]; field_simp [hyp.ne', hnum_pos.ne']

/-- Fundamental Abel inversion kernel identity
$\int_s^r \frac{y}{\sqrt{(r^2 - y^2)(y^2 - s^2)}}\,dy = \frac{\pi}{2}$ for $0 \le s < r$. -/
theorem integral_abel_kernel {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r) :
    (∫ y in s..r, y / √((r ^ 2 - y ^ 2) * (y ^ 2 - s ^ 2))) = Real.pi / 2 := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  obtain ⟨hcont, hderiv, hnonneg, h0, h1, hid⟩ := abel_kernel_subst_properties hs hsr
  dsimp only at h0 h1
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun z ↦ z / √((r ^ 2 - z ^ 2) * (z ^ 2 - s ^ 2))) hcont
    (by simpa [min_eq_left hpi2, max_eq_right hpi2] using hderiv)
    (by simpa [min_eq_left hpi2, max_eq_right hpi2] using hnonneg)
  rw [h0, h1] at hsub; rw [← hsub]
  trans (∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ))
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [singleton_compl_mem_ae (Real.pi / 2)] with ψ hψ hmem
    rw [uIoc_of_le hpi2] at hmem; exact hid ψ ⟨hmem.1, lt_of_le_of_ne hmem.2 hψ⟩
  · simp

private theorem integral_sin_pow_mul_integral_sin_pow (n : ℕ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (n + 1)) *
      (∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ ^ n) = Real.pi / (2 * (n + 1 : ℝ)) := by
  induction n with
  | zero => simp [integral_sin]
  | succ k ih =>
    have hrec := integral_sin_pow k (a := 0) (b := Real.pi / 2)
    simp only [Real.sin_zero, zero_pow (Nat.succ_ne_zero k), zero_mul, Real.cos_pi_div_two,
      mul_zero, sub_zero, zero_div, zero_add] at hrec
    rw [hrec, mul_assoc, mul_comm (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ k) _, ← mul_assoc,
      mul_assoc, ih]
    push_cast; field_simp; ring

/-- Angular double-integral identity
$\int_0^{\pi/2} \int_0^{\pi/2} h(\sin\theta \sin\varphi) \sin\theta\,d\varphi\,d\theta =
\frac{\pi}{2} \int_0^1 h(u)\,du$ for any continuous $h : \mathbb{R} \to \mathbb{R}$. -/
theorem integral_sin_mul_integral_sin_mul {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ * ∫ φ in (0 : ℝ)..(Real.pi / 2), h (Real.sin θ * Real.sin φ)) =
      (Real.pi / 2) * ∫ u in (0 : ℝ)..1, h u := by
  let L : (ℝ → ℝ) → ℝ := fun g ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2),
    Real.sin θ * ∫ φ in (0 : ℝ)..(Real.pi / 2), g (Real.sin θ * Real.sin φ)
  let R : (ℝ → ℝ) → ℝ := fun g ↦ (Real.pi / 2) * ∫ u in (0 : ℝ)..1, g u
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hcont_inner : ∀ {g : ℝ → ℝ}, Continuous g → Continuous (fun θ ↦
      Real.sin θ * ∫ φ in (0 : ℝ)..(Real.pi / 2), g (Real.sin θ * Real.sin φ)) := fun hg ↦
    Real.continuous_sin.mul (continuous_halfPi_integral
      (hg.comp ((Real.continuous_sin.comp continuous_fst).mul
        (Real.continuous_sin.comp continuous_snd))))
  have hint_inner : ∀ {g : ℝ → ℝ}, Continuous g → ∀ θ,
      IntervalIntegrable (fun φ ↦ g (Real.sin θ * Real.sin φ)) volume 0 (Real.pi / 2) :=
    fun hg θ ↦ (hg.comp (continuous_const.mul Real.continuous_sin)).intervalIntegrable _ _
  have hL_sub : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g →
      L (fun x ↦ f x - g x) = L f - L g := fun {f g} hf hg ↦ by
    dsimp only [L]
    have heq : (fun θ ↦ Real.sin θ * ∫ φ in (0 : ℝ)..(Real.pi / 2),
        (f (Real.sin θ * Real.sin φ) - g (Real.sin θ * Real.sin φ))) =
        fun θ ↦ Real.sin θ * (∫ φ in (0 : ℝ)..(Real.pi / 2), f (Real.sin θ * Real.sin φ)) -
          Real.sin θ * ∫ φ in (0 : ℝ)..(Real.pi / 2), g (Real.sin θ * Real.sin φ) := by
      ext θ; rw [intervalIntegral.integral_sub (hint_inner hf θ) (hint_inner hg θ), mul_sub]
    rw [heq, intervalIntegral.integral_sub ((hcont_inner hf).intervalIntegrable _ _)
      ((hcont_inner hg).intervalIntegrable _ _)]
  have hpoly : ∀ p : Polynomial ℝ, L (fun x ↦ p.eval x) = R (fun x ↦ p.eval x) := by
    intro p; induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have hL : L (fun x ↦ (p + q).eval x) = L (fun x ↦ p.eval x) + L (fun x ↦ q.eval x) := by
        dsimp only [L]
        have heq : (fun θ ↦ Real.sin θ *
            ∫ φ in (0 : ℝ)..(Real.pi / 2), (p + q).eval (Real.sin θ * Real.sin φ)) =
            fun θ ↦
              Real.sin θ * (∫ φ in (0 : ℝ)..(Real.pi / 2), p.eval (Real.sin θ * Real.sin φ)) +
              Real.sin θ * ∫ φ in (0 : ℝ)..(Real.pi / 2), q.eval (Real.sin θ * Real.sin φ) := by
          ext θ; simp_rw [Polynomial.eval_add]
          rw [intervalIntegral.integral_add (hint_inner p.continuous θ)
            (hint_inner q.continuous θ), mul_add]
        rw [heq, intervalIntegral.integral_add ((hcont_inner p.continuous).intervalIntegrable _ _)
          ((hcont_inner q.continuous).intervalIntegrable _ _)]
      have hR : R (fun x ↦ (p + q).eval x) = R (fun x ↦ p.eval x) + R (fun x ↦ q.eval x) := by
        dsimp only [R]; simp_rw [Polynomial.eval_add]
        rw [intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
          (q.continuous.intervalIntegrable _ _), mul_add]
      rw [hL, hR, hp, hq]
    | monomial n c =>
      dsimp only [L, R]; simp_rw [Polynomial.eval_monomial]
      have hl : (∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ * ∫ φ in (0 : ℝ)..(Real.pi / 2), c * (Real.sin θ * Real.sin φ) ^ n) =
          c * ((∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (n + 1)) *
            ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ ^ n) := by
        have hin : ∀ θ, (∫ φ in (0 : ℝ)..(Real.pi / 2), c * (Real.sin θ * Real.sin φ) ^ n) =
            (c * Real.sin θ ^ n) * ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ ^ n := fun θ ↦ by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun φ _ ↦ by rw [mul_pow, mul_assoc]
        simp_rw [hin]
        rw [show (fun θ ↦ Real.sin θ *
            ((c * Real.sin θ ^ n) * ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ ^ n)) = fun θ ↦
              (c * ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ ^ n) * Real.sin θ ^ (n + 1) by
          ext θ; rw [pow_succ]; ring, intervalIntegral.integral_const_mul]; ring
      rw [hl, integral_sin_pow_mul_integral_sin_pow n, intervalIntegral.integral_const_mul,
        integral_pow]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]; field_simp
  have hbound : ∀ {g : ℝ → ℝ} {M : ℝ}, 0 ≤ M → (∀ u ∈ Icc (0 : ℝ) 1, |g u| ≤ M) →
      |L g - R g| ≤ (Real.pi ^ 2 / 2) * M := fun {g M} hM hgb ↦ by
    have hmem01 : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ φ ∈ Icc (0 : ℝ) (Real.pi / 2),
        Real.sin θ * Real.sin φ ∈ Icc (0 : ℝ) 1 := fun θ hθ φ hφ ↦ by
      have hsθ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2])
      have hsφ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2])
      exact ⟨mul_nonneg hsθ hsφ,
        (mul_le_mul (Real.sin_le_one θ) (Real.sin_le_one φ) hsφ zero_le_one).trans_eq (one_mul 1)⟩
    have hL_le : |L g| ≤ (Real.pi / 2) ^ 2 * M := by
      dsimp only [L]; rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * (Real.pi / 2))
        fun θ hθ ↦ ?_).trans ?_
      · rw [uIoc_of_le hpi2] at hθ; have hθ' := Ioc_subset_Icc_self hθ
        have hsθ := Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1 (by linarith [hθ'.2])
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hsθ]
        have hin : ‖∫ φ in (0 : ℝ)..(Real.pi / 2), g (Real.sin θ * Real.sin φ)‖ ≤
            M * |Real.pi / 2 - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun φ hφ ↦ by
            rw [uIoc_of_le hpi2] at hφ; rw [Real.norm_eq_abs]
            exact hgb _ (hmem01 θ hθ' φ (Ioc_subset_Icc_self hφ))
        rw [sub_zero, abs_of_nonneg hpi2] at hin
        exact (mul_le_mul_of_nonneg_left hin hsθ).trans
          (mul_le_of_le_one_left (mul_nonneg hM hpi2) (Real.sin_le_one θ))
      · rw [sub_zero, abs_of_nonneg hpi2]; exact le_of_eq (by ring)
    have hR_le : |R g| ≤ (Real.pi / 2) * M := by
      dsimp only [R]; rw [abs_mul, abs_of_nonneg hpi2, ← Real.norm_eq_abs]
      have hu : ‖∫ u in (0 : ℝ)..1, g u‖ ≤ M * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
          rw [uIoc_of_le zero_le_one] at hu; rw [Real.norm_eq_abs]
          exact hgb u (Ioc_subset_Icc_self hu)
      simpa [mul_comm M] using mul_le_mul_of_nonneg_left hu hpi2
    have hcoeff : (Real.pi / 2) ^ 2 + Real.pi / 2 ≤ Real.pi ^ 2 / 2 := by
      nlinarith [Real.two_le_pi]
    calc |L g - R g| ≤ |L g| + |R g| := by simpa [sub_eq_add_neg] using abs_add_le (L g) (-R g)
      _ ≤ (Real.pi / 2) ^ 2 * M + (Real.pi / 2) * M := add_le_add hL_le hR_le
      _ = ((Real.pi / 2) ^ 2 + Real.pi / 2) * M := by ring
      _ ≤ (Real.pi ^ 2 / 2) * M := mul_le_mul_of_nonneg_right hcoeff hM
  apply eq_of_sub_eq_zero; rw [← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
  rw [zero_add]; have hden : 0 < Real.pi ^ 2 / 2 + 1 := by positivity
  obtain ⟨p, hp⟩ :=
    exists_polynomial_near_of_continuousOn 0 1 h hh.continuousOn _ (div_pos hε hden)
  have hR_sub : R (fun x ↦ p.eval x - h x) = R (fun x ↦ p.eval x) - R h := by
    dsimp only [R]
    rw [intervalIntegral.integral_sub (p.continuous.intervalIntegrable _ _)
      (hh.intervalIntegrable _ _), mul_sub]
  rw [show |L h - R h| = |L (fun x ↦ p.eval x - h x) - R (fun x ↦ p.eval x - h x)| by
    rw [hL_sub p.continuous hh, hR_sub, hpoly p, sub_sub_sub_cancel_left, abs_sub_comm]]
  refine (hbound (div_pos hε hden).le fun u hu ↦ (hp u hu).le).trans ?_
  rw [mul_div_assoc']; exact (div_le_iff₀ hden).mpr (by nlinarith)

/-- Explicit derivative-form representation of $\mathcal{P}_0^{-1} g$ for $g \in C^1(\mathbb{R})$:
$(\mathcal{P}_0^{-1} g)(r) = g(0) + r \int_0^{\pi/2} g'(r \sin\varphi)\,d\varphi$. -/
theorem abelP0Inv_eq_add_integral_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (r : ℝ) :
    abelP0Inv g r = g 0 + r * ∫ φ in (0 : ℝ)..(Real.pi / 2), deriv g (r * Real.sin φ) := by
  have hg_diff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  let arg : ℝ × ℝ → ℝ := fun p ↦ p.1 * Real.sin p.2
  have harg : Continuous arg := continuous_fst.mul (Real.continuous_sin.comp continuous_snd)
  have hint := hasDerivAt_halfPi_integral
    (F := fun R φ ↦ R * Real.sin φ * g (R * Real.sin φ))
    (F' := fun R φ ↦ Real.sin φ * g (R * Real.sin φ) +
      R * Real.sin φ ^ 2 * deriv g (R * Real.sin φ))
    (harg.mul (hg.continuous.comp harg))
    (((Real.continuous_sin.comp continuous_snd).mul (hg.continuous.comp harg)).add
      ((continuous_fst.mul ((Real.continuous_sin.comp continuous_snd).pow 2)).mul
        (hdg_cont.comp harg)))
    (fun R φ ↦ by
      have h1 : HasDerivAt (fun z ↦ z * Real.sin φ) (Real.sin φ) R := by
        simpa using (hasDerivAt_id R).mul_const (Real.sin φ)
      have h3 := h1.mul ((hg_diff (R * Real.sin φ)).hasDerivAt.comp R h1)
      change HasDerivAt (fun z ↦ z * Real.sin φ * g (z * Real.sin φ))
        (Real.sin φ * g (R * Real.sin φ) +
          R * Real.sin φ * (deriv g (R * Real.sin φ) * Real.sin φ)) R at h3
      exact (by ring : Real.sin φ * g (R * Real.sin φ) +
        R * Real.sin φ * (deriv g (R * Real.sin φ) * Real.sin φ) =
        Real.sin φ * g (R * Real.sin φ) + R * Real.sin φ ^ 2 * deriv g (R * Real.sin φ)) ▸ h3) r
  have hc1 : Continuous (fun φ ↦ Real.sin φ * g (r * Real.sin φ)) :=
    Real.continuous_sin.mul (hg.continuous.comp (continuous_const.mul Real.continuous_sin))
  have hc4 : Continuous (fun φ ↦ Real.sin φ ^ 2 * deriv g (r * Real.sin φ)) :=
    (Real.continuous_sin.pow 2).mul (hdg_cont.comp (continuous_const.mul Real.continuous_sin))
  have hc2 : Continuous (fun φ ↦ r * Real.sin φ ^ 2 * deriv g (r * Real.sin φ)) :=
    (continuous_const.mul (Real.continuous_sin.pow 2)).mul
      (hdg_cont.comp (continuous_const.mul Real.continuous_sin))
  have hc3 : Continuous (fun φ ↦ Real.cos φ ^ 2 * deriv g (r * Real.sin φ)) :=
    (Real.continuous_cos.pow 2).mul (hdg_cont.comp (continuous_const.mul Real.continuous_sin))
  rw [abelP0Inv_def, hint.deriv,
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    integral_sin_mul_eq_add_cos_sq_deriv hg r, add_assoc,
    show (∫ φ in (0 : ℝ)..(Real.pi / 2), r * Real.sin φ ^ 2 * deriv g (r * Real.sin φ)) =
        r * ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ ^ 2 * deriv g (r * Real.sin φ) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun φ _ ↦ by ring,
    ← mul_add, ← intervalIntegral.integral_add
      (hc3.intervalIntegrable _ _) (hc4.intervalIntegrable _ _)]
  congr 2; refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [← add_mul, add_comm, Real.sin_sq_add_cos_sq, one_mul]

/-- Continuity of $\mathcal{P}_0^{-1} g$ when $g \in C^1(\mathbb{R})$. -/
theorem continuous_abelP0Inv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (abelP0Inv g) := by
  rw [funext (abelP0Inv_eq_add_integral_deriv hg)]
  exact continuous_const.add (continuous_id.mul (continuous_halfPi_integral
    ((hg.continuous_deriv le_rfl).comp
      (continuous_fst.mul (Real.continuous_sin.comp continuous_snd)))))

/-- Continuity of $\mathcal{P}_1^{-1} g$ when $g \in C^1(\mathbb{R})$ with $g(0) = 0$. -/
theorem continuous_abelP1Inv_of_eq_zero {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hg0 : g 0 = 0) :
    Continuous (abelP1Inv g) := by
  have hmul : ContDiff ℝ 1 (fun y ↦ y * g y) := contDiff_id.mul hg
  have heq : abelP1Inv g =
      fun r ↦ ∫ φ in (0 : ℝ)..(Real.pi / 2), deriv (fun y ↦ y * g y) (r * Real.sin φ) := by
    ext r; rcases eq_or_ne r 0 with rfl | hr
    · have hd : HasDerivAt (fun y ↦ y * g y) (1 * g 0 + 0 * deriv g 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul (hg.differentiable one_ne_zero 0).hasDerivAt
      rw [hg0, mul_zero, zero_mul, add_zero] at hd; simp [abelP1Inv_def, hd.deriv]
    · rw [abelP1Inv_def, abelP0Inv_eq_add_integral_deriv hmul r]
      simp [hr, one_div, inv_mul_cancel_left₀]
  rw [heq]; exact continuous_halfPi_integral ((hmul.continuous_deriv le_rfl).comp
    (continuous_fst.mul (Real.continuous_sin.comp continuous_snd)))

/-- Unconditional left inverse $\mathcal{P}_0^{-1}(\mathcal{P}_0 f)(r) = f(r)$ for continuous
$f$. -/
theorem abelP0Inv_abelP0_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (r : ℝ) :
    abelP0Inv (abelP0 f) r = f r := by
  rw [abelP0Inv_def]
  have hId : (fun R ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), R * Real.sin θ * abelP0 f (R * Real.sin θ)) =
      fun R ↦ ∫ y in (0 : ℝ)..R, f y := by
    ext R
    have h1 : (∫ θ in (0 : ℝ)..(Real.pi / 2), R * Real.sin θ * abelP0 f (R * Real.sin θ)) =
        (2 / Real.pi) * R * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ * ∫ φ in (0 : ℝ)..(Real.pi / 2), f (R * (Real.sin θ * Real.sin φ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by simp only [abelP0_def, mul_assoc]; ring
    rw [h1, integral_sin_mul_integral_sin_mul (h := fun u ↦ f (R * u))
      (hf.comp (continuous_const.mul continuous_id))]
    have hs := intervalIntegral.integral_comp_mul_deriv
      (f := fun u : ℝ ↦ R * u) (f' := fun _ : ℝ ↦ R) (g := f) (a := 0) (b := 1)
      (fun u _ ↦ by simpa using (hasDerivAt_id u).const_mul R) continuousOn_const hf
    dsimp only [Function.comp_apply] at hs
    rw [mul_zero, mul_one, intervalIntegral.integral_mul_const] at hs
    calc (2 / Real.pi) * R * ((Real.pi / 2) * ∫ u in (0 : ℝ)..1, f (R * u))
        = ((2 / Real.pi) * (Real.pi / 2)) * ((∫ u in (0 : ℝ)..1, f (R * u)) * R) := by ring
      _ = ∫ y in (0 : ℝ)..R, f y := by rw [hs]; field_simp [Real.pi_ne_zero]
  rw [hId]; exact Continuous.deriv_integral f hf 0 r

/-- Right inverse $\mathcal{P}_0(\mathcal{P}_0^{-1} g)(r) = g(r)$ for $g \in C^1(\mathbb{R})$. -/
theorem abelP0_abelP0Inv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (r : ℝ) :
    abelP0 (abelP0Inv g) r = g r := by
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  rw [abelP0_def, funext (abelP0Inv_eq_add_integral_deriv hg)]
  have hc2 : Continuous (fun θ ↦ r * Real.sin θ *
      ∫ φ in (0 : ℝ)..(Real.pi / 2), deriv g (r * Real.sin θ * Real.sin φ)) :=
    (continuous_const.mul Real.continuous_sin).mul (continuous_halfPi_integral
      (hdg_cont.comp ((continuous_const.mul (Real.continuous_sin.comp continuous_fst)).mul
        (Real.continuous_sin.comp continuous_snd))))
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _), mul_add,
    show (2 / Real.pi) * ∫ _ in (0 : ℝ)..(Real.pi / 2), g 0 = g 0 by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [Real.pi_ne_zero],
    show (∫ θ in (0 : ℝ)..(Real.pi / 2), r * Real.sin θ *
        ∫ φ in (0 : ℝ)..(Real.pi / 2), deriv g (r * Real.sin θ * Real.sin φ)) =
        r * ((Real.pi / 2) * ∫ u in (0 : ℝ)..1, deriv g (r * u)) by
      rw [← integral_sin_mul_integral_sin_mul (h := fun u ↦ deriv g (r * u))
        (hdg_cont.comp (continuous_const.mul continuous_id)),
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by simp only [mul_assoc]]
  have hs := intervalIntegral.integral_comp_mul_deriv
    (f := fun u : ℝ ↦ r * u) (f' := fun _ : ℝ ↦ r) (g := deriv g) (a := 0) (b := 1)
    (fun u _ ↦ by simpa using (hasDerivAt_id u).const_mul r) continuousOn_const hdg_cont
  dsimp only [Function.comp_apply] at hs
  have hsub : (∫ y in (0 : ℝ)..r, deriv g y) = g r - g 0 := by
    simpa using intervalIntegral.integral_deriv_eq_sub (f := g) (a := 0) (b := r)
      (fun x _ ↦ hg.differentiable one_ne_zero x) (hdg_cont.intervalIntegrable 0 r)
  rw [mul_zero, mul_one, intervalIntegral.integral_mul_const, hsub] at hs
  calc g 0 + (2 / Real.pi) * (r * ((Real.pi / 2) * ∫ u in (0 : ℝ)..1, deriv g (r * u)))
      = g 0 + ((2 / Real.pi) * (Real.pi / 2)) * ((∫ u in (0 : ℝ)..1, deriv g (r * u)) * r) := by
        ring
    _ = g r := by rw [hs]; field_simp [Real.pi_ne_zero]; ring

/-- Unconditional left inverse $\mathcal{P}_1^{-1}(\mathcal{P}_1 f)(r) = f(r)$ ($r \ne 0$). -/
theorem abelP1Inv_abelP1_of_continuous {f : ℝ → ℝ} (hf : Continuous f) {r : ℝ} (hr : r ≠ 0) :
    abelP1Inv (abelP1 f) r = f r := by
  rw [abelP1Inv_def, show (fun y ↦ y * abelP1 f y) = abelP0 (fun y ↦ y * f y) from
      funext (mul_abelP1 f),
    abelP0Inv_abelP0_of_continuous (f := fun y ↦ y * f y) (continuous_id.mul hf) r,
    one_div, inv_mul_cancel_left₀ hr]

/-- Right inverse $\mathcal{P}_1(\mathcal{P}_1^{-1} g)(r) = g(r)$ for $g \in C^1$, $g(0) = 0$. -/
theorem abelP1_abelP1Inv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hg0 : g 0 = 0) (r : ℝ) :
    abelP1 (abelP1Inv g) r = g r := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [abelP1_zero_of_eq_zero (by simp [abelP1Inv_def]), hg0]
  · have hmul : ContDiff ℝ 1 (fun y ↦ y * g y) := contDiff_id.mul hg
    have heq : (fun y ↦ y * abelP1Inv g y) = abelP0Inv (fun z ↦ z * g z) := by
      ext y; rcases eq_or_ne y 0 with rfl | hy
      · simp [abelP0Inv_eq_add_integral_deriv hmul 0]
      · simp only [abelP1Inv_def, one_div, mul_inv_cancel_left₀ hy]
    rw [abelP1_eq_one_div_mul_abelP0 _ hr, heq, abelP0_abelP0Inv hmul r,
      one_div, inv_mul_cancel_left₀ hr]

private theorem abelP0_congr_on_Ioc {f₁ f₂ : ℝ → ℝ} {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 2)
    (h : ∀ y ∈ Ioo (0 : ℝ) 2, f₁ y = f₂ y) : abelP0 f₁ r = abelP0 f₂ r := by
  simp only [abelP0_def]; congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [singleton_compl_mem_ae (Real.pi / 2)] with θ hθ hmem
  rw [uIoc_of_le (by positivity)] at hmem
  exact h _ (r_mul_sin_mem_Ioo_02 hr ⟨hmem.1, lt_of_le_of_ne hmem.2 hθ⟩)

private theorem abelP1_congr_on_Ioc {f₁ f₂ : ℝ → ℝ} {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 2)
    (h : ∀ y ∈ Ioo (0 : ℝ) 2, f₁ y = f₂ y) : abelP1 f₁ r = abelP1 f₂ r := by
  simp only [abelP1_def]; congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [singleton_compl_mem_ae (Real.pi / 2)] with θ hθ hmem
  rw [uIoc_of_le (by positivity)] at hmem
  rw [h _ (r_mul_sin_mem_Ioo_02 hr ⟨hmem.1, lt_of_le_of_ne hmem.2 hθ⟩)]

private theorem abelP0Inv_congr_on_Ioo {g₁ g₂ : ℝ → ℝ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2)
    (h : ∀ y ∈ Ioo (0 : ℝ) 2, g₁ y = g₂ y) : abelP0Inv g₁ r = abelP0Inv g₂ r := by
  simp only [abelP0Inv_def]; refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with R hR
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le (by positivity)] at hθ; rcases eq_or_lt_of_le hθ.1 with h0 | hpos
  · simp [← h0]
  · rw [h _ ⟨mul_pos hR.1 (sin_pos_of_mem_Ioc_half_pi ⟨hpos, hθ.2⟩),
      lt_of_le_of_lt (mul_le_of_le_one_right hR.1.le (Real.sin_le_one θ)) hR.2⟩]

private theorem abelP1Inv_congr_on_Ioo {g₁ g₂ : ℝ → ℝ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2)
    (h : ∀ y ∈ Ioo (0 : ℝ) 2, g₁ y = g₂ y) : abelP1Inv g₁ r = abelP1Inv g₂ r :=
  congr_arg _ (abelP0Inv_congr_on_Ioo hr fun y hy ↦ by rw [h y hy])

/-- Local $C^1[0, 2]$ left inverse $\mathcal{P}_0^{-1}(\mathcal{P}_0 f)(r) = f(r)$ on $(0, 2)$. -/
theorem abelP0Inv_abelP0_on_Ioo {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 2))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) : abelP0Inv (abelP0 f) r = f r := by
  rw [abelP0Inv_congr_on_Ioo hr fun R hR ↦ abelP0_congr_on_Ioc (Ioo_subset_Ioc_self hR)
      fun y hy ↦ (extC1Icc02_of_mem (f := f) (Ioo_subset_Icc_self hy)).symm,
    abelP0Inv_abelP0_of_continuous (contDiff_extC1Icc02 hf).continuous r]
  exact extC1Icc02_of_mem (f := f) (Ioo_subset_Icc_self hr)

/-- Right inverse $\mathcal{P}_0(\mathcal{P}_0^{-1} g)(r) = g(r)$ on $(0, 2]$ ($C^1[0, 2]$). -/
theorem abelP0_abelP0Inv_on_Ioc {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 2))
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 2) : abelP0 (abelP0Inv g) r = g r := by
  rw [abelP0_congr_on_Ioc hr fun y hy ↦ abelP0Inv_congr_on_Ioo hy fun z hz ↦
      (extC1Icc02_of_mem (f := g) (Ioo_subset_Icc_self hz)).symm,
    abelP0_abelP0Inv (contDiff_extC1Icc02 hg) r]
  exact extC1Icc02_of_mem (f := g) (Ioc_subset_Icc_self hr)

/-- Local $C^1[0, 2]$ left inverse $\mathcal{P}_1^{-1}(\mathcal{P}_1 f)(r) = f(r)$ on $(0, 2)$. -/
theorem abelP1Inv_abelP1_on_Ioo {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 2))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) : abelP1Inv (abelP1 f) r = f r := by
  rw [abelP1Inv_def, show (fun y ↦ y * abelP1 f y) = abelP0 (fun y ↦ y * f y) from
      funext (mul_abelP1 f),
    abelP0Inv_abelP0_on_Ioo (f := fun y ↦ y * f y) (contDiffOn_id.mul hf) hr,
    one_div, inv_mul_cancel_left₀ hr.1.ne']

/-- Local $C^1[0, 2]$ right inverse $\mathcal{P}_1(\mathcal{P}_1^{-1} g)(r) = g(r)$ on $[0, 2]$
when $g(0) = 0$. -/
theorem abelP1_abelP1Inv_on_Icc {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 2)) (hg0 : g 0 = 0)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) : abelP1 (abelP1Inv g) r = g r := by
  rcases eq_or_lt_of_le hr.1 with h0 | hpos
  · rw [← h0, abelP1_zero_of_eq_zero (by simp [abelP1Inv_def]), hg0]
  · have hG0 : extC1Icc02 g 0 = 0 := by rw [extC1Icc02_of_mem ⟨le_rfl, zero_le_two⟩, hg0]
    rw [abelP1_congr_on_Ioc ⟨hpos, hr.2⟩ fun y hy ↦ abelP1Inv_congr_on_Ioo hy fun z hz ↦
        (extC1Icc02_of_mem (f := g) (Ioo_subset_Icc_self hz)).symm,
      abelP1_abelP1Inv (contDiff_extC1Icc02 hg) hG0 r]
    exact extC1Icc02_of_mem (f := g) hr

/-- Bessel inversion $\mathcal{P}_0^{-1}(I_0(s\cdot))(r) = \cosh(s r)$. -/
theorem abelP0Inv_besselI_zero (s r : ℝ) :
    abelP0Inv (fun y ↦ Real.besselI 0 (s * y)) r = Real.cosh (s * r) := by
  rw [show (fun y ↦ Real.besselI 0 (s * y)) = abelP0 (fun y ↦ Real.cosh (s * y)) from
      funext fun y ↦ (abelP0_cosh s y).symm,
    abelP0Inv_abelP0_of_continuous (f := fun y ↦ Real.cosh (s * y))
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)) r]

/-- Bessel inversion $\mathcal{P}_1^{-1}(I_1(s\cdot))(r) = \sinh(s r)$ for $r \ne 0$. -/
theorem abelP1Inv_besselI_one (s : ℝ) {r : ℝ} (hr : r ≠ 0) :
    abelP1Inv (fun y ↦ Real.besselI 1 (s * y)) r = Real.sinh (s * r) := by
  rw [show (fun y ↦ Real.besselI 1 (s * y)) = abelP1 (fun y ↦ Real.sinh (s * y)) from
      funext fun y ↦ (abelP1_sinh s y).symm,
    abelP1Inv_abelP1_of_continuous (f := fun y ↦ Real.sinh (s * y))
      (Real.continuous_sinh.comp (continuous_const.mul continuous_id)) hr]

/-! ### Explicit Abel conjugation, Bessel eigenfunctions, and hyperbolic span density -/

/-- Transformed velocity $\gamma(r)$ of \eqref{eq:explA} via explicit Abel conjugation. -/
@[expose] def abelBackstepVel (lam : ℝ) (ut ur : ℝ → ℝ) (r : ℝ) : ℝ :=
  abelP0 (fun y ↦ Real.cosh (lam * y) * abelP0Inv ut y + Real.sinh (lam * y) * abelP1Inv ur y) r

/-- Definitional unfolding of `abelBackstepVel`. -/
theorem abelBackstepVel_def (lam : ℝ) (ut ur : ℝ → ℝ) (r : ℝ) : abelBackstepVel lam ut ur r =
    abelP0 (fun y ↦ Real.cosh (lam * y) * abelP0Inv ut y +
      Real.sinh (lam * y) * abelP1Inv ur y) r := rfl

/-- Transformed strain $\delta(r)$ of \eqref{eq:explB} via explicit Abel conjugation. -/
@[expose] def abelBackstepStrain (lam : ℝ) (ut ur : ℝ → ℝ) (r : ℝ) : ℝ :=
  abelP1 (fun y ↦ Real.sinh (lam * y) * abelP0Inv ut y + Real.cosh (lam * y) * abelP1Inv ur y) r

/-- Definitional unfolding of `abelBackstepStrain`. -/
theorem abelBackstepStrain_def (lam : ℝ) (ut ur : ℝ → ℝ) (r : ℝ) :
    abelBackstepStrain lam ut ur r = abelP1 (fun y ↦
      Real.sinh (lam * y) * abelP0Inv ut y + Real.cosh (lam * y) * abelP1Inv ur y) r := rfl

/-- Riemann pair $(\bar{\xi}, \bar{\eta})$ from radial strain $u_r$ and velocity $u_t$. -/
@[expose] def riemannFromVelStrain (ur ut : ℝ → ℝ) (r : ℝ) : ℝ × ℝ :=
  (riemannXiBarXhPointwise r (ur r) (ut r), riemannEtaBarXhPointwise r (ur r) (ut r))

/-- Definitional unfolding of `riemannFromVelStrain`. -/
theorem riemannFromVelStrain_def (ur ut : ℝ → ℝ) (r : ℝ) : riemannFromVelStrain ur ut r =
    (riemannXiBarXhPointwise r (ur r) (ut r), riemannEtaBarXhPointwise r (ur r) (ut r)) := rfl

/-- Explicit formula for `riemannFromVelStrain`. -/
theorem riemannFromVelStrain_apply (ur ut : ℝ → ℝ) (r : ℝ) :
    riemannFromVelStrain ur ut r = (√r / 2 * (ur r + ut r), √r / 2 * (ur r - ut r)) := rfl

/-- Explicit target Riemann pair $(\alpha, \beta)$ of \eqref{eq:VWtoab} from $(u_t, u_r)$. -/
@[expose] def abelBackstepRiemann (lam : ℝ) (ut ur : ℝ → ℝ) (r : ℝ) : ℝ × ℝ :=
  riemannFromVelStrain (abelBackstepStrain lam ut ur) (abelBackstepVel lam ut ur) r

/-- Definitional unfolding of `abelBackstepRiemann`. -/
theorem abelBackstepRiemann_def (lam : ℝ) (ut ur : ℝ → ℝ) (r : ℝ) :
    abelBackstepRiemann lam ut ur r =
      (√r / 2 * (abelBackstepStrain lam ut ur r + abelBackstepVel lam ut ur r),
       √r / 2 * (abelBackstepStrain lam ut ur r - abelBackstepVel lam ut ur r)) := rfl

/-- Explicit Abel backstepping operator $\mathcal{T}_\lambda^{\mathrm{abel}}$ on Riemann pairs. -/
@[expose] def abelBackstepPair (lam : ℝ) (Φ : ℝ → ℝ × ℝ) (r : ℝ) : ℝ × ℝ :=
  abelBackstepRiemann lam (fun y ↦ targetDispFromRiemann y (Φ y).1 (Φ y).2)
    (fun y ↦ targetCompanionFromRiemann y (Φ y).1 (Φ y).2) r

/-- Definitional unfolding of `abelBackstepPair`. -/
theorem abelBackstepPair_def (lam : ℝ) (Φ : ℝ → ℝ × ℝ) (r : ℝ) : abelBackstepPair lam Φ r =
    abelBackstepRiemann lam (fun y ↦ targetDispFromRiemann y (Φ y).1 (Φ y).2)
      (fun y ↦ targetCompanionFromRiemann y (Φ y).1 (Φ y).2) r := rfl

private theorem abelP0Inv_congr_pos {g₁ g₂ : ℝ → ℝ} (hg : ∀ z > 0, g₁ z = g₂ z)
    {y : ℝ} (hy : 0 < y) : abelP0Inv g₁ y = abelP0Inv g₂ y := by
  simp only [abelP0Inv_def]; refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds hy] with R hR; refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le (by positivity)] at hθ; rcases eq_or_lt_of_le hθ.1 with h0 | hp
  · simp [← h0]
  · rw [hg _ (mul_pos hR (sin_pos_of_mem_Ioc_half_pi ⟨hp, hθ.2⟩))]

private theorem abelBackstepRiemann_congr_pos (lam : ℝ) {ut₁ ut₂ ur₁ ur₂ : ℝ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hut : ∀ y > 0, ut₁ y = ut₂ y) (hur : ∀ y > 0, ur₁ y = ur₂ y) :
    abelBackstepRiemann lam ut₁ ur₁ r = abelBackstepRiemann lam ut₂ ur₂ r := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp [abelBackstepRiemann_def]
  · have hc0 : ∀ y > 0, abelP0Inv ut₁ y = abelP0Inv ut₂ y := fun _ hy ↦ abelP0Inv_congr_pos hut hy
    have hc1 : ∀ y > 0, abelP1Inv ur₁ y = abelP1Inv ur₂ y := fun _ hy ↦
      congr_arg _ (abelP0Inv_congr_pos (fun z hz ↦ by rw [hur z hz]) hy)
    have hsin_pos : ∀ {θ : ℝ}, θ ∈ uIoc 0 (Real.pi / 2) → 0 < r * Real.sin θ := fun hmem ↦ by
      rw [uIoc_of_le hpi2] at hmem; exact mul_pos hrpos (sin_pos_of_mem_Ioc_half_pi hmem)
    have hv : abelBackstepVel lam ut₁ ur₁ r = abelBackstepVel lam ut₂ ur₂ r := by
      simp only [abelBackstepVel_def, abelP0_def]; congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with θ hmem; rw [hc0 _ (hsin_pos hmem), hc1 _ (hsin_pos hmem)]
    have hs : abelBackstepStrain lam ut₁ ur₁ r = abelBackstepStrain lam ut₂ ur₂ r := by
      simp only [abelBackstepStrain_def, abelP1_def]; congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with θ hmem; rw [hc0 _ (hsin_pos hmem), hc1 _ (hsin_pos hmem)]
    simp only [abelBackstepRiemann_def, hv, hs]

/-- Agreement of `abelBackstepPair` on `riemannFromVelStrain` with `abelBackstepRiemann`. -/
theorem abelBackstepPair_riemannFromVelStrain (lam : ℝ) (ut ur : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    abelBackstepPair lam (riemannFromVelStrain ur ut) r = abelBackstepRiemann lam ut ur r := by
  refine abelBackstepRiemann_congr_pos lam hr (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · rw [targetDispFromRiemann_def, riemannFromVelStrain_apply]
    dsimp only; field_simp [(Real.sqrt_pos.mpr hy).ne']; ring
  · rw [targetCompanionFromRiemann_def, riemannFromVelStrain_apply]
    dsimp only; field_simp [(Real.sqrt_pos.mpr hy).ne']; ring

/-- Spatial operator $A(\bar{\xi}, \bar{\eta})(r) = (\bar{\xi}' + \frac{\bar{\eta}}{2 r},\,
-\bar{\eta}' - \frac{\bar{\xi}}{2 r})$ (`\label{eq:sys}`). -/
@[expose] def riemannSpatialOp (Φ : ℝ → ℝ × ℝ) (r : ℝ) : ℝ × ℝ :=
  (deriv (fun y ↦ (Φ y).1) r + (Φ r).2 / (2 * r), -deriv (fun y ↦ (Φ y).2) r - (Φ r).1 / (2 * r))

/-- Definitional unfolding of `riemannSpatialOp`. -/
theorem riemannSpatialOp_def (Φ : ℝ → ℝ × ℝ) (r : ℝ) :
    riemannSpatialOp Φ r = (deriv (fun y ↦ (Φ y).1) r + (Φ r).2 / (2 * r),
      -deriv (fun y ↦ (Φ y).2) r - (Φ r).1 / (2 * r)) := rfl

/-- Radial Bessel eigenfunction $\Psi_s(r) = \frac{\sqrt{r}}{2}(I_0(s r) + I_1(s r),\,
I_1(s r) - I_0(s r))$ (`\label{prop:explicit}`). -/
@[expose] def radialEigenPsi (s r : ℝ) : ℝ × ℝ :=
  (√r / 2 * (Real.besselI 0 (s * r) + Real.besselI 1 (s * r)),
   √r / 2 * (Real.besselI 1 (s * r) - Real.besselI 0 (s * r)))

/-- Definitional unfolding of `radialEigenPsi`. -/
theorem radialEigenPsi_def (s r : ℝ) :
    radialEigenPsi s r = (√r / 2 * (Real.besselI 0 (s * r) + Real.besselI 1 (s * r)),
      √r / 2 * (Real.besselI 1 (s * r) - Real.besselI 0 (s * r))) := rfl

/-- Representation of $\Psi_s$ as the Riemann pair of $(I_0(s\cdot), I_1(s\cdot))$. -/
theorem radialEigenPsi_eq_riemannFromVelStrain (s r : ℝ) : radialEigenPsi s r =
    riemannFromVelStrain (fun y ↦ Real.besselI 1 (s * y)) (fun y ↦ Real.besselI 0 (s * y)) r := by
  simp only [radialEigenPsi_def, riemannFromVelStrain_apply, add_comm]

/-- Eigenfunction equation $A\Psi_s(r) = s\,\Psi_s(r)$ for $r > 0$. -/
theorem riemannSpatialOp_radialEigenPsi (s : ℝ) {r : ℝ} (hr : 0 < r) :
    riemannSpatialOp (radialEigenPsi s) r =
      (s * (radialEigenPsi s r).1, s * (radialEigenPsi s r).2) := by
  have hsq_pos : 0 < √r := Real.sqrt_pos.mpr hr
  have hlin : HasDerivAt (fun y : ℝ ↦ s * y) s r := by simpa using (hasDerivAt_id r).const_mul s
  have hd_sqrt : HasDerivAt (fun y ↦ √y / 2) (1 / (4 * √r)) r := by
    convert (Real.hasDerivAt_sqrt hr.ne').div_const 2 using 1; ring
  have hd_I0 : HasDerivAt (fun y ↦ Real.besselI 0 (s * y)) (s * Real.besselI 1 (s * r)) r := by
    have h0 := HasDerivAt.comp r (Real.hasDerivAt_besselI_int 0 (s * r)) hlin
    have hn : Real.besselI (-1 : ℝ) (s * r) = Real.besselI 1 (s * r) := by
      simpa using Real.besselI_neg_int 1 (s * r)
    norm_num at h0
    exact (by rw [hn]; ring : (Real.besselI (-1) (s * r) + Real.besselI 1 (s * r)) / 2 * s =
      s * Real.besselI 1 (s * r)) ▸ h0
  have hd_I1 : HasDerivAt (fun y ↦ Real.besselI 1 (s * y))
      (s * (Real.besselI 0 (s * r) + Real.besselI 2 (s * r)) / 2) r := by
    have h1 := HasDerivAt.comp r (Real.hasDerivAt_besselI_int 1 (s * r)) hlin
    norm_num at h1
    exact (by ring : (Real.besselI 0 (s * r) + Real.besselI 2 (s * r)) / 2 * s =
      s * (Real.besselI 0 (s * r) + Real.besselI 2 (s * r)) / 2) ▸ h1
  have hrec : s * r * Real.besselI 2 (s * r) =
      s * r * Real.besselI 0 (s * r) - 2 * Real.besselI 1 (s * r) := by
    have h := Real.two_mul_self_mul_besselI 1 (s * r); norm_num at h; linarith
  have h1d := hd_sqrt.mul (hd_I0.add hd_I1)
  have h2d := hd_sqrt.mul (hd_I1.sub hd_I0)
  change HasDerivAt (fun y ↦ (radialEigenPsi s y).1) _ r at h1d
  change HasDerivAt (fun y ↦ (radialEigenPsi s y).2) _ r at h2d
  rw [riemannSpatialOp_def, h1d.deriv, h2d.deriv]; simp only [radialEigenPsi_def]
  set I0 := Real.besselI 0 (s * r); set I1 := Real.besselI 1 (s * r)
  set I2 := Real.besselI 2 (s * r)
  ext <;> apply mul_left_cancel₀ (show 4 * r * √r ≠ 0 by positivity) <;>
    field_simp [hr.ne', hsq_pos.ne'] <;> rw [Real.sq_sqrt hr.le]
  · change r * ((I0 + I1) * 2 ^ 2 + 4 * r * s * (2 * I1 + (I0 + I2))) + 4 * r * (I1 - I0) =
      4 * r * r * s * 2 * (I0 + I1)
    linear_combination 4 * r * hrec
  · change -(r * ((I1 - I0) * 2 ^ 2 + 4 * r * s * (I0 + I2 - 2 * I1))) - 4 * r * (I0 + I1) =
      4 * r * r * s * 2 * (I1 - I0)
    linear_combination -4 * r * hrec

/-- Explicit Abel shift $\mathcal{T}_\lambda^{\mathrm{abel}} \Psi_s(r) = \Psi_{s+\lambda}(r)$
for $r \ge 0$ (`\label{eq:shift}`). -/
theorem abelBackstepPair_radialEigenPsi (lam s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    abelBackstepPair lam (radialEigenPsi s) r = radialEigenPsi (s + lam) r := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  rw [funext (radialEigenPsi_eq_riemannFromVelStrain s),
    abelBackstepPair_riemannFromVelStrain lam _ _ hr]
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp [abelBackstepRiemann_def, radialEigenPsi_def]
  · have hsin_ne : ∀ {θ : ℝ}, θ ∈ uIoc 0 (Real.pi / 2) → r * Real.sin θ ≠ 0 := fun hmem ↦ by
      rw [uIoc_of_le hpi2] at hmem; exact (mul_pos hrpos (sin_pos_of_mem_Ioc_half_pi hmem)).ne'
    have hvel : abelBackstepVel lam (fun y ↦ Real.besselI 0 (s * y))
        (fun y ↦ Real.besselI 1 (s * y)) r = Real.besselI 0 ((s + lam) * r) := by
      rw [← abelP0_cosh (s + lam) r]; simp only [abelBackstepVel_def, abelP0_def]; congr 1
      refine intervalIntegral.integral_congr_ae ?_; filter_upwards with θ hmem
      rw [abelP0Inv_besselI_zero, abelP1Inv_besselI_one s (hsin_ne hmem), add_mul, Real.cosh_add]
      ring
    have hstr : abelBackstepStrain lam (fun y ↦ Real.besselI 0 (s * y))
        (fun y ↦ Real.besselI 1 (s * y)) r = Real.besselI 1 ((s + lam) * r) := by
      rw [← abelP1_sinh (s + lam) r]; simp only [abelBackstepStrain_def, abelP1_def]; congr 1
      refine intervalIntegral.integral_congr_ae ?_; filter_upwards with θ hmem
      rw [abelP0Inv_besselI_zero, abelP1Inv_besselI_one s (hsin_ne hmem), add_mul, Real.sinh_add]
      ring
    simp only [abelBackstepRiemann_def, radialEigenPsi_def, hvel, hstr, add_comm]

private theorem abelBackstepRiemann_congr_on_Ioc (lam : ℝ) {ut₁ ut₂ ur₁ ur₂ : ℝ → ℝ} {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 2) (hut : ∀ z ∈ Ioo (0 : ℝ) 2, ut₁ z = ut₂ z)
    (hur : ∀ z ∈ Ioo (0 : ℝ) 2, ur₁ z = ur₂ z) :
    abelBackstepRiemann lam ut₁ ur₁ r = abelBackstepRiemann lam ut₂ ur₂ r := by
  have hv : abelBackstepVel lam ut₁ ur₁ r = abelBackstepVel lam ut₂ ur₂ r :=
    abelP0_congr_on_Ioc hr fun y hy ↦ by
      rw [abelP0Inv_congr_on_Ioo hy hut, abelP1Inv_congr_on_Ioo hy hur]
  have hs : abelBackstepStrain lam ut₁ ur₁ r = abelBackstepStrain lam ut₂ ur₂ r :=
    abelP1_congr_on_Ioc hr fun y hy ↦ by
      rw [abelP0Inv_congr_on_Ioo hy hut, abelP1Inv_congr_on_Ioo hy hur]
  simp only [abelBackstepRiemann_def, hv, hs]

/-- Semigroup law $\mathcal{T}_\mu^{\mathrm{abel}} \circ \mathcal{T}_\lambda^{\mathrm{abel}}
= \mathcal{T}_{\lambda + \mu}^{\mathrm{abel}}$ on $C^1[0, 2]$ states (`\label{eq:shift}`). -/
theorem abelBackstepPair_comp_on_Icc (mu lam : ℝ) {ut ur : ℝ → ℝ}
    (hut : ContDiffOn ℝ 1 ut (Icc 0 2)) (hur : ContDiffOn ℝ 1 ur (Icc 0 2)) (hur0 : ur 0 = 0)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    abelBackstepPair mu (abelBackstepPair lam (riemannFromVelStrain ur ut)) r =
      abelBackstepPair (lam + mu) (riemannFromVelStrain ur ut) r := by
  let u0 := abelP0Inv (extC1Icc02 ut); let u1 := abelP1Inv (extC1Icc02 ur)
  have hV0 : extC1Icc02 ur 0 = 0 := by rw [extC1Icc02_of_mem ⟨le_rfl, zero_le_two⟩, hur0]
  let f0 : ℝ → ℝ := fun y ↦ Real.cosh (lam * y) * u0 y + Real.sinh (lam * y) * u1 y
  let f1 : ℝ → ℝ := fun y ↦ Real.sinh (lam * y) * u0 y + Real.cosh (lam * y) * u1 y
  have hu0 : Continuous u0 := continuous_abelP0Inv (contDiff_extC1Icc02 hut)
  have hu1 : Continuous u1 := continuous_abelP1Inv_of_eq_zero (contDiff_extC1Icc02 hur) hV0
  have hf0 : Continuous f0 :=
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).mul hu0).add
    ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).mul hu1)
  have hf1 : Continuous f1 :=
    ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).mul hu0).add
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).mul hu1)
  have hext : ∀ γ : ℝ, ∀ y ∈ Icc (0 : ℝ) 2,
      abelBackstepPair γ (riemannFromVelStrain ur ut) y = riemannFromVelStrain
        (abelP1 fun z ↦ Real.sinh (γ * z) * u0 z + Real.cosh (γ * z) * u1 z)
        (abelP0 fun z ↦ Real.cosh (γ * z) * u0 z + Real.sinh (γ * z) * u1 z) y := by
    intro γ y hy; rw [abelBackstepPair_riemannFromVelStrain γ ut ur hy.1]
    rcases eq_or_lt_of_le hy.1 with rfl | hypos
    · simp [abelBackstepRiemann_def, riemannFromVelStrain_apply]
    · rw [abelBackstepRiemann_congr_on_Ioc γ ⟨hypos, hy.2⟩
        (fun z hz ↦ (extC1Icc02_of_mem (f := ut) (Ioo_subset_Icc_self hz)).symm)
        (fun z hz ↦ (extC1Icc02_of_mem (f := ur) (Ioo_subset_Icc_self hz)).symm)]; rfl
  rcases eq_or_lt_of_le hr.1 with rfl | hrpos
  · simp [abelBackstepPair_def, abelBackstepRiemann_def]
  · have hrc : r ∈ Ioc (0 : ℝ) 2 := ⟨hrpos, hr.2⟩
    have hlhs : abelBackstepPair mu (abelBackstepPair lam (riemannFromVelStrain ur ut)) r =
        abelBackstepRiemann mu (abelP0 f0) (abelP1 f1) r := by
      rw [← abelBackstepPair_riemannFromVelStrain mu (abelP0 f0) (abelP1 f1) hr.1,
        abelBackstepPair_def, abelBackstepPair_def]
      exact abelBackstepRiemann_congr_on_Ioc mu hrc
        (fun z hz ↦ by rw [hext lam z (Ioo_subset_Icc_self hz)])
        (fun z hz ↦ by rw [hext lam z (Ioo_subset_Icc_self hz)])
    rw [hlhs, hext (lam + mu) r hr]
    have hv2 : abelBackstepVel mu (abelP0 f0) (abelP1 f1) r = abelP0 (fun y ↦
        Real.cosh ((lam + mu) * y) * u0 y + Real.sinh ((lam + mu) * y) * u1 y) r :=
      abelP0_congr_on_Ioc hrc fun y hy ↦ by
        rw [abelP0Inv_abelP0_of_continuous hf0 y, abelP1Inv_abelP1_of_continuous hf1 hy.1.ne']
        dsimp only [f0, f1]; rw [add_mul, Real.cosh_add, Real.sinh_add]; ring
    have hs2 : abelBackstepStrain mu (abelP0 f0) (abelP1 f1) r = abelP1 (fun y ↦
        Real.sinh ((lam + mu) * y) * u0 y + Real.cosh ((lam + mu) * y) * u1 y) r :=
      abelP1_congr_on_Ioc hrc fun y hy ↦ by
        rw [abelP0Inv_abelP0_of_continuous hf0 y, abelP1Inv_abelP1_of_continuous hf1 hy.1.ne']
        dsimp only [f0, f1]; rw [add_mul, Real.cosh_add, Real.sinh_add]; ring
    simp only [abelBackstepRiemann_def, riemannFromVelStrain_apply, hv2, hs2]

/-- Identity law $\mathcal{T}_0^{\mathrm{abel}} = I$ on $C^1[0, 2]$ states with $u_r(0) = 0$. -/
theorem abelBackstepPair_zero_on_Icc {ut ur : ℝ → ℝ}
    (hut : ContDiffOn ℝ 1 ut (Icc 0 2)) (hur : ContDiffOn ℝ 1 ur (Icc 0 2)) (hur0 : ur 0 = 0)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    abelBackstepPair 0 (riemannFromVelStrain ur ut) r = riemannFromVelStrain ur ut r := by
  rw [abelBackstepPair_riemannFromVelStrain 0 ut ur hr.1]
  rcases eq_or_lt_of_le hr.1 with rfl | hrpos
  · simp [abelBackstepRiemann_def, riemannFromVelStrain_apply]
  · have hv : abelBackstepVel 0 ut ur r = ut r := by
      simpa [abelBackstepVel_def] using abelP0_abelP0Inv_on_Ioc hut ⟨hrpos, hr.2⟩
    have hs : abelBackstepStrain 0 ut ur r = ur r := by
      simpa [abelBackstepStrain_def] using abelP1_abelP1Inv_on_Icc hur hur0 hr
    simp only [abelBackstepRiemann_def, riemannFromVelStrain_apply, hv, hs]

/-- Left inverse $\mathcal{T}_{-\lambda}^{\mathrm{abel}} \circ \mathcal{T}_\lambda^{\mathrm{abel}}
= I$ on $C^1[0, 2]$ states with $u_r(0) = 0$ (`\label{eq:shift}`). -/
theorem abelBackstepPair_neg_left_on_Icc (lam : ℝ) {ut ur : ℝ → ℝ}
    (hut : ContDiffOn ℝ 1 ut (Icc 0 2)) (hur : ContDiffOn ℝ 1 ur (Icc 0 2)) (hur0 : ur 0 = 0)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    abelBackstepPair (-lam) (abelBackstepPair lam (riemannFromVelStrain ur ut)) r =
      riemannFromVelStrain ur ut r := by
  rw [abelBackstepPair_comp_on_Icc (-lam) lam hut hur hur0 hr, add_neg_cancel,
    abelBackstepPair_zero_on_Icc hut hur hur0 hr]

/-- Inverse law $\mathcal{T}_\lambda^{\mathrm{abel}} \circ \mathcal{T}_{-\lambda}^{\mathrm{abel}}
= I$ on $C^1[0, 2]$ states with $u_r(0) = 0$ (`\label{eq:shift}`). -/
theorem abelBackstepPair_neg_right_on_Icc (lam : ℝ) {ut ur : ℝ → ℝ}
    (hut : ContDiffOn ℝ 1 ut (Icc 0 2)) (hur : ContDiffOn ℝ 1 ur (Icc 0 2)) (hur0 : ur 0 = 0)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    abelBackstepPair lam (abelBackstepPair (-lam) (riemannFromVelStrain ur ut)) r =
      riemannFromVelStrain ur ut r := by
  rw [abelBackstepPair_comp_on_Icc lam (-lam) hut hur hur0 hr, neg_add_cancel,
    abelBackstepPair_zero_on_Icc hut hur hur0 hr]

/-- Continuous map $r \mapsto \cosh(s r)$ on $[0, 2]$. -/
@[expose] def coshContinuousMap (s : ℝ) : C(Icc (0 : ℝ) 2, ℝ) :=
  ⟨fun r ↦ Real.cosh (s * r.1),
    Real.continuous_cosh.comp (continuous_const.mul continuous_subtype_val)⟩

/-- Continuous map $r \mapsto \sinh(s r)$ on $[0, 2]$. -/
@[expose] def sinhContinuousMap (s : ℝ) : C(Icc (0 : ℝ) 2, ℝ) :=
  ⟨fun r ↦ Real.sinh (s * r.1),
    Real.continuous_sinh.comp (continuous_const.mul continuous_subtype_val)⟩

/-- Linear span of $\{\cosh(s\cdot) \mid s \in \mathbb{R}\}$ in $C([0, 2], \mathbb{R})$. -/
@[expose] def coshSpanIcc02 : Submodule ℝ C(Icc (0 : ℝ) 2, ℝ) :=
  Submodule.span ℝ (Set.range coshContinuousMap)

/-- Linear span of $\{\sinh(s\cdot) \mid s \in \mathbb{R}\}$ in $C([0, 2], \mathbb{R})$. -/
@[expose] def sinhSpanIcc02 : Submodule ℝ C(Icc (0 : ℝ) 2, ℝ) :=
  Submodule.span ℝ (Set.range sinhContinuousMap)

/-- Subalgebra structure on `coshSpanIcc02` via
$\cosh(a r)\cosh(b r) = \frac{1}{2}(\cosh((a + b) r) + \cosh((a - b) r))$. -/
@[expose] def coshSubalgebraIcc02 : Subalgebra ℝ C(Icc (0 : ℝ) 2, ℝ) :=
  coshSpanIcc02.toSubalgebra
    (by
      rw [show (1 : C(Icc (0 : ℝ) 2, ℝ)) = coshContinuousMap 0 by ext r; simp [coshContinuousMap]]
      exact Submodule.subset_span ⟨0, rfl⟩)
    (fun {f g} hf hg ↦ by
      refine Submodule.span_induction (p := fun f _ ↦ f * g ∈ coshSpanIcc02) ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [add_mul]; exact add_mem hu hv)
        (fun c u _ hu ↦ by rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ c hu) hf
      rintro _ ⟨a, rfl⟩
      refine Submodule.span_induction (p := fun g _ ↦ coshContinuousMap a * g ∈ coshSpanIcc02) ?_
        (by simp) (fun u v _ _ hu hv ↦ by rw [mul_add]; exact add_mem hu hv)
        (fun c u _ hu ↦ by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c hu) hg
      rintro _ ⟨b, rfl⟩
      rw [show coshContinuousMap a * coshContinuousMap b =
          (1 / 2 : ℝ) • (coshContinuousMap (a + b) + coshContinuousMap (a - b)) by
        ext r; simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply,
          ContinuousMap.add_apply, coshContinuousMap, ContinuousMap.coe_mk, smul_eq_mul]
        rw [add_mul, sub_mul, Real.cosh_add, Real.cosh_sub]; ring]
      exact Submodule.smul_mem _ _ (add_mem (Submodule.subset_span ⟨a + b, rfl⟩)
        (Submodule.subset_span ⟨a - b, rfl⟩)))

/-- Uniform Stone–Weierstrass density of $\mathrm{span}\{\cosh(s\cdot)\}$ in
$C([0, 2], \mathbb{R})$. -/
theorem dense_coshSpanIcc02 : Dense (coshSpanIcc02 : Set C(Icc (0 : ℝ) 2, ℝ)) := by
  have hsep : coshSubalgebraIcc02.SeparatesPoints := fun x y hxy ↦ by
    refine ⟨coshContinuousMap 1, ⟨coshContinuousMap 1, Submodule.subset_span ⟨1, rfl⟩, rfl⟩, ?_⟩
    simp only [coshContinuousMap, ContinuousMap.coe_mk, one_mul]; intro heq; apply hxy; ext
    have hmono : ∀ a b : ℝ, 0 ≤ a → a < b → Real.cosh a < Real.cosh b := fun a b ha hab ↦ by
      obtain ⟨c, hca, hcb⟩ := exists_deriv_eq_slope Real.cosh hab
        Real.continuous_cosh.continuousOn Real.differentiable_cosh.differentiableOn
      rw [Real.deriv_cosh, eq_div_iff (sub_pos.mpr hab).ne'] at hcb
      linarith [mul_pos (Real.sinh_pos_iff.mpr (lt_of_le_of_lt ha hca.1)) (sub_pos.mpr hab)]
    rcases lt_trichotomy x.1 y.1 with hlt | h0 | hgt
    · exact absurd heq (hmono x.1 y.1 x.2.1 hlt).ne
    · exact h0
    · exact absurd heq.symm (hmono y.1 x.1 y.2.1 hgt).ne
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    coshSubalgebraIcc02 hsep
  intro f
  have hf : f ∈ (coshSubalgebraIcc02.topologicalClosure : Set C(Icc (0 : ℝ) 2, ℝ)) := by
    rw [htop]; trivial
  rwa [Subalgebra.topologicalClosure_coe] at hf

private theorem sinh_one_mul_mem_sinhSpan {p : C(Icc (0 : ℝ) 2, ℝ)} (hp : p ∈ coshSpanIcc02) :
    sinhContinuousMap 1 * p ∈ sinhSpanIcc02 := by
  refine Submodule.span_induction (p := fun p _ ↦ sinhContinuousMap 1 * p ∈ sinhSpanIcc02) ?_
    (by simp) (fun u v _ _ hu hv ↦ by rw [mul_add]; exact add_mem hu hv)
    (fun c u _ hu ↦ by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c hu) hp
  rintro _ ⟨s, rfl⟩
  rw [show sinhContinuousMap 1 * coshContinuousMap s =
      (1 / 2 : ℝ) • (sinhContinuousMap (1 + s) + sinhContinuousMap (1 - s)) by
    ext r; simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.add_apply,
      sinhContinuousMap, coshContinuousMap, ContinuousMap.coe_mk, smul_eq_mul]
    rw [add_mul, sub_mul, one_mul, Real.sinh_add, Real.sinh_sub]; ring]
  exact Submodule.smul_mem _ _ (add_mem (Submodule.subset_span ⟨1 + s, rfl⟩)
    (Submodule.subset_span ⟨1 - s, rfl⟩))

/-- Uniform approximation in $\{g \in C([0, 2], \mathbb{R}) \mid g(0) = 0\}$ by elements of
`sinhSpanIcc02`. -/
theorem closure_sinhSpanIcc02 : closure (sinhSpanIcc02 : Set C(Icc (0 : ℝ) 2, ℝ)) =
    {g : C(Icc (0 : ℝ) 2, ℝ) | g ⟨0, ⟨le_rfl, zero_le_two⟩⟩ = 0} := by
  let z0 : Icc (0 : ℝ) 2 := ⟨0, ⟨le_rfl, zero_le_two⟩⟩
  have hsub : (sinhSpanIcc02 : Set C(Icc (0 : ℝ) 2, ℝ)) ⊆ {g | g z0 = 0} := fun g hg ↦ by
    refine Submodule.span_induction (p := fun g _ ↦ g z0 = 0) ?_ rfl
      (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hg
    rintro _ ⟨s, rfl⟩; simp [sinhContinuousMap, z0]
  have heval : Continuous (fun g : C(Icc (0 : ℝ) 2, ℝ) ↦ g z0) :=
    (LipschitzWith.mk_one fun g₁ g₂ ↦ ContinuousMap.dist_apply_le_dist z0).continuous
  refine Subset.antisymm (closure_minimal hsub (isClosed_eq heval continuous_const)) fun g hg ↦ ?_
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨δ₀, hδ₀, hdist_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / 2) (half_pos hε)
  let δ := min (δ₀ / 2) 1; have hδ : 0 < δ := lt_min (half_pos hδ₀) zero_lt_one
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
  let ρ : Icc (0 : ℝ) 2 → Icc (0 : ℝ) 2 := fun r ↦
    ⟨max (r.1 - δ) 0, ⟨le_max_right _ _, max_le (by linarith [r.2.2, hδ]) zero_le_two⟩⟩
  have hρ_cont : Continuous ρ :=
    Continuous.subtype_mk ((continuous_subtype_val.sub continuous_const).max continuous_const) _
  let g_cut : C(Icc (0 : ℝ) 2, ℝ) := ⟨fun r ↦ g (ρ r), g.continuous.comp hρ_cont⟩
  have hg_cut_dist : dist g g_cut < ε / 2 := by
    rw [ContinuousMap.dist_lt_iff (half_pos hε)]; intro r; refine hdist_uc ?_
    rw [Subtype.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (max_le (by linarith) r.2.1))]
    exact lt_of_le_of_lt (by
      rcases le_total (r.1 - δ) 0 with h | h <;>
        [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith) hδ_lt
  let qf : Icc (0 : ℝ) 2 → ℝ := fun r ↦ if r.1 = 0 then 0 else g_cut r / Real.sinh r.1
  have hqf_cont : Continuous qf := by
    rw [continuous_iff_continuousAt]; intro r
    rcases eq_or_lt_of_le r.2.1 with h0 | hpos
    · refine (continuousAt_const (y := (0 : ℝ))).congr (EventuallyEq.symm ?_)
      filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds
        (show r.1 < δ by linarith [h0, hδ])] with y (hy : y.1 < δ)
      dsimp only [qf]; split_ifs with hy0
      · rfl
      · have hρ0 : ρ y = z0 := by ext; exact max_eq_right (by linarith)
        change g (ρ y) / Real.sinh y.1 = 0; rw [hρ0, show g z0 = 0 from hg, zero_div]
    · refine ((g_cut.continuous.continuousAt).div
        (Real.continuous_sinh.comp continuous_subtype_val).continuousAt
        (Real.sinh_pos_iff.mpr hpos).ne').congr ?_
      filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds hpos]
        with y (hy : 0 < y.1)
      change g_cut y / Real.sinh y.1 = qf y
      dsimp only [qf]; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hy.ne']
  let q : C(Icc (0 : ℝ) 2, ℝ) := ⟨qf, hqf_cont⟩
  have hmul_q : sinhContinuousMap 1 * q = g_cut := by
    ext r; dsimp only [ContinuousMap.mul_apply, sinhContinuousMap, q, qf, ContinuousMap.coe_mk]
    rw [one_mul]; split_ifs with hr0
    · have hρ0 : ρ r = z0 := by ext; exact max_eq_right (by linarith [hr0, hδ])
      change Real.sinh r.1 * 0 = g (ρ r); rw [mul_zero, hρ0, show g z0 = 0 from hg]
    · exact mul_div_cancel₀ _ (Real.sinh_ne_zero.mpr hr0)
  let M : ℝ := ‖sinhContinuousMap 1‖ + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  obtain ⟨p, hp_mem, hp_dist⟩ := Metric.mem_closure_iff.mp (dense_coshSpanIcc02 q)
    (ε / (2 * M)) (div_pos hε (mul_pos zero_lt_two hM))
  refine ⟨sinhContinuousMap 1 * p, sinh_one_mul_mem_sinhSpan hp_mem, ?_⟩
  have hpq : ‖p - q‖ < ε / (2 * M) := by rw [← dist_eq_norm, dist_comm]; exact hp_dist
  have hp_dist2 : dist g_cut (sinhContinuousMap 1 * p) < ε / 2 := by
    rw [dist_comm, ← hmul_q, dist_eq_norm, ← mul_sub]
    have h1 : ‖sinhContinuousMap 1 * (p - q)‖ ≤ M * ‖p - q‖ :=
      (norm_mul_le _ _).trans (by dsimp [M]; nlinarith [norm_nonneg (p - q)])
    have h3 : M * (ε / (2 * M)) = ε / 2 := by field_simp [hM.ne']
    linarith [mul_lt_mul_of_pos_left hpq hM]
  exact (dist_triangle g g_cut (sinhContinuousMap 1 * p)).trans_lt
    (by linarith [hg_cut_dist, hp_dist2])

end Papers.arxiv_2609_14947
