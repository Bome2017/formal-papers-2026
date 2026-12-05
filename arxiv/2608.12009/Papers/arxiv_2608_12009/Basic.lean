/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhan Jin, Shengze Xu, Binghui Xie,
   Kaiwen Zhou, Fan Jia, James Cheng, Tieyong Zeng, "Adaptive Bregman Proximal Stochastic
   Gradient with a Stabilized Barzilai--Borwein Step Size", arXiv:2608.12009,
   https://arxiv.org/abs/2608.12009. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.Optimization.FirstOrder.RelativeSmoothness

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Strong
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Bregman Geometry, Smooth Adaptability, Proximal Inequalities, and Optimality Gaps

Foundational normed-space definitions and lemmas for *Adaptive Bregman Proximal Stochastic Gradient
with a Stabilized Barzilai--Borwein Step Size* (`arXiv:2608.12009`), built on canonical shared
carriers (`bregmanDivergence`, `Optimization.IsRelativelySmoothOn`,
`Optimization.IsRelativelyWeaklyConvexOn`, `TauCeti.subdifferential`, `TauCeti.strongDualPairing`,
`TauCeti.IsStronglyConvexWrt`, `TauCeti.IsProper`).

## Main declarations

- Normed-space duality & Young's inequality: `strongDual_norm_eq_sSup`,
  `strongDual_apply_le_half_div_add_half_mul`, `strongDual_apply_le_half_mul_add_half_div`.
- Distance-generating functions & smooth adaptability: `IsDGFOn`, `IsDGF`,
  `IsDGFOn.bregmanDivergence_ge_half_norm_sq`, `IsDGFOn.bregmanDivergence_nonneg`,
  `IsSmoothAdaptableOn`, `IsSmoothAdaptableOn.isRelativelySmoothOn_subset`.
- Composite finite-sum objective & Bregman proximal step: `finiteSumObj`, `finiteSumGrad`,
  `hasFDerivAt_finiteSumObj`, `fderiv_finiteSumObj`, `compositeObj`, `compositeObjReal`,
  `compositeBregmanProxObj`, `IsBregmanProxMin`, `bregmanProx`,
  `unique_isBregmanProxMin_of_isStronglyConvexWrt`, `bregmanProx_eq_of_isBregmanProxMin`,
  `mem_subdifferential_of_isBregmanProxMin`, `three_point_prox_ineq_real`,
  `three_point_prox_ineq_ereal`.
- First-order optimality & linearization gaps: `neg_fderiv_mem_subdifferential_of_isMin`,
  `componentLinGap`, `avgLinGap`, `regLinGap`, `avgLinGap_eq_avg_componentLinGap`,
  `componentLinGap_nonneg`, `avgLinGap_nonneg`, `regLinGap_nonneg`,
  `compositeObjReal_sub_eq_add_linGap`.

## Source correspondence

- `sections/01_introduction.tex` (`\eqref{Problem}`, `\eqref{BPSG_update}`): finite-sum composite
  objective and Bregman proximal update.
- `sections/03_theory.tex` (, lines 7–40): normed-space dual norm, 1-strongly
  convex $C^1$ DGF, Bregman divergence, Bregman proximal map, and Definition (Smooth adaptability).
- `sections/03_theory.tex` (lines 97–108): first-order optimality condition and linearization gaps
  $\Delta_i(x)$, $H(x)$, $\Delta(x)$.
- `sections/10_appendix.tex` (, lines 5–33): Three-point proximal
  inequality and its subdifferential optimality proof.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2608_12009

/-! ### Normed-space dual norm and Young's inequality -/

section NormedDual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Dual norm supremum representation** (`sections/03_theory.tex:9`): on any real normed vector
space `E`, the operator norm of `y : StrongDual ℝ E` equals
`sSup ((fun x : E ↦ y x) '' Metric.closedBall 0 1)`. In finite dimension, `Metric.closedBall 0 1`
is compact and attains this supremum. -/
theorem strongDual_norm_eq_sSup (y : StrongDual ℝ E) :
    ‖y‖ = sSup ((fun x : E ↦ y x) '' Metric.closedBall (0 : E) 1) := by
  have hbdd : BddAbove ((fun x : E ↦ y x) '' Metric.closedBall (0 : E) 1) := by
    refine ⟨‖y‖, ?_⟩
    rintro r ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact (le_abs_self _).trans ((y.le_opNorm z).trans (mul_le_of_le_one_right (norm_nonneg _) hz))
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound y
      (le_csSup hbdd ⟨0, by simp, by simp⟩) fun x ↦ ?_
    · by_cases hx : ‖x‖ = 0
      · have hx0 : x = 0 := norm_eq_zero.mp hx
        simp only [hx0, map_zero, norm_zero, mul_zero, le_refl]
      · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
        set u : E := (‖x‖⁻¹) • x
        have hu_mem : u ∈ Metric.closedBall (0 : E) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
            (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx]
        have hneg_mem : -u ∈ Metric.closedBall (0 : E) 1 := by simpa using hu_mem
        have hyu : |y u| ≤ sSup ((fun z : E ↦ y z) '' Metric.closedBall (0 : E) 1) := by
          rcases le_or_gt 0 (y u) with hy0 | hy0
          · rw [abs_of_nonneg hy0]
            exact le_csSup hbdd ⟨u, hu_mem, rfl⟩
          · rw [abs_of_neg hy0, ← map_neg]
            exact le_csSup hbdd ⟨-u, hneg_mem, rfl⟩
        have hxu : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hx]
        have hyx : ‖y x‖ = ‖x‖ * |y u| := by
          rw [Real.norm_eq_abs (y x)]
          conv_lhs => rw [hxu]
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hx_pos.le]
        rw [hyx, mul_comm]
        exact mul_le_mul_of_nonneg_right hyu hx_pos.le
  · refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
    rintro r ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact (le_abs_self _).trans ((y.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx))

/-- **Dual-norm Young inequality** (`sections/10_appendix.tex:228`): for any `y : StrongDual ℝ E`,
`x : E`, and `0 < β`, `y x ≤ (2 * β)⁻¹ * ‖y‖ ^ 2 + (β / 2) * ‖x‖ ^ 2`. -/
theorem strongDual_apply_le_half_div_add_half_mul (y : StrongDual ℝ E) (x : E) {β : ℝ}
    (hβ : 0 < β) :
    y x ≤ (2 * β)⁻¹ * ‖y‖ ^ 2 + (β / 2) * ‖x‖ ^ 2 := by
  have hyx : y x ≤ ‖y‖ * ‖x‖ := (le_abs_self _).trans (y.le_opNorm x)
  have hsq : 0 ≤ (‖y‖ - β * ‖x‖) ^ 2 / (2 * β) := by positivity
  have hid : (2 * β)⁻¹ * ‖y‖ ^ 2 + (β / 2) * ‖x‖ ^ 2 - ‖y‖ * ‖x‖ =
      (‖y‖ - β * ‖x‖) ^ 2 / (2 * β) := by
    field_simp [hβ.ne']
    ring
  linarith

/-- Symmetric **dual-norm Young inequality** (`sections/10_appendix.tex:368`): for `0 < η`,
`y x ≤ (η / 2) * ‖y‖ ^ 2 + (2 * η)⁻¹ * ‖x‖ ^ 2`. -/
theorem strongDual_apply_le_half_mul_add_half_div (y : StrongDual ℝ E) (x : E) {η : ℝ}
    (hη : 0 < η) :
    y x ≤ (η / 2) * ‖y‖ ^ 2 + (2 * η)⁻¹ * ‖x‖ ^ 2 := by
  have h := strongDual_apply_le_half_div_add_half_mul y x (inv_pos.mpr hη)
  calc y x ≤ (2 * η⁻¹)⁻¹ * ‖y‖ ^ 2 + (η⁻¹ / 2) * ‖x‖ ^ 2 := h
    _ = (η / 2) * ‖y‖ ^ 2 + (2 * η)⁻¹ * ‖x‖ ^ 2 := by
      field_simp [hη.ne']

end NormedDual

/-! ### Distance-generating functions and smooth adaptability -/

section DGFAndSmoothAdaptable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A domain-restricted **distance-generating function (DGF)** `ψ : E → ℝ` relative to a convex
carrier domain `Ωsc` and a convex differentiability core `Ωdiff ⊆ Ωsc`: `ψ` is Fréchet
differentiable with continuous `fderiv ℝ ψ` on `Ωdiff`, and `1`-strongly convex with respect to
the norm `‖·‖` on `Ωsc`. The dual-domain formulation encompasses both global `C¹` DGFs
(`Ωsc = Ωdiff = Set.univ`, Assumption 1) and the simplex negative-entropy kernel
(`Ωsc = Δ`, `Ωdiff = Δ⁺`). -/
def IsDGFOn (Ωsc Ωdiff : Set E) (ψ : E → ℝ) : Prop :=
  Convex ℝ Ωsc ∧ Convex ℝ Ωdiff ∧ Ωdiff ⊆ Ωsc ∧
    (∀ y ∈ Ωdiff, DifferentiableAt ℝ ψ y) ∧
    ContinuousOn (fderiv ℝ ψ) Ωdiff ∧
    TauCeti.IsStronglyConvexWrt Ωsc norm 1 ψ

/-- Characterization of `IsDGFOn`. -/
@[simp]
theorem isDGFOn_iff {Ωsc Ωdiff : Set E} {ψ : E → ℝ} :
    IsDGFOn Ωsc Ωdiff ψ ↔
      Convex ℝ Ωsc ∧ Convex ℝ Ωdiff ∧ Ωdiff ⊆ Ωsc ∧
        (∀ y ∈ Ωdiff, DifferentiableAt ℝ ψ y) ∧
        ContinuousOn (fderiv ℝ ψ) Ωdiff ∧
        TauCeti.IsStronglyConvexWrt Ωsc norm 1 ψ :=
  (Iff.rfl)

/-- A global **distance-generating function (DGF)** (`sections/03_theory.tex:16-19`):
`ψ : E → ℝ` is `C¹` on `E` and `1`-strongly convex with respect to `‖·‖`. -/
def IsDGF (ψ : E → ℝ) : Prop :=
  ContDiff ℝ 1 ψ ∧ StrongConvexOn Set.univ 1 ψ

/-- Characterization of `IsDGF`. -/
@[simp]
theorem isDGF_iff {ψ : E → ℝ} :
    IsDGF ψ ↔ ContDiff ℝ 1 ψ ∧ StrongConvexOn Set.univ 1 ψ :=
  (Iff.rfl)

/-- Every global `IsDGF` satisfies `IsDGFOn Set.univ Set.univ`. -/
theorem IsDGF.isDGFOn {ψ : E → ℝ} (hψ : IsDGF ψ) : IsDGFOn Set.univ Set.univ ψ := by
  rw [isDGF_iff] at hψ
  rw [isDGFOn_iff]
  refine ⟨convex_univ, convex_univ, Subset.rfl, ?_, ?_, ?_⟩
  · exact fun y _ ↦ hψ.1.differentiable one_ne_zero y
  · exact (hψ.1.continuous_fderiv one_ne_zero).continuousOn
  · exact TauCeti.isStronglyConvexWrt_norm_iff.mpr hψ.2

/-- Quadratic lower bound on the Bregman divergence of a DGF (`sections/03_theory.tex:24`):
`(1 / 2) * ‖x - y‖ ^ 2 ≤ bregmanDivergence ψ x y` for `x ∈ Ωsc` and `y ∈ Ωdiff`. -/
theorem IsDGFOn.bregmanDivergence_ge_half_norm_sq {Ωsc Ωdiff : Set E} {ψ : E → ℝ}
    (hψ : IsDGFOn Ωsc Ωdiff ψ) {x y : E} (hx : x ∈ Ωsc) (hy : y ∈ Ωdiff) :
    (1 / 2 : ℝ) * ‖x - y‖ ^ 2 ≤ bregmanDivergence ψ x y := by
  rw [isDGFOn_iff] at hψ
  exact hψ.2.2.2.2.2.bregmanDivergence_ge (fun _ ↦ norm_neg _) hx (hψ.2.2.1 hy)
    (hψ.2.2.2.1 y hy)

/-- Nonnegativity of `bregmanDivergence ψ x y` for `x ∈ Ωsc` and `y ∈ Ωdiff`. -/
theorem IsDGFOn.bregmanDivergence_nonneg {Ωsc Ωdiff : Set E} {ψ : E → ℝ}
    (hψ : IsDGFOn Ωsc Ωdiff ψ) {x y : E} (hx : x ∈ Ωsc) (hy : y ∈ Ωdiff) :
    0 ≤ bregmanDivergence ψ x y :=
  le_trans (by positivity) (hψ.bregmanDivergence_ge_half_norm_sq hx hy)

/-- Quadratic lower bound `bregmanDivergence ψ x y ≥ (1 / 2) * ‖x - y‖ ^ 2` for a global DGF. -/
theorem IsDGF.bregmanDivergence_ge_half_norm_sq {ψ : E → ℝ} (hψ : IsDGF ψ) (x y : E) :
    (1 / 2 : ℝ) * ‖x - y‖ ^ 2 ≤ bregmanDivergence ψ x y :=
  hψ.isDGFOn.bregmanDivergence_ge_half_norm_sq (mem_univ x) (mem_univ y)

/-- Nonnegativity of `bregmanDivergence ψ x y` for a global DGF. -/
theorem IsDGF.bregmanDivergence_nonneg {ψ : E → ℝ} (hψ : IsDGF ψ) (x y : E) :
    0 ≤ bregmanDivergence ψ x y :=
  hψ.isDGFOn.bregmanDivergence_nonneg (mem_univ x) (mem_univ y)

/-- **Smooth adaptability** (`sections/03_theory.tex:32-39`): on a nonempty open convex set `X`,
`f : E → ℝ` is `(Lbar, Lubar)`-smooth adaptable with respect to `ψ` if `0 < Lbar`, `0 ≤ Lubar`,
`f` is `C¹` on `X`, `Optimization.IsRelativelySmoothOn X Lbar ψ f`, and
`Optimization.IsRelativelyWeaklyConvexOn X Lubar ψ f`. -/
def IsSmoothAdaptableOn (X : Set E) (Lbar Lubar : ℝ) (ψ f : E → ℝ) : Prop :=
  0 < Lbar ∧ 0 ≤ Lubar ∧ X.Nonempty ∧ Convex ℝ X ∧ IsOpen X ∧
    (∀ x ∈ X, DifferentiableAt ℝ f x) ∧
    ContinuousOn (fderiv ℝ f) X ∧
    Optimization.IsRelativelySmoothOn X Lbar ψ f ∧
    Optimization.IsRelativelyWeaklyConvexOn X Lubar ψ f

/-- Characterization of `IsSmoothAdaptableOn`. -/
@[simp]
theorem isSmoothAdaptableOn_iff {X : Set E} {Lbar Lubar : ℝ} {ψ f : E → ℝ} :
    IsSmoothAdaptableOn X Lbar Lubar ψ f ↔
      0 < Lbar ∧ 0 ≤ Lubar ∧ X.Nonempty ∧ Convex ℝ X ∧ IsOpen X ∧
        (∀ x ∈ X, DifferentiableAt ℝ f x) ∧
        ContinuousOn (fderiv ℝ f) X ∧
        Optimization.IsRelativelySmoothOn X Lbar ψ f ∧
        Optimization.IsRelativelyWeaklyConvexOn X Lubar ψ f :=
  (Iff.rfl)

/-- Smooth adaptability on `X` implies upper relative smoothness on any subset `D ⊆ X`. -/
theorem IsSmoothAdaptableOn.isRelativelySmoothOn_subset {X D : Set E} {Lbar Lubar : ℝ}
    {ψ f : E → ℝ} (hsa : IsSmoothAdaptableOn X Lbar Lubar ψ f) (hDX : D ⊆ X) :
    Optimization.IsRelativelySmoothOn D Lbar ψ f := by
  rw [isSmoothAdaptableOn_iff] at hsa
  exact fun x hx y hy ↦ hsa.2.2.2.2.2.2.2.1 x (hDX hx) y (hDX hy)

end DGFAndSmoothAdaptable

/-! ### Finite-sum composite objective and Bregman proximal mapping -/

section CompositeBasic

variable {E : Type*}

/-- Finite-sum empirical objective `f(x) = (1 / n) * ∑ i, f_i(x)` (`\eqref{Problem}`). -/
def finiteSumObj {n : ℕ} (f : Fin n → E → ℝ) (x : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i x

/-- Definitional formula for `finiteSumObj`. -/
theorem finiteSumObj_def {n : ℕ} (f : Fin n → E → ℝ) (x : E) :
    finiteSumObj f x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x :=
  (rfl)

/-- Extended-real composite objective `F(x) = (f x : EReal) + h x` (`\eqref{Problem}`). -/
def compositeObj (f : E → ℝ) (h : E → EReal) (x : E) : EReal :=
  (f x : EReal) + h x

/-- Definitional formula for `compositeObj`. -/
theorem compositeObj_def (f : E → ℝ) (h : E → EReal) (x : E) :
    compositeObj f h x = (f x : EReal) + h x :=
  (rfl)

/-- Real representative `F(x) = f x + (h x).toReal` of `compositeObj f h` on `dom h`. -/
def compositeObjReal (f : E → ℝ) (h : E → EReal) (x : E) : ℝ :=
  f x + (h x).toReal

/-- Definitional formula for `compositeObjReal`. -/
theorem compositeObjReal_def (f : E → ℝ) (h : E → EReal) (x : E) :
    compositeObjReal f h x = f x + (h x).toReal :=
  (rfl)

/-- Agreement `(compositeObjReal f h x : EReal) = compositeObj f h x` when `h x` is finite. -/
theorem coe_compositeObjReal {f : E → ℝ} {h : E → EReal} {x : E} (htop : h x ≠ ⊤)
    (hbot : h x ≠ ⊥) :
    (compositeObjReal f h x : EReal) = compositeObj f h x := by
  rw [compositeObjReal_def, compositeObj_def, EReal.coe_add, EReal.coe_toReal htop hbot]

end CompositeBasic

section CompositeAndProx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Average Fréchet derivative `(1 / n) • ∑ i, fderiv ℝ (f i) x` of `finiteSumObj f`. -/
def finiteSumGrad {n : ℕ} (f : Fin n → E → ℝ) (x : E) : StrongDual ℝ E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, fderiv ℝ (f i) x

/-- Definitional unfolding of `finiteSumGrad`. -/
theorem finiteSumGrad_def {n : ℕ} (f : Fin n → E → ℝ) (x : E) :
    finiteSumGrad f x = (n : ℝ)⁻¹ • ∑ i : Fin n, fderiv ℝ (f i) x :=
  (rfl)

@[simp]
theorem finiteSumGrad_apply {n : ℕ} (f : Fin n → E → ℝ) (x v : E) :
    finiteSumGrad f x v = (n : ℝ)⁻¹ * ∑ i : Fin n, fderiv ℝ (f i) x v := by
  simp [finiteSumGrad_def]

/-- Fréchet derivative of `finiteSumObj f` when every component `f i` is differentiable at `x`. -/
theorem hasFDerivAt_finiteSumObj {n : ℕ} {f : Fin n → E → ℝ} {x : E}
    (hf : ∀ i : Fin n, DifferentiableAt ℝ (f i) x) :
    HasFDerivAt (finiteSumObj f) (finiteSumGrad f x) x := by
  have hsum : HasFDerivAt (fun u : E ↦ ∑ i : Fin n, f i u)
      (∑ i : Fin n, fderiv ℝ (f i) x) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hf i).hasFDerivAt
  refine ((hsum.const_smul (n : ℝ)⁻¹).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ by simp [finiteSumObj_def])).congr_fderiv ?_
  ext v
  simp [finiteSumGrad_apply]

/-- `fderiv ℝ (finiteSumObj f) x` equals `finiteSumGrad f x` when all components are
differentiable at `x`. -/
theorem fderiv_finiteSumObj {n : ℕ} {f : Fin n → E → ℝ} {x : E}
    (hf : ∀ i : Fin n, DifferentiableAt ℝ (f i) x) :
    fderiv ℝ (finiteSumObj f) x = finiteSumGrad f x :=
  (hasFDerivAt_finiteSumObj hf).fderiv

/-- Convexity of `compositeObjReal f h` on any convex subset `D ⊆ {x | h x ≠ ⊤}` when `f` is
convex on `D` and `h` is proper with convex epigraph. -/
theorem convexOn_compositeObjReal {D : Set E} {f : E → ℝ} {h : E → EReal}
    (hf : ConvexOn ℝ D f) (hepi : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hbot : ∀ x, h x ≠ ⊥) (hdom : D ⊆ {x | h x ≠ ⊤}) :
    ConvexOn ℝ D (compositeObjReal f h) := by
  have hh : ConvexOn ℝ D (fun x ↦ (h x).toReal) :=
    (TauCeti.convexOn_toReal hepi hbot).subset hdom hf.1
  have hfun : compositeObjReal f h = fun x ↦ f x + (h x).toReal :=
    funext (compositeObjReal_def f h)
  rw [hfun]
  exact hf.add hh

/-- Bregman proximal subproblem objective (`sections/03_theory.tex:28`):
`u ↦ h u + g u + η⁻¹ * D_ψ(u, xk)`. -/
def compositeBregmanProxObj (ψ : E → ℝ) (h : E → EReal) (g : StrongDual ℝ E) (η : ℝ)
    (xk u : E) : EReal :=
  h u + (g u : EReal) + ((η⁻¹ * bregmanDivergence ψ u xk : ℝ) : EReal)

/-- Definitional unfolding of `compositeBregmanProxObj`. -/
theorem compositeBregmanProxObj_def (ψ : E → ℝ) (h : E → EReal) (g : StrongDual ℝ E) (η : ℝ)
    (xk u : E) :
    compositeBregmanProxObj ψ h g η xk u =
      h u + (g u : EReal) + ((η⁻¹ * bregmanDivergence ψ u xk : ℝ) : EReal) :=
  (rfl)

/-- Predicate asserting that `xPlus` is a global minimizer of
`compositeBregmanProxObj ψ h g η xk`. -/
def IsBregmanProxMin (ψ : E → ℝ) (h : E → EReal) (g : StrongDual ℝ E) (η : ℝ)
    (xk xPlus : E) : Prop :=
  IsMinOn (compositeBregmanProxObj ψ h g η xk) Set.univ xPlus

/-- Characterization of `IsBregmanProxMin`. -/
@[simp]
theorem isBregmanProxMin_iff {ψ : E → ℝ} {h : E → EReal} {g : StrongDual ℝ E} {η : ℝ}
    {xk xPlus : E} :
    IsBregmanProxMin ψ h g η xk xPlus ↔
      ∀ u : E, compositeBregmanProxObj ψ h g η xk xPlus ≤ compositeBregmanProxObj ψ h g η xk u :=
  isMinOn_univ_iff

/-- The **Bregman proximal operator** (`sections/03_theory.tex:25-30`): returns a global minimizer
of `compositeBregmanProxObj ψ h g η xk` when one exists, and defaults to `xk` otherwise. -/
def bregmanProx (ψ : E → ℝ) (h : E → EReal) (g : StrongDual ℝ E) (η : ℝ) (xk : E) : E :=
  @dite E (∃ xPlus, IsBregmanProxMin ψ h g η xk xPlus) (Classical.propDecidable _)
    Classical.choose (fun _ ↦ xk)

/-- Definitional unfolding of `bregmanProx`. -/
theorem bregmanProx_def (ψ : E → ℝ) (h : E → EReal) (g : StrongDual ℝ E) (η : ℝ) (xk : E) :
    bregmanProx ψ h g η xk =
      @dite E (∃ xPlus, IsBregmanProxMin ψ h g η xk xPlus) (Classical.propDecidable _)
        Classical.choose (fun _ ↦ xk) :=
  (rfl)

/-- If a Bregman proximal minimizer exists, `bregmanProx` is a minimizer. -/
theorem isBregmanProxMin_bregmanProx {ψ : E → ℝ} {h : E → EReal} {g : StrongDual ℝ E}
    {η : ℝ} {xk : E} (hex : ∃ xPlus, IsBregmanProxMin ψ h g η xk xPlus) :
    IsBregmanProxMin ψ h g η xk (bregmanProx ψ h g η xk) := by
  rw [bregmanProx_def, dite_eq_left hex]
  exact Classical.choose_spec hex

private lemma h_ne_top_of_isBregmanProxMin {ψ : E → ℝ} {h : E → EReal} {g : StrongDual ℝ E}
    {η : ℝ} {xk x : E} (hprop : TauCeti.IsProper h)
    (hmin : IsBregmanProxMin ψ h g η xk x) :
    h x ≠ ⊤ := by
  obtain ⟨u₀, hu₀⟩ := hprop.exists_ne_top
  intro hxt
  have hle := isBregmanProxMin_iff.mp hmin u₀
  rw [compositeBregmanProxObj_def, compositeBregmanProxObj_def, hxt,
    EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
    EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff,
    ← EReal.coe_toReal hu₀ (hprop.ne_bot u₀)] at hle
  simp only [← EReal.coe_add, EReal.coe_ne_top] at hle

/-- **Uniqueness of the composite Bregman proximal minimizer**: if `ψ` is `1`-strongly convex on a
convex set `Ωsc` containing `dom h`, `h` is proper with convex epigraph, and `0 < η`, then any two
global minimizers of `compositeBregmanProxObj ψ h g η xk` are equal. -/
theorem unique_isBregmanProxMin_of_isStronglyConvexWrt {Ωsc : Set E} {ψ : E → ℝ} {h : E → EReal}
    {g : StrongDual ℝ E} {η : ℝ} {xk x₁ x₂ : E}
    (hψ : TauCeti.IsStronglyConvexWrt Ωsc norm 1 ψ) (hprop : TauCeti.IsProper h)
    (hepi : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}) (hdom : {u : E | h u ≠ ⊤} ⊆ Ωsc)
    (hη : 0 < η)
    (hmin₁ : IsBregmanProxMin ψ h g η xk x₁) (hmin₂ : IsBregmanProxMin ψ h g η xk x₂) :
    x₁ = x₂ := by
  have hx₁_top : h x₁ ≠ ⊤ := h_ne_top_of_isBregmanProxMin hprop hmin₁
  have hx₂_top : h x₂ ≠ ⊤ := h_ne_top_of_isBregmanProxMin hprop hmin₂
  have hx₁_bot : h x₁ ≠ ⊥ := hprop.ne_bot x₁
  have hx₂_bot : h x₂ ≠ ⊥ := hprop.ne_bot x₂
  set xm : E := (2⁻¹ : ℝ) • x₁ + (2⁻¹ : ℝ) • x₂
  have hxm_le : h xm ≤ (((2⁻¹ : ℝ) * (h x₁).toReal + (2⁻¹ : ℝ) * (h x₂).toReal : ℝ) : EReal) :=
    TauCeti.le_coe_of_convex_epigraph hepi hx₁_top hx₂_top (by positivity) (by positivity)
      (by norm_num)
  have hxm_top : h xm ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hxm_le
  have hxm_bot : h xm ≠ ⊥ := hprop.ne_bot xm
  have hxm_real : (h xm).toReal ≤ (2⁻¹ : ℝ) * (h x₁).toReal + (2⁻¹ : ℝ) * (h x₂).toReal := by
    rw [← EReal.coe_toReal hxm_top hxm_bot, EReal.coe_le_coe_iff] at hxm_le
    exact hxm_le
  have hsc := hψ.2 (hdom hx₁_top) (hdom hx₂_top)
    (inv_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2)) (inv_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2))
    (by norm_num)
  have hbreg_mid :
      bregmanDivergence ψ xm xk ≤
        (2⁻¹ : ℝ) * bregmanDivergence ψ x₁ xk + (2⁻¹ : ℝ) * bregmanDivergence ψ x₂ xk -
          (1 / 8 : ℝ) * ‖x₁ - x₂‖ ^ 2 := by
    have hsc' : ψ xm ≤ (2⁻¹ : ℝ) * ψ x₁ + (2⁻¹ : ℝ) * ψ x₂ - (1 / 8 : ℝ) * ‖x₁ - x₂‖ ^ 2 := by
      dsimp only [xm]; linarith
    have hlin : fderiv ℝ ψ xk (xm - xk) =
        (2⁻¹ : ℝ) * fderiv ℝ ψ xk (x₁ - xk) + (2⁻¹ : ℝ) * fderiv ℝ ψ xk (x₂ - xk) := by
      have hvec : xm - xk = (2⁻¹ : ℝ) • (x₁ - xk) + (2⁻¹ : ℝ) • (x₂ - xk) := by
        simp only [xm]; module
      rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [bregmanDivergence_def, bregmanDivergence_def, bregmanDivergence_def, hlin]
    linarith
  have hobj1 : (h x₁).toReal + g x₁ + η⁻¹ * bregmanDivergence ψ x₁ xk ≤
      (h xm).toReal + g xm + η⁻¹ * bregmanDivergence ψ xm xk := by
    have h1 := isBregmanProxMin_iff.mp hmin₁ xm
    rw [compositeBregmanProxObj_def, compositeBregmanProxObj_def,
      ← EReal.coe_toReal hx₁_top hx₁_bot, ← EReal.coe_toReal hxm_top hxm_bot] at h1
    simpa only [← EReal.coe_add, EReal.coe_le_coe_iff] using h1
  have hobj2 : (h x₂).toReal + g x₂ + η⁻¹ * bregmanDivergence ψ x₂ xk ≤
      (h xm).toReal + g xm + η⁻¹ * bregmanDivergence ψ xm xk := by
    have h2 := isBregmanProxMin_iff.mp hmin₂ xm
    rw [compositeBregmanProxObj_def, compositeBregmanProxObj_def,
      ← EReal.coe_toReal hx₂_top hx₂_bot, ← EReal.coe_toReal hxm_top hxm_bot] at h2
    simpa only [← EReal.coe_add, EReal.coe_le_coe_iff] using h2
  have hgm : g xm = (2⁻¹ : ℝ) * g x₁ + (2⁻¹ : ℝ) * g x₂ := by
    simp only [xm, map_add, map_smul, smul_eq_mul]
  have havg : (2⁻¹ : ℝ) * ((h x₁).toReal + g x₁ + η⁻¹ * bregmanDivergence ψ x₁ xk) +
      (2⁻¹ : ℝ) * ((h x₂).toReal + g x₂ + η⁻¹ * bregmanDivergence ψ x₂ xk) ≤
      (h xm).toReal + g xm + η⁻¹ * bregmanDivergence ψ xm xk := by linarith
  have hnorm_sq : η⁻¹ * ((1 / 8 : ℝ) * ‖x₁ - x₂‖ ^ 2) ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hbreg_mid (inv_nonneg.mpr hη.le)
    linarith
  have hnorm0 : ‖x₁ - x₂‖ = 0 := by
    have hpos : 0 < η⁻¹ * (1 / 8 : ℝ) := mul_pos (inv_pos.mpr hη) (by norm_num)
    have hsq0 : ‖x₁ - x₂‖ ^ 2 ≤ 0 :=
      le_of_mul_le_mul_right (by linarith : ‖x₁ - x₂‖ ^ 2 * (η⁻¹ * (1 / 8 : ℝ)) ≤
        0 * (η⁻¹ * (1 / 8 : ℝ))) hpos
    exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- When a minimizer `xPlus` is the unique minimizer of `compositeBregmanProxObj ψ h g η xk`,
`bregmanProx ψ h g η xk = xPlus`. -/
theorem bregmanProx_eq_of_isBregmanProxMin {Ωsc : Set E} {ψ : E → ℝ} {h : E → EReal}
    {g : StrongDual ℝ E} {η : ℝ} {xk xPlus : E}
    (hψ : TauCeti.IsStronglyConvexWrt Ωsc norm 1 ψ) (hprop : TauCeti.IsProper h)
    (hepi : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}) (hdom : {u : E | h u ≠ ⊤} ⊆ Ωsc)
    (hη : 0 < η) (hmin : IsBregmanProxMin ψ h g η xk xPlus) :
    bregmanProx ψ h g η xk = xPlus :=
  unique_isBregmanProxMin_of_isStronglyConvexWrt hψ hprop hepi hdom hη
    (isBregmanProxMin_bregmanProx ⟨xPlus, hmin⟩) hmin

/-- **First-order optimality inclusion for `IsBregmanProxMin`** (`sections/10_appendix.tex:24-28`):
`0 ∈ ∂h(x⁺) + g + η⁻¹ (∇ψ(x⁺) - ∇ψ(x_k))`, formalized directly as
`-(g + η⁻¹ • (fderiv ℝ ψ x⁺ - fderiv ℝ ψ x_k)) ∈ TauCeti.subdifferential strongDualPairing h x⁺`.
Derived via convex directional difference quotients along `x⁺ + t (u - x⁺)` as `t → 0⁺`, for any
`η : ℝ` (in particular any step size `η > 0`). -/
theorem mem_subdifferential_of_isBregmanProxMin {ψ : E → ℝ} {h : E → EReal}
    {g : StrongDual ℝ E} {η : ℝ} {xk xPlus : E}
    (hprop : TauCeti.IsProper h) (hepi : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hmin : IsBregmanProxMin ψ h g η xk xPlus)
    (hdiff : DifferentiableAt ℝ ψ xPlus) :
    -(g + η⁻¹ • (fderiv ℝ ψ xPlus - fderiv ℝ ψ xk)) ∈
      TauCeti.subdifferential TauCeti.strongDualPairing h xPlus := by
  have hxPlus_top : h xPlus ≠ ⊤ := h_ne_top_of_isBregmanProxMin hprop hmin
  have hxPlus_bot : h xPlus ≠ ⊥ := hprop.ne_bot xPlus
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨hxPlus_bot, hxPlus_top, fun u ↦ ?_⟩
  rcases eq_or_ne (h u) ⊤ with hutop | hutop
  · rw [hutop]; exact le_top
  · have hu_bot : h u ≠ ⊥ := hprop.ne_bot u
    have hslope_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        -((h u).toReal - (h xPlus).toReal + g (u - xPlus)) ≤
          η⁻¹ * ((bregmanDivergence ψ (xPlus + t • (u - xPlus)) xk -
            bregmanDivergence ψ xPlus xk) / t) := by
      intro t ht
      set ut : E := (1 - t) • xPlus + t • u
      have hut_eq : ut = xPlus + t • (u - xPlus) := by simp only [ut]; module
      have hut_le : h ut ≤ (((1 - t) * (h xPlus).toReal + t * (h u).toReal : ℝ) : EReal) :=
        TauCeti.le_coe_of_convex_epigraph hepi hxPlus_top hutop (sub_nonneg.mpr ht.2.le)
          ht.1.le (sub_add_cancel 1 t)
      have hut_top : h ut ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hut_le
      have hut_bot : h ut ≠ ⊥ := hprop.ne_bot ut
      have hut_real : (h ut).toReal ≤ (1 - t) * (h xPlus).toReal + t * (h u).toReal := by
        rw [← EReal.coe_toReal hut_top hut_bot, EReal.coe_le_coe_iff] at hut_le
        exact hut_le
      have hmin_ut := isBregmanProxMin_iff.mp hmin ut
      rw [compositeBregmanProxObj_def, compositeBregmanProxObj_def,
        ← EReal.coe_toReal hxPlus_top hxPlus_bot, ← EReal.coe_toReal hut_top hut_bot] at hmin_ut
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_ut
      have hgut : g ut = (1 - t) * g xPlus + t * g u := by
        simp only [ut, map_add, map_smul, smul_eq_mul]
      have hdiff_t : 0 ≤ t * ((h u).toReal - (h xPlus).toReal + (g u - g xPlus)) +
          η⁻¹ * (bregmanDivergence ψ ut xk - bregmanDivergence ψ xPlus xk) := by linarith
      rw [hut_eq, ← map_sub] at hdiff_t
      rw [← mul_div_assoc, le_div_iff₀ ht.1]
      linarith
    have hφ_deriv : HasDerivAt (fun t : ℝ ↦ η⁻¹ * bregmanDivergence ψ (xPlus + t • (u - xPlus)) xk)
        (η⁻¹ * (fderiv ℝ ψ xPlus (u - xPlus) - fderiv ℝ ψ xk (u - xPlus))) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ xPlus + t • (u - xPlus)) (u - xPlus) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u - xPlus)).const_add xPlus
      have hdiff0 : HasFDerivAt ψ (fderiv ℝ ψ xPlus) (xPlus + (0 : ℝ) • (u - xPlus)) := by
        simpa using hdiff.hasFDerivAt
      have hψ_line := hdiff0.comp_hasDerivAt 0 hline
      have hlin_line : HasDerivAt (fun t : ℝ ↦ fderiv ℝ ψ xk ((xPlus + t • (u - xPlus)) - xk))
          (fderiv ℝ ψ xk (u - xPlus)) 0 := by
        have hid : (fun t : ℝ ↦ fderiv ℝ ψ xk ((xPlus + t • (u - xPlus)) - xk)) =
            fun t : ℝ ↦ fderiv ℝ ψ xk (xPlus - xk) + t * fderiv ℝ ψ xk (u - xPlus) := by
          ext t
          rw [show (xPlus + t • (u - xPlus)) - xk = (xPlus - xk) + t • (u - xPlus) by abel,
            map_add, map_smul, smul_eq_mul]
        rw [hid]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (fderiv ℝ ψ xk (u - xPlus))).const_add
          (fderiv ℝ ψ xk (xPlus - xk))
      have hbreg_line : HasDerivAt
          (fun t : ℝ ↦ bregmanDivergence ψ (xPlus + t • (u - xPlus)) xk)
          (fderiv ℝ ψ xPlus (u - xPlus) - fderiv ℝ ψ xk (u - xPlus)) 0 := by
        have hfun : (fun t : ℝ ↦ bregmanDivergence ψ (xPlus + t • (u - xPlus)) xk) =
            fun t : ℝ ↦ (ψ (xPlus + t • (u - xPlus)) - ψ xk) -
              fderiv ℝ ψ xk ((xPlus + t • (u - xPlus)) - xk) := by
          ext t; exact bregmanDivergence_def ψ _ xk
        rw [hfun]
        exact (hψ_line.sub_const (ψ xk)).fun_sub hlin_line
      exact hbreg_line.const_mul η⁻¹
    have hlim : Tendsto
        (fun t : ℝ ↦ η⁻¹ * ((bregmanDivergence ψ (xPlus + t • (u - xPlus)) xk -
          bregmanDivergence ψ xPlus xk) / t))
        (𝓝[>] (0 : ℝ))
        (𝓝 (η⁻¹ * (fderiv ℝ ψ xPlus (u - xPlus) - fderiv ℝ ψ xk (u - xPlus)))) := by
      have hts := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
        hφ_deriv.hasDerivWithinAt
      refine hts.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp only [slope_def_field, sub_zero, zero_smul, add_zero]
      ring
    have hineq : -((h u).toReal - (h xPlus).toReal + g (u - xPlus)) ≤
        η⁻¹ * (fderiv ℝ ψ xPlus (u - xPlus) - fderiv ℝ ψ xk (u - xPlus)) :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope_le)
    rw [← EReal.coe_toReal hxPlus_top hxPlus_bot, ← EReal.coe_toReal hutop hu_bot,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [TauCeti.strongDualPairing_apply, neg_add_rev, neg_apply, add_apply, smul_apply,
      sub_apply, smul_eq_mul]
    linarith

/-- **Lemma `lem:prox-three-point` (real-valued form)** (`sections/10_appendix.tex:5-22`):
if `x⁺` minimizes `h(x) + ⟨g, x⟩ + η⁻¹ D_ψ(x, x_k)`, then for any `u ∈ dom h`,
`h(x⁺) - h(u) + ⟨g, x⁺ - u⟩ ≤ η⁻¹ [D_ψ(u, x_k) - D_ψ(u, x⁺) - D_ψ(x⁺, x_k)]`. -/
theorem three_point_prox_ineq_real {ψ : E → ℝ} {h : E → EReal} {g : StrongDual ℝ E} {η : ℝ}
    {xk xPlus u : E} (hprop : TauCeti.IsProper h)
    (hepi : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hmin : IsBregmanProxMin ψ h g η xk xPlus)
    (hdiff : DifferentiableAt ℝ ψ xPlus) (hu : h u ≠ ⊤) :
    (h xPlus).toReal - (h u).toReal + g (xPlus - u) ≤
      η⁻¹ * (bregmanDivergence ψ u xk - bregmanDivergence ψ u xPlus -
        bregmanDivergence ψ xPlus xk) := by
  have hsub := mem_subdifferential_of_isBregmanProxMin hprop hepi hmin hdiff
  have hineq :=
    TauCeti.toReal_add_le_toReal_of_mem_subdifferential TauCeti.strongDualPairing hsub hu
  have hg_neg : g (u - xPlus) = -g (xPlus - u) := by
    rw [← neg_sub xPlus u, map_neg]
  simp only [TauCeti.strongDualPairing_apply, neg_add_rev, neg_apply, add_apply, smul_apply,
    sub_apply, smul_eq_mul, hg_neg, neg_neg] at hineq
  have h3 := bregmanDivergence_three_point ψ u xPlus xk
  rw [sub_apply] at h3
  have h3η : η⁻¹ * (bregmanDivergence ψ u xk - bregmanDivergence ψ u xPlus -
      bregmanDivergence ψ xPlus xk) =
      η⁻¹ * (fderiv ℝ ψ xPlus (u - xPlus) - fderiv ℝ ψ xk (u - xPlus)) := by
    rw [h3]; ring
  linarith

/-- **Lemma `lem:prox-three-point` (`EReal` form)**: holds for all `u : E`, including `h u = ⊤`. -/
theorem three_point_prox_ineq_ereal {ψ : E → ℝ} {h : E → EReal} {g : StrongDual ℝ E} {η : ℝ}
    {xk xPlus u : E} (hprop : TauCeti.IsProper h)
    (hepi : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hmin : IsBregmanProxMin ψ h g η xk xPlus)
    (hdiff : DifferentiableAt ℝ ψ xPlus) :
    h xPlus - h u + (g (xPlus - u) : EReal) ≤
      ((η⁻¹ * (bregmanDivergence ψ u xk - bregmanDivergence ψ u xPlus -
        bregmanDivergence ψ xPlus xk) : ℝ) : EReal) := by
  have hsub := mem_subdifferential_of_isBregmanProxMin hprop hepi hmin hdiff
  have hxPlus_top := TauCeti.ne_top_of_mem_subdifferential _ hsub
  have hxPlus_bot := TauCeti.ne_bot_of_mem_subdifferential _ hsub
  rcases eq_or_ne (h u) ⊤ with hutop | hutop
  · rw [hutop, ← EReal.coe_toReal hxPlus_top hxPlus_bot, sub_eq_add_neg, EReal.neg_top,
      EReal.add_bot _, EReal.bot_add]
    exact bot_le
  · have hu_bot := hprop.ne_bot u
    rw [← EReal.coe_toReal hxPlus_top hxPlus_bot, ← EReal.coe_toReal hutop hu_bot,
      ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact three_point_prox_ineq_real hprop hepi hmin hdiff hutop

end CompositeAndProx

/-! ### First-order optimality and linearization gaps -/

section OptimalityAndLinGaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **First-order optimality condition** (`sections/03_theory.tex:98-100`):
if `xStar` globally minimizes `compositeObj f h` and `f` is Fréchet differentiable at `xStar`,
then `-fderiv ℝ f xStar ∈ ∂h(xStar)`, i.e., `∇f(x*) + ρ* = 0` for `ρ* = -∇f(x*) ∈ ∂h(x*)`. -/
theorem neg_fderiv_mem_subdifferential_of_isMin {f : E → ℝ} {h : E → EReal} {xStar : E}
    (hprop : TauCeti.IsProper h) (hepi : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hmin : IsMinOn (compositeObj f h) Set.univ xStar) (hdiff : DifferentiableAt ℝ f xStar) :
    -fderiv ℝ f xStar ∈ TauCeti.subdifferential TauCeti.strongDualPairing h xStar := by
  obtain ⟨u₀, hu₀⟩ := hprop.exists_ne_top
  have hxStar_top : h xStar ≠ ⊤ := by
    intro hxt
    have hle := isMinOn_univ_iff.mp hmin u₀
    rw [compositeObj_def, compositeObj_def, hxt, EReal.coe_add_top, top_le_iff,
      ← EReal.coe_toReal hu₀ (hprop.ne_bot u₀)] at hle
    simp only [← EReal.coe_add, EReal.coe_ne_top] at hle
  have hxStar_bot : h xStar ≠ ⊥ := hprop.ne_bot xStar
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨hxStar_bot, hxStar_top, fun u ↦ ?_⟩
  rcases eq_or_ne (h u) ⊤ with hutop | hutop
  · rw [hutop]; exact le_top
  · have hu_bot : h u ≠ ⊥ := hprop.ne_bot u
    have hslope : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (h xStar).toReal - (h u).toReal ≤ (f (xStar + t • (u - xStar)) - f xStar) / t := by
      intro t ht
      set ut : E := (1 - t) • xStar + t • u
      have hut_eq : ut = xStar + t • (u - xStar) := by simp only [ut]; module
      have hut_le : h ut ≤ (((1 - t) * (h xStar).toReal + t * (h u).toReal : ℝ) : EReal) :=
        TauCeti.le_coe_of_convex_epigraph hepi hxStar_top hutop (sub_nonneg.mpr ht.2.le)
          ht.1.le (sub_add_cancel 1 t)
      have hut_top : h ut ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hut_le
      have hut_bot : h ut ≠ ⊥ := hprop.ne_bot ut
      have hut_real : (h ut).toReal ≤ (1 - t) * (h xStar).toReal + t * (h u).toReal := by
        rw [← EReal.coe_toReal hut_top hut_bot, EReal.coe_le_coe_iff] at hut_le
        exact hut_le
      have hmin_ut := isMinOn_univ_iff.mp hmin ut
      rw [compositeObj_def, compositeObj_def, ← EReal.coe_toReal hxStar_top hxStar_bot,
        ← EReal.coe_toReal hut_top hut_bot, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hmin_ut
      have hineq : 0 ≤ (f ut - f xStar) + t * ((h u).toReal - (h xStar).toReal) := by linarith
      rw [← hut_eq, le_div_iff₀ ht.1]
      linarith
    have hline : HasDerivAt (fun t : ℝ ↦ f (xStar + t • (u - xStar)))
        (fderiv ℝ f xStar (u - xStar)) 0 := by
      have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • (u - xStar)) (u - xStar) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u - xStar)).const_add xStar
      have hdiff0 : HasFDerivAt f (fderiv ℝ f xStar) (xStar + (0 : ℝ) • (u - xStar)) := by
        simpa using hdiff.hasFDerivAt
      exact hdiff0.comp_hasDerivAt 0 hpath
    have hlim : Tendsto (fun t : ℝ ↦ (f (xStar + t • (u - xStar)) - f xStar) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ f xStar (u - xStar))) := by
      have hts := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
        hline.hasDerivWithinAt
      refine hts.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp only [slope_def_field, sub_zero, zero_smul, add_zero]
    have hineq : (h xStar).toReal - (h u).toReal ≤ fderiv ℝ f xStar (u - xStar) :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)
    rw [← EReal.coe_toReal hxStar_top hxStar_bot, ← EReal.coe_toReal hutop hu_bot,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [TauCeti.strongDualPairing_apply, neg_apply]
    linarith

/-- Component linearization error `Δ_i(x) = f_i(x) - f_i(x*) - ⟨∇f_i(x*), x - x*⟩`
(`sections/03_theory.tex:104`). -/
def componentLinGap {n : ℕ} (f : Fin n → E → ℝ) (i : Fin n) (xStar x : E) : ℝ :=
  f i x - f i xStar - fderiv ℝ (f i) xStar (x - xStar)

/-- Definitional unfolding of `componentLinGap`. -/
theorem componentLinGap_def {n : ℕ} (f : Fin n → E → ℝ) (i : Fin n) (xStar x : E) :
    componentLinGap f i xStar x = f i x - f i xStar - fderiv ℝ (f i) xStar (x - xStar) :=
  (rfl)

@[simp]
theorem componentLinGap_self {n : ℕ} (f : Fin n → E → ℝ) (i : Fin n) (xStar : E) :
    componentLinGap f i xStar xStar = 0 := by
  simp [componentLinGap_def]

/-- Average linearization error `Δ(x) = f(x) - f(x*) - ⟨∇f(x*), x - x*⟩`
(`sections/03_theory.tex:108`). -/
def avgLinGap {n : ℕ} (f : Fin n → E → ℝ) (xStar x : E) : ℝ :=
  finiteSumObj f x - finiteSumObj f xStar - finiteSumGrad f xStar (x - xStar)

/-- Definitional unfolding of `avgLinGap`. -/
theorem avgLinGap_def {n : ℕ} (f : Fin n → E → ℝ) (xStar x : E) :
    avgLinGap f xStar x =
      finiteSumObj f x - finiteSumObj f xStar - finiteSumGrad f xStar (x - xStar) :=
  (rfl)

@[simp]
theorem avgLinGap_self {n : ℕ} (f : Fin n → E → ℝ) (xStar : E) :
    avgLinGap f xStar xStar = 0 := by
  simp [avgLinGap_def]

/-- Identity `Δ(x) = (1 / n) * ∑ i, Δ_i(x)` (`sections/03_theory.tex:108`). -/
theorem avgLinGap_eq_avg_componentLinGap {n : ℕ} (f : Fin n → E → ℝ) (xStar x : E) :
    avgLinGap f xStar x = (n : ℝ)⁻¹ * ∑ i : Fin n, componentLinGap f i xStar x := by
  simp only [avgLinGap_def, componentLinGap_def, finiteSumObj_def, finiteSumGrad_apply,
    Finset.sum_sub_distrib]
  ring

/-- Regularizer linearization error `H(x) = h(x) - h(x*) - ⟨ρ*, x - x*⟩`
(`sections/03_theory.tex:106`). -/
def regLinGap (h : E → EReal) (ρStar : StrongDual ℝ E) (xStar x : E) : ℝ :=
  (h x).toReal - (h xStar).toReal - ρStar (x - xStar)

/-- Definitional unfolding of `regLinGap`. -/
theorem regLinGap_def (h : E → EReal) (ρStar : StrongDual ℝ E) (xStar x : E) :
    regLinGap h ρStar xStar x = (h x).toReal - (h xStar).toReal - ρStar (x - xStar) :=
  (rfl)

@[simp]
theorem regLinGap_self (h : E → EReal) (ρStar : StrongDual ℝ E) (xStar : E) :
    regLinGap h ρStar xStar xStar = 0 := by
  simp [regLinGap_def]

/-- Nonnegativity of `componentLinGap` for convex differentiable components `f i` on `D`. -/
theorem componentLinGap_nonneg {n : ℕ} {D : Set E} {f : Fin n → E → ℝ} {i : Fin n}
    {xStar x : E} (hconv : ConvexOn ℝ D (f i)) (hxStar : xStar ∈ D) (hx : x ∈ D)
    (hdiff : DifferentiableAt ℝ (f i) xStar) :
    0 ≤ componentLinGap f i xStar x := by
  have htan := StrongConvexOn.add_add_le_of_hasFDerivWithinAt
    (strongConvexOn_zero.mpr hconv) hxStar hx hdiff.hasFDerivAt.hasFDerivWithinAt
  rw [componentLinGap_def]
  linarith

/-- Nonnegativity of `avgLinGap` when all components are convex and differentiable at `xStar`. -/
theorem avgLinGap_nonneg {n : ℕ} {D : Set E} {f : Fin n → E → ℝ} {xStar x : E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ D (f i)) (hxStar : xStar ∈ D) (hx : x ∈ D)
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (f i) xStar) :
    0 ≤ avgLinGap f xStar x := by
  rw [avgLinGap_eq_avg_componentLinGap]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ componentLinGap_nonneg (hconv i) hxStar hx (hdiff i))

/-- Nonnegativity of `regLinGap` when `ρStar ∈ ∂h(xStar)` and `h x ≠ ⊤`. -/
theorem regLinGap_nonneg {h : E → EReal} {ρStar : StrongDual ℝ E} {xStar x : E}
    (hρ : ρStar ∈ TauCeti.subdifferential TauCeti.strongDualPairing h xStar) (hx : h x ≠ ⊤) :
    0 ≤ regLinGap h ρStar xStar x := by
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential TauCeti.strongDualPairing hρ hx
  simp only [TauCeti.strongDualPairing_apply] at hsub
  rw [regLinGap_def]
  linarith

/-- Fundamental objective-gap decomposition `F(x) - F(x*) = Δ(x) + H(x)`
(`sections/03_theory.tex:108`) under the first-order optimality condition `∇f(x*) + ρ* = 0`. -/
theorem compositeObjReal_sub_eq_add_linGap {n : ℕ} (f : Fin n → E → ℝ) (h : E → EReal)
    {ρStar : StrongDual ℝ E} {xStar x : E}
    (hopt : finiteSumGrad f xStar + ρStar = 0) :
    compositeObjReal (finiteSumObj f) h x - compositeObjReal (finiteSumObj f) h xStar =
      avgLinGap f xStar x + regLinGap h ρStar xStar x := by
  have hlin : (finiteSumGrad f xStar + ρStar) (x - xStar) = 0 := by
    rw [hopt, zero_apply]
  rw [add_apply] at hlin
  rw [compositeObjReal_def, compositeObjReal_def, avgLinGap_def, regLinGap_def]
  linarith

end OptimalityAndLinGaps

end Papers.arxiv_2608_12009
