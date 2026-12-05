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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Energy Spaces for the Heavy Chain PDE

Defines the canonical Lebesgue spaces $L^2(0, 1)$ and $L^2(0, 2)$, the smooth pre-Hilbert space
$C^\infty[0, 1]$ with inner product
$\langle \varphi, \chi \rangle_V = \int_0^1 x\,\varphi'(x)\,\chi'(x)\,dx + c_0\,\varphi(1)\chi(1)$,
its Hilbert completion $V = \mathrm{ChainV}\,c_0$, the phase space
$\mathcal{H} = V \times L^2(0, 1)$, and the isometric identification
$V \simeq L^2(0, 1) \times \mathbb{R}$.

## Main declarations

- `μ01`, `μ02`, `L2Chain`, `L2Riemann`, `L2RiemannPair`: canonical Lebesgue spaces on $(0, 1)$ and
  $(0, 2)$.
- `ChainPreV`, `chainPreVDeriv`, `ChainV`, `ChainStateSpace`, `toChainV`: smooth pre-Hilbert space
  $C^\infty[0, 1]$, its Hilbert completion $V$, and $\mathcal{H} = V \times L^2(0, 1)$.
- `chainVEquiv`, `chainVGrad`, `chainVTrace`, `norm_sq_chainV`, `inner_chainV`,
  `norm_sq_chainStateSpace`: canonical identification $V \simeq L^2(0, 1) \times \mathbb{R}$.

## Source correspondence

- `\label{eq:normc0}`: `ChainPreV`, `ChainV`, `ChainStateSpace`, `norm_sq_chainStateSpace`.
- `\label{lem:skew}`: pre-Hilbert space `ChainPreV` and completion `ChainV`.

-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction

namespace Papers.arxiv_2609_14947

/-! ### Canonical Lebesgue measures and energy L² spaces -/

/-- Lebesgue measure restricted to `(0, 1)` for the physical chain domain. -/
noncomputable abbrev μ01 : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- Lebesgue measure restricted to `(0, 2)` for the transit-time Riemann domain. -/
noncomputable abbrev μ02 : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 2)

/-- Physical $L^2(0, 1)$ space for scaled strain and velocity. -/
abbrev L2Chain : Type := Lp ℝ 2 μ01

/-- Riemann $L^2(0, 2)$ space in the transit-time coordinate $\hat{x} \in (0, 2)$. -/
abbrev L2Riemann : Type := Lp ℝ 2 μ02

/-- Energy product $L^2(0, 2) \times L^2(0, 2)$ carrying $(\bar{\xi}, \bar{\eta})$. -/
abbrev L2RiemannPair : Type := WithLp 2 (L2Riemann × L2Riemann)

/-- Continuous extension of `f` on `[0, 1]` to `ℝ` via projection onto `[0, 1]`. -/
@[expose] def clampUnitFun (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : ℝ) : ℝ :=
  f (Set.projIcc (0 : ℝ) 1 zero_le_one x)

theorem clampUnitFun_def (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    clampUnitFun f = fun x ↦ f (Set.projIcc (0 : ℝ) 1 zero_le_one x) := rfl

@[simp]
theorem clampUnitFun_of_mem (f : C(Set.Icc (0 : ℝ) 1, ℝ)) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    clampUnitFun f x = f ⟨x, hx⟩ := by
  simp [clampUnitFun, Set.projIcc_of_mem zero_le_one hx]

theorem continuous_clampUnitFun (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Continuous (clampUnitFun f) :=
  f.continuous.comp continuous_projIcc

/-! ### Smooth pre-Hilbert space `C^∞[0, 1]` and its completion `ChainV` -/

/-- Smooth functions on `[0, 1]` equipped with the `(c₀)`-weighted energy inner product. -/
structure ChainPreV (c₀ : ℝ) (hc₀ : 0 < c₀) : Type where
  /-- Underlying continuous function on `[0, 1]`. -/
  toFun : C(Set.Icc (0 : ℝ) 1, ℝ)
  /-- Existence of a globally smooth representative matching `toFun` on `[0, 1]`. -/
  exists_smooth' : ∃ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ x : Set.Icc (0 : ℝ) 1, F x = toFun x

section ChainPreVAPI

variable {c₀ : ℝ} {hc₀ : 0 < c₀}

instance : CoeFun (ChainPreV c₀ hc₀) (fun _ ↦ Set.Icc (0 : ℝ) 1 → ℝ) where
  coe φ x := φ.toFun x

@[ext]
theorem ChainPreV.ext {φ χ : ChainPreV c₀ hc₀} (h : ∀ x : Set.Icc (0 : ℝ) 1, φ x = χ x) :
    φ = χ := by
  cases φ; cases χ
  congr 1
  exact ContinuousMap.ext h

/-- Clamped evaluation of `φ : ChainPreV c₀ hc₀` as a continuous function on `ℝ`. -/
@[expose] def ChainPreV.eval (φ : ChainPreV c₀ hc₀) (x : ℝ) : ℝ :=
  clampUnitFun φ.toFun x

theorem ChainPreV.eval_def (φ : ChainPreV c₀ hc₀) :
    φ.eval = fun x ↦ clampUnitFun φ.toFun x := rfl

@[simp]
theorem ChainPreV.eval_of_mem (φ : ChainPreV c₀ hc₀) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    φ.eval x = φ ⟨x, hx⟩ :=
  clampUnitFun_of_mem φ.toFun hx

theorem ChainPreV.continuous_eval (φ : ChainPreV c₀ hc₀) : Continuous φ.eval :=
  continuous_clampUnitFun φ.toFun

theorem ChainPreV.exists_smooth (φ : ChainPreV c₀ hc₀) :
    ∃ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, F x = φ.eval x := by
  obtain ⟨F, hF, hEq⟩ := φ.exists_smooth'
  refine ⟨F, hF, fun x hx ↦ ?_⟩
  simpa [ChainPreV.eval_of_mem φ hx] using hEq ⟨x, hx⟩

/-- Derivative within `[0, 1]` of a smooth function `φ : ChainPreV c₀ hc₀`. -/
@[expose] def chainPreVDeriv (φ : ChainPreV c₀ hc₀) (x : ℝ) : ℝ :=
  derivWithin φ.eval (Set.Icc (0 : ℝ) 1) x

theorem chainPreVDeriv_def (φ : ChainPreV c₀ hc₀) :
    chainPreVDeriv φ = fun x ↦ derivWithin φ.eval (Set.Icc (0 : ℝ) 1) x := rfl

theorem ChainPreV.hasDerivWithinAt_eval (φ : ChainPreV c₀ hc₀) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt φ.eval (chainPreVDeriv φ x) (Set.Icc (0 : ℝ) 1) x := by
  obtain ⟨F, hF, hEq⟩ := φ.exists_smooth
  have hFd : DifferentiableAt ℝ F x := (hF.differentiable (by simp)).differentiableAt
  have hDF : HasDerivWithinAt F (deriv F x) (Set.Icc (0 : ℝ) 1) x :=
    hFd.hasDerivAt.hasDerivWithinAt
  have hDφ : HasDerivWithinAt φ.eval (deriv F x) (Set.Icc (0 : ℝ) 1) x :=
    hDF.congr (fun y hy ↦ (hEq y hy).symm) (hEq x hx).symm
  have hd : chainPreVDeriv φ x = deriv F x :=
    hDφ.derivWithin (uniqueDiffOn_Icc_zero_one x hx)
  simpa [hd] using hDφ

theorem ChainPreV.chainPreVDeriv_eq_deriv {φ : ChainPreV c₀ hc₀} {F : ℝ → ℝ}
    (hFd : Differentiable ℝ F) (hEq : ∀ x ∈ Set.Icc (0 : ℝ) 1, F x = φ.eval x)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    chainPreVDeriv φ x = deriv F x := by
  have hDF : HasDerivWithinAt F (deriv F x) (Set.Icc (0 : ℝ) 1) x :=
    (hFd x).hasDerivAt.hasDerivWithinAt
  have hDφ : HasDerivWithinAt φ.eval (deriv F x) (Set.Icc (0 : ℝ) 1) x :=
    hDF.congr (fun y hy ↦ (hEq y hy).symm) (hEq x hx).symm
  exact hDφ.derivWithin (uniqueDiffOn_Icc_zero_one x hx)

theorem ChainPreV.continuousOn_chainPreVDeriv (φ : ChainPreV c₀ hc₀) :
    ContinuousOn (chainPreVDeriv φ) (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨F, hF, hEq⟩ := φ.exists_smooth
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hcont : Continuous (deriv F) := hF.continuous_deriv (by simp)
  exact hcont.continuousOn.congr fun x hx ↦ φ.chainPreVDeriv_eq_deriv hFd hEq hx

/-- Smooth functions on `[0, 1]` restricted from globally smooth functions `ℝ → ℝ`. -/
@[expose] def ChainPreV.ofSmooth (c₀ : ℝ) (hc₀ : 0 < c₀) (F : ℝ → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) : ChainPreV c₀ hc₀ where
  toFun := ⟨fun x ↦ F x, hF.continuous.comp continuous_subtype_val⟩
  exists_smooth' := ⟨F, hF, fun _ ↦ rfl⟩

@[simp]
theorem ChainPreV.ofSmooth_apply (F : ℝ → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (x : Set.Icc (0 : ℝ) 1) :
    (ChainPreV.ofSmooth c₀ hc₀ F hF) x = F x := rfl

theorem ChainPreV.eval_ofSmooth (F : ℝ → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (ChainPreV.ofSmooth c₀ hc₀ F hF).eval x = F x := by
  simp [hx]

theorem ChainPreV.chainPreVDeriv_ofSmooth (F : ℝ → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    chainPreVDeriv (ChainPreV.ofSmooth c₀ hc₀ F hF) x = deriv F x :=
  ChainPreV.chainPreVDeriv_eq_deriv (hF.differentiable (by simp))
    (fun _ hy ↦ (ChainPreV.eval_ofSmooth (c₀ := c₀) (hc₀ := hc₀) F hF hy).symm) hx

instance : Zero (ChainPreV c₀ hc₀) where
  zero := ChainPreV.ofSmooth c₀ hc₀ 0 contDiff_const

instance : Neg (ChainPreV c₀ hc₀) where
  neg φ :=
    { toFun := -φ.toFun
      exists_smooth' := by
        obtain ⟨F, hF, hEq⟩ := φ.exists_smooth'
        exact ⟨-F, hF.neg, fun x ↦ by simp [hEq x]⟩ }

instance : Add (ChainPreV c₀ hc₀) where
  add φ χ :=
    { toFun := φ.toFun + χ.toFun
      exists_smooth' := by
        obtain ⟨F, hF, hEqF⟩ := φ.exists_smooth'
        obtain ⟨G, hG, hEqG⟩ := χ.exists_smooth'
        exact ⟨F + G, hF.add hG, fun x ↦ by simp [hEqF x, hEqG x]⟩ }

instance : Sub (ChainPreV c₀ hc₀) where
  sub φ χ :=
    { toFun := φ.toFun - χ.toFun
      exists_smooth' := by
        obtain ⟨F, hF, hEqF⟩ := φ.exists_smooth'
        obtain ⟨G, hG, hEqG⟩ := χ.exists_smooth'
        exact ⟨F - G, hF.sub hG, fun x ↦ by simp [hEqF x, hEqG x]⟩ }

instance : SMul ℝ (ChainPreV c₀ hc₀) where
  smul r φ :=
    { toFun := r • φ.toFun
      exists_smooth' := by
        obtain ⟨F, hF, hEq⟩ := φ.exists_smooth'
        exact ⟨r • F, contDiff_const.smul hF, fun x ↦ by simp [hEq x]⟩ }

private theorem chainPreV_zero_apply (x : Set.Icc (0 : ℝ) 1) :
    (0 : ChainPreV c₀ hc₀) x = 0 := rfl

private theorem chainPreV_add_apply (φ χ : ChainPreV c₀ hc₀) (x : Set.Icc (0 : ℝ) 1) :
    (φ + χ) x = φ x + χ x := rfl

private theorem chainPreV_sub_apply (φ χ : ChainPreV c₀ hc₀) (x : Set.Icc (0 : ℝ) 1) :
    (φ - χ) x = φ x - χ x := rfl

private theorem chainPreV_neg_apply (φ : ChainPreV c₀ hc₀) (x : Set.Icc (0 : ℝ) 1) :
    (-φ) x = -φ x := rfl

private theorem chainPreV_smul_apply (r : ℝ) (φ : ChainPreV c₀ hc₀) (x : Set.Icc (0 : ℝ) 1) :
    (r • φ) x = r * φ x := rfl

instance instAddCommGroupChainPreV : AddCommGroup (ChainPreV c₀ hc₀) where
  add_assoc a b c := by ext x; simp [chainPreV_add_apply, add_assoc]
  zero_add a := by ext x; simp [chainPreV_add_apply, chainPreV_zero_apply]
  add_zero a := by ext x; simp [chainPreV_add_apply, chainPreV_zero_apply]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    ext x; simp [chainPreV_add_apply, chainPreV_neg_apply, chainPreV_zero_apply]
  add_comm a b := by ext x; simp [chainPreV_add_apply, add_comm]
  sub_eq_add_neg a b := by
    ext x; simp [chainPreV_sub_apply, chainPreV_add_apply, chainPreV_neg_apply, sub_eq_add_neg]

instance instModuleChainPreV : Module ℝ (ChainPreV c₀ hc₀) where
  one_smul a := by ext x; simp [chainPreV_smul_apply]
  mul_smul r s a := by ext x; simp [chainPreV_smul_apply, mul_assoc]
  smul_zero r := by ext x; simp [chainPreV_smul_apply, chainPreV_zero_apply]
  smul_add r a b := by ext x; simp [chainPreV_smul_apply, chainPreV_add_apply, mul_add]
  add_smul r s a := by ext x; simp [chainPreV_smul_apply, chainPreV_add_apply, add_mul]
  zero_smul a := by ext x; simp [chainPreV_smul_apply, chainPreV_zero_apply]

@[simp]
theorem ChainPreV.eval_zero (x : ℝ) : (0 : ChainPreV c₀ hc₀).eval x = 0 := rfl

@[simp]
theorem ChainPreV.eval_add (φ χ : ChainPreV c₀ hc₀) (x : ℝ) :
    (φ + χ).eval x = φ.eval x + χ.eval x := rfl

@[simp]
theorem ChainPreV.eval_sub (φ χ : ChainPreV c₀ hc₀) (x : ℝ) :
    (φ - χ).eval x = φ.eval x - χ.eval x := rfl

@[simp]
theorem ChainPreV.eval_neg (φ : ChainPreV c₀ hc₀) (x : ℝ) :
    (-φ).eval x = -φ.eval x := rfl

@[simp]
theorem ChainPreV.eval_smul (r : ℝ) (φ : ChainPreV c₀ hc₀) (x : ℝ) :
    (r • φ).eval x = r * φ.eval x := rfl

theorem ChainPreV.chainPreVDeriv_zero {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    chainPreVDeriv (0 : ChainPreV c₀ hc₀) x = 0 := by
  have h := ChainPreV.chainPreVDeriv_eq_deriv (φ := (0 : ChainPreV c₀ hc₀))
    (F := fun _ ↦ 0) (differentiable_const (0 : ℝ)) (fun _ _ ↦ rfl) hx
  simpa using h

theorem ChainPreV.chainPreVDeriv_add (φ χ : ChainPreV c₀ hc₀) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    chainPreVDeriv (φ + χ) x = chainPreVDeriv φ x + chainPreVDeriv χ x := by
  have h1 := φ.hasDerivWithinAt_eval hx
  have h2 := χ.hasDerivWithinAt_eval hx
  exact (h1.add h2).derivWithin (uniqueDiffOn_Icc_zero_one x hx)

theorem ChainPreV.chainPreVDeriv_neg (φ : ChainPreV c₀ hc₀) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    chainPreVDeriv (-φ) x = -chainPreVDeriv φ x := by
  have h1 := φ.hasDerivWithinAt_eval hx
  exact h1.neg.derivWithin (uniqueDiffOn_Icc_zero_one x hx)

theorem ChainPreV.chainPreVDeriv_smul (r : ℝ) (φ : ChainPreV c₀ hc₀) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    chainPreVDeriv (r • φ) x = r * chainPreVDeriv φ x := by
  have h1 := φ.hasDerivWithinAt_eval hx
  exact (h1.const_smul r).derivWithin (uniqueDiffOn_Icc_zero_one x hx)

/-- Weighted derivative product $x \varphi'(x) \chi'(x)$ is integrable on $(0, 1)$. -/
theorem integrableOn_chainPreV_weight (φ χ : ChainPreV c₀ hc₀) :
    IntegrableOn (fun x : ℝ ↦ x * chainPreVDeriv φ x * chainPreVDeriv χ x)
      (Set.Ioo (0 : ℝ) 1) volume := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x * chainPreVDeriv φ x * chainPreVDeriv χ x)
      (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_id.mul φ.continuousOn_chainPreVDeriv).mul χ.continuousOn_chainPreVDeriv
  exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self

/-- Energy inner product on `C^∞[0, 1]`:
$\langle \varphi, \chi \rangle_V = \int_0^1 x\,\varphi'\,\chi'\,dx + c_0\,\varphi(1)\chi(1)$. -/
@[expose] def chainPreVInner (φ χ : ChainPreV c₀ hc₀) : ℝ :=
  (∫ x in Set.Ioo (0 : ℝ) 1, x * chainPreVDeriv φ x * chainPreVDeriv χ x) +
    c₀ * φ.eval 1 * χ.eval 1

instance instInnerChainPreV : Inner ℝ (ChainPreV c₀ hc₀) where
  inner := chainPreVInner

theorem chainPreV_inner_def (φ χ : ChainPreV c₀ hc₀) :
    ⟪φ, χ⟫_ℝ = (∫ x in Set.Ioo (0 : ℝ) 1, x * chainPreVDeriv φ x * chainPreVDeriv χ x) +
      c₀ * φ.eval 1 * χ.eval 1 := rfl

private theorem chainPreVInner_eq_const_mul_zero_of_self {φ : ChainPreV c₀ hc₀}
    (h : chainPreVInner φ φ = 0) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, chainPreVDeriv φ x = 0) ∧ φ.eval 1 = 0 := by
  have hsum0 : (∫ x in Set.Ioo (0 : ℝ) 1, x * chainPreVDeriv φ x * chainPreVDeriv φ x) +
      c₀ * φ.eval 1 * φ.eval 1 = 0 := h
  have hint_nn : 0 ≤ ∫ x in Set.Ioo (0 : ℝ) 1, x * chainPreVDeriv φ x * chainPreVDeriv φ x := by
    refine setIntegral_nonneg measurableSet_Ioo fun x hx ↦ ?_
    have hsq : x * chainPreVDeriv φ x * chainPreVDeriv φ x = x * (chainPreVDeriv φ x) ^ 2 := by
      ring
    rw [hsq]
    exact mul_nonneg hx.1.le (sq_nonneg _)
  have htr_nn : 0 ≤ c₀ * φ.eval 1 * φ.eval 1 := by
    have hsq : c₀ * φ.eval 1 * φ.eval 1 = c₀ * (φ.eval 1) ^ 2 := by ring
    rw [hsq]
    exact mul_nonneg hc₀.le (sq_nonneg _)
  have hint_zero : ∫ x in Set.Ioo (0 : ℝ) 1, x * chainPreVDeriv φ x * chainPreVDeriv φ x = 0 :=
    le_antisymm (by linarith [hsum0, htr_nn]) hint_nn
  have htr_zero : c₀ * φ.eval 1 * φ.eval 1 = 0 := by linarith [hsum0, hint_zero]
  have hφ1 : φ.eval 1 = 0 := by
    have hsq : c₀ * (φ.eval 1) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hsq with hc | hsq0
    · exact False.elim (hc₀.ne' hc)
    · exact eq_zero_of_pow_eq_zero hsq0
  refine ⟨?_, hφ1⟩
  have hcont : ContinuousOn (fun x : ℝ ↦ x * chainPreVDeriv φ x * chainPreVDeriv φ x)
      (Set.Ioo (0 : ℝ) 1) :=
    ((continuousOn_id.mul φ.continuousOn_chainPreVDeriv).mul
      φ.continuousOn_chainPreVDeriv).mono Set.Ioo_subset_Icc_self
  have hnn_ae : (0 : ℝ → ℝ) ≤ᵐ[μ01]
      fun x ↦ x * chainPreVDeriv φ x * chainPreVDeriv φ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hsq : x * chainPreVDeriv φ x * chainPreVDeriv φ x = x * (chainPreVDeriv φ x) ^ 2 := by
      ring
    rw [hsq]
    exact mul_nonneg hx.1.le (sq_nonneg _)
  have hae : (fun x : ℝ ↦ x * chainPreVDeriv φ x * chainPreVDeriv φ x) =ᵐ[μ01] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hnn_ae
      (integrableOn_chainPreV_weight φ φ)).mp hint_zero
  have hEqOn := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hcont continuousOn_const
  intro x hx
  have h0 : x * chainPreVDeriv φ x * chainPreVDeriv φ x = 0 := hEqOn hx
  have hsq : x * (chainPreVDeriv φ x) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hsq with hx0 | hd0
  · exact False.elim (hx.1.ne' hx0)
  · exact eq_zero_of_pow_eq_zero hd0

/-- Definiteness of `chainPreVInner` on `ChainPreV c₀ hc₀`. -/
theorem chainPreVInner_definite {φ : ChainPreV c₀ hc₀} (h : chainPreVInner φ φ = 0) :
    φ = 0 := by
  obtain ⟨hderiv, hφ1⟩ := chainPreVInner_eq_const_mul_zero_of_self h
  obtain ⟨F, hF, hEq⟩ := φ.exists_smooth
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hFderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv F x = 0 := fun x hx ↦ by
    rw [← φ.chainPreVDeriv_eq_deriv hFd hEq (Set.Ioo_subset_Icc_self hx)]
    exact hderiv x hx
  have hFconst : ∀ x ∈ Set.Icc (0 : ℝ) 1, F x = F 1 := fun x hx ↦ by
    have hcont : ContinuousOn F (Set.Icc x 1) := hF.continuous.continuousOn
    have hcs := constant_of_has_deriv_right_zero hcont fun y hy ↦ by
      rcases eq_or_lt_of_le hy.1 with hyx | hlt
      · have hcont_deriv : Continuous (deriv F) := hF.continuous_deriv (by simp)
        have hd_lim : Tendsto (deriv F) (𝓝[>] y) (𝓝 (deriv F y)) :=
          hcont_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h_ev : deriv F =ᶠ[𝓝[>] y] 0 := by
          filter_upwards [Ioo_mem_nhdsGT hy.2] with z hz
          exact hFderiv z ⟨lt_of_le_of_lt hx.1 (hyx.trans_lt hz.1), hz.2⟩
        have hdy : deriv F y = 0 :=
          tendsto_nhds_unique hd_lim (Filter.Tendsto.congr' h_ev.symm tendsto_const_nhds)
        simpa [hdy] using (hFd y).hasDerivAt.hasDerivWithinAt
      · have hy01 : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hx.1 hlt, hy.2⟩
        have hd0 : HasDerivAt F 0 y := by simpa [hFderiv y hy01] using (hFd y).hasDerivAt
        exact hd0.hasDerivWithinAt
    exact (hcs x ⟨le_rfl, hx.2⟩).trans (hcs 1 ⟨hx.2, le_rfl⟩).symm
  ext x
  have hx01 : (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := x.2
  rw [chainPreV_zero_apply, ← ChainPreV.eval_of_mem φ hx01, ← hEq _ hx01, hFconst x hx01,
    hEq 1 (Set.right_mem_Icc.mpr zero_le_one), hφ1]

/-- Inner-product core on `ChainPreV c₀ hc₀`. -/
@[expose, instance_reducible]
def chainPreVCore (c₀ : ℝ) (hc₀ : 0 < c₀) :
    InnerProductSpace.Core ℝ (ChainPreV c₀ hc₀) where
  inner := chainPreVInner
  conj_inner_symm x y := by
    simp only [chainPreVInner, conj_trivial]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_; ring
    · ring
  re_inner_nonneg x := by
    rw [RCLike.re_to_real]
    have h1 : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) 1, t * chainPreVDeriv x t * chainPreVDeriv x t := by
      refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
      have hsq : t * chainPreVDeriv x t * chainPreVDeriv x t = t * (chainPreVDeriv x t) ^ 2 := by
        ring
      rw [hsq]
      exact mul_nonneg ht.1.le (sq_nonneg _)
    have h2 : 0 ≤ c₀ * x.eval 1 * x.eval 1 := by
      have hsq : c₀ * x.eval 1 * x.eval 1 = c₀ * (x.eval 1) ^ 2 := by ring
      rw [hsq]
      exact mul_nonneg hc₀.le (sq_nonneg _)
    exact add_nonneg h1 h2
  definite _ h := chainPreVInner_definite h
  add_left x y z := by
    simp only [chainPreVInner, ChainPreV.eval_add]
    have hi : ∫ t in Set.Ioo (0 : ℝ) 1, t * chainPreVDeriv (x + y) t * chainPreVDeriv z t =
        (∫ t in Set.Ioo (0 : ℝ) 1, t * chainPreVDeriv x t * chainPreVDeriv z t) +
          ∫ t in Set.Ioo (0 : ℝ) 1, t * chainPreVDeriv y t * chainPreVDeriv z t := by
      rw [← integral_add (integrableOn_chainPreV_weight x z) (integrableOn_chainPreV_weight y z)]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [ChainPreV.chainPreVDeriv_add x y (Set.Ioo_subset_Icc_self ht)]
      ring
    rw [hi]
    ring
  smul_left x y r := by
    simp only [chainPreVInner, ChainPreV.eval_smul, conj_trivial]
    have hi : ∫ t in Set.Ioo (0 : ℝ) 1, t * chainPreVDeriv (r • x) t * chainPreVDeriv y t =
        r * ∫ t in Set.Ioo (0 : ℝ) 1, t * chainPreVDeriv x t * chainPreVDeriv y t := by
      rw [← integral_const_mul r]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [ChainPreV.chainPreVDeriv_smul r x (Set.Ioo_subset_Icc_self ht)]
      ring
    rw [hi]
    ring

instance instNormedAddCommGroupChainPreV : NormedAddCommGroup (ChainPreV c₀ hc₀) :=
  (chainPreVCore c₀ hc₀).toNormedAddCommGroup

instance instNormedSpaceChainPreV : NormedSpace ℝ (ChainPreV c₀ hc₀) where
  norm_smul_le r x := by
    change √(RCLike.re (chainPreVInner (r • x) (r • x))) ≤
      ‖r‖ * √(RCLike.re (chainPreVInner x x))
    rw [RCLike.re_to_real, RCLike.re_to_real]
    have hsc : chainPreVInner (r • x) (r • x) = r ^ 2 * chainPreVInner x x := by
      simp only [chainPreVInner, ChainPreV.eval_smul]
      have hi : ∫ t in Set.Ioo (0 : ℝ) 1,
          t * chainPreVDeriv (r • x) t * chainPreVDeriv (r • x) t =
          r ^ 2 * ∫ t in Set.Ioo (0 : ℝ) 1, t * chainPreVDeriv x t * chainPreVDeriv x t := by
        rw [← integral_const_mul (r ^ 2)]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [ChainPreV.chainPreVDeriv_smul r x (Set.Ioo_subset_Icc_self ht)]
        ring
      rw [hi]
      ring
    rw [hsc, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

instance instInnerProductSpaceChainPreV : InnerProductSpace ℝ (ChainPreV c₀ hc₀) where
  norm_sq_eq_re_inner x := by
    change (√(RCLike.re (chainPreVInner x x))) ^ 2 = RCLike.re (chainPreVInner x x)
    exact Real.sq_sqrt (by
      rw [RCLike.re_to_real]
      exact (chainPreVCore c₀ hc₀).re_inner_nonneg x)
  conj_inner_symm x y := by
    change starRingEnd ℝ (chainPreVInner y x) = chainPreVInner x y
    simpa [chainPreVInner, chainPreV_inner_def] using (chainPreVCore c₀ hc₀).conj_inner_symm x y
  add_left x y z := by
    change chainPreVInner (x + y) z = chainPreVInner x z + chainPreVInner y z
    simpa [chainPreVInner, chainPreV_inner_def] using (chainPreVCore c₀ hc₀).add_left x y z
  smul_left x y r := by
    change chainPreVInner (r • x) y = starRingEnd ℝ r * chainPreVInner x y
    simpa [chainPreVInner, chainPreV_inner_def] using (chainPreVCore c₀ hc₀).smul_left x y r

theorem ChainPreV.norm_sq_eq (φ : ChainPreV c₀ hc₀) :
    ‖φ‖ ^ 2 = (∫ x in Set.Ioo (0 : ℝ) 1, x * (chainPreVDeriv φ x) ^ 2) +
      c₀ * (φ.eval 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, chainPreV_inner_def]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_; ring
  · ring

end ChainPreVAPI

/-- Hilbert completion $V$ of $C^\infty[0, 1]$ in the energy norm
$\|\varphi\|_V^2 = \int_0^1 x\,\varphi_x^2\,dx + c_0\,\varphi(1)^2$. -/
abbrev ChainV (c₀ : ℝ) (hc₀ : 0 < c₀) : Type :=
  UniformSpace.Completion (ChainPreV c₀ hc₀)

/-- State space $\mathcal{H} = V \times L^2(0, 1)$ carrying displacement and velocity $(u, u_t)$
in the norm \eqref{eq:normc0}. -/
abbrev ChainStateSpace (c₀ : ℝ) (hc₀ : 0 < c₀) : Type :=
  WithLp 2 (ChainV c₀ hc₀ × L2Chain)

/-- Canonical isometric embedding $C^\infty[0, 1] \hookrightarrow V$. -/
def toChainV (c₀ : ℝ) (hc₀ : 0 < c₀) : ChainPreV c₀ hc₀ →ₗᵢ[ℝ] ChainV c₀ hc₀ :=
  UniformSpace.Completion.toComplₗᵢ

theorem toChainV_apply (c₀ : ℝ) (hc₀ : 0 < c₀) (φ : ChainPreV c₀ hc₀) :
    toChainV c₀ hc₀ φ = (φ : ChainV c₀ hc₀) := by
  unfold toChainV
  rfl

theorem denseRange_toChainV (c₀ : ℝ) (hc₀ : 0 < c₀) : DenseRange (toChainV c₀ hc₀) := by
  unfold toChainV
  exact UniformSpace.Completion.denseRange_coe

/-! ### Isometric equivalence `ChainV ≃ₗᵢ[ℝ] WithLp 2 (L2Chain × ℝ)` -/

section ChainVEquiv

variable (c₀ : ℝ) (hc₀ : 0 < c₀)

/-- Bounded continuous function representative of $\sqrt{x}\,\varphi'(x)$ clamped to $[0, 1]$. -/
def preChainVBcf (φ : ChainPreV c₀ hc₀) : ℝ →ᵇ ℝ :=
  { toFun := fun x ↦
      let y := Set.projIcc (0 : ℝ) 1 zero_le_one x
      √y * chainPreVDeriv φ y
    continuous_toFun := by
      have hproj : Continuous fun x : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) :=
        continuous_subtype_val.comp continuous_projIcc
      have h1 : Continuous fun x : ℝ ↦ √(Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) :=
        Real.continuous_sqrt.comp hproj
      have h2 : Continuous fun x : ℝ ↦
          chainPreVDeriv φ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) :=
        φ.continuousOn_chainPreVDeriv.comp_continuous hproj fun x ↦
          (Set.projIcc 0 1 zero_le_one x).2
      exact h1.mul h2
    map_bounded' := by
      obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
        ((Real.continuous_sqrt.continuousOn.mul φ.continuousOn_chainPreVDeriv).abs)
      refine ⟨2 * max M 0, fun x y ↦ ?_⟩
      have hx : |√(Set.projIcc (0 : ℝ) 1 zero_le_one x) *
          chainPreVDeriv φ (Set.projIcc (0 : ℝ) 1 zero_le_one x)| ≤ max M 0 :=
        le_trans (hM ⟨_, (Set.projIcc 0 1 zero_le_one x).2, rfl⟩) (le_max_left _ _)
      have hy : |√(Set.projIcc (0 : ℝ) 1 zero_le_one y) *
          chainPreVDeriv φ (Set.projIcc (0 : ℝ) 1 zero_le_one y)| ≤ max M 0 :=
        le_trans (hM ⟨_, (Set.projIcc 0 1 zero_le_one y).2, rfl⟩) (le_max_left _ _)
      rw [Real.dist_eq]
      linarith [abs_sub (√(Set.projIcc (0 : ℝ) 1 zero_le_one x) *
        chainPreVDeriv φ (Set.projIcc (0 : ℝ) 1 zero_le_one x))
        (√(Set.projIcc (0 : ℝ) 1 zero_le_one y) *
          chainPreVDeriv φ (Set.projIcc (0 : ℝ) 1 zero_le_one y))] }

theorem preChainVBcf_apply (φ : ChainPreV c₀ hc₀) (x : ℝ) :
    preChainVBcf c₀ hc₀ φ x =
      √(Set.projIcc (0 : ℝ) 1 zero_le_one x) *
        chainPreVDeriv φ (Set.projIcc (0 : ℝ) 1 zero_le_one x) := by
  unfold preChainVBcf
  rfl

private theorem preChainVBcf_add (φ χ : ChainPreV c₀ hc₀) :
    preChainVBcf c₀ hc₀ (φ + χ) = preChainVBcf c₀ hc₀ φ + preChainVBcf c₀ hc₀ χ := by
  ext x
  simp only [preChainVBcf_apply, add_apply]
  rw [ChainPreV.chainPreVDeriv_add φ χ (Set.projIcc 0 1 zero_le_one x).2]
  ring

private theorem preChainVBcf_smul (r : ℝ) (φ : ChainPreV c₀ hc₀) :
    preChainVBcf c₀ hc₀ (r • φ) = r • preChainVBcf c₀ hc₀ φ := by
  ext x
  simp only [preChainVBcf_apply, smul_apply, smul_eq_mul]
  rw [ChainPreV.chainPreVDeriv_smul r φ (Set.projIcc 0 1 zero_le_one x).2]
  ring

private def preChainVToLp : ChainPreV c₀ hc₀ →ₗᵢ[ℝ] WithLp 2 (L2Chain × ℝ) where
  toFun φ := WithLp.toLp 2
    (BoundedContinuousFunction.toLp 2 μ01 ℝ (preChainVBcf c₀ hc₀ φ), √c₀ * φ.eval 1)
  map_add' φ χ := by
    rw [WithLp.ext_iff]
    refine Prod.ext ?_ ?_
    · change BoundedContinuousFunction.toLp 2 μ01 ℝ (preChainVBcf c₀ hc₀ (φ + χ)) =
        BoundedContinuousFunction.toLp 2 μ01 ℝ (preChainVBcf c₀ hc₀ φ) +
          BoundedContinuousFunction.toLp 2 μ01 ℝ (preChainVBcf c₀ hc₀ χ)
      rw [preChainVBcf_add, map_add]
    · change √c₀ * (φ + χ).eval 1 = √c₀ * φ.eval 1 + √c₀ * χ.eval 1
      simp only [ChainPreV.eval_add]
      ring
  map_smul' r φ := by
    rw [WithLp.ext_iff]
    refine Prod.ext ?_ ?_
    · change BoundedContinuousFunction.toLp 2 μ01 ℝ (preChainVBcf c₀ hc₀ (r • φ)) =
        r • BoundedContinuousFunction.toLp 2 μ01 ℝ (preChainVBcf c₀ hc₀ φ)
      rw [preChainVBcf_smul, map_smul]
    · change √c₀ * (r • φ).eval 1 = r * (√c₀ * φ.eval 1)
      simp only [ChainPreV.eval_smul]
      ring
  norm_map' φ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hL2 : ‖BoundedContinuousFunction.toLp 2 μ01 ℝ (preChainVBcf c₀ hc₀ φ)‖ ^ 2 =
        ∫ x in Set.Ioo (0 : ℝ) 1, x * (chainPreVDeriv φ x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, BoundedContinuousFunction.inner_toLp]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hmem : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
      rw [preChainVBcf_apply, Set.projIcc_of_mem zero_le_one hmem, conj_trivial]
      calc (√x * chainPreVDeriv φ x) * (√x * chainPreVDeriv φ x)
          = (√x * √x) * (chainPreVDeriv φ x) ^ 2 := by ring
        _ = x * (chainPreVDeriv φ x) ^ 2 := by rw [Real.mul_self_sqrt hx.1.le]
    have htr : ‖√c₀ * φ.eval 1‖ ^ 2 = c₀ * (φ.eval 1) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      calc (√c₀ * φ.eval 1) ^ 2 = (√c₀) ^ 2 * (φ.eval 1) ^ 2 := by ring
        _ = c₀ * (φ.eval 1) ^ 2 := by rw [Real.sq_sqrt hc₀.le]
    change ‖BoundedContinuousFunction.toLp 2 μ01 ℝ (preChainVBcf c₀ hc₀ φ)‖ ^ 2 +
        ‖√c₀ * φ.eval 1‖ ^ 2 = ‖φ‖ ^ 2
    rw [hL2, htr, ChainPreV.norm_sq_eq]

theorem norm_toLp_le_sup_Ioo {f : ℝ →ᵇ ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f x| ≤ M) :
    ‖BoundedContinuousFunction.toLp 2 μ01 ℝ f‖ ≤ M := by
  refine (sq_le_sq₀ (norm_nonneg _) hM).mp ?_
  rw [← real_inner_self_eq_norm_sq, BoundedContinuousFunction.inner_toLp]
  have hint_ff : IntegrableOn (fun x ↦ f x * f x) (Set.Ioo (0 : ℝ) 1) volume :=
    ((f.continuous.mul f.continuous).continuousOn.integrableOn_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hint : ∫ x in Set.Ioo (0 : ℝ) 1, f x * f x ≤ ∫ _ in Set.Ioo (0 : ℝ) 1, M ^ 2 := by
    refine setIntegral_mono_on hint_ff
      (integrableOn_const (hs := by rw [Real.volume_Ioo]; norm_num)) measurableSet_Ioo
      fun x hx ↦ ?_
    have hfx : |f x| ≤ M := hf x hx
    rw [show f x * f x = |f x| ^ 2 by rw [sq_abs]; ring]
    exact pow_le_pow_left₀ (abs_nonneg _) hfx 2
  refine hint.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo]
  norm_num

private theorem exists_smooth_approx_to_bcf (g : ℝ →ᵇ ℝ) (a₀ ε : ℝ) (hε : 0 < ε) :
    ∃ φ : ChainPreV c₀ hc₀,
      ‖BoundedContinuousFunction.toLp 2 μ01 ℝ (preChainVBcf c₀ hc₀ φ) -
        BoundedContinuousFunction.toLp 2 μ01 ℝ g‖ < ε ∧ √c₀ * φ.eval 1 = a₀ := by
  have hε2 : 0 < ε / 2 := by positivity
  let M : ℝ := ‖g‖ + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min (1 / 8) ((ε / (2 * M)) ^ 2 / 4)
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ18 : δ ≤ 1 / 8 := min_le_left _ _
  have hδeps : 2 * δ * M ^ 2 < (ε / 2) ^ 2 := by
    have hle : δ ≤ (ε / (2 * M)) ^ 2 / 4 := min_le_right _ _
    have hmul : 2 * δ * M ^ 2 ≤ (ε / 2) ^ 2 / 2 := by
      have hm2 : 0 ≤ M ^ 2 := sq_nonneg M
      calc 2 * δ * M ^ 2 ≤ 2 * ((ε / (2 * M)) ^ 2 / 4) * M ^ 2 := by gcongr
        _ = (ε / 2) ^ 2 / 2 := by field_simp [hM.ne']; norm_num
    linarith [sq_pos_of_pos hε2]
  let χ : ℝ → ℝ := fun t ↦ max 0 (min 1 ((t - δ) / δ))
  let h : ℝ → ℝ := fun t ↦ χ t * g t / √(max t δ)
  have hh_cont : Continuous h := by
    have hsqrt_ne : ∀ t : ℝ, √(max t δ) ≠ 0 := fun t ↦
      ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hδpos (le_max_right t δ)))
    have h1 : Continuous χ := continuous_const.max (continuous_const.min
      ((continuous_id.sub continuous_const).div_const δ))
    exact (h1.mul g.continuous).div (Real.continuous_sqrt.comp (continuous_id.max continuous_const))
      hsqrt_ne
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 h hh_cont.continuousOn (ε / 2) hε2
  let F : ℝ → ℝ := fun t ↦ a₀ / √c₀ +
    (∑ i ∈ P.support, P.coeff i / ((i : ℝ) + 1) * t ^ (i + 1)) -
    (∑ i ∈ P.support, P.coeff i / ((i : ℝ) + 1) * (1 : ℝ) ^ (i + 1))
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F := by
    refine ((contDiff_const.add (ContDiff.sum fun i _ ↦ ?_)).sub contDiff_const)
    exact contDiff_const.mul (contDiff_id.pow _)
  have hF1 : F 1 = a₀ / √c₀ := by simp [F]
  have hFderiv : ∀ t : ℝ, HasDerivAt F (P.eval t) t := fun t ↦ by
    have hsum : HasDerivAt (fun s : ℝ ↦ ∑ i ∈ P.support, P.coeff i / ((i : ℝ) + 1) * s ^ (i + 1))
        (∑ i ∈ P.support, P.coeff i * t ^ i) t := by
      have hterm : ∀ i ∈ P.support, HasDerivAt
          (fun s : ℝ ↦ P.coeff i / ((i : ℝ) + 1) * s ^ (i + 1)) (P.coeff i * t ^ i) t := by
        intro i _
        have hd := (hasDerivAt_pow (i + 1) t).const_mul (P.coeff i / ((i : ℝ) + 1))
        convert hd using 1
        have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hi]
      exact HasDerivAt.fun_sum hterm
    have hF' : HasDerivAt F (∑ i ∈ P.support, P.coeff i * t ^ i) t := by
      simpa [F] using (hsum.const_add (a₀ / √c₀)).sub_const
        (∑ i ∈ P.support, P.coeff i / ((i : ℝ) + 1) * (1 : ℝ) ^ (i + 1))
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact hF'
  let φ : ChainPreV c₀ hc₀ := ChainPreV.ofSmooth c₀ hc₀ F hF_smooth
  refine ⟨φ, ?_, ?_⟩
  · let hBcf : ℝ →ᵇ ℝ := preChainVBcf c₀ hc₀ φ
    let cutBcf : ℝ →ᵇ ℝ :=
      { toFun := fun t ↦ χ (Set.projIcc 0 1 zero_le_one t) * g (Set.projIcc 0 1 zero_le_one t)
        continuous_toFun := by
          have hproj : Continuous fun t : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) :=
            continuous_subtype_val.comp continuous_projIcc
          have h1 : Continuous χ := continuous_const.max (continuous_const.min
            ((continuous_id.sub continuous_const).div_const δ))
          exact (h1.comp hproj).mul (g.continuous.comp hproj)
        map_bounded' := by
          refine ⟨2 * ‖g‖, fun u v ↦ ?_⟩
          have hχbd : ∀ z : ℝ, |χ z| ≤ 1 := fun z ↦ by
            dsimp [χ]; rw [abs_le]
            exact ⟨by linarith [le_max_left (0 : ℝ) (min 1 ((z - δ) / δ))],
              max_le zero_le_one (min_le_left _ _)⟩
          have hu : |χ (Set.projIcc 0 1 zero_le_one u) * g (Set.projIcc 0 1 zero_le_one u)| ≤
              ‖g‖ := by
            rw [abs_mul]
            exact (mul_le_mul (hχbd _) (g.norm_coe_le_norm _) (abs_nonneg _) zero_le_one).trans_eq
              (one_mul _)
          have hv : |χ (Set.projIcc 0 1 zero_le_one v) * g (Set.projIcc 0 1 zero_le_one v)| ≤
              ‖g‖ := by
            rw [abs_mul]
            exact (mul_le_mul (hχbd _) (g.norm_coe_le_norm _) (abs_nonneg _) zero_le_one).trans_eq
              (one_mul _)
          rw [Real.dist_eq]
          linarith [abs_sub (χ (Set.projIcc 0 1 zero_le_one u) * g (Set.projIcc 0 1 zero_le_one u))
            (χ (Set.projIcc 0 1 zero_le_one v) * g (Set.projIcc 0 1 zero_le_one v))] }
    have h1 : ‖BoundedContinuousFunction.toLp 2 μ01 ℝ hBcf -
        BoundedContinuousFunction.toLp 2 μ01 ℝ cutBcf‖ < ε / 2 := by
      rw [← map_sub]
      have h_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(hBcf - cutBcf) t| < ε / 2 := fun t ht ↦ by
        simp only [sub_apply, hBcf, preChainVBcf_apply,
          Set.projIcc_of_mem zero_le_one ht, cutBcf, BoundedContinuousFunction.coe_mk]
        rw [ChainPreV.chainPreVDeriv_ofSmooth F hF_smooth ht, (hFderiv t).deriv]
        rcases le_total δ t with hle | hlt
        · have hmax : max t δ = t := max_eq_left hle
          have hχg : χ t * g t = √t * h t := by
            have hsqt_pos : 0 < √t := Real.sqrt_pos.mpr (lt_of_lt_of_le hδpos hle)
            dsimp [h]
            rw [hmax, mul_div_cancel₀ _ hsqt_pos.ne']
          rw [hχg, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)]
          have hsqt : √t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht.2
          calc √t * |P.eval t - h t| ≤ 1 * |P.eval t - h t| := by gcongr
            _ = |P.eval t - h t| := one_mul _
            _ < ε / 2 := by simpa [sub_eq_add_neg, abs_sub_comm] using hP t ht
        · have hχ0 : χ t = 0 := by
            dsimp [χ]
            exact max_eq_left (min_le_of_right_le
              (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt) hδpos.le))
          have hh0 : h t = 0 := by simp [h, hχ0]
          have hPt := hP t ht
          rw [hh0, sub_zero] at hPt
          rw [hχ0, zero_mul, sub_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)]
          have hsqt : √t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht.2
          calc √t * |P.eval t| ≤ 1 * |P.eval t| := by gcongr
            _ = |P.eval t| := one_mul _
            _ < ε / 2 := hPt
      obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr zero_le_one) (hBcf - cutBcf).continuous.abs.continuousOn
      have hM0nn : 0 ≤ |(hBcf - cutBcf) t0| := abs_nonneg _
      have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |(hBcf - cutBcf) t| ≤ |(hBcf - cutBcf) t0| :=
        fun t ht ↦ hmax (Set.Ioo_subset_Icc_self ht)
      exact (norm_toLp_le_sup_Ioo hM0nn hbound).trans_lt (h_le t0 ht0)
    have h2 : ‖BoundedContinuousFunction.toLp 2 μ01 ℝ cutBcf -
        BoundedContinuousFunction.toLp 2 μ01 ℝ g‖ < ε / 2 := by
      refine (sq_lt_sq₀ (norm_nonneg _) hε2.le).mp ?_
      rw [← map_sub, ← real_inner_self_eq_norm_sq, BoundedContinuousFunction.inner_toLp]
      have hbound : ∫ t in Set.Ioo (0 : ℝ) 1, (cutBcf - g) t * (cutBcf - g) t ≤
          2 * δ * M ^ 2 := by
        have h_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (cutBcf - g) t * (cutBcf - g) t ≤
            (Set.Ioo (0 : ℝ) (2 * δ)).indicator (fun _ ↦ M ^ 2) t := fun t ht ↦ by
          simp only [sub_apply, cutBcf, BoundedContinuousFunction.coe_mk,
            Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self ht)]
          by_cases ht2 : t < 2 * δ
          · rw [Set.indicator_of_mem (show t ∈ Set.Ioo (0 : ℝ) (2 * δ) from ⟨ht.1, ht2⟩)]
            have habs : |χ t * g t - g t| ≤ M := by
              rw [show χ t * g t - g t = (χ t - 1) * g t by ring, abs_mul]
              have hχ01 : 0 ≤ χ t ∧ χ t ≤ 1 :=
                ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
              have hχ1 : |χ t - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
              calc |χ t - 1| * |g t| ≤ 1 * ‖g‖ :=
                    mul_le_mul hχ1 (g.norm_coe_le_norm _) (abs_nonneg _) zero_le_one
                _ = ‖g‖ := one_mul _
                _ ≤ M := by linarith
            calc (χ t * g t - g t) * (χ t * g t - g t) = |χ t * g t - g t| ^ 2 := by
                  rw [sq_abs]; ring
              _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          · have hge : 1 ≤ (t - δ) / δ := by rw [le_div_iff₀ hδpos]; linarith [not_lt.mp ht2]
            have hχ1 : χ t = 1 := by
              dsimp [χ]; rw [min_eq_left hge]; exact max_eq_right zero_le_one
            rw [Set.indicator_of_notMem
                (show t ∉ Set.Ioo (0 : ℝ) (2 * δ) from fun hmem ↦ ht2 hmem.2),
              hχ1, one_mul, sub_self, mul_zero]
        have hint_cut : IntegrableOn (fun t ↦ (cutBcf - g) t * (cutBcf - g) t)
            (Set.Ioo (0 : ℝ) 1) volume :=
          (((cutBcf - g).continuous.mul
            (cutBcf - g).continuous).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
        have hint_ind : IntegrableOn
            (fun t ↦ (Set.Ioo (0 : ℝ) (2 * δ)).indicator (fun _ ↦ M ^ 2) t)
            (Set.Ioo (0 : ℝ) 1) volume :=
          (integrableOn_const (hs := by
            rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).indicator measurableSet_Ioo
        refine (setIntegral_mono_on hint_cut hint_ind measurableSet_Ioo h_le).trans ?_
        rw [setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
          Measure.real_def]
        have hsub : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (0 : ℝ) (2 * δ) = Set.Ioo (0 : ℝ) (2 * δ) :=
          Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right (by linarith))
        rw [hsub, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]
      exact hbound.trans_lt hδeps
    calc ‖BoundedContinuousFunction.toLp 2 μ01 ℝ hBcf - BoundedContinuousFunction.toLp 2 μ01 ℝ g‖
        ≤ ‖BoundedContinuousFunction.toLp 2 μ01 ℝ hBcf -
            BoundedContinuousFunction.toLp 2 μ01 ℝ cutBcf‖ +
          ‖BoundedContinuousFunction.toLp 2 μ01 ℝ cutBcf -
            BoundedContinuousFunction.toLp 2 μ01 ℝ g‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  · rw [ChainPreV.eval_ofSmooth F hF_smooth (Set.right_mem_Icc.mpr zero_le_one), hF1]
    field_simp [hc₀.ne']

private theorem denseRange_preChainVToLp : DenseRange (preChainVToLp c₀ hc₀) := by
  rw [Metric.denseRange_iff]
  rintro x ε hε
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨g, hg⟩ := (BoundedContinuousFunction.toLp_denseRange (E := ℝ) (𝕜 := ℝ) (μ := μ01)
    (p := 2) (by norm_num)).exists_dist_lt x.fst hε2
  obtain ⟨φ, hφ1, hφ2⟩ := exists_smooth_approx_to_bcf c₀ hc₀ g x.snd (ε / 2) hε2
  refine ⟨φ, ?_⟩
  have hdist_fst : dist (BoundedContinuousFunction.toLp 2 μ01 ℝ (preChainVBcf c₀ hc₀ φ))
      x.fst < ε := by
    calc dist (BoundedContinuousFunction.toLp 2 μ01 ℝ (preChainVBcf c₀ hc₀ φ)) x.fst
        ≤ dist (BoundedContinuousFunction.toLp 2 μ01 ℝ (preChainVBcf c₀ hc₀ φ))
            (BoundedContinuousFunction.toLp 2 μ01 ℝ g) +
          dist (BoundedContinuousFunction.toLp 2 μ01 ℝ g) x.fst := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hφ1) (by rwa [dist_comm])
      _ = ε := add_halves ε
  rw [dist_comm]
  change dist (preChainVToLp c₀ hc₀ φ) x < ε
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  have hsnd0 : (preChainVToLp c₀ hc₀ φ - x).snd = 0 := by
    change √c₀ * φ.eval 1 - x.snd = 0
    linarith [hφ2]
  have hfst_eq : (preChainVToLp c₀ hc₀ φ - x).fst =
      BoundedContinuousFunction.toLp 2 μ01 ℝ (preChainVBcf c₀ hc₀ φ) - x.fst := rfl
  rw [hsnd0, norm_zero, zero_pow (by norm_num), add_zero, Real.sqrt_sq (norm_nonneg _), hfst_eq,
    ← dist_eq_norm]
  exact hdist_fst

/-- Isometric equivalence `ChainV c₀ hc₀ ≃ₗᵢ[ℝ] WithLp 2 (L2Chain × ℝ)` identifying
`φ ∈ C^∞[0, 1]` with `(√x φ', √c₀ φ(1))`. -/
def chainVEquiv : ChainV c₀ hc₀ ≃ₗᵢ[ℝ] WithLp 2 (L2Chain × ℝ) :=
  let T : ChainV c₀ hc₀ →ₗᵢ[ℝ] WithLp 2 (L2Chain × ℝ) :=
    (preChainVToLp c₀ hc₀).fromCompletion
  have hdense : DenseRange T := by
    have hsub : Set.range (preChainVToLp c₀ hc₀) ⊆ Set.range T := by
      rintro _ ⟨φ, rfl⟩
      exact ⟨toChainV c₀ hc₀ φ, (preChainVToLp c₀ hc₀).fromCompletion_apply_coe φ⟩
    exact (denseRange_preChainVToLp c₀ hc₀).mono hsub
  have hclosed : IsClosed (Set.range T) := T.isometry.isClosedEmbedding.isClosed_range
  have hsurj : Function.Surjective T := by
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_range]
  LinearIsometryEquiv.ofSurjective T hsurj

/-- Evaluation of `chainVEquiv` on the dense smooth subspace `C^∞[0, 1]`. -/
theorem chainVEquiv_toChainV (φ : ChainPreV c₀ hc₀) :
    chainVEquiv c₀ hc₀ (toChainV c₀ hc₀ φ) =
      WithLp.toLp 2
        (BoundedContinuousFunction.toLp 2 μ01 ℝ (preChainVBcf c₀ hc₀ φ), √c₀ * φ.eval 1) := by
  unfold chainVEquiv toChainV
  change LinearIsometryEquiv.ofSurjective _ _ (φ : ChainV c₀ hc₀) = _
  rw [LinearIsometryEquiv.coe_ofSurjective]
  exact (preChainVToLp c₀ hc₀).fromCompletion_apply_coe φ

/-- Weighted spatial derivative operator $u \mapsto \sqrt{x}\,u_x$ from $V$ to $L^2(0, 1)$. -/
def chainVGrad : ChainV c₀ hc₀ →L[ℝ] L2Chain :=
  WithLp.fstL 2 ℝ L2Chain ℝ ∘L (chainVEquiv c₀ hc₀).toContinuousLinearEquiv

/-- Trolley trace functional $u \mapsto u(1)$ from $V$ to $\mathbb{R}$. -/
def chainVTrace : ChainV c₀ hc₀ →L[ℝ] ℝ :=
  (1 / √c₀) • (WithLp.sndL 2 ℝ L2Chain ℝ ∘L (chainVEquiv c₀ hc₀).toContinuousLinearEquiv)

private theorem chainVGrad_eq_fst (u : ChainV c₀ hc₀) :
    chainVGrad c₀ hc₀ u = (chainVEquiv c₀ hc₀ u).fst := by
  unfold chainVGrad
  rfl

private theorem chainVTrace_eq_snd (u : ChainV c₀ hc₀) :
    chainVTrace c₀ hc₀ u = (1 / √c₀) * (chainVEquiv c₀ hc₀ u).snd := by
  unfold chainVTrace
  rfl

@[simp]
theorem chainVGrad_toChainV (φ : ChainPreV c₀ hc₀) :
    chainVGrad c₀ hc₀ (toChainV c₀ hc₀ φ) =
      BoundedContinuousFunction.toLp 2 μ01 ℝ (preChainVBcf c₀ hc₀ φ) := by
  rw [chainVGrad_eq_fst, chainVEquiv_toChainV]
  rfl

/-- Almost-everywhere evaluation of `chainVGrad` on $\varphi \in C^\infty[0, 1]$. -/
theorem chainVGrad_toChainV_ae (φ : ChainPreV c₀ hc₀) :
    (chainVGrad c₀ hc₀ (toChainV c₀ hc₀ φ) : ℝ → ℝ) =ᵐ[μ01]
      fun x ↦ √x * chainPreVDeriv φ x := by
  rw [chainVGrad_toChainV]
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ01) (𝕜 := ℝ)
    (preChainVBcf c₀ hc₀ φ), ae_restrict_mem measurableSet_Ioo] with x hcoe hx
  rw [hcoe, preChainVBcf_apply, Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hx)]

@[simp]
theorem chainVTrace_toChainV (φ : ChainPreV c₀ hc₀) :
    chainVTrace c₀ hc₀ (toChainV c₀ hc₀ φ) = φ.eval 1 := by
  rw [chainVTrace_eq_snd, chainVEquiv_toChainV]
  change (1 / √c₀) * (√c₀ * φ.eval 1) = φ.eval 1
  field_simp [hc₀.ne']

/-- Decomposition $\|u\|_V^2 = \|\sqrt{x}\,u_x\|_{L^2}^2 + c_0\,u(1)^2$. -/
theorem norm_sq_chainV (u : ChainV c₀ hc₀) :
    ‖u‖ ^ 2 = ‖chainVGrad c₀ hc₀ u‖ ^ 2 + c₀ * (chainVTrace c₀ hc₀ u) ^ 2 := by
  rw [← (chainVEquiv c₀ hc₀).norm_map u, WithLp.prod_norm_sq_eq_of_L2, chainVGrad_eq_fst]
  have h2 : (chainVEquiv c₀ hc₀ u).snd = √c₀ * chainVTrace c₀ hc₀ u := by
    rw [chainVTrace_eq_snd]
    field_simp [hc₀.ne']
  rw [h2, Real.norm_eq_abs, sq_abs]
  congr 1
  calc (√c₀ * chainVTrace c₀ hc₀ u) ^ 2 = (√c₀) ^ 2 * (chainVTrace c₀ hc₀ u) ^ 2 := by ring
    _ = c₀ * (chainVTrace c₀ hc₀ u) ^ 2 := by rw [Real.sq_sqrt hc₀.le]

/-- Polarization formula for the inner product on `ChainV`. -/
theorem inner_chainV (u v : ChainV c₀ hc₀) :
    ⟪u, v⟫_ℝ = ⟪chainVGrad c₀ hc₀ u, chainVGrad c₀ hc₀ v⟫_ℝ +
      c₀ * chainVTrace c₀ hc₀ u * chainVTrace c₀ hc₀ v := by
  have h1 := norm_sq_chainV c₀ hc₀ (u + v)
  have h2 := norm_sq_chainV c₀ hc₀ (u - v)
  have hpol : ‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 = 4 * ⟪u, v⟫_ℝ := by
    simp only [← real_inner_self_eq_norm_sq, real_inner_add_add_self, real_inner_sub_sub_self]
    ring
  have hpolG : ‖chainVGrad c₀ hc₀ u + chainVGrad c₀ hc₀ v‖ ^ 2 -
      ‖chainVGrad c₀ hc₀ u - chainVGrad c₀ hc₀ v‖ ^ 2 =
      4 * ⟪chainVGrad c₀ hc₀ u, chainVGrad c₀ hc₀ v⟫_ℝ := by
    simp only [← real_inner_self_eq_norm_sq, real_inner_add_add_self, real_inner_sub_sub_self]
    ring
  rw [map_add, map_add] at h1
  rw [map_sub, map_sub] at h2
  linarith

/-- Squared phase-space norm \eqref{eq:normc0} on `ChainStateSpace`. -/
theorem norm_sq_chainStateSpace (z : ChainStateSpace c₀ hc₀) :
    ‖z‖ ^ 2 = ‖chainVGrad c₀ hc₀ z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 +
      c₀ * (chainVTrace c₀ hc₀ z.fst) ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, norm_sq_chainV c₀ hc₀ z.fst]
  ring

end ChainVEquiv

end Papers.arxiv_2609_14947
