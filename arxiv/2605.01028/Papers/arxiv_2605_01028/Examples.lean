module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David B. Hulak, Arthur F. Ramos, Ruy J. G.
   B. de Queiroz, "Stokes' Theorem for Smooth Singular Cubes in Lean 4: True Pullback, Bridges
   to mathlib4, and Chain-Level d^2=0", arXiv:2605.01028 (v1), https://arxiv.org/abs/2605.01028v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2605_01028.BoxForms
public import Papers.arxiv_2605_01028.Bridge
public import Papers.arxiv_2605_01028.CubicalChains
public import Papers.arxiv_2605_01028.SingularCubes
public import Papers.arxiv_2605_01028.Specializations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Concrete Instantiations: Polar Annulus, Box Subdivision, and 4D/5D/10D Stokes

Provides concrete, non-trivial instantiations of the singular-cube, cubical-chain, and smooth
box Stokes theorems from `Papers.arxiv_2605_01028`:

- **Polar annulus example**: the smooth singular $2$-cube `annulusCube` parametrizing an
  annulus $\sigma(r, \theta) = ((1 + r)\cos(2\pi\theta), (1 + r)\sin(2\pi\theta))$, the smooth
  differential $1$-form `annulusOneForm` ($\frac{1}{2}(x\,\mathrm{d}y - y\,\mathrm{d}x)$),
  verification that $\mathrm{d}\omega = \mathrm{d}x \wedge \mathrm{d}y$, exact pullback Jacobian
  $2\pi(1 + r)$, area value $3\pi$, and `annulus_singularStokes`.
- **Adjacent box subdivision**: concrete `CubicalBox 2` pair `unitSplitLeft`, `unitSplitRight`
  splitting $[0, 1]^2$ at $x_0 = \frac{1}{2}$, proof of `Adjacent unitSplitLeft unitSplitRight 0`,
  and instantiations of `shared_face_cancel`, `adjacent_boundary_simplifies`,
  `subdivision_stokes_equiv`, and `stokes_two_boxes`.
- **Higher-dimensional Stokes instantiations**: `boxStokes_4d`, `boxStokes_5d`, `boxStokes_10d`,
  `singularStokes_4d`, and `singularStokes_10d` on non-trivial smooth coordinate and differential
  forms and non-trivial smooth singular cubes.

Verified in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
no `sorry` or custom axioms.

## Main declarations

- **Polar annulus illustration**: `Papers.arxiv_2605_01028.annulusCube`,
  `Papers.arxiv_2605_01028.annulusCube_apply`, `Papers.arxiv_2605_01028.coordOneForm`,
  `Papers.arxiv_2605_01028.coordOneForm_def`, `Papers.arxiv_2605_01028.coordOneForm_apply`,
  `Papers.arxiv_2605_01028.annulusOneForm`, `Papers.arxiv_2605_01028.annulusOneForm_def`,
  `Papers.arxiv_2605_01028.annulusOneForm_apply`,
  `Papers.arxiv_2605_01028.annulusOneForm_contDiff`,
  `Papers.arxiv_2605_01028.annulusOneForm_ne_zero`,
  `Papers.arxiv_2605_01028.extDeriv_annulusOneForm_apply`,
  `Papers.arxiv_2605_01028.annulus_pullback_extDeriv`,
  `Papers.arxiv_2605_01028.annulus_integral_eq`,
  `Papers.arxiv_2605_01028.annulus_singularStokes`,
  `Papers.arxiv_2605_01028.annulus_boundary_integral_eq`.
- **Adjacent box subdivision**: `Papers.arxiv_2605_01028.unitSplitLeft`,
  `Papers.arxiv_2605_01028.unitSplitLeft_lo`, `Papers.arxiv_2605_01028.unitSplitLeft_hi`,
  `Papers.arxiv_2605_01028.unitSplitRight`, `Papers.arxiv_2605_01028.unitSplitRight_lo`,
  `Papers.arxiv_2605_01028.unitSplitRight_hi`, `Papers.arxiv_2605_01028.unitSplit_adjacent`,
  `Papers.arxiv_2605_01028.unitSplit_shared_face_cancel`,
  `Papers.arxiv_2605_01028.unitSplit_adjacent_boundary_simplifies`,
  `Papers.arxiv_2605_01028.unitSplit_subdivision_stokes`,
  `Papers.arxiv_2605_01028.unitSplit_stokes_two_boxes`.
- **4D / 5D / 10D Stokes instantiations**: `Papers.arxiv_2605_01028.demoCoordForm`,
  `Papers.arxiv_2605_01028.demoCoordForm_def`, `Papers.arxiv_2605_01028.demoCoordForm_apply`,
  `Papers.arxiv_2605_01028.demoCoordForm_isSmooth`,
  `Papers.arxiv_2605_01028.demoCoordForm_ne_zero`,
  `Papers.arxiv_2605_01028.demoSingularCube`,
  `Papers.arxiv_2605_01028.demoSingularCube_apply`,
  `Papers.arxiv_2605_01028.dxPrefix`, `Papers.arxiv_2605_01028.dxPrefix_apply`,
  `Papers.arxiv_2605_01028.dxPrefix_apply_basis`, `Papers.arxiv_2605_01028.dxPrefix_ne_zero`,
  `Papers.arxiv_2605_01028.demoDiffForm`, `Papers.arxiv_2605_01028.demoDiffForm_def`,
  `Papers.arxiv_2605_01028.demoDiffForm_apply`,
  `Papers.arxiv_2605_01028.demoDiffForm_contDiff`,
  `Papers.arxiv_2605_01028.demoDiffForm_ne_zero`,
  `Papers.arxiv_2605_01028.extDeriv_demoDiffForm_apply_zero_basis`,
  `Papers.arxiv_2605_01028.extDeriv_demoDiffForm_ne_zero`,
  `Papers.arxiv_2605_01028.boxStokes_4d`, `Papers.arxiv_2605_01028.boxStokes_5d`,
  `Papers.arxiv_2605_01028.boxStokes_10d`, `Papers.arxiv_2605_01028.singularStokes_4d`,
  `Papers.arxiv_2605_01028.singularStokes_10d`.

## Source correspondence

Covers the Section 2.4 polar annulus illustration and the Section 2.4 / Section 11.1 `Demo`
4D/5D/10D instantiations of `main.tex` (`arXiv:2605.01028v1`),
together with concrete instantiations of the Section 7.1 two-box subdivision interface.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_01028

open scoped ContDiff

/-! ### 1. Non-Axis-Aligned Polar Annulus Illustration (Section 2.4) -/

/-- Polar parametrization $\sigma(r, \theta) = ((1 + r)\cos(2\pi\theta), (1 + r)\sin(2\pi\theta))$
of the annulus $[1, 2] \times S^1$ as a smooth singular $2$-cube in $\mathbb{R}^2$. -/
noncomputable def annulusCube : SmoothSingularCube 2 2 where
  toFun t :=
    ![(1 + t 0) * Real.cos (2 * Real.pi * t 1), (1 + t 0) * Real.sin (2 * Real.pi * t 1)]
  smooth := by
    rw [contDiff_pi]
    intro i
    have hr : ContDiff ℝ ∞ (fun t : Fin 2 → ℝ ↦ 1 + t 0) :=
      contDiff_const.add
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).contDiff
    have htheta : ContDiff ℝ ∞ (fun t : Fin 2 → ℝ ↦ 2 * Real.pi * t 1) :=
      contDiff_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).contDiff
    fin_cases i
    · exact hr.mul (Real.contDiff_cos.comp htheta)
    · exact hr.mul (Real.contDiff_sin.comp htheta)

/-- Evaluation of `annulusCube.toFun`. -/
@[simp]
theorem annulusCube_apply (t : Fin 2 → ℝ) :
    annulusCube.toFun t =
      ![(1 + t 0) * Real.cos (2 * Real.pi * t 1), (1 + t 0) * Real.sin (2 * Real.pi * t 1)] := by
  rw [annulusCube.eq_def]

/-- Standard coordinate $1$-form $\mathrm{d}x_i$ on $\mathbb{R}^m$. -/
def coordOneForm {m : ℕ} (i : Fin m) : (Fin m → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin m → ℝ) ℝ (0 : Fin 1)
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i)

/-- Definitional unfolding of `coordOneForm`. -/
theorem coordOneForm_def {m : ℕ} (i : Fin m) :
    coordOneForm i =
      ContinuousAlternatingMap.ofSubsingleton ℝ (Fin m → ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i) :=
  coordOneForm.eq_def i

/-- Evaluation of `coordOneForm`. -/
@[simp]
theorem coordOneForm_apply {m : ℕ} (i : Fin m) (v : Fin 1 → (Fin m → ℝ)) :
    coordOneForm i v = v 0 i := by
  rw [coordOneForm_def]
  rfl

/-- The smooth differential $1$-form $\omega = \frac{1}{2}(x\,\mathrm{d}y - y\,\mathrm{d}x)$ on
$\mathbb{R}^2$. -/
noncomputable def annulusOneForm (x : Fin 2 → ℝ) : (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (x 0 • coordOneForm 1 - x 1 • coordOneForm 0)

/-- Definitional unfolding of `annulusOneForm`. -/
theorem annulusOneForm_def :
    annulusOneForm = fun x : Fin 2 → ℝ ↦
      (1 / 2 : ℝ) • (x 0 • coordOneForm 1 - x 1 • coordOneForm 0) :=
  funext annulusOneForm.eq_def

/-- Pointwise evaluation of `annulusOneForm`. -/
@[simp]
theorem annulusOneForm_apply (x : Fin 2 → ℝ) (v : Fin 1 → (Fin 2 → ℝ)) :
    annulusOneForm x v = (1 / 2 : ℝ) * (x 0 * v 0 1 - x 1 * v 0 0) := by
  rw [annulusOneForm_def]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    coordOneForm_apply, smul_eq_mul]

/-- `annulusOneForm` is globally $C^\infty$ on $\mathbb{R}^2$. -/
theorem annulusOneForm_contDiff : ContDiff ℝ ∞ annulusOneForm := by
  rw [annulusOneForm_def]
  have hx0 : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).contDiff
  have hx1 : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ x 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ x 0 • coordOneForm (m := 2) 1) :=
    hx0.smul (contDiff_const (c := coordOneForm (m := 2) 1))
  have h0 : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ x 1 • coordOneForm (m := 2) 0) :=
    hx1.smul (contDiff_const (c := coordOneForm (m := 2) 0))
  exact (contDiff_const (c := (1 / 2 : ℝ))).smul (h1.sub h0)

/-- `annulusOneForm` is non-zero at $(1, 0) \in \mathbb{R}^2$. -/
theorem annulusOneForm_ne_zero : annulusOneForm ![1, 0] ≠ 0 := by
  intro h
  have hv := congrFun (congrArg DFunLike.coe h) (fun _ ↦ ![0, 1])
  simp at hv

/-- The exterior derivative of `annulusOneForm` equals the standard area $2$-form
$\mathrm{d}x \wedge \mathrm{d}y$. -/
theorem extDeriv_annulusOneForm_apply (x : Fin 2 → ℝ) (v : Fin 2 → (Fin 2 → ℝ)) :
    extDeriv annulusOneForm x v = v 0 0 * v 1 1 - v 0 1 * v 1 0 := by
  have hdiff : DifferentiableAt ℝ annulusOneForm x :=
    (annulusOneForm_contDiff.differentiable (by simp)) x
  rw [extDeriv_apply hdiff v, Fin.sum_univ_two]
  have hfderiv (w : Fin 2 → ℝ) :
      fderiv ℝ (fun y : Fin 2 → ℝ ↦ annulusOneForm y (fun _ ↦ w)) x =
        ((1 / 2 : ℝ) * w 1) •
            ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0 -
          ((1 / 2 : ℝ) * w 0) •
            ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1 := by
    have hp0 :
        HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0)
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).hasFDerivAt
    have hp1 :
        HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1) x :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).hasFDerivAt
    have hfun :
        (fun y : Fin 2 → ℝ ↦ annulusOneForm y (fun _ ↦ w)) =
          fun y ↦ ((1 / 2 : ℝ) * w 1) * y 0 - ((1 / 2 : ℝ) * w 0) * y 1 := by
      ext y
      rw [annulusOneForm_apply]
      ring
    rw [hfun]
    exact ((hp0.const_mul ((1 / 2 : ℝ) * w 1)).sub (hp1.const_mul ((1 / 2 : ℝ) * w 0))).fderiv
  have hrm0 : (0 : Fin 2).removeNth v = fun _ ↦ v 1 := by
    ext k j
    rw [Fin.fin_one_eq_zero k]
    rfl
  have hrm1 : (1 : Fin 2).removeNth v = fun _ ↦ v 0 := by
    ext k j
    rw [Fin.fin_one_eq_zero k]
    rfl
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, hrm0, hrm1,
    hfderiv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- Exact Fréchet derivative of `annulusCube.toFun` at `t : Fin 2 → ℝ`. -/
private theorem hasFDerivAt_annulusCube (t : Fin 2 → ℝ) :
    HasFDerivAt annulusCube.toFun
      (ContinuousLinearMap.pi
        ![Real.cos (2 * Real.pi * t 1) •
              ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0 +
            (-((1 + t 0) * (Real.sin (2 * Real.pi * t 1) * (2 * Real.pi)))) •
              ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1,
          Real.sin (2 * Real.pi * t 1) •
              ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0 +
            ((1 + t 0) * (Real.cos (2 * Real.pi * t 1) * (2 * Real.pi))) •
              ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1])
      t := by
  have htoFun :
      annulusCube.toFun = fun s : Fin 2 → ℝ ↦
        ![(1 + s 0) * Real.cos (2 * Real.pi * s 1), (1 + s 0) * Real.sin (2 * Real.pi * s 1)] :=
    funext annulusCube_apply
  rw [htoFun]
  have hp0 :
      HasFDerivAt (fun s : Fin 2 → ℝ ↦ 1 + s 0)
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) t :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).hasFDerivAt.const_add 1
  have hp1 :
      HasFDerivAt (fun s : Fin 2 → ℝ ↦ 2 * Real.pi * s 1)
        ((2 * Real.pi) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1) t :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).hasFDerivAt.const_mul
      (2 * Real.pi)
  have hcos :
      HasFDerivAt (Real.cos ∘ fun s : Fin 2 → ℝ ↦ 2 * Real.pi * s 1)
        ((-Real.sin (2 * Real.pi * t 1)) •
          ((2 * Real.pi) •
            ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1)) t :=
    (Real.hasDerivAt_cos (2 * Real.pi * t 1)).comp_hasFDerivAt t hp1
  have hsin :
      HasFDerivAt (Real.sin ∘ fun s : Fin 2 → ℝ ↦ 2 * Real.pi * s 1)
        ((Real.cos (2 * Real.pi * t 1)) •
          ((2 * Real.pi) •
            ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1)) t :=
    (Real.hasDerivAt_sin (2 * Real.pi * t 1)).comp_hasFDerivAt t hp1
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i
  · exact (hp0.mul hcos).congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
  · exact (hp0.mul hsin).congr_fderiv (by ext v; simp [smul_eq_mul]; ring)

/-- The pullback integrand of $\mathrm{d}(\text{annulusOneForm})$ along `annulusCube` equals the
polar Jacobian $2\pi(1 + r)$. -/
theorem annulus_pullback_extDeriv (t : Fin 2 → ℝ) :
    pullbackForm annulusCube (fun y ↦ extDeriv annulusOneForm y) t (fun j ↦ Pi.single j 1) =
      2 * Real.pi * (1 + t 0) := by
  rw [pullbackForm_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    extDeriv_annulusOneForm_apply, (hasFDerivAt_annulusCube t).fderiv]
  simp only [Function.comp_apply, ContinuousLinearMap.pi_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  simp only [Pi.single_apply, Fin.one_eq_zero_iff, Fin.isValue]
  have htrig : Real.cos (2 * Real.pi * t 1) ^ 2 + Real.sin (2 * Real.pi * t 1) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (2 * Real.pi * t 1)
  calc
    (Real.cos (2 * Real.pi * t 1) * 1 +
          -((1 + t 0) * (Real.sin (2 * Real.pi * t 1) * (2 * Real.pi))) * 0) *
        (Real.sin (2 * Real.pi * t 1) * 0 +
          (1 + t 0) * (Real.cos (2 * Real.pi * t 1) * (2 * Real.pi)) * 1) -
      (Real.sin (2 * Real.pi * t 1) * 1 +
          (1 + t 0) * (Real.cos (2 * Real.pi * t 1) * (2 * Real.pi)) * 0) *
        (Real.cos (2 * Real.pi * t 1) * 0 +
          -((1 + t 0) * (Real.sin (2 * Real.pi * t 1) * (2 * Real.pi))) * 1)
      = 2 * Real.pi * (1 + t 0) *
          (Real.cos (2 * Real.pi * t 1) ^ 2 + Real.sin (2 * Real.pi * t 1) ^ 2) := by ring
    _ = 2 * Real.pi * (1 + t 0) := by rw [htrig, mul_one]

/-- Exact value of the interior integral $\int_{\text{annulusCube}} \mathrm{d}\omega = 3\pi$. -/
theorem annulus_integral_eq :
    integrateForm annulusCube (fun y ↦ extDeriv annulusOneForm y) = 3 * Real.pi := by
  rw [integrateForm_def]
  have hcongr :
      (∫ x in Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)),
          pullbackForm annulusCube (fun y ↦ extDeriv annulusOneForm y) x
            (fun j ↦ Pi.single j 1)) =
        ∫ x in Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)),
          (2 * Real.pi * (1 + x 0)) * (1 : ℝ) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [annulus_pullback_extDeriv x, mul_one]
  rw [hcongr]
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.volume_preserving_finTwoArrow ℝ
  have hpre :
      e ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) =
        Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext x
    simp [e, MeasurableEquiv.finTwoArrow, Pi.le_def, Fin.forall_fin_two]
  have hprod :
      (∫ x in Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)),
          (2 * Real.pi * (1 + x 0)) * (1 : ℝ)) =
        ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
          (2 * Real.pi * (1 + p.1)) * (1 : ℝ) := by
    rw [← hpre]
    exact he.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × ℝ ↦ (2 * Real.pi * (1 + p.1)) * (1 : ℝ))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  rw [hprod, MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
  rw [MeasureTheory.setIntegral_prod_mul (f := fun r : ℝ ↦ 2 * Real.pi * (1 + r))
    (g := fun _ : ℝ ↦ (1 : ℝ)) (s := Set.Icc (0 : ℝ) 1) (t := Set.Icc (0 : ℝ) 1)]
  have hr :
      (∫ r in Set.Icc (0 : ℝ) 1, 2 * Real.pi * (1 + r)) = 3 * Real.pi := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hint :
        (∫ r in (0 : ℝ)..1, 2 * Real.pi * (1 + r)) =
          (2 * Real.pi * 1 + Real.pi * (1 * 1)) - (2 * Real.pi * 0 + Real.pi * (0 * 0)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r ↦ 2 * Real.pi * r + Real.pi * (r * r))
        (fun r _ ↦ ?_)
        ((continuous_const.mul (continuous_const.add continuous_id)).intervalIntegrable 0 1)
      have hr1 := (hasDerivAt_id r).const_mul (2 * Real.pi)
      have hr2 := ((hasDerivAt_id r).mul (hasDerivAt_id r)).const_mul Real.pi
      exact (hr1.add hr2).congr_deriv (by simp; ring)
    rw [hint]
    ring
  have htheta : (∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ)) = 1 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [hr, htheta, mul_one]

/-- Singular Stokes' theorem instantiated on the non-axis-aligned polar annulus `annulusCube`
and `annulusOneForm`. -/
theorem annulus_singularStokes :
    integrateForm annulusCube (fun y ↦ extDeriv annulusOneForm y) =
      ∑ i : Fin 2, (-1 : ℝ) ^ (i : ℕ) *
        (integrateForm (singularFace annulusCube i 1) annulusOneForm -
          integrateForm (singularFace annulusCube i 0) annulusOneForm) :=
  singularStokes annulusCube annulusOneForm annulusOneForm_contDiff

/-- The alternating sum of the four singular-face pullback integrals of `annulusOneForm` over
`annulusCube` equals $3\pi$. -/
theorem annulus_boundary_integral_eq :
    (∑ i : Fin 2, (-1 : ℝ) ^ (i : ℕ) *
        (integrateForm (singularFace annulusCube i 1) annulusOneForm -
          integrateForm (singularFace annulusCube i 0) annulusOneForm)) =
      3 * Real.pi :=
  annulus_singularStokes.symm.trans annulus_integral_eq

/-! ### 2. Non-Trivial Adjacent Cubical Boxes and Shared-Face Cancellation (Section 7.1) -/

/-- Left half $[0, \frac{1}{2}] \times [0, 1]$ of the unit square $[0, 1]^2$. -/
noncomputable def unitSplitLeft : CubicalBox 2 where
  lo := ![0, 0]
  hi := ![1 / 2, 1]
  hle i := by
    fin_cases i <;> norm_num

/-- Lower coordinate bounds of `unitSplitLeft`. -/
@[simp]
theorem unitSplitLeft_lo : unitSplitLeft.lo = ![0, 0] := by
  rw [unitSplitLeft.eq_def]

/-- Upper coordinate bounds of `unitSplitLeft`. -/
@[simp]
theorem unitSplitLeft_hi : unitSplitLeft.hi = ![1 / 2, 1] := by
  rw [unitSplitLeft.eq_def]

/-- Right half $[\frac{1}{2}, 1] \times [0, 1]$ of the unit square $[0, 1]^2$. -/
noncomputable def unitSplitRight : CubicalBox 2 where
  lo := ![1 / 2, 0]
  hi := ![1, 1]
  hle i := by
    fin_cases i <;> norm_num

/-- Lower coordinate bounds of `unitSplitRight`. -/
@[simp]
theorem unitSplitRight_lo : unitSplitRight.lo = ![1 / 2, 0] := by
  rw [unitSplitRight.eq_def]

/-- Upper coordinate bounds of `unitSplitRight`. -/
@[simp]
theorem unitSplitRight_hi : unitSplitRight.hi = ![1, 1] := by
  rw [unitSplitRight.eq_def]

/-- `unitSplitLeft` and `unitSplitRight` are adjacent along coordinate direction `0` at
$x_0 = \frac{1}{2}$. -/
theorem unitSplit_adjacent : Adjacent unitSplitLeft unitSplitRight 0 := by
  rw [adjacent_iff, unitSplitLeft_hi, unitSplitRight_lo, unitSplitLeft_lo, unitSplitRight_hi]
  refine ⟨rfl, fun j hj ↦ ?_⟩
  fin_cases j
  · exact absurd rfl hj
  · exact ⟨rfl, rfl⟩

/-- Shared-face cancellation instantiated on `unitSplitLeft` and `unitSplitRight`. -/
theorem unitSplit_shared_face_cancel (omega : CoordNForm 1) :
    (∫ x in Set.Icc (unitSplitLeft.lo ∘ Fin.succAbove 0) (unitSplitLeft.hi ∘ Fin.succAbove 0),
        signedCoeff omega 0 (Fin.insertNth 0 (unitSplitLeft.hi 0) x)) =
      ∫ x in Set.Icc (unitSplitRight.lo ∘ Fin.succAbove 0)
          (unitSplitRight.hi ∘ Fin.succAbove 0),
        signedCoeff omega 0 (Fin.insertNth 0 (unitSplitRight.lo 0) x) :=
  shared_face_cancel unitSplitLeft unitSplitRight 0 unitSplit_adjacent omega

/-- Boundary simplification in direction `0` instantiated on `unitSplitLeft` and
`unitSplitRight`. -/
theorem unitSplit_adjacent_boundary_simplifies (omega : CoordNForm 1) :
    (boxFaceIntegral omega unitSplitLeft 0 true - boxFaceIntegral omega unitSplitLeft 0 false) +
        (boxFaceIntegral omega unitSplitRight 0 true -
          boxFaceIntegral omega unitSplitRight 0 false) =
      boxFaceIntegral omega unitSplitRight 0 true - boxFaceIntegral omega unitSplitLeft 0 false :=
  adjacent_boundary_simplifies unitSplitLeft unitSplitRight 0 unitSplit_adjacent omega

/-- Two-box Stokes additivity instantiated on `unitSplitLeft`, `unitSplitRight`, and the smooth
coordinate $1$-form `toCoordNForm annulusOneForm`. -/
theorem unitSplit_subdivision_stokes :
    boxIntegral (extDerivCoord (toCoordNForm annulusOneForm)) unitSplitLeft.lo unitSplitLeft.hi +
        boxIntegral (extDerivCoord (toCoordNForm annulusOneForm))
          unitSplitRight.lo unitSplitRight.hi =
      bdryIntegral (toCoordNForm annulusOneForm) unitSplitLeft.lo unitSplitLeft.hi +
        bdryIntegral (toCoordNForm annulusOneForm) unitSplitRight.lo unitSplitRight.hi :=
  subdivision_stokes_equiv unitSplitLeft unitSplitRight (toCoordNForm annulusOneForm)
    (toCoordNForm_isSmooth annulusOneForm annulusOneForm_contDiff)

/-- Chain-level two-box Stokes instantiation on `unitSplitLeft`, `unitSplitRight`, and
`toCoordNForm annulusOneForm`. -/
theorem unitSplit_stokes_two_boxes :
    integrateExterior
        (Finsupp.single unitSplitLeft (1 : ℤ) + Finsupp.single unitSplitRight (1 : ℤ))
        (toCoordNForm annulusOneForm) =
      integrateBdry
        (Finsupp.single unitSplitLeft (1 : ℤ) + Finsupp.single unitSplitRight (1 : ℤ))
        (toCoordNForm annulusOneForm) :=
  stokes_two_boxes unitSplitLeft unitSplitRight (toCoordNForm annulusOneForm)
    (toCoordNForm_isSmooth annulusOneForm annulusOneForm_contDiff)

/-! ### 3. Higher-Dimensional Stokes Instantiations (`Demo.lean`, 4D / 5D / 10D) -/

/-- A concrete non-trivial coordinate $n$-form on $\mathbb{R}^{n+1}$ with nonlinear polynomial
coefficients $\omega_i(x) = (i + 1)x_i + x_i^2$. -/
def demoCoordForm (n : ℕ) : CoordNForm n :=
  fun (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) ↦ (((i : ℕ) : ℝ) + 1) * x i + x i ^ 2

/-- Definitional unfolding of `demoCoordForm`. -/
theorem demoCoordForm_def (n : ℕ) :
    demoCoordForm n =
      fun (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) ↦ (((i : ℕ) : ℝ) + 1) * x i + x i ^ 2 :=
  funext fun i ↦ funext fun x ↦ demoCoordForm.eq_def n i x

/-- Evaluation of `demoCoordForm`. -/
@[simp]
theorem demoCoordForm_apply (n : ℕ) (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    demoCoordForm n i x = (((i : ℕ) : ℝ) + 1) * x i + x i ^ 2 := by
  rw [demoCoordForm_def]

/-- `demoCoordForm n` is globally $C^\infty$ for every dimension parameter `n`. -/
theorem demoCoordForm_isSmooth (n : ℕ) : IsSmooth (demoCoordForm n) := by
  rw [isSmooth_iff]
  intro i
  rw [demoCoordForm_def]
  have hproj : ContDiff ℝ ∞ (fun x : Fin (n + 1) → ℝ ↦ x i) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n + 1)) (φ := fun _ ↦ ℝ) i).contDiff
  exact ((contDiff_const (c := (((i : ℕ) : ℝ) + 1))).mul hproj).add (hproj.pow 2)

/-- `demoCoordForm n` is distinct from `CoordNForm.zero n` for every `n`. -/
theorem demoCoordForm_ne_zero (n : ℕ) : demoCoordForm n ≠ CoordNForm.zero n := by
  intro h
  have hv := congrFun (congrFun h 0) (fun _ ↦ 1)
  simp only [demoCoordForm_apply, CoordNForm.zero_apply, Fin.val_zero, CharP.cast_eq_zero,
    zero_add, one_pow, mul_one] at hv
  norm_num at hv

/-- A non-trivial smooth singular $(n+1)$-cube in $\mathbb{R}^{n+1}$,
$\sigma(x)_i = x_i + \frac{1}{2} x_{i + 1}^2$, possessing off-diagonal Jacobian terms. -/
noncomputable def demoSingularCube (n : ℕ) : SmoothSingularCube (n + 1) (n + 1) where
  toFun x i := x i + (1 / 2 : ℝ) * x (i + 1) ^ 2
  smooth := by
    rw [contDiff_pi]
    intro i
    have hi : ContDiff ℝ ∞ (fun x : Fin (n + 1) → ℝ ↦ x i) :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n + 1)) (φ := fun _ ↦ ℝ) i).contDiff
    have hj : ContDiff ℝ ∞ (fun x : Fin (n + 1) → ℝ ↦ x (i + 1)) :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n + 1)) (φ := fun _ ↦ ℝ) (i + 1)).contDiff
    exact hi.add ((contDiff_const (c := (1 / 2 : ℝ))).mul (hj.pow 2))

/-- Evaluation of `demoSingularCube`. -/
@[simp]
theorem demoSingularCube_apply (n : ℕ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (demoSingularCube n).toFun x i = x i + (1 / 2 : ℝ) * x (i + 1) ^ 2 := by
  rw [demoSingularCube.eq_def]

/-- The constant $n$-form $\mathrm{d}x_0 \wedge \cdots \wedge \mathrm{d}x_{n-1}$ on
$\mathbb{R}^{n+1}$. -/
noncomputable def dxPrefix (n : ℕ) : (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ :=
  AlternatingMap.toContinuousAlternatingMap
    ((Pi.basisFun ℝ (Fin n)).det.compLinearMap
      { toFun := fun v k ↦ v k.castSucc
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl })

/-- Evaluation of `dxPrefix n` on an $n$-tuple of vectors in $\mathbb{R}^{n+1}$. -/
@[simp]
theorem dxPrefix_apply (n : ℕ) (v : Fin n → (Fin (n + 1) → ℝ)) :
    dxPrefix n v = (Pi.basisFun ℝ (Fin n)).det (fun k j ↦ v k j.castSucc) := by
  rw [dxPrefix.eq_def, AlternatingMap.coe_toContinuousAlternatingMap,
    AlternatingMap.compLinearMap_apply]
  rfl

/-- `dxPrefix n` evaluates to $1$ on the first $n$ standard basis vectors of
$\mathbb{R}^{n+1}$. -/
theorem dxPrefix_apply_basis (n : ℕ) :
    dxPrefix n (fun k : Fin n ↦ (Pi.single k.castSucc (1 : ℝ) : Fin (n + 1) → ℝ)) = 1 := by
  rw [dxPrefix_apply]
  have hfun :
      (fun k j : Fin n ↦ (Pi.single k.castSucc (1 : ℝ) : Fin (n + 1) → ℝ) j.castSucc) =
        ⇑(Pi.basisFun ℝ (Fin n)) := by
    ext k j
    simp [Pi.basisFun_apply, Pi.single_apply, Fin.castSucc_inj]
  rw [hfun]
  exact (Pi.basisFun ℝ (Fin n)).det_self

/-- `dxPrefix n` is non-zero for every `n`. -/
theorem dxPrefix_ne_zero (n : ℕ) : dxPrefix n ≠ 0 := by
  intro h
  have hv :=
    congrFun (congrArg DFunLike.coe h)
      (fun k : Fin n ↦ (Pi.single k.castSucc (1 : ℝ) : Fin (n + 1) → ℝ))
  rw [dxPrefix_apply_basis] at hv
  simp at hv

/-- The non-trivial smooth differential $n$-form
$\omega(x) = (x_n + \frac{1}{2} x_n^2)\,\mathrm{d}x_0 \wedge \cdots \wedge \mathrm{d}x_{n-1}$
on $\mathbb{R}^{n+1}$. -/
noncomputable def demoDiffForm (n : ℕ) (x : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ :=
  (x (Fin.last n) + (1 / 2 : ℝ) * x (Fin.last n) ^ 2) • dxPrefix n

/-- Definitional unfolding of `demoDiffForm`. -/
theorem demoDiffForm_def (n : ℕ) :
    demoDiffForm n = fun x : Fin (n + 1) → ℝ ↦
      (x (Fin.last n) + (1 / 2 : ℝ) * x (Fin.last n) ^ 2) • dxPrefix n :=
  funext (demoDiffForm.eq_def n)

/-- Evaluation of `demoDiffForm`. -/
@[simp]
theorem demoDiffForm_apply (n : ℕ) (x : Fin (n + 1) → ℝ) (v : Fin n → (Fin (n + 1) → ℝ)) :
    demoDiffForm n x v = (x (Fin.last n) + (1 / 2 : ℝ) * x (Fin.last n) ^ 2) * dxPrefix n v := by
  rw [demoDiffForm_def]
  simp [smul_eq_mul]

/-- `demoDiffForm n` is globally $C^\infty$ for every `n`. -/
theorem demoDiffForm_contDiff (n : ℕ) : ContDiff ℝ ∞ (demoDiffForm n) := by
  rw [demoDiffForm_def]
  have hlast : ContDiff ℝ ∞ (fun x : Fin (n + 1) → ℝ ↦ x (Fin.last n)) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n + 1)) (φ := fun _ ↦ ℝ)
      (Fin.last n)).contDiff
  exact (hlast.add ((contDiff_const (c := (1 / 2 : ℝ))).mul (hlast.pow 2))).smul
    (contDiff_const (c := dxPrefix n))

/-- `demoDiffForm n` is non-zero at `fun _ ↦ 1`. -/
theorem demoDiffForm_ne_zero (n : ℕ) : demoDiffForm n (fun _ ↦ 1) ≠ 0 := by
  intro h
  have hv :=
    congrFun (congrArg DFunLike.coe h) (fun k : Fin n ↦ Pi.single (k.castSucc : Fin (n + 1)) 1)
  rw [demoDiffForm_apply, dxPrefix_apply_basis] at hv
  norm_num at hv

/-- At $x = 0$, evaluating $\mathrm{d}(\text{demoDiffForm}\; n)(0)$ on the standard basis tuple
yields $(-1)^n$. -/
theorem extDeriv_demoDiffForm_apply_zero_basis (n : ℕ) :
    extDeriv (demoDiffForm n) 0 (fun j : Fin (n + 1) ↦ Pi.single j (1 : ℝ)) =
      (-1 : ℝ) ^ n := by
  have hdiff : DifferentiableAt ℝ (demoDiffForm n) 0 :=
    ((demoDiffForm_contDiff n).differentiable (by simp)) 0
  rw [extDeriv_apply hdiff (fun j : Fin (n + 1) ↦ Pi.single j (1 : ℝ))]
  have hf0 :
      HasFDerivAt
        (fun y : Fin (n + 1) → ℝ ↦ y (Fin.last n) + (1 / 2 : ℝ) * y (Fin.last n) ^ 2)
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n + 1)) (φ := fun _ ↦ ℝ) (Fin.last n))
        0 := by
    have hp :
        HasFDerivAt (fun y : Fin (n + 1) → ℝ ↦ y (Fin.last n))
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n + 1)) (φ := fun _ ↦ ℝ)
            (Fin.last n)) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n + 1)) (φ := fun _ ↦ ℝ)
        (Fin.last n)).hasFDerivAt
    have hsq :
        (fun y : Fin (n + 1) → ℝ ↦ y (Fin.last n) + (1 / 2 : ℝ) * y (Fin.last n) ^ 2) =
          fun y ↦ y (Fin.last n) + (1 / 2 : ℝ) * (y (Fin.last n) * y (Fin.last n)) := by
      ext y
      ring
    rw [hsq]
    exact (hp.add ((hp.mul hp).const_mul (1 / 2 : ℝ))).congr_fderiv (by ext v; simp)
  have hfderiv (w : Fin n → (Fin (n + 1) → ℝ)) :
      fderiv ℝ (fun y : Fin (n + 1) → ℝ ↦ demoDiffForm n y w) 0 =
        (dxPrefix n w) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin (n + 1)) (φ := fun _ ↦ ℝ)
            (Fin.last n) := by
    have hfun :
        (fun y : Fin (n + 1) → ℝ ↦ demoDiffForm n y w) =
          fun y ↦
            (y (Fin.last n) + (1 / 2 : ℝ) * y (Fin.last n) ^ 2) * dxPrefix n w := by
      ext y
      exact demoDiffForm_apply n y w
    rw [hfun]
    exact (hf0.mul_const (dxPrefix n w)).fderiv
  have hterm (i : Fin (n + 1)) :
      ((-1 : ℝ) ^ (i : ℕ) •
          fderiv ℝ
            (fun y ↦
              demoDiffForm n y
                (i.removeNth (fun j : Fin (n + 1) ↦ (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ))))
            0 (Pi.single i (1 : ℝ))) =
        if i = Fin.last n then (-1 : ℝ) ^ n else 0 := by
    rw [hfderiv]
    simp only [smul_eq_mul, smul_apply, ContinuousLinearMap.proj_apply]
    by_cases hi : i = Fin.last n
    · subst hi
      have hrm :
          (Fin.last n).removeNth
              (fun j : Fin (n + 1) ↦ (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ)) =
            fun k : Fin n ↦ (Pi.single k.castSucc (1 : ℝ) : Fin (n + 1) → ℝ) := by
        ext k j
        simp [Fin.removeNth, Fin.succAbove_last]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hrm, dxPrefix_apply_basis]
      simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), Pi.single_eq_of_ne (Ne.symm hi)]
      simp
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  refine (Finset.sum_congr rfl fun i _ ↦ hterm i).trans ?_
  simp

/-- The exterior derivative of `demoDiffForm n` is non-zero at `0` for every `n`. -/
theorem extDeriv_demoDiffForm_ne_zero (n : ℕ) : extDeriv (demoDiffForm n) 0 ≠ 0 := by
  intro h
  have hv :=
    congrFun (congrArg DFunLike.coe h)
      (fun j : Fin (n + 1) ↦ (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ))
  rw [extDeriv_demoDiffForm_apply_zero_basis] at hv
  simp at hv

/-- Smooth box Stokes' theorem instantiated in dimension $4$ ($n = 3$) on `demoCoordForm 3` over
$[0, 1]^4$. -/
theorem boxStokes_4d :
    boxIntegral (extDerivCoord (demoCoordForm 3)) (fun _ ↦ 0) (fun _ ↦ 1) =
      bdryIntegral (demoCoordForm 3) (fun _ ↦ 0) (fun _ ↦ 1) :=
  stokes_smooth (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (demoCoordForm 3)
    (demoCoordForm_isSmooth 3)

/-- Smooth box Stokes' theorem instantiated in dimension $5$ ($n = 4$) on `demoCoordForm 4` over
$[0, 1]^5$. -/
theorem boxStokes_5d :
    boxIntegral (extDerivCoord (demoCoordForm 4)) (fun _ ↦ 0) (fun _ ↦ 1) =
      bdryIntegral (demoCoordForm 4) (fun _ ↦ 0) (fun _ ↦ 1) :=
  stokes_smooth (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (demoCoordForm 4)
    (demoCoordForm_isSmooth 4)

/-- Smooth box Stokes' theorem instantiated in dimension $10$ ($n = 9$) on `demoCoordForm 9` over
$[0, 1]^{10}$. -/
theorem boxStokes_10d :
    boxIntegral (extDerivCoord (demoCoordForm 9)) (fun _ ↦ 0) (fun _ ↦ 1) =
      bdryIntegral (demoCoordForm 9) (fun _ ↦ 0) (fun _ ↦ 1) :=
  stokes_smooth (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (demoCoordForm 9)
    (demoCoordForm_isSmooth 9)

/-- Singular Stokes' theorem instantiated in dimension $4$ ($n = 3$) on the nonlinear singular
cube `demoSingularCube 3` and the differential $3$-form `demoDiffForm 3`. -/
theorem singularStokes_4d :
    integrateForm (demoSingularCube 3) (fun y ↦ extDeriv (demoDiffForm 3) y) =
      ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) *
        (integrateForm (singularFace (demoSingularCube 3) i 1) (demoDiffForm 3) -
          integrateForm (singularFace (demoSingularCube 3) i 0) (demoDiffForm 3)) :=
  singularStokes (demoSingularCube 3) (demoDiffForm 3) (demoDiffForm_contDiff 3)

/-- Singular Stokes' theorem instantiated in dimension $10$ ($n = 9$) on the nonlinear singular
cube `demoSingularCube 9` and the differential $9$-form `demoDiffForm 9`. -/
theorem singularStokes_10d :
    integrateForm (demoSingularCube 9) (fun y ↦ extDeriv (demoDiffForm 9) y) =
      ∑ i : Fin 10, (-1 : ℝ) ^ (i : ℕ) *
        (integrateForm (singularFace (demoSingularCube 9) i 1) (demoDiffForm 9) -
          integrateForm (singularFace (demoSingularCube 9) i 0) (demoDiffForm 9)) :=
  singularStokes (demoSingularCube 9) (demoDiffForm 9) (demoDiffForm_contDiff 9)

end Papers.arxiv_2605_01028
