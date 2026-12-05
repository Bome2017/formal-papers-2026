module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou, Nicolas Loizou,
   "Curvature-Scaled Sharpness-Aware Minimization: Convergence Beyond Smoothness",
   arXiv:2610.29192 (arXiv:2610.29192v1), https://arxiv.org/abs/2610.29192. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.GeneralizedSmoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Foundations and Update Rules for Curvature-Scaled SAM (`arXiv:2610.29192v1`)

Core definitions, curvature smoothness models, relative gradient distortion, update operators,
and step-size constants for Dimitris Oikonomou and Nicolas Loizou, *Curvature-Scaled
Sharpness-Aware Minimization: Convergence Beyond Smoothness* (`arXiv:2610.29192v1`,
`main.tex`). All declarations are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Optimal value & loss scale: `infVal`, `lossCurvatureScale`.
- Curvature smoothness & function classes: `IsSmoothObjective`, `gradCurvatureScale`,
  `IsL0L1Objective`, `IsH0H1Objective`, `IsAdmissibleCurvatureScale`, `IsPLObjective`,
  `norm_fderiv_gradient_eq_norm_iteratedFDeriv_two`, `norm_fderiv_gradient_real`.
- Relative gradient distortion: `relGradDistortion`,
  `inner_gradient_add_ge_of_relGradDistortion_le`,
  `norm_gradient_add_bounds_of_relGradDistortion_le`.
- Perturbation and iteration maps: `samPerturb`, `samStep`, `samIterSeq`, `samIter`,
  `usamPerturb`, `usamStep`, `usamIterSeq`, `usamIter`, `collinearPerturb`, `csSamPerturb`,
  `csSamStep`, `csSamIter`, `csGdStep`, `csGdIter`.
- Exponential remainder functions & rate constants: `expSlope`, `expRemOmega`, `csSamChi`,
  `csSamC0`, `two_mul_log_two_sub_one_pos`.

## Source correspondence

- ,  (`main.tex` L39–48): `samPerturb`, `samStep`,
  `samIterSeq`, `samIter`, `usamPerturb`, `usamStep`, `usamIterSeq`, `usamIter`.
- , , ,
  (`main.tex` L54–71): `infVal`, `IsSmoothObjective`, `gradCurvatureScale`, `IsL0L1Objective`,
  `lossCurvatureScale`, `IsH0H1Objective`, `norm_fderiv_gradient_eq_norm_iteratedFDeriv_two`.
-  (`main.tex` L157–161): `relGradDistortion`,
  `inner_gradient_add_ge_of_relGradDistortion_le`,
  `norm_gradient_add_bounds_of_relGradDistortion_le`.
- ,  (`main.tex` L223–234):
  `IsAdmissibleCurvatureScale`.
- , ,  (`main.tex` L265–279, L1338–1352):
  `csSamPerturb`, `csSamStep`, `csSamIter`, `csGdStep`, `csGdIter`.
- , ,
  (`main.tex` L324–340, L575–577): `expSlope`, `expRemOmega`, `csSamChi`, `csSamC0`,
  `IsPLObjective`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2610_29192

/-! ### Optimal value, lower-boundedness API, and loss-dependent scale -/

section OptimalValue

/-- The global infimum $f_\star = \inf_x f(x)$ of a real-valued objective `f`. -/
noncomputable def infVal {X : Type*} (f : X → ℝ) : ℝ := sInf (range f)

/-- Definitional unfolding of `infVal`. -/
theorem infVal_def {X : Type*} (f : X → ℝ) : infVal f = sInf (range f) := by rfl

/-- Pointwise lower bound `infVal f ≤ f x` when `f` is bounded below. -/
theorem infVal_le {X : Type*} {f : X → ℝ} (hbdd : BddBelow (range f)) (x : X) :
    infVal f ≤ f x := by
  rw [infVal_def]
  exact csInf_le hbdd ⟨x, rfl⟩

/-- Nonnegativity of the optimality gap `f x - infVal f` when `f` is bounded below. -/
theorem sub_infVal_nonneg {X : Type*} {f : X → ℝ} (hbdd : BddBelow (range f)) (x : X) :
    0 ≤ f x - infVal f :=
  sub_nonneg.mpr (infVal_le hbdd x)

/-- Characterization of lower bounds of `infVal f` on a nonempty domain when `f` is bounded
below. -/
theorem le_infVal_iff {X : Type*} [Nonempty X] {f : X → ℝ} (hbdd : BddBelow (range f))
    {c : ℝ} : c ≤ infVal f ↔ ∀ x : X, c ≤ f x := by
  rw [infVal_def, le_csInf_iff hbdd (range_nonempty f)]
  exact ⟨fun h x ↦ h (f x) ⟨x, rfl⟩, fun h _ ⟨x, hx⟩ ↦ hx ▸ h x⟩

/-- Any global minimizer of `f` on `Set.univ` witnesses `BddBelow (Set.range f)`. -/
theorem bddBelow_range_of_isMinOn {X : Type*} {f : X → ℝ} {xStar : X}
    (hmin : IsMinOn f univ xStar) : BddBelow (range f) :=
  ⟨f xStar, fun _ ⟨x, hx⟩ ↦ hx ▸ hmin (mem_univ x)⟩

/-- At a global minimizer `xStar` of `f` on `Set.univ`, `infVal f = f xStar`. -/
theorem infVal_eq_of_isMinOn {X : Type*} {f : X → ℝ} {xStar : X}
    (hmin : IsMinOn f univ xStar) : infVal f = f xStar := by
  refine le_antisymm (infVal_le (bddBelow_range_of_isMinOn hmin) xStar) ?_
  rw [infVal_def]
  exact le_csInf ⟨f xStar, xStar, rfl⟩ fun _ ⟨x, hx⟩ ↦ hx ▸ hmin (mem_univ x)

/-- The loss-dependent curvature scale $M_H(x) = H_0 + H_1 (f(x) - f_\star)$. -/
noncomputable def lossCurvatureScale {X : Type*} (H₀ H₁ : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  H₀ + H₁ * (f x - infVal f)

/-- Definitional unfolding of `lossCurvatureScale`. -/
theorem lossCurvatureScale_def {X : Type*} (H₀ H₁ : ℝ) (f : X → ℝ) :
    lossCurvatureScale H₀ H₁ f = fun x ↦ H₀ + H₁ * (f x - infVal f) := by rfl

@[simp, grind =]
theorem lossCurvatureScale_apply {X : Type*} (H₀ H₁ : ℝ) (f : X → ℝ) (x : X) :
    lossCurvatureScale H₀ H₁ f x = H₀ + H₁ * (f x - infVal f) := by rfl

/-- Nonnegativity of `lossCurvatureScale` when `0 ≤ H₀`, `0 ≤ H₁`, and `f` is bounded below. -/
theorem lossCurvatureScale_nonneg {X : Type*} {H₀ H₁ : ℝ} (hH₀ : 0 ≤ H₀) (hH₁ : 0 ≤ H₁)
    {f : X → ℝ} (hbdd : BddBelow (range f)) (x : X) : 0 ≤ lossCurvatureScale H₀ H₁ f x := by
  rw [lossCurvatureScale_apply]
  exact add_nonneg hH₀ (mul_nonneg hH₁ (sub_infVal_nonneg hbdd x))

end OptimalValue

/-! ### Hessian operator norm, curvature scales, and objective classes -/

section ObjectiveClasses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a $C^2$ real-valued function on a real Hilbert space, the operator norm of the Fréchet
derivative of `gradient f` equals the second iterated Fréchet derivative norm
`‖iteratedFDeriv ℝ 2 f x‖`. -/
theorem norm_fderiv_gradient_eq_norm_iteratedFDeriv_two {f : H → ℝ} (hf : ContDiff ℝ 2 f)
    (x : H) : ‖fderiv ℝ (gradient f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  let L : H ≃ₗᵢ[ℝ] StrongDual ℝ H := InnerProductSpace.toDual ℝ H
  have hfg : fderiv ℝ f = L ∘ gradient f :=
    (toDual_comp_gradient (𝕜 := ℝ) (F := H) (f := f)).symm
  have hdg : DifferentiableAt ℝ (gradient f) x :=
    (hf.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hcomp : fderiv ℝ (fderiv ℝ f) x =
      L.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℝ (gradient f) x) := by
    rw [hfg]
    exact (L.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp x hdg.hasFDerivAt).fderiv
  have hiso : ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖fderiv ℝ (gradient f) x‖ := by
    rw [hcomp]
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
    · rw [ContinuousLinearMap.comp_apply]
      change ‖L ((fderiv ℝ (gradient f) x) v)‖ ≤ _
      rw [L.norm_map]
      exact (fderiv ℝ (gradient f) x).le_opNorm v
    · rw [← L.norm_map ((fderiv ℝ (gradient f) x) v)]
      exact (L.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℝ (gradient f) x)).le_opNorm v
  rw [← hiso, ← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) f x]
  exact (TauCeti.continuousMultilinearCurryFin2 ℝ H ℝ).norm_map (iteratedFDeriv ℝ 2 f x)

/-- On `ℝ`, the Hessian operator norm `‖fderiv ℝ (gradient f) x‖` of a $C^2$ function equals
`|deriv (deriv f) x|`. -/
theorem norm_fderiv_gradient_real {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    ‖fderiv ℝ (gradient f) x‖ = |deriv (deriv f) x| := by
  have hgrad : gradient f = deriv f := funext fun u ↦ gradient_eq_deriv'
  have hd : DifferentiableAt ℝ (deriv f) x :=
    ((contDiff_succ_iff_deriv.mp hf).2.2).differentiable one_ne_zero x
  have hfderiv : fderiv ℝ (deriv f) x =
      ContinuousLinearMap.toSpanSingleton ℝ (deriv (deriv f) x) :=
    hd.hasDerivAt.hasFDerivAt.fderiv
  rw [hgrad, hfderiv, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]

/-- Classical $L$-smoothness objective model: `0 < L`, `f` is bounded below and $C^2$, and
`‖fderiv ℝ (gradient f) x‖ ≤ L` everywhere. -/
def IsSmoothObjective (L : ℝ) (f : H → ℝ) : Prop :=
  0 < L ∧ BddBelow (range f) ∧ Optimization.IsGeneralizedSmooth (fun _ ↦ L) f

/-- Definitional unfolding of `IsSmoothObjective`. -/
theorem isSmoothObjective_def (L : ℝ) (f : H → ℝ) :
    IsSmoothObjective L f =
      (0 < L ∧ BddBelow (range f) ∧ Optimization.IsGeneralizedSmooth (fun _ ↦ L) f) := by rfl

@[simp, grind =]
theorem isSmoothObjective_iff {L : ℝ} {f : H → ℝ} :
    IsSmoothObjective L f ↔
      0 < L ∧ BddBelow (range f) ∧ ContDiff ℝ 2 f ∧ ∀ x : H, ‖fderiv ℝ (gradient f) x‖ ≤ L := by
  rw [isSmoothObjective_def, Optimization.isGeneralizedSmooth_iff]

/-- Positivity of `L` for an $L$-smooth objective. -/
theorem IsSmoothObjective.pos {L : ℝ} {f : H → ℝ} (h : IsSmoothObjective L f) : 0 < L := by
  rw [isSmoothObjective_iff] at h; exact h.1

/-- Lower-boundedness of an $L$-smooth objective. -/
theorem IsSmoothObjective.bddBelow {L : ℝ} {f : H → ℝ} (h : IsSmoothObjective L f) :
    BddBelow (range f) := by
  rw [isSmoothObjective_iff] at h; exact h.2.1

/-- Underlying `Optimization.IsGeneralizedSmooth` predicate for an $L$-smooth objective. -/
theorem IsSmoothObjective.isGeneralizedSmooth {L : ℝ} {f : H → ℝ} (h : IsSmoothObjective L f) :
    Optimization.IsGeneralizedSmooth (fun _ ↦ L) f := by
  rw [isSmoothObjective_def] at h; exact h.2.2

/-- $C^2$ regularity of an $L$-smooth objective. -/
theorem IsSmoothObjective.contDiff {L : ℝ} {f : H → ℝ} (h : IsSmoothObjective L f) :
    ContDiff ℝ 2 f := h.isGeneralizedSmooth.contDiff

/-- Pointwise Hessian norm bound `‖fderiv ℝ (gradient f) x‖ ≤ L` for an $L$-smooth objective. -/
theorem IsSmoothObjective.norm_fderiv_gradient_le {L : ℝ} {f : H → ℝ}
    (h : IsSmoothObjective L f) (x : H) : ‖fderiv ℝ (gradient f) x‖ ≤ L :=
  h.isGeneralizedSmooth.norm_fderiv_gradient_le x

/-- The gradient-dependent curvature scale $M_L(x) = L_0 + L_1 \|\nabla f(x)\|$. -/
noncomputable def gradCurvatureScale (L₀ L₁ : ℝ) (f : H → ℝ) (x : H) : ℝ :=
  L₀ + L₁ * ‖gradient f x‖

/-- Definitional unfolding of `gradCurvatureScale`. -/
theorem gradCurvatureScale_def (L₀ L₁ : ℝ) (f : H → ℝ) :
    gradCurvatureScale L₀ L₁ f = fun x ↦ L₀ + L₁ * ‖gradient f x‖ := by rfl

@[simp, grind =]
theorem gradCurvatureScale_apply (L₀ L₁ : ℝ) (f : H → ℝ) (x : H) :
    gradCurvatureScale L₀ L₁ f x = L₀ + L₁ * ‖gradient f x‖ := by rfl

/-- Strict positivity of `gradCurvatureScale` when `0 < L₀` and `0 ≤ L₁`. -/
theorem gradCurvatureScale_pos {L₀ L₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 ≤ L₁) (f : H → ℝ) (x : H) :
    0 < gradCurvatureScale L₀ L₁ f x := by
  rw [gradCurvatureScale_apply]
  exact add_pos_of_pos_of_nonneg hL₀ (mul_nonneg hL₁ (norm_nonneg _))

/-- Gradient-dependent $(L_0, L_1)$-smoothness objective model: `0 < L₀`, `0 ≤ L₁`, `f` is
bounded below and $C^2$, and `‖fderiv ℝ (gradient f) x‖ ≤ L₀ + L₁ * ‖gradient f x‖` everywhere. -/
def IsL0L1Objective (L₀ L₁ : ℝ) (f : H → ℝ) : Prop :=
  0 < L₀ ∧ 0 ≤ L₁ ∧ BddBelow (range f) ∧
    Optimization.IsGeneralizedSmooth (fun s ↦ L₀ + L₁ * s) f

/-- Definitional unfolding of `IsL0L1Objective`. -/
theorem isL0L1Objective_def (L₀ L₁ : ℝ) (f : H → ℝ) :
    IsL0L1Objective L₀ L₁ f =
      (0 < L₀ ∧ 0 ≤ L₁ ∧ BddBelow (range f) ∧
        Optimization.IsGeneralizedSmooth (fun s ↦ L₀ + L₁ * s) f) := by rfl

@[simp, grind =]
theorem isL0L1Objective_iff {L₀ L₁ : ℝ} {f : H → ℝ} :
    IsL0L1Objective L₀ L₁ f ↔
      0 < L₀ ∧ 0 ≤ L₁ ∧ BddBelow (range f) ∧ ContDiff ℝ 2 f ∧
        ∀ x : H, ‖fderiv ℝ (gradient f) x‖ ≤ gradCurvatureScale L₀ L₁ f x := by
  rw [isL0L1Objective_def, Optimization.isGeneralizedSmooth_iff]
  simp only [gradCurvatureScale_apply]

/-- Strict positivity of `L₀` for an $(L_0, L_1)$-smooth objective. -/
theorem IsL0L1Objective.L₀_pos {L₀ L₁ : ℝ} {f : H → ℝ} (h : IsL0L1Objective L₀ L₁ f) :
    0 < L₀ := by
  rw [isL0L1Objective_def] at h; exact h.1

/-- Nonnegativity of `L₁` for an $(L_0, L_1)$-smooth objective. -/
theorem IsL0L1Objective.L₁_nonneg {L₀ L₁ : ℝ} {f : H → ℝ} (h : IsL0L1Objective L₀ L₁ f) :
    0 ≤ L₁ := by
  rw [isL0L1Objective_def] at h; exact h.2.1

/-- Lower-boundedness of an $(L_0, L_1)$-smooth objective. -/
theorem IsL0L1Objective.bddBelow {L₀ L₁ : ℝ} {f : H → ℝ} (h : IsL0L1Objective L₀ L₁ f) :
    BddBelow (range f) := by
  rw [isL0L1Objective_def] at h; exact h.2.2.1

/-- Underlying `Optimization.IsGeneralizedSmooth` predicate for an $(L_0, L_1)$-smooth
objective. -/
theorem IsL0L1Objective.isGeneralizedSmooth {L₀ L₁ : ℝ} {f : H → ℝ}
    (h : IsL0L1Objective L₀ L₁ f) :
    Optimization.IsGeneralizedSmooth (fun s ↦ L₀ + L₁ * s) f := by
  rw [isL0L1Objective_def] at h; exact h.2.2.2

/-- $C^2$ regularity of an $(L_0, L_1)$-smooth objective. -/
theorem IsL0L1Objective.contDiff {L₀ L₁ : ℝ} {f : H → ℝ} (h : IsL0L1Objective L₀ L₁ f) :
    ContDiff ℝ 2 f := h.isGeneralizedSmooth.contDiff

/-- Pointwise Hessian norm bound `‖fderiv ℝ (gradient f) x‖ ≤ gradCurvatureScale L₀ L₁ f x`. -/
theorem IsL0L1Objective.norm_fderiv_gradient_le {L₀ L₁ : ℝ} {f : H → ℝ}
    (h : IsL0L1Objective L₀ L₁ f) (x : H) :
    ‖fderiv ℝ (gradient f) x‖ ≤ gradCurvatureScale L₀ L₁ f x := by
  rw [gradCurvatureScale_apply]
  exact h.isGeneralizedSmooth.norm_fderiv_gradient_le x

/-- Classical $L$-smoothness implies $(L, L_1)$-smoothness for every `L₁ ≥ 0` (in particular at
`L₁ = 0`). -/
theorem IsSmoothObjective.isL0L1Objective {L L₁ : ℝ} {f : H → ℝ} (h : IsSmoothObjective L f)
    (hL₁ : 0 ≤ L₁) : IsL0L1Objective L L₁ f := by
  rw [isL0L1Objective_def]
  exact ⟨h.pos, hL₁, h.bddBelow, h.isGeneralizedSmooth.mono fun _ hg ↦
    le_add_of_nonneg_right (mul_nonneg hL₁ hg)⟩

/-- Loss-dependent $(H_0, H_1)$-smoothness objective model: `0 ≤ H₀`, `0 ≤ H₁`, `f` is bounded
below and $C^2$, and `‖fderiv ℝ (gradient f) x‖ ≤ H₀ + H₁ * (f x - infVal f)` everywhere. -/
def IsH0H1Objective (H₀ H₁ : ℝ) (f : H → ℝ) : Prop :=
  0 ≤ H₀ ∧ 0 ≤ H₁ ∧ BddBelow (range f) ∧ ContDiff ℝ 2 f ∧
    ∀ x : H, ‖fderiv ℝ (gradient f) x‖ ≤ lossCurvatureScale H₀ H₁ f x

/-- Definitional unfolding of `IsH0H1Objective`. -/
theorem isH0H1Objective_def (H₀ H₁ : ℝ) (f : H → ℝ) :
    IsH0H1Objective H₀ H₁ f =
      (0 ≤ H₀ ∧ 0 ≤ H₁ ∧ BddBelow (range f) ∧ ContDiff ℝ 2 f ∧
        ∀ x : H, ‖fderiv ℝ (gradient f) x‖ ≤ lossCurvatureScale H₀ H₁ f x) := by rfl

@[simp, grind =]
theorem isH0H1Objective_iff {H₀ H₁ : ℝ} {f : H → ℝ} :
    IsH0H1Objective H₀ H₁ f ↔
      0 ≤ H₀ ∧ 0 ≤ H₁ ∧ BddBelow (range f) ∧ ContDiff ℝ 2 f ∧
        ∀ x : H, ‖fderiv ℝ (gradient f) x‖ ≤ lossCurvatureScale H₀ H₁ f x := by
  rw [isH0H1Objective_def]

/-- Nonnegativity of `H₀` for an $(H_0, H_1)$-smooth objective. -/
theorem IsH0H1Objective.H₀_nonneg {H₀ H₁ : ℝ} {f : H → ℝ} (h : IsH0H1Objective H₀ H₁ f) :
    0 ≤ H₀ := by
  rw [isH0H1Objective_iff] at h; exact h.1

/-- Nonnegativity of `H₁` for an $(H_0, H_1)$-smooth objective. -/
theorem IsH0H1Objective.H₁_nonneg {H₀ H₁ : ℝ} {f : H → ℝ} (h : IsH0H1Objective H₀ H₁ f) :
    0 ≤ H₁ := by
  rw [isH0H1Objective_iff] at h; exact h.2.1

/-- Lower-boundedness of an $(H_0, H_1)$-smooth objective. -/
theorem IsH0H1Objective.bddBelow {H₀ H₁ : ℝ} {f : H → ℝ} (h : IsH0H1Objective H₀ H₁ f) :
    BddBelow (range f) := by
  rw [isH0H1Objective_iff] at h; exact h.2.2.1

/-- $C^2$ regularity of an $(H_0, H_1)$-smooth objective. -/
theorem IsH0H1Objective.contDiff {H₀ H₁ : ℝ} {f : H → ℝ} (h : IsH0H1Objective H₀ H₁ f) :
    ContDiff ℝ 2 f := by
  rw [isH0H1Objective_iff] at h; exact h.2.2.2.1

/-- Pointwise Hessian norm bound `‖fderiv ℝ (gradient f) x‖ ≤ lossCurvatureScale H₀ H₁ f x`. -/
theorem IsH0H1Objective.norm_fderiv_gradient_le {H₀ H₁ : ℝ} {f : H → ℝ}
    (h : IsH0H1Objective H₀ H₁ f) (x : H) :
    ‖fderiv ℝ (gradient f) x‖ ≤ lossCurvatureScale H₀ H₁ f x := by
  rw [isH0H1Objective_iff] at h; exact h.2.2.2.2 x

/-- Classical $L$-smoothness implies $(L, H_1)$-smoothness for every `H₁ ≥ 0` (in particular at
`H₁ = 0`). -/
theorem IsSmoothObjective.isH0H1Objective {L H₁ : ℝ} {f : H → ℝ} (h : IsSmoothObjective L f)
    (hH₁ : 0 ≤ H₁) : IsH0H1Objective L H₁ f := by
  rw [isH0H1Objective_iff]
  refine ⟨h.pos.le, hH₁, h.bddBelow, h.contDiff, fun x ↦ ?_⟩
  rw [lossCurvatureScale_apply]
  exact (h.norm_fderiv_gradient_le x).trans
    (le_add_of_nonneg_right (mul_nonneg hH₁ (sub_infVal_nonneg h.bddBelow x)))

/-- A positive function $M : H \to (0, \infty)$ is a *$\kappa$-admissible curvature scale* for a
$C^2$ objective `f` (`κ ≥ 0`) if it upper-bounds the Hessian operator norm everywhere, grows
at most exponentially with rate `κ` in Euclidean distance, and dominates `κ * ‖gradient f x‖`. -/
def IsAdmissibleCurvatureScale (κ : ℝ) (f : H → ℝ) (M : H → ℝ) : Prop :=
  0 ≤ κ ∧ ContDiff ℝ 2 f ∧ (∀ x : H, 0 < M x) ∧
    (∀ x : H, ‖fderiv ℝ (gradient f) x‖ ≤ M x) ∧
    (∀ x y : H, M y ≤ M x * Real.exp (κ * ‖y - x‖)) ∧
    (∀ x : H, κ * ‖gradient f x‖ ≤ M x)

/-- Definitional unfolding of `IsAdmissibleCurvatureScale`. -/
theorem isAdmissibleCurvatureScale_def (κ : ℝ) (f : H → ℝ) (M : H → ℝ) :
    IsAdmissibleCurvatureScale κ f M =
      (0 ≤ κ ∧ ContDiff ℝ 2 f ∧ (∀ x : H, 0 < M x) ∧
        (∀ x : H, ‖fderiv ℝ (gradient f) x‖ ≤ M x) ∧
        (∀ x y : H, M y ≤ M x * Real.exp (κ * ‖y - x‖)) ∧
        (∀ x : H, κ * ‖gradient f x‖ ≤ M x)) := by rfl

@[simp, grind =]
theorem isAdmissibleCurvatureScale_iff {κ : ℝ} {f : H → ℝ} {M : H → ℝ} :
    IsAdmissibleCurvatureScale κ f M ↔
      0 ≤ κ ∧ ContDiff ℝ 2 f ∧ (∀ x : H, 0 < M x) ∧
        (∀ x : H, ‖fderiv ℝ (gradient f) x‖ ≤ M x) ∧
        (∀ x y : H, M y ≤ M x * Real.exp (κ * ‖y - x‖)) ∧
        (∀ x : H, κ * ‖gradient f x‖ ≤ M x) := by
  rw [isAdmissibleCurvatureScale_def]

/-- Nonnegativity of `κ` for a `κ`-admissible curvature scale. -/
theorem IsAdmissibleCurvatureScale.κ_nonneg {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (h : IsAdmissibleCurvatureScale κ f M) : 0 ≤ κ := by
  rw [isAdmissibleCurvatureScale_iff] at h; exact h.1

/-- $C^2$ regularity of `f` when `M` is `κ`-admissible for `f`. -/
theorem IsAdmissibleCurvatureScale.contDiff {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (h : IsAdmissibleCurvatureScale κ f M) : ContDiff ℝ 2 f := by
  rw [isAdmissibleCurvatureScale_iff] at h; exact h.2.1

/-- Strict positivity `0 < M x` of a `κ`-admissible curvature scale. -/
theorem IsAdmissibleCurvatureScale.pos {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (h : IsAdmissibleCurvatureScale κ f M) (x : H) : 0 < M x := by
  rw [isAdmissibleCurvatureScale_iff] at h; exact h.2.2.1 x

/-- Nonnegativity `0 ≤ M x` of a `κ`-admissible curvature scale. -/
theorem IsAdmissibleCurvatureScale.nonneg {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (h : IsAdmissibleCurvatureScale κ f M) (x : H) : 0 ≤ M x := (h.pos x).le

/-- Nonvanishing `M x ≠ 0` of a `κ`-admissible curvature scale. -/
theorem IsAdmissibleCurvatureScale.ne_zero {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (h : IsAdmissibleCurvatureScale κ f M) (x : H) : M x ≠ 0 := (h.pos x).ne'

/-- Hessian norm bound `‖fderiv ℝ (gradient f) x‖ ≤ M x` of a `κ`-admissible curvature scale. -/
theorem IsAdmissibleCurvatureScale.norm_fderiv_gradient_le {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (h : IsAdmissibleCurvatureScale κ f M) (x : H) : ‖fderiv ℝ (gradient f) x‖ ≤ M x := by
  rw [isAdmissibleCurvatureScale_iff] at h; exact h.2.2.2.1 x

/-- Exponential growth control `M y ≤ M x * exp (κ * ‖y - x‖)` of a `κ`-admissible curvature
scale. -/
theorem IsAdmissibleCurvatureScale.apply_le_mul_exp {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (h : IsAdmissibleCurvatureScale κ f M) (x y : H) :
    M y ≤ M x * Real.exp (κ * ‖y - x‖) := by
  rw [isAdmissibleCurvatureScale_iff] at h; exact h.2.2.2.2.1 x y

/-- Gradient coupling `κ * ‖gradient f x‖ ≤ M x` of a `κ`-admissible curvature scale. -/
theorem IsAdmissibleCurvatureScale.mul_norm_gradient_le {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (h : IsAdmissibleCurvatureScale κ f M) (x : H) : κ * ‖gradient f x‖ ≤ M x := by
  rw [isAdmissibleCurvatureScale_iff] at h; exact h.2.2.2.2.2 x

/-- The $\mu$-Polyak–Łojasiewicz ($\mu$-PL) condition $\frac{1}{2} \|\nabla f(x)\|^2 \ge
\mu (f(x) - f_\star)$ for `f` with respect to `infVal f` and `gradient f`, reusing
`TauCeti.IsPolyakLojasiewicz`. -/
def IsPLObjective (μ : ℝ) (f : H → ℝ) : Prop :=
  TauCeti.IsPolyakLojasiewicz μ (infVal f) f (gradient f)

/-- Definitional unfolding of `IsPLObjective`. -/
theorem isPLObjective_def (μ : ℝ) (f : H → ℝ) :
    IsPLObjective μ f = TauCeti.IsPolyakLojasiewicz μ (infVal f) f (gradient f) := by rfl

@[simp, grind =]
theorem isPLObjective_iff {μ : ℝ} {f : H → ℝ} :
    IsPLObjective μ f ↔
      0 < μ ∧ ∀ x : H, infVal f ≤ f x ∧ 2 * μ * (f x - infVal f) ≤ ‖gradient f x‖ ^ 2 := by
  rw [isPLObjective_def, TauCeti.isPolyakLojasiewicz_iff]

/-- Equivalence of `IsPLObjective μ f` with `(1 / 2) * ‖gradient f x‖ ^ 2 ≥ μ * (f x - infVal f)`
when `f` is bounded below. -/
theorem isPLObjective_iff_half_norm_sq {μ : ℝ} {f : H → ℝ} (hbdd : BddBelow (range f)) :
    IsPLObjective μ f ↔
      0 < μ ∧ ∀ x : H, μ * (f x - infVal f) ≤ (1 / 2 : ℝ) * ‖gradient f x‖ ^ 2 := by
  rw [isPLObjective_iff]
  refine and_congr_right' ⟨fun h x ↦ by linarith [(h x).2],
    fun h x ↦ ⟨infVal_le hbdd x, by linarith [h x]⟩⟩

end ObjectiveClasses

/-! ### Relative gradient distortion and geometric consequences -/

section Distortion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The relative gradient distortion
$D(x, d) = \|\nabla f(x + d) - \nabla f(x)\| / \|\nabla f(x)\|$ of a displacement `d` at `x`. -/
noncomputable def relGradDistortion (f : H → ℝ) (x d : H) : ℝ :=
  ‖gradient f (x + d) - gradient f x‖ / ‖gradient f x‖

/-- Definitional unfolding of `relGradDistortion`. -/
theorem relGradDistortion_def (f : H → ℝ) (x d : H) :
    relGradDistortion f x d = ‖gradient f (x + d) - gradient f x‖ / ‖gradient f x‖ := by rfl

@[simp, grind =]
theorem relGradDistortion_apply (f : H → ℝ) (x d : H) :
    relGradDistortion f x d = ‖gradient f (x + d) - gradient f x‖ / ‖gradient f x‖ := by rfl

/-- Nonnegativity of `relGradDistortion`. -/
theorem relGradDistortion_nonneg (f : H → ℝ) (x d : H) : 0 ≤ relGradDistortion f x d := by
  rw [relGradDistortion_apply]
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Zero displacement produces zero relative gradient distortion. -/
theorem relGradDistortion_zero (f : H → ℝ) (x : H) : relGradDistortion f x 0 = 0 := by
  simp [relGradDistortion_apply]

/-- Controlling `relGradDistortion f x d ≤ δ` at a nonstationary point `gradient f x ≠ 0` aligns
`gradient f (x + d)` with `gradient f x` via
`(1 - δ) * ‖gradient f x‖ ^ 2 ≤ ⟪gradient f x, gradient f (x + d)⟫_ℝ`. -/
theorem inner_gradient_add_ge_of_relGradDistortion_le {f : H → ℝ} {x d : H} {δ : ℝ}
    (hg : gradient f x ≠ 0) (hD : relGradDistortion f x d ≤ δ) :
    (1 - δ) * ‖gradient f x‖ ^ 2 ≤ ⟪gradient f x, gradient f (x + d)⟫_ℝ := by
  have hnorm_pos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hg
  have hdiff : ‖gradient f (x + d) - gradient f x‖ ≤ δ * ‖gradient f x‖ :=
    (div_le_iff₀ hnorm_pos).mp (relGradDistortion_apply f x d ▸ hD)
  have hcs : -⟪gradient f x, gradient f (x + d) - gradient f x⟫_ℝ ≤
      ‖gradient f x‖ * ‖gradient f (x + d) - gradient f x‖ := by
    rw [← inner_neg_right]
    exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
  have hdecomp : ⟪gradient f x, gradient f (x + d)⟫_ℝ =
      ‖gradient f x‖ ^ 2 + ⟪gradient f x, gradient f (x + d) - gradient f x⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
  nlinarith [mul_le_mul_of_nonneg_left hdiff hnorm_pos.le]

/-- Controlling `relGradDistortion f x d ≤ δ` at a nonstationary point `gradient f x ≠ 0` keeps
`‖gradient f (x + d)‖` within `(1 ± δ) * ‖gradient f x‖`. -/
theorem norm_gradient_add_bounds_of_relGradDistortion_le {f : H → ℝ} {x d : H} {δ : ℝ}
    (hg : gradient f x ≠ 0) (hD : relGradDistortion f x d ≤ δ) :
    (1 - δ) * ‖gradient f x‖ ≤ ‖gradient f (x + d)‖ ∧
      ‖gradient f (x + d)‖ ≤ (1 + δ) * ‖gradient f x‖ := by
  have hnorm_pos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hg
  have hdiff : ‖gradient f (x + d) - gradient f x‖ ≤ δ * ‖gradient f x‖ :=
    (div_le_iff₀ hnorm_pos).mp (relGradDistortion_apply f x d ▸ hD)
  refine ⟨?_, ?_⟩
  · have htri := norm_add_le (gradient f (x + d)) (gradient f x - gradient f (x + d))
    rw [add_sub_cancel, norm_sub_rev] at htri
    linarith
  · have htri := norm_add_le (gradient f x) (gradient f (x + d) - gradient f x)
    rw [add_sub_cancel] at htri
    linarith

end Distortion

/-! ### SAM, USAM, collinear perturbations, CS-SAM, and CS-GD updates -/

section Algorithms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Standard SAM perturbed point $y = x + r \nabla f(x) / \|\nabla f(x)\|$. -/
noncomputable def samPerturb (f : H → ℝ) (r : ℝ) (x : H) : H :=
  x + (r / ‖gradient f x‖) • gradient f x

/-- Definitional unfolding of `samPerturb`. -/
theorem samPerturb_def (f : H → ℝ) (r : ℝ) (x : H) :
    samPerturb f r x = x + (r / ‖gradient f x‖) • gradient f x := by rfl

@[simp, grind =]
theorem samPerturb_apply (f : H → ℝ) (r : ℝ) (x : H) :
    samPerturb f r x = x + (r / ‖gradient f x‖) • gradient f x := by rfl

/-- Standard SAM single outer update $x^+ = x - \eta \nabla f(y)$. -/
noncomputable def samStep (f : H → ℝ) (r η : ℝ) (x : H) : H :=
  x - η • gradient f (samPerturb f r x)

/-- Definitional unfolding of `samStep`. -/
theorem samStep_def (f : H → ℝ) (r η : ℝ) (x : H) :
    samStep f r η x = x - η • gradient f (samPerturb f r x) := by rfl

@[simp, grind =]
theorem samStep_apply (f : H → ℝ) (r η : ℝ) (x : H) :
    samStep f r η x = x - η • gradient f (samPerturb f r x) := by rfl

/-- Standard SAM trajectory with step-size schedule `η : ℕ → ℝ`. -/
noncomputable def samIterSeq (f : H → ℝ) (r : ℝ) (η : ℕ → ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | t + 1 => samStep f r (η t) (samIterSeq f r η x₀ t)

@[simp, grind =]
theorem samIterSeq_zero (f : H → ℝ) (r : ℝ) (η : ℕ → ℝ) (x₀ : H) :
    samIterSeq f r η x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem samIterSeq_succ (f : H → ℝ) (r : ℝ) (η : ℕ → ℝ) (x₀ : H) (t : ℕ) :
    samIterSeq f r η x₀ (t + 1) = samStep f r (η t) (samIterSeq f r η x₀ t) := by rfl

/-- Standard SAM trajectory with constant outer step size `η`. -/
noncomputable def samIter (f : H → ℝ) (r η : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | t + 1 => samStep f r η (samIter f r η x₀ t)

@[simp, grind =]
theorem samIter_zero (f : H → ℝ) (r η : ℝ) (x₀ : H) : samIter f r η x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem samIter_succ (f : H → ℝ) (r η : ℝ) (x₀ : H) (t : ℕ) :
    samIter f r η x₀ (t + 1) = samStep f r η (samIter f r η x₀ t) := by rfl

/-- Unnormalized SAM (USAM) perturbed point $y = x + \rho \nabla f(x)$. -/
noncomputable def usamPerturb (f : H → ℝ) (ρ : ℝ) (x : H) : H :=
  x + ρ • gradient f x

/-- Definitional unfolding of `usamPerturb`. -/
theorem usamPerturb_def (f : H → ℝ) (ρ : ℝ) (x : H) :
    usamPerturb f ρ x = x + ρ • gradient f x := by rfl

@[simp, grind =]
theorem usamPerturb_apply (f : H → ℝ) (ρ : ℝ) (x : H) :
    usamPerturb f ρ x = x + ρ • gradient f x := by rfl

/-- Unnormalized SAM (USAM) single outer update $x^+ = x - \eta \nabla f(y)$. -/
noncomputable def usamStep (f : H → ℝ) (ρ η : ℝ) (x : H) : H :=
  x - η • gradient f (usamPerturb f ρ x)

/-- Definitional unfolding of `usamStep`. -/
theorem usamStep_def (f : H → ℝ) (ρ η : ℝ) (x : H) :
    usamStep f ρ η x = x - η • gradient f (usamPerturb f ρ x) := by rfl

@[simp, grind =]
theorem usamStep_apply (f : H → ℝ) (ρ η : ℝ) (x : H) :
    usamStep f ρ η x = x - η • gradient f (usamPerturb f ρ x) := by rfl

/-- USAM trajectory with step-size schedule `η : ℕ → ℝ`. -/
noncomputable def usamIterSeq (f : H → ℝ) (ρ : ℝ) (η : ℕ → ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | t + 1 => usamStep f ρ (η t) (usamIterSeq f ρ η x₀ t)

@[simp, grind =]
theorem usamIterSeq_zero (f : H → ℝ) (ρ : ℝ) (η : ℕ → ℝ) (x₀ : H) :
    usamIterSeq f ρ η x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem usamIterSeq_succ (f : H → ℝ) (ρ : ℝ) (η : ℕ → ℝ) (x₀ : H) (t : ℕ) :
    usamIterSeq f ρ η x₀ (t + 1) = usamStep f ρ (η t) (usamIterSeq f ρ η x₀ t) := by rfl

/-- USAM trajectory with constant outer step size `η`. -/
noncomputable def usamIter (f : H → ℝ) (ρ η : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | t + 1 => usamStep f ρ η (usamIter f ρ η x₀ t)

@[simp, grind =]
theorem usamIter_zero (f : H → ℝ) (ρ η : ℝ) (x₀ : H) : usamIter f ρ η x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem usamIter_succ (f : H → ℝ) (ρ η : ℝ) (x₀ : H) (t : ℕ) :
    usamIter f ρ η x₀ (t + 1) = usamStep f ρ η (usamIter f ρ η x₀ t) := by rfl

/-- General collinear gradient-norm perturbation $d(x) = \alpha(\|\nabla f(x)\|) \nabla f(x)$. -/
noncomputable def collinearPerturb (f : H → ℝ) (α : ℝ → ℝ) (x : H) : H :=
  (α ‖gradient f x‖) • gradient f x

/-- Definitional unfolding of `collinearPerturb`. -/
theorem collinearPerturb_def (f : H → ℝ) (α : ℝ → ℝ) (x : H) :
    collinearPerturb f α x = (α ‖gradient f x‖) • gradient f x := by rfl

@[simp, grind =]
theorem collinearPerturb_apply (f : H → ℝ) (α : ℝ → ℝ) (x : H) :
    collinearPerturb f α x = (α ‖gradient f x‖) • gradient f x := by rfl

/-- Curvature-Scaled SAM (CS-SAM) perturbed point $y = x + (\rho / M(x)) \nabla f(x)$. -/
noncomputable def csSamPerturb (f : H → ℝ) (M : H → ℝ) (ρ : ℝ) (x : H) : H :=
  x + (ρ / M x) • gradient f x

/-- Definitional unfolding of `csSamPerturb`. -/
theorem csSamPerturb_def (f : H → ℝ) (M : H → ℝ) (ρ : ℝ) (x : H) :
    csSamPerturb f M ρ x = x + (ρ / M x) • gradient f x := by rfl

@[simp, grind =]
theorem csSamPerturb_apply (f : H → ℝ) (M : H → ℝ) (ρ : ℝ) (x : H) :
    csSamPerturb f M ρ x = x + (ρ / M x) • gradient f x := by rfl

/-- Curvature-Scaled SAM (CS-SAM) single step
$x^+ = x - (\gamma / M(y)) \nabla f(y)$ with $y = x + (\rho / M(x)) \nabla f(x)$. -/
noncomputable def csSamStep (f : H → ℝ) (M : H → ℝ) (ρ γ : ℝ) (x : H) : H :=
  let y := csSamPerturb f M ρ x
  x - (γ / M y) • gradient f y

/-- Definitional unfolding of `csSamStep`. -/
theorem csSamStep_def (f : H → ℝ) (M : H → ℝ) (ρ γ : ℝ) (x : H) :
    csSamStep f M ρ γ x =
      x - (γ / M (csSamPerturb f M ρ x)) • gradient f (csSamPerturb f M ρ x) := by rfl

@[simp, grind =]
theorem csSamStep_apply (f : H → ℝ) (M : H → ℝ) (ρ γ : ℝ) (x : H) :
    csSamStep f M ρ γ x =
      x - (γ / M (csSamPerturb f M ρ x)) • gradient f (csSamPerturb f M ρ x) := by rfl

/-- Curvature-Scaled SAM (CS-SAM) iterate sequence $(x_t)_{t \ge 0}$. -/
noncomputable def csSamIter (f : H → ℝ) (M : H → ℝ) (ρ γ : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | t + 1 => csSamStep f M ρ γ (csSamIter f M ρ γ x₀ t)

@[simp, grind =]
theorem csSamIter_zero (f : H → ℝ) (M : H → ℝ) (ρ γ : ℝ) (x₀ : H) :
    csSamIter f M ρ γ x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem csSamIter_succ (f : H → ℝ) (M : H → ℝ) (ρ γ : ℝ) (x₀ : H) (t : ℕ) :
    csSamIter f M ρ γ x₀ (t + 1) = csSamStep f M ρ γ (csSamIter f M ρ γ x₀ t) := by rfl

/-- At a stationary point `gradient f x = 0`, `csSamPerturb` leaves `x` fixed. -/
theorem csSamPerturb_of_gradient_eq_zero {f : H → ℝ} {M : H → ℝ} {ρ : ℝ} {x : H}
    (hg : gradient f x = 0) : csSamPerturb f M ρ x = x := by
  simp [csSamPerturb_apply, hg]

/-- At a stationary point `gradient f x = 0`, `csSamStep` halts at `x`. -/
theorem csSamStep_of_gradient_eq_zero {f : H → ℝ} {M : H → ℝ} {ρ γ : ℝ} {x : H}
    (hg : gradient f x = 0) : csSamStep f M ρ γ x = x := by
  rw [csSamStep_apply, csSamPerturb_of_gradient_eq_zero hg, hg, smul_zero, sub_zero]

/-- Once `csSamIter` reaches a stationary point at step `t₀`, every subsequent iterate equals
that stationary point. -/
theorem csSamIter_eq_of_gradient_eq_zero {f : H → ℝ} {M : H → ℝ} {ρ γ : ℝ} {x₀ : H} {t₀ : ℕ}
    (hg : gradient f (csSamIter f M ρ γ x₀ t₀) = 0) {t : ℕ} (ht : t₀ ≤ t) :
    csSamIter f M ρ γ x₀ t = csSamIter f M ρ γ x₀ t₀ := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [csSamIter_succ, ih, csSamStep_of_gradient_eq_zero hg]

/-- Curvature-Scaled Gradient Descent (CS-GD) single step
$x^+ = x - (\gamma / M(x)) \nabla f(x)$. -/
noncomputable def csGdStep (f : H → ℝ) (M : H → ℝ) (γ : ℝ) (x : H) : H :=
  x - (γ / M x) • gradient f x

/-- Definitional unfolding of `csGdStep`. -/
theorem csGdStep_def (f : H → ℝ) (M : H → ℝ) (γ : ℝ) (x : H) :
    csGdStep f M γ x = x - (γ / M x) • gradient f x := by rfl

@[simp, grind =]
theorem csGdStep_apply (f : H → ℝ) (M : H → ℝ) (γ : ℝ) (x : H) :
    csGdStep f M γ x = x - (γ / M x) • gradient f x := by rfl

/-- Curvature-Scaled Gradient Descent (CS-GD) iterate sequence $(x_t)_{t \ge 0}$. -/
noncomputable def csGdIter (f : H → ℝ) (M : H → ℝ) (γ : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | t + 1 => csGdStep f M γ (csGdIter f M γ x₀ t)

@[simp, grind =]
theorem csGdIter_zero (f : H → ℝ) (M : H → ℝ) (γ : ℝ) (x₀ : H) :
    csGdIter f M γ x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem csGdIter_succ (f : H → ℝ) (M : H → ℝ) (γ : ℝ) (x₀ : H) (t : ℕ) :
    csGdIter f M γ x₀ (t + 1) = csGdStep f M γ (csGdIter f M γ x₀ t) := by rfl

/-- At zero perturbation `ρ = 0`, `csSamPerturb` equals the unperturbed iterate `x`. -/
theorem csSamPerturb_zero_rho (f : H → ℝ) (M : H → ℝ) (x : H) :
    csSamPerturb f M 0 x = x := by
  simp [csSamPerturb_apply]

/-- At zero perturbation `ρ = 0`, `csSamStep` reduces to `csGdStep`. -/
theorem csSamStep_zero_rho (f : H → ℝ) (M : H → ℝ) (γ : ℝ) (x : H) :
    csSamStep f M 0 γ x = csGdStep f M γ x := by
  simp [csSamStep_apply, csGdStep_apply]

/-- At zero perturbation `ρ = 0`, the `csSamIter` trajectory coincides with `csGdIter`. -/
@[simp]
theorem csSamIter_zero_rho (f : H → ℝ) (M : H → ℝ) (γ : ℝ) (x₀ : H) (t : ℕ) :
    csSamIter f M 0 γ x₀ t = csGdIter f M γ x₀ t := by
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

end Algorithms

/-! ### Exponential remainder functions and CS-SAM step constants -/

section Constants

/-- Strict positivity `0 < 2 * Real.log 2 - 1` (since `e < 4 = 2 ^ 2`). -/
theorem two_mul_log_two_sub_one_pos : 0 < 2 * Real.log 2 - 1 := by
  have he4 : Real.exp 1 < (2 : ℝ) ^ 2 := by
    nlinarith [Real.exp_one_lt_three]
  have hlog : 1 < Real.log ((2 : ℝ) ^ 2) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) he4
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- First-order exponential quotient $(e^u - 1) / u$, continuously extended by `1` at `u = 0`. -/
noncomputable def expSlope (u : ℝ) : ℝ :=
  if u = 0 then 1 else (Real.exp u - 1) / u

/-- Definitional unfolding of `expSlope`. -/
theorem expSlope_def (u : ℝ) : expSlope u = if u = 0 then 1 else (Real.exp u - 1) / u := by rfl

@[simp]
theorem expSlope_zero : expSlope 0 = 1 := by
  simp [expSlope_def]

/-- Evaluation of `expSlope u` away from `0`. -/
theorem expSlope_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    expSlope u = (Real.exp u - 1) / u := by
  simp [expSlope_def, hu]

/-- Algebraic identity `u * expSlope u = exp u - 1` for all `u : ℝ`. -/
theorem mul_expSlope (u : ℝ) : u * expSlope u = Real.exp u - 1 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [expSlope_of_ne_zero hu, mul_div_cancel₀ _ hu]

/-- Second-order exponential remainder $\omega(u) = (e^u - 1 - u) / u^2$, continuously extended
by `1 / 2` at `u = 0`. -/
noncomputable def expRemOmega (u : ℝ) : ℝ :=
  if u = 0 then 1 / 2 else (Real.exp u - 1 - u) / u ^ 2

/-- Definitional unfolding of `expRemOmega`. -/
theorem expRemOmega_def (u : ℝ) :
    expRemOmega u = if u = 0 then 1 / 2 else (Real.exp u - 1 - u) / u ^ 2 := by rfl

@[simp]
theorem expRemOmega_zero : expRemOmega 0 = 1 / 2 := by
  simp [expRemOmega_def]

/-- Evaluation of `expRemOmega u` away from `0`. -/
theorem expRemOmega_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    expRemOmega u = (Real.exp u - 1 - u) / u ^ 2 := by
  simp [expRemOmega_def, hu]

/-- Algebraic identity `u ^ 2 * expRemOmega u = exp u - 1 - u` for all `u : ℝ`. -/
theorem sq_mul_expRemOmega (u : ℝ) : u ^ 2 * expRemOmega u = Real.exp u - 1 - u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [expRemOmega_of_ne_zero hu, mul_div_cancel₀ _ (pow_ne_zero 2 hu)]

/-- First exponential remainder identity $u + u^2 \omega(u) = e^u - 1$. -/
theorem add_sq_mul_expRemOmega (u : ℝ) : u + u ^ 2 * expRemOmega u = Real.exp u - 1 := by
  linarith [sq_mul_expRemOmega u]

/-- Second exponential remainder identity $u - u^2 \omega(u) = 1 + 2u - e^u$. -/
theorem sub_sq_mul_expRemOmega (u : ℝ) : u - u ^ 2 * expRemOmega u = 1 + 2 * u - Real.exp u := by
  linarith [sq_mul_expRemOmega u]

/-- The CS-SAM descent factor $\chi(\rho, \gamma) = 2 - e^\rho - \gamma \omega(\gamma) e^{3\rho}$.
-/
noncomputable def csSamChi (ρ γ : ℝ) : ℝ :=
  2 - Real.exp ρ - γ * expRemOmega γ * Real.exp (3 * ρ)

/-- Definitional unfolding of `csSamChi`. -/
theorem csSamChi_def (ρ γ : ℝ) :
    csSamChi ρ γ = 2 - Real.exp ρ - γ * expRemOmega γ * Real.exp (3 * ρ) := by rfl

@[simp, grind =]
theorem csSamChi_apply (ρ γ : ℝ) :
    csSamChi ρ γ = 2 - Real.exp ρ - γ * expRemOmega γ * Real.exp (3 * ρ) := by rfl

/-- At `ρ = 0`, `γ * csSamChi 0 γ = 1 + 2 * γ - exp γ`. -/
theorem mul_csSamChi_zero_rho (γ : ℝ) : γ * csSamChi 0 γ = 1 + 2 * γ - Real.exp γ := by
  have h := sub_sq_mul_expRemOmega γ
  calc γ * csSamChi 0 γ
      = γ * (2 - 1 - γ * expRemOmega γ * 1) := by simp [csSamChi_apply]
    _ = γ - γ ^ 2 * expRemOmega γ := by ring
    _ = 1 + 2 * γ - Real.exp γ := h

/-- The CS-SAM Fejér constant
$c_0(\rho, \gamma) = 1 - \frac{\rho (e^\rho - 1)}{2 \log 2 - 1}
- \frac{\gamma e^{3\rho}}{2 (2 \log 2 - 1)}$. -/
noncomputable def csSamC0 (ρ γ : ℝ) : ℝ :=
  1 - ρ * (Real.exp ρ - 1) / (2 * Real.log 2 - 1) -
    γ * Real.exp (3 * ρ) / (2 * (2 * Real.log 2 - 1))

/-- Definitional unfolding of `csSamC0`. -/
theorem csSamC0_def (ρ γ : ℝ) :
    csSamC0 ρ γ =
      1 - ρ * (Real.exp ρ - 1) / (2 * Real.log 2 - 1) -
        γ * Real.exp (3 * ρ) / (2 * (2 * Real.log 2 - 1)) := by rfl

@[simp, grind =]
theorem csSamC0_apply (ρ γ : ℝ) :
    csSamC0 ρ γ =
      1 - ρ * (Real.exp ρ - 1) / (2 * Real.log 2 - 1) -
        γ * Real.exp (3 * ρ) / (2 * (2 * Real.log 2 - 1)) := by rfl

/-- At `ρ = 0`, `csSamC0 0 γ = 1 - γ / (2 * (2 * Real.log 2 - 1))`. -/
theorem csSamC0_zero_rho (γ : ℝ) :
    csSamC0 0 γ = 1 - γ / (2 * (2 * Real.log 2 - 1)) := by
  simp [csSamC0_apply]

end Constants

end Papers.arxiv_2610_29192
