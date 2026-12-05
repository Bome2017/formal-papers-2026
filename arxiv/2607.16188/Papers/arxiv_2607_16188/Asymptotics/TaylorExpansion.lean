module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pearson W. Miller, "Optimal control of
   symmetry-breaking dynamics near criticality", arXiv:2607.16188,
   https://arxiv.org/abs/2607.16188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2607_16188.Formulation.CenterManifold

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.ODE.Gronwall

/-!
# Multivariate Taylor and Jacobian Asymptotic Expansions

Formalization of the third-order $O(\varepsilon^{1/2})$ Taylor expansion and state/control Jacobian
asymptotic expansions at the beginning of Section 3 of Pearson W. Miller, *"Optimal control of
symmetry-breaking dynamics near criticality"* (`arXiv:2607.16188`), under standard Lean axioms.

## Main declarations

- Mixed and control partial derivatives at criticality (`secondControlStateDerivAtOrigin`,
  `secondControlDerivAtOrigin`, `paramControlDerivAtOrigin`, `thirdControlDerivAtOrigin`,
  `thirdControlControlStateDerivAtOrigin`, `thirdStateStateControlDerivAtOrigin`,
  `thirdStateDerivBilinAtOrigin`, `stateParamDerivAtOrigin`), `ContDiffAt` cubic Taylor theorem
  (`contDiffAt_isBigO_sub_taylor_three`), and the full $O(\varepsilon^{3/2})$ expansion
  (`r_asymptotic_expansion_order_three`) with Jacobian expansions
  (`fderiv_state_asymptotic_order_zero`, `fderiv_state_asymptotic_order_one`,
  `fderiv_state_asymptotic_order_two`, `fderiv_control_asymptotic_order_zero`).

## Source correspondence

- `sec3_asymptotics.tex`: introductory expansion lines 4–17.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2607_16188

/-! ### Part 1: Multivariate `C⁴` Taylor Expansion and `O(ε^{3/2})` Asymptotics -/

section TaylorExpansion

variable {n m : ℕ}

/-- Mixed second partial derivative `∂_u ∂_c r(0, 0, 0)` evaluated as `u ↦ c ↦ r_{α j} u^α c^j`.
-/
noncomputable def secondControlStateDerivAtOrigin
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (fun u ↦ fderiv ℝ (fun c ↦ r c u 0) 0) 0

lemma secondControlStateDerivAtOrigin_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    secondControlStateDerivAtOrigin r =
      fderiv ℝ (fun u ↦ fderiv ℝ (fun c ↦ r c u 0) 0) 0 := rfl

/-- Second control partial derivative `∂_u² r(0, 0, 0)`. -/
noncomputable def secondControlDerivAtOrigin
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (fun u ↦ fderiv ℝ (fun u' ↦ r 0 u' 0) u) 0

lemma secondControlDerivAtOrigin_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    secondControlDerivAtOrigin r = fderiv ℝ (fun u ↦ fderiv ℝ (fun u' ↦ r 0 u' 0) u) 0 := rfl

/-- Mixed control-parameter partial derivative `∂_ε ∂_u r(0, 0, 0)`. -/
noncomputable def paramControlDerivAtOrigin
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  deriv (fun eps ↦ fderiv ℝ (fun u ↦ r 0 u eps) 0) 0

lemma paramControlDerivAtOrigin_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    paramControlDerivAtOrigin r = deriv (fun eps ↦ fderiv ℝ (fun u ↦ r 0 u eps) 0) 0 := rfl

/-- Third control partial derivative `∂_u³ r(0, 0, 0)` evaluated on `(u₁, u₂, u₃)`. -/
noncomputable def thirdControlDerivAtOrigin
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (u₁ u₂ u₃ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  iteratedFDeriv ℝ 3 (fun u ↦ r 0 u 0) 0 ![u₁, u₂, u₃]

lemma thirdControlDerivAtOrigin_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (u₁ u₂ u₃ : EuclideanSpace ℝ (Fin m)) :
    thirdControlDerivAtOrigin r u₁ u₂ u₃ =
      iteratedFDeriv ℝ 3 (fun u ↦ r 0 u 0) 0 ![u₁, u₂, u₃] := rfl

/-- Mixed third partial derivative `∂_u² ∂_c r(0, 0, 0)` evaluated on `(u₁, u₂, c₁)`. -/
noncomputable def thirdControlControlStateDerivAtOrigin
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (u₁ u₂ : EuclideanSpace ℝ (Fin m)) (c₁ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (fun u ↦ fderiv ℝ (fun u' ↦ fderiv ℝ (fun c ↦ r c u' 0) 0) u) 0 u₁ u₂ c₁

lemma thirdControlControlStateDerivAtOrigin_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (u₁ u₂ : EuclideanSpace ℝ (Fin m)) (c₁ : EuclideanSpace ℝ (Fin n)) :
    thirdControlControlStateDerivAtOrigin r u₁ u₂ c₁ =
      fderiv ℝ (fun u ↦ fderiv ℝ (fun u' ↦ fderiv ℝ (fun c ↦ r c u' 0) 0) u) 0 u₁ u₂ c₁ := rfl

/-- Mixed third partial derivative `∂_c² ∂_u r(0, 0, 0)` evaluated on `(c₁, c₂, u₁)`. -/
noncomputable def thirdStateStateControlDerivAtOrigin
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c₁ c₂ : EuclideanSpace ℝ (Fin n)) (u₁ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (fun c ↦ fderiv ℝ (fun c' ↦ fderiv ℝ (fun u ↦ r c' u 0) 0) c) 0 c₁ c₂ u₁

lemma thirdStateStateControlDerivAtOrigin_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c₁ c₂ : EuclideanSpace ℝ (Fin n)) (u₁ : EuclideanSpace ℝ (Fin m)) :
    thirdStateStateControlDerivAtOrigin r c₁ c₂ u₁ =
      fderiv ℝ (fun c ↦ fderiv ℝ (fun c' ↦ fderiv ℝ (fun u ↦ r c' u 0) 0) c) 0 c₁ c₂ u₁ := rfl

/-- Third state partial derivative `∂_c³ r(0, 0, 0)` as a bilinear map `(c₁, c₂) ↦ (v ↦ ...)` for
costate asymptotic expansions. -/
noncomputable def thirdStateDerivBilinAtOrigin
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c₁ c₂ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (fun c ↦ fderiv ℝ (fun c' ↦ fderiv ℝ (fun x ↦ r x 0 0) c') c) 0 c₁ c₂

lemma thirdStateDerivBilinAtOrigin_apply
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (c₁ c₂ v : EuclideanSpace ℝ (Fin n)) :
    thirdStateDerivBilinAtOrigin r c₁ c₂ v =
      fderiv ℝ (fun c ↦ fderiv ℝ (fun c' ↦ fderiv ℝ (fun x ↦ r x 0 0) c') c) 0 c₁ c₂ v := rfl

/-- Mixed second state-parameter derivative as a linear map on state directions,
`v ↦ r^m{}_{i \varepsilon} v^i`. -/
noncomputable def stateParamDerivAtOrigin
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  paramStateDerivAtOrigin r

lemma stateParamDerivAtOrigin_def
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)) :
    stateParamDerivAtOrigin r = paramStateDerivAtOrigin r := rfl

section GeneralTaylorThree

private lemma third_fderiv_symmetric_all {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (a b c : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a c b ∧
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x b a c := by
  refine ⟨TauCeti.fderiv_fderiv_fderiv_apply_comm hf (by simp) a b c, ?_⟩
  have hf1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (m := 2) (by norm_num)
  have hsym := (hf1.isSymmSndFDerivAt (by simp)).eq a b
  exact congrArg (fun L : E →L[ℝ] F ↦ L c) hsym

private lemma hasFDerivAt_trilinear_diag {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] F)
    (hsymm23 : ∀ a b c, T a b c = T a c b) (hsymm12 : ∀ a b c, T a b c = T b a c) (z : E) :
    HasFDerivAt (fun y ↦ (6⁻¹ : ℝ) • T y y y) ((2⁻¹ : ℝ) • T z z) z := by
  have h1 : HasFDerivAt (fun y : E ↦ T y y) (T.flip z + T z) z := by
    have hraw := T.hasFDerivAt.clm_apply (hasFDerivAt_id z)
    refine hraw.congr_fderiv ?_
    ext v
    simp [add_comm]
  have h2 : HasFDerivAt (fun y : E ↦ T y y y) ((3 : ℝ) • T z z) z := by
    have hraw := h1.clm_apply (hasFDerivAt_id z)
    refine hraw.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, add_apply, smul_apply, id_eq]
    rw [hsymm12 v z z, hsymm23 z v z]
    module
  refine (h2.const_smul (6⁻¹ : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply]
  module

/-- **Third-order Taylor expansion of a `C⁴` map between real normed spaces.** If `f` is `C⁴` at
`x₀`, then `f(x) = f(x₀) + Df(x₀)(x - x₀) + (1/2) D²f(x₀)(x - x₀)² + (1/6) D³f(x₀)(x - x₀)³ +
O(‖x - x₀‖⁴)` as `x → x₀`. -/
theorem contDiffAt_isBigO_sub_taylor_three {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x₀ : E} (hf : ContDiffAt ℝ 4 f x₀) :
    (fun x ↦ f x - f x₀ - fderiv ℝ f x₀ (x - x₀) -
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) x₀ (x - x₀) (x - x₀) -
        (6⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x₀ (x - x₀) (x - x₀) (x - x₀))
      =O[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ 4 := by
  let f1 := fderiv ℝ f
  let f2 := fderiv ℝ f1
  let f3 := fderiv ℝ f2
  have hf1_c3 : ContDiffAt ℝ 3 f1 x₀ := hf.fderiv_right (m := 3) (by norm_num)
  have hf_ev : ∀ᶠ y in 𝓝 x₀, HasFDerivAt f (f1 y) y := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact (hy.differentiableAt (by norm_num)).hasFDerivAt
  have hf2 : ContDiffAt ℝ 2 f x₀ := hf.of_le (by norm_num)
  have hf3 : ContDiffAt ℝ 3 f x₀ := hf.of_le (by norm_num)
  have h2_symm : ∀ a b, f2 x₀ a b = f2 x₀ b a := (hf2.isSymmSndFDerivAt (by simp)).eq
  have h3_symm := third_fderiv_symmetric_all hf3
  have hh_bigO : (fun y ↦ f1 y - f1 x₀ - f2 x₀ (y - x₀) -
      (2⁻¹ : ℝ) • f3 x₀ (y - x₀) (y - x₀)) =O[𝓝 x₀] fun y ↦ ‖y - x₀‖ ^ 3 :=
    hf1_c3.isBigO_sub_taylor_two
  let h : E → E →L[ℝ] F :=
    fun y ↦ f1 y - f1 x₀ - f2 x₀ (y - x₀) - (2⁻¹ : ℝ) • f3 x₀ (y - x₀) (y - x₀)
  let g : E → F := fun y ↦ f y - f x₀ - f1 x₀ (y - x₀) -
    (2⁻¹ : ℝ) • f2 x₀ (y - x₀) (y - x₀) - (6⁻¹ : ℝ) • f3 x₀ (y - x₀) (y - x₀) (y - x₀)
  have hg' : ∀ᶠ y in 𝓝 x₀, HasFDerivAt g (h y) y := by
    filter_upwards [hf_ev] with y hy
    have h1 : HasFDerivAt (fun z ↦ f1 x₀ (z - x₀)) (f1 x₀) y :=
      (f1 x₀).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)
    have h2 : HasFDerivAt (fun z ↦ (2⁻¹ : ℝ) • f2 x₀ (z - x₀) (z - x₀)) (f2 x₀ (y - x₀)) y := by
      have hq := ((f2 x₀).hasFDerivAt_apply_self (y - x₀)).comp y ((hasFDerivAt_id y).sub_const x₀)
      refine (hq.const_smul (2⁻¹ : ℝ)).congr_fderiv ?_
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, h2_symm v (y - x₀)]
      module
    have h3 : HasFDerivAt (fun z ↦ (6⁻¹ : ℝ) • f3 x₀ (z - x₀) (z - x₀) (z - x₀))
        ((2⁻¹ : ℝ) • f3 x₀ (y - x₀) (y - x₀)) y := by
      have ht := (hasFDerivAt_trilinear_diag (f3 x₀) (fun a b c ↦ (h3_symm a b c).1)
        (fun a b c ↦ (h3_symm a b c).2) (y - x₀)).comp y ((hasFDerivAt_id y).sub_const x₀)
      refine ht.congr_fderiv ?_
      ext v; simp
    exact (((((hy.sub_const (f x₀)).sub h1).sub h2).sub h3)).congr_fderiv (by ext v; simp [h])
  have hg_rpow : g =O[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ ((3 : ℝ) + 1) := by
    refine isBigO_norm_rpow_add_one_of_fderiv_of_apply_eq_zero (by norm_num)
      (hg'.mono fun y hy ↦ hy.differentiableAt) ?_ (by simp [g])
    exact hh_bigO.congr' (hg'.mono fun y hy ↦ hy.fderiv.symm) (.of_forall fun _ ↦ by norm_num)
  exact hg_rpow.congr' EventuallyEq.rfl (.of_forall fun _ ↦ by norm_num)

end GeneralTaylorThree

section ProductDerivatives

private abbrev StateCtrlParam (n m : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ

private def injState (n m : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] StateCtrlParam n m :=
  ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m) × ℝ)

private def injCtrl (n m : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] StateCtrlParam n m :=
  (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m) × ℝ)).comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)

private def injParam (n m : ℕ) : ℝ →L[ℝ] StateCtrlParam n m :=
  (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m) × ℝ)).comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) ℝ)

private lemma stateCtrlParam_split {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (eps : ℝ) :
    (c, u, eps) = injState n m c + injCtrl n m u + injParam n m eps := by
  ext <;> simp [injState, injCtrl, injParam]

@[simp] private lemma injState_apply {n m : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    injState n m c = (c, 0, 0) := rfl

@[simp] private lemma injCtrl_apply {n m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    injCtrl n m u = (0, u, 0) := rfl

@[simp] private lemma injParam_apply {n m : ℕ} (eps : ℝ) :
    injParam n m eps = (0, 0, eps) := rfl

private lemma injState_add_injCtrl {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    injState n m c + injCtrl n m u = (c, u, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

private lemma injCtrl_add_injState {n m : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) :
    injCtrl n m u + injState n m c = (c, u, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

private lemma injState_add_injParam {n m : ℕ} (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ) :
    injState n m c + injParam n m eps = (c, 0, eps) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

private lemma injCtrl_add_injParam {n m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (eps : ℝ) :
    injCtrl n m u + injParam n m eps = (0, u, eps) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

private lemma first_partial_eq {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Z → F} (hg : DifferentiableAt ℝ g 0) (L : A →L[ℝ] Z) (a : A) :
    fderiv ℝ (fun x ↦ g (L x)) 0 a = fderiv ℝ g 0 (L a) := by
  have hc : HasFDerivAt (fun x ↦ g (L x)) ((fderiv ℝ g 0).comp L) 0 := by
    have hg0 : HasFDerivAt g (fderiv ℝ g 0) (L 0) := by simpa only [map_zero] using hg.hasFDerivAt
    exact hg0.comp 0 L.hasFDerivAt
  rw [hc.fderiv]; rfl

private lemma second_partial_eq {A B Z F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Z → F} (hg : ContDiffAt ℝ 2 g 0) (L₁ : A →L[ℝ] Z) (L₂ : B →L[ℝ] Z) (b : B) (a : A) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ g (L₁ x + L₂ y)) 0) 0 b a =
      fderiv ℝ (fderiv ℝ g) 0 (L₂ b) (L₁ a) := by
  have hg_ev : ∀ᶠ z in 𝓝 (0 : Z), DifferentiableAt ℝ g z := by
    filter_upwards [hg.eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have hev : (fun y : B ↦ fderiv ℝ (fun x ↦ g (L₁ x + L₂ y)) 0) =ᶠ[𝓝 (0 : B)]
      fun y ↦ (fderiv ℝ g (L₂ y)).comp L₁ := by
    have hL₂0 : ContinuousAt (fun y : B ↦ L₂ y) 0 := L₂.continuous.continuousAt
    filter_upwards [hL₂0.eventually (by simpa only [map_zero] using hg_ev)] with y hy
    have haff : HasFDerivAt (fun x ↦ L₁ x + L₂ y) L₁ 0 := L₁.hasFDerivAt.add_const (L₂ y)
    have hgd : HasFDerivAt g (fderiv ℝ g (L₂ y)) (L₁ 0 + L₂ y) := by
      simpa only [map_zero, zero_add] using hy.hasFDerivAt
    exact (hgd.comp 0 haff).fderiv
  have hDg : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) (L₂ 0) := by
    rw [map_zero]
    exact ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ (fderiv ℝ g (L₂ y)).comp L₁)
      (((ContinuousLinearMap.compL ℝ A Z F).flip L₁).comp
        ((fderiv ℝ (fderiv ℝ g) 0).comp L₂)) 0 :=
    ((ContinuousLinearMap.compL ℝ A Z F).flip L₁).hasFDerivAt.comp 0 (hDg.comp 0 L₂.hasFDerivAt)
  rw [(hcomp.congr_of_eventuallyEq hev).fderiv]
  rfl

private lemma second_self_partial_eq {A Z F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Z → F} (hg : ContDiffAt ℝ 2 g 0) (L : A →L[ℝ] Z) (b a : A) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ g (L x)) y) 0 b a =
      fderiv ℝ (fderiv ℝ g) 0 (L b) (L a) := by
  have hg_ev : ∀ᶠ z in 𝓝 (0 : Z), DifferentiableAt ℝ g z := by
    filter_upwards [hg.eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have hev : (fun y : A ↦ fderiv ℝ (fun x ↦ g (L x)) y) =ᶠ[𝓝 (0 : A)]
      fun y ↦ (fderiv ℝ g (L y)).comp L := by
    have hL0 : ContinuousAt (fun y : A ↦ L y) 0 := L.continuous.continuousAt
    filter_upwards [hL0.eventually (by simpa only [map_zero] using hg_ev)] with y hy
    exact (hy.hasFDerivAt.comp y L.hasFDerivAt).fderiv
  have hDg : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) (L 0) := by
    rw [map_zero]
    exact ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ (fderiv ℝ g (L y)).comp L)
      (((ContinuousLinearMap.compL ℝ A Z F).flip L).comp
        ((fderiv ℝ (fderiv ℝ g) 0).comp L)) (0 : A) :=
    ((ContinuousLinearMap.compL ℝ A Z F).flip L).hasFDerivAt.comp (0 : A)
      (hDg.comp (0 : A) L.hasFDerivAt)
  rw [(hcomp.congr_of_eventuallyEq hev).fderiv]
  rfl

private lemma third_self_mixed_partial_eq {A B Z F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Z → F} (hg : ContDiffAt ℝ 3 g 0)
    (L₁ : A →L[ℝ] Z) (L₂ : B →L[ℝ] Z) (b₁ b₂ : B) (a : A) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ fderiv ℝ (fun x ↦ g (L₁ x + L₂ y')) 0) y) 0
        b₁ b₂ a =
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) 0 (L₂ b₁) (L₂ b₂) (L₁ a) := by
  let Φ : (Z →L[ℝ] F) →L[ℝ] (A →L[ℝ] F) := (ContinuousLinearMap.compL ℝ A Z F).flip L₁
  have hg_ev : ∀ᶠ w in 𝓝 (0 : Z), DifferentiableAt ℝ g w := by
    filter_upwards [hg.eventually (by simp)] with w hw
    exact hw.differentiableAt (by norm_num)
  have hev_inner : ∀ᶠ y' in 𝓝 (0 : B),
      fderiv ℝ (fun x ↦ g (L₁ x + L₂ y')) 0 = Φ (fderiv ℝ g (L₂ y')) := by
    have hL₂0 : ContinuousAt (fun y' : B ↦ L₂ y') 0 := L₂.continuous.continuousAt
    filter_upwards [hL₂0.eventually (by simpa only [map_zero] using hg_ev)] with y' hy'
    have haff : HasFDerivAt (fun x ↦ L₁ x + L₂ y') L₁ 0 := L₁.hasFDerivAt.add_const (L₂ y')
    have hgd : HasFDerivAt g (fderiv ℝ g (L₂ y')) (L₁ 0 + L₂ y') := by
      simpa only [map_zero, zero_add] using hy'.hasFDerivAt
    exact (hgd.comp 0 haff).fderiv
  have hev_outer : (fun y : B ↦ fderiv ℝ (fun y' ↦ fderiv ℝ (fun x ↦ g (L₁ x + L₂ y')) 0) y)
      =ᶠ[𝓝 (0 : B)] fun y ↦ fderiv ℝ (fun y' ↦ Φ (fderiv ℝ g (L₂ y'))) y := by
    obtain ⟨U, hU_sub, hU_open, h0U⟩ := eventually_nhds_iff.mp hev_inner
    filter_upwards [hU_open.mem_nhds h0U] with y hy
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hU_open.mem_nhds hy] with y' hy'
    exact hU_sub y' hy'
  have hDg_c2 : ContDiffAt ℝ 2 (fun z ↦ Φ (fderiv ℝ g z)) 0 :=
    Φ.contDiff.contDiffAt.comp 0 (hg.fderiv_right (m := 2) (by norm_num))
  rw [hev_outer.fderiv_eq, second_self_partial_eq hDg_c2 L₂ b₁ b₂]
  have hD2_ev : ∀ᶠ w in 𝓝 (0 : Z),
      fderiv ℝ (fun z ↦ Φ (fderiv ℝ g z)) w = Φ.comp (fderiv ℝ (fderiv ℝ g) w) := by
    filter_upwards [(hg.fderiv_right (m := 2) (by norm_num)).eventually (by simp)] with w hw
    exact (Φ.hasFDerivAt.comp w ((hw.differentiableAt (by norm_num)).hasFDerivAt)).fderiv
  have hD3_at : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ g)) 0 :=
    (((hg.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num))
  let Ψ : (Z →L[ℝ] Z →L[ℝ] F) →L[ℝ] (Z →L[ℝ] A →L[ℝ] F) :=
    ContinuousLinearMap.compL ℝ Z (Z →L[ℝ] F) (A →L[ℝ] F) Φ
  have hΨ := (Ψ.hasFDerivAt.comp (0 : Z) hD3_at.hasFDerivAt).congr_of_eventuallyEq hD2_ev
  rw [hΨ.fderiv]
  rfl

private lemma iteratedFDeriv_three_eq_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {x : E} (a b c : E) :
    iteratedFDeriv ℝ 3 g x ![a, b, c] = fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x a b c := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
  rfl

private lemma third_iterated_partial_eq {A Z F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Z → F} (hg : ContDiffAt ℝ 3 g 0) (L : A →L[ℝ] Z) (a₁ a₂ a₃ : A) :
    iteratedFDeriv ℝ 3 (fun x ↦ g (L x)) 0 ![a₁, a₂, a₃] =
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) 0 (L a₁) (L a₂) (L a₃) := by
  obtain ⟨u, hu_mem, hg_on⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hu_mem
  have hg_ball : ContDiffOn ℝ 3 g (Metric.ball 0 ρ) := hg_on.mono hρ_sub
  have hpre_open : IsOpen (L ⁻¹' Metric.ball 0 ρ) := Metric.isOpen_ball.preimage L.continuous
  have h0_pre : (0 : A) ∈ L ⁻¹' Metric.ball 0 ρ := by simp [hρ_pos]
  have hcomp := L.iteratedFDerivWithin_comp_right hg_ball Metric.isOpen_ball.uniqueDiffOn
    hpre_open.uniqueDiffOn (x := (0 : A)) (by simp [hρ_pos]) (i := 3) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 3 hpre_open h0_pre,
    iteratedFDerivWithin_of_isOpen 3 Metric.isOpen_ball (by simp [hρ_pos])] at hcomp
  have hval := congrArg (fun M ↦ M ![a₁, a₂, a₃]) hcomp
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply] at hval
  change iteratedFDeriv ℝ 3 (fun x ↦ g (L x)) 0 ![a₁, a₂, a₃] =
    iteratedFDeriv ℝ 3 g (L 0) (L ∘ ![a₁, a₂, a₃]) at hval
  rw [map_zero, show L ∘ ![a₁, a₂, a₃] = ![L a₁, L a₂, L a₃] by ext i; fin_cases i <;> rfl] at hval
  rw [hval, iteratedFDeriv_three_eq_fderiv]

private lemma second_param_eq {A Z F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Z → F} (hg : ContDiffAt ℝ 2 g 0) (L₁ : A →L[ℝ] Z) (L₂ : ℝ →L[ℝ] Z) (a : A) :
    deriv (fun eps ↦ fderiv ℝ (fun x ↦ g (L₁ x + L₂ eps)) 0) 0 a =
      fderiv ℝ (fderiv ℝ g) 0 (L₂ 1) (L₁ a) := by
  rw [← fderiv_apply_one_eq_deriv]
  exact second_partial_eq hg L₁ L₂ (1 : ℝ) a

private lemma d2_ctrl_state_eq {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr2 : ContDiffAt ℝ 2 (fun z : StateCtrlParam n m ↦ r z.1 z.2.1 z.2.2) 0)
    (u : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun z : StateCtrlParam n m ↦ r z.1 z.2.1 z.2.2)) 0
        (injCtrl n m u) (injState n m c) =
      secondControlStateDerivAtOrigin r u c := by
  rw [← second_partial_eq hr2 (injState n m) (injCtrl n m) u c, secondControlStateDerivAtOrigin_def]
  simp_rw [injState_add_injCtrl]

private lemma d2_param_state_eq {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr2 : ContDiffAt ℝ 2 (fun z : StateCtrlParam n m ↦ r z.1 z.2.1 z.2.2) 0)
    (c : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun z : StateCtrlParam n m ↦ r z.1 z.2.1 z.2.2)) 0
        (injParam n m 1) (injState n m c) =
      paramStateDerivAtOrigin r c := by
  rw [← second_param_eq hr2 (injState n m) (injParam n m) c, paramStateDerivAtOrigin_def]
  simp_rw [injState_add_injParam]

private lemma d2_param_ctrl_eq {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr2 : ContDiffAt ℝ 2 (fun z : StateCtrlParam n m ↦ r z.1 z.2.1 z.2.2) 0)
    (u : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (fun z : StateCtrlParam n m ↦ r z.1 z.2.1 z.2.2)) 0
        (injParam n m 1) (injCtrl n m u) =
      paramControlDerivAtOrigin r u := by
  rw [← second_param_eq hr2 (injCtrl n m) (injParam n m) u, paramControlDerivAtOrigin_def]
  simp_rw [injCtrl_add_injParam]

private lemma d3_ctrl_ctrl_state_eq {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr3 : ContDiffAt ℝ 3 (fun z : StateCtrlParam n m ↦ r z.1 z.2.1 z.2.2) 0)
    (u₁ u₂ : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z : StateCtrlParam n m ↦ r z.1 z.2.1 z.2.2))) 0
        (injCtrl n m u₁) (injCtrl n m u₂) (injState n m c) =
      thirdControlControlStateDerivAtOrigin r u₁ u₂ c := by
  rw [← third_self_mixed_partial_eq hr3 (injState n m) (injCtrl n m) u₁ u₂ c,
    thirdControlControlStateDerivAtOrigin_def]
  simp_rw [injState_add_injCtrl]

private lemma d3_state_state_ctrl_eq {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr3 : ContDiffAt ℝ 3 (fun z : StateCtrlParam n m ↦ r z.1 z.2.1 z.2.2) 0)
    (c₁ c₂ : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z : StateCtrlParam n m ↦ r z.1 z.2.1 z.2.2))) 0
        (injState n m c₁) (injState n m c₂) (injCtrl n m u) =
      thirdStateStateControlDerivAtOrigin r c₁ c₂ u := by
  rw [← third_self_mixed_partial_eq hr3 (injCtrl n m) (injState n m) c₁ c₂ u,
    thirdStateStateControlDerivAtOrigin_def]
  simp_rw [injCtrl_add_injState]

private lemma isBigO_sqrt_pow {k : ℕ} (hk : 4 ≤ k) :
    (fun eps : ℝ ↦ (Real.sqrt eps) ^ k) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos), self_mem_nhdsWithin]
    with eps heps hge
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hge] at heps
  have hs_nn : 0 ≤ Real.sqrt eps := Real.sqrt_nonneg eps
  have hs_le1 : Real.sqrt eps ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt heps.le
  have hpow : (Real.sqrt eps) ^ k ≤ (Real.sqrt eps) ^ 4 := pow_le_pow_of_le_one hs_nn hs_le1 hk
  have h4 : (Real.sqrt eps) ^ 4 = eps ^ 2 := by
    calc (Real.sqrt eps) ^ 4 = ((Real.sqrt eps) ^ 2) ^ 2 := by ring
      _ = eps ^ 2 := by rw [Real.sq_sqrt hge]
  rw [Real.norm_of_nonneg (pow_nonneg hs_nn k), Real.norm_of_nonneg (sq_nonneg eps), one_mul]
  exact hpow.trans_eq h4

private lemma isBigO_sqrt_pow_ge {j k : ℕ} (hjk : k ≤ j) :
    (fun eps : ℝ ↦ (Real.sqrt eps) ^ j) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ (Real.sqrt eps) ^ k := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos), self_mem_nhdsWithin]
    with eps heps hge
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hge] at heps
  have hs_nn : 0 ≤ Real.sqrt eps := Real.sqrt_nonneg eps
  have hs_le1 : Real.sqrt eps ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt heps.le
  rw [Real.norm_of_nonneg (pow_nonneg hs_nn j), Real.norm_of_nonneg (pow_nonneg hs_nn k), one_mul]
  exact pow_le_pow_of_le_one hs_nn hs_le1 hjk

private lemma isBigO_clm_apply_sqrt {G K : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {L : ℝ → G →L[ℝ] K} {g : ℝ → G} {a b : ℕ}
    (hL : L =O[𝓝[≥] (0 : ℝ)] fun eps ↦ (Real.sqrt eps) ^ a)
    (hg : g =O[𝓝[≥] (0 : ℝ)] fun eps ↦ (Real.sqrt eps) ^ b) :
    (fun eps ↦ L eps (g eps)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ (Real.sqrt eps) ^ (a + b) := by
  have h0 : (fun eps ↦ L eps (g eps)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ ‖L eps‖ * ‖g eps‖ :=
    Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun eps ↦ by
      rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact (L eps).le_opNorm (g eps))
  exact h0.trans ((hL.norm_left.mul hg.norm_left).congr_right fun eps ↦
    (pow_add (Real.sqrt eps) a b).symm)

private lemma isBigO_bilinear_sqrt {F G H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : ℝ → F} {g : ℝ → G} {a b : ℕ}
    (hf : f =O[𝓝[≥] (0 : ℝ)] fun eps ↦ (Real.sqrt eps) ^ a)
    (hg : g =O[𝓝[≥] (0 : ℝ)] fun eps ↦ (Real.sqrt eps) ^ b)
    (B : F →L[ℝ] G →L[ℝ] H) :
    (fun eps ↦ B (f eps) (g eps)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ (Real.sqrt eps) ^ (a + b) :=
  isBigO_clm_apply_sqrt ((B.isBigO_comp _ _).trans hf) hg

private lemma isBigO_trilinear_sqrt {F G H K : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {f : ℝ → F} {g : ℝ → G} {h : ℝ → H} {a b c : ℕ}
    (hf : f =O[𝓝[≥] (0 : ℝ)] fun eps ↦ (Real.sqrt eps) ^ a)
    (hg : g =O[𝓝[≥] (0 : ℝ)] fun eps ↦ (Real.sqrt eps) ^ b)
    (hh : h =O[𝓝[≥] (0 : ℝ)] fun eps ↦ (Real.sqrt eps) ^ c)
    (T : F →L[ℝ] G →L[ℝ] H →L[ℝ] K) :
    (fun eps ↦ T (f eps) (g eps) (h eps)) =O[𝓝[≥] (0 : ℝ)]
      fun eps ↦ (Real.sqrt eps) ^ (a + b + c) :=
  isBigO_clm_apply_sqrt (isBigO_bilinear_sqrt hf hg T) hh

private lemma isBigO_poly_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v₁ v₂ v₃ : E) :
    (fun eps : ℝ ↦ Real.sqrt eps • v₁ + eps • v₂ + (eps * Real.sqrt eps) • v₃)
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ Real.sqrt eps := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖v₁‖ + ‖v₂‖ + ‖v₃‖, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos), self_mem_nhdsWithin]
    with eps heps hge
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hge] at heps
  have hs : 0 ≤ Real.sqrt eps := Real.sqrt_nonneg eps
  have hs1 : Real.sqrt eps ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt heps.le
  have h1 : ‖Real.sqrt eps • v₁‖ ≤ Real.sqrt eps * ‖v₁‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs]
  have h2 : ‖eps • v₂‖ ≤ Real.sqrt eps * ‖v₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg hge]
    exact mul_le_mul_of_nonneg_right
      (calc eps = Real.sqrt eps * Real.sqrt eps := (Real.mul_self_sqrt hge).symm
        _ ≤ Real.sqrt eps * 1 := mul_le_mul_of_nonneg_left hs1 hs
        _ = Real.sqrt eps := mul_one _) (norm_nonneg v₂)
  have h3 : ‖(eps * Real.sqrt eps) • v₃‖ ≤ Real.sqrt eps * ‖v₃‖ := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hge hs)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hs heps.le) (norm_nonneg v₃)
  calc ‖Real.sqrt eps • v₁ + eps • v₂ + (eps * Real.sqrt eps) • v₃‖
    _ ≤ ‖Real.sqrt eps • v₁ + eps • v₂‖ + ‖(eps * Real.sqrt eps) • v₃‖ := norm_add_le _ _
    _ ≤ (‖Real.sqrt eps • v₁‖ + ‖eps • v₂‖) + ‖(eps * Real.sqrt eps) • v₃‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (Real.sqrt eps * ‖v₁‖ + Real.sqrt eps * ‖v₂‖) + Real.sqrt eps * ‖v₃‖ :=
        add_le_add (add_le_add h1 h2) h3
    _ = (‖v₁‖ + ‖v₂‖ + ‖v₃‖) * ‖Real.sqrt eps‖ := by
        rw [Real.norm_of_nonneg hs]; ring

private lemma r_taylor_coeff_eq_o2 {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr2P : ContDiffAt ℝ 2 (fun z : StateCtrlParam n m ↦ r z.1 z.2.1 z.2.2) 0)
    (c₁ c₂ : EuclideanSpace ℝ (Fin n)) (u₁ u₂ : EuclideanSpace ℝ (Fin m)) :
    let rP : StateCtrlParam n m → EuclideanSpace ℝ (Fin n) := fun z ↦ r z.1 z.2.1 z.2.2
    let z₁ := injState n m c₁ + injCtrl n m u₁
    let z₂ := injState n m c₂ + injCtrl n m u₂ + injParam n m 1
    fderiv ℝ rP 0 z₂ + (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ rP) 0 z₁ z₁ =
      fderiv ℝ (fun x ↦ r x 0 0) 0 c₂ + controlJacobianAtOrigin r u₂ +
        (1 / 2 : ℝ) • secondStateDerivAtOrigin r c₁ c₁ + paramDerivAtOrigin r +
        secondControlStateDerivAtOrigin r u₁ c₁ +
        (1 / 2 : ℝ) • secondControlDerivAtOrigin r u₁ u₁ := by
  intro rP z₁ z₂
  let D1 := fderiv ℝ rP 0
  let D2 := fderiv ℝ (fderiv ℝ rP) 0
  have h2_symm : ∀ a b, D2 a b = D2 b a := (hr2P.isSymmSndFDerivAt (by simp)).eq
  have hr1 : DifferentiableAt ℝ rP 0 := hr2P.differentiableAt (by simp)
  have hD1_z2 : D1 z₂ = fderiv ℝ (fun x ↦ r x 0 0) 0 c₂ + controlJacobianAtOrigin r u₂ +
      paramDerivAtOrigin r := by
    simp only [D1, z₂, map_add]
    rw [← first_partial_eq hr1 (injState n m) c₂, ← first_partial_eq hr1 (injCtrl n m) u₂,
      ← first_partial_eq hr1 (injParam n m) 1, fderiv_apply_one_eq_deriv]
    rfl
  have hD2_cc : D2 (injState n m c₁) (injState n m c₁) = secondStateDerivAtOrigin r c₁ c₁ := by
    rw [← second_self_partial_eq hr2P (injState n m) c₁ c₁]; rfl
  have hD2_uc : D2 (injCtrl n m u₁) (injState n m c₁) =
      secondControlStateDerivAtOrigin r u₁ c₁ := d2_ctrl_state_eq hr2P u₁ c₁
  have hD2_uu : D2 (injCtrl n m u₁) (injCtrl n m u₁) =
      secondControlDerivAtOrigin r u₁ u₁ := by
    rw [← second_self_partial_eq hr2P (injCtrl n m) u₁ u₁]; rfl
  have hD2_z1 : D2 z₁ z₁ = secondStateDerivAtOrigin r c₁ c₁ +
      (2 : ℝ) • secondControlStateDerivAtOrigin r u₁ c₁ +
      secondControlDerivAtOrigin r u₁ u₁ := by
    simp only [z₁, map_add, add_apply]
    rw [h2_symm (injState n m c₁) (injCtrl n m u₁), hD2_cc, hD2_uc, hD2_uu, two_smul]
    abel
  change D1 z₂ + (2⁻¹ : ℝ) • D2 z₁ z₁ = _
  rw [hD1_z2, hD2_z1]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_div]
  ring

private lemma r_taylor_coeff_eq_o3 {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr3P : ContDiffAt ℝ 3 (fun z : StateCtrlParam n m ↦ r z.1 z.2.1 z.2.2) 0)
    (c₁ c₂ c₃ : EuclideanSpace ℝ (Fin n)) (u₁ u₂ u₃ : EuclideanSpace ℝ (Fin m)) :
    let rP : StateCtrlParam n m → EuclideanSpace ℝ (Fin n) := fun z ↦ r z.1 z.2.1 z.2.2
    let z₁ := injState n m c₁ + injCtrl n m u₁
    let z₂ := injState n m c₂ + injCtrl n m u₂ + injParam n m 1
    let z₃ := injState n m c₃ + injCtrl n m u₃
    fderiv ℝ rP 0 z₃ + fderiv ℝ (fderiv ℝ rP) 0 z₁ z₂ +
        (6⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ rP)) 0 z₁ z₁ z₁ =
      fderiv ℝ (fun x ↦ r x 0 0) 0 c₃ + secondStateDerivAtOrigin r c₁ c₂ +
        (1 / 6 : ℝ) • thirdStateDerivAtOrigin r c₁ c₁ c₁ + paramStateDerivAtOrigin r c₁ +
        controlJacobianAtOrigin r u₃ + secondControlStateDerivAtOrigin r u₂ c₁ +
        secondControlStateDerivAtOrigin r u₁ c₂ + secondControlDerivAtOrigin r u₂ u₁ +
        paramControlDerivAtOrigin r u₁ + (1 / 6 : ℝ) • thirdControlDerivAtOrigin r u₁ u₁ u₁ +
        (1 / 2 : ℝ) • thirdControlControlStateDerivAtOrigin r u₁ u₁ c₁ +
        (1 / 2 : ℝ) • thirdStateStateControlDerivAtOrigin r c₁ c₁ u₁ := by
  intro rP z₁ z₂ z₃
  let D1 := fderiv ℝ rP 0
  let D2 := fderiv ℝ (fderiv ℝ rP) 0
  let D3 := fderiv ℝ (fderiv ℝ (fderiv ℝ rP)) 0
  have hr2P : ContDiffAt ℝ 2 rP 0 := hr3P.of_le (by norm_num)
  have h2_symm : ∀ a b, D2 a b = D2 b a := (hr2P.isSymmSndFDerivAt (by simp)).eq
  have h3_symm := third_fderiv_symmetric_all hr3P
  have hr1 : DifferentiableAt ℝ rP 0 := hr2P.differentiableAt (by simp)
  have hD1_z3 : D1 z₃ = fderiv ℝ (fun x ↦ r x 0 0) 0 c₃ + controlJacobianAtOrigin r u₃ := by
    simp only [D1, z₃, map_add]
    rw [← first_partial_eq hr1 (injState n m) c₃, ← first_partial_eq hr1 (injCtrl n m) u₃]
    rfl
  have hD2_cc : D2 (injState n m c₁) (injState n m c₂) = secondStateDerivAtOrigin r c₁ c₂ := by
    rw [← second_self_partial_eq hr2P (injState n m) c₁ c₂]; rfl
  have hD2_cu2 : D2 (injState n m c₁) (injCtrl n m u₂) =
      secondControlStateDerivAtOrigin r u₂ c₁ :=
    (h2_symm (injState n m c₁) (injCtrl n m u₂)).trans (d2_ctrl_state_eq hr2P u₂ c₁)
  have hD2_ce : D2 (injState n m c₁) (injParam n m 1) = paramStateDerivAtOrigin r c₁ :=
    (h2_symm (injState n m c₁) (injParam n m 1)).trans (d2_param_state_eq hr2P c₁)
  have hD2_uc2 : D2 (injCtrl n m u₁) (injState n m c₂) =
      secondControlStateDerivAtOrigin r u₁ c₂ := d2_ctrl_state_eq hr2P u₁ c₂
  have hD2_uu : D2 (injCtrl n m u₁) (injCtrl n m u₂) =
      secondControlDerivAtOrigin r u₂ u₁ := by
    rw [h2_symm (injCtrl n m u₁) (injCtrl n m u₂),
      ← second_self_partial_eq hr2P (injCtrl n m) u₂ u₁]; rfl
  have hD2_ue : D2 (injCtrl n m u₁) (injParam n m 1) = paramControlDerivAtOrigin r u₁ :=
    (h2_symm (injCtrl n m u₁) (injParam n m 1)).trans (d2_param_ctrl_eq hr2P u₁)
  have hD2_z12 : D2 z₁ z₂ = secondStateDerivAtOrigin r c₁ c₂ +
      secondControlStateDerivAtOrigin r u₂ c₁ + paramStateDerivAtOrigin r c₁ +
      secondControlStateDerivAtOrigin r u₁ c₂ + secondControlDerivAtOrigin r u₂ u₁ +
      paramControlDerivAtOrigin r u₁ := by
    simp only [z₁, z₂, map_add, add_apply]
    rw [hD2_cc, hD2_cu2, hD2_ce, hD2_uc2, hD2_uu, hD2_ue]
    abel
  have hD3_ccc : D3 (injState n m c₁) (injState n m c₁) (injState n m c₁) =
      thirdStateDerivAtOrigin r c₁ c₁ c₁ := by
    rw [← third_iterated_partial_eq hr3P (injState n m) c₁ c₁ c₁]; rfl
  have hD3_uuu : D3 (injCtrl n m u₁) (injCtrl n m u₁) (injCtrl n m u₁) =
      thirdControlDerivAtOrigin r u₁ u₁ u₁ := by
    rw [← third_iterated_partial_eq hr3P (injCtrl n m) u₁ u₁ u₁]; rfl
  have hD3_uuc : D3 (injCtrl n m u₁) (injCtrl n m u₁) (injState n m c₁) =
      thirdControlControlStateDerivAtOrigin r u₁ u₁ c₁ := d3_ctrl_ctrl_state_eq hr3P u₁ u₁ c₁
  have hD3_ccu : D3 (injState n m c₁) (injState n m c₁) (injCtrl n m u₁) =
      thirdStateStateControlDerivAtOrigin r c₁ c₁ u₁ := d3_state_state_ctrl_eq hr3P c₁ c₁ u₁
  have hD3_z1 : D3 z₁ z₁ z₁ = thirdStateDerivAtOrigin r c₁ c₁ c₁ +
      (3 : ℝ) • thirdStateStateControlDerivAtOrigin r c₁ c₁ u₁ +
      (3 : ℝ) • thirdControlControlStateDerivAtOrigin r u₁ u₁ c₁ +
      thirdControlDerivAtOrigin r u₁ u₁ u₁ := by
    let C := injState n m c₁
    let U := injCtrl n m u₁
    have h_ucc : D3 U C C = D3 C C U := by
      rw [(h3_symm U C C).2, (h3_symm C U C).1]
    have h_cuc : D3 C U C = D3 C C U := (h3_symm C U C).1
    have h_cuu : D3 C U U = D3 U U C := by
      rw [(h3_symm C U U).2, (h3_symm U C U).1]
    have h_ucu : D3 U C U = D3 U U C := (h3_symm U C U).1
    change D3 (C + U) (C + U) (C + U) = _
    simp only [map_add, add_apply]
    rw [h_ucc, h_cuc, h_cuu, h_ucu, hD3_ccc, hD3_ccu, hD3_uuc, hD3_uuu]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  change D1 z₃ + D2 z₁ z₂ + (6⁻¹ : ℝ) • D3 z₁ z₁ z₁ = _
  rw [hD1_z3, hD2_z12, hD3_z1]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_div]
  ring

end ProductDerivatives

/-- **Full third-order `O(ε^{1/2})` asymptotic expansion of the nonlinear dynamics `r(c, u, ε)`**
with `O(ε²)` remainder as `ε → 0⁺`, matching every term at orders `ε^{1/2}`, `ε`, and `ε^{3/2}`.
-/
theorem r_asymptotic_expansion_order_three
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr0 : r 0 0 0 = 0)
    (hr4 : ContDiffAt ℝ 4 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0)
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (c₁ c₂ c₃ : EuclideanSpace ℝ (Fin n)) (u₁ u₂ u₃ : EuclideanSpace ℝ (Fin m))
    (hc_exp : (fun eps ↦ c eps - (Real.sqrt eps • c₁ + eps • c₂ + (eps * Real.sqrt eps) • c₃))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2)
    (hu_exp : (fun eps ↦ u eps - (Real.sqrt eps • u₁ + eps • u₂ + (eps * Real.sqrt eps) • u₃))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2) :
    let r_o1 : EuclideanSpace ℝ (Fin n) :=
      fderiv ℝ (fun x ↦ r x 0 0) 0 c₁ + controlJacobianAtOrigin r u₁
    let r_o2 : EuclideanSpace ℝ (Fin n) :=
      fderiv ℝ (fun x ↦ r x 0 0) 0 c₂ + controlJacobianAtOrigin r u₂ +
        (1 / 2 : ℝ) • secondStateDerivAtOrigin r c₁ c₁ + paramDerivAtOrigin r +
        secondControlStateDerivAtOrigin r u₁ c₁ + (1 / 2 : ℝ) • secondControlDerivAtOrigin r u₁ u₁
    let r_o3 : EuclideanSpace ℝ (Fin n) :=
      fderiv ℝ (fun x ↦ r x 0 0) 0 c₃ + secondStateDerivAtOrigin r c₁ c₂ +
        (1 / 6 : ℝ) • thirdStateDerivAtOrigin r c₁ c₁ c₁ + paramStateDerivAtOrigin r c₁ +
        controlJacobianAtOrigin r u₃ + secondControlStateDerivAtOrigin r u₂ c₁ +
        secondControlStateDerivAtOrigin r u₁ c₂ + secondControlDerivAtOrigin r u₂ u₁ +
        paramControlDerivAtOrigin r u₁ + (1 / 6 : ℝ) • thirdControlDerivAtOrigin r u₁ u₁ u₁ +
        (1 / 2 : ℝ) • thirdControlControlStateDerivAtOrigin r u₁ u₁ c₁ +
        (1 / 2 : ℝ) • thirdStateStateControlDerivAtOrigin r c₁ c₁ u₁
    (fun eps ↦ r (c eps) (u eps) eps -
        (Real.sqrt eps • r_o1 + eps • r_o2 + (eps * Real.sqrt eps) • r_o3))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
  intro r_o1 r_o2 r_o3
  let Z := StateCtrlParam n m
  let rP : Z → EuclideanSpace ℝ (Fin n) := fun z ↦ r z.1 z.2.1 z.2.2
  have hr4P : ContDiffAt ℝ 4 rP 0 := hr4
  let cHat : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun eps ↦ Real.sqrt eps • c₁ + eps • c₂ + (eps * Real.sqrt eps) • c₃
  let uHat : ℝ → EuclideanSpace ℝ (Fin m) :=
    fun eps ↦ Real.sqrt eps • u₁ + eps • u₂ + (eps * Real.sqrt eps) • u₃
  let zHat : ℝ → Z := fun eps ↦ (cHat eps, uHat eps, eps)
  let zAct : ℝ → Z := fun eps ↦ (c eps, u eps, eps)
  have hzHat_cont : Continuous zHat :=
    (((Real.continuous_sqrt.smul continuous_const).add (continuous_id.smul continuous_const)).add
      ((continuous_id.mul Real.continuous_sqrt).smul continuous_const)).prodMk
      ((((Real.continuous_sqrt.smul continuous_const).add
        (continuous_id.smul continuous_const)).add
        ((continuous_id.mul Real.continuous_sqrt).smul continuous_const)).prodMk continuous_id)
  have hzHat_tend : Tendsto zHat (𝓝[≥] (0 : ℝ)) (𝓝 (0 : Z)) := by
    have h0 : zHat 0 = (0 : Z) := by ext <;> simp [zHat, cHat, uHat]
    conv_rhs => rw [← h0]
    exact hzHat_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcHat_tend : Tendsto cHat (𝓝[≥] (0 : ℝ)) (𝓝 0) :=
    (continuous_fst.tendsto (0 : Z)).comp hzHat_tend
  have huHat_tend : Tendsto uHat (𝓝[≥] (0 : ℝ)) (𝓝 0) :=
    ((continuous_fst.comp continuous_snd).tendsto (0 : Z)).comp hzHat_tend
  have hpow2_tend : Tendsto (fun eps : ℝ ↦ eps ^ 2) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    conv_rhs => rw [← h0]
    exact (continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hc_tend : Tendsto c (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    simpa only [cHat, sub_add_cancel, add_zero] using
      (hc_exp.trans_tendsto hpow2_tend).add hcHat_tend
  have hu_tend : Tendsto u (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    simpa only [uHat, sub_add_cancel, add_zero] using
      (hu_exp.trans_tendsto hpow2_tend).add huHat_tend
  have hzAct_tend : Tendsto zAct (𝓝[≥] (0 : ℝ)) (𝓝 (0 : Z)) := by
    have he_tend : Tendsto (fun eps : ℝ ↦ eps) (𝓝[≥] (0 : ℝ)) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    exact hc_tend.prodMk_nhds (hu_tend.prodMk_nhds he_tend)
  have hlip : (fun eps ↦ rP (zAct eps) - rP (zHat eps)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
    have hr1P : ContDiffAt ℝ 1 rP 0 := hr4P.of_le (by norm_num)
    obtain ⟨K, s, hs_mem, hK⟩ := hr1P.exists_lipschitzOnWith
    have h_ev : ∀ᶠ eps in 𝓝[≥] (0 : ℝ),
        ‖rP (zAct eps) - rP (zHat eps)‖ ≤ (K : ℝ) * ‖zAct eps - zHat eps‖ := by
      filter_upwards [hzAct_tend hs_mem, hzHat_tend hs_mem] with eps h1 h2
      simpa only [dist_eq_norm] using hK.norm_sub_le h1 h2
    have hz_diff : (fun eps ↦ zAct eps - zHat eps) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
      have hc_b : (fun eps ↦ injState n m (c eps - cHat eps)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 :=
        ((injState n m).isBigO_comp _ _).trans hc_exp
      have hu_b : (fun eps ↦ injCtrl n m (u eps - uHat eps)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 :=
        ((injCtrl n m).isBigO_comp _ _).trans hu_exp
      have heq : (fun eps ↦ zAct eps - zHat eps) =
          fun eps ↦ injState n m (c eps - cHat eps) + injCtrl n m (u eps - uHat eps) := by
        ext eps : 1
        dsimp only [zAct, zHat]
        rw [stateCtrlParam_split (c eps) (u eps) eps,
          stateCtrlParam_split (cHat eps) (uHat eps) eps, map_sub, map_sub]
        abel
      rw [heq]
      exact hc_b.add hu_b
    exact (Asymptotics.IsBigO.of_bound (K : ℝ) h_ev).trans hz_diff
  let z₁ : Z := injState n m c₁ + injCtrl n m u₁
  let z₂ : Z := injState n m c₂ + injCtrl n m u₂ + injParam n m 1
  let z₃ : Z := injState n m c₃ + injCtrl n m u₃
  have hzHat_split : ∀ᶠ eps in 𝓝[≥] (0 : ℝ),
      zHat eps = Real.sqrt eps • z₁ + eps • z₂ + (eps * Real.sqrt eps) • z₃ := by
    filter_upwards with eps
    change (cHat eps, uHat eps, eps) = _
    rw [stateCtrlParam_split (cHat eps) (uHat eps) eps]
    simp only [cHat, uHat, z₁, z₂, z₃, map_add, map_smul, smul_add]
    have h1 : injParam n m eps = eps • injParam n m 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [h1]
    abel
  have hzHat_bigO : zHat =O[𝓝[≥] (0 : ℝ)] fun eps ↦ Real.sqrt eps :=
    (isBigO_poly_half z₁ z₂ z₃).congr' (hzHat_split.mono fun _ h ↦ h.symm) EventuallyEq.rfl
  let D1 := fderiv ℝ rP 0
  let D2 := fderiv ℝ (fderiv ℝ rP) 0
  let D3 := fderiv ℝ (fderiv ℝ (fderiv ℝ rP)) 0
  have htay : (fun eps ↦ rP (zHat eps) - rP 0 - D1 (zHat eps) -
      (2⁻¹ : ℝ) • D2 (zHat eps) (zHat eps) - (6⁻¹ : ℝ) • D3 (zHat eps) (zHat eps) (zHat eps))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
    have hcomp := (contDiffAt_isBigO_sub_taylor_three hr4P).comp_tendsto hzHat_tend
    have hpow4 : (fun eps ↦ ‖zHat eps‖ ^ 4) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 :=
      (hzHat_bigO.norm_left.pow 4).trans (isBigO_sqrt_pow (le_refl 4))
    refine (hcomp.congr' (Eventually.of_forall fun eps ↦ ?_)
      (Eventually.of_forall fun eps ↦ by simp)).trans hpow4
    simp only [Function.comp_apply, sub_zero, D1, D2, D3]
  have hrP0 : rP 0 = 0 := hr0
  have hD1_eq : ∀ᶠ eps in 𝓝[≥] (0 : ℝ), D1 (zHat eps) =
      Real.sqrt eps • D1 z₁ + eps • D1 z₂ + (eps * Real.sqrt eps) • D1 z₃ := by
    filter_upwards [hzHat_split] with eps heps
    rw [heps, map_add, map_add, map_smul, map_smul, map_smul]
  have hr2P : ContDiffAt ℝ 2 rP 0 := hr4P.of_le (by norm_num)
  have hr3P : ContDiffAt ℝ 3 rP 0 := hr4P.of_le (by norm_num)
  have h2_symm : ∀ a b, D2 a b = D2 b a := (hr2P.isSymmSndFDerivAt (by simp)).eq
  have hs1 : (fun eps : ℝ ↦ Real.sqrt eps • z₁) =O[𝓝[≥] (0 : ℝ)]
      fun eps ↦ (Real.sqrt eps) ^ 1 :=
    Asymptotics.IsBigO.of_bound ‖z₁‖ (Filter.Eventually.of_forall fun eps ↦ by
      rw [pow_one, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg eps), mul_comm])
  have hs2 : (fun eps : ℝ ↦ eps • z₂) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ (Real.sqrt eps) ^ 2 :=
    Asymptotics.IsBigO.of_bound ‖z₂‖ (by
      filter_upwards [self_mem_nhdsWithin] with eps hge
      rw [norm_smul, Real.norm_of_nonneg hge,
        Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg eps) 2), Real.sq_sqrt hge, mul_comm])
  have hs3 : (fun eps : ℝ ↦ (eps * Real.sqrt eps) • z₃) =O[𝓝[≥] (0 : ℝ)]
      fun eps ↦ (Real.sqrt eps) ^ 3 :=
    Asymptotics.IsBigO.of_bound ‖z₃‖ (by
      filter_upwards [self_mem_nhdsWithin] with eps hge
      have hs := Real.sqrt_nonneg eps
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hge hs),
        Real.norm_of_nonneg (pow_nonneg hs 3), show (Real.sqrt eps) ^ 3 = eps * Real.sqrt eps by
          calc (Real.sqrt eps) ^ 3 = (Real.sqrt eps) ^ 2 * Real.sqrt eps := by ring
            _ = eps * Real.sqrt eps := by rw [Real.sq_sqrt hge], mul_comm])
  have hs_rem2 : (fun eps : ℝ ↦ eps • z₂ + (eps * Real.sqrt eps) • z₃) =O[𝓝[≥] (0 : ℝ)]
      fun eps ↦ (Real.sqrt eps) ^ 2 :=
    hs2.add (hs3.trans (isBigO_sqrt_pow_ge (by norm_num)))
  have hD2_rem : (fun eps ↦ (2⁻¹ : ℝ) • D2 (zHat eps) (zHat eps) -
      (eps • ((2⁻¹ : ℝ) • D2 z₁ z₁) + (eps * Real.sqrt eps) • D2 z₁ z₂))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
    let p₁₂ : ℝ → Z := fun eps ↦ Real.sqrt eps • z₁ + eps • z₂
    let p₃ : ℝ → Z := fun eps ↦ (eps * Real.sqrt eps) • z₃
    have hp12 : p₁₂ =O[𝓝[≥] (0 : ℝ)] fun eps ↦ (Real.sqrt eps) ^ 1 :=
      hs1.add (hs2.trans (isBigO_sqrt_pow_ge (by norm_num)))
    have hsplit_p : ∀ᶠ eps in 𝓝[≥] (0 : ℝ), zHat eps = p₁₂ eps + p₃ eps := by
      filter_upwards [hzHat_split] with eps heps; exact heps
    have hp3_err : (fun eps ↦ D2 (p₁₂ eps) (p₃ eps) + D2 (p₃ eps) (p₁₂ eps) +
        D2 (p₃ eps) (p₃ eps)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 :=
      (((isBigO_bilinear_sqrt hp12 hs3 D2).trans (isBigO_sqrt_pow (by norm_num))).add
        ((isBigO_bilinear_sqrt hs3 hp12 D2).trans (isBigO_sqrt_pow (by norm_num)))).add
        ((isBigO_bilinear_sqrt hs3 hs3 D2).trans (isBigO_sqrt_pow (by norm_num)))
    have h22 : (fun eps ↦ D2 (eps • z₂) (eps • z₂)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 :=
      (isBigO_bilinear_sqrt hs2 hs2 D2).trans (isBigO_sqrt_pow (by norm_num))
    have hcomb := (hp3_err.add h22).const_smul_left (2⁻¹ : ℝ)
    refine hcomb.congr' ?_ EventuallyEq.rfl
    filter_upwards [hsplit_p, self_mem_nhdsWithin] with eps heps hge
    dsimp only [Pi.smul_apply]
    have h1 : D2 (zHat eps) (zHat eps) = D2 (p₁₂ eps) (p₁₂ eps) +
        (D2 (p₁₂ eps) (p₃ eps) + D2 (p₃ eps) (p₁₂ eps) + D2 (p₃ eps) (p₃ eps)) := by
      rw [heps]
      simp only [map_add, add_apply]
      abel
    have h2 : (2⁻¹ : ℝ) • D2 (p₁₂ eps) (p₁₂ eps) =
        eps • ((2⁻¹ : ℝ) • D2 z₁ z₁) + (eps * Real.sqrt eps) • D2 z₁ z₂ +
          (2⁻¹ : ℝ) • D2 (eps • z₂) (eps • z₂) := by
      have hp12_expand : D2 (p₁₂ eps) (p₁₂ eps) =
          (Real.sqrt eps * Real.sqrt eps) • D2 z₁ z₁ +
            ((eps * Real.sqrt eps) • D2 z₁ z₂ + (Real.sqrt eps * eps) • D2 z₂ z₁) +
            D2 (eps • z₂) (eps • z₂) := by
        dsimp only [p₁₂]
        simp only [map_add, add_apply]
        have ha : D2 (Real.sqrt eps • z₁) (Real.sqrt eps • z₁) =
            (Real.sqrt eps * Real.sqrt eps) • D2 z₁ z₁ := by
          simp [map_smul, smul_apply, smul_smul]
        have hb : D2 (Real.sqrt eps • z₁) (eps • z₂) = (eps * Real.sqrt eps) • D2 z₁ z₂ := by
          simp [map_smul, smul_apply, smul_smul]
        have hc : D2 (eps • z₂) (Real.sqrt eps • z₁) = (Real.sqrt eps * eps) • D2 z₂ z₁ := by
          simp [map_smul, smul_apply, smul_smul]
        rw [ha, hb, hc]
        abel
      rw [hp12_expand, Real.mul_self_sqrt hge, h2_symm z₂ z₁, smul_add, smul_add,
        ← add_smul, smul_smul, smul_smul, smul_smul]
      have hc1 : (2⁻¹ : ℝ) * eps = eps * 2⁻¹ := mul_comm _ _
      have hc2 : (2⁻¹ : ℝ) * (eps * Real.sqrt eps + Real.sqrt eps * eps) =
          eps * Real.sqrt eps := by ring
      rw [hc1, hc2]
    simp only [h1, smul_add, h2]
    abel
  have hD3_rem : (fun eps ↦ (6⁻¹ : ℝ) • D3 (zHat eps) (zHat eps) (zHat eps) -
      (eps * Real.sqrt eps) • ((6⁻¹ : ℝ) • D3 z₁ z₁ z₁))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
    let p₁ : ℝ → Z := fun eps ↦ Real.sqrt eps • z₁
    let rem : ℝ → Z := fun eps ↦ eps • z₂ + (eps * Real.sqrt eps) • z₃
    have hsplit_p : ∀ᶠ eps in 𝓝[≥] (0 : ℝ), zHat eps = p₁ eps + rem eps := by
      filter_upwards [hzHat_split] with eps heps; rw [heps, add_assoc]
    have htr1 : (fun eps ↦ D3 (p₁ eps) (p₁ eps) (rem eps) + D3 (p₁ eps) (rem eps) (p₁ eps) +
        D3 (p₁ eps) (rem eps) (rem eps) + D3 (rem eps) (p₁ eps) (p₁ eps) +
        D3 (rem eps) (p₁ eps) (rem eps) + D3 (rem eps) (rem eps) (p₁ eps) +
        D3 (rem eps) (rem eps) (rem eps)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 :=
      (((((((isBigO_trilinear_sqrt hs1 hs1 hs_rem2 D3).trans (isBigO_sqrt_pow (by norm_num))).add
        ((isBigO_trilinear_sqrt hs1 hs_rem2 hs1 D3).trans (isBigO_sqrt_pow (by norm_num)))).add
        ((isBigO_trilinear_sqrt hs1 hs_rem2 hs_rem2 D3).trans (isBigO_sqrt_pow (by norm_num)))).add
        ((isBigO_trilinear_sqrt hs_rem2 hs1 hs1 D3).trans (isBigO_sqrt_pow (by norm_num)))).add
        ((isBigO_trilinear_sqrt hs_rem2 hs1 hs_rem2 D3).trans (isBigO_sqrt_pow (by norm_num)))).add
        ((isBigO_trilinear_sqrt hs_rem2 hs_rem2 hs1 D3).trans (isBigO_sqrt_pow (by norm_num)))).add
        ((isBigO_trilinear_sqrt hs_rem2 hs_rem2 hs_rem2 D3).trans (isBigO_sqrt_pow (by norm_num)))
    refine (htr1.const_smul_left (6⁻¹ : ℝ)).congr' ?_ EventuallyEq.rfl
    filter_upwards [hsplit_p, self_mem_nhdsWithin] with eps heps hge
    dsimp only [Pi.smul_apply]
    have hexp : D3 (zHat eps) (zHat eps) (zHat eps) = D3 (p₁ eps) (p₁ eps) (p₁ eps) +
        (D3 (p₁ eps) (p₁ eps) (rem eps) + D3 (p₁ eps) (rem eps) (p₁ eps) +
          D3 (p₁ eps) (rem eps) (rem eps) + D3 (rem eps) (p₁ eps) (p₁ eps) +
          D3 (rem eps) (p₁ eps) (rem eps) + D3 (rem eps) (rem eps) (p₁ eps) +
          D3 (rem eps) (rem eps) (rem eps)) := by
      rw [heps]
      simp only [map_add, add_apply]
      abel
    have hp1_cube : (6⁻¹ : ℝ) • D3 (p₁ eps) (p₁ eps) (p₁ eps) =
        (eps * Real.sqrt eps) • ((6⁻¹ : ℝ) • D3 z₁ z₁ z₁) := by
      dsimp only [p₁]
      simp only [map_smul, smul_apply, smul_smul]
      have hcube : (6⁻¹ : ℝ) * (Real.sqrt eps * (Real.sqrt eps * Real.sqrt eps)) =
          (eps * Real.sqrt eps) * 6⁻¹ := by
        rw [← mul_assoc (Real.sqrt eps), Real.mul_self_sqrt hge]; ring
      rw [hcube]
    simp only [hexp, smul_add, hp1_cube]
    abel
  have hr_o1_eq : D1 z₁ = r_o1 := by
    have hr1 : DifferentiableAt ℝ rP 0 := hr2P.differentiableAt (by simp)
    simp only [D1, z₁, map_add, r_o1]
    rw [← first_partial_eq hr1 (injState n m) c₁, ← first_partial_eq hr1 (injCtrl n m) u₁]
    rfl
  have hr_o2_eq : D1 z₂ + (2⁻¹ : ℝ) • D2 z₁ z₁ = r_o2 := r_taylor_coeff_eq_o2 hr2P c₁ c₂ u₁ u₂
  have hr_o3_eq : D1 z₃ + D2 z₁ z₂ + (6⁻¹ : ℝ) • D3 z₁ z₁ z₁ = r_o3 :=
    r_taylor_coeff_eq_o3 hr3P c₁ c₂ c₃ u₁ u₂ u₃
  have hsum := ((hlip.add htay).add hD2_rem).add hD3_rem
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [hD1_eq] with eps hD1e
  change _ = rP (zAct eps) - _
  rw [hrP0, hD1e, ← hr_o1_eq, ← hr_o2_eq, ← hr_o3_eq]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
  ring

private lemma fderiv_r_state_eq_comp
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (c : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (eps : ℝ)
    (hdiff : DifferentiableAt ℝ
      (fun z : StateCtrlParam n m ↦ r z.1 z.2.1 z.2.2) (c, u, eps)) :
    fderiv ℝ (fun x ↦ r x u eps) c =
      (fderiv ℝ (fun z : StateCtrlParam n m ↦ r z.1 z.2.1 z.2.2) (c, u, eps)).comp
        (injState n m) := by
  have hg : HasFDerivAt (fun x ↦ (x, u, eps)) (injState n m) c :=
    ((hasFDerivAt_id c).prodMk ((hasFDerivAt_const u c).prodMk
      (hasFDerivAt_const eps c))).congr_fderiv
      (by ext v : 1; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [injState])
  change fderiv ℝ ((fun z : StateCtrlParam n m ↦ r z.1 z.2.1 z.2.2) ∘ fun x ↦ (x, u, eps)) c = _
  exact (hdiff.hasFDerivAt.comp c hg).fderiv

private lemma fderiv_r_state_zero_eq_comp
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hdiff : DifferentiableAt ℝ (fun z : StateCtrlParam n m ↦ r z.1 z.2.1 z.2.2) 0) :
    fderiv ℝ (fun x ↦ r x 0 0) 0 =
      (fderiv ℝ (fun z : StateCtrlParam n m ↦ r z.1 z.2.1 z.2.2) 0).comp (injState n m) :=
  fderiv_r_state_eq_comp 0 0 0 hdiff

/-- Zeroth-order asymptotic convergence of the state Jacobian `∂_c r(c(ε), u(ε), ε)` to
`∂_c r(0, 0, 0)` with `O(ε^{1/2})` error when `c, u = O(ε^{1/2})`. -/
theorem fderiv_state_asymptotic_order_zero
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0)
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hc : c =O[𝓝[≥] (0 : ℝ)] Real.sqrt) (hu : u =O[𝓝[≥] (0 : ℝ)] Real.sqrt) :
    (fun eps ↦ fderiv ℝ (fun x ↦ r x (u eps) eps) (c eps) - fderiv ℝ (fun x ↦ r x 0 0) 0)
      =O[𝓝[≥] (0 : ℝ)] Real.sqrt := by
  let Z := StateCtrlParam n m
  let rP : Z → EuclideanSpace ℝ (Fin n) := fun z ↦ r z.1 z.2.1 z.2.2
  have hr2P : ContDiffAt ℝ 2 rP 0 := hr2
  let zAct : ℝ → Z := fun eps ↦ (c eps, u eps, eps)
  have hsqrt_tend : Tendsto Real.sqrt (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hc_tend : Tendsto c (𝓝[≥] (0 : ℝ)) (𝓝 0) := hc.trans_tendsto hsqrt_tend
  have hu_tend : Tendsto u (𝓝[≥] (0 : ℝ)) (𝓝 0) := hu.trans_tendsto hsqrt_tend
  have hz_tend : Tendsto zAct (𝓝[≥] (0 : ℝ)) (𝓝 (0 : Z)) := by
    have he : Tendsto (fun eps : ℝ ↦ eps) (𝓝[≥] (0 : ℝ)) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    exact hc_tend.prodMk_nhds (hu_tend.prodMk_nhds he)
  have hz_bigO : zAct =O[𝓝[≥] (0 : ℝ)] Real.sqrt := by
    have he : (fun eps : ℝ ↦ eps) =O[𝓝[≥] (0 : ℝ)] Real.sqrt :=
      Asymptotics.IsBigO.of_bound 1 (by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos),
          self_mem_nhdsWithin] with eps heps hge
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hge] at heps
        have hs : 0 ≤ Real.sqrt eps := Real.sqrt_nonneg eps
        have hs1 : Real.sqrt eps ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt heps.le
        rw [Real.norm_of_nonneg hge, Real.norm_of_nonneg hs, one_mul]
        conv_lhs => rw [← Real.mul_self_sqrt hge]
        exact mul_le_of_le_one_right hs hs1)
    have hsplit : zAct = fun eps ↦ injState n m (c eps) + injCtrl n m (u eps) +
        injParam n m eps := by
      ext eps : 1; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [zAct, injState, injCtrl, injParam]
    rw [hsplit]
    exact ((((injState n m).isBigO_comp _ _).trans hc).add
      (((injCtrl n m).isBigO_comp _ _).trans hu)).add (((injParam n m).isBigO_comp _ _).trans he)
  have hDr_lip : (fun z : Z ↦ fderiv ℝ rP z - fderiv ℝ rP 0) =O[𝓝 (0 : Z)] fun z ↦ z :=
    (((hr2P.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).isBigO_sub).congr_right
      fun z ↦ sub_zero z
  have hDr_ev := (hDr_lip.comp_tendsto hz_tend).trans hz_bigO
  have hdiff_ev : ∀ᶠ eps in 𝓝[≥] (0 : ℝ), DifferentiableAt ℝ rP (zAct eps) := by
    have h_open : ∀ᶠ z in 𝓝 (0 : Z), ContDiffAt ℝ 2 rP z := hr2P.eventually (by simp)
    filter_upwards [hz_tend.eventually h_open] with eps heps
    exact heps.differentiableAt (by norm_num)
  refine ((((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) Z
    (EuclideanSpace ℝ (Fin n))).flip (injState n m)).isBigO_comp _ _).trans hDr_ev).congr' ?_
    EventuallyEq.rfl
  filter_upwards [hdiff_ev] with eps heps
  rw [fderiv_r_state_eq_comp (c eps) (u eps) eps heps,
    fderiv_r_state_eq_comp 0 0 0 (hr2P.differentiableAt (by norm_num))]
  rfl

/-- Zeroth-order asymptotic convergence of the control Jacobian `∂_u r(c(ε), u(ε), ε)` to
`controlJacobianAtOrigin r` with `O(ε^{1/2})` error when `c, u = O(ε^{1/2})`. -/
theorem fderiv_control_asymptotic_order_zero
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0)
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hc : c =O[𝓝[≥] (0 : ℝ)] Real.sqrt) (hu : u =O[𝓝[≥] (0 : ℝ)] Real.sqrt) :
    (fun eps ↦ fderiv ℝ (fun v ↦ r (c eps) v eps) (u eps) - controlJacobianAtOrigin r)
      =O[𝓝[≥] (0 : ℝ)] Real.sqrt := by
  let Z := StateCtrlParam n m
  let rP : Z → EuclideanSpace ℝ (Fin n) := fun z ↦ r z.1 z.2.1 z.2.2
  have hr2P : ContDiffAt ℝ 2 rP 0 := hr2
  let zAct : ℝ → Z := fun eps ↦ (c eps, u eps, eps)
  have hsqrt_tend : Tendsto Real.sqrt (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hc_tend : Tendsto c (𝓝[≥] (0 : ℝ)) (𝓝 0) := hc.trans_tendsto hsqrt_tend
  have hu_tend : Tendsto u (𝓝[≥] (0 : ℝ)) (𝓝 0) := hu.trans_tendsto hsqrt_tend
  have hz_tend : Tendsto zAct (𝓝[≥] (0 : ℝ)) (𝓝 (0 : Z)) := by
    have he : Tendsto (fun eps : ℝ ↦ eps) (𝓝[≥] (0 : ℝ)) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    exact hc_tend.prodMk_nhds (hu_tend.prodMk_nhds he)
  have hz_bigO : zAct =O[𝓝[≥] (0 : ℝ)] Real.sqrt := by
    have he : (fun eps : ℝ ↦ eps) =O[𝓝[≥] (0 : ℝ)] Real.sqrt :=
      Asymptotics.IsBigO.of_bound 1 (by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos),
          self_mem_nhdsWithin] with eps heps hge
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hge] at heps
        have hs : 0 ≤ Real.sqrt eps := Real.sqrt_nonneg eps
        have hs1 : Real.sqrt eps ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt heps.le
        rw [Real.norm_of_nonneg hge, Real.norm_of_nonneg hs, one_mul]
        conv_lhs => rw [← Real.mul_self_sqrt hge]
        exact mul_le_of_le_one_right hs hs1)
    have hsplit : zAct = fun eps ↦ injState n m (c eps) + injCtrl n m (u eps) +
        injParam n m eps := by
      ext eps : 1; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [zAct, injState, injCtrl, injParam]
    rw [hsplit]
    exact ((((injState n m).isBigO_comp _ _).trans hc).add
      (((injCtrl n m).isBigO_comp _ _).trans hu)).add (((injParam n m).isBigO_comp _ _).trans he)
  have hDr_lip : (fun z : Z ↦ fderiv ℝ rP z - fderiv ℝ rP 0) =O[𝓝 (0 : Z)] fun z ↦ z :=
    (((hr2P.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).isBigO_sub).congr_right
      fun z ↦ sub_zero z
  have hDr_ev := (hDr_lip.comp_tendsto hz_tend).trans hz_bigO
  have hdiff_ev : ∀ᶠ eps in 𝓝[≥] (0 : ℝ), DifferentiableAt ℝ rP (zAct eps) := by
    have h_open : ∀ᶠ z in 𝓝 (0 : Z), ContDiffAt ℝ 2 rP z := hr2P.eventually (by simp)
    filter_upwards [hz_tend.eventually h_open] with eps heps
    exact heps.differentiableAt (by norm_num)
  refine ((((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m)) Z
    (EuclideanSpace ℝ (Fin n))).flip (injCtrl n m)).isBigO_comp _ _).trans hDr_ev).congr' ?_
    EventuallyEq.rfl
  filter_upwards [hdiff_ev] with eps heps
  have h1 : fderiv ℝ (fun v ↦ r (c eps) v eps) (u eps) =
      (fderiv ℝ rP (zAct eps)).comp (injCtrl n m) := by
    have hg : HasFDerivAt (fun v ↦ (c eps, v, eps)) (injCtrl n m) (u eps) :=
      ((hasFDerivAt_const (c eps) (u eps)).prodMk ((hasFDerivAt_id (u eps)).prodMk
        (hasFDerivAt_const eps (u eps)))).congr_fderiv
        (by ext v : 1; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [injCtrl])
    change fderiv ℝ (rP ∘ fun v ↦ (c eps, v, eps)) (u eps) = _
    exact (heps.hasFDerivAt.comp (u eps) hg).fderiv
  have h0 : controlJacobianAtOrigin r = (fderiv ℝ rP 0).comp (injCtrl n m) := by
    have hr0 : DifferentiableAt ℝ rP 0 := hr2P.differentiableAt (by norm_num)
    rw [controlJacobianAtOrigin_def]
    change fderiv ℝ (rP ∘ injCtrl n m) 0 = _
    exact (hr0.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin m)) (injCtrl n m).hasFDerivAt).fderiv
  rw [h1, h0]
  rfl

/-- First-order asymptotic expansion of the state Jacobian `∂_c r(c(ε), u(ε), ε)` up to `O(ε)`
remainder when `c = √ε c₁ + O(ε)` and `u = √ε u₁ + O(ε)`. -/
theorem fderiv_state_asymptotic_order_one
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr3 : ContDiffAt ℝ 3 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0)
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (c₁ : EuclideanSpace ℝ (Fin n)) (u₁ : EuclideanSpace ℝ (Fin m))
    (hc : (fun eps ↦ c eps - Real.sqrt eps • c₁) =O[𝓝[≥] (0 : ℝ)] id)
    (hu : (fun eps ↦ u eps - Real.sqrt eps • u₁) =O[𝓝[≥] (0 : ℝ)] id) :
    (fun eps ↦ fderiv ℝ (fun x ↦ r x (u eps) eps) (c eps) -
        (fderiv ℝ (fun x ↦ r x 0 0) 0 +
          Real.sqrt eps • (secondStateDerivAtOrigin r c₁ + secondControlStateDerivAtOrigin r u₁)))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps := by
  let Z := StateCtrlParam n m
  let rP : Z → EuclideanSpace ℝ (Fin n) := fun z ↦ r z.1 z.2.1 z.2.2
  have hr3P : ContDiffAt ℝ 3 rP 0 := hr3
  let zAct : ℝ → Z := fun eps ↦ (c eps, u eps, eps)
  let z₁ : Z := injState n m c₁ + injCtrl n m u₁
  have hc_tend : Tendsto c (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    have hrem := hc.trans_tendsto (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
    have h1 : Tendsto (fun eps ↦ Real.sqrt eps • c₁) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
      have h0 : Real.sqrt 0 • c₁ = 0 := by simp
      conv_rhs => rw [← h0]
      exact (Real.continuous_sqrt.smul continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    simpa only [sub_add_cancel, add_zero] using hrem.add h1
  have hu_tend : Tendsto u (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    have hrem := hu.trans_tendsto (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
    have h1 : Tendsto (fun eps ↦ Real.sqrt eps • u₁) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
      have h0 : Real.sqrt 0 • u₁ = 0 := by simp
      conv_rhs => rw [← h0]
      exact (Real.continuous_sqrt.smul continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    simpa only [sub_add_cancel, add_zero] using hrem.add h1
  have hz_tend : Tendsto zAct (𝓝[≥] (0 : ℝ)) (𝓝 (0 : Z)) := by
    have he : Tendsto (fun eps : ℝ ↦ eps) (𝓝[≥] (0 : ℝ)) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    exact hc_tend.prodMk_nhds (hu_tend.prodMk_nhds he)
  have hz_rem : (fun eps ↦ zAct eps - Real.sqrt eps • z₁) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps := by
    have heq : (fun eps ↦ zAct eps - Real.sqrt eps • z₁) = fun eps ↦
        injState n m (c eps - Real.sqrt eps • c₁) +
          injCtrl n m (u eps - Real.sqrt eps • u₁) + injParam n m eps := by
      ext eps : 1
      dsimp only [zAct, z₁]
      rw [stateCtrlParam_split (c eps) (u eps) eps]
      simp only [map_sub, map_smul, smul_add]
      abel
    rw [heq]
    exact ((((injState n m).isBigO_comp _ _).trans hc).add
      (((injCtrl n m).isBigO_comp _ _).trans hu)).add
        (((injParam n m).isBigO_comp _ _).trans (Asymptotics.isBigO_refl _ _))
  have hz_bigO : zAct =O[𝓝[≥] (0 : ℝ)] Real.sqrt := by
    have h1 : (fun eps ↦ Real.sqrt eps • z₁) =O[𝓝[≥] (0 : ℝ)] Real.sqrt :=
      Asymptotics.IsBigO.of_bound ‖z₁‖ (Filter.Eventually.of_forall fun eps ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg eps), mul_comm])
    have h2 : (fun eps : ℝ ↦ eps) =O[𝓝[≥] (0 : ℝ)] Real.sqrt :=
      Asymptotics.IsBigO.of_bound 1 (by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos),
          self_mem_nhdsWithin] with eps heps hge
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hge] at heps
        have hs := Real.sqrt_nonneg eps
        have hs1 : Real.sqrt eps ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt heps.le
        rw [Real.norm_of_nonneg hge, Real.norm_of_nonneg hs, one_mul]
        conv_lhs => rw [← Real.mul_self_sqrt hge]
        exact mul_le_of_le_one_right hs hs1)
    simpa only [sub_add_cancel] using (hz_rem.trans h2).add h1
  have hDr_tay : (fun z : Z ↦ fderiv ℝ rP z - fderiv ℝ rP 0 -
      fderiv ℝ (fderiv ℝ rP) 0 z) =O[𝓝 (0 : Z)] fun z ↦ ‖z‖ ^ 2 := by
    have hD2 : ContDiffAt ℝ 2 (fderiv ℝ rP) 0 := hr3P.fderiv_right (m := 2) (by norm_num)
    let g : Z → Z →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      fun z ↦ fderiv ℝ rP z - fderiv ℝ rP 0 - fderiv ℝ (fderiv ℝ rP) 0 (z - 0)
    have hg' : ∀ᶠ z in 𝓝 (0 : Z),
        HasFDerivAt g (fderiv ℝ (fderiv ℝ rP) z - fderiv ℝ (fderiv ℝ rP) 0) z := by
      filter_upwards [hD2.eventually (by simp)] with z hz
      exact (((hz.differentiableAt (by norm_num)).hasFDerivAt.sub_const _).sub
        ((fderiv ℝ (fderiv ℝ rP) 0).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const 0)))
        |>.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    have h_lip : (fun z ↦ fderiv ℝ (fderiv ℝ rP) z - fderiv ℝ (fderiv ℝ rP) 0) =O[𝓝 (0 : Z)]
        fun z ↦ z - 0 :=
      ((hD2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).isBigO_sub
    have hg_rpow : g =O[𝓝 (0 : Z)] fun z ↦ ‖z - 0‖ ^ ((1 : ℝ) + 1) := by
      refine isBigO_norm_rpow_add_one_of_fderiv_of_apply_eq_zero zero_le_one
        (hg'.mono fun _ hz ↦ hz.differentiableAt) ?_ (by simp [g])
      refine (h_lip.congr' (hg'.mono fun _ hz ↦ hz.fderiv.symm) EventuallyEq.rfl).trans ?_
      simpa using (Asymptotics.isBigO_refl (fun z : Z ↦ z - 0) (𝓝 0)).norm_right
    exact hg_rpow.congr' (.of_forall fun z ↦ by simp [g])
      (.of_forall fun z ↦ by simp only [sub_zero]; norm_num)
  have h1 : ((fun z : Z ↦ fderiv ℝ rP z - fderiv ℝ rP 0 - fderiv ℝ (fderiv ℝ rP) 0 z) ∘ zAct)
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps :=
    (hDr_tay.comp_tendsto hz_tend).trans ((hz_bigO.norm_left.pow 2).trans
      (Asymptotics.IsBigO.of_bound 1 (by
        filter_upwards [self_mem_nhdsWithin] with eps hge
        rw [Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg eps) 2), Real.sq_sqrt hge,
          Real.norm_of_nonneg hge, one_mul])))
  have h2 := ((fderiv ℝ (fderiv ℝ rP) 0).isBigO_comp _ _).trans hz_rem
  have htot := h1.add h2
  have hcomp_op : (fun eps ↦ fderiv ℝ rP (zAct eps) - fderiv ℝ rP 0 -
      Real.sqrt eps • fderiv ℝ (fderiv ℝ rP) 0 z₁) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps := by
    refine htot.congr' (Filter.Eventually.of_forall fun eps ↦ ?_) EventuallyEq.rfl
    simp only [Function.comp_apply, map_sub, map_smul]
    abel
  let Φ := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) Z
    (EuclideanSpace ℝ (Fin n))).flip (injState n m)
  have hdiff_ev : ∀ᶠ eps in 𝓝[≥] (0 : ℝ), DifferentiableAt ℝ rP (zAct eps) := by
    filter_upwards [hz_tend.eventually (hr3P.eventually (by simp))] with eps heps
    exact heps.differentiableAt (by norm_num)
  have hD2_id : Φ (fderiv ℝ (fderiv ℝ rP) 0 z₁) =
      secondStateDerivAtOrigin r c₁ + secondControlStateDerivAtOrigin r u₁ := by
    ext v : 1
    have hr2P : ContDiffAt ℝ 2 rP 0 := hr3P.of_le (by norm_num)
    simp only [Φ, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, z₁, map_add, add_apply]
    have hst : fderiv ℝ (fderiv ℝ rP) 0 (injState n m c₁) (injState n m v) =
        secondStateDerivAtOrigin r c₁ v := by
      rw [← second_self_partial_eq hr2P (injState n m) c₁ v]; rfl
    have hct : fderiv ℝ (fderiv ℝ rP) 0 (injCtrl n m u₁) (injState n m v) =
        secondControlStateDerivAtOrigin r u₁ v := d2_ctrl_state_eq hr2P u₁ v
    rw [hst, hct]
  refine ((Φ.isBigO_comp _ _).trans hcomp_op).congr' ?_ EventuallyEq.rfl
  filter_upwards [hdiff_ev] with eps heps
  rw [← hD2_id]
  simp only [map_sub, map_smul, Φ, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  rw [fderiv_r_state_eq_comp (c eps) (u eps) eps heps,
    fderiv_r_state_zero_eq_comp (hr3P.differentiableAt (by norm_num))]
  dsimp only [rP, zAct]
  abel

/-- Second-order asymptotic expansion of the state Jacobian `∂_c r(c(ε), u(ε), ε)` up to
`O(ε^{3/2})` remainder when `c = √ε c₁ + ε c₂ + O(ε^{3/2})` and `u = O(ε^{3/2})` (covering
the weak-control scaling where `u = O(ε^{3/2})`). -/
theorem fderiv_state_asymptotic_order_two
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr4 : ContDiffAt ℝ 4 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0)
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (c₁ c₂ : EuclideanSpace ℝ (Fin n))
    (hc : (fun eps ↦ c eps - (Real.sqrt eps • c₁ + eps • c₂))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps)
    (hu : u =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps) :
    (fun eps ↦ fderiv ℝ (fun x ↦ r x (u eps) eps) (c eps) -
        (fderiv ℝ (fun x ↦ r x 0 0) 0 +
          Real.sqrt eps • secondStateDerivAtOrigin r c₁ +
          eps • (secondStateDerivAtOrigin r c₂ + stateParamDerivAtOrigin r +
            (1 / 2 : ℝ) • thirdStateDerivBilinAtOrigin r c₁ c₁)))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps := by
  let Z := StateCtrlParam n m
  let rP : Z → EuclideanSpace ℝ (Fin n) := fun z ↦ r z.1 z.2.1 z.2.2
  have hr4P : ContDiffAt ℝ 4 rP 0 := hr4
  let zAct : ℝ → Z := fun eps ↦ (c eps, u eps, eps)
  let z₁ : Z := injState n m c₁
  let z₂ : Z := injState n m c₂ + injParam n m 1
  have h15_tend : Tendsto (fun eps : ℝ ↦ eps * Real.sqrt eps) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    have h0 : (0 : ℝ) * Real.sqrt 0 = 0 := by simp
    conv_rhs => rw [← h0]
    exact (continuous_id.mul Real.continuous_sqrt).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hc_tend : Tendsto c (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    have hrem := hc.trans_tendsto h15_tend
    have h1 : Tendsto (fun eps ↦ Real.sqrt eps • c₁ + eps • c₂) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
      have h0 : Real.sqrt 0 • c₁ + (0 : ℝ) • c₂ = 0 := by simp
      conv_rhs => rw [← h0]
      exact ((Real.continuous_sqrt.smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_add_cancel, add_zero] using hrem.add h1
  have hu_tend : Tendsto u (𝓝[≥] (0 : ℝ)) (𝓝 0) := hu.trans_tendsto h15_tend
  have hz_tend : Tendsto zAct (𝓝[≥] (0 : ℝ)) (𝓝 (0 : Z)) := by
    have he : Tendsto (fun eps : ℝ ↦ eps) (𝓝[≥] (0 : ℝ)) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    exact hc_tend.prodMk_nhds (hu_tend.prodMk_nhds he)
  have hz_rem : (fun eps ↦ zAct eps - (Real.sqrt eps • z₁ + eps • z₂))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps := by
    have heq : (fun eps ↦ zAct eps - (Real.sqrt eps • z₁ + eps • z₂)) = fun eps ↦
        injState n m (c eps - (Real.sqrt eps • c₁ + eps • c₂)) + injCtrl n m (u eps) := by
      ext eps : 1
      dsimp only [zAct, z₁, z₂]
      rw [stateCtrlParam_split (c eps) (u eps) eps,
        show injParam n m eps = eps • injParam n m 1 by rw [← map_smul, smul_eq_mul, mul_one]]
      simp only [map_sub, map_add, map_smul, smul_add]
      abel
    rw [heq]
    exact (((injState n m).isBigO_comp _ _).trans hc).add
      (((injCtrl n m).isBigO_comp _ _).trans hu)
  have hz_bigO : zAct =O[𝓝[≥] (0 : ℝ)] Real.sqrt := by
    have h_sub : (fun eps ↦ Real.sqrt eps • z₁ + eps • z₂) =O[𝓝[≥] (0 : ℝ)] Real.sqrt :=
      (isBigO_poly_half z₁ z₂ 0).congr' (.of_forall fun eps ↦ by simp) EventuallyEq.rfl
    have h15_sqrt : (fun eps : ℝ ↦ eps * Real.sqrt eps) =O[𝓝[≥] (0 : ℝ)] Real.sqrt :=
      Asymptotics.IsBigO.of_bound 1 (by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos),
          self_mem_nhdsWithin] with eps heps hge
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hge] at heps
        have hs := Real.sqrt_nonneg eps
        rw [Real.norm_of_nonneg (mul_nonneg hge hs), Real.norm_of_nonneg hs, one_mul]
        exact mul_le_of_le_one_left hs heps.le)
    simpa only [sub_add_cancel] using (hz_rem.trans h15_sqrt).add h_sub
  let D2 := fderiv ℝ (fderiv ℝ rP) 0
  let D3 := fderiv ℝ (fderiv ℝ (fderiv ℝ rP)) 0
  have hDr_tay : (fun z : Z ↦ fderiv ℝ rP z - fderiv ℝ rP 0 - D2 z - (2⁻¹ : ℝ) • D3 z z)
      =O[𝓝 (0 : Z)] fun z ↦ ‖z‖ ^ 3 :=
    ((hr4P.fderiv_right (m := 3) (by norm_num)).isBigO_sub_taylor_two).congr'
      (.of_forall fun z ↦ by simp [D2, D3]) (.of_forall fun z ↦ by simp)
  have h1 : ((fun z : Z ↦ fderiv ℝ rP z - fderiv ℝ rP 0 - D2 z - (2⁻¹ : ℝ) • D3 z z) ∘ zAct)
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps :=
    (hDr_tay.comp_tendsto hz_tend).trans ((hz_bigO.norm_left.pow 3).trans
      (Asymptotics.IsBigO.of_bound 1 (by
        filter_upwards [self_mem_nhdsWithin] with eps hge
        have hs := Real.sqrt_nonneg eps
        rw [Real.norm_of_nonneg (pow_nonneg hs 3), one_mul,
          Real.norm_of_nonneg (mul_nonneg hge hs)]
        exact le_of_eq (calc (Real.sqrt eps) ^ 3 = (Real.sqrt eps) ^ 2 * Real.sqrt eps := by ring
          _ = eps * Real.sqrt eps := by rw [Real.sq_sqrt hge]))))
  have h2 := (D2.isBigO_comp _ _).trans hz_rem
  have hs1 : (fun eps : ℝ ↦ Real.sqrt eps • z₁) =O[𝓝[≥] (0 : ℝ)]
      fun eps ↦ (Real.sqrt eps) ^ 1 :=
    Asymptotics.IsBigO.of_bound ‖z₁‖ (Filter.Eventually.of_forall fun eps ↦ by
      rw [pow_one, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg eps), mul_comm])
  have hz_rem_sq : (fun eps ↦ zAct eps - Real.sqrt eps • z₁) =O[𝓝[≥] (0 : ℝ)]
      fun eps ↦ (Real.sqrt eps) ^ 2 := by
    have h_eps2 : (fun eps : ℝ ↦ eps • z₂) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ (Real.sqrt eps) ^ 2 :=
      Asymptotics.IsBigO.of_bound ‖z₂‖ (by
        filter_upwards [self_mem_nhdsWithin] with eps hge
        rw [norm_smul, Real.norm_of_nonneg hge,
          Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg eps) 2), Real.sq_sqrt hge, mul_comm])
    have h_rem3 : (fun eps : ℝ ↦ eps * Real.sqrt eps) =O[𝓝[≥] (0 : ℝ)]
        fun eps ↦ (Real.sqrt eps) ^ 2 :=
      (Asymptotics.IsBigO.of_bound 1 (by
        filter_upwards [self_mem_nhdsWithin] with eps hge
        have hs := Real.sqrt_nonneg eps
        rw [Real.norm_of_nonneg (mul_nonneg hge hs), Real.norm_of_nonneg (pow_nonneg hs 3),
          one_mul]
        exact le_of_eq (calc eps * Real.sqrt eps
            = (Real.sqrt eps) ^ 2 * Real.sqrt eps := by rw [Real.sq_sqrt hge]
          _ = (Real.sqrt eps) ^ 3 := by ring))).trans (isBigO_sqrt_pow_ge (by norm_num))
    simpa only [sub_add_eq_sub_sub, sub_add_cancel] using (hz_rem.trans h_rem3).add h_eps2
  have h3_rem : (fun eps ↦ (2⁻¹ : ℝ) • D3 (zAct eps) (zAct eps) -
      eps • ((2⁻¹ : ℝ) • D3 z₁ z₁)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps := by
    let p₁ : ℝ → Z := fun eps ↦ Real.sqrt eps • z₁
    let rem : ℝ → Z := fun eps ↦ zAct eps - p₁ eps
    have h_p3 : (fun eps ↦ D3 (p₁ eps) (rem eps) + D3 (rem eps) (p₁ eps) +
        D3 (rem eps) (rem eps)) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps := by
      have h15 : (fun eps : ℝ ↦ (Real.sqrt eps) ^ 3) =O[𝓝[≥] (0 : ℝ)]
          fun eps ↦ eps * Real.sqrt eps :=
        Asymptotics.IsBigO.of_bound 1 (by
          filter_upwards [self_mem_nhdsWithin] with eps hge
          have hs := Real.sqrt_nonneg eps
          rw [Real.norm_of_nonneg (pow_nonneg hs 3), Real.norm_of_nonneg (mul_nonneg hge hs),
            one_mul]
          exact le_of_eq (calc (Real.sqrt eps) ^ 3
              = (Real.sqrt eps) ^ 2 * Real.sqrt eps := by ring
            _ = eps * Real.sqrt eps := by rw [Real.sq_sqrt hge]))
      exact (((isBigO_bilinear_sqrt hs1 hz_rem_sq D3).trans h15).add
        ((isBigO_bilinear_sqrt hz_rem_sq hs1 D3).trans h15)).add
        ((isBigO_bilinear_sqrt hz_rem_sq hz_rem_sq D3).trans
          ((isBigO_sqrt_pow_ge (by norm_num)).trans h15))
    refine (h_p3.const_smul_left (2⁻¹ : ℝ)).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with eps hge
    dsimp only [Pi.smul_apply]
    have hsplit : zAct eps = p₁ eps + rem eps := by simp [rem]
    have hexp : D3 (zAct eps) (zAct eps) = D3 (p₁ eps) (p₁ eps) +
        (D3 (p₁ eps) (rem eps) + D3 (rem eps) (p₁ eps) + D3 (rem eps) (rem eps)) := by
      rw [hsplit]
      simp only [map_add, add_apply]
      abel
    have hp1_sq : (2⁻¹ : ℝ) • D3 (p₁ eps) (p₁ eps) = eps • ((2⁻¹ : ℝ) • D3 z₁ z₁) := by
      dsimp only [p₁]
      simp only [map_smul, smul_apply, smul_smul]
      rw [Real.mul_self_sqrt hge, mul_comm (2⁻¹ : ℝ) eps]
    simp only [hexp, smul_add, hp1_sq]
    abel
  have hcomp_op : (fun eps ↦ fderiv ℝ rP (zAct eps) - fderiv ℝ rP 0 -
      Real.sqrt eps • D2 z₁ - eps • (D2 z₂ + (2⁻¹ : ℝ) • D3 z₁ z₁))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * Real.sqrt eps := by
    refine ((h1.add h2).add h3_rem).congr' (Filter.Eventually.of_forall fun eps ↦ ?_)
      EventuallyEq.rfl
    simp only [Function.comp_apply, map_sub, map_add, map_smul, smul_add]
    abel
  let Φ := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) Z
    (EuclideanSpace ℝ (Fin n))).flip (injState n m)
  have hdiff_ev : ∀ᶠ eps in 𝓝[≥] (0 : ℝ), DifferentiableAt ℝ rP (zAct eps) := by
    filter_upwards [hz_tend.eventually (hr4P.eventually (by simp))] with eps heps
    exact heps.differentiableAt (by norm_num)
  have hr3 : ContDiffAt ℝ 3 rP 0 := hr4P.of_le (by norm_num)
  have hr2 : ContDiffAt ℝ 2 rP 0 := hr3.of_le (by norm_num)
  have hD2_z1 : Φ (D2 z₁) = secondStateDerivAtOrigin r c₁ := by
    ext v : 1
    change D2 (injState n m c₁) (injState n m v) = _
    rw [← second_self_partial_eq hr2 (injState n m) c₁ v]; rfl
  have hD2_z2 : Φ (D2 z₂ + (2⁻¹ : ℝ) • D3 z₁ z₁) = secondStateDerivAtOrigin r c₂ +
      stateParamDerivAtOrigin r + (1 / 2 : ℝ) • thirdStateDerivBilinAtOrigin r c₁ c₁ := by
    ext v : 1
    have hc2 : D2 (injState n m c₂) (injState n m v) = secondStateDerivAtOrigin r c₂ v := by
      rw [← second_self_partial_eq hr2 (injState n m) c₂ v]; rfl
    have he1 : D2 (injParam n m 1) (injState n m v) = stateParamDerivAtOrigin r v := by
      rw [stateParamDerivAtOrigin_def]
      exact d2_param_state_eq hr2 v
    have h3 : D3 (injState n m c₁) (injState n m c₁) (injState n m v) =
        thirdStateDerivBilinAtOrigin r c₁ c₁ v := by
      rw [thirdStateDerivBilinAtOrigin_apply, ← iteratedFDeriv_three_eq_fderiv c₁ c₁ v]
      exact (third_iterated_partial_eq hr3 (injState n m) c₁ c₁ v).symm
    simp only [Φ, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, z₁, z₂, map_add, add_apply, smul_apply, one_div]
    rw [hc2, he1, h3]
  refine ((Φ.isBigO_comp _ _).trans hcomp_op).congr' ?_ EventuallyEq.rfl
  filter_upwards [hdiff_ev] with eps heps
  rw [← hD2_z1, ← hD2_z2]
  simp only [map_sub, map_smul, Φ, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  rw [fderiv_r_state_eq_comp (c eps) (u eps) eps heps,
    fderiv_r_state_zero_eq_comp (hr4P.differentiableAt (by norm_num))]
  dsimp only [rP, zAct]
  abel

end TaylorExpansion

end Papers.arxiv_2607_16188
