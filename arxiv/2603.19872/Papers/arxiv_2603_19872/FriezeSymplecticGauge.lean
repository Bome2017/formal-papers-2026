module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Tabachnikov, "On continuous 2-frieze
   patterns", arXiv:2603.19872, https://arxiv.org/abs/2603.19872. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2603_19872.ContinuousFrieze
public import Papers.arxiv_2603_19872.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar Flag Normalization, Virasoro Tangent Space, and $\mathfrak{sl}_2$ Gauge Slice

This module develops the planar gauge-fixing and curve-deformation framework needed for Theorem
`\label{thm:cfrsymp}` (`Draft5.tex`, Section 2, lines 176–180): $\mathrm{SL}_2(\mathbb{R})$
basepoint flag normalization at $x = 0$, positivity of $\Gamma_1(x)$ on $(0, T)$, planar
unimodular tangent vectors (`IsFriezeTangentVec`), the Virasoro isomorphism
`virasoroCurveVec` / `virasoroGenerator`, the unique $\mathfrak{sl}_2(\mathbb{R})$ gauge slice
at $x = 0$, infinitesimal frieze variations (`friezeVar`), and genuine smooth 1-parameter
`IsFriezeCurveLift` realizations (`exists_smooth_frieze_deformation`). All results are proved
unconditionally under standard Lean axioms.

## Main declarations

* **Flag normalization & basepoint positivity**: `IsFriezeFlagLift2`, `frameMatrix2`,
  `friezeFlagNormMatrix`, `friezeFlagNormSL2`, `isFriezeFlagLift2_friezeFlagNormSL2`,
  `existsUnique_sl2_friezeFlagNormalized`, `friezeOfLift_slice_zero_eq_y1`,
  `y1_props_of_isFriezeCurveLift_flag`.
* **Planar unimodular tangent space & Virasoro bridge**: `IsFriezeTangentVec`,
  `isFriezeTangentVec_zero`, `IsFriezeTangentVec.add`, `IsFriezeTangentVec.smul`,
  `IsFriezeTangentVec.sub`, `IsFriezeTangentVec.sl2_smul`, `det2_mulVec_add`,
  `isFriezeTangentVec_sl2Lie`, `virasoroCurveVec`, `virasoroGenerator`,
  `isFriezeTangentVec_virasoroCurveVec`, `eq_virasoroCurveVec_of_linearized_det2`,
  `eq_virasoroCurveVec_of_isFriezeTangentVec`.
* **$\mathfrak{sl}_2(\mathbb{R})$ gauge slice, variations, and curve realizations**:
  `IsFriezeGaugeFixed`, `isFriezeGaugeFixed_virasoroCurveVec_iff`, `friezeGaugeFixMatrix`,
  `friezeGaugeFixTangentVec`, `friezeGaugeFixMatrix_trace_eq_zero`,
  `isFriezeGaugeFixed_friezeGaugeFixTangentVec`, `isFriezeTangentVec_friezeGaugeFixTangentVec`,
  `friezeGaugeFixTangentVec_eq_self`, `friezeGaugeFixTangentVec_add_mulVec`,
  `existsUnique_sl2_friezeGaugeFix`, `friezeVar`, `contDiff_friezeVar`, `friezeVar_sl2_invariant`,
  `friezeVar_sl2Lie_eq_zero`, `friezeVar_friezeGaugeFixTangentVec`, `friezeVar_slice_zero_eq_u1`,
  `deriv_deform_friezeOfLift`, `isFriezeTangentVec_of_smooth_family`,
  `exists_smooth_frieze_deformation`.

## Source correspondence

* `Draft5.tex`, Section 2 (`\label{sect:mot}`, lines 160–180):
  planar unimodular lifts, $\mathrm{SL}_2(\mathbb{R})$ orbits, and Theorem `\label{thm:cfrsymp}`.
-/

public section

noncomputable section

open Filter MeasureTheory intervalIntegral Matrix Set
open scoped ContDiff Matrix MatrixGroups Topology

namespace Papers.arxiv_2603_19872

/-- Coordinatewise derivative identity `(deriv u x) i = deriv (fun z ↦ u z i) x` for smooth
`u : ℝ → Fin 2 → ℝ`. -/
theorem deriv_coord2 {u : ℝ → Fin 2 → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 2) (x : ℝ) :
    deriv u x i = deriv (fun z ↦ u z i) x :=
  congrFun (deriv_pi fun j ↦ ((contDiff_pi.mp hu) j).differentiable (by simp) x) i

/-- Coordinatewise second derivative identity for smooth `u : ℝ → Fin 2 → ℝ`. -/
theorem deriv_deriv_coord2 {u : ℝ → Fin 2 → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 2) (x : ℝ) :
    deriv (deriv u) x i = deriv (deriv fun z ↦ u z i) x := by
  rw [deriv_coord2 (by simpa using hu.iterate_deriv 1) i x]; congr 1
  exact funext (deriv_coord2 hu i)

/-- Constant $2 \times 2$ matrix multiplication preserves $C^\infty$ smoothness. -/
theorem contDiff_mulVec_const2 (A : Matrix (Fin 2) (Fin 2) ℝ) {v : ℝ → Fin 2 → ℝ}
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun t ↦ A *ᵥ v t) :=
  contDiff_pi.mpr fun i ↦ by
    rw [show (fun t ↦ (A *ᵥ v t) i) = fun t ↦ ∑ j : Fin 2, A i j * v t j from rfl]
    exact ContDiff.sum fun j _ ↦ contDiff_const.mul ((contDiff_pi.mp hv) j)

/-- Derivative commutes with constant $2 \times 2$ matrix multiplication. -/
theorem deriv_mulVec_const2 (A : Matrix (Fin 2) (Fin 2) ℝ) {v : ℝ → Fin 2 → ℝ} {x : ℝ}
    (hv : DifferentiableAt ℝ v x) : deriv (fun t ↦ A *ᵥ v t) x = A *ᵥ deriv v x :=
  (hasDerivAt_pi.mpr fun i ↦ by
    simpa [mulVec, dotProduct] using HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      ((hasDerivAt_pi.mp hv.hasDerivAt) j).const_mul (A i j)).deriv

private lemma iterate_deriv_mulVec_isUnit2 {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsUnit A.det)
    (v : ℝ → Fin 2 → ℝ) (k : ℕ) (x : ℝ) : deriv^[k] (fun t ↦ A *ᵥ v t) x = A *ᵥ deriv^[k] v x := by
  have hd : ∀ (w : ℝ → Fin 2 → ℝ) (z : ℝ), deriv (fun t ↦ A *ᵥ w t) z = A *ᵥ deriv w z := by
    intro w z; by_cases hw : DifferentiableAt ℝ w z
    · exact deriv_mulVec_const2 A hw
    · have hAw : ¬ DifferentiableAt ℝ (fun t ↦ A *ᵥ w t) z := fun h ↦ hw <| by
        have hi : DifferentiableAt ℝ (fun t ↦ A⁻¹ *ᵥ (A *ᵥ w t)) z :=
          differentiableAt_pi.mpr fun i ↦ by
            rw [show (fun t ↦ (A⁻¹ *ᵥ (A *ᵥ w t)) i) =
              fun t ↦ ∑ j : Fin 2, A⁻¹ i j * (A *ᵥ w t) j from rfl]
            exact DifferentiableAt.fun_sum fun j _ ↦ ((differentiableAt_pi.mp h) j).const_mul _
        rwa [show (fun t ↦ A⁻¹ *ᵥ (A *ᵥ w t)) = w from funext fun t ↦ by
          rw [mulVec_mulVec, Matrix.nonsing_inv_mul A hA, one_mulVec]] at hi
      rw [deriv_zero_of_not_differentiableAt hAw, deriv_zero_of_not_differentiableAt hw,
        mulVec_zero]
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', funext ih, Function.iterate_succ_apply', hd]

/-- Iterated derivatives commute with the action of `g : SL(2, ℝ)`. -/
theorem iterate_deriv_sl2_smul_any (g : SL(2, ℝ)) (v : ℝ → Fin 2 → ℝ) (k : ℕ) (x : ℝ) :
    deriv^[k] (fun t ↦ g • v t) x = g • deriv^[k] v x := by
  have hg : IsUnit (g : Matrix (Fin 2) (Fin 2) ℝ).det := by simp
  simpa [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec] using
    iterate_deriv_mulVec_isUnit2 hg v k x

/-- Derivative of a $T$-antiperiodic curve in $\mathbb{R}^2$ is $T$-antiperiodic. -/
theorem deriv_antiperiodic2 {T : ℝ} {u : ℝ → Fin 2 → ℝ} (hu : ∀ x, u (x + T) = -u x)
    (x : ℝ) : deriv u (x + T) = -deriv u x := by
  rw [← deriv_comp_add_const u T x, show (fun t ↦ u (t + T)) = fun t ↦ -u t from funext hu,
    deriv.fun_neg]

/-- Derivative of a $T$-antiperiodic scalar function is $T$-antiperiodic. -/
theorem deriv_antiperiodic {T : ℝ} {f : ℝ → ℝ} (hf : ∀ x, f (x + T) = -f x) (x : ℝ) :
    deriv f (x + T) = -deriv f x := by
  rw [← deriv_comp_add_const f T x, show (fun t ↦ f (t + T)) = fun t ↦ -f t from funext hf,
    deriv.fun_neg]

/-- Derivative of a $T$-periodic scalar function is $T$-periodic. -/
theorem periodic_deriv_scalar {T : ℝ} {f : ℝ → ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun x ↦ by
  rw [← deriv_comp_add_const f T x]; exact congrArg (fun g ↦ deriv g x) (funext hf)

/-- Integer shift law for $T$-antiperiodic scalar functions: $f(x + k T) = (-1)^k f(x)$. -/
theorem antiperiodic_add_int_mul {T : ℝ} {f : ℝ → ℝ} (hf : ∀ x, f (x + T) = -f x)
    (x : ℝ) (k : ℤ) : f (x + (k : ℝ) * T) = (-1 : ℝ) ^ k * f x := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [show x + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (x + ((n : ℤ) : ℝ) * T) + T by push_cast; ring,
      hf, ih x, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring
  | pred n ih =>
    have hstep := hf (x + ((-n - 1 : ℤ) : ℝ) * T)
    rw [show x + ((-n - 1 : ℤ) : ℝ) * T + T = x + ((-n : ℤ) : ℝ) * T by push_cast; ring] at hstep
    have heq := congrArg Neg.neg hstep; rw [neg_neg, ih x] at heq
    rw [← heq, zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring

/-! ### 1. Planar Flag Normalization, Tangent Space & $\mathfrak{sl}_2(\mathbb{R})$ Gauge Slice -/

/-- Basepoint flag normalization at $x = 0$ for planar unimodular lifts:
$\Gamma(0) = (1, 0)$ and $\Gamma'(0) = (0, 1)$. -/
def IsFriezeFlagLift2 (Γ : ℝ → Fin 2 → ℝ) : Prop := Γ 0 = ![1, 0] ∧ deriv Γ 0 = ![0, 1]
/-- Unfolding equivalence for `IsFriezeFlagLift2`. -/
@[simp, grind =] theorem isFriezeFlagLift2_iff (Γ : ℝ → Fin 2 → ℝ) :
    IsFriezeFlagLift2 Γ ↔ Γ 0 = ![1, 0] ∧ deriv Γ 0 = ![0, 1] := Iff.rfl
/-- Basepoint value $\Gamma(0) = (1, 0)$ of a flag-normalized planar lift. -/
theorem IsFriezeFlagLift2.eval_zero {Γ : ℝ → Fin 2 → ℝ} (h : IsFriezeFlagLift2 Γ) :
    Γ 0 = ![1, 0] := h.1
/-- First derivative at $0$ of a flag-normalized planar lift: $\Gamma'(0) = (0, 1)$. -/
theorem IsFriezeFlagLift2.deriv_zero {Γ : ℝ → Fin 2 → ℝ} (h : IsFriezeFlagLift2 Γ) :
    deriv Γ 0 = ![0, 1] := h.2

/-- Column-frame Wronskian matrix $(\Gamma(x) \mid \Gamma'(x))$ at $x$. -/
def frameMatrix2 (Γ : ℝ → Fin 2 → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ deriv^[j.1] Γ x i
/-- Definitional unfolding of `frameMatrix2`. -/
theorem frameMatrix2_def (Γ : ℝ → Fin 2 → ℝ) (x : ℝ) :
    frameMatrix2 Γ x = Matrix.of fun i j ↦ deriv^[j.1] Γ x i := by rfl
/-- Entry evaluation of `frameMatrix2`. -/
@[simp, grind =] theorem frameMatrix2_apply (Γ : ℝ → Fin 2 → ℝ) (x : ℝ) (i j : Fin 2) :
    frameMatrix2 Γ x i j = deriv^[j.1] Γ x i := by rfl
/-- Determinant of `frameMatrix2` equals `det2 (Γ x) (deriv Γ x)`. -/
theorem frameMatrix2_det (Γ : ℝ → Fin 2 → ℝ) (x : ℝ) :
    (frameMatrix2 Γ x).det = det2 (Γ x) (deriv Γ x) := by
  rw [Matrix.det_fin_two, det2_apply]; simp [frameMatrix2]; ring

private lemma frameMatrix2_det_unit {T : ℝ} {Γ : ℝ → Fin 2 → ℝ} (hΓ : IsFriezeCurveLift T Γ) :
    IsUnit (frameMatrix2 Γ 0).det := by
  rw [frameMatrix2_det, hΓ.det2_deriv 0]; exact isUnit_one

private lemma frameMatrix2_mulVec_left {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsUnit A.det)
    (Γ : ℝ → Fin 2 → ℝ) (x : ℝ) : frameMatrix2 (fun t ↦ A *ᵥ Γ t) x = A * frameMatrix2 Γ x := by
  ext i j; rw [frameMatrix2_apply, iterate_deriv_mulVec_isUnit2 hA Γ j.1 x, Matrix.mul_apply]; rfl

private lemma frameMatrix2_mulVec_const {A : Matrix (Fin 2) (Fin 2) ℝ} {Γ : ℝ → Fin 2 → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (x : ℝ) : frameMatrix2 (fun t ↦ A *ᵥ Γ t) x = A * frameMatrix2 Γ x := by
  have h1 : ∀ k t, deriv^[k] (fun z ↦ A *ᵥ Γ z) t = A *ᵥ deriv^[k] Γ t := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro t; rw [Function.iterate_succ_apply', funext ih, Function.iterate_succ_apply']
      exact deriv_mulVec_const2 A ((hΓ.iterate_deriv k).differentiable (by simp) t)
  ext i j; rw [frameMatrix2_apply, h1 j.1 x, Matrix.mul_apply]; rfl

/-- `IsFriezeFlagLift2 Γ` holds iff `frameMatrix2 Γ 0 = 1`. -/
theorem isFriezeFlagLift2_iff_frameMatrix2_zero (Γ : ℝ → Fin 2 → ℝ) :
    IsFriezeFlagLift2 Γ ↔ frameMatrix2 Γ 0 = 1 := by
  refine ⟨fun ⟨h0, h1⟩ ↦ by ext i j; fin_cases j <;> fin_cases i <;>
      simp [frameMatrix2, h0, h1], fun hm ↦ ⟨?_, ?_⟩⟩ <;> ext i <;> fin_cases i
  · simpa [frameMatrix2] using congrFun (congrFun hm 0) 0
  · simpa [frameMatrix2] using congrFun (congrFun hm 1) 0
  · simpa [frameMatrix2] using congrFun (congrFun hm 0) 1
  · simpa [frameMatrix2] using congrFun (congrFun hm 1) 1

/-- Matrix $g_0 = (\mathrm{frameMatrix2}\,\Gamma\,0)^{-1}$ normalizing $\Gamma$ at $x = 0$. -/
def friezeFlagNormMatrix (Γ : ℝ → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (frameMatrix2 Γ 0)⁻¹
/-- Definitional unfolding of `friezeFlagNormMatrix`. -/
theorem friezeFlagNormMatrix_def (Γ : ℝ → Fin 2 → ℝ) :
    friezeFlagNormMatrix Γ = (frameMatrix2 Γ 0)⁻¹ := by rfl

/-- When $\Gamma$ is already flag-normalized, `friezeFlagNormMatrix Γ = 1`. -/
theorem friezeFlagNormMatrix_of_isFriezeFlagLift2 {Γ : ℝ → Fin 2 → ℝ}
    (hflag : IsFriezeFlagLift2 Γ) : friezeFlagNormMatrix Γ = 1 := by
  rw [friezeFlagNormMatrix_def, (isFriezeFlagLift2_iff_frameMatrix2_zero Γ).mp hflag, inv_one]

/-- For an `IsFriezeCurveLift T Γ`, `friezeFlagNormMatrix Γ` has determinant `1`. -/
theorem friezeFlagNormMatrix_det_eq_one {T : ℝ} {Γ : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) : (friezeFlagNormMatrix Γ).det = 1 := by
  rw [friezeFlagNormMatrix_def, Matrix.det_nonsing_inv, frameMatrix2_det, hΓ.det2_deriv 0,
    Ring.inverse_one]

/-- Canonical element $g_0 \in \mathrm{SL}_2(\mathbb{R})$ normalizing $\Gamma$ at $x = 0$. -/
def friezeFlagNormSL2 {T : ℝ} {Γ : ℝ → Fin 2 → ℝ} (hΓ : IsFriezeCurveLift T Γ) : SL(2, ℝ) :=
  ⟨friezeFlagNormMatrix Γ, friezeFlagNormMatrix_det_eq_one hΓ⟩
/-- Underlying $2 \times 2$ matrix of `friezeFlagNormSL2`. -/
@[simp] theorem coe_friezeFlagNormSL2 {T : ℝ} {Γ : ℝ → Fin 2 → ℝ} (hΓ : IsFriezeCurveLift T Γ) :
    ((friezeFlagNormSL2 hΓ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = friezeFlagNormMatrix Γ := by
  rfl

/-- `friezeFlagNormSL2 hΓ` normalizes $\Gamma$ to a flag-normalized lift. -/
theorem isFriezeFlagLift2_friezeFlagNormSL2 {T : ℝ} {Γ : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) : IsFriezeFlagLift2 (fun x ↦ friezeFlagNormSL2 hΓ • Γ x) := by
  rw [isFriezeFlagLift2_iff_frameMatrix2_zero]
  have hg : IsUnit (friezeFlagNormMatrix Γ).det := by
    rw [friezeFlagNormMatrix_det_eq_one hΓ]; exact isUnit_one
  have heq : (fun x ↦ friezeFlagNormSL2 hΓ • Γ x) = fun x ↦ friezeFlagNormMatrix Γ *ᵥ Γ x :=
    funext fun x ↦ by rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]; rfl
  rw [heq, frameMatrix2_mulVec_left hg Γ 0, friezeFlagNormMatrix_def,
    Matrix.nonsing_inv_mul _ (frameMatrix2_det_unit hΓ)]

/-- Unique $g \in \mathrm{SL}_2(\mathbb{R})$ transforming `IsFriezeCurveLift` to flag-normalized. -/
theorem existsUnique_sl2_friezeFlagNormalized {T : ℝ} {Γ : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) :
    ∃! g : SL(2, ℝ), IsFriezeFlagLift2 (fun x ↦ g • Γ x) := by
  have hU := frameMatrix2_det_unit hΓ
  refine ⟨friezeFlagNormSL2 hΓ, isFriezeFlagLift2_friezeFlagNormSL2 hΓ, fun g hg ↦ ?_⟩
  dsimp only at hg; rw [isFriezeFlagLift2_iff_frameMatrix2_zero] at hg
  have hg' : (g : Matrix (Fin 2) (Fin 2) ℝ) * frameMatrix2 Γ 0 = 1 := by
    rw [← frameMatrix2_mulVec_left (by simp : IsUnit (g : Matrix (Fin 2) (Fin 2) ℝ).det) Γ 0]
    simpa only [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec] using hg
  exact Matrix.SpecialLinearGroup.coeMonoidHom_injective <| by
    change (g : Matrix (Fin 2) (Fin 2) ℝ) = friezeFlagNormMatrix Γ
    rw [← Matrix.mul_one (g : Matrix (Fin 2) (Fin 2) ℝ), ← Matrix.mul_nonsing_inv _ hU,
      ← Matrix.mul_assoc, hg', Matrix.one_mul, friezeFlagNormMatrix_def]

/-- Under planar flag normalization at $x = 0$, $H(0, x) = \Gamma_1(x)$. -/
theorem friezeOfLift_slice_zero_eq_y1 {Γ : ℝ → Fin 2 → ℝ} (hflag : IsFriezeFlagLift2 Γ)
    (x : ℝ) : friezeOfLift Γ (0, x) = Γ x 1 := by
  rw [friezeOfLift_apply, hflag.eval_zero, det2_apply]; simp

/-- Under convexity and planar flag normalization, $y_1(x) = \Gamma_1(x)$ vanishes simply at $0$,
is positive on $(0, T)$, and is $T$-antiperiodic. -/
theorem y1_props_of_isFriezeCurveLift_flag {T : ℝ} {Γ : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hflag : IsFriezeFlagLift2 Γ) :
    let y₁ : ℝ → ℝ := fun x ↦ Γ x 1
    ContDiff ℝ ∞ y₁ ∧ (∀ x, y₁ (x + T) = -y₁ x) ∧ y₁ 0 = 0 ∧ deriv y₁ 0 = 1 ∧
      (∀ x, 0 < x → x < T → 0 < y₁ x) ∧
      ∀ x, deriv (deriv y₁) x = -hillPotential Γ x * y₁ x := by
  intro y₁
  refine ⟨(contDiff_pi.mp hΓ.contDiff) 1, fun x ↦ congrFun (hΓ.antiperiodic x) 1,
    by simp [y₁, hflag.eval_zero], by rw [← deriv_coord2 hΓ.contDiff 1 0, hflag.deriv_zero]; simp,
    fun x hx0 hxT ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [y₁]; rw [← friezeOfLift_slice_zero_eq_y1 hflag x, friezeOfLift_apply]
    exact hΓ.pos hx0 (by simpa using hxT)
  · dsimp only [y₁]; rw [← deriv_deriv_coord2 hΓ.contDiff 1 x, hΓ.hillEquation x]; rfl

/-- Unimodular tangent vector $u : \mathbb{R} \to \mathbb{R}^2$ along `IsFriezeCurveLift T Γ`:
smooth, $T$-antiperiodic, and solving $\det(u, \Gamma') + \det(\Gamma, u') = 0$. -/
def IsFriezeTangentVec (T : ℝ) (Γ u : ℝ → Fin 2 → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ (∀ x, u (x + T) = -u x) ∧
    ∀ x : ℝ, det2 (u x) (deriv Γ x) + det2 (Γ x) (deriv u x) = 0
/-- Unfolding equivalence for `IsFriezeTangentVec`. -/
@[simp, grind =] theorem isFriezeTangentVec_iff (T : ℝ) (Γ u : ℝ → Fin 2 → ℝ) :
    IsFriezeTangentVec T Γ u ↔ ContDiff ℝ ∞ u ∧ (∀ x, u (x + T) = -u x) ∧
      ∀ x : ℝ, det2 (u x) (deriv Γ x) + det2 (Γ x) (deriv u x) = 0 := Iff.rfl
/-- Smoothness of a planar unimodular tangent vector. -/
theorem IsFriezeTangentVec.contDiff {T : ℝ} {Γ u : ℝ → Fin 2 → ℝ}
    (hu : IsFriezeTangentVec T Γ u) : ContDiff ℝ ∞ u := hu.1
/-- $T$-antiperiodicity of a planar unimodular tangent vector. -/
theorem IsFriezeTangentVec.antiperiodic {T : ℝ} {Γ u : ℝ → Fin 2 → ℝ}
    (hu : IsFriezeTangentVec T Γ u) (x : ℝ) : u (x + T) = -u x := hu.2.1 x
/-- Linearized unit-Wronskian identity of `IsFriezeTangentVec`. -/
theorem IsFriezeTangentVec.linearized_det2 {T : ℝ} {Γ u : ℝ → Fin 2 → ℝ}
    (hu : IsFriezeTangentVec T Γ u) (x : ℝ) :
    det2 (u x) (deriv Γ x) + det2 (Γ x) (deriv u x) = 0 := hu.2.2 x

/-- The zero vector field is a planar unimodular tangent vector. -/
theorem isFriezeTangentVec_zero (T : ℝ) (Γ : ℝ → Fin 2 → ℝ) : IsFriezeTangentVec T Γ 0 := by
  refine ⟨contDiff_const, fun _ ↦ by simp, fun x ↦ ?_⟩
  have hd0 : deriv (0 : ℝ → Fin 2 → ℝ) = 0 := funext fun _ ↦ deriv_const _ 0
  rw [hd0, Pi.zero_apply, det2_zero_left, det2_zero_right, add_zero]

/-- Addition of planar unimodular tangent vectors. -/
theorem IsFriezeTangentVec.add {T : ℝ} {Γ u v : ℝ → Fin 2 → ℝ}
    (hu : IsFriezeTangentVec T Γ u) (hv : IsFriezeTangentVec T Γ v) :
    IsFriezeTangentVec T Γ (u + v) := by
  have hd1 : deriv (u + v) = deriv u + deriv v := funext fun x ↦
    deriv_add (hu.contDiff.differentiable (by simp) x) (hv.contDiff.differentiable (by simp) x)
  refine ⟨hu.contDiff.add hv.contDiff, fun x ↦ by simp [hu.antiperiodic x, hv.antiperiodic x]; abel,
    fun x ↦ ?_⟩
  rw [hd1]; simp only [Pi.add_apply, det2_add_left, det2_add_right]
  linear_combination hu.linearized_det2 x + hv.linearized_det2 x

/-- Scalar multiplication of a planar unimodular tangent vector. -/
theorem IsFriezeTangentVec.smul {T : ℝ} {Γ u : ℝ → Fin 2 → ℝ} (c : ℝ)
    (hu : IsFriezeTangentVec T Γ u) : IsFriezeTangentVec T Γ (c • u) := by
  have hd1 : deriv (c • u) = c • deriv u :=
    funext fun x ↦ deriv_const_smul c (hu.contDiff.differentiable (by simp) x)
  refine ⟨contDiff_const.smul hu.contDiff, fun x ↦ by simp [hu.antiperiodic x, smul_neg],
    fun x ↦ ?_⟩
  rw [hd1]; simp only [Pi.smul_apply, det2_smul_left, det2_smul_right]
  linear_combination c * hu.linearized_det2 x

/-- Subtraction of planar unimodular tangent vectors. -/
theorem IsFriezeTangentVec.sub {T : ℝ} {Γ u v : ℝ → Fin 2 → ℝ}
    (hu : IsFriezeTangentVec T Γ u) (hv : IsFriezeTangentVec T Γ v) :
    IsFriezeTangentVec T Γ (u - v) := by
  rw [sub_eq_add_neg, show -v = (-1 : ℝ) • v by simp]; exact hu.add (hv.smul (-1))

/-- $\mathrm{SL}_2(\mathbb{R})$ equivariance of `IsFriezeTangentVec`. -/
theorem IsFriezeTangentVec.sl2_smul (g : SL(2, ℝ)) {T : ℝ} {Γ u : ℝ → Fin 2 → ℝ}
    (hu : IsFriezeTangentVec T Γ u) :
    IsFriezeTangentVec T (fun x ↦ g • Γ x) (fun x ↦ g • u x) := by
  have hu_sm : ContDiff ℝ ∞ (fun x ↦ g • u x) := by
    rw [show (fun x ↦ g • u x) = fun x ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u x from
      funext fun x ↦ by rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]]
    exact contDiff_mulVec_const2 _ hu.contDiff
  refine ⟨hu_sm, fun x ↦ by dsimp only; rw [hu.antiperiodic x, smul_neg], fun x ↦ ?_⟩
  have hΓ1 := iterate_deriv_sl2_smul_any g Γ 1 x; have hu1 := iterate_deriv_sl2_smul_any g u 1 x
  simp only [Function.iterate_one] at hΓ1 hu1
  rw [hΓ1, hu1, det2_sl2_smul, det2_sl2_smul]; exact hu.linearized_det2 x

/-- Infinitesimal trace identity for `det2` under $2 \times 2$ matrix action. -/
theorem det2_mulVec_add (X : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) :
    det2 (X *ᵥ a) b + det2 a (X *ᵥ b) = X.trace * det2 a b := by
  simp only [det2_apply, Matrix.trace, Matrix.diag, mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Infinitesimal $\mathfrak{sl}_2(\mathbb{R})$ field $x \mapsto X \Gamma(x)$ ($\mathrm{tr}(X)=0$)
is a planar unimodular tangent vector. -/
theorem isFriezeTangentVec_sl2Lie {T : ℝ} {Γ : ℝ → Fin 2 → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (haΓ : ∀ x, Γ (x + T) = -Γ x) {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.trace = 0) : IsFriezeTangentVec T Γ (fun x ↦ X *ᵥ Γ x) := by
  refine ⟨contDiff_mulVec_const2 X hΓ, fun x ↦ by dsimp only; rw [haΓ x, mulVec_neg], fun x ↦ ?_⟩
  rw [deriv_mulVec_const2 X (hΓ.differentiable (by simp) x), det2_mulVec_add, hX, zero_mul]

/-- Virasoro vector field lift $u_\xi(x) = \xi(x)\,\Gamma'(x) - \frac{1}{2}\xi'(x)\,\Gamma(x)$
along a planar unimodular curve lift $\Gamma$. -/
def virasoroCurveVec (Γ : ℝ → Fin 2 → ℝ) (ξ : ℝ → ℝ) (x : ℝ) : Fin 2 → ℝ :=
  ξ x • deriv Γ x - ((1 / 2 : ℝ) * deriv ξ x) • Γ x
/-- Definitional unfolding of `virasoroCurveVec`. -/
theorem virasoroCurveVec_def (Γ : ℝ → Fin 2 → ℝ) (ξ : ℝ → ℝ) :
    virasoroCurveVec Γ ξ = fun x ↦ ξ x • deriv Γ x - ((1 / 2 : ℝ) * deriv ξ x) • Γ x := by rfl
/-- Evaluation of `virasoroCurveVec`. -/
@[simp, grind =] theorem virasoroCurveVec_apply (Γ : ℝ → Fin 2 → ℝ) (ξ : ℝ → ℝ) (x : ℝ) :
    virasoroCurveVec Γ ξ x = ξ x • deriv Γ x - ((1 / 2 : ℝ) * deriv ξ x) • Γ x := by rfl

/-- Scalar Virasoro generator $\xi_u(x) = \det(\Gamma(x), u(x))$ extracted from a tangent vector
$u$ along $\Gamma$. -/
def virasoroGenerator (Γ u : ℝ → Fin 2 → ℝ) (x : ℝ) : ℝ := det2 (Γ x) (u x)
/-- Definitional unfolding of `virasoroGenerator`. -/
theorem virasoroGenerator_def (Γ u : ℝ → Fin 2 → ℝ) :
    virasoroGenerator Γ u = fun x ↦ det2 (Γ x) (u x) := by rfl
/-- Evaluation of `virasoroGenerator`. -/
@[simp, grind =] theorem virasoroGenerator_apply (Γ u : ℝ → Fin 2 → ℝ) (x : ℝ) :
    virasoroGenerator Γ u x = det2 (Γ x) (u x) := by rfl

/-- $\mathrm{SL}_2(\mathbb{R})$ invariance of `virasoroGenerator`. -/
@[simp] theorem virasoroGenerator_sl2_invariant (g : SL(2, ℝ)) (Γ u : ℝ → Fin 2 → ℝ) :
    virasoroGenerator (fun x ↦ g • Γ x) (fun x ↦ g • u x) = virasoroGenerator Γ u := by
  funext x; rw [virasoroGenerator_apply, virasoroGenerator_apply, det2_sl2_smul]

/-- Left inverse: extracting the Virasoro generator of `virasoroCurveVec Γ ξ` recovers $\xi$. -/
@[simp] theorem virasoroGenerator_virasoroCurveVec {Γ : ℝ → Fin 2 → ℝ}
    (hdet : ∀ x, det2 (Γ x) (deriv Γ x) = 1) (ξ : ℝ → ℝ) :
    virasoroGenerator Γ (virasoroCurveVec Γ ξ) = ξ := by
  funext x; rw [virasoroGenerator_apply, virasoroCurveVec_apply, det2_sub_right, det2_smul_right,
    det2_smul_right, det2_self, hdet x]; ring

/-- First and second derivatives of `virasoroCurveVec Γ ξ` along `IsFriezeCurveLift T Γ`. -/
theorem virasoroCurveVec_derivs {T : ℝ} {Γ : ℝ → Fin 2 → ℝ} (hΓ : IsFriezeCurveLift T Γ)
    {ξ : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ) (x : ℝ) :
    deriv (virasoroCurveVec Γ ξ) x =
        (-(ξ x * hillPotential Γ x + (1 / 2 : ℝ) * deriv (deriv ξ) x)) • Γ x +
          ((1 / 2 : ℝ) * deriv ξ x) • deriv Γ x ∧
      deriv (deriv (virasoroCurveVec Γ ξ)) x =
        (-((1 / 2 : ℝ) * deriv (deriv (deriv ξ)) x +
            (3 / 2 : ℝ) * hillPotential Γ x * deriv ξ x +
            deriv (hillPotential Γ) x * ξ x)) • Γ x -
          (ξ x * hillPotential Γ x) • deriv Γ x := by
  have smul_d : ∀ {f : ℝ → ℝ} {w : ℝ → Fin 2 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ w →
      ∀ z, HasDerivAt (fun t ↦ f t • w t) (deriv f z • w z + f z • deriv w z) z :=
    fun hf hw z ↦ hasDerivAt_pi.mpr fun i ↦ by
      have hwi := ((contDiff_pi.mp hw) i).differentiable (by simp) z |>.hasDerivAt
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, deriv_coord2 hw i z] using
        ((hf.differentiable (by simp) z).hasDerivAt).fun_mul hwi
  have hk_sm : ContDiff ℝ ∞ (hillPotential Γ) := contDiff_hillPotential hΓ.contDiff
  have ha_sm : ContDiff ℝ ∞ (fun t ↦ -(ξ t * hillPotential Γ t +
      (1 / 2 : ℝ) * deriv (deriv ξ) t)) :=
    ((hξ.mul hk_sm).add (contDiff_const.mul (hξ.iterate_deriv 2))).neg
  have hb_sm : ContDiff ℝ ∞ (fun t ↦ (1 / 2 : ℝ) * deriv ξ t) :=
    contDiff_const.mul (hξ.iterate_deriv 1)
  have hd1_fn : deriv (virasoroCurveVec Γ ξ) = fun t ↦
      (-(ξ t * hillPotential Γ t + (1 / 2 : ℝ) * deriv (deriv ξ) t)) • Γ t +
        ((1 / 2 : ℝ) * deriv ξ t) • deriv Γ t := funext fun t ↦ by
    have h1 := smul_d hξ (hΓ.contDiff.iterate_deriv 1) t
    have h2 := smul_d hb_sm hΓ.contDiff t
    have hd := (h1.sub h2).deriv
    change deriv (fun s ↦ ξ s • deriv Γ s - ((1 / 2 : ℝ) * deriv ξ s) • Γ s) t = _ at hd
    simp only [Function.iterate_one] at hd
    rw [virasoroCurveVec_def, hd, show deriv (deriv Γ) t = -(hillPotential Γ t) • Γ t from
      hΓ.hillEquation t]
    have hd_b : deriv (fun s ↦ (1 / 2 : ℝ) * deriv ξ s) t = (1 / 2 : ℝ) * deriv (deriv ξ) t :=
      (((hξ.iterate_deriv 1).differentiable (by simp) t).hasDerivAt.const_mul (1 / 2 : ℝ)).deriv
    rw [hd_b]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨congrFun hd1_fn x, ?_⟩
  rw [hd1_fn]
  have hd_a : deriv (fun t ↦ -(ξ t * hillPotential Γ t + (1 / 2 : ℝ) * deriv (deriv ξ) t)) x =
      -(deriv ξ x * hillPotential Γ x + ξ x * deriv (hillPotential Γ) x +
        (1 / 2 : ℝ) * deriv (deriv (deriv ξ)) x) := by
    have ha := (hξ.differentiable (by simp) x).hasDerivAt
    have hb := (hk_sm.differentiable (by simp) x).hasDerivAt
    have hc := ((hξ.iterate_deriv 2).differentiable (by simp) x).hasDerivAt
    exact (((ha.fun_mul hb).fun_add (hc.const_mul (1 / 2 : ℝ))).fun_neg).deriv
  have hd_b : deriv (fun t ↦ (1 / 2 : ℝ) * deriv ξ t) x = (1 / 2 : ℝ) * deriv (deriv ξ) x :=
    (((hξ.iterate_deriv 1).differentiable (by simp) x).hasDerivAt.const_mul (1 / 2 : ℝ)).deriv
  have hd2 := ((smul_d ha_sm hΓ.contDiff x).fun_add
    (smul_d hb_sm (hΓ.contDiff.iterate_deriv 1) x)).deriv
  simp only [Function.iterate_one] at hd2
  rw [hd2, hd_a, hd_b, show deriv (deriv Γ) x = -(hillPotential Γ x) • Γ x from hΓ.hillEquation x]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Every smooth $T$-periodic $\xi$ produces a planar unimodular tangent vector
`virasoroCurveVec Γ ξ`. -/
theorem isFriezeTangentVec_virasoroCurveVec {T : ℝ} {Γ : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) {ξ : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ)
    (hpξ : Function.Periodic ξ T) : IsFriezeTangentVec T Γ (virasoroCurveVec Γ ξ) := by
  have hd1 := fun x ↦ (virasoroCurveVec_derivs hΓ hξ x).1
  refine ⟨(hξ.smul (hΓ.contDiff.iterate_deriv 1)).sub
      ((contDiff_const.mul (hξ.iterate_deriv 1)).smul hΓ.contDiff),
    fun x ↦ by
      simp [virasoroCurveVec_apply, hpξ x, periodic_deriv_scalar hpξ x, hΓ.antiperiodic x,
        deriv_antiperiodic2 hΓ.antiperiodic x, smul_neg]; abel,
    fun x ↦ ?_⟩
  rw [hd1 x, virasoroCurveVec_apply]
  simp only [det2_sub_left, det2_add_right, det2_smul_left, det2_smul_right, det2_self]
  rw [hΓ.det2_deriv x]; ring

/-- Right inverse (on general linearized-unimodular pairs): if `det2 u Γ' + det2 Γ u' = 0`, then
`u = virasoroCurveVec Γ (virasoroGenerator Γ u)`. -/
theorem eq_virasoroCurveVec_of_linearized_det2 {Γ u : ℝ → Fin 2 → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (hu : ContDiff ℝ ∞ u) (hdet : ∀ x, det2 (Γ x) (deriv Γ x) = 1)
    (hlin : ∀ x, det2 (u x) (deriv Γ x) + det2 (Γ x) (deriv u x) = 0) :
    u = virasoroCurveVec Γ (virasoroGenerator Γ u) := funext fun x ↦ by
  have hder : deriv (virasoroGenerator Γ u) x =
      det2 (deriv Γ x) (u x) + det2 (Γ x) (deriv u x) :=
    (hasDerivAt_det2 (hΓ.differentiable (by simp) x).hasDerivAt
      (hu.differentiable (by simp) x).hasDerivAt).deriv
  have h1 : det2 (u x) (deriv Γ x) = -((1 / 2 : ℝ) * deriv (virasoroGenerator Γ u) x) := by
    have hx := hlin x; rw [det2_swap (u x) (deriv Γ x)] at hder; linarith
  conv_lhs => rw [eq_smul_add_smul_of_det2_eq_one (hdet x) (w := u x)]
  rw [h1, virasoroCurveVec_apply, virasoroGenerator_apply, sub_eq_add_neg, neg_smul, add_comm]

/-- Characterization: every `IsFriezeTangentVec T Γ u` equals `virasoroCurveVec Γ ξ` for the
smooth $T$-periodic generator `ξ = virasoroGenerator Γ u`. -/
theorem eq_virasoroCurveVec_of_isFriezeTangentVec {T : ℝ} {Γ u : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hu : IsFriezeTangentVec T Γ u) :
    ContDiff ℝ ∞ (virasoroGenerator Γ u) ∧ Function.Periodic (virasoroGenerator Γ u) T ∧
      u = virasoroCurveVec Γ (virasoroGenerator Γ u) :=
  ⟨contDiff_det2 hΓ.contDiff hu.contDiff, fun x ↦ by
    simp [virasoroGenerator_apply, hΓ.antiperiodic x, hu.antiperiodic x],
   eq_virasoroCurveVec_of_linearized_det2 hΓ.contDiff hu.contDiff hΓ.det2_deriv hu.linearized_det2⟩

/-- Planar $\mathfrak{sl}_2(\mathbb{R})$ gauge condition $u(0) = 0 \land u'(0) = 0$. -/
def IsFriezeGaugeFixed (u : ℝ → Fin 2 → ℝ) : Prop := u 0 = 0 ∧ deriv u 0 = 0
/-- Unfolding equivalence for `IsFriezeGaugeFixed`. -/
@[simp, grind =] theorem isFriezeGaugeFixed_iff (u : ℝ → Fin 2 → ℝ) :
    IsFriezeGaugeFixed u ↔ u 0 = 0 ∧ deriv u 0 = 0 := Iff.rfl
/-- Basepoint value $u(0) = 0$ of a gauge-fixed planar tangent vector. -/
theorem IsFriezeGaugeFixed.eval_zero {u : ℝ → Fin 2 → ℝ} (h : IsFriezeGaugeFixed u) : u 0 = 0 :=
  h.1
/-- First derivative at $0$ of a gauge-fixed planar tangent vector: $u'(0) = 0$. -/
theorem IsFriezeGaugeFixed.deriv_zero {u : ℝ → Fin 2 → ℝ} (h : IsFriezeGaugeFixed u) :
    deriv u 0 = 0 := h.2

/-- A Virasoro vector field `virasoroCurveVec Γ ξ` is gauge-fixed at $0$ iff $\xi$ vanishes to
third order at $0$: $\xi(0) = \xi'(0) = \xi''(0) = 0$. -/
theorem isFriezeGaugeFixed_virasoroCurveVec_iff {T : ℝ} {Γ : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) {ξ : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ) :
    IsFriezeGaugeFixed (virasoroCurveVec Γ ξ) ↔
      ξ 0 = 0 ∧ deriv ξ 0 = 0 ∧ deriv (deriv ξ) 0 = 0 := by
  have hd1 := (virasoroCurveVec_derivs hΓ hξ 0).1
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  · have hξ0 : ξ 0 = 0 := by
      rw [← virasoroGenerator_virasoroCurveVec hΓ.det2_deriv ξ, virasoroGenerator_apply, h0,
        det2_zero_right]
    have hdξ0 : deriv ξ 0 = 0 := by
      have hdet : det2 (virasoroCurveVec Γ ξ 0) (deriv Γ 0) = 0 := by rw [h0, det2_zero_left]
      rw [virasoroCurveVec_apply, det2_sub_left, det2_smul_left, det2_smul_left, det2_self] at hdet
      rw [hΓ.det2_deriv 0] at hdet; linarith
    have hddξ0 : deriv (deriv ξ) 0 = 0 := by
      have hdet : det2 (deriv (virasoroCurveVec Γ ξ) 0) (deriv Γ 0) = 0 := by
        rw [h1, det2_zero_left]
      rw [hd1, det2_add_left, det2_smul_left, det2_smul_left, det2_self, hΓ.det2_deriv 0,
        hξ0] at hdet; linarith
    exact ⟨hξ0, hdξ0, hddξ0⟩
  · refine ⟨by simp [virasoroCurveVec_apply, h0, h1],
      by rw [hd1]; simp [h0, h1, h2]⟩

/-- Matrix $X = (\mathrm{frameMatrix2}\,u\,0)(\mathrm{frameMatrix2}\,\Gamma\,0)^{-1}$. -/
def friezeGaugeFixMatrix (Γ u : ℝ → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  frameMatrix2 u 0 * (frameMatrix2 Γ 0)⁻¹
/-- Definitional unfolding of `friezeGaugeFixMatrix`. -/
theorem friezeGaugeFixMatrix_def (Γ u : ℝ → Fin 2 → ℝ) :
    friezeGaugeFixMatrix Γ u = frameMatrix2 u 0 * (frameMatrix2 Γ 0)⁻¹ := by rfl

/-- Gauge-fixed representative
$u_0(x) = u(x) - (\mathrm{friezeGaugeFixMatrix}\,\Gamma\,u)\Gamma(x)$. -/
def friezeGaugeFixTangentVec (Γ u : ℝ → Fin 2 → ℝ) (x : ℝ) : Fin 2 → ℝ :=
  u x - friezeGaugeFixMatrix Γ u *ᵥ Γ x
/-- Evaluation of `friezeGaugeFixTangentVec`. -/
@[simp, grind =] theorem friezeGaugeFixTangentVec_apply (Γ u : ℝ → Fin 2 → ℝ) (x : ℝ) :
    friezeGaugeFixTangentVec Γ u x = u x - friezeGaugeFixMatrix Γ u *ᵥ Γ x := by rfl

private lemma frameMatrix2_add_sub {u v : ℝ → Fin 2 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (x : ℝ) :
    frameMatrix2 (u + v) x = frameMatrix2 u x + frameMatrix2 v x ∧
      frameMatrix2 (u - v) x = frameMatrix2 u x - frameMatrix2 v x := by
  have ha1 : deriv (u + v) = deriv u + deriv v :=
    funext fun z ↦ deriv_add (hu.differentiable (by simp) z) (hv.differentiable (by simp) z)
  have hs1 : deriv (u - v) = deriv u - deriv v :=
    funext fun z ↦ deriv_sub (hu.differentiable (by simp) z) (hv.differentiable (by simp) z)
  exact ⟨by ext i j; fin_cases j <;> simp [frameMatrix2, ha1],
    by ext i j; fin_cases j <;> simp [frameMatrix2, hs1]⟩

private lemma friezeGaugeFixMatrix_mul_frameMatrix2 {T : ℝ} {Γ : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (u : ℝ → Fin 2 → ℝ) :
    friezeGaugeFixMatrix Γ u * frameMatrix2 Γ 0 = frameMatrix2 u 0 := by
  rw [friezeGaugeFixMatrix_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (frameMatrix2_det_unit hΓ), Matrix.mul_one]

/-- `friezeGaugeFixMatrix Γ u` is traceless for any planar unimodular tangent vector $u$. -/
theorem friezeGaugeFixMatrix_trace_eq_zero {T : ℝ} {Γ u : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hu : IsFriezeTangentVec T Γ u) :
    (friezeGaugeFixMatrix Γ u).trace = 0 := by
  have hmat := friezeGaugeFixMatrix_mul_frameMatrix2 hΓ u
  have hcol : ∀ j : Fin 2, friezeGaugeFixMatrix Γ u *ᵥ deriv^[j.1] Γ 0 = deriv^[j.1] u 0 :=
    fun j ↦ by ext i; exact congrFun (congrFun hmat i) j
  have htr := det2_mulVec_add (friezeGaugeFixMatrix Γ u) (Γ 0) (deriv Γ 0)
  rw [show friezeGaugeFixMatrix Γ u *ᵥ Γ 0 = u 0 by simpa using hcol 0,
    show friezeGaugeFixMatrix Γ u *ᵥ deriv Γ 0 = deriv u 0 by simpa using hcol 1,
    hu.linearized_det2 0, hΓ.det2_deriv 0, mul_one] at htr
  exact htr.symm

private lemma isFriezeGaugeFixed_iff_frameMatrix2_zero (u : ℝ → Fin 2 → ℝ) :
    IsFriezeGaugeFixed u ↔ frameMatrix2 u 0 = 0 := by
  refine ⟨fun ⟨h0, h1⟩ ↦ by ext i j; fin_cases j <;> simp [frameMatrix2, h0, h1],
    fun h ↦ ⟨?_, ?_⟩⟩ <;> ext i
  · exact congrFun (congrFun h i) 0
  · exact congrFun (congrFun h i) 1

/-- `friezeGaugeFixTangentVec Γ u` satisfies `IsFriezeGaugeFixed`. -/
theorem isFriezeGaugeFixed_friezeGaugeFixTangentVec {T : ℝ} {Γ u : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hu : ContDiff ℝ ∞ u) :
    IsFriezeGaugeFixed (friezeGaugeFixTangentVec Γ u) := by
  rw [isFriezeGaugeFixed_iff_frameMatrix2_zero]
  change frameMatrix2 (u - fun x ↦ friezeGaugeFixMatrix Γ u *ᵥ Γ x) 0 = 0
  rw [(frameMatrix2_add_sub hu (contDiff_mulVec_const2 _ hΓ.contDiff) 0).2,
    frameMatrix2_mulVec_const hΓ.contDiff 0, friezeGaugeFixMatrix_mul_frameMatrix2 hΓ u, sub_self]

/-- `friezeGaugeFixTangentVec Γ u` remains an `IsFriezeTangentVec T Γ`. -/
theorem isFriezeTangentVec_friezeGaugeFixTangentVec {T : ℝ} {Γ u : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hu : IsFriezeTangentVec T Γ u) :
    IsFriezeTangentVec T Γ (friezeGaugeFixTangentVec Γ u) :=
  hu.sub (isFriezeTangentVec_sl2Lie hΓ.contDiff hΓ.antiperiodic
    (friezeGaugeFixMatrix_trace_eq_zero hΓ hu))

/-- If $u$ is already gauge-fixed at $0$, then `friezeGaugeFixTangentVec Γ u = u`. -/
theorem friezeGaugeFixTangentVec_eq_self {Γ u : ℝ → Fin 2 → ℝ}
    (huf : IsFriezeGaugeFixed u) : friezeGaugeFixTangentVec Γ u = u := by
  funext x; rw [friezeGaugeFixTangentVec_apply, friezeGaugeFixMatrix_def,
    (isFriezeGaugeFixed_iff_frameMatrix2_zero u).mp huf, zero_mul, zero_mulVec, sub_zero]

/-- Adding an $\mathfrak{sl}_2$ field leaves `friezeGaugeFixTangentVec Γ u` unchanged. -/
theorem friezeGaugeFixTangentVec_add_mulVec {T : ℝ} {Γ u : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hu : ContDiff ℝ ∞ u) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    friezeGaugeFixTangentVec Γ (fun x ↦ u x + X *ᵥ Γ x) = friezeGaugeFixTangentVec Γ u := by
  have hU := frameMatrix2_det_unit hΓ
  have hmat : friezeGaugeFixMatrix Γ (u + fun x ↦ X *ᵥ Γ x) = friezeGaugeFixMatrix Γ u + X := by
    rw [friezeGaugeFixMatrix_def,
      (frameMatrix2_add_sub hu (contDiff_mulVec_const2 X hΓ.contDiff) 0).1,
      frameMatrix2_mulVec_const hΓ.contDiff 0, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hU, Matrix.mul_one, ← friezeGaugeFixMatrix_def]
  funext x; change friezeGaugeFixTangentVec Γ (u + fun z ↦ X *ᵥ Γ z) x = _
  rw [friezeGaugeFixTangentVec_apply, hmat, add_mulVec, Pi.add_apply,
    friezeGaugeFixTangentVec_apply]; abel

/-- Unique $\mathfrak{sl}_2(\mathbb{R})$ gauge-slice decomposition at $x = 0$. -/
theorem existsUnique_sl2_friezeGaugeFix {T : ℝ} {Γ u : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hu : IsFriezeTangentVec T Γ u) :
    ∃! X : Matrix (Fin 2) (Fin 2) ℝ, X.trace = 0 ∧
      IsFriezeTangentVec T Γ (fun x ↦ u x - X *ᵥ Γ x) ∧
      IsFriezeGaugeFixed (fun x ↦ u x - X *ᵥ Γ x) := by
  have hU := frameMatrix2_det_unit hΓ
  refine ⟨friezeGaugeFixMatrix Γ u, ⟨friezeGaugeFixMatrix_trace_eq_zero hΓ hu,
    isFriezeTangentVec_friezeGaugeFixTangentVec hΓ hu,
    isFriezeGaugeFixed_friezeGaugeFixTangentVec hΓ hu.contDiff⟩, ?_⟩
  rintro X ⟨-, -, hgf⟩
  have hf : frameMatrix2 (u - fun x ↦ X *ᵥ Γ x) 0 = 0 :=
    (isFriezeGaugeFixed_iff_frameMatrix2_zero _).mp hgf
  rw [(frameMatrix2_add_sub hu.contDiff (contDiff_mulVec_const2 X hΓ.contDiff) 0).2,
    frameMatrix2_mulVec_const hΓ.contDiff 0, sub_eq_zero] at hf
  calc X = X * (frameMatrix2 Γ 0 * (frameMatrix2 Γ 0)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hU, Matrix.mul_one]
    _ = friezeGaugeFixMatrix Γ u := by
        rw [← Matrix.mul_assoc, ← hf, friezeGaugeFixMatrix_def]

/-- Infinitesimal variation $dH_u(x, y) = \det(u(x), \Gamma(y)) + \det(\Gamma(x), u(y))$ of
$H(x, y) = \det(\Gamma(x), \Gamma(y))$. -/
def friezeVar (Γ u : ℝ → Fin 2 → ℝ) (p : ℝ × ℝ) : ℝ :=
  det2 (u p.1) (Γ p.2) + det2 (Γ p.1) (u p.2)
/-- Definitional unfolding of `friezeVar`. -/
theorem friezeVar_def (Γ u : ℝ → Fin 2 → ℝ) :
    friezeVar Γ u = fun p ↦ det2 (u p.1) (Γ p.2) + det2 (Γ p.1) (u p.2) := by rfl
/-- Evaluation of `friezeVar`. -/
@[simp, grind =] theorem friezeVar_apply (Γ u : ℝ → Fin 2 → ℝ) (p : ℝ × ℝ) :
    friezeVar Γ u p = det2 (u p.1) (Γ p.2) + det2 (Γ p.1) (u p.2) := by rfl

/-- Smoothness of `friezeVar Γ u`. -/
theorem contDiff_friezeVar {Γ u : ℝ → Fin 2 → ℝ} (hΓ : ContDiff ℝ ∞ Γ) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (friezeVar Γ u) := by
  have hc : ∀ {a b : ℝ × ℝ → Fin 2 → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      ContDiff ℝ ∞ (fun p ↦ det2 (a p) (b p)) := fun {a b} ha hb ↦ by
    rw [show (fun p ↦ det2 (a p) (b p)) = fun p ↦ a p 0 * b p 1 - a p 1 * b p 0 from
      funext fun p ↦ det2_apply (a p) (b p)]
    exact ((contDiff_pi.mp ha 0).mul (contDiff_pi.mp hb 1)).sub
      ((contDiff_pi.mp ha 1).mul (contDiff_pi.mp hb 0))
  rw [friezeVar_def]
  exact (hc (hu.comp contDiff_fst) (hΓ.comp contDiff_snd)).add
    (hc (hΓ.comp contDiff_fst) (hu.comp contDiff_snd))

/-- $\mathrm{SL}_2(\mathbb{R})$ invariance of `friezeVar`. -/
@[simp] theorem friezeVar_sl2_invariant (g : SL(2, ℝ)) (Γ u : ℝ → Fin 2 → ℝ) :
    friezeVar (fun x ↦ g • Γ x) (fun x ↦ g • u x) = friezeVar Γ u := by
  funext p; rw [friezeVar_apply, friezeVar_apply, det2_sl2_smul, det2_sl2_smul]

/-- Infinitesimal $\mathfrak{sl}_2(\mathbb{R})$ variations annihilate `friezeVar`. -/
theorem friezeVar_sl2Lie_eq_zero (Γ : ℝ → Fin 2 → ℝ) {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.trace = 0) : friezeVar Γ (fun x ↦ X *ᵥ Γ x) = 0 := by
  funext p; rw [friezeVar_apply, Pi.zero_apply, det2_mulVec_add, hX, zero_mul]

/-- $\mathfrak{sl}_2(\mathbb{R})$ gauge invariance of `friezeVar`. -/
theorem friezeVar_friezeGaugeFixTangentVec {T : ℝ} {Γ u : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hu : IsFriezeTangentVec T Γ u) :
    friezeVar Γ (friezeGaugeFixTangentVec Γ u) = friezeVar Γ u := by
  funext p; rw [friezeVar_apply, friezeGaugeFixTangentVec_apply, friezeGaugeFixTangentVec_apply,
    det2_sub_left, det2_sub_right]
  have hz := congrFun (friezeVar_sl2Lie_eq_zero Γ (friezeGaugeFixMatrix_trace_eq_zero hΓ hu)) p
  rw [friezeVar_apply, Pi.zero_apply] at hz
  rw [friezeVar_apply]; linarith

/-- Under planar flag normalization of $\Gamma$ and gauge-fixing of $u$,
$dH_u(0, x) = u_1(x)$. -/
theorem friezeVar_slice_zero_eq_u1 {Γ u : ℝ → Fin 2 → ℝ} (hflag : IsFriezeFlagLift2 Γ)
    (huf : IsFriezeGaugeFixed u) (x : ℝ) : friezeVar Γ u (0, x) = u x 1 := by
  rw [friezeVar_apply]; dsimp only
  rw [huf.eval_zero, det2_zero_left, zero_add, hflag.eval_zero, det2_apply]; simp

private lemma smooth_uncurry_deriv_x2 {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry fun s x ↦ deriv (f s) x) := by
  have heq : (Function.uncurry fun s x ↦ deriv (f s) x) =
      fun p ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    ext ⟨s, x⟩
    exact (((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt x
      ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
    (contDiff_infty_iff_fderiv.mp hf).2

private lemma deriv_s_deriv_x2 {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (s₀ x : ℝ) :
    deriv (fun s ↦ deriv (f s) x) s₀ = deriv (fun z ↦ deriv (fun s ↦ f s z) s₀) x := by
  let F : ℝ × ℝ → ℝ := Function.uncurry f
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) (s₀, x) :=
    (((contDiff_infty_iff_fderiv.mp hf).2).differentiable (by simp)).differentiableAt
  let ev01 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  let ev10 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  rw [show (fun s ↦ deriv (f s) x) = fun s ↦ ev01 (fderiv ℝ F (s, x)) from funext fun s ↦
      (((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt x
        ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))).deriv,
    show (fun z ↦ deriv (fun s ↦ f s z) s₀) = fun z ↦ ev10 (fderiv ℝ F (s₀, z)) from
      funext fun z ↦ (((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
        s₀ ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ z))).deriv]
  have hlhs : HasDerivAt (fun s ↦ ev01 (fderiv ℝ F (s, x)))
      (ev01 (fderiv ℝ (fderiv ℝ F) (s₀, x) (1, 0))) s₀ := by
    simpa [Function.comp_def, id_eq] using ev01.hasFDerivAt.comp_hasDerivAt s₀
      (hDF.hasFDerivAt.comp_hasDerivAt s₀ ((hasDerivAt_id' s₀).prodMk (hasDerivAt_const s₀ x)))
  have hrhs : HasDerivAt (fun z ↦ ev10 (fderiv ℝ F (s₀, z)))
      (ev10 (fderiv ℝ (fderiv ℝ F) (s₀, x) (0, 1))) x := by
    simpa [Function.comp_def, id_eq] using ev10.hasFDerivAt.comp_hasDerivAt x
      (hDF.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x s₀).prodMk (hasDerivAt_id' x)))
  rw [hlhs.deriv, hrhs.deriv]; exact hf.contDiffAt.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)

/-- Smoothness and commuting $s$-derivatives for the 0-, 1-, and 2-jet of a smooth family
`γ_fam : ℝ → ℝ → Fin 2 → ℝ`. -/
theorem family_jet_hasDerivAt2 {γ_fam : ℝ → ℝ → Fin 2 → ℝ}
    (hγ : ContDiff ℝ ∞ (Function.uncurry γ_fam)) :
    let u : ℝ → Fin 2 → ℝ := fun x ↦ deriv (fun s ↦ γ_fam s x) 0
    ContDiff ℝ ∞ u ∧ (∀ x, HasDerivAt (fun s ↦ γ_fam s x) (u x) 0) ∧
      (∀ x, HasDerivAt (fun s ↦ deriv (γ_fam s) x) (deriv u x) 0) ∧
      (∀ x, HasDerivAt (fun s ↦ deriv (deriv (γ_fam s)) x) (deriv (deriv u) x) 0) := by
  intro u
  have hγi : ∀ i : Fin 2, ContDiff ℝ ∞ (Function.uncurry fun s x ↦ γ_fam s x i) :=
    contDiff_pi.mp hγ
  have hγs : ∀ s, ContDiff ℝ ∞ (γ_fam s) := fun s ↦ hγ.comp (contDiff_const.prodMk contDiff_id)
  have hu_c : ∀ x i, u x i = deriv (fun s ↦ γ_fam s x i) 0 := fun x i ↦ congrFun (deriv_pi
    fun j ↦ (((hγi j).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0)) i
  have hu_sm : ContDiff ℝ ∞ u := contDiff_pi.mpr fun i ↦ by
    let F : ℝ × ℝ → ℝ := Function.uncurry fun s x ↦ γ_fam s x i
    rw [show (fun x ↦ u x i) = fun x ↦ fderiv ℝ F (0, x) (1, 0) from funext fun x ↦ by
      rw [hu_c x i]
      exact (((hγi i).differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 x))).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      ((contDiff_infty_iff_fderiv.mp (hγi i)).2.comp (contDiff_const.prodMk contDiff_id))
  refine ⟨hu_sm, fun x ↦ hasDerivAt_pi.mpr fun i ↦ ?_, fun x ↦ hasDerivAt_pi.mpr fun i ↦ ?_,
    fun x ↦ hasDerivAt_pi.mpr fun i ↦ ?_⟩
  · rw [hu_c x i]
    exact (((hγi i).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0).hasDerivAt
  · have hc := deriv_s_deriv_x2 (hγi i) 0 x
    rw [show (fun z ↦ deriv (fun s ↦ γ_fam s z i) 0) = fun z ↦ u z i from
      funext fun z ↦ (hu_c z i).symm] at hc
    rw [funext fun s ↦ deriv_coord2 (hγs s) i x, deriv_coord2 hu_sm i x, ← hc]
    exact (((smooth_uncurry_deriv_x2 (hγi i)).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0).hasDerivAt
  · have hdi := smooth_uncurry_deriv_x2 (hγi i)
    have hc1 : (fun z ↦ deriv (fun s ↦ deriv (fun w ↦ γ_fam s w i) z) 0) =
        deriv (fun z ↦ u z i) := funext fun z ↦ by
      rw [deriv_s_deriv_x2 (hγi i) 0 z]; congr 1; exact funext fun w ↦ (hu_c w i).symm
    have hc2 := deriv_s_deriv_x2 hdi 0 x; rw [hc1] at hc2
    rw [funext fun s ↦ deriv_deriv_coord2 (hγs s) i x, deriv_deriv_coord2 hu_sm i x, ← hc2]
    exact (((smooth_uncurry_deriv_x2 hdi).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0).hasDerivAt

/-- Genuine directional derivative of $H_{\gamma_s}(p) = \det(\gamma_s(p_1), \gamma_s(p_2))$ at
$s = 0$. -/
theorem deriv_deform_friezeOfLift {Γ : ℝ → Fin 2 → ℝ} {γ_fam : ℝ → ℝ → Fin 2 → ℝ}
    (hγ : ContDiff ℝ ∞ (Function.uncurry γ_fam)) (h0 : γ_fam 0 = Γ) (p : ℝ × ℝ) :
    deriv (fun s ↦ friezeOfLift (γ_fam s) p) 0 =
      friezeVar Γ (fun x ↦ deriv (fun s ↦ γ_fam s x) 0) p := by
  obtain ⟨-, hd0, -, -⟩ := family_jet_hasDerivAt2 hγ
  have hd := (hasDerivAt_det2 (hd0 p.1) (hd0 p.2)).deriv
  simpa [friezeOfLift_apply, friezeVar_apply, h0] using hd

/-- Every smooth 1-parameter family of `IsFriezeCurveLift T` with $\gamma_0 = \Gamma$ produces an
`IsFriezeTangentVec T Γ` at $s = 0$. -/
theorem isFriezeTangentVec_of_smooth_family {T : ℝ} {Γ : ℝ → Fin 2 → ℝ}
    {γ_fam : ℝ → ℝ → Fin 2 → ℝ} (hγ : ContDiff ℝ ∞ (Function.uncurry γ_fam))
    (h0 : γ_fam 0 = Γ) (hfl : ∀ s : ℝ, IsFriezeCurveLift T (γ_fam s)) :
    IsFriezeTangentVec T Γ (fun x ↦ deriv (fun s ↦ γ_fam s x) 0) := by
  obtain ⟨hu_sm, hd0, hd1, -⟩ := family_jet_hasDerivAt2 hγ
  refine ⟨hu_sm, fun x ↦ by
    dsimp only; rw [show (fun s ↦ γ_fam s (x + T)) = fun s ↦ -γ_fam s x from
      funext fun s ↦ (hfl s).antiperiodic x, deriv.fun_neg], fun x ↦ ?_⟩
  have hdet := hasDerivAt_det2 (hd0 x) (hd1 x)
  rw [show (fun s ↦ det2 (γ_fam s x) (deriv (γ_fam s) x)) = fun _ ↦ (1 : ℝ) from
    funext fun s ↦ (hfl s).det2_deriv x] at hdet
  have hz := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).unique hdet; rw [h0] at hz; exact hz.symm

/-- Every planar unimodular tangent vector $u$ along an `IsFriezeCurveLift T Γ` is realized as
$\left.\frac{d}{ds}\right|_{s=0} \gamma_s$ for a smooth family of `IsFriezeCurveLift T`. -/
theorem exists_smooth_frieze_deformation {T : ℝ} {Γ u : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hu : IsFriezeTangentVec T Γ u) :
    ∃ γ_fam : ℝ → ℝ → Fin 2 → ℝ, ContDiff ℝ ∞ (Function.uncurry γ_fam) ∧ γ_fam 0 = Γ ∧
      (∀ s : ℝ, IsFriezeCurveLift T (γ_fam s)) ∧
      ∀ x : ℝ, deriv (fun s ↦ γ_fam s x) 0 = u x := by
  let c₂ : ℝ → ℝ := fun x ↦ det2 (u x) (deriv u x)
  have hc₂_sm : ContDiff ℝ ∞ c₂ := contDiff_det2 hu.contDiff (hu.contDiff.iterate_deriv 1)
  have hc₂_per : Function.Periodic c₂ T := fun x ↦ by
    dsimp [c₂]; rw [hu.antiperiodic x, deriv_antiperiodic2 hu.antiperiodic x,
      det2_neg_left, det2_neg_right, neg_neg]
  obtain ⟨x_max, -, hx_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hΓ.period_pos.le⟩
    hc₂_sm.continuous.abs.continuousOn
  let M : ℝ := |c₂ x_max|
  have hc₂_le : ∀ x : ℝ, |c₂ x| ≤ M := fun x ↦ by
    let k : ℤ := ⌊x / T⌋; let r : ℝ := x - k * T
    have hr0 : 0 ≤ r := by
      have hm := mul_le_mul_of_nonneg_right (Int.floor_le (x / T)) hΓ.period_pos.le
      rw [div_mul_cancel₀ _ hΓ.period_pos.ne'] at hm; dsimp [r, k]; linarith
    have hrT : r ≤ T := by
      have hm := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / T)) hΓ.period_pos
      rw [div_mul_cancel₀ _ hΓ.period_pos.ne', add_one_mul] at hm; dsimp [r, k]; linarith
    rw [show |c₂ x| = |c₂ r| by dsimp [r]; rw [hc₂_per.sub_int_mul_eq k]]; exact hx_max ⟨hr0, hrT⟩
  let δ : ℝ := 1 / (2 * Real.sqrt (M + 1))
  have hδ_pos : 0 < δ := by have : 0 ≤ M := abs_nonneg _; positivity
  let ψ : ℝ → ℝ := fun s ↦ s / (1 + (s / δ) ^ 2)
  have hψ_den : ∀ s : ℝ, 0 < 1 + (s / δ) ^ 2 := fun s ↦ by positivity
  have hψ_sm : ContDiff ℝ ∞ ψ := contDiff_id.div (contDiff_const.add ((contDiff_id.div
    contDiff_const (fun _ ↦ hδ_pos.ne')).pow 2)) fun s ↦ (hψ_den s).ne'
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hdψ0 : HasDerivAt ψ 1 0 := by
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + (s / δ) ^ 2) 0 0 := by
      convert (hasDerivAt_const (0 : ℝ) 1).add (((hasDerivAt_id' (0 : ℝ)).div_const δ).pow 2)
        using 1; simp
    convert (hasDerivAt_id' (0 : ℝ)).fun_div hden (by norm_num) using 1; norm_num
  have hψ_le : ∀ s : ℝ, |ψ s| ≤ δ := fun s ↦ by
    have hsq : 2 * |s / δ| ≤ 1 + (s / δ) ^ 2 := by
      nlinarith [sq_nonneg (|s / δ| - 1), sq_abs (s / δ)]
    have hq : |s / δ| / (1 + (s / δ) ^ 2) ≤ 1 :=
      (div_le_one (hψ_den s)).mpr (by linarith [abs_nonneg (s / δ)])
    rw [show ψ s = δ * ((s / δ) / (1 + (s / δ) ^ 2)) by dsimp [ψ]; field_simp [hδ_pos.ne'],
      abs_mul, abs_of_pos hδ_pos, abs_div, abs_of_pos (hψ_den s)]
    exact mul_le_of_le_one_right hδ_pos.le hq
  let σ : ℝ → ℝ → Fin 2 → ℝ := fun s x ↦ Γ x + ψ s • u x
  have hσ_det : ∀ s x : ℝ, det2 (σ s x) (deriv (σ s) x) = 1 + ψ s ^ 2 * c₂ x := fun s x ↦ by
    have hd1 : deriv (σ s) = fun z ↦ deriv Γ z + ψ s • deriv u z := funext fun z ↦
      ((hΓ.contDiff.differentiable (by simp) z).hasDerivAt.add
        ((hu.contDiff.differentiable (by simp) z).hasDerivAt.const_smul (ψ s))).deriv
    rw [congrFun hd1 x]; dsimp only [σ, c₂]
    simp only [det2_add_left, det2_add_right, det2_smul_left, det2_smul_right]
    linear_combination hΓ.det2_deriv x + ψ s * hu.linearized_det2 x
  have hΔ_pos : ∀ s x : ℝ, 0 < 1 + ψ s ^ 2 * c₂ x := fun s x ↦ by
    have hδ_sq : δ ^ 2 * (M + 1) = 1 / 4 := by
      dsimp [δ]
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by have : 0 ≤ M := abs_nonneg _; linarith)]
      field_simp [(by have : 0 ≤ M := abs_nonneg _; linarith : M + 1 ≠ 0)]; ring
    have hp2 : |ψ s ^ 2 * c₂ x| ≤ δ ^ 2 * M := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hψ_le s) 2) (hc₂_le x)
        (abs_nonneg _) (sq_nonneg _)
    have hM0 : 0 ≤ M := abs_nonneg _
    have hbd : δ ^ 2 * M ≤ 1 / 4 := by nlinarith [sq_nonneg δ]
    linarith [(abs_le.mp (hp2.trans hbd)).1]
  have hσ_unc : ContDiff ℝ ∞ (Function.uncurry σ) :=
    (hΓ.contDiff.comp contDiff_snd).add ((hψ_sm.comp contDiff_fst).smul
      (hu.contDiff.comp contDiff_snd))
  have hσ_norm_ne : ∀ s x : ℝ, σ s x 0 ^ 2 + σ s x 1 ^ 2 ≠ 0 := fun s x h0 ↦ by
    have h1 : σ s x 0 = 0 := by nlinarith [sq_nonneg (σ s x 0), sq_nonneg (σ s x 1)]
    have h2 : σ s x 1 = 0 := by nlinarith [sq_nonneg (σ s x 0), sq_nonneg (σ s x 1)]
    have hp := hΔ_pos s x
    rw [← hσ_det s x, det2_apply, h1, h2] at hp; simp at hp
  let dθ : ℝ × ℝ → ℝ := fun p ↦ (1 + ψ p.1 ^ 2 * c₂ p.2) / (σ p.1 p.2 0 ^ 2 + σ p.1 p.2 1 ^ 2)
  have hdθ_sm : ContDiff ℝ ∞ dθ :=
    (contDiff_const.add (((hψ_sm.comp contDiff_fst).pow 2).mul (hc₂_sm.comp contDiff_snd))).div
      ((((contDiff_pi.mp hσ_unc) 0).pow 2).add (((contDiff_pi.mp hσ_unc) 1).pow 2))
      fun q ↦ hσ_norm_ne q.1 q.2
  let I : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..T, dθ (s, t)
  have hI_cont : Continuous I := (ContDiff.parametric_intervalIntegral hdθ_sm).continuous
  have hσ_sm : ∀ s, ContDiff ℝ ∞ (σ s) := fun s ↦ by
    change ContDiff ℝ ∞ (Γ + ψ s • u); exact hΓ.contDiff.add (contDiff_const.smul hu.contDiff)
  have hσ_anti : ∀ s x, σ s (x + T) = -σ s x := fun s x ↦ by
    dsimp [σ]; rw [hΓ.antiperiodic x, hu.antiperiodic x, smul_neg, ← neg_add]
  have hI_int : ∀ s, ∃ k : ℤ, I s = k * Real.pi := fun s ↦ by
    obtain ⟨θ, hθ_sm, hθ_der, _, _, _, _, _, hdet⟩ :=
      exists_polarAngle_of_det2_deriv_pos (hσ_sm s) (fun x ↦ by rw [hσ_det]; exact hΔ_pos s x)
    have hd_eq : ∀ t, deriv θ t = dθ (s, t) := fun t ↦ by
      rw [hθ_der t, hσ_det]
    have hθ_int : θ T - θ 0 = I s := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := θ) (fun t _ ↦ ?_) ?_).symm
      · rw [← hd_eq t]; exact (hθ_sm.differentiable (by simp) t).hasDerivAt
      · exact (hdθ_sm.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
          0 T
    have hzero : det2 (σ s 0) (σ s T) = 0 := by
      rw [show σ s T = -σ s 0 by rw [← zero_add T]; exact hσ_anti s 0, det2_neg_right, det2_self,
        neg_zero]
    rw [hdet 0 T] at hzero
    have hr0 : Real.sqrt (σ s 0 0 ^ 2 + σ s 0 1 ^ 2) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (by positivity) (hσ_norm_ne s 0).symm)
    have hrT : Real.sqrt (σ s T 0 ^ 2 + σ s T 1 ^ 2) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (by positivity) (hσ_norm_ne s T).symm)
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left
      (mul_ne_zero hr0 hrT))
    exact ⟨k, by rw [← hθ_int, hk]⟩
  have hI_const : ∀ s, I s = I 0 := fun s ↦ by
    let S : Set ℝ := {r | I r = I 0}
    obtain ⟨k₀, hk₀⟩ := hI_int 0
    have hclopen : IsClopen S :=
      ⟨isClosed_eq hI_cont continuous_const, isOpen_iff_mem_nhds.mpr fun r hr ↦ by
        obtain ⟨kr, hkr⟩ := hI_int r
        refine Filter.mem_of_superset
          ((isOpen_Ioo (a := kr * Real.pi - Real.pi / 2)
            (b := kr * Real.pi + Real.pi / 2)).preimage hI_cont |>.mem_nhds
            (by rw [mem_preimage, hkr, mem_Ioo]; constructor <;> linarith [Real.pi_pos]))
          fun z hz ↦ ?_
        obtain ⟨kz, hkz⟩ := hI_int z; rw [mem_preimage, hkz, mem_Ioo] at hz
        have h1 : kr - 1 < kz := by
          exact_mod_cast (by nlinarith [Real.pi_pos] : (kr : ℝ) - 1 < kz)
        have h2 : kz < kr + 1 := by
          exact_mod_cast (by nlinarith [Real.pi_pos] : (kz : ℝ) < kr + 1)
        dsimp [S] at hr ⊢; rw [hkz, show kz = kr by omega, ← hkr, hr]⟩
    exact (Set.ext_iff.mp (hclopen.eq_univ ⟨0, rfl⟩) s).mpr (Set.mem_univ s)
  have hI_zero : I 0 = Real.pi := by
    obtain ⟨θ₀, hθ₀_sm, hθ₀_der, hθ₀_pos, hθ₀_mono, _, _, _, hdet₀⟩ :=
      exists_polarAngle_of_det2_deriv_pos hΓ.contDiff (fun x ↦ by rw [hΓ.det2_deriv]; exact one_pos)
    have hθ₀_int : θ₀ T - θ₀ 0 = I 0 := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := θ₀) (fun t _ ↦ ?_) ?_).symm
      · have hd : deriv θ₀ t = dθ (0, t) := by
          rw [hθ₀_der t, hΓ.det2_deriv t]; simp [dθ, σ, hψ0]
        rw [← hd]; exact (hθ₀_sm.differentiable (by simp) t).hasDerivAt
      · exact (hdθ_sm.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
          0 T
    obtain ⟨k₀, hk₀⟩ := hI_int 0
    have hk_pos : 0 < k₀ := by
      have hlt := hθ₀_mono hΓ.period_pos
      exact_mod_cast (by nlinarith [Real.pi_pos, hk₀, hθ₀_int] : (0 : ℝ) < k₀)
    have hk_le : k₀ ≤ 1 := by
      by_contra hgt
      have hk2 : (2 : ℝ) ≤ k₀ := by exact_mod_cast (show (2 : ℤ) ≤ k₀ by omega)
      obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Ioo hΓ.period_pos.le
        hθ₀_sm.continuous.continuousOn
        (show θ₀ 0 + Real.pi ∈ Ioo (θ₀ 0) (θ₀ T) from
          ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos, hk₀, hθ₀_int]⟩)
      have hdet_y := hdet₀ 0 y
      rw [hy_eq, add_sub_cancel_left, Real.sin_pi, mul_zero] at hdet_y
      exact (hΓ.pos hy_mem.1 (by simpa using hy_mem.2)).ne' hdet_y
    rw [hk₀, show k₀ = 1 by omega, Int.cast_one, one_mul]
  let γ_fam : ℝ → ℝ → Fin 2 → ℝ := fun s ↦ normalizeCurveLift (σ s)
  have hφ_eq : ∀ s x : ℝ,
      (det2 (σ s x) (deriv (σ s) x)) ^ (-(1 / 2 : ℝ)) =
        (1 + ψ s ^ 2 * c₂ x) ^ (-(1 / 2 : ℝ)) := fun s x ↦ by rw [hσ_det s x]
  have rpow_sm : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ},
      ContDiff ℝ ∞ f → (∀ x, f x ≠ 0) → ContDiff ℝ ∞ (fun x ↦ f x ^ (-(1 / 2 : ℝ))) :=
    fun hf hne ↦ contDiff_iff_contDiffAt.mpr fun x ↦
      (Real.contDiffAt_rpow_const_of_ne (hne x)).comp x hf.contDiffAt
  refine ⟨γ_fam, ?_, ?_, ?_, ?_⟩
  · let Δ2 : ℝ × ℝ → ℝ := fun p ↦ 1 + ψ p.1 ^ 2 * c₂ p.2
    have hΔ2_sm : ContDiff ℝ ∞ Δ2 :=
      contDiff_const.add (((hψ_sm.comp contDiff_fst).pow 2).mul (hc₂_sm.comp contDiff_snd))
    have hφ2_sm : ContDiff ℝ ∞ (fun p ↦ Δ2 p ^ (-(1 / 2 : ℝ))) :=
      rpow_sm (E := ℝ × ℝ) hΔ2_sm (fun q ↦ (hΔ_pos q.1 q.2).ne')
    refine contDiff_pi.mpr fun i ↦ ?_
    rw [show (fun p : ℝ × ℝ ↦ Function.uncurry γ_fam p i) =
        fun p ↦ Δ2 p ^ (-(1 / 2 : ℝ)) * (Γ p.2 i + ψ p.1 * u p.2 i) from
      funext fun ⟨s, x⟩ ↦ by dsimp [γ_fam, σ, Δ2]; rw [normalizeCurveLift_apply, hφ_eq s x]; rfl]
    exact hφ2_sm.mul ((((contDiff_pi.mp hΓ.contDiff) i).comp contDiff_snd).add
      ((hψ_sm.comp contDiff_fst).mul (((contDiff_pi.mp hu.contDiff) i).comp contDiff_snd)))
  · funext x i; dsimp [γ_fam, σ]; rw [normalizeCurveLift_apply, hφ_eq 0 x, hψ0]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; norm_num
  · intro s
    have hσ_danti : ∀ x, deriv (σ s) (x + T) = -deriv (σ s) x := deriv_antiperiodic2 (hσ_anti s)
    have hlam_per : ∀ x, (det2 (σ s x) (deriv (σ s) x)) ^ (-(1 / 2 : ℝ)) =
        (det2 (σ s (x + T)) (deriv (σ s) (x + T))) ^ (-(1 / 2 : ℝ)) := fun x ↦ by
      rw [hσ_anti s x, hσ_danti x, det2_neg_left, det2_neg_right, neg_neg]
    have hγ_sm : ContDiff ℝ ∞ (γ_fam s) := by
      have hΔs : ContDiff ℝ ∞ (fun x ↦ det2 (σ s x) (deriv (σ s) x)) :=
        contDiff_det2 (hσ_sm s) ((hσ_sm s).iterate_deriv 1)
      have hws : ContDiff ℝ ∞ (fun x ↦ (det2 (σ s x) (deriv (σ s) x)) ^ (-(1 / 2 : ℝ))) :=
        rpow_sm (E := ℝ) hΔs (fun x ↦ by rw [hσ_det]; exact (hΔ_pos s x).ne')
      rw [show γ_fam s = normalizeCurveLift (σ s) from rfl, normalizeCurveLift_def]
      exact hws.smul (hσ_sm s)
    have hγ_det : ∀ x, det2 (γ_fam s x) (deriv (γ_fam s) x) = 1 := fun x ↦ by
      let w : ℝ → ℝ := fun t ↦ (det2 (σ s t) (deriv (σ s) t)) ^ (-(1 / 2 : ℝ))
      have hw_sm : ContDiff ℝ ∞ w :=
        rpow_sm (E := ℝ) (contDiff_det2 (hσ_sm s) ((hσ_sm s).iterate_deriv 1))
          (fun t ↦ by rw [hσ_det]; exact (hΔ_pos s t).ne')
      have hder : deriv (w • σ s) x = w x • deriv (σ s) x + deriv w x • σ s x :=
        ((hw_sm.differentiable (by simp) x).hasDerivAt.smul
          ((hσ_sm s).differentiable (by simp) x).hasDerivAt).deriv
      rw [show γ_fam s = normalizeCurveLift (σ s) from rfl, normalizeCurveLift_def]
      change det2 (w x • σ s x) (deriv (w • σ s) x) = 1
      rw [hder]; simp only [det2_add_right, det2_smul_left, det2_smul_right, det2_self, mul_zero,
        add_zero]
      have hpos : 0 < det2 (σ s x) (deriv (σ s) x) := by rw [hσ_det]; exact hΔ_pos s x
      rw [show w x * (w x * det2 (σ s x) (deriv (σ s) x)) =
          (w x * w x) * det2 (σ s x) (deriv (σ s) x) by ring,
        show w x * w x = (det2 (σ s x) (deriv (σ s) x))⁻¹ by
          dsimp [w]; rw [← Real.rpow_add hpos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring,
            Real.rpow_neg_one],
        inv_mul_cancel₀ hpos.ne']
    obtain ⟨θ, hθ_sm, hθ_der, _, hθ_mono, _, _, _, hdet⟩ :=
      exists_polarAngle_of_det2_deriv_pos (hσ_sm s) (fun x ↦ by rw [hσ_det]; exact hΔ_pos s x)
    have hdθ_per : ∀ x, dθ (s, x + T) = dθ (s, x) := fun x ↦ by
      dsimp [dθ]; rw [hc₂_per x, hσ_anti s x]
      simp only [Pi.neg_apply, neg_sq]
    have hθ_per : ∀ x, θ (x + T) = θ x + Real.pi := fun x ↦ by
      have hconst : deriv (fun z ↦ θ (z + T) - θ z) = fun _ ↦ 0 := funext fun z ↦ by
        have hd1 : HasDerivAt (fun w ↦ θ (w + T)) (deriv θ (z + T)) z := by
          have hc := ((hθ_sm.differentiable (by simp) (z + T)).hasDerivAt).comp z
            ((hasDerivAt_id z).add_const T)
          simpa only [Function.comp_def, id_eq, mul_one] using hc
        have hd2 : HasDerivAt θ (deriv θ z) z :=
          (hθ_sm.differentiable (by simp) z).hasDerivAt
        rw [(hd1.fun_sub hd2).deriv, hθ_der (z + T), hθ_der z, hσ_det, hσ_det]
        change dθ (s, z + T) - dθ (s, z) = 0; rw [hdθ_per z, sub_self]
      have heq := is_const_of_deriv_eq_zero
        (((hθ_sm.comp (contDiff_id.add contDiff_const)).sub hθ_sm).differentiable (by simp))
        (congrFun hconst) x 0
      dsimp only [Function.comp_def, id_eq] at heq
      have hθ_int : θ T - θ 0 = I s := by
        refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := θ) (fun t _ ↦ ?_) ?_).symm
        · have hd : deriv θ t = dθ (s, t) := by rw [hθ_der t, hσ_det]
          rw [← hd]; exact (hθ_sm.differentiable (by simp) t).hasDerivAt
        · exact (hdθ_sm.continuous.comp
            (continuous_const.prodMk continuous_id)).intervalIntegrable 0 T
      rw [zero_add, hθ_int, hI_const s, hI_zero] at heq; linarith
    refine (isFriezeCurveLift_iff T (γ_fam s)).mpr ⟨hΓ.period_pos, hγ_sm, hγ_det, fun x ↦ by
      dsimp [γ_fam]; rw [normalizeCurveLift_apply, normalizeCurveLift_apply, ← hlam_per x,
        hσ_anti s x, smul_neg], fun x y hxy hyT ↦ ?_⟩
    dsimp [γ_fam]; rw [normalizeCurveLift_apply, normalizeCurveLift_apply, det2_smul_left,
      det2_smul_right, hdet x y]
    have hsin_pos : 0 < Real.sin (θ y - θ x) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hθ_mono hxy))
        (by have := hθ_mono hyT; rw [hθ_per x] at this; linarith)
    have hlam_pos : ∀ z, 0 < (det2 (σ s z) (deriv (σ s) z)) ^ (-(1 / 2 : ℝ)) := fun z ↦
      Real.rpow_pos_of_pos (by rw [hσ_det]; exact hΔ_pos s z) _
    have hr_pos : ∀ z, 0 < Real.sqrt (σ s z 0 ^ 2 + σ s z 1 ^ 2) := fun z ↦
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (hσ_norm_ne s z).symm)
    have := hlam_pos x; have := hlam_pos y; have := hr_pos x; have := hr_pos y; positivity
  · intro x
    let d : ℝ → ℝ := fun s ↦ 1 + ψ s ^ 2 * c₂ x
    let φx : ℝ → ℝ := fun s ↦ d s ^ (-(1 / 2 : ℝ))
    have hd_0 : HasDerivAt d 0 0 := by
      convert (hasDerivAt_const (0 : ℝ) 1).add ((hdψ0.pow 2).mul_const (c₂ x)) using 1
      rw [hψ0]; ring
    have hdφx_0 : HasDerivAt φx 0 0 := by
      convert hd_0.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (by dsimp [d]; rw [hψ0]; norm_num))
        using 1; ring
    have hφx0 : φx 0 = 1 := by dsimp [φx, d]; rw [hψ0]; norm_num
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
    rw [show (fun s ↦ γ_fam s x i) = fun s ↦ φx s * (Γ x i + ψ s * u x i) from funext fun s ↦ by
      dsimp [γ_fam, σ, φx, d]; rw [normalizeCurveLift_apply, hφ_eq s x]; rfl]
    convert hdφx_0.fun_mul ((hasDerivAt_const (0 : ℝ) (Γ x i)).add (hdψ0.mul_const (u x i)))
      using 1; simp [hφx0]

end Papers.arxiv_2603_19872
