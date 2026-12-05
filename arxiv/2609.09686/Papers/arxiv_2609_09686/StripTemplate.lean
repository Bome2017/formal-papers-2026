module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Diao, "Counterexamples for BFGS-type
   methods under arbitrary strong Wolfe constants", arXiv:2609.09686,
   https://arxiv.org/abs/2609.09686v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09686.SmoothBlocks
public import Papers.arxiv_2609_09686.TubeGeom

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strip Template, Axial Profile, Collar Agreement, and Limit Value

Formalization of Section 4.1 (`\label{sec:template}`, lines 505–614) and Lemmas
`\label{lem:admissible}`, `\label{lem:collar}` (Section 4.2, lines
621–761), and `\label{lem:finf}` (Section 4.3, lines 877–897) of Rui Diao,
*Counterexamples for BFGS-type methods under arbitrary strong Wolfe constants*
(`main.tex`, `arXiv:2609.09686`).

## Main declarations

- **Template components**: `surplusHeight`, `unilateralLeft`, `unilateralRight`, `axialCurv`,
  `axialVel`, `axialRelProfile`, `vertexVal`, `axialProfile`, `transTilt`, `stripTemplate`,
  `stripExt`, `vertexQuad`, `centerOfMass`, `limitVal`.
- **Smoothness (`ContDiff ℝ n`)**: `contDiff_axialCurv`, `contDiff_axialVel`,
  `contDiff_axialRelProfile`, `contDiff_axialProfile`, `contDiff_transTilt`,
  `contDiff_stripExt`, `contDiff_vertexQuad`.
- **Axial curvature**: `surplusHeight_pos`, `axialCurv_nonneg`,
  `axialCurv_eq_left_of_le`, `axialCurv_eq_right_of_ge`, `axialCurv_lt_inv_delta`,
  `integral_axialCurv_Icc`, `centerOfMass_affine`, `centerOfMass_strictAnti`,
  `centerOfMass_one_lt`, `centerOfMass_zero_gt`.
- **Axial profile**: `axialVel_zero`, `axialVel_one`, `axialVel_neg`,
  `strictAntiOn_axialProfile`, `axialProfile_eq_left_collar`, `axialProfile_eq_right_collar`,
  `vertexVal_sub_succ_eq_integral`, `armijoRatio_eq_centerOfMass`.
- **Collar agreement**: `stripExt_eq_vertexQuad_left`,
  `stripExt_eq_vertexQuad_right`, `stripExt_zero_eq_neg_fermiTau`.
- **Exterior limit value**: `vertexVal_strictAnti`,
  `vertexVal_sub_succ_le_zoutendijkCos`, `summable_vertexVal_sub_succ`, `limitVal_ge_neg_pi`,
  `limitVal_le_vertexVal`, `tendsto_vertexVal`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.09686`, Section 4):
- `\label{eq:Qk}`,
  `\label{eq:Q0collar}`: `vertexQuad`, `stripTemplate`, `stripExt`, `transTilt`,
  `unilateralLeft`, `unilateralRight`, `axialCurv`, `surplusHeight`, `axialVel`, `axialProfile`,
  `vertexVal`.
- `\label{lem:admissible}` (`lines 621–689`): `axialCurv_nonneg`, `axialCurv_eq_left_of_le`,
  `axialCurv_eq_right_of_ge`, `integral_axialCurv_Icc`, `centerOfMass_affine`,
  `centerOfMass_strictAnti`, `centerOfMass_one_lt`, `centerOfMass_zero_gt`.
- `\label{lem:profile}` (`lines 691–732`): `axialVel_one`, `axialVel_neg`,
  `strictAntiOn_axialProfile`, `vertexVal_succ_lt`, `axialProfile_eq_left_collar`,
  `axialProfile_eq_right_collar`, `vertexVal_sub_succ_eq_integral`, `armijoRatio_eq_centerOfMass`.
- `\label{lem:collar}` (`lines 737–761`): `contDiff_stripExt`, `stripExt_eq_vertexQuad_left`,
  `stripExt_eq_vertexQuad_right`, `stripExt_zero_eq_neg_fermiTau`.
- `\label{lem:finf}` (`lines 877–897`): `vertexVal_strictAnti`, `limitVal`, `limitVal_ge_neg_pi`,
  `limitVal_le_vertexVal`, `tendsto_vertexVal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09686

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Definitions of the Strip Template and Vertex Quadratics -/

/-- Surplus axial-curvature mass height `M_k = α_{k+1}/δ - (3/2)(α_k + α_{k+1})`. -/
def surplusHeight (δ : ℝ) (k : ℕ) : ℝ :=
  vertexCurv (k + 1) / δ - (3 / 2 : ℝ) * (vertexCurv k + vertexCurv (k + 1))

/-- Definitional unfolding of `surplusHeight`. -/
theorem surplusHeight_def (δ : ℝ) (k : ℕ) :
    surplusHeight δ k =
      vertexCurv (k + 1) / δ - (3 / 2 : ℝ) * (vertexCurv k + vertexCurv (k + 1)) := by
  rw [surplusHeight]

/-- Unilateral left profile `Λ_k^-(τ) = α_k (1 - S(τ; δ, 2δ)) + λ M_k Π(τ; δ, 2δ, 2δ, 3δ)`. -/
def unilateralLeft (δ : ℝ) (k : ℕ) (lam τ : ℝ) : ℝ :=
  vertexCurv k * (1 - smoothStep δ (2 * δ) τ) +
    lam * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ

/-- Definitional unfolding of `unilateralLeft`. -/
theorem unilateralLeft_def (δ : ℝ) (k : ℕ) (lam τ : ℝ) :
    unilateralLeft δ k lam τ =
      vertexCurv k * (1 - smoothStep δ (2 * δ) τ) +
        lam * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ := by
  rw [unilateralLeft]

/-- Unilateral right profile `Λ_k^+(τ) = α_{k+1} (1 - S(τ; δ, 2δ)) + (1 - λ) M_k Π(...)`. -/
def unilateralRight (δ : ℝ) (k : ℕ) (lam τ : ℝ) : ℝ :=
  vertexCurv (k + 1) * (1 - smoothStep δ (2 * δ) τ) +
    (1 - lam) * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ

/-- Definitional unfolding of `unilateralRight`. -/
theorem unilateralRight_def (δ : ℝ) (k : ℕ) (lam τ : ℝ) :
    unilateralRight δ k lam τ =
      vertexCurv (k + 1) * (1 - smoothStep δ (2 * δ) τ) +
        (1 - lam) * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ := by
  rw [unilateralRight]

/-- Axial second derivative `a''(τ) = Λ_k^-(τ) + Λ_k^+(1 - τ)`. -/
def axialCurv (δ : ℝ) (k : ℕ) (lam τ : ℝ) : ℝ :=
  unilateralLeft δ k lam τ + unilateralRight δ k lam (1 - τ)

/-- Definitional unfolding of `axialCurv`. -/
theorem axialCurv_def (δ : ℝ) (k : ℕ) (lam τ : ℝ) :
    axialCurv δ k lam τ = unilateralLeft δ k lam τ + unilateralRight δ k lam (1 - τ) := by
  rw [axialCurv]

/-- Axial first derivative `a'(τ) = η_k + ∫_0^τ a''(u) du`. -/
def axialVel (δ : ℝ) (k : ℕ) (lam τ : ℝ) : ℝ :=
  dirDeriv k + ∫ u in (0 : ℝ)..τ, axialCurv δ k lam u

/-- Definitional unfolding of `axialVel`. -/
theorem axialVel_def (δ : ℝ) (k : ℕ) (lam τ : ℝ) :
    axialVel δ k lam τ = dirDeriv k + ∫ u in (0 : ℝ)..τ, axialCurv δ k lam u := by
  rw [axialVel]

/-- Relative axial profile `a_k(τ) - f_k = ∫_0^τ a_k'(u) du`. -/
def axialRelProfile (δ : ℝ) (k : ℕ) (lam τ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..τ, axialVel δ k lam u

/-- Definitional unfolding of `axialRelProfile`. -/
theorem axialRelProfile_def (δ : ℝ) (k : ℕ) (lam τ : ℝ) :
    axialRelProfile δ k lam τ = ∫ u in (0 : ℝ)..τ, axialVel δ k lam u := by
  rw [axialRelProfile]

/-- Prescribed vertex objective values `f_k` with `f_0 = 0` and `f_{k+1} = a_k(1)`. -/
def vertexVal (δ : ℝ) (lam : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => vertexVal δ lam k + axialRelProfile δ k (lam k) 1

@[simp]
theorem vertexVal_zero (δ : ℝ) (lam : ℕ → ℝ) : vertexVal δ lam 0 = 0 := by rw [vertexVal]

/-- Step recurrence `f_{k+1} = f_k + (a_k(1) - f_k)`. -/
theorem vertexVal_succ (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ) :
    vertexVal δ lam (k + 1) = vertexVal δ lam k + axialRelProfile δ k (lam k) 1 := by
  rw [vertexVal]

/-- Axial profile `a_k(τ) = f_k + ∫_0^τ a_k'(u) du` along segment `k`. -/
def axialProfile (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ) (τ : ℝ) : ℝ :=
  vertexVal δ lam k + axialRelProfile δ k (lam k) τ

/-- Definitional unfolding of `axialProfile`. -/
theorem axialProfile_def (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ) (τ : ℝ) :
    axialProfile δ lam k τ = vertexVal δ lam k + axialRelProfile δ k (lam k) τ := by
  rw [axialProfile]

/-- Transverse linear tilt `b_k(τ) = ⟨g_k, ν_k⟩ + (⟨g_{k+1}, ν_k⟩ - ⟨g_k, ν_k⟩) S(τ; δ, 1 - δ)`. -/
def transTilt (k : ℕ) (δ τ : ℝ) : ℝ :=
  inner ℝ (orbitGrad k) (normalDir k) +
    (inner ℝ (orbitGrad (k + 1)) (normalDir k) - inner ℝ (orbitGrad k) (normalDir k)) *
      smoothStep δ (1 - δ) τ

/-- Definitional unfolding of `transTilt`. -/
theorem transTilt_def (k : ℕ) (δ τ : ℝ) :
    transTilt k δ τ =
      inner ℝ (orbitGrad k) (normalDir k) +
        (inner ℝ (orbitGrad (k + 1)) (normalDir k) - inner ℝ (orbitGrad k) (normalDir k)) *
          smoothStep δ (1 - δ) τ := by
  rw [transTilt]

/-- Strip template `F_k(τ, n) = a_k(τ) + b_k(τ) n + (1/2) a_k''(τ) n²` in Fermi coordinates. -/
def stripTemplate (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ) (τ n : ℝ) : ℝ :=
  axialProfile δ lam k τ + transTilt k δ τ * n + (1 / 2 : ℝ) * axialCurv δ k (lam k) τ * n ^ 2

/-- Definitional unfolding of `stripTemplate`. -/
theorem stripTemplate_def (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ) (τ n : ℝ) :
    stripTemplate δ lam k τ n =
      axialProfile δ lam k τ + transTilt k δ τ * n +
        (1 / 2 : ℝ) * axialCurv δ k (lam k) τ * n ^ 2 := by
  rw [stripTemplate]

/-- Globally smooth strip extension `F̃_k(x) = F_k(τ_k(x), n_k(x))` on `ℝ²`. -/
def stripExt (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  stripTemplate δ lam k (fermiTau k x) (fermiN k x)

/-- Definitional unfolding of `stripExt`. -/
theorem stripExt_def (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    stripExt δ lam k x = stripTemplate δ lam k (fermiTau k x) (fermiN k x) := by
  rw [stripExt]

/-- Isotropic vertex Taylor polynomial
`Q_k(x) = f_k + ⟨g_k, x - x_k⟩ + (α_k / 2) ‖x - x_k‖²`. -/
def vertexQuad (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  vertexVal δ lam k + inner ℝ (orbitGrad k) (x - orbitPt k) +
    (vertexCurv k / 2) * ‖x - orbitPt k‖ ^ 2

/-- Definitional unfolding of `vertexQuad`. -/
theorem vertexQuad_def (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    vertexQuad δ lam k x =
      vertexVal δ lam k + inner ℝ (orbitGrad k) (x - orbitPt k) +
        (vertexCurv k / 2) * ‖x - orbitPt k‖ ^ 2 := by
  rw [vertexQuad]

/-- Normalized center of mass `r_k(λ) = (1 / α_{k+1}) ∫_0^1 τ a''_λ(τ) dτ`. -/
def centerOfMass (δ : ℝ) (k : ℕ) (lam : ℝ) : ℝ :=
  (1 / vertexCurv (k + 1)) * ∫ τ in (0 : ℝ)..1, τ * axialCurv δ k lam τ

/-- Definitional unfolding of `centerOfMass`. -/
theorem centerOfMass_def (δ : ℝ) (k : ℕ) (lam : ℝ) :
    centerOfMass δ k lam =
      (1 / vertexCurv (k + 1)) * ∫ τ in (0 : ℝ)..1, τ * axialCurv δ k lam τ := by
  rw [centerOfMass]

/-- Exterior plateau limit value `f_∞ = inf_{k ≥ 0} f_k`. -/
def limitVal (δ : ℝ) (lam : ℕ → ℝ) : ℝ := ⨅ k : ℕ, vertexVal δ lam k

/-- Definitional unfolding of `limitVal`. -/
theorem limitVal_def (δ : ℝ) (lam : ℕ → ℝ) : limitVal δ lam = ⨅ k : ℕ, vertexVal δ lam k := by
  rw [limitVal]

/-! ### 2. Smoothness and Fundamental Calculus Relations -/

private lemma contDiff_integral_of_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun τ ↦ ∫ u in (0 : ℝ)..τ, g u) := by
  have hderiv : ∀ τ : ℝ, HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, g u) (g τ) τ := fun τ ↦
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable 0 τ)
      (hg.continuous.stronglyMeasurableAtFilter volume (𝓝 τ)) hg.continuous.continuousAt
  have hdiff : Differentiable ℝ (fun t ↦ ∫ u in (0 : ℝ)..t, g u) := fun t ↦
    (hderiv t).differentiableAt
  have heq : deriv (fun t ↦ ∫ u in (0 : ℝ)..t, g u) = g := funext fun t ↦ (hderiv t).deriv
  exact contDiff_infty_iff_deriv.mpr ⟨hdiff, by simpa only [heq] using hg⟩

/-- `unilateralLeft δ k lam` is `C^∞` on `ℝ`. -/
@[fun_prop]
theorem contDiff_unilateralLeft (δ : ℝ) (k : ℕ) (lam : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (unilateralLeft δ k lam) := by
  have heq : unilateralLeft δ k lam = fun τ ↦
      vertexCurv k * (1 - smoothStep δ (2 * δ) τ) +
        lam * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ :=
    funext fun τ ↦ unilateralLeft_def δ k lam τ
  rw [heq]
  exact (contDiff_const.mul (contDiff_const.sub (contDiff_smoothStep δ (2 * δ)))).add
    (contDiff_const.mul (contDiff_smoothWindow δ (2 * δ) (2 * δ) (3 * δ)))

/-- `unilateralRight δ k lam` is `C^∞` on `ℝ`. -/
@[fun_prop]
theorem contDiff_unilateralRight (δ : ℝ) (k : ℕ) (lam : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (unilateralRight δ k lam) := by
  have heq : unilateralRight δ k lam = fun τ ↦
      vertexCurv (k + 1) * (1 - smoothStep δ (2 * δ) τ) +
        (1 - lam) * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ :=
    funext fun τ ↦ unilateralRight_def δ k lam τ
  rw [heq]
  exact (contDiff_const.mul (contDiff_const.sub (contDiff_smoothStep δ (2 * δ)))).add
    (contDiff_const.mul (contDiff_smoothWindow δ (2 * δ) (2 * δ) (3 * δ)))

/-- `axialCurv δ k lam` is `C^∞` on `ℝ`. -/
@[fun_prop]
theorem contDiff_axialCurv (δ : ℝ) (k : ℕ) (lam : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (axialCurv δ k lam) := by
  have heq : axialCurv δ k lam = fun τ ↦
      unilateralLeft δ k lam τ + unilateralRight δ k lam (1 - τ) :=
    funext fun τ ↦ axialCurv_def δ k lam τ
  rw [heq]
  exact (contDiff_unilateralLeft δ k lam).add
    ((contDiff_unilateralRight δ k lam).comp (contDiff_const.sub contDiff_id))

/-- `axialVel δ k lam` is `C^∞` on `ℝ`. -/
@[fun_prop]
theorem contDiff_axialVel (δ : ℝ) (k : ℕ) (lam : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (axialVel δ k lam) := by
  have hinf : ContDiff ℝ ∞ (axialVel δ k lam) := by
    have heq : axialVel δ k lam = fun τ ↦ dirDeriv k + ∫ u in (0 : ℝ)..τ, axialCurv δ k lam u :=
      funext fun τ ↦ axialVel_def δ k lam τ
    rw [heq]
    exact contDiff_const.add (contDiff_integral_of_contDiff (contDiff_axialCurv δ k lam))
  exact hinf.of_le (WithTop.coe_le_coe.mpr le_top)

/-- `axialRelProfile δ k lam` is `C^∞` on `ℝ`. -/
@[fun_prop]
theorem contDiff_axialRelProfile (δ : ℝ) (k : ℕ) (lam : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (axialRelProfile δ k lam) := by
  have hinf : ContDiff ℝ ∞ (axialRelProfile δ k lam) := by
    have heq : axialRelProfile δ k lam = fun τ ↦ ∫ u in (0 : ℝ)..τ, axialVel δ k lam u :=
      funext fun τ ↦ axialRelProfile_def δ k lam τ
    rw [heq]
    exact contDiff_integral_of_contDiff (contDiff_axialVel δ k lam)
  exact hinf.of_le (WithTop.coe_le_coe.mpr le_top)

/-- `axialProfile δ lam k` is `C^∞` on `ℝ`. -/
@[fun_prop]
theorem contDiff_axialProfile (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (axialProfile δ lam k) := by
  have heq : axialProfile δ lam k = fun τ ↦ vertexVal δ lam k + axialRelProfile δ k (lam k) τ :=
    funext fun τ ↦ axialProfile_def δ lam k τ
  rw [heq]
  exact contDiff_const.add (contDiff_axialRelProfile δ k (lam k))

/-- `transTilt k δ` is `C^∞` on `ℝ`. -/
@[fun_prop]
theorem contDiff_transTilt (k : ℕ) (δ : ℝ) {n : ℕ∞} : ContDiff ℝ n (transTilt k δ) := by
  have heq : transTilt k δ = fun τ ↦
      inner ℝ (orbitGrad k) (normalDir k) +
        (inner ℝ (orbitGrad (k + 1)) (normalDir k) - inner ℝ (orbitGrad k) (normalDir k)) *
          smoothStep δ (1 - δ) τ :=
    funext fun τ ↦ transTilt_def k δ τ
  rw [heq]
  exact contDiff_const.add (contDiff_const.mul (contDiff_smoothStep δ (1 - δ)))

/-- `stripExt δ lam k` is `C^∞` on `ℝ²`. -/
@[fun_prop]
theorem contDiff_stripExt (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (stripExt δ lam k) := by
  have heq : stripExt δ lam k = fun x ↦
      axialProfile δ lam k (fermiTau k x) + transTilt k δ (fermiTau k x) * fermiN k x +
        (1 / 2 : ℝ) * axialCurv δ k (lam k) (fermiTau k x) * fermiN k x ^ 2 :=
    funext fun x ↦ by rw [stripExt_def, stripTemplate_def]
  rw [heq]
  have htau : ContDiff ℝ n (fermiTau k) := contDiff_fermiTau k
  have hN : ContDiff ℝ n (fermiN k) := contDiff_fermiN k
  exact ((contDiff_axialProfile δ lam k).comp htau).add
      (((contDiff_transTilt k δ).comp htau).mul hN) |>.add
    ((contDiff_const.mul ((contDiff_axialCurv δ k (lam k)).comp htau)).mul (hN.pow 2))

/-- `vertexQuad δ lam k` is `C^∞` (in fact polynomial) on `ℝ²`. -/
@[fun_prop]
theorem contDiff_vertexQuad (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (vertexQuad δ lam k) := by
  have heq : vertexQuad δ lam k = fun x ↦
      vertexVal δ lam k + inner ℝ (orbitGrad k) (x - orbitPt k) +
        (vertexCurv k / 2) * ‖x - orbitPt k‖ ^ 2 :=
    funext fun x ↦ vertexQuad_def δ lam k x
  rw [heq]
  have hdiff : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - orbitPt k) :=
    contDiff_id.sub contDiff_const
  exact (contDiff_const.add (ContDiff.inner ℝ contDiff_const hdiff)).add
    (contDiff_const.mul (ContDiff.norm_sq ℝ hdiff))

/-- Derivative of `axialVel δ k lam`: `(a')'(τ) = a''(τ)`. -/
theorem hasDerivAt_axialVel (δ : ℝ) (k : ℕ) (lam τ : ℝ) :
    HasDerivAt (axialVel δ k lam) (axialCurv δ k lam τ) τ := by
  have hc : Continuous (axialCurv δ k lam) := (contDiff_axialCurv δ k lam (n := 0)).continuous
  have heq : axialVel δ k lam = fun t ↦ dirDeriv k + ∫ u in (0 : ℝ)..t, axialCurv δ k lam u :=
    funext fun t ↦ axialVel_def δ k lam t
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 τ)
    (hc.stronglyMeasurableAtFilter volume (𝓝 τ)) hc.continuousAt).const_add (dirDeriv k)

/-- Derivative of `axialRelProfile δ k lam`. -/
theorem hasDerivAt_axialRelProfile (δ : ℝ) (k : ℕ) (lam τ : ℝ) :
    HasDerivAt (axialRelProfile δ k lam) (axialVel δ k lam τ) τ := by
  have hc : Continuous (axialVel δ k lam) := (contDiff_axialVel δ k lam (n := 0)).continuous
  have heq : axialRelProfile δ k lam = fun t ↦ ∫ u in (0 : ℝ)..t, axialVel δ k lam u :=
    funext fun t ↦ axialRelProfile_def δ k lam t
  rw [heq]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 τ)
    (hc.stronglyMeasurableAtFilter volume (𝓝 τ)) hc.continuousAt

/-- Derivative of `axialProfile δ lam k`: `a_k'(τ) = axialVel δ k (lam k) τ`. -/
theorem hasDerivAt_axialProfile (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ) (τ : ℝ) :
    HasDerivAt (axialProfile δ lam k) (axialVel δ k (lam k) τ) τ := by
  have heq : axialProfile δ lam k = fun t ↦ vertexVal δ lam k + axialRelProfile δ k (lam k) t :=
    funext fun t ↦ axialProfile_def δ lam k t
  rw [heq]
  exact (hasDerivAt_axialRelProfile δ k (lam k) τ).const_add (vertexVal δ lam k)

/-- Initial value `axialProfile δ lam k 0 = f_k`. -/
@[simp]
theorem axialProfile_zero (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ) :
    axialProfile δ lam k 0 = vertexVal δ lam k := by
  rw [axialProfile_def, axialRelProfile_def, intervalIntegral.integral_same, add_zero]

/-- Endpoint value `axialProfile δ lam k 1 = f_{k+1}`. -/
@[simp]
theorem axialProfile_one (δ : ℝ) (lam : ℕ → ℝ) (k : ℕ) :
    axialProfile δ lam k 1 = vertexVal δ lam (k + 1) := by
  rw [axialProfile_def, vertexVal_succ]

/-- Initial slope `axialVel δ k lam 0 = η_k = -α_{k+1}`. -/
@[simp]
theorem axialVel_zero (δ : ℝ) (k : ℕ) (lam : ℝ) : axialVel δ k lam 0 = dirDeriv k := by
  rw [axialVel_def, intervalIntegral.integral_same, add_zero]

/-! ### 3. Axial Curvature Properties -/

/-- Lower bound `M_k > (31 / 2) α_{k+1} > 0` for `0 < δ ≤ 1 / 20`. -/
theorem surplusHeight_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ) :
    (31 / 2 : ℝ) * vertexCurv (k + 1) < surplusHeight δ k := by
  have hratio : vertexCurv k < 2 * vertexCurv (k + 1) := vertexCurv_lt_two_mul_succ k
  have hpos : 0 < vertexCurv (k + 1) := vertexCurv_pos k
  have hdiv : (20 : ℝ) * vertexCurv (k + 1) ≤ vertexCurv (k + 1) / δ := by
    rw [le_div_iff₀ hδ0]
    nlinarith
  rw [surplusHeight_def]
  linarith

/-- Nonnegativity of `unilateralLeft` when `0 < δ ≤ 1 / 20` and `0 ≤ lam`. -/
theorem unilateralLeft_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    {lam : ℝ} (hlam : 0 ≤ lam) (τ : ℝ) : 0 ≤ unilateralLeft δ k lam τ := by
  have hcap : 0 ≤ vertexCurv k * (1 - smoothStep δ (2 * δ) τ) :=
    mul_nonneg (vertexCurv_nonneg k) (sub_nonneg.mpr (smoothStep_le_one _ _ _))
  have hM : 0 ≤ surplusHeight δ k := by
    linarith [surplusHeight_pos hδ0 hδ20 k, vertexCurv_pos k]
  have hwin : 0 ≤ smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ :=
    smoothWindow_nonneg (by linarith) le_rfl (by linarith) τ
  rw [unilateralLeft_def]
  exact add_nonneg hcap (mul_nonneg (mul_nonneg hlam hM) hwin)

/-- Nonnegativity of `unilateralRight` when `0 < δ ≤ 1 / 20` and `lam ≤ 1`. -/
theorem unilateralRight_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    {lam : ℝ} (hlam : lam ≤ 1) (τ : ℝ) : 0 ≤ unilateralRight δ k lam τ := by
  have hcap : 0 ≤ vertexCurv (k + 1) * (1 - smoothStep δ (2 * δ) τ) :=
    mul_nonneg (vertexCurv_pos k).le (sub_nonneg.mpr (smoothStep_le_one _ _ _))
  have hM : 0 ≤ surplusHeight δ k := by
    linarith [surplusHeight_pos hδ0 hδ20 k, vertexCurv_pos k]
  have hwin : 0 ≤ smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ :=
    smoothWindow_nonneg (by linarith) le_rfl (by linarith) τ
  rw [unilateralRight_def]
  exact add_nonneg hcap (mul_nonneg (mul_nonneg (sub_nonneg.mpr hlam) hM) hwin)

/-- Nonnegativity `a''_λ(τ) ≥ 0` on `ℝ` for `0 < δ ≤ 1 / 20` and `λ ∈ [0, 1]`. -/
theorem axialCurv_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) : 0 ≤ axialCurv δ k lam τ := by
  rw [axialCurv_def]
  exact add_nonneg (unilateralLeft_nonneg hδ0 hδ20 k hlam.1 τ)
    (unilateralRight_nonneg hδ0 hδ20 k hlam.2 (1 - τ))

/-- Left collar value: `unilateralLeft δ k lam τ = α_k` for `τ ≤ δ` (`0 < δ`). -/
theorem unilateralLeft_eq_of_le {δ : ℝ} (hδ0 : 0 < δ) (k : ℕ) (lam : ℝ) {τ : ℝ} (hτ : τ ≤ δ) :
    unilateralLeft δ k lam τ = vertexCurv k := by
  rw [unilateralLeft_def, smoothStep_eq_zero_of_le (by linarith) hτ,
    smoothWindow_eq_zero_of_le (by linarith) le_rfl (by linarith) hτ]
  ring

/-- Left vanishing outside support: `unilateralLeft δ k lam τ = 0` for `3 * δ ≤ τ` (`0 < δ`). -/
theorem unilateralLeft_eq_zero_of_ge {δ : ℝ} (hδ0 : 0 < δ) (k : ℕ) (lam : ℝ) {τ : ℝ}
    (hτ : 3 * δ ≤ τ) : unilateralLeft δ k lam τ = 0 := by
  rw [unilateralLeft_def, smoothStep_eq_one_of_ge (by linarith) (by linarith),
    smoothWindow_eq_zero_of_ge (by linarith) le_rfl (by linarith) hτ]
  ring

/-- Right collar value: `unilateralRight δ k lam τ = α_{k+1}` for `τ ≤ δ` (`0 < δ`). -/
theorem unilateralRight_eq_of_le {δ : ℝ} (hδ0 : 0 < δ) (k : ℕ) (lam : ℝ) {τ : ℝ} (hτ : τ ≤ δ) :
    unilateralRight δ k lam τ = vertexCurv (k + 1) := by
  rw [unilateralRight_def, smoothStep_eq_zero_of_le (by linarith) hτ,
    smoothWindow_eq_zero_of_le (by linarith) le_rfl (by linarith) hτ]
  ring

/-- Right vanishing outside support: `unilateralRight δ k lam τ = 0` for `3 * δ ≤ τ` (`0 < δ`). -/
theorem unilateralRight_eq_zero_of_ge {δ : ℝ} (hδ0 : 0 < δ) (k : ℕ) (lam : ℝ) {τ : ℝ}
    (hτ : 3 * δ ≤ τ) : unilateralRight δ k lam τ = 0 := by
  rw [unilateralRight_def, smoothStep_eq_one_of_ge (by linarith) (by linarith),
    smoothWindow_eq_zero_of_ge (by linarith) le_rfl (by linarith) hτ]
  ring

/-- Left collar agreement of `a''`: `axialCurv δ k lam τ = α_k` for `τ ≤ δ` when
`0 < δ ≤ 1 / 20`. -/
theorem axialCurv_eq_left_of_le {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ) (lam : ℝ)
    {τ : ℝ} (hτ : τ ≤ δ) : axialCurv δ k lam τ = vertexCurv k := by
  rw [axialCurv_def, unilateralLeft_eq_of_le hδ0 k lam hτ,
    unilateralRight_eq_zero_of_ge hδ0 k lam (by linarith), add_zero]

/-- Right collar agreement of `a''`: `axialCurv δ k lam τ = α_{k+1}` for `1 - δ ≤ τ` when
`0 < δ ≤ 1 / 20`. -/
theorem axialCurv_eq_right_of_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ) (lam : ℝ)
    {τ : ℝ} (hτ : 1 - δ ≤ τ) : axialCurv δ k lam τ = vertexCurv (k + 1) := by
  rw [axialCurv_def, unilateralLeft_eq_zero_of_ge hδ0 k lam (by linarith),
    unilateralRight_eq_of_le hδ0 k lam (by linarith), zero_add]

/-- Support separation: `axialCurv δ k lam τ = 0` on the central gap `[3δ, 1 - 3δ]`. -/
theorem axialCurv_eq_zero_of_mem_Icc {δ : ℝ} (hδ0 : 0 < δ) (k : ℕ) (lam : ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (3 * δ) (1 - 3 * δ)) : axialCurv δ k lam τ = 0 := by
  rw [axialCurv_def, unilateralLeft_eq_zero_of_ge hδ0 k lam hτ.1,
    unilateralRight_eq_zero_of_ge hδ0 k lam (by linarith [hτ.2]), add_zero]

/-- Uniform pointwise upper bound `a''_λ(τ) < α_{k+1} / δ ≤ 1 / δ` on `ℝ` for `0 < δ ≤ 1 / 20`
and `λ ∈ [0, 1]`. -/
theorem axialCurv_lt_inv_delta {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) :
    axialCurv δ k lam τ < vertexCurv (k + 1) / δ := by
  have hM : 0 < surplusHeight δ k := by
    have := surplusHeight_pos hδ0 hδ20 k
    have := vertexCurv_pos k
    linarith
  have hcap_bound : max (vertexCurv k) (vertexCurv (k + 1)) + surplusHeight δ k <
      vertexCurv (k + 1) / δ := by
    have ha0 : 0 ≤ vertexCurv k := vertexCurv_nonneg k
    have ha1 : 0 < vertexCurv (k + 1) := vertexCurv_pos k
    have hmax : max (vertexCurv k) (vertexCurv (k + 1)) ≤ vertexCurv k + vertexCurv (k + 1) :=
      max_le (le_add_of_nonneg_right ha1.le) (le_add_of_nonneg_left ha0)
    rw [surplusHeight_def]
    linarith
  have hlt : unilateralLeft δ k lam τ ≤ vertexCurv k + surplusHeight δ k := by
    rw [unilateralLeft_def]
    have h1 : vertexCurv k * (1 - smoothStep δ (2 * δ) τ) ≤ vertexCurv k := by
      nlinarith [vertexCurv_nonneg k, smoothStep_nonneg δ (2 * δ) τ]
    have h2 : lam * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ ≤
        surplusHeight δ k := by
      have hw : smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ ∈ Set.Icc (0 : ℝ) 1 :=
        smoothWindow_mem_Icc (by linarith) le_rfl (by linarith) τ
      have hlamM : lam * surplusHeight δ k ≤ surplusHeight δ k := by nlinarith [hlam.2]
      nlinarith [hw.1, hw.2, hlam.1]
    linarith
  have hrt : unilateralRight δ k lam (1 - τ) ≤ vertexCurv (k + 1) + surplusHeight δ k := by
    rw [unilateralRight_def]
    have h1 : vertexCurv (k + 1) * (1 - smoothStep δ (2 * δ) (1 - τ)) ≤ vertexCurv (k + 1) := by
      nlinarith [(vertexCurv_pos k).le, smoothStep_nonneg δ (2 * δ) (1 - τ)]
    have h2 : (1 - lam) * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) (1 - τ) ≤
        surplusHeight δ k := by
      have hw : smoothWindow δ (2 * δ) (2 * δ) (3 * δ) (1 - τ) ∈ Set.Icc (0 : ℝ) 1 :=
        smoothWindow_mem_Icc (by linarith) le_rfl (by linarith) (1 - τ)
      have hlamM : (1 - lam) * surplusHeight δ k ≤ surplusHeight δ k := by nlinarith [hlam.1]
      nlinarith [hw.1, hw.2, hlam.2]
    linarith
  rw [axialCurv_def]
  by_cases hτ : τ ≤ 1 - 3 * δ
  · rw [unilateralRight_eq_zero_of_ge hδ0 k lam (by linarith), add_zero]
    exact hlt.trans_lt (by linarith [le_max_left (vertexCurv k) (vertexCurv (k + 1))])
  · have hτ' : 3 * δ ≤ τ := by linarith
    rw [unilateralLeft_eq_zero_of_ge hδ0 k lam hτ', zero_add]
    exact hrt.trans_lt (by linarith [le_max_right (vertexCurv k) (vertexCurv (k + 1))])

/-- Uniform bound `axialCurv δ k lam τ ≤ 1 / δ`. -/
theorem axialCurv_le_inv_delta {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) :
    axialCurv δ k lam τ ≤ 1 / δ :=
  (axialCurv_lt_inv_delta hδ0 hδ20 k hlam τ).le.trans
    (div_le_div_of_nonneg_right (vertexCurv_le_one (k + 1)) hδ0.le)

/-- Integral of `unilateralLeft` over `[0, 1]` when `0 < δ ≤ 1 / 20`. -/
theorem integral_unilateralLeft_Icc {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    (lam : ℝ) :
    ∫ τ in (0 : ℝ)..1, unilateralLeft δ k lam τ =
      (3 / 2 : ℝ) * vertexCurv k * δ + lam * surplusHeight δ k * δ := by
  have hint : ∀ a b, IntervalIntegrable (unilateralLeft δ k lam) volume a b := fun a b ↦
    (contDiff_unilateralLeft δ k lam (n := 0)).continuous.intervalIntegrable a b
  have hsplit1 : (∫ τ in (0 : ℝ)..1, unilateralLeft δ k lam τ) =
      (∫ τ in (0 : ℝ)..(2 * δ), unilateralLeft δ k lam τ) +
        (∫ τ in (2 * δ)..(3 * δ), unilateralLeft δ k lam τ) +
        (∫ τ in (3 * δ)..1, unilateralLeft δ k lam τ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (2 * δ)) (hint (2 * δ) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (2 * δ) (3 * δ)) (hint (3 * δ) 1),
      add_assoc]
  have h1 : IntervalIntegrable (fun τ ↦ vertexCurv k * (1 - smoothStep δ (2 * δ) τ)) volume 0 1 :=
    (continuous_const.mul (continuous_const.sub
      (contDiff_smoothStep δ (2 * δ) (n := 0)).continuous)).intervalIntegrable 0 1
  have h2 : IntervalIntegrable
      (fun τ ↦ lam * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ) volume 0 1 :=
    (continuous_const.mul
      (contDiff_smoothWindow δ (2 * δ) (2 * δ) (3 * δ) (n := 0)).continuous).intervalIntegrable 0 1
  have hadd : (∫ τ in (0 : ℝ)..1, unilateralLeft δ k lam τ) =
      (∫ τ in (0 : ℝ)..1, vertexCurv k * (1 - smoothStep δ (2 * δ) τ)) +
        ∫ τ in (0 : ℝ)..1, lam * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ := by
    have heq : unilateralLeft δ k lam = fun τ ↦
        vertexCurv k * (1 - smoothStep δ (2 * δ) τ) +
          lam * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ :=
      funext fun τ ↦ unilateralLeft_def δ k lam τ
    rw [heq, intervalIntegral.integral_add h1 h2]
  have hcap : ∫ τ in (0 : ℝ)..1, vertexCurv k * (1 - smoothStep δ (2 * δ) τ) =
      (3 / 2 : ℝ) * vertexCurv k * δ := by
    have hcongr : ∫ τ in (2 * δ)..1, (1 - smoothStep δ (2 * δ) τ) = 0 := by
      have hc : EqOn (fun τ ↦ 1 - smoothStep δ (2 * δ) τ) (fun _ ↦ (0 : ℝ)) [[2 * δ, 1]] := by
        intro τ hτ
        rw [uIcc_of_le (by linarith)] at hτ
        dsimp only
        rw [smoothStep_eq_one_of_ge (by linarith) hτ.1, sub_self]
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    have hi : ∀ a b, IntervalIntegrable (fun τ ↦ 1 - smoothStep δ (2 * δ) τ) volume a b :=
      fun a b ↦ (continuous_const.sub
        (contDiff_smoothStep δ (2 * δ) (n := 0)).continuous).intervalIntegrable a b
    rw [intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (2 * δ)) (hi (2 * δ) 1),
      hcongr, add_zero, integral_one_sub_smoothStep hδ0.le (by linarith)]
    ring
  have hspike : ∫ τ in (0 : ℝ)..1,
      lam * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ =
      lam * surplusHeight δ k * δ := by
    have hi : ∀ a b,
        IntervalIntegrable (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) volume a b := fun a b ↦
      (contDiff_smoothWindow δ (2 * δ) (2 * δ) (3 * δ) (n := 0)).continuous.intervalIntegrable a b
    have hleft0 : ∫ τ in (0 : ℝ)..δ, smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ = 0 := by
      have hc : EqOn (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) (fun _ ↦ (0 : ℝ)) [[0, δ]] := by
        intro τ hτ
        rw [uIcc_of_le hδ0.le] at hτ
        exact smoothWindow_eq_zero_of_le (by linarith) le_rfl (by linarith) hτ.2
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    have hright0 : ∫ τ in (3 * δ)..1, smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ = 0 := by
      have hc : EqOn (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) (fun _ ↦ (0 : ℝ))
          [[3 * δ, 1]] := by
        intro τ hτ
        rw [uIcc_of_le (by linarith)] at hτ
        exact smoothWindow_eq_zero_of_ge (by linarith) le_rfl (by linarith) hτ.1
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    rw [intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 δ) (hi δ 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hi δ (3 * δ)) (hi (3 * δ) 1),
      hleft0, hright0, zero_add, add_zero]
    have hmid : ∫ τ in δ..(3 * δ), smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ = δ := by
      simpa only [show (2 * δ - δ : ℝ) = δ by ring, show (2 * δ + δ : ℝ) = 3 * δ by ring] using
        integral_smoothWindow_spike_Icc (t₁ := 2 * δ) hδ0
    rw [hmid]
  clear hsplit1 hint
  rw [hadd, hcap, hspike]

/-- Integral of `unilateralRight` over `[0, 1]` when `0 < δ ≤ 1 / 20`. -/
theorem integral_unilateralRight_Icc {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    (lam : ℝ) :
    ∫ τ in (0 : ℝ)..1, unilateralRight δ k lam τ =
      (3 / 2 : ℝ) * vertexCurv (k + 1) * δ + (1 - lam) * surplusHeight δ k * δ := by
  have h1 : IntervalIntegrable (fun τ ↦ vertexCurv (k + 1) * (1 - smoothStep δ (2 * δ) τ))
      volume 0 1 :=
    (continuous_const.mul (continuous_const.sub
      (contDiff_smoothStep δ (2 * δ) (n := 0)).continuous)).intervalIntegrable 0 1
  have h2 : IntervalIntegrable
      (fun τ ↦ (1 - lam) * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ)
      volume 0 1 :=
    (continuous_const.mul
      (contDiff_smoothWindow δ (2 * δ) (2 * δ) (3 * δ) (n := 0)).continuous).intervalIntegrable 0 1
  have hadd : (∫ τ in (0 : ℝ)..1, unilateralRight δ k lam τ) =
      (∫ τ in (0 : ℝ)..1, vertexCurv (k + 1) * (1 - smoothStep δ (2 * δ) τ)) +
        ∫ τ in (0 : ℝ)..1,
          (1 - lam) * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ := by
    have heq : unilateralRight δ k lam = fun τ ↦
        vertexCurv (k + 1) * (1 - smoothStep δ (2 * δ) τ) +
          (1 - lam) * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ :=
      funext fun τ ↦ unilateralRight_def δ k lam τ
    rw [heq, intervalIntegral.integral_add h1 h2]
  have hcap : ∫ τ in (0 : ℝ)..1, vertexCurv (k + 1) * (1 - smoothStep δ (2 * δ) τ) =
      (3 / 2 : ℝ) * vertexCurv (k + 1) * δ := by
    have hcongr : ∫ τ in (2 * δ)..1, (1 - smoothStep δ (2 * δ) τ) = 0 := by
      have hc : EqOn (fun τ ↦ 1 - smoothStep δ (2 * δ) τ) (fun _ ↦ (0 : ℝ)) [[2 * δ, 1]] := by
        intro τ hτ
        rw [uIcc_of_le (by linarith)] at hτ
        dsimp only
        rw [smoothStep_eq_one_of_ge (by linarith) hτ.1, sub_self]
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    have hi : ∀ a b, IntervalIntegrable (fun τ ↦ 1 - smoothStep δ (2 * δ) τ) volume a b :=
      fun a b ↦ (continuous_const.sub
        (contDiff_smoothStep δ (2 * δ) (n := 0)).continuous).intervalIntegrable a b
    rw [intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (2 * δ)) (hi (2 * δ) 1),
      hcongr, add_zero, integral_one_sub_smoothStep hδ0.le (by linarith)]
    ring
  have hspike : ∫ τ in (0 : ℝ)..1,
      (1 - lam) * surplusHeight δ k * smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ =
      (1 - lam) * surplusHeight δ k * δ := by
    have hi : ∀ a b,
        IntervalIntegrable (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) volume a b := fun a b ↦
      (contDiff_smoothWindow δ (2 * δ) (2 * δ) (3 * δ) (n := 0)).continuous.intervalIntegrable a b
    have hleft0 : ∫ τ in (0 : ℝ)..δ, smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ = 0 := by
      have hc : EqOn (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) (fun _ ↦ (0 : ℝ)) [[0, δ]] := by
        intro τ hτ
        rw [uIcc_of_le hδ0.le] at hτ
        exact smoothWindow_eq_zero_of_le (by linarith) le_rfl (by linarith) hτ.2
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    have hright0 : ∫ τ in (3 * δ)..1, smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ = 0 := by
      have hc : EqOn (smoothWindow δ (2 * δ) (2 * δ) (3 * δ)) (fun _ ↦ (0 : ℝ))
          [[3 * δ, 1]] := by
        intro τ hτ
        rw [uIcc_of_le (by linarith)] at hτ
        exact smoothWindow_eq_zero_of_ge (by linarith) le_rfl (by linarith) hτ.1
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    rw [intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 δ) (hi δ 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hi δ (3 * δ)) (hi (3 * δ) 1),
      hleft0, hright0, zero_add, add_zero]
    have hmid : ∫ τ in δ..(3 * δ), smoothWindow δ (2 * δ) (2 * δ) (3 * δ) τ = δ := by
      simpa only [show (2 * δ - δ : ℝ) = δ by ring, show (2 * δ + δ : ℝ) = 3 * δ by ring] using
        integral_smoothWindow_spike_Icc (t₁ := 2 * δ) hδ0
    rw [hmid]
  rw [hadd, hcap, hspike]

/-- Total axial-curvature mass `∫_0^1 a''_λ(τ) dτ = α_{k+1}` independently of `λ`. -/
theorem integral_axialCurv_Icc {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ) (lam : ℝ) :
    ∫ τ in (0 : ℝ)..1, axialCurv δ k lam τ = vertexCurv (k + 1) := by
  have hiL : IntervalIntegrable (unilateralLeft δ k lam) volume 0 1 :=
    (contDiff_unilateralLeft δ k lam (n := 0)).continuous.intervalIntegrable 0 1
  have hiR : IntervalIntegrable (fun τ ↦ unilateralRight δ k lam (1 - τ)) volume 0 1 :=
    ((contDiff_unilateralRight δ k lam (n := 0)).continuous.comp
      (continuous_const.sub continuous_id)).intervalIntegrable 0 1
  have heq : axialCurv δ k lam = fun τ ↦
      unilateralLeft δ k lam τ + unilateralRight δ k lam (1 - τ) :=
    funext fun τ ↦ axialCurv_def δ k lam τ
  have hswap : ∫ τ in (0 : ℝ)..1, unilateralRight δ k lam (1 - τ) =
      ∫ τ in (0 : ℝ)..1, unilateralRight δ k lam τ := by
    rw [intervalIntegral.integral_comp_sub_left (unilateralRight δ k lam) 1]
    norm_num
  rw [heq, intervalIntegral.integral_add hiL hiR, hswap,
    integral_unilateralLeft_Icc hδ0 hδ20 k lam, integral_unilateralRight_Icc hδ0 hδ20 k lam,
    surplusHeight_def]
  field_simp [hδ0.ne']
  ring

/-- Affine decomposition of `axialCurv` in `lam`:
`a''_λ(τ) = λ a''_1(τ) + (1 - λ) a''_0(τ)`. -/
theorem axialCurv_affine (δ : ℝ) (k : ℕ) (lam τ : ℝ) :
    axialCurv δ k lam τ = lam * axialCurv δ k 1 τ + (1 - lam) * axialCurv δ k 0 τ := by
  simp only [axialCurv_def, unilateralLeft_def, unilateralRight_def]
  ring

/-- Affine decomposition of the normalized center of mass:
`r_k(λ) = λ r_k(1) + (1 - λ) r_k(0)`. -/
theorem centerOfMass_affine (δ : ℝ) (k : ℕ) (lam : ℝ) :
    centerOfMass δ k lam = lam * centerOfMass δ k 1 + (1 - lam) * centerOfMass δ k 0 := by
  have h0 : IntervalIntegrable (fun τ ↦ τ * axialCurv δ k 0 τ) volume 0 1 :=
    (continuous_id.mul (contDiff_axialCurv δ k 0 (n := 0)).continuous).intervalIntegrable 0 1
  have h1 : IntervalIntegrable (fun τ ↦ τ * axialCurv δ k 1 τ) volume 0 1 :=
    (continuous_id.mul (contDiff_axialCurv δ k 1 (n := 0)).continuous).intervalIntegrable 0 1
  have heq : (fun τ ↦ τ * axialCurv δ k lam τ) =
      fun τ ↦ lam * (τ * axialCurv δ k 1 τ) + (1 - lam) * (τ * axialCurv δ k 0 τ) := by
    funext τ; rw [axialCurv_affine]; ring
  rw [centerOfMass_def, centerOfMass_def, centerOfMass_def, heq,
    intervalIntegral.integral_add (h1.const_mul lam) (h0.const_mul (1 - lam)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Upper endpoint estimate `r_k(1) < 6δ` (`\label{lem:admissible}(ii)`). -/
theorem centerOfMass_one_lt {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ) :
    centerOfMass δ k 1 < 6 * δ := by
  have hpos : 0 < vertexCurv (k + 1) := vertexCurv_pos k
  have hnn : ∀ τ, 0 ≤ axialCurv δ k 1 τ := fun τ ↦
    axialCurv_nonneg hδ0 hδ20 k ⟨zero_le_one, le_rfl⟩ τ
  have hi_tot : ∀ a b, IntervalIntegrable (axialCurv δ k 1) volume a b := fun a b ↦
    (contDiff_axialCurv δ k 1 (n := 0)).continuous.intervalIntegrable a b
  have hi_tau : ∀ a b, IntervalIntegrable (fun τ ↦ τ * axialCurv δ k 1 τ) volume a b :=
    fun a b ↦ (continuous_id.mul
      (contDiff_axialCurv δ k 1 (n := 0)).continuous).intervalIntegrable a b
  have hsplit : ∫ τ in (0 : ℝ)..1, τ * axialCurv δ k 1 τ =
      (∫ τ in (0 : ℝ)..(3 * δ), τ * axialCurv δ k 1 τ) +
        (∫ τ in (3 * δ)..(1 - 3 * δ), τ * axialCurv δ k 1 τ) +
        (∫ τ in (1 - 3 * δ)..1, τ * axialCurv δ k 1 τ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi_tau 0 (3 * δ)) (hi_tau (3 * δ) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hi_tau (3 * δ) (1 - 3 * δ))
        (hi_tau (1 - 3 * δ) 1),
      add_assoc]
  have hmid0 : ∫ τ in (3 * δ)..(1 - 3 * δ), τ * axialCurv δ k 1 τ = 0 := by
    have hc : EqOn (fun τ ↦ τ * axialCurv δ k 1 τ) (fun _ ↦ (0 : ℝ))
        [[3 * δ, 1 - 3 * δ]] := by
      intro τ hτ
      rw [uIcc_of_le (by linarith)] at hτ
      dsimp only
      rw [axialCurv_eq_zero_of_mem_Icc hδ0 k 1 hτ, mul_zero]
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
  have hleft_le : ∫ τ in (0 : ℝ)..(3 * δ), τ * axialCurv δ k 1 τ ≤
      3 * δ * vertexCurv (k + 1) := by
    have hpt : ∫ τ in (0 : ℝ)..(3 * δ), τ * axialCurv δ k 1 τ ≤
        ∫ τ in (0 : ℝ)..(3 * δ), (3 * δ) * axialCurv δ k 1 τ := by
      refine intervalIntegral.integral_mono_on (by linarith) (hi_tau 0 (3 * δ))
        ((hi_tot 0 (3 * δ)).const_mul (3 * δ)) fun τ hτ ↦
        mul_le_mul_of_nonneg_right hτ.2 (hnn τ)
    have htot_le : ∫ τ in (0 : ℝ)..(3 * δ), axialCurv δ k 1 τ ≤
        ∫ τ in (0 : ℝ)..1, axialCurv δ k 1 τ := by
      have htail : 0 ≤ ∫ τ in (3 * δ)..1, axialCurv δ k 1 τ :=
        intervalIntegral.integral_nonneg (by linarith) fun τ _ ↦ hnn τ
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hi_tot 0 (3 * δ))
        (hi_tot (3 * δ) 1)
      linarith
    rw [intervalIntegral.integral_const_mul] at hpt
    rw [integral_axialCurv_Icc hδ0 hδ20 k 1] at htot_le
    exact hpt.trans (mul_le_mul_of_nonneg_left htot_le (by linarith))
  have hright_eq : ∫ τ in (1 - 3 * δ)..1, axialCurv δ k 1 τ =
      (3 / 2 : ℝ) * vertexCurv (k + 1) * δ := by
    have hc : EqOn (axialCurv δ k 1) (fun τ ↦ unilateralRight δ k 1 (1 - τ))
        [[1 - 3 * δ, 1]] := by
      intro τ hτ
      rw [uIcc_of_le (by linarith)] at hτ
      rw [axialCurv_def, unilateralLeft_eq_zero_of_ge hδ0 k 1 (by linarith [hτ.1]), zero_add]
    have hcomp : ∫ τ in (1 - 3 * δ)..1, unilateralRight δ k 1 (1 - τ) =
        ∫ u in (0 : ℝ)..(3 * δ), unilateralRight δ k 1 u := by
      rw [intervalIntegral.integral_comp_sub_left (unilateralRight δ k 1) 1]
      ring_nf
    have hc0 : EqOn (unilateralRight δ k 1)
        (fun u ↦ vertexCurv (k + 1) * (1 - smoothStep δ (2 * δ) u)) [[0, 3 * δ]] := by
      intro u _
      rw [unilateralRight_def, sub_self, zero_mul, zero_mul, add_zero]
    have h2 : ∫ u in (2 * δ)..(3 * δ), vertexCurv (k + 1) * (1 - smoothStep δ (2 * δ) u) = 0 := by
      have hc2 : EqOn (fun u ↦ vertexCurv (k + 1) * (1 - smoothStep δ (2 * δ) u))
          (fun _ ↦ (0 : ℝ)) [[2 * δ, 3 * δ]] := by
        intro u hu
        rw [uIcc_of_le (by linarith)] at hu
        dsimp only
        rw [smoothStep_eq_one_of_ge (by linarith) hu.1, sub_self, mul_zero]
      rw [intervalIntegral.integral_congr hc2, intervalIntegral.integral_zero]
    have hi_cap : ∀ a b,
        IntervalIntegrable (fun u ↦ vertexCurv (k + 1) * (1 - smoothStep δ (2 * δ) u))
          volume a b := fun a b ↦
      (continuous_const.mul (continuous_const.sub
        (contDiff_smoothStep δ (2 * δ) (n := 0)).continuous)).intervalIntegrable a b
    rw [intervalIntegral.integral_congr hc, hcomp, intervalIntegral.integral_congr hc0,
      ← intervalIntegral.integral_add_adjacent_intervals (hi_cap 0 (2 * δ))
        (hi_cap (2 * δ) (3 * δ)),
      h2, add_zero, intervalIntegral.integral_const_mul,
      integral_one_sub_smoothStep hδ0.le (by linarith)]
    ring
  have hright_le : ∫ τ in (1 - 3 * δ)..1, τ * axialCurv δ k 1 τ ≤
      (3 / 2 : ℝ) * vertexCurv (k + 1) * δ := by
    have hpt : ∫ τ in (1 - 3 * δ)..1, τ * axialCurv δ k 1 τ ≤
        ∫ τ in (1 - 3 * δ)..1, 1 * axialCurv δ k 1 τ := by
      refine intervalIntegral.integral_mono_on (by linarith) (hi_tau (1 - 3 * δ) 1)
        ((hi_tot (1 - 3 * δ) 1).const_mul 1) fun τ hτ ↦
        mul_le_mul_of_nonneg_right hτ.2 (hnn τ)
    simpa [hright_eq] using hpt
  have hnum : ∫ τ in (0 : ℝ)..1, τ * axialCurv δ k 1 τ < 6 * δ * vertexCurv (k + 1) := by
    have hle : ∫ τ in (0 : ℝ)..1, τ * axialCurv δ k 1 τ ≤
        (9 / 2 : ℝ) * δ * vertexCurv (k + 1) := by
      linarith
    linarith [mul_pos hδ0 hpos]
  rw [centerOfMass_def, one_div, inv_mul_lt_iff₀ hpos]
  linarith

/-- Lower endpoint estimate `1 - 6δ < r_k(0)` (`\label{lem:admissible}(ii)`). -/
theorem centerOfMass_zero_gt {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ) :
    1 - 6 * δ < centerOfMass δ k 0 := by
  have hpos : 0 < vertexCurv (k + 1) := vertexCurv_pos k
  have hnn : ∀ τ, 0 ≤ axialCurv δ k 0 τ := fun τ ↦
    axialCurv_nonneg hδ0 hδ20 k ⟨le_rfl, zero_le_one⟩ τ
  have hi_tot : ∀ a b, IntervalIntegrable (axialCurv δ k 0) volume a b := fun a b ↦
    (contDiff_axialCurv δ k 0 (n := 0)).continuous.intervalIntegrable a b
  have hi_one : ∀ a b, IntervalIntegrable (fun τ ↦ (1 - τ) * axialCurv δ k 0 τ) volume a b :=
    fun a b ↦ ((continuous_const.sub continuous_id).mul
      (contDiff_axialCurv δ k 0 (n := 0)).continuous).intervalIntegrable a b
  have hi_tau : IntervalIntegrable (fun τ ↦ τ * axialCurv δ k 0 τ) volume 0 1 :=
    (continuous_id.mul (contDiff_axialCurv δ k 0 (n := 0)).continuous).intervalIntegrable 0 1
  have hcompl : ∫ τ in (0 : ℝ)..1, (1 - τ) * axialCurv δ k 0 τ =
      vertexCurv (k + 1) - ∫ τ in (0 : ℝ)..1, τ * axialCurv δ k 0 τ := by
    have heq : (fun τ ↦ (1 - τ) * axialCurv δ k 0 τ) =
        fun τ ↦ axialCurv δ k 0 τ - τ * axialCurv δ k 0 τ := funext fun τ ↦ by ring
    rw [heq, intervalIntegral.integral_sub (hi_tot 0 1) hi_tau,
      integral_axialCurv_Icc hδ0 hδ20 k 0]
  have hsplit : ∫ τ in (0 : ℝ)..1, (1 - τ) * axialCurv δ k 0 τ =
      (∫ τ in (0 : ℝ)..(3 * δ), (1 - τ) * axialCurv δ k 0 τ) +
        (∫ τ in (3 * δ)..(1 - 3 * δ), (1 - τ) * axialCurv δ k 0 τ) +
        (∫ τ in (1 - 3 * δ)..1, (1 - τ) * axialCurv δ k 0 τ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi_one 0 (3 * δ)) (hi_one (3 * δ) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hi_one (3 * δ) (1 - 3 * δ))
        (hi_one (1 - 3 * δ) 1),
      add_assoc]
  have hmid0 : ∫ τ in (3 * δ)..(1 - 3 * δ), (1 - τ) * axialCurv δ k 0 τ = 0 := by
    have hc : EqOn (fun τ ↦ (1 - τ) * axialCurv δ k 0 τ) (fun _ ↦ (0 : ℝ))
        [[3 * δ, 1 - 3 * δ]] := by
      intro τ hτ
      rw [uIcc_of_le (by linarith)] at hτ
      dsimp only
      rw [axialCurv_eq_zero_of_mem_Icc hδ0 k 0 hτ, mul_zero]
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
  have hleft_eq : ∫ τ in (0 : ℝ)..(3 * δ), axialCurv δ k 0 τ =
      (3 / 2 : ℝ) * vertexCurv k * δ := by
    have hc : EqOn (axialCurv δ k 0) (fun τ ↦ unilateralLeft δ k 0 τ) [[0, 3 * δ]] := by
      intro τ hτ
      rw [uIcc_of_le (by linarith)] at hτ
      rw [axialCurv_def, unilateralRight_eq_zero_of_ge hδ0 k 0 (by linarith [hτ.2]), add_zero]
    have hc0 : EqOn (unilateralLeft δ k 0)
        (fun τ ↦ vertexCurv k * (1 - smoothStep δ (2 * δ) τ)) [[0, 3 * δ]] := by
      intro τ _
      rw [unilateralLeft_def, zero_mul, zero_mul, add_zero]
    have h2 : ∫ τ in (2 * δ)..(3 * δ), vertexCurv k * (1 - smoothStep δ (2 * δ) τ) = 0 := by
      have hc2 : EqOn (fun τ ↦ vertexCurv k * (1 - smoothStep δ (2 * δ) τ))
          (fun _ ↦ (0 : ℝ)) [[2 * δ, 3 * δ]] := by
        intro τ hu
        rw [uIcc_of_le (by linarith)] at hu
        dsimp only
        rw [smoothStep_eq_one_of_ge (by linarith) hu.1, sub_self, mul_zero]
      rw [intervalIntegral.integral_congr hc2, intervalIntegral.integral_zero]
    have hi_cap : ∀ a b,
        IntervalIntegrable (fun τ ↦ vertexCurv k * (1 - smoothStep δ (2 * δ) τ)) volume a b :=
      fun a b ↦ (continuous_const.mul (continuous_const.sub
        (contDiff_smoothStep δ (2 * δ) (n := 0)).continuous)).intervalIntegrable a b
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_congr hc0,
      ← intervalIntegral.integral_add_adjacent_intervals (hi_cap 0 (2 * δ))
        (hi_cap (2 * δ) (3 * δ)),
      h2, add_zero, intervalIntegral.integral_const_mul,
      integral_one_sub_smoothStep hδ0.le (by linarith)]
    ring
  have hleft_lt : ∫ τ in (0 : ℝ)..(3 * δ), (1 - τ) * axialCurv δ k 0 τ <
      3 * vertexCurv (k + 1) * δ := by
    have hpt : ∫ τ in (0 : ℝ)..(3 * δ), (1 - τ) * axialCurv δ k 0 τ ≤
        ∫ τ in (0 : ℝ)..(3 * δ), 1 * axialCurv δ k 0 τ := by
      refine intervalIntegral.integral_mono_on (by linarith) (hi_one 0 (3 * δ))
        ((hi_tot 0 (3 * δ)).const_mul 1) fun τ hτ ↦
        mul_le_mul_of_nonneg_right (by linarith [hτ.1]) (hnn τ)
    have hlt_cap : (3 / 2 : ℝ) * vertexCurv k * δ < 3 * vertexCurv (k + 1) * δ := by
      have hk := vertexCurv_lt_two_mul_succ k
      nlinarith
    simp only [one_mul, hleft_eq] at hpt
    exact hpt.trans_lt hlt_cap
  have hright_le : ∫ τ in (1 - 3 * δ)..1, (1 - τ) * axialCurv δ k 0 τ ≤
      3 * δ * vertexCurv (k + 1) := by
    have hpt : ∫ τ in (1 - 3 * δ)..1, (1 - τ) * axialCurv δ k 0 τ ≤
        ∫ τ in (1 - 3 * δ)..1, (3 * δ) * axialCurv δ k 0 τ := by
      refine intervalIntegral.integral_mono_on (by linarith) (hi_one (1 - 3 * δ) 1)
        ((hi_tot (1 - 3 * δ) 1).const_mul (3 * δ)) fun τ hτ ↦
        mul_le_mul_of_nonneg_right (by linarith [hτ.1]) (hnn τ)
    have htot_le : ∫ τ in (1 - 3 * δ)..1, axialCurv δ k 0 τ ≤
        ∫ τ in (0 : ℝ)..1, axialCurv δ k 0 τ := by
      have hhead : 0 ≤ ∫ τ in (0 : ℝ)..(1 - 3 * δ), axialCurv δ k 0 τ :=
        intervalIntegral.integral_nonneg (by linarith) fun τ _ ↦ hnn τ
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hi_tot 0 (1 - 3 * δ))
        (hi_tot (1 - 3 * δ) 1)
      linarith
    rw [intervalIntegral.integral_const_mul] at hpt
    rw [integral_axialCurv_Icc hδ0 hδ20 k 0] at htot_le
    exact hpt.trans (mul_le_mul_of_nonneg_left htot_le (by linarith))
  have hcompl_lt : ∫ τ in (0 : ℝ)..1, (1 - τ) * axialCurv δ k 0 τ < 6 * δ * vertexCurv (k + 1) := by
    linarith
  rw [centerOfMass_def, one_div, lt_inv_mul_iff₀ hpos]
  linarith

/-- Strict decrease of `centerOfMass δ k` on `ℝ` (and hence `[0, 1]`) for `0 < δ ≤ 1 / 20`. -/
theorem centerOfMass_strictAnti {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ) :
    StrictAnti (centerOfMass δ k) := by
  have hr1 := centerOfMass_one_lt hδ0 hδ20 k
  have hr0 := centerOfMass_zero_gt hδ0 hδ20 k
  have hgap : centerOfMass δ k 1 < centerOfMass δ k 0 := by linarith
  intro a b hab
  rw [centerOfMass_affine δ k a, centerOfMass_affine δ k b]
  nlinarith

/-! ### 4. Axial Profile, Armijo Ratio, and Collar Agreement -/

/-- Terminal slope `axialVel δ k lam 1 = 0` for `0 < δ ≤ 1 / 20`. -/
theorem axialVel_one {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ) (lam : ℝ) :
    axialVel δ k lam 1 = 0 := by
  rw [axialVel_def, integral_axialCurv_Icc hδ0 hδ20 k lam, dirDeriv_eq_neg_zoutendijkCos,
    ← vertexCurv_succ, neg_add_cancel]

/-- Strict negativity `axialVel δ k lam τ < 0` on `(-∞, 1)` for `0 < δ ≤ 1 / 20`,
`λ ∈ [0, 1]`. -/
theorem axialVel_neg_of_lt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) (k : ℕ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) {τ : ℝ} (hτ : τ < 1) :
    axialVel δ k lam τ < 0 := by
  by_cases hτ0 : τ ≤ 0
  · have hc : EqOn (axialCurv δ k lam) (fun _ ↦ vertexCurv k) [[0, τ]] := by
      intro u hu
      rw [uIcc_of_ge hτ0] at hu
      exact axialCurv_eq_left_of_le hδ0 hδ20 k lam (hu.2.trans hδ0.le)
    rw [axialVel_def, intervalIntegral.integral_congr hc, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, dirDeriv_eq_neg_zoutendijkCos, ← vertexCurv_succ]
    have hnonpos : τ * vertexCurv k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hτ0 (vertexCurv_nonneg k)
    linarith [vertexCurv_pos k]
  · have hτ0' : 0 < τ := not_le.mp hτ0
    let τStar : ℝ := max τ (1 - δ)
    have hτStar_lt : τStar < 1 := max_lt hτ (by linarith)
    have hτ_le : τ ≤ τStar := le_max_left _ _
    have hcol_le : 1 - δ ≤ τStar := le_max_right _ _
    have hi : ∀ a b, IntervalIntegrable (axialCurv δ k lam) volume a b := fun a b ↦
      (contDiff_axialCurv δ k lam (n := 0)).continuous.intervalIntegrable a b
    have hsplit : ∫ u in (0 : ℝ)..1, axialCurv δ k lam u =
        (∫ u in (0 : ℝ)..τ, axialCurv δ k lam u) +
          (∫ u in τ..τStar, axialCurv δ k lam u) +
          (∫ u in τStar..1, axialCurv δ k lam u) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 τ) (hi τ 1),
        ← intervalIntegral.integral_add_adjacent_intervals (hi τ τStar) (hi τStar 1),
        add_assoc]
    have hmid_nn : 0 ≤ ∫ u in τ..τStar, axialCurv δ k lam u :=
      intervalIntegral.integral_nonneg hτ_le fun u _ ↦ axialCurv_nonneg hδ0 hδ20 k hlam u
    have htail_pos : 0 < ∫ u in τStar..1, axialCurv δ k lam u := by
      have hc : EqOn (axialCurv δ k lam) (fun _ ↦ vertexCurv (k + 1)) [[τStar, 1]] := by
        intro u hu
        rw [uIcc_of_le hτStar_lt.le] at hu
        exact axialCurv_eq_right_of_ge hδ0 hδ20 k lam (hcol_le.trans hu.1)
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, smul_eq_mul]
      exact mul_pos (sub_pos.mpr hτStar_lt) (vertexCurv_pos k)
    rw [integral_axialCurv_Icc hδ0 hδ20 k lam] at hsplit
    rw [axialVel_def, dirDeriv_eq_neg_zoutendijkCos, ← vertexCurv_succ]
    linarith

/-- Strict decrease of `axialProfile δ lam k` on `Set.Iic 1` (covering `[0, 1]` and `[-δ, 1]`). -/
theorem strictAntiOn_axialProfile {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) {k : ℕ} (hlam : lam k ∈ Set.Icc (0 : ℝ) 1) :
    StrictAntiOn (axialProfile δ lam k) (Set.Iic 1) :=
  strictAntiOn_of_deriv_neg (convex_Iic (1 : ℝ))
    (ContDiff.continuous (contDiff_axialProfile δ lam k (n := 0))).continuousOn
    fun τ hτ ↦ by
      rw [interior_Iic, mem_Iio] at hτ
      rw [(hasDerivAt_axialProfile δ lam k τ).deriv]
      exact axialVel_neg_of_lt_one hδ0 hδ20 k hlam hτ

/-- Strict vertex descent `f_{k+1} < f_k` for `0 < δ ≤ 1 / 20` and `lam k ∈ [0, 1]`. -/
theorem vertexVal_succ_lt {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) {k : ℕ} (hlam : lam k ∈ Set.Icc (0 : ℝ) 1) :
    vertexVal δ lam (k + 1) < vertexVal δ lam k := by
  have hanti := strictAntiOn_axialProfile hδ0 hδ20 lam hlam
  simpa using hanti (show (0 : ℝ) ∈ Set.Iic 1 by norm_num) (show (1 : ℝ) ∈ Set.Iic 1 by norm_num)
    zero_lt_one

/-- Left-collar quadratic form of `axialProfile` for all `τ ≤ δ`
(including `τ < 0` on segment `0`). -/
theorem axialProfile_eq_left_collar {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (k : ℕ) {τ : ℝ} (hτ : τ ≤ δ) :
    axialProfile δ lam k τ =
      vertexVal δ lam k + dirDeriv k * τ + (vertexCurv k / 2) * τ ^ 2 := by
  have hvel : EqOn (axialVel δ k (lam k)) (fun u ↦ dirDeriv k + vertexCurv k * u) [[0, τ]] := by
    intro u hu
    have hu_le : u ≤ δ := by
      rcases le_total 0 τ with h0 | h0
      · rw [uIcc_of_le h0] at hu; exact hu.2.trans hτ
      · rw [uIcc_of_ge h0] at hu; exact hu.2.trans hδ0.le
    have hc : EqOn (axialCurv δ k (lam k)) (fun _ ↦ vertexCurv k) [[0, u]] := by
      intro v hv
      have hv_le : v ≤ δ := by
        rcases le_total 0 u with hu0 | hu0
        · rw [uIcc_of_le hu0] at hv; exact hv.2.trans hu_le
        · rw [uIcc_of_ge hu0] at hv; exact hv.2.trans hδ0.le
      exact axialCurv_eq_left_of_le hδ0 hδ20 k (lam k) hv_le
    rw [axialVel_def, intervalIntegral.integral_congr hc, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_comm u (vertexCurv k)]
  have hlin : ∫ u in (0 : ℝ)..τ, (dirDeriv k + vertexCurv k * u) =
      dirDeriv k * τ + (vertexCurv k / 2) * τ ^ 2 := by
    have hderiv : ∀ u ∈ [[0, τ]],
        HasDerivAt (fun t : ℝ ↦ dirDeriv k * t + (vertexCurv k / 2) * t ^ 2)
          (dirDeriv k + vertexCurv k * u) u := fun u _ ↦ by
      convert ((hasDerivAt_id' u).const_mul (dirDeriv k)).fun_add
        ((hasDerivAt_pow 2 u).const_mul (vertexCurv k / 2)) using 1
      norm_num; ring
    have hint : IntervalIntegrable (fun u ↦ dirDeriv k + vertexCurv k * u) volume 0 τ :=
      (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 τ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa using hftc
  rw [axialProfile_def, axialRelProfile_def, intervalIntegral.integral_congr hvel, hlin]
  ring

/-- Right-collar quadratic form of `axialProfile` for all `1 - δ ≤ τ`. -/
theorem axialProfile_eq_right_collar {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (k : ℕ) {τ : ℝ} (hτ : 1 - δ ≤ τ) :
    axialProfile δ lam k τ =
      vertexVal δ lam (k + 1) + (vertexCurv (k + 1) / 2) * (τ - 1) ^ 2 := by
  have hi_vel : ∀ a b, IntervalIntegrable (axialVel δ k (lam k)) volume a b := fun a b ↦
    (contDiff_axialVel δ k (lam k) (n := 0)).continuous.intervalIntegrable a b
  have hvel : EqOn (axialVel δ k (lam k)) (fun u ↦ vertexCurv (k + 1) * (u - 1)) [[1, τ]] := by
    intro u hu
    have hu_ge : 1 - δ ≤ u := by
      rcases le_total 1 τ with h1 | h1
      · rw [uIcc_of_le h1] at hu; exact (by linarith : 1 - δ ≤ 1).trans hu.1
      · rw [uIcc_of_ge h1] at hu; exact hτ.trans hu.1
    have hi_curv : ∀ a b, IntervalIntegrable (axialCurv δ k (lam k)) volume a b := fun a b ↦
      (contDiff_axialCurv δ k (lam k) (n := 0)).continuous.intervalIntegrable a b
    have hc : EqOn (axialCurv δ k (lam k)) (fun _ ↦ vertexCurv (k + 1)) [[1, u]] := by
      intro v hv
      have hv_ge : 1 - δ ≤ v := by
        rcases le_total 1 u with hu1 | hu1
        · rw [uIcc_of_le hu1] at hv; exact (by linarith : 1 - δ ≤ 1).trans hv.1
        · rw [uIcc_of_ge hu1] at hv; exact hu_ge.trans hv.1
      exact axialCurv_eq_right_of_ge hδ0 hδ20 k (lam k) hv_ge
    have hsplit : (∫ v in (0 : ℝ)..u, axialCurv δ k (lam k) v) =
        (∫ v in (0 : ℝ)..1, axialCurv δ k (lam k) v) +
          ∫ v in (1 : ℝ)..u, axialCurv δ k (lam k) v :=
      (intervalIntegral.integral_add_adjacent_intervals (hi_curv 0 1) (hi_curv 1 u)).symm
    rw [axialVel_def, hsplit, ← add_assoc, ← axialVel_def, axialVel_one hδ0 hδ20 k (lam k),
      zero_add, intervalIntegral.integral_congr hc, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm]
  have hquad : ∫ u in (1 : ℝ)..τ, vertexCurv (k + 1) * (u - 1) =
      (vertexCurv (k + 1) / 2) * (τ - 1) ^ 2 := by
    have hderiv : ∀ u ∈ [[1, τ]],
        HasDerivAt (fun t : ℝ ↦ (vertexCurv (k + 1) / 2) * (t - 1) ^ 2)
          (vertexCurv (k + 1) * (u - 1)) u := fun u _ ↦ by
      have hs := ((hasDerivAt_id' u).sub_const (1 : ℝ)).pow 2
      convert hs.const_mul (vertexCurv (k + 1) / 2) using 1
      norm_num; ring
    have hint : IntervalIntegrable (fun u ↦ vertexCurv (k + 1) * (u - 1)) volume 1 τ :=
      (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable 1 τ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa using hftc
  rw [axialProfile_def, axialRelProfile_def,
    ← intervalIntegral.integral_add_adjacent_intervals (hi_vel 0 1) (hi_vel 1 τ),
    intervalIntegral.integral_congr hvel, hquad, ← axialRelProfile_def, ← add_assoc,
    ← vertexVal_succ]

/-- Net descent moment formula (`\label{lem:profile}(iii)`):
`f_k - f_{k+1} = ∫_0^1 τ a''(τ) dτ`. -/
theorem vertexVal_sub_succ_eq_integral {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (k : ℕ) :
    vertexVal δ lam k - vertexVal δ lam (k + 1) =
      ∫ τ in (0 : ℝ)..1, τ * axialCurv δ k (lam k) τ := by
  have hderiv : ∀ τ ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun t : ℝ ↦ t * axialVel δ k (lam k) t - axialProfile δ lam k t)
        (τ * axialCurv δ k (lam k) τ) τ := fun τ _ ↦ by
    have h1 := (hasDerivAt_id' τ).fun_mul (hasDerivAt_axialVel δ k (lam k) τ)
    have h2 := hasDerivAt_axialProfile δ lam k τ
    convert h1.fun_sub h2 using 1
    ring
  have hint : IntervalIntegrable (fun τ ↦ τ * axialCurv δ k (lam k) τ) volume 0 1 :=
    (continuous_id.mul (contDiff_axialCurv δ k (lam k) (n := 0)).continuous).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc, one_mul, axialVel_one hδ0 hδ20 k (lam k), zero_sub, zero_mul, zero_sub,
    axialProfile_one, axialProfile_zero]
  ring

/-- Armijo decrease ratio:
`(f_{k+1} - f_k) / η_k = centerOfMass δ k (lam k)`. -/
theorem armijoRatio_eq_centerOfMass {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (k : ℕ) :
    (vertexVal δ lam (k + 1) - vertexVal δ lam k) / dirDeriv k =
      centerOfMass δ k (lam k) := by
  rw [dirDeriv_eq_neg_zoutendijkCos, ← vertexCurv_succ, centerOfMass_def]
  have hsub := vertexVal_sub_succ_eq_integral hδ0 hδ20 lam k
  rw [← hsub]
  ring

/-- Left collar agreement: on `{τ_k(x) ≤ δ}`, `stripExt` agrees
identically with `vertexQuad δ lam k x`. -/
theorem stripExt_eq_vertexQuad_left {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (hτ : fermiTau k x ≤ δ) :
    stripExt δ lam k x = vertexQuad δ lam k x := by
  have ha := axialProfile_eq_left_collar hδ0 hδ20 lam k hτ
  have ha2 := axialCurv_eq_left_of_le hδ0 hδ20 k (lam k) hτ
  have hb : transTilt k δ (fermiTau k x) = inner ℝ (orbitGrad k) (normalDir k) := by
    rw [transTilt_def, smoothStep_eq_zero_of_le (by linarith) hτ, mul_zero, add_zero]
  have hinner : inner ℝ (orbitGrad k) (x - orbitPt k) =
      fermiTau k x * dirDeriv k + fermiN k x * inner ℝ (orbitGrad k) (normalDir k) := by
    have hx : x - orbitPt k = fermiTau k x • stepDir k + fermiN k x • normalDir k := by
      conv_lhs => lhs; rw [← fromFermi_fermiTau_fermiN k x]
      rw [fromFermi_def, add_assoc, add_sub_cancel_left]
    rw [hx, inner_add_right, inner_smul_right, inner_smul_right, dirDeriv_def]
  rw [stripExt_def, stripTemplate_def, ha, ha2, hb, vertexQuad_def, hinner,
    norm_sq_sub_orbitPt_eq]
  ring

/-- Right collar agreement: on `{1 - δ ≤ τ_k(x)}`, `stripExt` agrees
identically with `vertexQuad δ lam (k + 1) x`. -/
theorem stripExt_eq_vertexQuad_right {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (hτ : 1 - δ ≤ fermiTau k x) :
    stripExt δ lam k x = vertexQuad δ lam (k + 1) x := by
  have ha := axialProfile_eq_right_collar hδ0 hδ20 lam k hτ
  have ha2 := axialCurv_eq_right_of_ge hδ0 hδ20 k (lam k) hτ
  have hb : transTilt k δ (fermiTau k x) = inner ℝ (orbitGrad (k + 1)) (normalDir k) := by
    rw [transTilt_def, smoothStep_eq_one_of_ge (by linarith) hτ, mul_one]
    ring
  have hinner : inner ℝ (orbitGrad (k + 1)) (x - orbitPt (k + 1)) =
      fermiN k x * inner ℝ (orbitGrad (k + 1)) (normalDir k) := by
    have hx : x - orbitPt (k + 1) =
        (fermiTau k x - 1) • stepDir k + fermiN k x • normalDir k := by
      rw [orbitPt_succ]
      conv_lhs => lhs; rw [← fromFermi_fermiTau_fermiN k x]
      rw [fromFermi_def, sub_smul, one_smul]; abel
    rw [hx, inner_add_right, inner_smul_right, inner_smul_right,
      inner_orbitGrad_succ_stepDir, mul_zero, zero_add]
  rw [stripExt_def, stripTemplate_def, ha, ha2, hb, vertexQuad_def, hinner,
    norm_sq_sub_orbitPt_succ_eq]
  ring

/-- Explicit linear formula `F̃_0(x) = Q_0(x) = -τ_0(x)` on `{τ_0(x) ≤ δ}`. -/
theorem stripExt_zero_eq_neg_fermiTau {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hτ : fermiTau 0 x ≤ δ) :
    stripExt δ lam 0 x = -fermiTau 0 x := by
  rw [stripExt_eq_vertexQuad_left hδ0 hδ20 lam 0 hτ, vertexQuad_def, vertexVal_zero,
    vertexCurv_zero, zero_div, zero_mul, add_zero, zero_add, orbitPt_zero, sub_zero,
    orbitGrad_zero_eq_neg_stepDir, inner_neg_left, real_inner_comm]
  simp only [fermiTau_def, orbitPt_zero, sub_zero]

/-! ### 5. Exterior Limit Value -/

/-- Strict monotonicity `vertexVal δ lam (j + 1) < vertexVal δ lam j` for all `j`, and hence
`StrictAnti (vertexVal δ lam)`. -/
theorem vertexVal_strictAnti {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) :
    StrictAnti (vertexVal δ lam) :=
  strictAnti_nat_of_succ_lt fun k ↦ vertexVal_succ_lt hδ0 hδ20 lam (hlam k)

/-- Nonnegativity of vertex values: `vertexVal δ lam k ≤ 0` for all `k`. -/
theorem vertexVal_nonpos {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    vertexVal δ lam k ≤ 0 := by
  simpa [vertexVal_zero] using (vertexVal_strictAnti hδ0 hδ20 lam hlam).antitone (Nat.zero_le k)

/-- Step-descent bound `0 < f_k - f_{k+1} ≤ cos θ_k`. -/
theorem vertexVal_sub_succ_le_zoutendijkCos {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    vertexVal δ lam k - vertexVal δ lam (k + 1) ≤ zoutendijkCos k := by
  rw [vertexVal_sub_succ_eq_integral hδ0 hδ20 lam k]
  have h1 : ∀ a b, IntervalIntegrable (fun τ ↦ τ * axialCurv δ k (lam k) τ) volume a b :=
    fun a b ↦ (continuous_id.mul
      (contDiff_axialCurv δ k (lam k) (n := 0)).continuous).intervalIntegrable a b
  have h2 : IntervalIntegrable (axialCurv δ k (lam k)) volume 0 1 :=
    (contDiff_axialCurv δ k (lam k) (n := 0)).continuous.intervalIntegrable 0 1
  have hmono : ∫ τ in (0 : ℝ)..1, τ * axialCurv δ k (lam k) τ ≤
      ∫ τ in (0 : ℝ)..1, axialCurv δ k (lam k) τ := by
    refine intervalIntegral.integral_mono_on zero_le_one (h1 0 1) h2 fun τ hτ ↦ ?_
    exact mul_le_of_le_one_left (axialCurv_nonneg hδ0 hδ20 k (hlam k) τ) hτ.2
  rwa [integral_axialCurv_Icc hδ0 hδ20 k (lam k), vertexCurv_succ] at hmono

/-- Summability of the per-step descents `∑_k (f_k - f_{k+1}) ≤ π`. -/
theorem summable_vertexVal_sub_succ {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun k ↦ vertexVal δ lam k - vertexVal δ lam (k + 1)) := by
  have hgeom : Summable (fun k : ℕ ↦ (Real.pi / 2) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le
    (fun k ↦ sub_nonneg.mpr (vertexVal_succ_lt hδ0 hδ20 lam (hlam k)).le) (fun k ↦ ?_) hgeom
  refine (vertexVal_sub_succ_le_zoutendijkCos hδ0 hδ20 lam hlam k).trans ?_
  refine (zoutendijkCos_le_pi_div k).trans ?_
  rw [pow_succ (2 : ℝ) k]
  have hhalf : Real.pi / ((2 : ℝ) ^ k * 2) = Real.pi / 2 * (1 / 2 : ℝ) ^ k := by
    rw [one_div_pow]; ring
  exact hhalf.le

/-- Quantitative lower bound `-π ≤ vertexVal δ lam k` for every `k`. -/
theorem neg_pi_le_vertexVal {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    -Real.pi ≤ vertexVal δ lam k := by
  have hsum_bd : ∀ N : ℕ, ∑ i ∈ Finset.range N, (Real.pi / 2) * (1 / 2 : ℝ) ^ i < Real.pi := by
    intro N
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
    have hval : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by ring
    rw [hval]
    nlinarith [Real.pi_pos]
  have htele : vertexVal δ lam 0 - vertexVal δ lam k =
      ∑ i ∈ Finset.range k, (vertexVal δ lam i - vertexVal δ lam (i + 1)) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring
  have hsum_le : ∑ i ∈ Finset.range k, (vertexVal δ lam i - vertexVal δ lam (i + 1)) ≤
      ∑ i ∈ Finset.range k, (Real.pi / 2) * (1 / 2 : ℝ) ^ i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine (vertexVal_sub_succ_le_zoutendijkCos hδ0 hδ20 lam hlam i).trans ?_
    refine (zoutendijkCos_le_pi_div i).trans ?_
    rw [pow_succ (2 : ℝ) i]
    have hhalf : Real.pi / ((2 : ℝ) ^ i * 2) = Real.pi / 2 * (1 / 2 : ℝ) ^ i := by
      rw [one_div_pow]; ring
    exact hhalf.le
  rw [vertexVal_zero, zero_sub] at htele
  linarith [hsum_bd k]

/-- Lower boundedness `BddBelow (Set.range (vertexVal δ lam))` with `-π ≤ f_∞`. -/
theorem bddBelow_range_vertexVal {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) :
    BddBelow (Set.range (vertexVal δ lam)) := by
  refine ⟨-Real.pi, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact neg_pi_le_vertexVal hδ0 hδ20 lam hlam k

/-- Finite lower bound `-π ≤ f_∞`. -/
theorem limitVal_ge_neg_pi {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) :
    -Real.pi ≤ limitVal δ lam := by
  rw [limitVal_def]
  exact le_ciInf (neg_pi_le_vertexVal hδ0 hδ20 lam hlam)

/-- Every vertex value dominates the infimum: `f_∞ < f_k` (strictly!) for all `k`. -/
theorem limitVal_lt_vertexVal {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    limitVal δ lam < vertexVal δ lam k := by
  have hlt := vertexVal_succ_lt hδ0 hδ20 lam (hlam k)
  have hle : limitVal δ lam ≤ vertexVal δ lam (k + 1) := by
    rw [limitVal_def]
    exact ciInf_le (bddBelow_range_vertexVal hδ0 hδ20 lam hlam) (k + 1)
  exact hle.trans_lt hlt

/-- Non-strict vertex lower bound `f_∞ ≤ f_k`. -/
theorem limitVal_le_vertexVal {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    limitVal δ lam ≤ vertexVal δ lam k :=
  (limitVal_lt_vertexVal hδ0 hδ20 lam hlam k).le

/-- Monotone convergence `f_k ↓ f_∞`. -/
theorem tendsto_vertexVal {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (vertexVal δ lam) atTop (𝓝 (limitVal δ lam)) := by
  rw [limitVal_def]
  exact tendsto_atTop_ciInf (vertexVal_strictAnti hδ0 hδ20 lam hlam).antitone
    (bddBelow_range_vertexVal hδ0 hδ20 lam hlam)

end

end Papers.arxiv_2609_09686
