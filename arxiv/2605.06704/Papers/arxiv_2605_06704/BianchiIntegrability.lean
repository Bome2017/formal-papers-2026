module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar A. Abuloha, Marwan Aloqeili, Ahmad Y.
   Al-Dweik, F. M. Mahomed, "Linearization Problem for Third-Order ODEs with Four- and
   Five-Dimensional Lie Symmetry Algebras under Contact Transformations", arXiv:2605.06704 (v1),
   https://arxiv.org/abs/2605.06704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06704.MaurerCartan

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bianchi Integrability Identities and Dual Coframe Decomposition on `J²`

This module derives the second-order Bianchi integrability consequences ($d^2\theta_0^i = 0$)
of the Maurer–Cartan structure equations `(2.36)` on `Jet2` (`ℝ⁴`) for smooth third-order ODEs
$u''' = f(x, u, p, q)$ with $I_3 \neq 0$ and $I_6 = I_8 = I_{10} = I_{11} = I_{12} = 0$:

1. **Alternating wedge forms and exterior Leibniz rules**: `wedge11Form`, `wedge21`,
   `contDiffAt_wedge11Form`, `extDeriv_wedge11Form_apply`, `extDeriv_smul_wedge11Form_apply`,
   and `extDeriv_smul_oneForm_apply`.
2. **Dual frame to `baseTheta1..4`**: `thetaDualVec`, `baseTheta_thetaDualVec`,
   `jet2_eq_sum_thetaDualVec`, and `fderiv_invK_thetaDualVec`.
3. **Bianchi integrability theorem (`bianchi_integrability_of_invariants`)**: applying
   $d(d\theta_0^i) = 0$ ($i = 1, 2, 3$) on `𝓝 z` implies simultaneously:
   - $d\pi_0 = 0$ (`extDeriv (basePi0 f) z = 0`), proving closedness of the connection 1-form;
   - $I_{14} = K_q = 0$ and $I_{15} = I_4 \hat{D}_x K - J_3 K_p = 0$ automatically.
4. **Closedness-to-curl bridge and Theorem 3.1/3.2 predicates**:
   `jet2Partial_commute_of_extDeriv_eq_zero`, `coframeDeriv_of_jet2Partial_eq_omegaForm`,
   `SatisfiesTheorem31InvariantsOn`, and `SatisfiesTheorem32InvariantsOn` for
   `FrobeniusCurvatures` and `InvariantPullback`.

## Main declarations

- `Papers.arxiv_2605_06704.wedge11Form`, `Papers.arxiv_2605_06704.wedge21`,
  `Papers.arxiv_2605_06704.extDeriv_wedge11Form_apply`,
  `Papers.arxiv_2605_06704.extDeriv_smul_oneForm_apply`
- `Papers.arxiv_2605_06704.thetaDualVec`,
  `Papers.arxiv_2605_06704.baseTheta_thetaDualVec`,
  `Papers.arxiv_2605_06704.jet2_eq_sum_thetaDualVec`,
  `Papers.arxiv_2605_06704.fderiv_invK_eq_theta4`
- `Papers.arxiv_2605_06704.bianchi_integrability_of_invariants`,
  `Papers.arxiv_2605_06704.jet2Partial_commute_of_extDeriv_eq_zero`,
  `Papers.arxiv_2605_06704.coframeDeriv_of_jet2Partial_eq_omegaForm`,
  `Papers.arxiv_2605_06704.SatisfiesTheorem31InvariantsOn`,
  `Papers.arxiv_2605_06704.SatisfiesTheorem32InvariantsOn`

## Source correspondence

- `arXiv:2605.06704`
  (`Equivalence_Linearizable_third-order_ODEs_Four_and_Five-dimensional_contact__V14.tex`):
  Section 2.1, equations `(2.35)`–`(2.44)`, Section 3 (`Theorem 3.1`, `Theorem 3.2`),
  Section 4 (`(4.3)`–`(4.5)`, `(4.10)`–`(4.14)`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_06704

open Filter Matrix Set Topology
open scoped ContDiff Topology

/-! ### 1. Wedge 2-forms, 3-form contractions, and exterior Leibniz rules -/

/-- Exterior wedge product `α ∧ β` of two continuous 1-forms on `Jet2` as a continuous
alternating 2-form. -/
def wedge11Form (α β : Jet2 [⋀^Fin 1]→L[ℝ] ℝ) : Jet2 [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Jet2) (F := ℝ)
      (0 : Fin 1)).symm α).smulRight β)

/-- Evaluation of `wedge11Form α β` on `![v, w]` agrees with `wedge11 α β v w`. -/
@[simp]
theorem wedge11Form_apply (α β : Jet2 [⋀^Fin 1]→L[ℝ] ℝ) (v w : Jet2) :
    wedge11Form α β ![v, w] = wedge11 α β v w := by
  rw [wedge11Form, ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair]
  simp only [ContinuousLinearMap.smulRight_apply, wedge11_def]
  change (ContinuousAlternatingMap.ofSubsingleton ℝ Jet2 ℝ (0 : Fin 1)).symm α v *
      β (fun _ ↦ w) -
    (ContinuousAlternatingMap.ofSubsingleton ℝ Jet2 ℝ (0 : Fin 1)).symm α w *
      β (fun _ ↦ v) = _
  simp [ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply]

/-- Evaluation of the 3-form wedge `Φ ∧ γ` of a 2-form `Φ` and a 1-form `γ` on `(u, v, w)`. -/
def wedge21 (Φ : Jet2 [⋀^Fin 2]→L[ℝ] ℝ) (γ : Jet2 [⋀^Fin 1]→L[ℝ] ℝ) (u v w : Jet2) : ℝ :=
  Φ ![u, v] * γ ![w] - Φ ![u, w] * γ ![v] + Φ ![v, w] * γ ![u]

/-- Unfolding formula for `wedge21`. -/
theorem wedge21_def (Φ : Jet2 [⋀^Fin 2]→L[ℝ] ℝ) (γ : Jet2 [⋀^Fin 1]→L[ℝ] ℝ)
    (u v w : Jet2) :
    wedge21 Φ γ u v w = Φ ![u, v] * γ ![w] - Φ ![u, w] * γ ![v] + Φ ![v, w] * γ ![u] := by rfl

private theorem contDiff_wedge11Form_prod {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : (Jet2 [⋀^Fin 1]→L[ℝ] ℝ) × (Jet2 [⋀^Fin 1]→L[ℝ] ℝ) ↦
      wedge11Form p.1 p.2) := by
  let L0 := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Jet2) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L1 := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ Jet2 ℝ
  let L2 := ContinuousLinearMap.smulRightL ℝ Jet2 (Jet2 [⋀^Fin 1]→L[ℝ] ℝ)
  have hL2 : ContDiff ℝ n (fun p : (Jet2 [⋀^Fin 1]→L[ℝ] ℝ) × (Jet2 [⋀^Fin 1]→L[ℝ] ℝ) ↦
      L2 (L0 p.1) p.2) :=
    ((L2.comp L0).contDiff.comp contDiff_fst).clm_apply contDiff_snd
  exact L1.contDiff.comp hL2

/-- Smoothness of `y ↦ wedge11Form (α y) (β y)` at `z` from smoothness of `α` and `β`. -/
theorem contDiffAt_wedge11Form {n : ℕ∞ω} {α β : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ} {z : Jet2}
    (hα : ContDiffAt ℝ n α z) (hβ : ContDiffAt ℝ n β z) :
    ContDiffAt ℝ n (fun y ↦ wedge11Form (α y) (β y)) z :=
  (contDiff_wedge11Form_prod (n := n)).contDiffAt.comp z (hα.prodMk hβ)

/-- Differentiability of `y ↦ wedge11Form (α y) (β y)` at `z`. -/
theorem differentiableAt_wedge11Form {α β : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ} {z : Jet2}
    (hα : DifferentiableAt ℝ α z) (hβ : DifferentiableAt ℝ β z) :
    DifferentiableAt ℝ (fun y ↦ wedge11Form (α y) (β y)) z :=
  (((contDiff_wedge11Form_prod (n := ∞)).differentiable
    (by decide)).differentiableAt).comp z (hα.prodMk hβ)

private theorem fderiv_oneForm_eval {α : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ} {z : Jet2}
    (hα : DifferentiableAt ℝ α z) (a t : Jet2) :
    fderiv ℝ (fun y ↦ α y (fun _ ↦ a)) z t = fderiv ℝ α z t (fun _ ↦ a) :=
  fderiv_continuousAlternatingMap_apply_const_apply hα (fun _ ↦ a) t

private theorem differentiableAt_oneForm_eval {α : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ} {z : Jet2}
    (hα : DifferentiableAt ℝ α z) (a : Jet2) :
    DifferentiableAt ℝ (fun y ↦ α y (fun _ ↦ a)) z :=
  hα.continuousAlternatingMap_apply_const (fun _ ↦ a)

private theorem fin1_const_eq_vec (a : Jet2) : (fun _ : Fin 1 ↦ a) = ![a] := by
  ext i; fin_cases i; rfl

private theorem removeNth_vec3_0 (u v w : Jet2) :
    (0 : Fin 3).removeNth ![u, v, w] = ![v, w] := by
  ext i; fin_cases i <;> rfl

private theorem removeNth_vec3_1 (u v w : Jet2) :
    (1 : Fin 3).removeNth ![u, v, w] = ![u, w] := by
  ext i; fin_cases i <;> rfl

private theorem removeNth_vec3_2 (u v w : Jet2) :
    (2 : Fin 3).removeNth ![u, v, w] = ![u, v] := by
  ext i; fin_cases i <;> rfl

private theorem vec3_val_0 (u v w : Jet2) : ![u, v, w] 0 = u := rfl
private theorem vec3_val_1 (u v w : Jet2) : ![u, v, w] 1 = v := rfl
private theorem vec3_val_2 (u v w : Jet2) : ![u, v, w] 2 = w := rfl

/-- Exterior derivative of a wedge product of two 1-forms:
$d(\alpha \wedge \beta) = d\alpha \wedge \beta - d\beta \wedge \alpha$. -/
theorem extDeriv_wedge11Form_apply {α β : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ} {z : Jet2}
    (hα : DifferentiableAt ℝ α z) (hβ : DifferentiableAt ℝ β z) (u v w : Jet2) :
    extDeriv (fun y ↦ wedge11Form (α y) (β y)) z ![u, v, w] =
      wedge21 (extDeriv α z) (β z) u v w - wedge21 (extDeriv β z) (α z) u v w := by
  have hW : DifferentiableAt ℝ (fun y ↦ wedge11Form (α y) (β y)) z :=
    differentiableAt_wedge11Form hα hβ
  rw [extDeriv_apply hW ![u, v, w], Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    one_smul, neg_smul, vec3_val_0, vec3_val_1, vec3_val_2,
    removeNth_vec3_0, removeNth_vec3_1, removeNth_vec3_2]
  have hpair (a b t : Jet2) :
      fderiv ℝ (fun y ↦ wedge11Form (α y) (β y) ![a, b]) z t =
        (fderiv ℝ α z t ![a] * β z ![b] + α z ![a] * fderiv ℝ β z t ![b]) -
          (fderiv ℝ α z t ![b] * β z ![a] + α z ![b] * fderiv ℝ β z t ![a]) := by
    have hfn : (fun y ↦ wedge11Form (α y) (β y) ![a, b]) =
        fun y ↦ α y (fun _ ↦ a) * β y (fun _ ↦ b) - α y (fun _ ↦ b) * β y (fun _ ↦ a) := by
      funext y; simp [wedge11_def]
    have ha1 := differentiableAt_oneForm_eval hα a
    have ha2 := differentiableAt_oneForm_eval hα b
    have hb1 := differentiableAt_oneForm_eval hβ a
    have hb2 := differentiableAt_oneForm_eval hβ b
    have hd := ((ha1.hasFDerivAt.fun_mul hb2.hasFDerivAt).fun_sub
      (ha2.hasFDerivAt.fun_mul hb1.hasFDerivAt)).fderiv
    rw [hfn, hd]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
      fderiv_oneForm_eval hα a t, fderiv_oneForm_eval hα b t,
      fderiv_oneForm_eval hβ a t, fderiv_oneForm_eval hβ b t, ← fin1_const_eq_vec]
    ring
  rw [hpair v w u, hpair u w v, hpair u v w]
  simp only [wedge21_def,
    TauCeti.extDeriv_apply_pair_of_differentiableAt hα,
    TauCeti.extDeriv_apply_pair_of_differentiableAt hβ]
  simp only [fderiv_oneForm_eval hα, fderiv_oneForm_eval hβ, ← fin1_const_eq_vec]
  ring

/-- Exterior derivative of `c • (α ∧ β)` evaluated on `(u, v, w)`:
$d(c (\alpha \wedge \beta)) = dc \wedge (\alpha \wedge \beta) + c\, d(\alpha \wedge \beta)$. -/
theorem extDeriv_smul_wedge11Form_apply {c : Jet2 → ℝ} {α β : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ}
    {z : Jet2} (hc : DifferentiableAt ℝ c z) (hα : DifferentiableAt ℝ α z)
    (hβ : DifferentiableAt ℝ β z) (u v w : Jet2) :
    extDeriv (fun y ↦ c y • wedge11Form (α y) (β y)) z ![u, v, w] =
      (fderiv ℝ c z u * wedge11 (α z) (β z) v w -
        fderiv ℝ c z v * wedge11 (α z) (β z) u w +
        fderiv ℝ c z w * wedge11 (α z) (β z) u v) +
      c z * (wedge21 (extDeriv α z) (β z) u v w - wedge21 (extDeriv β z) (α z) u v w) := by
  have hW : DifferentiableAt ℝ (fun y ↦ wedge11Form (α y) (β y)) z :=
    differentiableAt_wedge11Form hα hβ
  have heq : (fun y ↦ c y • wedge11Form (α y) (β y)) =
      c • fun y ↦ wedge11Form (α y) (β y) := rfl
  rw [heq, TauCeti.extDeriv_function_smul hc hW,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    extDeriv_wedge11Form_apply hα hβ u v w,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    one_smul, neg_smul, ContinuousLinearMap.smulRight_apply,
    vec3_val_0, vec3_val_1, vec3_val_2,
    removeNth_vec3_0, removeNth_vec3_1, removeNth_vec3_2,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, wedge11Form_apply]
  ring

/-- Exterior derivative of `c • θ` for a scalar function `c` and a 1-form `θ` evaluated on
`![v, w]`. -/
theorem extDeriv_smul_oneForm_apply {c : Jet2 → ℝ} {θ : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ} {z : Jet2}
    (hc : DifferentiableAt ℝ c z) (hθ : DifferentiableAt ℝ θ z) (v w : Jet2) :
    extDeriv (fun y ↦ c y • θ y) z ![v, w] =
      (fderiv ℝ c z v * θ z ![w] - fderiv ℝ c z w * θ z ![v]) +
        c z * extDeriv θ z ![v, w] := by
  have heq : (fun y ↦ c y • θ y) = c • θ := rfl
  rw [heq, TauCeti.extDeriv_function_smul hc hθ,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, fin1_const_eq_vec]
  ring

/-! ### 2. Dual vector fields to `baseTheta1..4` and basis decomposition -/

/-- Dual tangent vector fields on `Jet2` to `(baseTheta1, baseTheta2, baseTheta3, baseTheta4)`,
matching the first four components of the columns of `prolongedDualVecMat` at $a_1 = 1$. -/
def thetaDualVec (f : Jet2 → ℝ) (z : Jet2) (j : Fin 4) : Jet2 :=
  let c0 := (invJ3 f z * invI4 f z * invI5 f z - invI7 f z) / invJ3 f z
  let c1 := -invI4 f z
  let c3 := 1 / invJ3 f z
  let dq0 := (3 * invJ3 f z ^ 3 * invI5 f z ^ 2 +
    2 * invJ3 f z ^ 2 * invI1 f z * invI5 f z - 3 * invI2 f z * invJ3 f z) / (6 * invJ3 f z)
  let dq1 := -(3 * invJ3 f z ^ 2 * invI5 f z + invJ3 f z * invI1 f z) / 3
  match j with
  | 0 => c0 • baseDualVec f z 3 + baseDualVec f z 0 -
      (invJ3 f z * invI5 f z) • baseDualVec f z 1 + dq0 • baseDualVec f z 2
  | 1 => c1 • baseDualVec f z 3 + invJ3 f z • baseDualVec f z 1 + dq1 • baseDualVec f z 2
  | 2 => invJ3 f z ^ 2 • baseDualVec f z 2
  | 3 => c3 • baseDualVec f z 3

private theorem baseTheta_eval_lin {f : Jet2 → ℝ} {z : Jet2} (A : Fin 4 → Jet2 → ℝ)
    (c0 c1 c2 c3 : ℝ) :
    omegaForm f A z (fun _ ↦ c0 • baseDualVec f z 0 + c1 • baseDualVec f z 1 +
        c2 • baseDualVec f z 2 + c3 • baseDualVec f z 3) =
      A 0 z * c0 + A 1 z * c1 + A 2 z * c2 + A 3 z * c3 := by
  have heq : (fun _ : Fin 1 ↦ c0 • baseDualVec f z 0 + c1 • baseDualVec f z 1 +
      c2 • baseDualVec f z 2 + c3 • baseDualVec f z 3) =
      c0 • (fun _ ↦ baseDualVec f z 0) + c1 • (fun _ ↦ baseDualVec f z 1) +
      c2 • (fun _ ↦ baseDualVec f z 2) + c3 • (fun _ ↦ baseDualVec f z 3) := by
    ext i j; simp
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Jet2) (F := ℝ)
    (0 : Fin 1)).symm (omegaForm f A z)
  change L (c0 • baseDualVec f z 0 + c1 • baseDualVec f z 1 +
    c2 • baseDualVec f z 2 + c3 • baseDualVec f z 3) = _
  simp only [map_add, map_smul, smul_eq_mul]
  have hL (j : Fin 4) : L (baseDualVec f z j) = A j z := by
    change omegaForm f A z (fun _ ↦ baseDualVec f z j) = A j z
    simp [omegaForm_apply, baseCoframe_baseDualVec]
  rw [hL 0, hL 1, hL 2, hL 3]
  ring

/-- Exact duality between `(baseTheta1..4)` and `thetaDualVec f z` whenever $J_3(f, z) \neq 0$. -/
theorem baseTheta_thetaDualVec {f : Jet2 → ℝ} {z : Jet2} (hj3 : invJ3 f z ≠ 0) (j : Fin 4) :
    baseTheta1 f z ![thetaDualVec f z j] = (if j = 0 then 1 else 0) ∧
    baseTheta2 f z ![thetaDualVec f z j] = (if j = 1 then 1 else 0) ∧
    baseTheta3 f z ![thetaDualVec f z j] = (if j = 2 then 1 else 0) ∧
    baseTheta4 f z ![thetaDualVec f z j] = (if j = 3 then 1 else 0) := by
  rw [← fin1_const_eq_vec]
  fin_cases j <;> simp only [thetaDualVec, baseTheta1_def, baseTheta2_def, baseTheta3_def,
    baseTheta4_def, Fin.isValue]
  · have hv : ((invJ3 f z * invI4 f z * invI5 f z - invI7 f z) / invJ3 f z) • baseDualVec f z 3 +
        baseDualVec f z 0 - (invJ3 f z * invI5 f z) • baseDualVec f z 1 +
        ((3 * invJ3 f z ^ 3 * invI5 f z ^ 2 + 2 * invJ3 f z ^ 2 * invI1 f z * invI5 f z -
          3 * invI2 f z * invJ3 f z) / (6 * invJ3 f z)) • baseDualVec f z 2 =
        (1 : ℝ) • baseDualVec f z 0 + (-(invJ3 f z * invI5 f z)) • baseDualVec f z 1 +
        ((3 * invJ3 f z ^ 3 * invI5 f z ^ 2 + 2 * invJ3 f z ^ 2 * invI1 f z * invI5 f z -
          3 * invI2 f z * invJ3 f z) / (6 * invJ3 f z)) • baseDualVec f z 2 +
        ((invJ3 f z * invI4 f z * invI5 f z - invI7 f z) / invJ3 f z) • baseDualVec f z 3 := by
      ext k; simp; ring
    rw [hv, baseTheta_eval_lin, baseTheta_eval_lin, baseTheta_eval_lin, baseTheta_eval_lin]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.one_apply, Pi.zero_apply]
    refine ⟨by simp, by simp; field_simp; ring,
      by
        simp only [mul_one, mul_neg, one_div, zero_mul, add_zero, Fin.zero_eta, Fin.isValue]
        norm_num
        field_simp
        ring_nf
        simp only [invJ3_pow_three]
        ring,
      by simp; field_simp; ring⟩
  · have hv : (-invI4 f z) • baseDualVec f z 3 + invJ3 f z • baseDualVec f z 1 +
        (-(3 * invJ3 f z ^ 2 * invI5 f z + invJ3 f z * invI1 f z) / 3) • baseDualVec f z 2 =
        (0 : ℝ) • baseDualVec f z 0 + invJ3 f z • baseDualVec f z 1 +
        (-(3 * invJ3 f z ^ 2 * invI5 f z + invJ3 f z * invI1 f z) / 3) • baseDualVec f z 2 +
        (-invI4 f z) • baseDualVec f z 3 := by
      ext k; simp; ring
    rw [hv, baseTheta_eval_lin, baseTheta_eval_lin, baseTheta_eval_lin, baseTheta_eval_lin]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.one_apply, Pi.zero_apply]
    refine ⟨by simp, by simp; field_simp, by simp; field_simp; ring, by simp; ring⟩
  · have hv : (invJ3 f z ^ 2) • baseDualVec f z 2 =
        (0 : ℝ) • baseDualVec f z 0 + (0 : ℝ) • baseDualVec f z 1 +
        (invJ3 f z ^ 2) • baseDualVec f z 2 + (0 : ℝ) • baseDualVec f z 3 := by
      ext k; simp
    rw [hv, baseTheta_eval_lin, baseTheta_eval_lin, baseTheta_eval_lin, baseTheta_eval_lin]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.one_apply, Pi.zero_apply]
    refine ⟨by simp, by simp, by simp; field_simp, by simp⟩
  · have hv : (1 / invJ3 f z) • baseDualVec f z 3 =
        (0 : ℝ) • baseDualVec f z 0 + (0 : ℝ) • baseDualVec f z 1 +
        (0 : ℝ) • baseDualVec f z 2 + (1 / invJ3 f z) • baseDualVec f z 3 := by
      ext k; simp
    rw [hv, baseTheta_eval_lin, baseTheta_eval_lin, baseTheta_eval_lin, baseTheta_eval_lin]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.one_apply, Pi.zero_apply]
    refine ⟨by simp, by simp, by simp, by simp; field_simp⟩

/-- Decomposition of any tangent vector `v : Jet2` in the dual frame `thetaDualVec f z`. -/
theorem jet2_eq_sum_thetaDualVec {f : Jet2 → ℝ} {z : Jet2} (hj3 : invJ3 f z ≠ 0) (v : Jet2) :
    v = baseTheta1 f z ![v] • thetaDualVec f z 0 +
        baseTheta2 f z ![v] • thetaDualVec f z 1 +
        baseTheta3 f z ![v] • thetaDualVec f z 2 +
        baseTheta4 f z ![v] • thetaDualVec f z 3 := by
  have heq : (baseTheta1 f z ![v] • thetaDualVec f z 0 +
      baseTheta2 f z ![v] • thetaDualVec f z 1 +
      baseTheta3 f z ![v] • thetaDualVec f z 2 +
      baseTheta4 f z ![v] • thetaDualVec f z 3) =
      baseCoframe f 0 z ![v] • baseDualVec f z 0 +
      baseCoframe f 1 z ![v] • baseDualVec f z 1 +
      baseCoframe f 2 z ![v] • baseDualVec f z 2 +
      baseCoframe f 3 z ![v] • baseDualVec f z 3 := by
    simp only [baseTheta1_def, baseTheta2_def, baseTheta3_def, baseTheta4_def, omegaForm_apply,
      Fin.sum_univ_four, thetaDualVec, ← fin1_const_eq_vec,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Pi.one_apply, Pi.zero_apply]
    ext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [heq]
  have htv : totalDerivVec f z = ![1, pCoord z, qCoord z, f z] := rfl
  ext k
  fin_cases k <;>
    simp [← fin1_const_eq_vec, baseDualVec_zero, baseDualVec_one, baseDualVec_two,
      baseDualVec_three, htv, baseCoframe_apply_vec, pCoord_def, qCoord_def] <;>
    ring

/-- A 2-form on `Jet2` vanishes at `z` iff it vanishes on all pairs
`(thetaDualVec j, thetaDualVec k)` with `j < k`. -/
theorem alt2_eq_zero_of_thetaDualVec {f : Jet2 → ℝ} {z : Jet2} (hj3 : invJ3 f z ≠ 0)
    (Φ : Jet2 [⋀^Fin 2]→L[ℝ] ℝ)
    (h01 : Φ ![thetaDualVec f z 0, thetaDualVec f z 1] = 0)
    (h02 : Φ ![thetaDualVec f z 0, thetaDualVec f z 2] = 0)
    (h03 : Φ ![thetaDualVec f z 0, thetaDualVec f z 3] = 0)
    (h12 : Φ ![thetaDualVec f z 1, thetaDualVec f z 2] = 0)
    (h13 : Φ ![thetaDualVec f z 1, thetaDualVec f z 3] = 0)
    (h23 : Φ ![thetaDualVec f z 2, thetaDualVec f z 3] = 0) :
    Φ = 0 := by
  have hall : ∀ j k : Fin 4, Φ ![thetaDualVec f z j, thetaDualVec f z k] = 0 := by
    have hswap (a b : Fin 4) :
        Φ ![thetaDualVec f z a, thetaDualVec f z b] =
          -Φ ![thetaDualVec f z b, thetaDualVec f z a] := by
      have hs : Φ ![thetaDualVec f z b, thetaDualVec f z a] =
          -Φ ![thetaDualVec f z a, thetaDualVec f z b] := by
        simpa [show ![thetaDualVec f z a, thetaDualVec f z b] ∘ Equiv.swap (0 : Fin 2) 1 =
            ![thetaDualVec f z b, thetaDualVec f z a] by ext i; fin_cases i <;> rfl] using
          Φ.map_swap ![thetaDualVec f z a, thetaDualVec f z b] (by decide : (0 : Fin 2) ≠ 1)
      linarith
    have hdiag (a : Fin 4) : Φ ![thetaDualVec f z a, thetaDualVec f z a] = 0 :=
      Φ.map_eq_zero_of_eq ![thetaDualVec f z a, thetaDualVec f z a]
        (i := 0) (j := 1) rfl (by decide)
    intro j k
    fin_cases j <;> fin_cases k <;> dsimp
    · exact hdiag 0
    · exact h01
    · exact h02
    · exact h03
    · rw [hswap, h01, neg_zero]
    · exact hdiag 1
    · exact h12
    · exact h13
    · rw [hswap, h02, neg_zero]
    · rw [hswap, h12, neg_zero]
    · exact hdiag 2
    · exact h23
    · rw [hswap, h03, neg_zero]
    · rw [hswap, h13, neg_zero]
    · rw [hswap, h23, neg_zero]
    · exact hdiag 3
  ext u
  have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  rw [hu, jet2_eq_sum_thetaDualVec hj3 (u 0), jet2_eq_sum_thetaDualVec hj3 (u 1)]
  have hstep1 (a b w : Jet2) : Φ ![a + b, w] = Φ ![a, w] + Φ ![b, w] := by
    have hvec : ![a + b, w] = Function.update ![a, w] 0 (a + b) := by
      ext i; fin_cases i <;> rfl
    have h1 : ![a, w] = Function.update ![a, w] 0 a := by ext i; fin_cases i <;> rfl
    have h2 : ![b, w] = Function.update ![a, w] 0 b := by ext i; fin_cases i <;> rfl
    have hmap := Φ.map_update_add ![a, w] 0 a b
    rwa [← hvec, ← h1, ← h2] at hmap
  have hstep2 (v a b : Jet2) : Φ ![v, a + b] = Φ ![v, a] + Φ ![v, b] := by
    have hvec : ![v, a + b] = Function.update ![v, a] 1 (a + b) := by
      ext i; fin_cases i <;> rfl
    have h1 : ![v, a] = Function.update ![v, a] 1 a := by ext i; fin_cases i <;> rfl
    have h2 : ![v, b] = Function.update ![v, a] 1 b := by ext i; fin_cases i <;> rfl
    have hmap := Φ.map_update_add ![v, a] 1 a b
    rwa [← hvec, ← h1, ← h2] at hmap
  have hsmul1 (r : ℝ) (a w : Jet2) : Φ ![r • a, w] = r * Φ ![a, w] := by
    have hvec : ![r • a, w] = Function.update ![a, w] 0 (r • a) := by
      ext i; fin_cases i <;> rfl
    have h1 : ![a, w] = Function.update ![a, w] 0 a := by ext i; fin_cases i <;> rfl
    have hmap := Φ.map_update_smul ![a, w] 0 r a
    rw [← hvec, ← h1] at hmap
    simpa [smul_eq_mul] using hmap
  have hsmul2 (r : ℝ) (v a : Jet2) : Φ ![v, r • a] = r * Φ ![v, a] := by
    have hvec : ![v, r • a] = Function.update ![v, a] 1 (r • a) := by
      ext i; fin_cases i <;> rfl
    have h1 : ![v, a] = Function.update ![v, a] 1 a := by ext i; fin_cases i <;> rfl
    have hmap := Φ.map_update_smul ![v, a] 1 r a
    rw [← hvec, ← h1] at hmap
    simpa [smul_eq_mul] using hmap
  simp only [hstep1, hstep2, hsmul1, hsmul2, hall, mul_zero, add_zero]
  rfl

/-- Evaluation of `df` on `thetaDualVec f z j` in terms of `invI13, invI14, invI15, totalDeriv`. -/
theorem fderiv_invK_thetaDualVec {f : Jet2 → ℝ} {z : Jet2} (hj3 : invJ3 f z ≠ 0)
    (hk : DifferentiableAt ℝ (invK f) z) :
    (fderiv ℝ (invK f) z (thetaDualVec f z 2) = invJ3 f z ^ 2 * invI14 f z) ∧
    (fderiv ℝ (invK f) z (thetaDualVec f z 1) = -invI15 f z -
      ((3 * invJ3 f z ^ 2 * invI5 f z + invJ3 f z * invI1 f z) / 3) * invI14 f z) ∧
    (fderiv ℝ (invK f) z (thetaDualVec f z 0) = invI13 f z / invJ3 f z +
      ((3 * invJ3 f z ^ 3 * invI5 f z ^ 2 + 2 * invJ3 f z ^ 2 * invI1 f z * invI5 f z -
        3 * invI2 f z * invJ3 f z) / (6 * invJ3 f z)) * invI14 f z) ∧
    (fderiv ℝ (invK f) z (thetaDualVec f z 3) =
      (1 / invJ3 f z) * totalDeriv f (invK f) z) := by
  have hb (j : Fin 4) : fderiv ℝ (invK f) z (baseDualVec f z j) =
      coframeDeriv f (invK f) j z := fderiv_baseDualVec hk j
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [thetaDualVec, map_smul, smul_eq_mul, hb 2, coframeDeriv_two, invI14_def]
  · simp only [thetaDualVec, map_add, map_smul, smul_eq_mul, hb 3, hb 1, hb 2,
      coframeDeriv_three, coframeDeriv_one, coframeDeriv_two, invI15_def, invI14_def]
    ring
  · simp only [thetaDualVec, map_add, map_sub, map_smul, smul_eq_mul, hb 3, hb 0, hb 1, hb 2,
      coframeDeriv_three, coframeDeriv_zero, coframeDeriv_one, coframeDeriv_two,
      invI13_def, invI14_def]
    field_simp
  · simp only [thetaDualVec, map_smul, smul_eq_mul, hb 3, coframeDeriv_three]

/-- When $I_{13} = I_{14} = I_{15} = 0$, the exterior derivative $dK$ is proportional to
$\theta_0^4$: $dK(v) = (\hat{D}_x K / J_3) \theta_0^4(v)$. -/
theorem fderiv_invK_eq_theta4 {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ ∞ f z) (hi3 : invI3 f z ≠ 0)
    (hi13 : invI13 f z = 0) (hi14 : invI14 f z = 0) (hi15 : invI15 f z = 0) (v : Jet2) :
    fderiv ℝ (invK f) z v =
      (totalDeriv f (invK f) z / invJ3 f z) * baseTheta4 f z ![v] := by
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hK, _⟩ :=
    contDiffAt_invariants_of_ne hf hi3
  have hKd := hK.differentiableAt (by decide)
  obtain ⟨h2, h1, h0, h3⟩ := fderiv_invK_thetaDualVec hj3ne hKd
  rw [hi14, mul_zero] at h2 h1 h0
  rw [hi15, neg_zero, sub_zero] at h1
  rw [hi13, zero_div, add_zero] at h0
  conv_lhs => rw [jet2_eq_sum_thetaDualVec hj3ne v]
  simp only [map_add, map_smul, smul_eq_mul, h0, h1, h2, h3]
  ring

/-! ### 3. Bianchi integrability theorem ($d\pi_0 = 0$, $I_{14} = I_{15} = 0$) -/

/-- **Bianchi integrability of the reduced coframe**: whenever $f$ is smooth at `z`,
$I_3(f, z) \neq 0$, and $I_6 = I_8 = I_{10} = I_{11} = I_{12} = 0$ on `𝓝 z`, differentiating the
Maurer–Cartan equations `(2.36)` ($d^2\theta_0^1 = d^2\theta_0^2 = d^2\theta_0^3 = 0$) yields:
- $d\pi_0(z) = 0$ (`extDeriv (basePi0 f) z = 0`),
- $I_{14}(f, z) = 0$ and $I_{15}(f, z) = 0$. -/
theorem bianchi_integrability_of_invariants {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ ∞ f z) (hi3 : invI3 f z ≠ 0)
    (hi6 : invI6 f =ᶠ[𝓝 z] 0) (hi8 : invI8 f =ᶠ[𝓝 z] 0)
    (hi10 : invI10 f =ᶠ[𝓝 z] 0) (hi11 : invI11 f =ᶠ[𝓝 z] 0)
    (hi12 : invI12 f =ᶠ[𝓝 z] 0) :
    extDeriv (basePi0 f) z = 0 ∧ invI14 f z = 0 ∧ invI15 f z = 0 := by
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  have hf9 : ContDiffAt ℝ (9 : ℕ) f z := contDiffAt_infty.mp hf 9
  have hfev : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ (9 : ℕ) f y := hf9.eventually (by decide)
  have hi3_cont : ContinuousAt (invI3 f) z :=
    (contDiffAt_invariants_of_ne hf hi3).2.2.1.continuousAt
  have hi3_ev : ∀ᶠ y in 𝓝 z, invI3 f y ≠ 0 := hi3_cont.eventually_ne hi3
  have h6_ev : ∀ᶠ y in 𝓝 z, invI6 f =ᶠ[𝓝 y] 0 := hi6.eventuallyEq_nhds
  have h8_ev : ∀ᶠ y in 𝓝 z, invI8 f =ᶠ[𝓝 y] 0 := hi8.eventuallyEq_nhds
  have h10_ev : ∀ᶠ y in 𝓝 z, invI10 f y = 0 := hi10
  have h11_ev : ∀ᶠ y in 𝓝 z, invI11 f y = 0 := hi11
  have h12_ev : ∀ᶠ y in 𝓝 z, invI12 f y = 0 := hi12
  have hc_nhds : ∀ᶠ y in 𝓝 z,
      ContDiffAt ℝ (4 : ℕ) (baseTheta1 f) y ∧ ContDiffAt ℝ (4 : ℕ) (baseTheta2 f) y ∧
      ContDiffAt ℝ (4 : ℕ) (baseTheta3 f) y ∧ ContDiffAt ℝ (4 : ℕ) (baseTheta4 f) y ∧
      ContDiffAt ℝ (4 : ℕ) (basePi0 f) y ∧ ContDiffAt ℝ (4 : ℕ) (invK f) y := by
    filter_upwards [hfev, hi3_ev] with y hyf hy3
    obtain ⟨ht1, ht2, ht3, ht4, hpi⟩ :=
      contDiffAt_baseTheta_and_pi0_nat (k := 2) (f := f) (z := y) hyf hy3
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hK, _⟩ :=
      contDiffAt_invariants_of_ne_nat (k := 2) (f := f) (z := y) hyf hy3
    exact ⟨ht1, ht2, ht3, ht4, hpi, hK⟩
  obtain ⟨ht1_z, ht2_z, ht3_z, ht4_z, hpi_z, hK_z⟩ := hc_nhds.self_of_nhds
  have dth1_z : extDeriv (baseTheta1 f) z =
      wedge11Form (basePi0 f z) (baseTheta1 f z) -
        wedge11Form (baseTheta2 f z) (baseTheta4 f z) := by
    ext a
    have ha : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
    rw [ha, ContinuousAlternatingMap.sub_apply, wedge11Form_apply, wedge11Form_apply,
      extDeriv_baseTheta1 hf hi3]
  have dth2_z : extDeriv (baseTheta2 f) z =
      wedge11Form (basePi0 f z) (baseTheta2 f z) -
        (invK f z / 2) • wedge11Form (baseTheta1 f z) (baseTheta4 f z) -
        wedge11Form (baseTheta3 f z) (baseTheta4 f z) := by
    ext a
    have ha : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
    rw [ha, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, wedge11Form_apply, wedge11Form_apply,
      wedge11Form_apply, extDeriv_baseTheta2 hf hi3]
  have dth3_z : extDeriv (baseTheta3 f) z =
      wedge11Form (basePi0 f z) (baseTheta3 f z) +
        wedge11Form (baseTheta1 f z) (baseTheta4 f z) -
        (invK f z / 2) • wedge11Form (baseTheta2 f z) (baseTheta4 f z) := by
    ext a
    have ha : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
    rw [ha, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, wedge11Form_apply, wedge11Form_apply,
      wedge11Form_apply, extDeriv_baseTheta3 hf hi3 hi6 hi12.self_of_nhds]
  have dth4_z : extDeriv (baseTheta4 f) z = 0 :=
    extDeriv_baseTheta4 hf hi3 hi6 hi8 hi10.self_of_nhds hi11.self_of_nhds
  have ht1_d : DifferentiableAt ℝ (baseTheta1 f) z := ht1_z.differentiableAt (by decide)
  have ht2_d : DifferentiableAt ℝ (baseTheta2 f) z := ht2_z.differentiableAt (by decide)
  have ht3_d : DifferentiableAt ℝ (baseTheta3 f) z := ht3_z.differentiableAt (by decide)
  have ht4_d : DifferentiableAt ℝ (baseTheta4 f) z := ht4_z.differentiableAt (by decide)
  have hpi_d : DifferentiableAt ℝ (basePi0 f) z := hpi_z.differentiableAt (by decide)
  have hK_d : DifferentiableAt ℝ (fun y ↦ invK f y / 2) z :=
    diffAt_div (hK_z.differentiableAt (by decide)) (differentiableAt_const (2 : ℝ)) (by norm_num)
  have hdth1_ev : extDeriv (baseTheta1 f) =ᶠ[𝓝 z]
      ((fun y ↦ wedge11Form (basePi0 f y) (baseTheta1 f y)) -
        fun y ↦ wedge11Form (baseTheta2 f y) (baseTheta4 f y)) := by
    filter_upwards [hfev, hi3_ev] with y hyf hy3
    ext a
    have ha : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
    rw [ha, Pi.sub_apply, ContinuousAlternatingMap.sub_apply, wedge11Form_apply, wedge11Form_apply]
    exact extDeriv_baseTheta1_nat (hyf.of_le (by norm_cast)) hy3 (a 0) (a 1)
  have hdth2_ev : extDeriv (baseTheta2 f) =ᶠ[𝓝 z]
      (((fun y ↦ wedge11Form (basePi0 f y) (baseTheta2 f y)) -
        fun y ↦ (invK f y / 2) • wedge11Form (baseTheta1 f y) (baseTheta4 f y)) -
        fun y ↦ wedge11Form (baseTheta3 f y) (baseTheta4 f y)) := by
    filter_upwards [hfev, hi3_ev] with y hyf hy3
    ext a
    have ha : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
    rw [ha, Pi.sub_apply, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      wedge11Form_apply, wedge11Form_apply, wedge11Form_apply]
    exact extDeriv_baseTheta2_nat (hyf.of_le (by norm_cast)) hy3 (a 0) (a 1)
  have hdth3_ev : extDeriv (baseTheta3 f) =ᶠ[𝓝 z]
      (((fun y ↦ wedge11Form (basePi0 f y) (baseTheta3 f y)) +
        fun y ↦ wedge11Form (baseTheta1 f y) (baseTheta4 f y)) -
        fun y ↦ (invK f y / 2) • wedge11Form (baseTheta2 f y) (baseTheta4 f y)) := by
    filter_upwards [hfev, hi3_ev, h6_ev, h12_ev] with y hyf hy3 hy6 hy12
    ext a
    have ha : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
    rw [ha, Pi.sub_apply, Pi.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      wedge11Form_apply, wedge11Form_apply, wedge11Form_apply]
    exact extDeriv_baseTheta3_nat (hyf.of_le (by norm_cast)) hy3 hy6 hy12 (a 0) (a 1)
  have hr2 : minSmoothness ℝ 2 ≤ ((4 : ℕ) : ℕ∞ω) := by norm_num
  have hfd_div (t : Jet2) : fderiv ℝ (fun y ↦ invK f y / 2) z t = fderiv ℝ (invK f) z t / 2 := by
    have heq : (fun y ↦ invK f y / 2) = fun y ↦ (1 / 2 : ℝ) * invK f y := by funext y; ring
    rw [heq, fderiv_const_mul (hK_z.differentiableAt (by decide))]
    simp [div_eq_mul_inv, mul_comm]
  have hz2 (a b : Jet2) : (0 : Jet2 [⋀^Fin 2]→L[ℝ] ℝ) ![a, b] = 0 := rfl
  have hb1 (u v w : Jet2) :
      wedge21 (extDeriv (basePi0 f) z) (baseTheta1 f z) u v w = 0 := by
    have h0 : extDeriv (extDeriv (baseTheta1 f)) z ![u, v, w] = 0 := by
      rw [extDeriv_extDeriv_apply ht1_z hr2]; rfl
    rw [hdth1_ev.extDeriv_eq, TauCeti.extDeriv_sub
      (differentiableAt_wedge11Form hpi_d ht1_d) (differentiableAt_wedge11Form ht2_d ht4_d),
      ContinuousAlternatingMap.sub_apply,
      extDeriv_wedge11Form_apply hpi_d ht1_d u v w,
      extDeriv_wedge11Form_apply ht2_d ht4_d u v w] at h0
    simp only [wedge21_def, dth1_z, dth2_z, dth4_z, hz2, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, wedge11Form_apply, wedge11_def,
      fin1_const_eq_vec] at h0 ⊢
    linear_combination h0
  have hb2 (u v w : Jet2) :
      wedge21 (extDeriv (basePi0 f) z) (baseTheta2 f z) u v w -
        ((fderiv ℝ (invK f) z u / 2 * wedge11 (baseTheta1 f z) (baseTheta4 f z) v w -
          fderiv ℝ (invK f) z v / 2 * wedge11 (baseTheta1 f z) (baseTheta4 f z) u w +
          fderiv ℝ (invK f) z w / 2 * wedge11 (baseTheta1 f z) (baseTheta4 f z) u v)) = 0 := by
    have h0 : extDeriv (extDeriv (baseTheta2 f)) z ![u, v, w] = 0 := by
      rw [extDeriv_extDeriv_apply ht2_z hr2]; rfl
    have hdiff_k : DifferentiableAt ℝ (fun y ↦
        (invK f y / 2) • wedge11Form (baseTheta1 f y) (baseTheta4 f y)) z :=
      hK_d.smul (differentiableAt_wedge11Form ht1_d ht4_d)
    rw [hdth2_ev.extDeriv_eq, TauCeti.extDeriv_sub
      ((differentiableAt_wedge11Form hpi_d ht2_d).sub hdiff_k)
      (differentiableAt_wedge11Form ht3_d ht4_d),
      TauCeti.extDeriv_sub (differentiableAt_wedge11Form hpi_d ht2_d) hdiff_k,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sub_apply,
      extDeriv_wedge11Form_apply hpi_d ht2_d u v w,
      extDeriv_smul_wedge11Form_apply hK_d ht1_d ht4_d u v w,
      extDeriv_wedge11Form_apply ht3_d ht4_d u v w] at h0
    simp only [wedge21_def, dth1_z, dth2_z, dth3_z, dth4_z, hfd_div, hz2,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, wedge11Form_apply, wedge11_def,
      fin1_const_eq_vec] at h0 ⊢
    linear_combination h0
  have hb3 (u v w : Jet2) :
      wedge21 (extDeriv (basePi0 f) z) (baseTheta3 f z) u v w -
        ((fderiv ℝ (invK f) z u / 2 * wedge11 (baseTheta2 f z) (baseTheta4 f z) v w -
          fderiv ℝ (invK f) z v / 2 * wedge11 (baseTheta2 f z) (baseTheta4 f z) u w +
          fderiv ℝ (invK f) z w / 2 * wedge11 (baseTheta2 f z) (baseTheta4 f z) u v)) = 0 := by
    have h0 : extDeriv (extDeriv (baseTheta3 f)) z ![u, v, w] = 0 := by
      rw [extDeriv_extDeriv_apply ht3_z hr2]; rfl
    have hdiff_k : DifferentiableAt ℝ (fun y ↦
        (invK f y / 2) • wedge11Form (baseTheta2 f y) (baseTheta4 f y)) z :=
      hK_d.smul (differentiableAt_wedge11Form ht2_d ht4_d)
    rw [hdth3_ev.extDeriv_eq, TauCeti.extDeriv_sub
      ((differentiableAt_wedge11Form hpi_d ht3_d).add (differentiableAt_wedge11Form ht1_d ht4_d))
      hdiff_k,
      extDeriv_add (differentiableAt_wedge11Form hpi_d ht3_d)
        (differentiableAt_wedge11Form ht1_d ht4_d),
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
      extDeriv_wedge11Form_apply hpi_d ht3_d u v w,
      extDeriv_wedge11Form_apply ht1_d ht4_d u v w,
      extDeriv_smul_wedge11Form_apply hK_d ht2_d ht4_d u v w] at h0
    simp only [wedge21_def, dth1_z, dth2_z, dth3_z, dth4_z, hfd_div, hz2,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, wedge11Form_apply, wedge11_def,
      fin1_const_eq_vec] at h0 ⊢
    linear_combination h0
  let v0 := thetaDualVec f z 0
  let v1 := thetaDualVec f z 1
  let v2 := thetaDualVec f z 2
  let v3 := thetaDualVec f z 3
  have hd0 : baseTheta1 f z ![v0] = 1 ∧ baseTheta2 f z ![v0] = 0 ∧
      baseTheta3 f z ![v0] = 0 ∧ baseTheta4 f z ![v0] = 0 := by
    simpa [v0] using baseTheta_thetaDualVec hj3ne 0
  have hd1 : baseTheta1 f z ![v1] = 0 ∧ baseTheta2 f z ![v1] = 1 ∧
      baseTheta3 f z ![v1] = 0 ∧ baseTheta4 f z ![v1] = 0 := by
    simpa [v1] using baseTheta_thetaDualVec hj3ne 1
  have hd2 : baseTheta1 f z ![v2] = 0 ∧ baseTheta2 f z ![v2] = 0 ∧
      baseTheta3 f z ![v2] = 1 ∧ baseTheta4 f z ![v2] = 0 := by
    simpa [v2] using baseTheta_thetaDualVec hj3ne 2
  have hd3 : baseTheta1 f z ![v3] = 0 ∧ baseTheta2 f z ![v3] = 0 ∧
      baseTheta3 f z ![v3] = 0 ∧ baseTheta4 f z ![v3] = 1 := by
    simpa [v3] using baseTheta_thetaDualVec hj3ne 3
  have hc12 : extDeriv (basePi0 f) z ![v1, v2] = 0 := by
    have h := hb1 v0 v1 v2
    simp only [wedge21_def, hd0, hd1, hd2] at h
    linarith
  have hc13 : extDeriv (basePi0 f) z ![v1, v3] = 0 := by
    have h := hb1 v0 v1 v3
    simp only [wedge21_def, hd0, hd1, hd3] at h
    linarith
  have hc23 : extDeriv (basePi0 f) z ![v2, v3] = 0 := by
    have h := hb1 v0 v2 v3
    simp only [wedge21_def, hd0, hd2, hd3] at h
    linarith
  have hc02 : extDeriv (basePi0 f) z ![v0, v2] = 0 := by
    have h := hb2 v0 v1 v2
    simp only [wedge21_def, wedge11_def, fin1_const_eq_vec, hd0, hd1, hd2] at h
    linarith
  have hc01 : extDeriv (basePi0 f) z ![v0, v1] = 0 := by
    have h := hb3 v0 v1 v2
    simp only [wedge21_def, wedge11_def, fin1_const_eq_vec, hd0, hd1, hd2] at h
    linarith
  have hc03 : extDeriv (basePi0 f) z ![v0, v3] = 0 := by
    have h := hb3 v0 v2 v3
    simp only [wedge21_def, wedge11_def, fin1_const_eq_vec, hd0, hd2, hd3] at h
    linarith
  have hk1 : fderiv ℝ (invK f) z v1 = 0 := by
    have h := hb2 v0 v1 v3
    simp only [wedge21_def, wedge11_def, fin1_const_eq_vec, hd0, hd1, hd3] at h
    linarith [hc03]
  have hk2 : fderiv ℝ (invK f) z v2 = 0 := by
    have h := hb3 v1 v2 v3
    simp only [wedge21_def, wedge11_def, fin1_const_eq_vec, hd1, hd2, hd3] at h
    linarith [hc13]
  have hpi_zero : extDeriv (basePi0 f) z = 0 :=
    alt2_eq_zero_of_thetaDualVec hj3ne (extDeriv (basePi0 f) z) hc01 hc02 hc03 hc12 hc13 hc23
  obtain ⟨hK_v2, hK_v1, _, _⟩ := fderiv_invK_thetaDualVec hj3ne (hK_z.differentiableAt (by decide))
  have hi14 : invI14 f z = 0 := by
    rw [hk2] at hK_v2
    exact (mul_eq_zero.mp hK_v2.symm).resolve_left (pow_ne_zero 2 hj3ne)
  have hi15 : invI15 f z = 0 := by
    rw [hk1, hi14, mul_zero, sub_zero] at hK_v1
    linarith
  exact ⟨hpi_zero, hi14, hi15⟩

/-! ### 4. Curl-free condition and PDE extraction from `extDeriv` -/

/-- A closed 1-form `θ` at `z` has curl-free coordinate components
`C_k(y) = θ y ![Pi.single k 1]`. -/
theorem jet2Partial_commute_of_extDeriv_eq_zero {θ : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ} {z : Jet2}
    (hθ : DifferentiableAt ℝ θ z) (hclosed : extDeriv θ z = 0) (j k : Fin 4) :
    jet2Partial j (fun y ↦ θ y ![Pi.single k 1]) z =
      jet2Partial k (fun y ↦ θ y ![Pi.single j 1]) z := by
  have hev : (extDeriv θ z) ![Pi.single j 1, Pi.single k 1] = 0 := by rw [hclosed]; rfl
  have hfn (a : Jet2) : (fun y ↦ θ y ![a]) = fun y ↦ θ y (fun _ ↦ a) := by
    funext y; rw [← fin1_const_eq_vec]
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hθ,
    ← hfn (Pi.single k (1 : ℝ)), ← hfn (Pi.single j (1 : ℝ)),
    ← jet2Partial_eq_fderiv_pt (by simpa only [hfn] using
      differentiableAt_oneForm_eval hθ (Pi.single k 1)) j,
    ← jet2Partial_eq_fderiv_pt (by simpa only [hfn] using
      differentiableAt_oneForm_eval hθ (Pi.single j 1)) k] at hev
  exact sub_eq_zero.mp hev

/-- If `jet2Partial k g z = (omegaForm f A z) ![Pi.single k 1]` for all `k : Fin 4`, then
`fderiv ℝ g z v = omegaForm f A z ![v]` and the coframe derivatives of `g` equal `A 0..3`. -/
theorem coframeDeriv_of_jet2Partial_eq_omegaForm {f g : Jet2 → ℝ} {A : Fin 4 → Jet2 → ℝ}
    {z : Jet2} (hg : DifferentiableAt ℝ g z)
    (hpart : ∀ k : Fin 4, jet2Partial k g z = omegaForm f A z ![Pi.single k 1]) :
    (∀ v : Jet2, fderiv ℝ g z v = omegaForm f A z ![v]) ∧
    partialU g z = A 0 z ∧ partialP g z = A 1 z ∧
    partialQ g z = A 2 z ∧ totalDeriv f g z = A 3 z := by
  have hfd (v : Jet2) : fderiv ℝ g z v = omegaForm f A z ![v] := by
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 +
        v 2 • Pi.single 2 1 + v 3 • Pi.single 3 1 := by
      ext j; fin_cases j <;> simp
    have hlin : fderiv ℝ g z v =
        v 0 * omegaForm f A z ![Pi.single 0 1] + v 1 * omegaForm f A z ![Pi.single 1 1] +
        v 2 * omegaForm f A z ![Pi.single 2 1] + v 3 * omegaForm f A z ![Pi.single 3 1] := by
      conv_lhs => rw [hv]
      simp only [map_add, map_smul, smul_eq_mul, ← jet2Partial_eq_fderiv_pt hg 0,
        ← jet2Partial_eq_fderiv_pt hg 1, ← jet2Partial_eq_fderiv_pt hg 2,
        ← jet2Partial_eq_fderiv_pt hg 3, hpart 0, hpart 1, hpart 2, hpart 3]
    rw [hlin, ← fin1_const_eq_vec]
    simp only [omegaForm_apply, Fin.sum_univ_four, ← fin1_const_eq_vec, baseCoframe_apply_vec,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2),
      Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3)]
    ring
  have hco (j : Fin 4) : coframeDeriv f g j z = A j z := by
    rw [← fderiv_baseDualVec hg j, hfd (baseDualVec f z j), ← fin1_const_eq_vec]
    simp [omegaForm_apply, baseCoframe_baseDualVec]
  exact ⟨hfd, by simpa only [coframeDeriv_zero] using hco 0,
    by simpa only [coframeDeriv_one] using hco 1,
    by simpa only [coframeDeriv_two] using hco 2,
    by simpa only [coframeDeriv_three] using hco 3⟩

/-! ### 5. Cartan invariant conditions of Section 3 (`(3.1)` and `(3.2)`) -/

/-- Cartan relative-invariant conditions `(3.1)`–`(3.2)` of Theorem 3.1 characterizing local
contact equivalence of $u''' = f(x, u, p, q)$ to the five-symmetry canonical form
$L_{5;1}: \bar{u}''' = s\bar{u}' + \bar{u}$ on `U ⊆ Jet2`. -/
def SatisfiesTheorem31InvariantsOn (U : Set Jet2) (f : Jet2 → ℝ) (s : ℝ) : Prop :=
  ∀ z ∈ U,
    invI3 f z ≠ 0 ∧ invI6 f z = 0 ∧ invI8 f z = 0 ∧ invI10 f z = 0 ∧
    invI11 f z = 0 ∧ invI12 f z = 0 ∧ partialX (invK f) z = 0 ∧
    partialU (invK f) z = 0 ∧ partialP (invK f) z = 0 ∧ partialQ (invK f) z = 0 ∧
    invK f z = s

/-- Unfolding characterization of `SatisfiesTheorem31InvariantsOn`. -/
theorem satisfiesTheorem31InvariantsOn_iff (U : Set Jet2) (f : Jet2 → ℝ) (s : ℝ) :
    SatisfiesTheorem31InvariantsOn U f s ↔
      ∀ z ∈ U,
        invI3 f z ≠ 0 ∧ invI6 f z = 0 ∧ invI8 f z = 0 ∧ invI10 f z = 0 ∧
        invI11 f z = 0 ∧ invI12 f z = 0 ∧ partialX (invK f) z = 0 ∧
        partialU (invK f) z = 0 ∧ partialP (invK f) z = 0 ∧ partialQ (invK f) z = 0 ∧
        invK f z = s := Iff.rfl

/-- Cartan relative-invariant conditions `(3.1)`–`(3.2)` of Theorem 3.2 characterizing local
contact equivalence of $u''' = f(x, u, p, q)$ to the four-symmetry canonical form
$L_{4;1}: \bar{u}''' = \bar{a}(\bar{x})^3 \bar{u}$ on `U ⊆ Jet2`. -/
def SatisfiesTheorem32InvariantsOn (U : Set Jet2) (f : Jet2 → ℝ) : Prop :=
  ∀ z ∈ U,
    invI3 f z ≠ 0 ∧ invI6 f z = 0 ∧ invI8 f z = 0 ∧ invI10 f z = 0 ∧
    invI11 f z = 0 ∧ invI12 f z = 0 ∧ invI13 f z = 0 ∧
    invI14 f z = 0 ∧ invI15 f z = 0 ∧ totalDeriv f (invK f) z ≠ 0

/-- Unfolding characterization of `SatisfiesTheorem32InvariantsOn`. -/
theorem satisfiesTheorem32InvariantsOn_iff (U : Set Jet2) (f : Jet2 → ℝ) :
    SatisfiesTheorem32InvariantsOn U f ↔
      ∀ z ∈ U,
        invI3 f z ≠ 0 ∧ invI6 f z = 0 ∧ invI8 f z = 0 ∧ invI10 f z = 0 ∧
        invI11 f z = 0 ∧ invI12 f z = 0 ∧ invI13 f z = 0 ∧
        invI14 f z = 0 ∧ invI15 f z = 0 ∧ totalDeriv f (invK f) z ≠ 0 := Iff.rfl

end Papers.arxiv_2605_06704
