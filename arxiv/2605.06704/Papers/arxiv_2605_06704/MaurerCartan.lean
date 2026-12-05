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

public import Papers.arxiv_2605_06704.JetCalculus

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Maurer–Cartan Structure Equations on `J²`

This module derives the base exterior differential calculus and Maurer–Cartan structure equations
`(2.36)` on `Jet2` (`ℝ⁴`) for any smooth third-order ODE $u''' = f(x, u, p, q)$ satisfying
$I_3 \neq 0$, as needed for Propositions 4.1–4.2 and Theorems 3.1–3.2 of Abuloha, Aloqeili,
Al-Dweik, and Mahomed (`arXiv:2605.06704v1`):

1. **Base coframe and dual vector fields**: `baseDualVec`, `coframeDeriv`,
   `baseCoframe_baseDualVec`, `fderiv_baseDualVec`, `wedge11`, `omegaForm`, and
   `extDeriv_omegaForm_apply`.
2. **Base invariant 1-forms and structure equations `(2.35)`–`(2.36)`**:
   `baseTheta1`–`baseTheta4`, `basePi0`, `contDiffAt_baseTheta_and_pi0`, and exact arbitrary-$f$
   expressions for $d\theta_0^1, d\theta_0^2, d\theta_0^3, d\theta_0^4$ (`extDeriv_baseTheta1`–
   `extDeriv_baseTheta4` and their finite-order $C^7$ variants).

## Main declarations

- `Papers.arxiv_2605_06704.baseDualVec`, `Papers.arxiv_2605_06704.coframeDeriv`,
  `Papers.arxiv_2605_06704.baseCoframe_baseDualVec`,
  `Papers.arxiv_2605_06704.fderiv_baseDualVec`
- `Papers.arxiv_2605_06704.wedge11`, `Papers.arxiv_2605_06704.omegaForm`,
  `Papers.arxiv_2605_06704.extDeriv_omegaForm_apply`
- `Papers.arxiv_2605_06704.baseTheta1`, `Papers.arxiv_2605_06704.baseTheta2`,
  `Papers.arxiv_2605_06704.baseTheta3`, `Papers.arxiv_2605_06704.baseTheta4`,
  `Papers.arxiv_2605_06704.basePi0`,
  `Papers.arxiv_2605_06704.contDiffAt_baseTheta_and_pi0`
- `Papers.arxiv_2605_06704.extDeriv_baseTheta1`,
  `Papers.arxiv_2605_06704.extDeriv_baseTheta2`,
  `Papers.arxiv_2605_06704.extDeriv_baseTheta3`,
  `Papers.arxiv_2605_06704.extDeriv_baseTheta3_dual01_of_hi6`,
  `Papers.arxiv_2605_06704.extDeriv_baseTheta4`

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

/-! ### 1. Base 1-forms, dual vectors, and exterior derivatives on `Jet2` -/

/-- Dual tangent vector field on `Jet2` to `baseCoframe f`:
`(E₀, E₁, E₂, E₃) = (∂_u, ∂_p, ∂_q, D̂_x)`. -/
def baseDualVec (f : Jet2 → ℝ) (z : Jet2) (j : Fin 4) : Jet2 :=
  match j with
  | 0 => Pi.single 1 1
  | 1 => Pi.single 2 1
  | 2 => Pi.single 3 1
  | 3 => totalDerivVec f z

/-- Directional derivative along the `j`-th dual vector field:
`(∂_u, ∂_p, ∂_q, D̂_x)`. -/
def coframeDeriv (f g : Jet2 → ℝ) (j : Fin 4) (z : Jet2) : ℝ :=
  match j with
  | 0 => partialU g z
  | 1 => partialP g z
  | 2 => partialQ g z
  | 3 => totalDeriv f g z

@[simp]
theorem baseDualVec_zero (f : Jet2 → ℝ) (z : Jet2) :
    baseDualVec f z 0 = Pi.single 1 1 := by rfl

@[simp]
theorem baseDualVec_one (f : Jet2 → ℝ) (z : Jet2) :
    baseDualVec f z 1 = Pi.single 2 1 := by rfl

@[simp]
theorem baseDualVec_two (f : Jet2 → ℝ) (z : Jet2) :
    baseDualVec f z 2 = Pi.single 3 1 := by rfl

@[simp]
theorem baseDualVec_three (f : Jet2 → ℝ) (z : Jet2) :
    baseDualVec f z 3 = totalDerivVec f z := by rfl

@[simp]
theorem coframeDeriv_zero (f g : Jet2 → ℝ) (z : Jet2) :
    coframeDeriv f g 0 z = partialU g z := by rfl

@[simp]
theorem coframeDeriv_one (f g : Jet2 → ℝ) (z : Jet2) :
    coframeDeriv f g 1 z = partialP g z := by rfl

@[simp]
theorem coframeDeriv_two (f g : Jet2 → ℝ) (z : Jet2) :
    coframeDeriv f g 2 z = partialQ g z := by rfl

@[simp]
theorem coframeDeriv_three (f g : Jet2 → ℝ) (z : Jet2) :
    coframeDeriv f g 3 z = totalDeriv f g z := by rfl

private theorem totalDerivVec_eq (f : Jet2 → ℝ) (z : Jet2) :
    totalDerivVec f z = ![1, pCoord z, qCoord z, f z] := by rfl

/-- Duality pairing between the base coframe `ω^i` and dual frame `E_j`. -/
theorem baseCoframe_baseDualVec (f : Jet2 → ℝ) (i j : Fin 4) (z : Jet2) :
    baseCoframe f i z (fun _ ↦ baseDualVec f z j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [baseCoframe_apply_vec, totalDerivVec_eq, pCoord_def, qCoord_def]

/-- Directional derivative of `g` along `baseDualVec f z j` equals `coframeDeriv f g j z`. -/
theorem fderiv_baseDualVec {f g : Jet2 → ℝ} {z : Jet2}
    (hg : DifferentiableAt ℝ g z) (j : Fin 4) :
    fderiv ℝ g z (baseDualVec f z j) = coframeDeriv f g j z := by
  have happly (v : Jet2) : fderiv ℝ g z v =
      partialX g z * v 0 + partialU g z * v 1 + partialP g z * v 2 + partialQ g z * v 3 := by
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 +
        v 2 • Pi.single 2 1 + v 3 • Pi.single 3 1 := by
      ext k; fin_cases k <;> simp
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul, ← jet2Partial_eq_fderiv_pt hg,
      partialX_def, partialU_def, partialP_def, partialQ_def]
    ring
  fin_cases j
  · simp [happly]
  · simp [happly]
  · simp [happly]
  · simp [happly, totalDerivVec_eq, totalDeriv_def]; ring

/-- Wedge product pairing of two continuous alternating 1-forms on `v, w : Jet2`. -/
def wedge11 (α β : Jet2 [⋀^Fin 1]→L[ℝ] ℝ) (v w : Jet2) : ℝ :=
  α (fun _ ↦ v) * β (fun _ ↦ w) - α (fun _ ↦ w) * β (fun _ ↦ v)

theorem wedge11_def (α β : Jet2 [⋀^Fin 1]→L[ℝ] ℝ) (v w : Jet2) :
    wedge11 α β v w = α (fun _ ↦ v) * β (fun _ ↦ w) - α (fun _ ↦ w) * β (fun _ ↦ v) := by rfl

/-- Linear combination of base coframe 1-forms `∑ m, A_m ω^m` on `Jet2`. -/
def omegaForm (f : Jet2 → ℝ) (A : Fin 4 → Jet2 → ℝ) (z : Jet2) :
    Jet2 [⋀^Fin 1]→L[ℝ] ℝ :=
  ∑ m : Fin 4, A m z • baseCoframe f m z

theorem omegaForm_apply (f : Jet2 → ℝ) (A : Fin 4 → Jet2 → ℝ) (z v : Jet2) :
    omegaForm f A z (fun _ ↦ v) =
      ∑ m : Fin 4, A m z * baseCoframe f m z (fun _ ↦ v) := by
  simp [omegaForm]

private theorem wedge11_omegaForm (f : Jet2 → ℝ) (A B : Fin 4 → Jet2 → ℝ) (z v w : Jet2) :
    wedge11 (omegaForm f A z) (omegaForm f B z) v w =
      (A 0 z * B 1 z - A 1 z * B 0 z) *
        wedge11 (baseCoframe f 0 z) (baseCoframe f 1 z) v w +
      (A 0 z * B 2 z - A 2 z * B 0 z) *
        wedge11 (baseCoframe f 0 z) (baseCoframe f 2 z) v w +
      (A 1 z * B 2 z - A 2 z * B 1 z) *
        wedge11 (baseCoframe f 1 z) (baseCoframe f 2 z) v w +
      (A 0 z * B 3 z - A 3 z * B 0 z) *
        wedge11 (baseCoframe f 0 z) (baseCoframe f 3 z) v w +
      (A 1 z * B 3 z - A 3 z * B 1 z) *
        wedge11 (baseCoframe f 1 z) (baseCoframe f 3 z) v w +
      (A 2 z * B 3 z - A 3 z * B 2 z) *
        wedge11 (baseCoframe f 2 z) (baseCoframe f 3 z) v w := by
  simp only [wedge11_def, omegaForm_apply, Fin.sum_univ_four]
  ring

private theorem differentiableAt_baseCoframe {f : Jet2 → ℝ} {z : Jet2}
    (hf : DifferentiableAt ℝ f z) (m : Fin 4) :
    DifferentiableAt ℝ (baseCoframe f m) z := by
  have hconst (k : Fin 4) : DifferentiableAt ℝ (jet2CoordForm k) z := differentiableAt_const _
  have h2 : DifferentiableAt ℝ pCoord z := (differentiable_apply 2).differentiableAt
  have h3 : DifferentiableAt ℝ qCoord z := (differentiable_apply 3).differentiableAt
  fin_cases m
  · exact (hconst 1).sub (h2.smul (hconst 0))
  · exact (hconst 2).sub (h3.smul (hconst 0))
  · exact (hconst 3).sub (hf.smul (hconst 0))
  · exact hconst 0

private theorem differentiableAt_omegaForm {f : Jet2 → ℝ} {A : Fin 4 → Jet2 → ℝ} {z : Jet2}
    (hf : DifferentiableAt ℝ f z) (hA : ∀ m : Fin 4, DifferentiableAt ℝ (A m) z) :
    DifferentiableAt ℝ (omegaForm f A) z := by
  have heq : omegaForm f A = fun y ↦ ∑ m : Fin 4, A m y • baseCoframe f m y := by
    funext y; simp [omegaForm]
  rw [heq]
  exact DifferentiableAt.fun_sum fun m _ ↦ (hA m).smul (differentiableAt_baseCoframe hf m)

/-- Exterior derivative of `∑ m, A_m ω^m` on `Jet2` evaluated on arbitrary tangent vectors
`v, w`. -/
theorem extDeriv_omegaForm_apply {f : Jet2 → ℝ} {A : Fin 4 → Jet2 → ℝ} {z : Jet2}
    (hf : DifferentiableAt ℝ f z) (hA : ∀ m : Fin 4, DifferentiableAt ℝ (A m) z) (v w : Jet2) :
    extDeriv (omegaForm f A) z ![v, w] =
      (partialU (A 1) z - partialP (A 0) z) *
        wedge11 (baseCoframe f 0 z) (baseCoframe f 1 z) v w +
      (partialU (A 2) z - partialQ (A 0) z) *
        wedge11 (baseCoframe f 0 z) (baseCoframe f 2 z) v w +
      (partialP (A 2) z - partialQ (A 1) z) *
        wedge11 (baseCoframe f 1 z) (baseCoframe f 2 z) v w +
      (partialU (A 3) z - totalDeriv f (A 0) z - A 2 z * partialU f z) *
        wedge11 (baseCoframe f 0 z) (baseCoframe f 3 z) v w +
      (partialP (A 3) z - totalDeriv f (A 1) z - A 0 z - A 2 z * partialP f z) *
        wedge11 (baseCoframe f 1 z) (baseCoframe f 3 z) v w +
      (partialQ (A 3) z - totalDeriv f (A 2) z - A 1 z - A 2 z * partialQ f z) *
        wedge11 (baseCoframe f 2 z) (baseCoframe f 3 z) v w := by
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt (differentiableAt_omegaForm hf hA)]
  have hfn (u : Jet2) : (fun y ↦ omegaForm f A y (fun _ ↦ u)) = fun y ↦
      A 0 y * (u 1 - y 2 * u 0) + A 1 y * (u 2 - y 3 * u 0) +
        A 2 y * (u 3 - f y * u 0) + A 3 y * u 0 := by
    funext y
    simp only [omegaForm_apply, Fin.sum_univ_four, baseCoframe_apply_vec, pCoord_def, qCoord_def]
  have hder (u t : Jet2) : fderiv ℝ (fun y ↦ omegaForm f A y (fun _ ↦ u)) z t =
      fderiv ℝ (A 0) z t * (u 1 - z 2 * u 0) + A 0 z * (-t 2 * u 0) +
      fderiv ℝ (A 1) z t * (u 2 - z 3 * u 0) + A 1 z * (-t 3 * u 0) +
      fderiv ℝ (A 2) z t * (u 3 - f z * u 0) + A 2 z * (-fderiv ℝ f z t * u 0) +
      fderiv ℝ (A 3) z t * u 0 := by
    have h0 : HasFDerivAt (fun y : Jet2 ↦ u 1 - y 2 * u 0)
        (-(u 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2)) z := by
      have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).hasFDerivAt (x := z)
      refine ((hasFDerivAt_const (u 1) z).fun_sub (h2.mul_const (u 0))).congr_fderiv ?_
      ext x; simp
    have h1 : HasFDerivAt (fun y : Jet2 ↦ u 2 - y 3 * u 0)
        (-(u 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3)) z := by
      have h3 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).hasFDerivAt (x := z)
      refine ((hasFDerivAt_const (u 2) z).fun_sub (h3.mul_const (u 0))).congr_fderiv ?_
      ext x; simp
    have h2' : HasFDerivAt (fun y : Jet2 ↦ u 3 - f y * u 0) (-(u 0 • fderiv ℝ f z)) z := by
      refine ((hasFDerivAt_const (u 3) z).fun_sub (hf.hasFDerivAt.mul_const (u 0))).congr_fderiv ?_
      ext x; simp
    have htot := ((((hA 0).hasFDerivAt.fun_mul h0).fun_add
      ((hA 1).hasFDerivAt.fun_mul h1)).fun_add
      ((hA 2).hasFDerivAt.fun_mul h2')).fun_add ((hA 3).hasFDerivAt.mul_const (u 0))
    rw [hfn, htot.fderiv]
    simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hpart (g : Jet2 → ℝ) (hg : DifferentiableAt ℝ g z) (t : Jet2) :
      fderiv ℝ g z t =
        partialX g z * t 0 + partialU g z * t 1 + partialP g z * t 2 + partialQ g z * t 3 := by
    have ht : t = t 0 • Pi.single 0 1 + t 1 • Pi.single 1 1 +
        t 2 • Pi.single 2 1 + t 3 • Pi.single 3 1 := by
      ext k; fin_cases k <;> simp
    conv_lhs => rw [ht]
    simp only [map_add, map_smul, smul_eq_mul, ← jet2Partial_eq_fderiv_pt hg,
      partialX_def, partialU_def, partialP_def, partialQ_def]
    ring
  rw [hder w v, hder v w,
    hpart (A 0) (hA 0) v, hpart (A 0) (hA 0) w,
    hpart (A 1) (hA 1) v, hpart (A 1) (hA 1) w,
    hpart (A 2) (hA 2) v, hpart (A 2) (hA 2) w,
    hpart (A 3) (hA 3) v, hpart (A 3) (hA 3) w,
    hpart f hf v, hpart f hf w]
  simp only [wedge11_def, baseCoframe_apply_vec, totalDeriv_def, pCoord_def, qCoord_def]
  ring

/-! ### 2. Base invariant 1-forms and Maurer–Cartan equations `(2.35)`–`(2.36)` -/

/-- Base 1-form $\theta_0^1 = \omega^1$ (`(2.35)` with $a_1 = 1$). -/
def baseTheta1 (f : Jet2 → ℝ) (z : Jet2) : Jet2 [⋀^Fin 1]→L[ℝ] ℝ :=
  omegaForm f ![1, 0, 0, 0] z

/-- Base 1-form $\theta_0^2 = I_5 \omega^1 + J_3^{-1} \omega^2$ (`(2.35)` with $a_1 = 1$). -/
def baseTheta2 (f : Jet2 → ℝ) (z : Jet2) : Jet2 [⋀^Fin 1]→L[ℝ] ℝ :=
  omegaForm f ![invI5 f, fun y ↦ 1 / invJ3 f y, 0, 0] z

/-- Base 1-form $\theta_0^3$ (`(2.35)` with $a_1 = 1$). -/
def baseTheta3 (f : Jet2 → ℝ) (z : Jet2) : Jet2 [⋀^Fin 1]→L[ℝ] ℝ :=
  omegaForm f ![fun y ↦ invI5 f y ^ 2 / 2 + invI2 f y / (2 * invJ3 f y ^ 2),
    fun y ↦ invI5 f y / invJ3 f y + invI1 f y / (3 * invJ3 f y ^ 2),
    fun y ↦ 1 / invJ3 f y ^ 2, 0] z

/-- Base 1-form $\theta_0^4 = I_7 \omega^1 + I_4 \omega^2 + J_3 \omega^4$ (`(2.35)`). -/
def baseTheta4 (f : Jet2 → ℝ) (z : Jet2) : Jet2 [⋀^Fin 1]→L[ℝ] ℝ :=
  omegaForm f ![invI7 f, invI4 f, 0, invJ3 f] z

/-- Base connection 1-form $\pi_0 = Q \omega^1 + (I_7 / J_3 - I_4 I_5) \omega^2 -
I_5 J_3 \omega^4$ (`(2.35)` with $da_1 = 0$). -/
def basePi0 (f : Jet2 → ℝ) (z : Jet2) : Jet2 [⋀^Fin 1]→L[ℝ] ℝ :=
  omegaForm f ![invQ f, fun y ↦ invI7 f y / invJ3 f y - invI4 f y * invI5 f y, 0,
    fun y ↦ -invI5 f y * invJ3 f y] z

theorem baseTheta1_def (f : Jet2 → ℝ) (z : Jet2) :
    baseTheta1 f z = omegaForm f ![1, 0, 0, 0] z := by rfl

theorem baseTheta2_def (f : Jet2 → ℝ) (z : Jet2) :
    baseTheta2 f z = omegaForm f ![invI5 f, fun y ↦ 1 / invJ3 f y, 0, 0] z := by rfl

theorem baseTheta3_def (f : Jet2 → ℝ) (z : Jet2) :
    baseTheta3 f z = omegaForm f ![fun y ↦ invI5 f y ^ 2 / 2 + invI2 f y / (2 * invJ3 f y ^ 2),
      fun y ↦ invI5 f y / invJ3 f y + invI1 f y / (3 * invJ3 f y ^ 2),
      fun y ↦ 1 / invJ3 f y ^ 2, 0] z := by rfl

theorem baseTheta4_def (f : Jet2 → ℝ) (z : Jet2) :
    baseTheta4 f z = omegaForm f ![invI7 f, invI4 f, 0, invJ3 f] z := by rfl

theorem basePi0_def (f : Jet2 → ℝ) (z : Jet2) :
    basePi0 f z = omegaForm f ![invQ f, fun y ↦ invI7 f y / invJ3 f y - invI4 f y * invI5 f y,
      0, fun y ↦ -invI5 f y * invJ3 f y] z := by rfl

private theorem baseTheta1_eq (f : Jet2 → ℝ) :
    baseTheta1 f = omegaForm f ![1, 0, 0, 0] := funext (baseTheta1_def f)

private theorem baseTheta2_eq (f : Jet2 → ℝ) :
    baseTheta2 f = omegaForm f ![invI5 f, fun y ↦ 1 / invJ3 f y, 0, 0] :=
  funext (baseTheta2_def f)

private theorem baseTheta3_eq (f : Jet2 → ℝ) :
    baseTheta3 f = omegaForm f ![fun y ↦ invI5 f y ^ 2 / 2 + invI2 f y / (2 * invJ3 f y ^ 2),
      fun y ↦ invI5 f y / invJ3 f y + invI1 f y / (3 * invJ3 f y ^ 2),
      fun y ↦ 1 / invJ3 f y ^ 2, 0] := funext (baseTheta3_def f)

private theorem baseTheta4_eq (f : Jet2 → ℝ) :
    baseTheta4 f = omegaForm f ![invI7 f, invI4 f, 0, invJ3 f] := funext (baseTheta4_def f)

/-- Finite-order smoothness (`C^(k+2)`) at `z` of the base coframe `baseTheta1`–`baseTheta4` and
connection form `basePi0`. -/
theorem contDiffAt_baseTheta_and_pi0_nat {k : ℕ} {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ ((k + 7 : ℕ) : ℕ∞ω) f z) (hi3 : invI3 f z ≠ 0) :
    ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (baseTheta1 f) z ∧
    ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (baseTheta2 f) z ∧
    ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (baseTheta3 f) z ∧
    ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (baseTheta4 f) z ∧
    ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (basePi0 f) z := by
  have le_m {a b : ℕ} (hab : a ≤ b) : ((a : ℕ) : ℕ∞ω) ≤ ((b : ℕ) : ℕ∞ω) := by exact_mod_cast hab
  obtain ⟨h1, h2, _, hj3, h4, h5, _, h7, _, _, _, _, _, _, hQ⟩ :=
    contDiffAt_invariants_of_ne_nat (k := k) hf hi3
  have hf2 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) f z := hf.of_le (le_m (by omega))
  have h1_2 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invI1 f) z := h1.of_le (le_m (by omega))
  have h2_2 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invI2 f) z := h2.of_le (le_m (by omega))
  have hj3_2 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invJ3 f) z := hj3.of_le (le_m (by omega))
  have h4_2 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invI4 f) z := h4.of_le (le_m (by omega))
  have h5_2 : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (invI5 f) z := h5.of_le (le_m (by omega))
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  have hbc : ∀ m : Fin 4, ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (baseCoframe f m) z := fun m ↦ by
    have hc (j : Fin 4) : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (jet2CoordForm j) z := contDiffAt_const
    have hp : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) pCoord z := (contDiff_apply ℝ _ 2).contDiffAt
    have hq : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) qCoord z := (contDiff_apply ℝ _ 3).contDiffAt
    fin_cases m
    · exact (hc 1).sub (hp.smul (hc 0))
    · exact (hc 2).sub (hq.smul (hc 0))
    · exact (hc 3).sub (hf2.smul (hc 0))
    · exact hc 0
  have hof {A : Fin 4 → Jet2 → ℝ} (hA : ∀ m : Fin 4, ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (A m) z) :
      ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) (omegaForm f A) z := by
    have heq : omegaForm f A = fun y ↦ ∑ m : Fin 4, A m y • baseCoframe f m y := by
      funext y; simp [omegaForm]
    rw [heq]
    exact ContDiffAt.sum fun m _ ↦ (hA m).smul (hbc m)
  refine ⟨hof fun m ↦ ?_, hof fun m ↦ ?_, hof fun m ↦ ?_, hof fun m ↦ ?_, hof fun m ↦ ?_⟩
  · fin_cases m <;> exact contDiffAt_const
  · fin_cases m
    · exact h5_2
    · exact contDiffAt_const.div hj3_2 hj3ne
    · exact contDiffAt_const
    · exact contDiffAt_const
  · fin_cases m
    · exact ((h5_2.pow 2).div contDiffAt_const (by norm_num)).add
        (h2_2.div (contDiffAt_const.mul (hj3_2.pow 2))
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj3ne)))
    · exact (h5_2.div hj3_2 hj3ne).add
        (h1_2.div (contDiffAt_const.mul (hj3_2.pow 2))
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj3ne)))
    · exact contDiffAt_const.div (hj3_2.pow 2) (pow_ne_zero 2 hj3ne)
    · exact contDiffAt_const
  · fin_cases m
    · exact h7
    · exact h4_2
    · exact contDiffAt_const
    · exact hj3_2
  · fin_cases m
    · exact hQ
    · exact (h7.div hj3_2 hj3ne).sub (h4_2.mul h5_2)
    · exact contDiffAt_const
    · exact h5_2.neg.mul hj3_2

/-- Smoothness at `z` of the base coframe `baseTheta1`–`baseTheta4` and connection form
`basePi0` when `f` is `ContDiffAt ℝ ∞` and `I₃(f, z) ≠ 0`. -/
theorem contDiffAt_baseTheta_and_pi0 {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ ∞ f z) (hi3 : invI3 f z ≠ 0) :
    ContDiffAt ℝ ∞ (baseTheta1 f) z ∧ ContDiffAt ℝ ∞ (baseTheta2 f) z ∧
    ContDiffAt ℝ ∞ (baseTheta3 f) z ∧ ContDiffAt ℝ ∞ (baseTheta4 f) z ∧
    ContDiffAt ℝ ∞ (basePi0 f) z := by
  have hall := fun k : ℕ ↦ contDiffAt_baseTheta_and_pi0_nat (contDiffAt_infty.mp hf (k + 7)) hi3
  have hof : ∀ {g : Jet2 → Jet2 [⋀^Fin 1]→L[ℝ] ℝ},
      (∀ k : ℕ, ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) g z) → ContDiffAt ℝ ∞ g z := by
    intro g hg
    rw [contDiffAt_infty]
    intro m
    exact (hg m).of_le (by exact_mod_cast Nat.le_add_right m 2)
  exact ⟨hof fun k ↦ (hall k).1, hof fun k ↦ (hall k).2.1, hof fun k ↦ (hall k).2.2.1,
    hof fun k ↦ (hall k).2.2.2.1, hof fun k ↦ (hall k).2.2.2.2⟩

private theorem partialU_zero_fn (z : Jet2) : partialU (0 : Jet2 → ℝ) z = 0 := partialU_const 0 z
private theorem partialP_zero_fn (z : Jet2) : partialP (0 : Jet2 → ℝ) z = 0 := partialP_const 0 z
private theorem partialQ_zero_fn (z : Jet2) : partialQ (0 : Jet2 → ℝ) z = 0 := partialQ_const 0 z
private theorem totalDeriv_zero_fn (f : Jet2 → ℝ) (z : Jet2) :
    totalDeriv f (0 : Jet2 → ℝ) z = 0 := totalDeriv_const f 0 z
private theorem partialU_one_fn (z : Jet2) : partialU (1 : Jet2 → ℝ) z = 0 := partialU_const 1 z
private theorem partialP_one_fn (z : Jet2) : partialP (1 : Jet2 → ℝ) z = 0 := partialP_const 1 z
private theorem partialQ_one_fn (z : Jet2) : partialQ (1 : Jet2 → ℝ) z = 0 := partialQ_const 1 z
private theorem totalDeriv_one_fn (f : Jet2 → ℝ) (z : Jet2) :
    totalDeriv f (1 : Jet2 → ℝ) z = 0 := totalDeriv_const f 1 z

/-- First Maurer–Cartan equation on `Jet2` at finite regularity `C^7`:
$d\theta_0^1 = \pi_0 \wedge \theta_0^1 - \theta_0^2 \wedge \theta_0^4$. -/
theorem extDeriv_baseTheta1_nat {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ (7 : ℕ) f z) (hi3 : invI3 f z ≠ 0) (v w : Jet2) :
    extDeriv (baseTheta1 f) z ![v, w] =
      wedge11 (basePi0 f z) (baseTheta1 f z) v w -
        wedge11 (baseTheta2 f z) (baseTheta4 f z) v w := by
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  have hf_d : DifferentiableAt ℝ f z := hf.differentiableAt (by decide)
  rw [baseTheta1_eq, extDeriv_omegaForm_apply hf_d (fun m ↦ by
    fin_cases m <;>
      exact differentiableAt_const (𝕜 := ℝ) (E := Jet2) (F := ℝ) _)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, partialU_zero_fn, partialP_zero_fn, partialQ_zero_fn,
    totalDeriv_zero_fn, partialP_one_fn, partialQ_one_fn, totalDeriv_one_fn]
  simp only [wedge11_def, basePi0_def, baseTheta2_def, baseTheta4_def, omegaForm_apply,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.one_apply, Pi.zero_apply]
  field_simp
  ring

/-- First Maurer–Cartan equation on `Jet2`: $d\theta_0^1 = \pi_0 \wedge \theta_0^1 -
\theta_0^2 \wedge \theta_0^4$ (unconditionally for any smooth $f$ with $I_3 \neq 0$). -/
theorem extDeriv_baseTheta1 {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ ∞ f z) (hi3 : invI3 f z ≠ 0) (v w : Jet2) :
    extDeriv (baseTheta1 f) z ![v, w] =
      wedge11 (basePi0 f z) (baseTheta1 f z) v w -
        wedge11 (baseTheta2 f z) (baseTheta4 f z) v w :=
  extDeriv_baseTheta1_nat (contDiffAt_infty.mp hf 7) hi3 v w

/-- Second Maurer–Cartan equation on `Jet2` at finite regularity `C^7`:
$d\theta_0^2 = \pi_0 \wedge \theta_0^2 - \frac{K}{2} \theta_0^1 \wedge \theta_0^4 -
\theta_0^3 \wedge \theta_0^4$. -/
theorem extDeriv_baseTheta2_nat {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ (7 : ℕ) f z) (hi3 : invI3 f z ≠ 0) (v w : Jet2) :
    extDeriv (baseTheta2 f) z ![v, w] =
      wedge11 (basePi0 f z) (baseTheta2 f z) v w -
        (invK f z / 2) * wedge11 (baseTheta1 f z) (baseTheta4 f z) v w -
        wedge11 (baseTheta3 f z) (baseTheta4 f z) v w := by
  obtain ⟨_, _, _, hj3, _, h5, _, _, _, _, _, _, _, _, _⟩ :=
    contDiffAt_invariants_of_ne_nat (k := 0) hf hi3
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  have hf_d : DifferentiableAt ℝ f z := hf.differentiableAt (by decide)
  have hj3_d : DifferentiableAt ℝ (invJ3 f) z := hj3.differentiableAt (by decide)
  have h5_d : DifferentiableAt ℝ (invI5 f) z := h5.differentiableAt (by decide)
  have hinv_d : DifferentiableAt ℝ (fun y ↦ 1 / invJ3 f y) z :=
    diffAt_div (differentiableAt_const _) hj3_d hj3ne
  rw [baseTheta2_eq, extDeriv_omegaForm_apply hf_d (fun m ↦ by
    fin_cases m
    · exact h5_d
    · exact hinv_d
    · exact differentiableAt_const (𝕜 := ℝ) (E := Jet2) (F := ℝ) _
    · exact differentiableAt_const (𝕜 := ℝ) (E := Jet2) (F := ℝ) _)]
  have hu_inv : partialU (fun y ↦ 1 / invJ3 f y) z = -partialU (invJ3 f) z / invJ3 f z ^ 2 := by
    rw [partialU_def, jet2Partial_div_at (differentiableAt_const _) hj3_d hj3ne,
      jet2Partial_const, ← partialU_def]; ring
  have hq_inv : partialQ (fun y ↦ 1 / invJ3 f y) z = -invI4 f z / invJ3 f z ^ 2 := by
    rw [partialQ_def, jet2Partial_div_at (differentiableAt_const _) hj3_d hj3ne,
      jet2Partial_const, ← partialQ_def, ← invI4_def]; ring
  have htd_inv : totalDeriv f (fun y ↦ 1 / invJ3 f y) z =
      -invI5 f z + invI1 f z / (3 * invJ3 f z) := by
    rw [totalDeriv_div_at (differentiableAt_const _) hj3_d hj3ne, totalDeriv_const,
      totalDeriv_invJ3_eq hj3ne]
    field_simp; ring
  have hk_eq : invK f z =
      2 * totalDeriv f (invI5 f) z / invJ3 f z - invI2 f z / invJ3 f z ^ 2 + invI5 f z ^ 2 := by
    rw [invK_def, invI9_def]; field_simp
  have hq_eq : invQ f z = -(invI1 f z * invI7 f z +
      3 * invJ3 f z ^ 2 * partialP (invI5 f) z + 3 * partialU (invJ3 f) z -
      3 * invJ3 f z * invI4 f z * totalDeriv f (invI5 f) z) / (3 * invJ3 f z) := invQ_def f z
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, partialU_zero_fn, partialP_zero_fn, partialQ_zero_fn,
    totalDeriv_zero_fn, hu_inv, hq_inv, htd_inv, partialQ_invI5_eq hj3ne]
  simp only [wedge11_def, basePi0_def, baseTheta1_def, baseTheta3_def, baseTheta4_def,
    omegaForm_apply, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Pi.one_apply, Pi.zero_apply, hk_eq, hq_eq]
  field_simp
  ring

/-- Second Maurer–Cartan equation on `Jet2`: $d\theta_0^2 = \pi_0 \wedge \theta_0^2 -
\frac{K}{2} \theta_0^1 \wedge \theta_0^4 - \theta_0^3 \wedge \theta_0^4$. -/
theorem extDeriv_baseTheta2 {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ ∞ f z) (hi3 : invI3 f z ≠ 0) (v w : Jet2) :
    extDeriv (baseTheta2 f) z ![v, w] =
      wedge11 (basePi0 f z) (baseTheta2 f z) v w -
        (invK f z / 2) * wedge11 (baseTheta1 f z) (baseTheta4 f z) v w -
        wedge11 (baseTheta3 f z) (baseTheta4 f z) v w :=
  extDeriv_baseTheta2_nat (contDiffAt_infty.mp hf 7) hi3 v w

/-- Fourth Maurer–Cartan equation on `Jet2` at finite regularity `C^7`: $d\theta_0^4 = 0$ when
$I_6, I_8$ vanish on `𝓝 z` and $I_{10}(z) = I_{11}(z) = 0$. -/
theorem extDeriv_baseTheta4_nat {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ (7 : ℕ) f z) (hi3 : invI3 f z ≠ 0)
    (hi6 : invI6 f =ᶠ[𝓝 z] 0) (hi8 : invI8 f =ᶠ[𝓝 z] 0)
    (hi10 : invI10 f z = 0) (hi11 : invI11 f z = 0) :
    extDeriv (baseTheta4 f) z = 0 := by
  obtain ⟨_, _, _, hj3, h4, _, _, h7, _, _, _, _, _, _, _⟩ :=
    contDiffAt_invariants_of_ne_nat (k := 0) hf hi3
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  have hf_d : DifferentiableAt ℝ f z := hf.differentiableAt (by decide)
  have hi6_z : invI6 f z = 0 := hi6.self_of_nhds
  have hi8_z : invI8 f z = 0 := hi8.self_of_nhds
  have hq6_z : partialQ (invI6 f) z = 0 := by
    rw [partialQ_def, jet2Partial_congr_nhds_jet (i := 3) hi6, jet2Partial_zero]
  have htd8_z : totalDeriv f (invI8 f) z = 0 := by
    rw [totalDeriv_congr_nhds hi8, totalDeriv_zero]
  have hq7 : partialQ (invI7 f) z = 0 := by
    rw [partialQ_invI7_eq_nat hf hi3, hq6_z, htd8_z, hi8_z]; ring
  have hq4 : partialQ (invI4 f) z = 0 := by rwa [← invI8_def]
  have hup : partialU (invI4 f) z - partialP (invI7 f) z = 0 := by
    have he := invI10_eq_nat hf hi3
    simp only [hi10, hi11, mul_zero, zero_add] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hj3ne
  have h11' : partialU (invJ3 f) z - totalDeriv f (invI7 f) z = 0 := by rwa [← invI11_def]
  have hjp : partialP (invJ3 f) z - totalDeriv f (invI4 f) z - invI7 f z = 0 := by
    have he := invI7_eq_invI6_add_nat hf hi3
    rw [hi6_z] at he
    linarith
  ext u
  have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  rw [hu, baseTheta4_eq, extDeriv_omegaForm_apply hf_d (fun m ↦ by
    fin_cases m
    · exact h7.differentiableAt (by decide)
    · exact h4.differentiableAt (by decide)
    · exact differentiableAt_const (𝕜 := ℝ) (E := Jet2) (F := ℝ) _
    · exact hj3.differentiableAt (by decide))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, partialU_zero_fn, partialP_zero_fn,
    sub_zero, zero_sub, zero_mul, hq7, hq4, hup, h11', hjp]
  simp [invI4_def]

/-- Fourth Maurer–Cartan equation on `Jet2`: $d\theta_0^4 = 0$ when
$I_6, I_8$ vanish on `𝓝 z` and $I_{10}(z) = I_{11}(z) = 0$. -/
theorem extDeriv_baseTheta4 {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ ∞ f z) (hi3 : invI3 f z ≠ 0)
    (hi6 : invI6 f =ᶠ[𝓝 z] 0) (hi8 : invI8 f =ᶠ[𝓝 z] 0)
    (hi10 : invI10 f z = 0) (hi11 : invI11 f z = 0) :
    extDeriv (baseTheta4 f) z = 0 :=
  extDeriv_baseTheta4_nat (contDiffAt_infty.mp hf 7) hi3 hi6 hi8 hi10 hi11

private theorem partialQ_invI6_diff_02 {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ (7 : ℕ) f z) (hi3 : invI3 f z ≠ 0) :
    2 * invJ3 f z ^ 3 *
      (partialU (fun y ↦ 1 / invJ3 f y ^ 2) z -
        partialQ (fun y ↦ invI5 f y ^ 2 / 2 + invI2 f y / (2 * invJ3 f y ^ 2)) z -
        invQ f z / invJ3 f z ^ 2) =
      -totalDeriv f (invI6 f) z + 3 * invJ3 f z * invI5 f z * invI6 f z := by
  obtain ⟨h1, h2, h3, hj3, h4, h5, _, _, _, _, _, _, _, _, _⟩ :=
    contDiffAt_invariants_of_ne_nat (k := 0) hf hi3
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  have hf_d : DifferentiableAt ℝ f z := hf.differentiableAt (by decide)
  have h1_d : DifferentiableAt ℝ (invI1 f) z := h1.differentiableAt (by decide)
  have h2_d : DifferentiableAt ℝ (invI2 f) z := h2.differentiableAt (by decide)
  have hj3_d : DifferentiableAt ℝ (invJ3 f) z := hj3.differentiableAt (by decide)
  have h4_d : DifferentiableAt ℝ (invI4 f) z := h4.differentiableAt (by decide)
  have h5_d : DifferentiableAt ℝ (invI5 f) z := h5.differentiableAt (by decide)
  have h2j3_ne : 2 * invJ3 f z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hj3ne)
  have hu_c : partialU (fun y ↦ 1 / invJ3 f y ^ 2) z =
      -2 * partialU (invJ3 f) z / invJ3 f z ^ 3 := by
    rw [partialU_def, jet2Partial_div_at (differentiableAt_const _) (hj3_d.fun_pow 2)
      (pow_ne_zero 2 hj3ne), jet2Partial_const, jet2Partial_pow_at hj3_d 2, ← partialU_def]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp; ring
  have hq_a : partialQ (fun y ↦ invI5 f y ^ 2 / 2 + invI2 f y / (2 * invJ3 f y ^ 2)) z =
      -invI5 f z * invI7 f z / invJ3 f z ^ 2 +
      partialQ (invI2 f) z / (2 * invJ3 f z ^ 2) - invI2 f z * invI4 f z / invJ3 f z ^ 3 := by
    have hq52 : partialQ (fun y ↦ invI5 f y ^ 2 / 2) z =
        -invI5 f z * invI7 f z / invJ3 f z ^ 2 := by
      rw [partialQ_def,
        jet2Partial_div_at (h5_d.fun_pow 2) (differentiableAt_const _) (by norm_num),
        jet2Partial_const, jet2Partial_pow_at h5_d 2, ← partialQ_def, partialQ_invI5_eq hj3ne]
      simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
      field_simp; ring
    have hq2j : partialQ (fun y ↦ invI2 f y / (2 * invJ3 f y ^ 2)) z =
        partialQ (invI2 f) z / (2 * invJ3 f z ^ 2) - invI2 f z * invI4 f z / invJ3 f z ^ 3 := by
      rw [partialQ_def, jet2Partial_div_at h2_d ((hj3_d.fun_pow 2).const_mul 2) h2j3_ne,
        jet2Partial_const_mul, jet2Partial_pow_at hj3_d 2, ← partialQ_def, ← partialQ_def,
        ← invI4_def]
      simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
      field_simp
    rw [partialQ_def, jet2Partial_add
        (diffAt_partial (diffAt_div (h5_d.fun_pow 2) (differentiableAt_const _) (by norm_num)) 3)
        (diffAt_partial (diffAt_div h2_d ((hj3_d.fun_pow 2).const_mul 2) h2j3_ne) 3),
      ← partialQ_def, ← partialQ_def, hq52, hq2j]; ring
  have hp_5 : partialP (invI5 f) z =
      (-4 * invJ3 f z * invI5 f z * partialP (invJ3 f) z +
        (2 / 3) * partialP (invI1 f) z * invJ3 f z +
        (2 / 3) * invI1 f z * partialP (invJ3 f) z + 2 * totalDeriv f (partialP (invJ3 f)) z +
        2 * partialU (invJ3 f) z + 2 * partialP f z * invI4 f z) / (2 * invJ3 f z ^ 2) := by
    have hrel : (fun y ↦ 3 * invJ3 f y ^ 2 * invI5 f y) =ᶠ[𝓝 z]
        fun y ↦ invI1 f y * invJ3 f y + 3 * totalDeriv f (invJ3 f) y := by
      filter_upwards [h3.continuousAt.eventually_ne hi3] with y hy3
      have hj3y : invJ3 f y ≠ 0 := (invJ3_ne_zero_iff f y).mpr hy3
      rw [invI5_def]; field_simp
    have htdj_c : ContDiffAt ℝ (3 : ℕ) (totalDeriv f (invJ3 f)) z :=
      contDiffAt_totalDeriv_nat (k := 3) (hf.of_le (by decide)) hj3
    have htdj_d := htdj_c.differentiableAt (by decide)
    have hdl := jet2Partial_congr_nhds_jet (i := 2) hrel
    rw [jet2Partial_mul (diffAt_partial ((hj3_d.fun_pow 2).const_mul 3) 2) (diffAt_partial h5_d 2),
      jet2Partial_const_mul, jet2Partial_pow_at hj3_d 2,
      jet2Partial_add (diffAt_partial (h1_d.fun_mul hj3_d) 2)
        (diffAt_partial (htdj_d.const_mul 3) 2),
      jet2Partial_mul (diffAt_partial h1_d 2) (diffAt_partial hj3_d 2),
      jet2Partial_const_mul, ← partialP_def, ← partialP_def, ← partialP_def, ← partialP_def,
      partialP_totalDeriv_two hf_d (hj3.of_le (by decide)), ← invI4_def] at hdl
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at hdl
    field_simp
    linear_combination 2 * hdl
  have htd6 : totalDeriv f (invI6 f) z =
      (2 / 3) * (totalDeriv f (invI4 f) z * invI1 f z + invI4 f z * totalDeriv f (invI1 f) z) -
      (1 / 3) * (totalDeriv f (partialQ (invI1 f)) z * invJ3 f z +
        partialQ (invI1 f) z * totalDeriv f (invJ3 f) z) -
      2 * totalDeriv f (partialP (invJ3 f)) z +
      2 * (totalDeriv f (invJ3 f) z * invI4 f z * invI5 f z +
        invJ3 f z * totalDeriv f (invI4 f) z * invI5 f z +
        invJ3 f z * invI4 f z * totalDeriv f (invI5 f) z) := by
    have h6_eq : invI6 f = fun y ↦ (2 / 3) * invI4 f y * invI1 f y -
        (1 / 3) * partialQ (invI1 f) y * invJ3 f y - 2 * partialP (invJ3 f) y +
        2 * invJ3 f y * invI4 f y * invI5 f y := by
      funext y; rw [invI6_def]
    have hq1_d : DifferentiableAt ℝ (partialQ (invI1 f)) z :=
      (contDiffAt_jet2Partial_nat (k := 5) h1 3).differentiableAt (by decide)
    have hpj_d : DifferentiableAt ℝ (partialP (invJ3 f)) z :=
      (contDiffAt_jet2Partial_nat (k := 3) hj3 2).differentiableAt (by decide)
    have ht1_d := (h4_d.const_mul (2 / 3)).fun_mul h1_d
    have ht2_d := (hq1_d.const_mul (1 / 3)).fun_mul hj3_d
    have ht3_d := hpj_d.const_mul 2
    have ht4_d := ((hj3_d.const_mul 2).fun_mul h4_d).fun_mul h5_d
    rw [h6_eq,
      totalDeriv_add_at ((ht1_d.fun_sub ht2_d).fun_sub ht3_d) ht4_d,
      totalDeriv_sub_at (ht1_d.fun_sub ht2_d) ht3_d,
      totalDeriv_sub_at ht1_d ht2_d,
      totalDeriv_mul_at (h4_d.const_mul (2 / 3)) h1_d, totalDeriv_const_mul_at,
      totalDeriv_mul_at (hq1_d.const_mul (1 / 3)) hj3_d, totalDeriv_const_mul_at,
      totalDeriv_const_mul_at,
      totalDeriv_mul_at ((hj3_d.const_mul 2).fun_mul h4_d) h5_d,
      totalDeriv_mul_at (hj3_d.const_mul 2) h4_d, totalDeriv_const_mul_at]
    ring
  rw [hu_c, hq_a, partialQ_invI2_nat hf hi3, invQ_def, hp_5, partialP_f_eq (f := f) (z := z),
    invI7_eq_invI6_add_nat hf hi3, htd6, totalDeriv_invJ3_eq hj3ne, invI6_def]
  field_simp
  ring

private theorem extDeriv_baseTheta3_coeff_01_val {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ (7 : ℕ) f z) (hi3 : invI3 f z ≠ 0) (hi6 : invI6 f z = 0) :
    partialU (fun y ↦ invI5 f y / invJ3 f y + invI1 f y / (3 * invJ3 f y ^ 2)) z -
      partialP (fun y ↦ invI5 f y ^ 2 / 2 + invI2 f y / (2 * invJ3 f y ^ 2)) z -
      (invQ f z * (invI5 f z / invJ3 f z + invI1 f z / (3 * invJ3 f z ^ 2)) -
        (invI7 f z / invJ3 f z - invI4 f z * invI5 f z) *
          (invI5 f z ^ 2 / 2 + invI2 f z / (2 * invJ3 f z ^ 2)) +
        invI4 f z - (invK f z / 2) * (invI5 f z * invI4 f z - invI7 f z / invJ3 f z)) =
      invI12 f z / (18 * invJ3 f z ^ 3) := by
  obtain ⟨h1, h2, _, hj3, _, h5, _, _, _, _, _, _, _, _, _⟩ :=
    contDiffAt_invariants_of_ne_nat (k := 0) hf hi3
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  have h1_d : DifferentiableAt ℝ (invI1 f) z := h1.differentiableAt (by decide)
  have h2_d : DifferentiableAt ℝ (invI2 f) z := h2.differentiableAt (by decide)
  have hj3_d : DifferentiableAt ℝ (invJ3 f) z := hj3.differentiableAt (by decide)
  have h5_d : DifferentiableAt ℝ (invI5 f) z := h5.differentiableAt (by decide)
  have h2j3_ne : 2 * invJ3 f z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hj3ne)
  have h3j3_ne : 3 * invJ3 f z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hj3ne)
  have hu13 : partialU (fun y ↦ invI1 f y / invJ3 f y) z =
      (partialU (invI1 f) z * invJ3 f z - invI1 f z * partialU (invJ3 f) z) / invJ3 f z ^ 2 := by
    rw [partialU_def, jet2Partial_div_at h1_d hj3_d hj3ne, partialU_def, partialU_def]
  have hu_b : partialU (fun y ↦ invI5 f y / invJ3 f y + invI1 f y / (3 * invJ3 f y ^ 2)) z =
      (partialU (invI5 f) z * invJ3 f z - invI5 f z * partialU (invJ3 f) z) / invJ3 f z ^ 2 +
      (partialU (invI1 f) z * (3 * invJ3 f z ^ 2) -
        invI1 f z * (3 * (2 * invJ3 f z * partialU (invJ3 f) z))) / (3 * invJ3 f z ^ 2) ^ 2 := by
    rw [partialU_def, jet2Partial_add (diffAt_partial (diffAt_div h5_d hj3_d hj3ne) 1)
      (diffAt_partial (diffAt_div h1_d ((hj3_d.fun_pow 2).const_mul 3) h3j3_ne) 1),
      jet2Partial_div_at h5_d hj3_d hj3ne,
      jet2Partial_div_at h1_d ((hj3_d.fun_pow 2).const_mul 3) h3j3_ne,
      jet2Partial_const_mul, jet2Partial_pow_at hj3_d 2,
      ← partialU_def, ← partialU_def, ← partialU_def]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  have hp_a : partialP (fun y ↦ invI5 f y ^ 2 / 2 + invI2 f y / (2 * invJ3 f y ^ 2)) z =
      invI5 f z * partialP (invI5 f) z +
      (partialP (invI2 f) z * (2 * invJ3 f z ^ 2) -
        invI2 f z * (2 * (2 * invJ3 f z * partialP (invJ3 f) z))) / (2 * invJ3 f z ^ 2) ^ 2 := by
    have hp52 : partialP (fun y ↦ invI5 f y ^ 2 / 2) z = invI5 f z * partialP (invI5 f) z := by
      rw [partialP_def,
        jet2Partial_div_at (h5_d.fun_pow 2) (differentiableAt_const _) (by norm_num),
        jet2Partial_const, jet2Partial_pow_at h5_d 2, ← partialP_def]
      simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
      ring
    have hp2j : partialP (fun y ↦ invI2 f y / (2 * invJ3 f y ^ 2)) z =
        (partialP (invI2 f) z * (2 * invJ3 f z ^ 2) -
          invI2 f z * (2 * (2 * invJ3 f z * partialP (invJ3 f) z))) / (2 * invJ3 f z ^ 2) ^ 2 := by
      rw [partialP_def, jet2Partial_div_at h2_d ((hj3_d.fun_pow 2).const_mul 2) h2j3_ne,
        jet2Partial_const_mul, jet2Partial_pow_at hj3_d 2, ← partialP_def, ← partialP_def]
      simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    rw [partialP_def, jet2Partial_add
        (diffAt_partial (diffAt_div (h5_d.fun_pow 2) (differentiableAt_const _) (by norm_num)) 2)
        (diffAt_partial (diffAt_div h2_d ((hj3_d.fun_pow 2).const_mul 2) h2j3_ne) 2),
      ← partialP_def, ← partialP_def, hp52, hp2j]
  have h7' : partialP (invJ3 f) z = invI7 f z + totalDeriv f (invI4 f) z := by
    have he := invI7_eq_invI6_add_nat hf hi3
    rw [hi6] at he; linarith
  have hk_eq : invK f z =
      2 * totalDeriv f (invI5 f) z / invJ3 f z - invI2 f z / invJ3 f z ^ 2 + invI5 f z ^ 2 := by
    rw [invK_def, invI9_def]; field_simp
  rw [invI12_def, hu13, hu_b, hp_a, h7', hk_eq, invQ_def]
  field_simp
  ring

private theorem extDeriv_baseTheta3_coeff_01 {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ (7 : ℕ) f z) (hi3 : invI3 f z ≠ 0)
    (hi6 : invI6 f z = 0) (hi12 : invI12 f z = 0) :
    partialU (fun y ↦ invI5 f y / invJ3 f y + invI1 f y / (3 * invJ3 f y ^ 2)) z -
      partialP (fun y ↦ invI5 f y ^ 2 / 2 + invI2 f y / (2 * invJ3 f y ^ 2)) z -
      (invQ f z * (invI5 f z / invJ3 f z + invI1 f z / (3 * invJ3 f z ^ 2)) -
        (invI7 f z / invJ3 f z - invI4 f z * invI5 f z) *
          (invI5 f z ^ 2 / 2 + invI2 f z / (2 * invJ3 f z ^ 2)) +
        invI4 f z - (invK f z / 2) * (invI5 f z * invI4 f z - invI7 f z / invJ3 f z)) = 0 := by
  rw [extDeriv_baseTheta3_coeff_01_val hf hi3 hi6, hi12, zero_div]

private theorem extDeriv_baseTheta3_coeff_12 {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ (7 : ℕ) f z) (hi3 : invI3 f z ≠ 0) (hi6 : invI6 f z = 0) :
    partialP (fun y ↦ 1 / invJ3 f y ^ 2) z -
      partialQ (fun y ↦ invI5 f y / invJ3 f y + invI1 f y / (3 * invJ3 f y ^ 2)) z -
      (invI7 f z / invJ3 f z - invI4 f z * invI5 f z) / invJ3 f z ^ 2 = 0 := by
  obtain ⟨h1, _, _, hj3, _, h5, _, _, _, _, _, _, _, _, _⟩ :=
    contDiffAt_invariants_of_ne_nat (k := 0) hf hi3
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  have h1_d : DifferentiableAt ℝ (invI1 f) z := h1.differentiableAt (by decide)
  have hj3_d : DifferentiableAt ℝ (invJ3 f) z := hj3.differentiableAt (by decide)
  have h5_d : DifferentiableAt ℝ (invI5 f) z := h5.differentiableAt (by decide)
  have h3j3_ne : 3 * invJ3 f z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hj3ne)
  have hp_c : partialP (fun y ↦ 1 / invJ3 f y ^ 2) z =
      -2 * partialP (invJ3 f) z / invJ3 f z ^ 3 := by
    rw [partialP_def, jet2Partial_div_at (differentiableAt_const _) (hj3_d.fun_pow 2)
      (pow_ne_zero 2 hj3ne), jet2Partial_const, jet2Partial_pow_at hj3_d 2, ← partialP_def]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp; ring
  have hq_b : partialQ (fun y ↦ invI5 f y / invJ3 f y + invI1 f y / (3 * invJ3 f y ^ 2)) z =
      (-invI7 f z / invJ3 f z ^ 2 * invJ3 f z - invI5 f z * invI4 f z) / invJ3 f z ^ 2 +
      (partialQ (invI1 f) z * (3 * invJ3 f z ^ 2) -
        invI1 f z * (3 * (2 * invJ3 f z * invI4 f z))) / (3 * invJ3 f z ^ 2) ^ 2 := by
    rw [partialQ_def, jet2Partial_add (diffAt_partial (diffAt_div h5_d hj3_d hj3ne) 3)
      (diffAt_partial (diffAt_div h1_d ((hj3_d.fun_pow 2).const_mul 3) h3j3_ne) 3),
      jet2Partial_div_at h5_d hj3_d hj3ne,
      jet2Partial_div_at h1_d ((hj3_d.fun_pow 2).const_mul 3) h3j3_ne,
      jet2Partial_const_mul, jet2Partial_pow_at hj3_d 2,
      ← partialQ_def, ← partialQ_def, ← partialQ_def, partialQ_invI5_eq hj3ne, ← invI4_def]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [hp_c, hq_b]
  have h6' : (2 / 3) * invI4 f z * invI1 f z - (1 / 3) * partialQ (invI1 f) z * invJ3 f z -
      2 * partialP (invJ3 f) z + 2 * invJ3 f z * invI4 f z * invI5 f z = 0 := by
    rwa [← invI6_def]
  field_simp
  linear_combination 3 * h6'

private theorem extDeriv_baseTheta3_coeff_03 {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ (7 : ℕ) f z) (hi3 : invI3 f z ≠ 0) :
    -totalDeriv f (fun y ↦ invI5 f y ^ 2 / 2 + invI2 f y / (2 * invJ3 f y ^ 2)) z -
      (1 / invJ3 f z ^ 2) * partialU f z =
      invI5 f z * invJ3 f z * (invI5 f z ^ 2 / 2 + invI2 f z / (2 * invJ3 f z ^ 2)) +
        invJ3 f z - (invK f z / 2) * (invI5 f z * invJ3 f z) := by
  obtain ⟨_, h2, _, hj3, _, h5, _, _, _, _, _, _, _, _, _⟩ :=
    contDiffAt_invariants_of_ne_nat (k := 0) hf hi3
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  have h2_d : DifferentiableAt ℝ (invI2 f) z := h2.differentiableAt (by decide)
  have hj3_d : DifferentiableAt ℝ (invJ3 f) z := hj3.differentiableAt (by decide)
  have h5_d : DifferentiableAt ℝ (invI5 f) z := h5.differentiableAt (by decide)
  have h2j3_ne : 2 * invJ3 f z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hj3ne)
  have htd52 : totalDeriv f (fun y ↦ invI5 f y ^ 2 / 2) z =
      invI5 f z * totalDeriv f (invI5 f) z := by
    rw [totalDeriv_div_at (h5_d.fun_pow 2) (differentiableAt_const _) (by norm_num),
      totalDeriv_const, totalDeriv_pow_at h5_d 2]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring
  have htd2j : totalDeriv f (fun y ↦ invI2 f y / (2 * invJ3 f y ^ 2)) z =
      (totalDeriv f (invI2 f) z * (2 * invJ3 f z ^ 2) -
        invI2 f z * (2 * (2 * invJ3 f z * totalDeriv f (invJ3 f) z))) /
        (2 * invJ3 f z ^ 2) ^ 2 := by
    rw [totalDeriv_div_at h2_d ((hj3_d.fun_pow 2).const_mul 2) h2j3_ne,
      totalDeriv_const_mul_at, totalDeriv_pow_at hj3_d 2]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  have htd_a : totalDeriv f (fun y ↦ invI5 f y ^ 2 / 2 + invI2 f y / (2 * invJ3 f y ^ 2)) z =
      invI5 f z * totalDeriv f (invI5 f) z +
      (totalDeriv f (invI2 f) z * (2 * invJ3 f z ^ 2) -
        invI2 f z * (2 * (2 * invJ3 f z * totalDeriv f (invJ3 f) z))) /
        (2 * invJ3 f z ^ 2) ^ 2 := by
    rw [totalDeriv_add_at (diffAt_div (h5_d.fun_pow 2) (differentiableAt_const _) (by norm_num))
      (diffAt_div h2_d ((hj3_d.fun_pow 2).const_mul 2) h2j3_ne), htd52, htd2j]
  have hk_eq : invK f z =
      2 * totalDeriv f (invI5 f) z / invJ3 f z - invI2 f z / invJ3 f z ^ 2 + invI5 f z ^ 2 := by
    rw [invK_def, invI9_def]; field_simp
  rw [htd_a, partialU_f_eq, totalDeriv_invJ3_eq hj3ne, hk_eq]
  field_simp
  ring

private theorem extDeriv_baseTheta3_coeff_13 {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ (7 : ℕ) f z) (hi3 : invI3 f z ≠ 0) :
    -totalDeriv f (fun y ↦ invI5 f y / invJ3 f y + invI1 f y / (3 * invJ3 f y ^ 2)) z -
      (invI5 f z ^ 2 / 2 + invI2 f z / (2 * invJ3 f z ^ 2)) -
      (1 / invJ3 f z ^ 2) * partialP f z =
      invI5 f z * invJ3 f z * (invI5 f z / invJ3 f z + invI1 f z / (3 * invJ3 f z ^ 2)) -
        invK f z / 2 := by
  obtain ⟨h1, _, _, hj3, _, h5, _, _, _, _, _, _, _, _, _⟩ :=
    contDiffAt_invariants_of_ne_nat (k := 0) hf hi3
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  have h1_d : DifferentiableAt ℝ (invI1 f) z := h1.differentiableAt (by decide)
  have hj3_d : DifferentiableAt ℝ (invJ3 f) z := hj3.differentiableAt (by decide)
  have h5_d : DifferentiableAt ℝ (invI5 f) z := h5.differentiableAt (by decide)
  have h3j3_ne : 3 * invJ3 f z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hj3ne)
  have htd_b : totalDeriv f (fun y ↦ invI5 f y / invJ3 f y + invI1 f y / (3 * invJ3 f y ^ 2)) z =
      (totalDeriv f (invI5 f) z * invJ3 f z - invI5 f z * totalDeriv f (invJ3 f) z) /
        invJ3 f z ^ 2 +
      (totalDeriv f (invI1 f) z * (3 * invJ3 f z ^ 2) -
        invI1 f z * (3 * (2 * invJ3 f z * totalDeriv f (invJ3 f) z))) /
        (3 * invJ3 f z ^ 2) ^ 2 := by
    rw [totalDeriv_add_at (diffAt_div h5_d hj3_d hj3ne)
      (diffAt_div h1_d ((hj3_d.fun_pow 2).const_mul 3) h3j3_ne),
      totalDeriv_div_at h5_d hj3_d hj3ne,
      totalDeriv_div_at h1_d ((hj3_d.fun_pow 2).const_mul 3) h3j3_ne,
      totalDeriv_const_mul_at, totalDeriv_pow_at hj3_d 2]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  have hk_eq : invK f z =
      2 * totalDeriv f (invI5 f) z / invJ3 f z - invI2 f z / invJ3 f z ^ 2 + invI5 f z ^ 2 := by
    rw [invK_def, invI9_def]; field_simp
  rw [htd_b, partialP_f_eq (f := f) (z := z), totalDeriv_invJ3_eq hj3ne, hk_eq]
  field_simp
  ring

private theorem extDeriv_baseTheta3_coeff_23 {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ (7 : ℕ) f z) (hi3 : invI3 f z ≠ 0) :
    -totalDeriv f (fun y ↦ 1 / invJ3 f y ^ 2) z -
      (invI5 f z / invJ3 f z + invI1 f z / (3 * invJ3 f z ^ 2)) -
      (1 / invJ3 f z ^ 2) * partialQ f z =
      invI5 f z * invJ3 f z * (1 / invJ3 f z ^ 2) := by
  obtain ⟨_, _, _, hj3, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    contDiffAt_invariants_of_ne_nat (k := 0) hf hi3
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  have hj3_d : DifferentiableAt ℝ (invJ3 f) z := hj3.differentiableAt (by decide)
  have htd_c : totalDeriv f (fun y ↦ 1 / invJ3 f y ^ 2) z =
      -2 * totalDeriv f (invJ3 f) z / invJ3 f z ^ 3 := by
    rw [totalDeriv_div_at (differentiableAt_const _) (hj3_d.fun_pow 2) (pow_ne_zero 2 hj3ne),
      totalDeriv_const, totalDeriv_pow_at hj3_d 2]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp; ring
  rw [htd_c, partialQ_invI1_fderiv, totalDeriv_invJ3_eq hj3ne]
  field_simp
  ring

private theorem baseTheta3_coeff_diffAt {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ (7 : ℕ) f z) (hi3 : invI3 f z ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ invI5 f y ^ 2 / 2 + invI2 f y / (2 * invJ3 f y ^ 2)) z ∧
    DifferentiableAt ℝ (fun y ↦ invI5 f y / invJ3 f y + invI1 f y / (3 * invJ3 f y ^ 2)) z ∧
    DifferentiableAt ℝ (fun y ↦ 1 / invJ3 f y ^ 2) z := by
  obtain ⟨h1, h2, _, hj3, _, h5, _, _, _, _, _, _, _, _, _⟩ :=
    contDiffAt_invariants_of_ne_nat (k := 0) hf hi3
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  have h1_d : DifferentiableAt ℝ (invI1 f) z := h1.differentiableAt (by decide)
  have h2_d : DifferentiableAt ℝ (invI2 f) z := h2.differentiableAt (by decide)
  have hj3_d : DifferentiableAt ℝ (invJ3 f) z := hj3.differentiableAt (by decide)
  have h5_d : DifferentiableAt ℝ (invI5 f) z := h5.differentiableAt (by decide)
  have h2j3_ne : 2 * invJ3 f z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hj3ne)
  have h3j3_ne : 3 * invJ3 f z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hj3ne)
  refine ⟨?_, ?_, ?_⟩
  · exact (diffAt_div (h5_d.fun_pow 2) (differentiableAt_const _) (by norm_num)).fun_add
      (diffAt_div h2_d ((hj3_d.fun_pow 2).const_mul 2) h2j3_ne)
  · exact (diffAt_div h5_d hj3_d hj3ne).fun_add
      (diffAt_div h1_d ((hj3_d.fun_pow 2).const_mul 3) h3j3_ne)
  · exact diffAt_div (differentiableAt_const _) (hj3_d.fun_pow 2) (pow_ne_zero 2 hj3ne)

/-- Third Maurer–Cartan equation on `Jet2` at finite regularity `C^7`:
$d\theta_0^3 = \pi_0 \wedge \theta_0^3 + \theta_0^1 \wedge \theta_0^4 -
\frac{K}{2} \theta_0^2 \wedge \theta_0^4$ when $I_6$ vanishes on `𝓝 z` and $I_{12}(z) = 0$. -/
theorem extDeriv_baseTheta3_nat {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ (7 : ℕ) f z) (hi3 : invI3 f z ≠ 0)
    (hi6 : invI6 f =ᶠ[𝓝 z] 0) (hi12 : invI12 f z = 0) (v w : Jet2) :
    extDeriv (baseTheta3 f) z ![v, w] =
      wedge11 (basePi0 f z) (baseTheta3 f z) v w +
        wedge11 (baseTheta1 f z) (baseTheta4 f z) v w -
        (invK f z / 2) * wedge11 (baseTheta2 f z) (baseTheta4 f z) v w := by
  obtain ⟨ha_d, hb_d, hc_d⟩ := baseTheta3_coeff_diffAt hf hi3
  have hj3ne : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
  have hf_d : DifferentiableAt ℝ f z := hf.differentiableAt (by decide)
  have hi6_z : invI6 f z = 0 := hi6.self_of_nhds
  have htd6_z : totalDeriv f (invI6 f) z = 0 := by
    rw [totalDeriv_congr_nhds hi6, totalDeriv_zero]
  have h01 := extDeriv_baseTheta3_coeff_01 hf hi3 hi6_z hi12
  have h02 : partialU (fun y ↦ 1 / invJ3 f y ^ 2) z -
      partialQ (fun y ↦ invI5 f y ^ 2 / 2 + invI2 f y / (2 * invJ3 f y ^ 2)) z -
      invQ f z / invJ3 f z ^ 2 = 0 := by
    have he := partialQ_invI6_diff_02 hf hi3
    rw [hi6_z, htd6_z, neg_zero, mul_zero, add_zero, mul_eq_zero] at he
    exact he.resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hj3ne))
  have h12 := extDeriv_baseTheta3_coeff_12 hf hi3 hi6_z
  have h03 := extDeriv_baseTheta3_coeff_03 hf hi3
  have h13 := extDeriv_baseTheta3_coeff_13 hf hi3
  have h23 := extDeriv_baseTheta3_coeff_23 hf hi3
  rw [baseTheta3_eq, extDeriv_omegaForm_apply hf_d (fun m ↦ by
    fin_cases m
    · exact ha_d
    · exact hb_d
    · exact hc_d
    · exact differentiableAt_const (𝕜 := ℝ) (E := Jet2) (F := ℝ) _)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, partialU_zero_fn, partialP_zero_fn, partialQ_zero_fn]
  rw [basePi0_def, baseTheta1_def, baseTheta2_def, baseTheta4_def,
    wedge11_omegaForm, wedge11_omegaForm, wedge11_omegaForm]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Pi.one_apply, Pi.zero_apply]
  have hjcancel : invJ3 f z * (invJ3 f z)⁻¹ - 1 = 0 := sub_eq_zero.mpr (mul_inv_cancel₀ hj3ne)
  linear_combination
    wedge11 (baseCoframe f 0 z) (baseCoframe f 1 z) v w * h01 +
    wedge11 (baseCoframe f 0 z) (baseCoframe f 2 z) v w * h02 +
    wedge11 (baseCoframe f 1 z) (baseCoframe f 2 z) v w * h12 +
    wedge11 (baseCoframe f 0 z) (baseCoframe f 3 z) v w * h03 +
    wedge11 (baseCoframe f 1 z) (baseCoframe f 3 z) v w * h13 +
    wedge11 (baseCoframe f 2 z) (baseCoframe f 3 z) v w * h23 +
    (wedge11 (baseCoframe f 1 z) (baseCoframe f 3 z) v w * invK f z / 2) * hjcancel

/-- Third Maurer–Cartan equation on `Jet2`: $d\theta_0^3 = \pi_0 \wedge \theta_0^3 +
\theta_0^1 \wedge \theta_0^4 - \frac{K}{2} \theta_0^2 \wedge \theta_0^4$ when $I_6$ vanishes on
`𝓝 z` and $I_{12}(z) = 0$. -/
theorem extDeriv_baseTheta3 {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ ∞ f z) (hi3 : invI3 f z ≠ 0)
    (hi6 : invI6 f =ᶠ[𝓝 z] 0) (hi12 : invI12 f z = 0) (v w : Jet2) :
    extDeriv (baseTheta3 f) z ![v, w] =
      wedge11 (basePi0 f z) (baseTheta3 f z) v w +
        wedge11 (baseTheta1 f z) (baseTheta4 f z) v w -
        (invK f z / 2) * wedge11 (baseTheta2 f z) (baseTheta4 f z) v w :=
  extDeriv_baseTheta3_nat (contDiffAt_infty.mp hf 7) hi3 hi6 hi12 v w

/-- Exact `(E₀, E₁)` torsion component of $d\theta_0^3$ when $I_3(z) \neq 0$ and $I_6(z) = 0$:
`(dθ_0^3 - π_0 ∧ θ_0^3 - θ_0^1 ∧ θ_0^4 + (K/2) θ_0^2 ∧ θ_0^4)(∂_u, ∂_p) = I₁₂ / (18 J₃³)`. -/
theorem extDeriv_baseTheta3_dual01_of_hi6 {f : Jet2 → ℝ} {z : Jet2}
    (hf : ContDiffAt ℝ (7 : ℕ) f z) (hi3 : invI3 f z ≠ 0) (hi6 : invI6 f z = 0) :
    extDeriv (baseTheta3 f) z ![baseDualVec f z 0, baseDualVec f z 1] -
      (wedge11 (basePi0 f z) (baseTheta3 f z) (baseDualVec f z 0) (baseDualVec f z 1) +
        wedge11 (baseTheta1 f z) (baseTheta4 f z) (baseDualVec f z 0) (baseDualVec f z 1) -
        (invK f z / 2) *
          wedge11 (baseTheta2 f z) (baseTheta4 f z) (baseDualVec f z 0) (baseDualVec f z 1)) =
      invI12 f z / (18 * invJ3 f z ^ 3) := by
  obtain ⟨ha_d, hb_d, hc_d⟩ := baseTheta3_coeff_diffAt hf hi3
  have hf_d : DifferentiableAt ℝ f z := hf.differentiableAt (by decide)
  rw [baseTheta3_eq, extDeriv_omegaForm_apply hf_d (fun m ↦ by
    fin_cases m
    · exact ha_d
    · exact hb_d
    · exact hc_d
    · exact differentiableAt_const (𝕜 := ℝ) (E := Jet2) (F := ℝ) _)]
  rw [basePi0_def, baseTheta1_def, baseTheta2_def, baseTheta4_def,
    wedge11_omegaForm, wedge11_omegaForm, wedge11_omegaForm]
  simp only [wedge11_def, baseCoframe_baseDualVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Pi.one_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  rw [← extDeriv_baseTheta3_coeff_01_val hf hi3 hi6]
  ring

end Papers.arxiv_2605_06704
