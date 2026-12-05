module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2603_11092.NegativeRefraction.HemisphereChart

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Refractor Calculus, Jacobian Decomposition, and Border Determinant

Formalizes the auxiliary functions `h` and `ω`, coordinate formulas and partial derivatives of the
refracted direction map `T(x) = refractDir κ X(x) ν(x)`, the matrix Jacobian decomposition
`Dy = κ⁻¹ (B + C D²ρ)`, and the border-column determinant formula from Section 5 of
Haokun Sui and Feida Jiang, *Far field refraction problem with loss of energy in negative refractive
index material* (`arXiv:2603.11092v1`).

## Main declarations

* **Auxiliary `h`, `ω`, refracted coordinates, and derivatives (`(5.14)`–`(5.17)`)**:
  `refractorAuxH`, `refractorAuxH_pos`, `refractorAuxOmega`, `refractDir_upperSphere_castSucc`,
  `refractDir_upperSphere_last`, `refractorGradXH`, `refractorDerivZH`, `refractorGradPH`,
  `triDotCLM`, `hasFDerivAt_refractorAuxH_joint`, `refractorAuxH_partials_eq`,
  `hasFDerivAt_refractorAuxH_grad`, `hasFDerivAt_refractorAuxOmega_joint`,
  `hasFDerivAt_refractorAuxOmega_x`, `hasDerivAt_refractorAuxOmega_z`,
  `hasFDerivAt_refractorAuxOmega_p`.
* **Jacobian decomposition and border determinant (`(5.2)`, `(5.18)`–`(5.23)`)**:
  `refractorMatB`, `refractorMatB_eq_omega_form`, `refractorMatC_eq_omega_form`, `refractorMap`,
  `refractorProjMap`, `refractorFullJacobian`, `hasFDerivAt_refractorProjMap`,
  `refractorProjJacobian_eq`, `differentiableAt_refractorMap_coord`,
  `det_refractorFullJacobian_eq`.

## Source correspondence

Formalizes `manuscript.tex` (`arXiv:2603.11092v1`), Section 5
(`\label{5.1}`, `\label{5.14}`–`\label{5.23}`).

## Source notes

In `arXiv:2603.11092v1`, line 1501 omits `(z + p · x)` in `D_x ω = -D_x h - h p`, whereas
`(5.23)` uses the full product-rule derivative `D_x ω = -(z + p · x) D_x h - h p` formalized in
`hasFDerivAt_refractorAuxOmega_x`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix Pointwise Topology

noncomputable section

namespace Papers.arxiv_2603_11092

/-! ### 1. Auxiliary Functions `h` and `ω`, Component Formulas, and Derivatives -/

/-- Auxiliary scalar function `h(x, z, p) = Φ(z / √Q) / √Q` (Eq. `(5.14)`). -/
def refractorAuxH {m : ℕ} (κ : ℝ) (x : Fin m → ℝ) (z : ℝ) (p : Fin m → ℝ) : ℝ :=
  refractionPhi κ (z / Real.sqrt (normalRadicand x z p)) / Real.sqrt (normalRadicand x z p)

/-- Unfolding formula for `refractorAuxH`. -/
theorem refractorAuxH_def {m : ℕ} (κ : ℝ) (x : Fin m → ℝ) (z : ℝ) (p : Fin m → ℝ) :
    refractorAuxH κ x z p =
      refractionPhi κ (z / Real.sqrt (normalRadicand x z p)) / Real.sqrt (normalRadicand x z p) :=
  rfl

/-- Positivity of `refractorAuxH` when `x ⬝ᵥ x < 1` and `0 < z`. -/
theorem refractorAuxH_pos {m : ℕ} (κ : ℝ) {x : Fin m → ℝ} {z : ℝ} (p : Fin m → ℝ)
    (hx : x ⬝ᵥ x < 1) (hz : 0 < z) : 0 < refractorAuxH κ x z p :=
  have hs := Real.sqrt_pos.mpr (normalRadicand_pos_of_ne_zero p hx hz.ne')
  div_pos (refractionPhi_pos_of_pos (div_pos hz hs)) hs

/-- Auxiliary scalar function `ω(x, z, p) = 1 - h(x, z, p) * (z + p ⬝ᵥ x)` (Eq. `(5.15)`). -/
def refractorAuxOmega {m : ℕ} (κ : ℝ) (x : Fin m → ℝ) (z : ℝ) (p : Fin m → ℝ) : ℝ :=
  1 - refractorAuxH κ x z p * (z + p ⬝ᵥ x)

/-- Unfolding formula for `refractorAuxOmega`. -/
theorem refractorAuxOmega_def {m : ℕ} (κ : ℝ) (x : Fin m → ℝ) (z : ℝ) (p : Fin m → ℝ) :
    refractorAuxOmega κ x z p = 1 - refractorAuxH κ x z p * (z + p ⬝ᵥ x) :=
  rfl

/-- First `m` coordinates of `refractDir κ (upperSphereLift x) (refractorOuterNormal x p ρ)`
(Eq. `(5.16)`). -/
theorem refractDir_upperSphere_castSucc {m : ℕ} (κ : ℝ) {x : Fin m → ℝ} (p : Fin m → ℝ) {ρ : ℝ}
    (hx : x ⬝ᵥ x ≤ 1) (i : Fin m) :
    refractDir κ (upperSphereLift x) (refractorOuterNormal x p ρ) (Fin.castSucc i) =
      κ⁻¹ * (refractorAuxOmega κ x ρ p * x i + refractorAuxH κ x ρ p * p i) := by
  simp only [refractDir_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, upperSphereLift_castSucc,
    refractorOuterNormal_castSucc, inner_upperSphereLift_refractorOuterNormal p ρ hx,
    refractorAuxOmega, refractorAuxH]
  ring

/-- Last coordinate of `refractDir κ (upperSphereLift x) (refractorOuterNormal x p ρ)`
(Eq. `(5.17)`). -/
theorem refractDir_upperSphere_last {m : ℕ} (κ : ℝ) {x : Fin m → ℝ} (p : Fin m → ℝ) {ρ : ℝ}
    (hx : x ⬝ᵥ x ≤ 1) :
    refractDir κ (upperSphereLift x) (refractorOuterNormal x p ρ) (Fin.last m) =
      κ⁻¹ * refractorAuxOmega κ x ρ p * Real.sqrt (1 - x ⬝ᵥ x) := by
  simp only [refractDir_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, upperSphereLift_last,
    refractorOuterNormal_last, inner_upperSphereLift_refractorOuterNormal p ρ hx,
    refractorAuxOmega, refractorAuxH]
  ring

/-- Partial `x`-gradient `D_x h` of `refractorAuxH`. -/
def refractorGradXH {m : ℕ} (κ : ℝ) (x : Fin m → ℝ) (z : ℝ) (p : Fin m → ℝ) : Fin m → ℝ :=
  coordGrad (fun u ↦ refractorAuxH κ u z p) x

/-- Partial `z`-derivative `h_z` of `refractorAuxH`. -/
def refractorDerivZH {m : ℕ} (κ : ℝ) (x : Fin m → ℝ) (z : ℝ) (p : Fin m → ℝ) : ℝ :=
  deriv (fun w ↦ refractorAuxH κ x w p) z

/-- Partial `p`-gradient `D_p h` of `refractorAuxH`. -/
def refractorGradPH {m : ℕ} (κ : ℝ) (x : Fin m → ℝ) (z : ℝ) (p : Fin m → ℝ) : Fin m → ℝ :=
  coordGrad (fun q ↦ refractorAuxH κ x z q) p

/-- Continuous linear functional `(dx, dz, dp) ↦ vx ⬝ᵥ dx + vz * dz + vp ⬝ᵥ dp`. -/
def triDotCLM {m : ℕ} (vx : Fin m → ℝ) (vz : ℝ) (vp : Fin m → ℝ) :
    (Fin m → ℝ) × ℝ × (Fin m → ℝ) →L[ℝ] ℝ :=
  (dotProductCLM vx).comp (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (ℝ × (Fin m → ℝ))) +
    (vz • ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × (Fin m → ℝ))) +
    ((dotProductCLM vp).comp (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ))).comp
      (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × (Fin m → ℝ)))

@[simp] theorem triDotCLM_apply {m : ℕ} (vx : Fin m → ℝ) (vz : ℝ) (vp : Fin m → ℝ)
    (d : (Fin m → ℝ) × ℝ × (Fin m → ℝ)) :
    triDotCLM vx vz vp d = vx ⬝ᵥ d.1 + vz * d.2.1 + vp ⬝ᵥ d.2.2 := by
  simp [triDotCLM, add_assoc]

private lemma hasFDerivAt_tri_z {m : ℕ} (x : Fin m → ℝ) (z : ℝ) (p : Fin m → ℝ) :
    HasFDerivAt (fun v : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦ v.2.1) (triDotCLM 0 1 0) (x, z, p) := by
  convert ((ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)).comp
    (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × (Fin m → ℝ)))).hasFDerivAt using 1
  · rfl
  · refine ContinuousLinearMap.ext fun d ↦ by simp

private lemma hasFDerivAt_tri_p {m : ℕ} (x : Fin m → ℝ) (z : ℝ) (p : Fin m → ℝ) :
    HasFDerivAt (fun v : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦ v.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × (Fin m → ℝ)))) (x, z, p) :=
  ((ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)).comp
    (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × (Fin m → ℝ)))).hasFDerivAt

private lemma hasFDerivAt_tri_dot {m : ℕ} (x : Fin m → ℝ) (z : ℝ) (p : Fin m → ℝ) :
    HasFDerivAt (fun v : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦ v.2.2 ⬝ᵥ v.1)
      (triDotCLM p 0 x) (x, z, p) := by
  have hsum : HasFDerivAt (∑ i : Fin m, fun v : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦ v.2.2 i * v.1 i)
      (∑ i : Fin m, (p i • (ContinuousLinearMap.proj (R := ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (ℝ × (Fin m → ℝ))) +
        x i • (ContinuousLinearMap.proj (R := ℝ) i).comp
          ((ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × (Fin m → ℝ)))))) (x, z, p) :=
    HasFDerivAt.sum fun i _ ↦ by
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt).comp
        (x, z, p) (hasFDerivAt_tri_p x z p)
      have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt).comp
        (x, z, p) (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (ℝ × (Fin m → ℝ))).hasFDerivAt
      convert h1.mul h2 using 1
      · rfl
      · refine ContinuousLinearMap.ext fun d ↦ by simp
  convert hsum using 1
  · ext d; simp [dotProduct]
  · refine ContinuousLinearMap.ext fun d ↦ by
      simp [triDotCLM_apply, dotProduct, Finset.sum_add_distrib]

private lemma hasFDerivAt_normalRadicand {m : ℕ} (x : Fin m → ℝ) (z : ℝ) (p : Fin m → ℝ) :
    HasFDerivAt (fun v : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦ normalRadicand v.1 v.2.1 v.2.2)
      (triDotCLM ((-2 * (p ⬝ᵥ x)) • p) (2 * z) (2 • p - (2 * (p ⬝ᵥ x)) • x)) (x, z, p) := by
  have hz2 : HasFDerivAt (fun v : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦ v.2.1 ^ 2)
      (triDotCLM 0 (2 * z) 0) (x, z, p) := by
    convert (hasFDerivAt_tri_z x z p).pow 2 using 1
    refine ContinuousLinearMap.ext fun d ↦ by simp
  have hpp := (hasFDerivAt_dotProduct_self p).comp (x, z, p) (hasFDerivAt_tri_p x z p)
  convert (hz2.add hpp).sub ((hasFDerivAt_tri_dot x z p).pow 2) using 1
  · ext v; simp [normalRadicand_def]
  · refine ContinuousLinearMap.ext fun d ↦ ?_
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.coe_snd', dotProductCLM_apply, triDotCLM_apply, smul_eq_mul,
      smul_dotProduct, sub_dotProduct, zero_dotProduct, zero_mul, add_zero, zero_add]
    ring

/-- Joint Fréchet derivative of `(x, z, p) ↦ refractorAuxH κ x z p`. -/
theorem hasFDerivAt_refractorAuxH_joint {m : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {x : Fin m → ℝ} {z : ℝ} {p : Fin m → ℝ} (hQ : 0 < normalRadicand x z p)
    (ht : 0 < (z / Real.sqrt (normalRadicand x z p)) ^ 2 - (1 - κ ^ 2)) :
    let s := Real.sqrt (normalRadicand x z p)
    let t := z / s
    let Φ := refractionPhi κ t
    let Φ' := 1 + t / Real.sqrt (t ^ 2 - (1 - κ ^ 2))
    let cQ := -(Φ' * z / (2 * s ^ 4) + Φ / (2 * s ^ 3))
    HasFDerivAt (fun v : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦ refractorAuxH κ v.1 v.2.1 v.2.2)
      (triDotCLM ((-2 * cQ * (p ⬝ᵥ x)) • p) (Φ' / s ^ 2 + 2 * cQ * z)
        ((2 * cQ) • p - (2 * cQ * (p ⬝ᵥ x)) • x)) (x, z, p) := by
  intro s t Φ Φ' cQ
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have hsqrt_Q := HasFDerivAt.comp (x, z, p)
    (f := fun v : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦ normalRadicand v.1 v.2.1 v.2.2)
    (Real.hasDerivAt_sqrt hQ.ne').hasFDerivAt (hasFDerivAt_normalRadicand x z p)
  have hinv_s := HasFDerivAt.comp (x, z, p)
    (f := fun v : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦ Real.sqrt (normalRadicand v.1 v.2.1 v.2.2))
    (hasDerivAt_inv hs_ne).hasFDerivAt hsqrt_Q
  have hphi_fd := HasFDerivAt.comp (x, z, p)
    (f := fun v : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦
      v.2.1 / Real.sqrt (normalRadicand v.1 v.2.1 v.2.2))
    (hasDerivAt_refractionPhi hκ ht).hasFDerivAt
    (((hasFDerivAt_tri_z x z p).mul hinv_s).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ (div_eq_mul_inv _ _).symm))
  convert hphi_fd.mul hinv_s using 1
  · ext v; simp [refractorAuxH, div_eq_mul_inv]
  · refine ContinuousLinearMap.ext fun d ↦ ?_
    simp only [Function.comp_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, triDotCLM_apply, smul_eq_mul, smul_dotProduct,
      sub_dotProduct, zero_dotProduct, one_mul, zero_add]
    simp only [Φ, Φ', t, s, cQ]
    field_simp [hs_ne]
    ring

private lemma hasFDerivAt_sliceX {m : ℕ} (x : Fin m → ℝ) (z : ℝ) (p : Fin m → ℝ) :
    HasFDerivAt (fun u : Fin m → ℝ ↦ (u, z, p)) ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod 0) x :=
  (hasFDerivAt_id x).prodMk (hasFDerivAt_const (z, p) x)

private lemma hasFDerivAt_sliceZ {m : ℕ} (x : Fin m → ℝ) (z : ℝ) (p : Fin m → ℝ) :
    HasFDerivAt (fun w : ℝ ↦ (x, w, p))
      ((0 : ℝ →L[ℝ] (Fin m → ℝ)).prod ((ContinuousLinearMap.id ℝ ℝ).prod 0)) z :=
  (hasFDerivAt_const x z).prodMk ((hasFDerivAt_id z).prodMk (hasFDerivAt_const p z))

private lemma hasFDerivAt_sliceP {m : ℕ} (x : Fin m → ℝ) (z : ℝ) (p : Fin m → ℝ) :
    HasFDerivAt (fun q : Fin m → ℝ ↦ (x, z, q)) ((0 : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)).prod
      ((0 : (Fin m → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin m → ℝ)))) p :=
  (hasFDerivAt_const x p).prodMk ((hasFDerivAt_const z p).prodMk (hasFDerivAt_id p))

/-- Explicit partial formulas `(D_x h, h_z, D_p h)` for `refractorAuxH`. -/
theorem refractorAuxH_partials_eq {m : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {x : Fin m → ℝ} {z : ℝ} {p : Fin m → ℝ} (hQ : 0 < normalRadicand x z p)
    (ht : 0 < (z / Real.sqrt (normalRadicand x z p)) ^ 2 - (1 - κ ^ 2)) :
    let s := Real.sqrt (normalRadicand x z p)
    let t := z / s
    let Φ := refractionPhi κ t
    let Φ' := 1 + t / Real.sqrt (t ^ 2 - (1 - κ ^ 2))
    let cQ := -(Φ' * z / (2 * s ^ 4) + Φ / (2 * s ^ 3))
    refractorGradXH κ x z p = (-2 * cQ * (p ⬝ᵥ x)) • p ∧
    refractorDerivZH κ x z p = Φ' / s ^ 2 + 2 * cQ * z ∧
    refractorGradPH κ x z p = (2 * cQ) • p - (2 * cQ * (p ⬝ᵥ x)) • x := by
  intro s t Φ Φ' cQ
  have hj := hasFDerivAt_refractorAuxH_joint hκ hQ ht
  refine ⟨?_, ?_, ?_⟩
  · ext j
    change fderiv ℝ ((fun v : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦
      refractorAuxH κ v.1 v.2.1 v.2.2) ∘ fun u ↦ (u, z, p)) x (Pi.single j 1) = _
    rw [(hj.comp x (hasFDerivAt_sliceX x z p)).fderiv]
    simp [s, t, Φ, Φ', cQ]
  · change deriv ((fun v : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦
      refractorAuxH κ v.1 v.2.1 v.2.2) ∘ fun w ↦ (x, w, p)) z = _
    rw [(hj.comp z (hasFDerivAt_sliceZ x z p)).hasDerivAt.deriv]
    simp [s, t, Φ, Φ', cQ]
  · ext j
    change fderiv ℝ ((fun v : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦
      refractorAuxH κ v.1 v.2.1 v.2.2) ∘ fun q ↦ (x, z, q)) p (Pi.single j 1) = _
    rw [(hj.comp p (hasFDerivAt_sliceP x z p)).fderiv]
    simp [s, t, Φ, Φ', cQ]

/-- Joint Fréchet derivative of `refractorAuxH` in terms of `refractorGradXH`, `refractorDerivZH`,
and `refractorGradPH`. -/
theorem hasFDerivAt_refractorAuxH_grad {m : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {x : Fin m → ℝ} {z : ℝ} {p : Fin m → ℝ} (hQ : 0 < normalRadicand x z p)
    (ht : 0 < (z / Real.sqrt (normalRadicand x z p)) ^ 2 - (1 - κ ^ 2)) :
    HasFDerivAt (fun v : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦ refractorAuxH κ v.1 v.2.1 v.2.2)
      (triDotCLM (refractorGradXH κ x z p) (refractorDerivZH κ x z p)
        (refractorGradPH κ x z p)) (x, z, p) := by
  obtain ⟨hx, hz, hp⟩ := refractorAuxH_partials_eq hκ hQ ht
  rw [hx, hz, hp]
  exact hasFDerivAt_refractorAuxH_joint hκ hQ ht

/-- Joint Fréchet derivative of `(x, z, p) ↦ refractorAuxOmega κ x z p`. -/
theorem hasFDerivAt_refractorAuxOmega_joint {m : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {x : Fin m → ℝ} {z : ℝ} {p : Fin m → ℝ} (hQ : 0 < normalRadicand x z p)
    (ht : 0 < (z / Real.sqrt (normalRadicand x z p)) ^ 2 - (1 - κ ^ 2)) :
    HasFDerivAt (fun v : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦ refractorAuxOmega κ v.1 v.2.1 v.2.2)
      (triDotCLM (-(z + p ⬝ᵥ x) • refractorGradXH κ x z p - refractorAuxH κ x z p • p)
        (-refractorDerivZH κ x z p * (z + p ⬝ᵥ x) - refractorAuxH κ x z p)
        (-(z + p ⬝ᵥ x) • refractorGradPH κ x z p - refractorAuxH κ x z p • x)) (x, z, p) := by
  have hlin : HasFDerivAt (fun v : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦ v.2.1 + v.2.2 ⬝ᵥ v.1)
      (triDotCLM p 1 x) (x, z, p) := by
    convert (hasFDerivAt_tri_z x z p).add (hasFDerivAt_tri_dot x z p) using 1
    refine ContinuousLinearMap.ext fun d ↦ by simp [add_comm, add_left_comm]
  convert ((hasFDerivAt_refractorAuxH_grad hκ hQ ht).mul hlin).const_sub 1 using 1
  · ext v; simp [refractorAuxOmega]
  · refine ContinuousLinearMap.ext fun d ↦ ?_
    simp only [neg_apply, add_apply, smul_apply, triDotCLM_apply, smul_eq_mul,
      smul_dotProduct, sub_dotProduct]
    ring

/-- Partial `x`-derivative `D_x ω = -(z + p ⬝ᵥ x) • D_x h - h • p` of `refractorAuxOmega`
(correcting the omitted `(z + p · x)` factor in line 1501 of `arXiv:2603.11092v1`). -/
theorem hasFDerivAt_refractorAuxOmega_x {m : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {x : Fin m → ℝ} {z : ℝ} {p : Fin m → ℝ} (hQ : 0 < normalRadicand x z p)
    (ht : 0 < (z / Real.sqrt (normalRadicand x z p)) ^ 2 - (1 - κ ^ 2)) :
    HasFDerivAt (fun u ↦ refractorAuxOmega κ u z p)
      (dotProductCLM (-(z + p ⬝ᵥ x) • refractorGradXH κ x z p - refractorAuxH κ x z p • p)) x := by
  convert (hasFDerivAt_refractorAuxOmega_joint hκ hQ ht).comp x (hasFDerivAt_sliceX x z p) using 1
  · rfl
  · refine ContinuousLinearMap.ext fun d ↦ by simp

/-- Partial `z`-derivative `ω_z = -h_z * (z + p ⬝ᵥ x) - h` of `refractorAuxOmega`. -/
theorem hasDerivAt_refractorAuxOmega_z {m : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {x : Fin m → ℝ} {z : ℝ} {p : Fin m → ℝ} (hQ : 0 < normalRadicand x z p)
    (ht : 0 < (z / Real.sqrt (normalRadicand x z p)) ^ 2 - (1 - κ ^ 2)) :
    HasDerivAt (fun w ↦ refractorAuxOmega κ x w p)
      (-refractorDerivZH κ x z p * (z + p ⬝ᵥ x) - refractorAuxH κ x z p) z := by
  convert ((hasFDerivAt_refractorAuxOmega_joint hκ hQ ht).comp z
    (hasFDerivAt_sliceZ x z p)).hasDerivAt using 1
  · rfl
  · simp

/-- Partial `p`-derivative `D_p ω = -(z + p ⬝ᵥ x) • D_p h - h • x` of `refractorAuxOmega`. -/
theorem hasFDerivAt_refractorAuxOmega_p {m : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {x : Fin m → ℝ} {z : ℝ} {p : Fin m → ℝ} (hQ : 0 < normalRadicand x z p)
    (ht : 0 < (z / Real.sqrt (normalRadicand x z p)) ^ 2 - (1 - κ ^ 2)) :
    HasFDerivAt (fun q ↦ refractorAuxOmega κ x z q)
      (dotProductCLM (-(z + p ⬝ᵥ x) • refractorGradPH κ x z p - refractorAuxH κ x z p • x)) p := by
  convert (hasFDerivAt_refractorAuxOmega_joint hκ hQ ht).comp p (hasFDerivAt_sliceP x z p) using 1
  · rfl
  · refine ContinuousLinearMap.ext fun d ↦ by simp

/-! ### 2. Matrices `B` and `C`, Jacobian Decomposition, and Border Determinant -/

/-- The matrix `B(x)` in the Jacobian decomposition `Dy = κ⁻¹ (B + C D²ρ)` (Eq. `(5.23)`). -/
def refractorMatB {m : ℕ} (x p dxh : Fin m → ℝ) (ρ h hz : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 - (ρ + p ⬝ᵥ x) * h) • (1 : Matrix (Fin m) (Fin m) ℝ) -
    Matrix.vecMulVec ((ρ + p ⬝ᵥ x) • x - p) dxh -
    Matrix.vecMulVec x ((2 * h + hz * (ρ + p ⬝ᵥ x)) • p) + hz • Matrix.vecMulVec p p

/-- Unfolding formula for `refractorMatB`. -/
theorem refractorMatB_def {m : ℕ} (x p dxh : Fin m → ℝ) (ρ h hz : ℝ) :
    refractorMatB x p dxh ρ h hz =
      (1 - (ρ + p ⬝ᵥ x) * h) • (1 : Matrix (Fin m) (Fin m) ℝ) -
        Matrix.vecMulVec ((ρ + p ⬝ᵥ x) • x - p) dxh -
        Matrix.vecMulVec x ((2 * h + hz * (ρ + p ⬝ᵥ x)) • p) + hz • Matrix.vecMulVec p p :=
  rfl

/-- Equivalence between Eq. `(5.23)` and the `ω`-derivative form Eq. `(5.20)`. -/
theorem refractorMatB_eq_omega_form {m : ℕ} (x p dxh : Fin m → ℝ) (ρ h hz : ℝ) :
    let ω := 1 - h * (ρ + p ⬝ᵥ x)
    let dxω := -(ρ + p ⬝ᵥ x) • dxh - h • p
    let ωz := -hz * (ρ + p ⬝ᵥ x) - h
    refractorMatB x p dxh ρ h hz =
      ω • (1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.vecMulVec x dxω +
        ωz • Matrix.vecMulVec x p + Matrix.vecMulVec p dxh + hz • Matrix.vecMulVec p p := by
  ext i j
  simp only [refractorMatB, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Equivalence between `refractorMatC` and the `ω`-derivative form Eq. `(5.21)`. -/
theorem refractorMatC_eq_omega_form {m : ℕ} (x p dph : Fin m → ℝ) (ρ h : ℝ) :
    let dpω := -(ρ + p ⬝ᵥ x) • dph - h • x
    refractorMatC x p dph ρ h =
      Matrix.vecMulVec x dpω + h • (1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.vecMulVec p dph := by
  ext i j
  simp only [refractorMatC_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The refracted direction map `T(x) = refractDir κ X(x) ν(x)` induced by `ρ` (Eq. `(5.1)`). -/
def refractorMap {m : ℕ} (κ : ℝ) (ρ : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  refractDir κ (upperSphereLift x) (refractorOuterNormal x (coordGrad ρ x) (ρ x))

/-- Unfolding formula for `refractorMap`. -/
theorem refractorMap_def {m : ℕ} (κ : ℝ) (ρ : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    refractorMap κ ρ x =
      refractDir κ (upperSphereLift x) (refractorOuterNormal x (coordGrad ρ x) (ρ x)) :=
  rfl

/-- First `m` coordinates `y(x)` of `refractorMap κ ρ x`. -/
def refractorProjMap {m : ℕ} (κ : ℝ) (ρ : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ refractorMap κ ρ x (Fin.castSucc i)

/-- Coordinate evaluation of `refractorProjMap`. -/
theorem refractorProjMap_apply {m : ℕ} (κ : ℝ) (ρ : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (i : Fin m) :
    refractorProjMap κ ρ x i = refractorMap κ ρ x (Fin.castSucc i) :=
  rfl

/-- Full `(m + 1) × (m + 1)` Jacobian matrix `J` of `refractorMap κ ρ` (Eq. before `(5.2)`). -/
def refractorFullJacobian {m : ℕ} (κ : ℝ) (ρ : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (refractorMap κ ρ x i)
    (fun k ↦ fderiv ℝ (fun u ↦ refractorMap κ ρ u i) x (Pi.single k 1)) j

/-- Entry evaluation of `refractorFullJacobian`. -/
theorem refractorFullJacobian_apply {m : ℕ} (κ : ℝ) (ρ : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ)
    (i j : Fin (m + 1)) :
    refractorFullJacobian κ ρ x i j = Fin.lastCases (refractorMap κ ρ x i)
      (fun k ↦ fderiv ℝ (fun u ↦ refractorMap κ ρ u i) x (Pi.single k 1)) j :=
  rfl

/-- Exact Fréchet derivative of `refractorProjMap κ ρ` at `x` (Eqs. `(5.18)`–`(5.22)`). -/
theorem hasFDerivAt_refractorProjMap {m : ℕ} {κ : ℝ} (hκ : κ ≠ 0) {ρ : (Fin m → ℝ) → ℝ}
    {x : Fin m → ℝ} (hx : x ⬝ᵥ x < 1) (hρ_pos : 0 < ρ x) (hρ : DifferentiableAt ℝ ρ x)
    (hp : DifferentiableAt ℝ (coordGrad ρ) x)
    (ht : 0 < (ρ x / Real.sqrt (normalRadicand x (ρ x) (coordGrad ρ x))) ^ 2 - (1 - κ ^ 2)) :
    let p := coordGrad ρ x
    let h := refractorAuxH κ x (ρ x) p
    let dxh := refractorGradXH κ x (ρ x) p
    let hz := refractorDerivZH κ x (ρ x) p
    let dph := refractorGradPH κ x (ρ x) p
    let M := κ⁻¹ • (refractorMatB x p dxh (ρ x) h hz +
      refractorMatC x p dph (ρ x) h * coordHessian ρ x)
    HasFDerivAt (refractorProjMap κ ρ) (Matrix.toLin' M).toContinuousLinearMap x := by
  intro p h dxh hz dph M
  have hrad := normalRadicand_pos_of_ne_zero p hx hρ_pos.ne'
  let φ : (Fin m → ℝ) → (Fin m → ℝ) × ℝ × (Fin m → ℝ) := fun u ↦ (u, ρ u, coordGrad ρ u)
  have hφ : HasFDerivAt φ ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod
      ((fderiv ℝ ρ x).prod (fderiv ℝ (coordGrad ρ) x))) x :=
    (hasFDerivAt_id x).prodMk (hρ.hasFDerivAt.prodMk hp.hasFDerivAt)
  have hh_comp := (hasFDerivAt_refractorAuxH_grad hκ hrad ht).comp x hφ
  have hω_comp := (hasFDerivAt_refractorAuxOmega_joint hκ hrad ht).comp x hφ
  have hproj_eq : refractorProjMap κ ρ =ᶠ[𝓝 x] fun u i ↦
      κ⁻¹ * (refractorAuxOmega κ u (ρ u) (coordGrad ρ u) * u i +
        refractorAuxH κ u (ρ u) (coordGrad ρ u) * coordGrad ρ u i) := by
    have hc : Continuous (fun u : Fin m → ℝ ↦ u ⬝ᵥ u) :=
      continuous_iff_continuousAt.mpr fun _ ↦
        continuousAt_dotProduct continuousAt_id continuousAt_id
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hx] with u hu
    ext i
    exact refractDir_upperSphere_castSucc κ (coordGrad ρ u) (le_of_lt hu) i
  have hcoord : ∀ i : Fin m, HasFDerivAt
      (fun u : Fin m → ℝ ↦ κ⁻¹ * (refractorAuxOmega κ u (ρ u) (coordGrad ρ u) * u i +
        refractorAuxH κ u (ρ u) (coordGrad ρ u) * coordGrad ρ u i))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
        (Matrix.toLin' M).toContinuousLinearMap) x := fun i ↦ by
    have hui := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt (x := x)
    have hpi := (differentiableAt_pi.mp hp i).hasFDerivAt
    convert ((hω_comp.mul hui).add (hh_comp.mul hpi)).const_mul κ⁻¹ using 1
    · rfl
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      have hp_s : ∀ u : Fin m → ℝ, (fderiv ℝ (coordGrad ρ) x) u =
          fun k ↦ fderiv ℝ (fun w ↦ coordGrad ρ w k) x u := fun u ↦ by
        ext k; rw [fderiv_apply hp k]; rfl
      have hfd_pk : ∀ k : Fin m, fderiv ℝ (fun w ↦ coordGrad ρ w k) x v =
          ∑ j : Fin m, coordHessian ρ x k j * v j := fun k ↦ by
        rw [fderiv_eq_dotProductCLM _ x, dotProductCLM_apply]
        simp [coordHessian_apply, dotProduct, coordGrad_apply]
      have hfd_ρ : fderiv ℝ ρ x v = p ⬝ᵥ v := by
        rw [fderiv_eq_dotProductCLM ρ x, dotProductCLM_apply]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        show ((Matrix.toLin' M).toContinuousLinearMap v) i = ∑ j : Fin m, M i j * v j by
          simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]]
      simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.proj_apply, triDotCLM_apply, smul_eq_mul, hfd_ρ, hp_s, hfd_pk]
      have hB_i : ∑ j : Fin m, refractorMatB x p dxh (ρ x) h hz i j * v j =
          (1 - h * (ρ x + p ⬝ᵥ x)) * v i + x i * ((-(ρ x + p ⬝ᵥ x) • dxh - h • p) ⬝ᵥ v) +
            (-hz * (ρ x + p ⬝ᵥ x) - h) * x i * (p ⬝ᵥ v) + p i * (dxh ⬝ᵥ v) +
            hz * p i * (p ⬝ᵥ v) := by
        simp only [refractorMatB_eq_omega_form, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, dotProduct, Finset.mul_sum]
        simp_rw [mul_assoc]
      have hC_i : ∑ j : Fin m, (refractorMatC x p dph (ρ x) h * coordHessian ρ x) i j * v j =
          x i * ((-(ρ x + p ⬝ᵥ x) • dph - h • x) ⬝ᵥ
            (fun k ↦ ∑ j, coordHessian ρ x k j * v j)) +
          h * (∑ j : Fin m, coordHessian ρ x i j * v j) +
          p i * (dph ⬝ᵥ (fun k ↦ ∑ j, coordHessian ρ x k j * v j)) := by
        simp only [refractorMatC_eq_omega_form, Matrix.mul_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, Finset.sum_mul]
        have h1 : ∀ (a : ℝ) (w : Fin m → ℝ), ∑ j : Fin m, ∑ k : Fin m, (a * w k) *
            coordHessian ρ x k j * v j = a * (w ⬝ᵥ fun k ↦ ∑ j, coordHessian ρ x k j * v j) := by
          intro a w
          rw [Finset.sum_comm]
          conv_rhs => rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← mul_assoc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h1 (x i), h1 (p i)]
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Finset.mul_sum, mul_assoc]
      rw [show ∑ j : Fin m, M i j * v j = κ⁻¹ * (∑ j : Fin m, refractorMatB x p dxh (ρ x) h hz i j
          * v j + ∑ j : Fin m, (refractorMatC x p dph (ρ x) h * coordHessian ρ x) i j * v j) by
        simp only [M, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, add_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum, mul_assoc], hB_i, hC_i]
      change _ = κ⁻¹ * ((1 - h * (ρ x + p ⬝ᵥ x)) * v i +
        x i * (((-(ρ x + p ⬝ᵥ x) • dxh - h • p) ⬝ᵥ v) + (-hz * (ρ x + p ⬝ᵥ x) - h) * (p ⬝ᵥ v) +
          ((-(ρ x + p ⬝ᵥ x) • dph - h • x) ⬝ᵥ fun k ↦ ∑ j, coordHessian ρ x k j * v j)) +
        (h * ∑ j, coordHessian ρ x i j * v j +
          p i * ((dxh ⬝ᵥ v) + hz * (p ⬝ᵥ v) + dph ⬝ᵥ fun k ↦ ∑ j, coordHessian ρ x k j * v j)))
      ring
  convert (hasFDerivAt_pi.mpr hcoord).congr_of_eventuallyEq hproj_eq using 1
  ext v i
  simp

/-- Jacobian decomposition `Dy = κ⁻¹ • (B(x) + C(x) D²ρ(x))` (Eq. `(5.22)`). -/
theorem refractorProjJacobian_eq {m : ℕ} {κ : ℝ} (hκ : κ ≠ 0) {ρ : (Fin m → ℝ) → ℝ}
    {x : Fin m → ℝ} (hx : x ⬝ᵥ x < 1) (hρ_pos : 0 < ρ x) (hρ : DifferentiableAt ℝ ρ x)
    (hp : DifferentiableAt ℝ (coordGrad ρ) x)
    (ht : 0 < (ρ x / Real.sqrt (normalRadicand x (ρ x) (coordGrad ρ x))) ^ 2 - (1 - κ ^ 2)) :
    let p := coordGrad ρ x
    let h := refractorAuxH κ x (ρ x) p
    let dxh := refractorGradXH κ x (ρ x) p
    let hz := refractorDerivZH κ x (ρ x) p
    let dph := refractorGradPH κ x (ρ x) p
    vecJacobian (refractorProjMap κ ρ) x =
      κ⁻¹ • (refractorMatB x p dxh (ρ x) h hz +
        refractorMatC x p dph (ρ x) h * coordHessian ρ x) := by
  have hfd := (hasFDerivAt_refractorProjMap hκ hx hρ_pos hρ hp ht).fderiv
  ext i j
  rw [vecJacobian_apply, fderiv_apply (hasFDerivAt_refractorProjMap hκ hx
    hρ_pos hρ hp ht).differentiableAt i, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, hfd]
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec_single,
    MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.mul_apply, smul_eq_mul, mul_add]

/-- Differentiability at `x` of each coordinate `u ↦ refractorMap κ ρ u i`. -/
theorem differentiableAt_refractorMap_coord {m : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {ρ : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (hx : x ⬝ᵥ x < 1) (hρ_pos : 0 < ρ x)
    (hρ : DifferentiableAt ℝ ρ x) (hp : DifferentiableAt ℝ (coordGrad ρ) x)
    (ht : 0 < (ρ x / Real.sqrt (normalRadicand x (ρ x) (coordGrad ρ x))) ^ 2 - (1 - κ ^ 2))
    (i : Fin (m + 1)) : DifferentiableAt ℝ (fun u ↦ refractorMap κ ρ u i) x := by
  refine Fin.lastCases ?_ (fun k ↦ differentiableAt_pi.mp
    (hasFDerivAt_refractorProjMap hκ hx hρ_pos hρ hp ht).differentiableAt k) i
  have hrad := normalRadicand_pos_of_ne_zero (coordGrad ρ x) hx hρ_pos.ne'
  have hφ : HasFDerivAt (fun u : Fin m → ℝ ↦ (u, ρ u, coordGrad ρ u))
      ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod
        ((fderiv ℝ ρ x).prod (fderiv ℝ (coordGrad ρ) x))) x :=
    (hasFDerivAt_id x).prodMk (hρ.hasFDerivAt.prodMk hp.hasFDerivAt)
  have hω_diff : DifferentiableAt ℝ (fun u ↦ refractorAuxOmega κ u (ρ u) (coordGrad ρ u)) x := by
    simpa [Function.comp_def] using
      ((hasFDerivAt_refractorAuxOmega_joint hκ hrad ht).comp x hφ).differentiableAt
  have hs_diff : DifferentiableAt ℝ (fun u : Fin m → ℝ ↦ Real.sqrt (1 - u ⬝ᵥ u)) x :=
    ((Real.hasDerivAt_sqrt (sub_pos.mpr hx).ne').hasFDerivAt.comp x
      ((hasFDerivAt_dotProduct_self x).const_sub 1)).differentiableAt
  have heq : (fun u ↦ refractorMap κ ρ u (Fin.last m)) =ᶠ[𝓝 x]
      (fun u ↦ κ⁻¹ * refractorAuxOmega κ u (ρ u) (coordGrad ρ u) * Real.sqrt (1 - u ⬝ᵥ u)) := by
    have hc : Continuous (fun u : Fin m → ℝ ↦ u ⬝ᵥ u) :=
      continuous_iff_continuousAt.mpr fun _ ↦
        continuousAt_dotProduct continuousAt_id continuousAt_id
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hx] with u hu
    exact refractDir_upperSphere_last κ (coordGrad ρ u) (le_of_lt hu)
  exact ((hω_diff.const_mul κ⁻¹).mul hs_diff).congr_of_eventuallyEq heq

/-- Border-column determinant formula `(refractorFullJacobian κ ρ x).det =
(refractorMap κ ρ x (Fin.last m))⁻¹ * (vecJacobian (refractorProjMap κ ρ) x).det` (Eq. `(5.2)`). -/
theorem det_refractorFullJacobian_eq {m : ℕ} {κ : ℝ} (hκ : κ ≠ 0) {ρ : (Fin m → ℝ) → ℝ}
    {x : Fin m → ℝ} (hx : x ⬝ᵥ x < 1) (hρ_pos : 0 < ρ x) (hρ : DifferentiableAt ℝ ρ x)
    (hp : DifferentiableAt ℝ (coordGrad ρ) x)
    (ht : 0 < (ρ x / Real.sqrt (normalRadicand x (ρ x) (coordGrad ρ x))) ^ 2 - (1 - κ ^ 2))
    (hlast : refractorMap κ ρ x (Fin.last m) ≠ 0) :
    (refractorFullJacobian κ ρ x).det =
      (refractorMap κ ρ x (Fin.last m))⁻¹ * (vecJacobian (refractorProjMap κ ρ) x).det := by
  have hy_sq : ∀ u : Fin m → ℝ, u ⬝ᵥ u < 1 → 0 < ρ u →
      0 < (ρ u / Real.sqrt (normalRadicand u (ρ u) (coordGrad ρ u))) ^ 2 - (1 - κ ^ 2) →
      ∑ i : Fin (m + 1), refractorMap κ ρ u i * refractorMap κ ρ u i = 1 := fun u hu hρu htu ↦ by
    have hnorm : ‖refractorMap κ ρ u‖ = 1 := norm_refractDir_eq_one hκ
      (upperSphereLift_norm_eq_one hu.le) (norm_refractorOuterNormal_eq_one _ hu hρu.ne')
      (by rw [inner_upperSphereLift_refractorOuterNormal _ _ hu.le]; linarith)
    have hsq : ‖refractorMap κ ρ u‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at hsq
    simpa [sq] using hsq
  have hOrtho : ∀ k : Fin m, (∑ i : Fin (m + 1),
      refractorMap κ ρ x i * refractorFullJacobian κ ρ x i (Fin.castSucc k)) = 0 := fun k ↦ by
    have hdot_ev : (fun u : Fin m → ℝ ↦
        ∑ i : Fin (m + 1), refractorMap κ ρ u i * refractorMap κ ρ u i) =ᶠ[𝓝 x]
        (fun _ ↦ (1 : ℝ)) := by
      have hc : Continuous (fun u : Fin m → ℝ ↦ u ⬝ᵥ u) :=
        continuous_finsetSum _ fun k _ ↦ (continuous_apply k).mul (continuous_apply k)
      have hQ_c : ContinuousAt (fun u ↦ normalRadicand u (ρ u) (coordGrad ρ u)) x := by
        simp only [normalRadicand_def]
        exact (hρ.continuousAt.pow 2 |>.add
          (continuousAt_dotProduct hp.continuousAt hp.continuousAt)).sub
          ((continuousAt_dotProduct hp.continuousAt continuousAt_id).pow 2)
      have hrad_c : ContinuousAt (fun u ↦ (ρ u / Real.sqrt (normalRadicand u (ρ u)
          (coordGrad ρ u))) ^ 2 - (1 - κ ^ 2)) x :=
        ((hρ.continuousAt.div hQ_c.sqrt (Real.sqrt_pos.mpr
          (normalRadicand_pos_of_ne_zero _ hx hρ_pos.ne')).ne').pow 2).sub continuousAt_const
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hx,
        hρ.continuousAt.eventually ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds hρ_pos),
        hrad_c.eventually ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds ht)] with u hu hρu htu using
          hy_sq u hu hρu htu
    have hsum_diff : HasFDerivAt
        (fun u : Fin m → ℝ ↦ ∑ i : Fin (m + 1), refractorMap κ ρ u i * refractorMap κ ρ u i)
        (∑ i : Fin (m + 1), (refractorMap κ ρ x i • fderiv ℝ (fun u ↦ refractorMap κ ρ u i) x +
          refractorMap κ ρ x i • fderiv ℝ (fun u ↦ refractorMap κ ρ u i) x)) x := by
      convert HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
        (differentiableAt_refractorMap_coord hκ hx hρ_pos hρ hp ht i).hasFDerivAt.mul
          (differentiableAt_refractorMap_coord hκ hx hρ_pos hρ hp ht i).hasFDerivAt using 1
      ext u
      simp [Finset.sum_apply]
    have heval := congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ ↦ L (Pi.single k 1))
      (((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hdot_ev).unique hsum_diff)
    simp only [zero_apply, sum_apply, add_apply, smul_apply, smul_eq_mul, ← two_mul,
      ← Finset.mul_sum] at heval
    rw [show (∑ i : Fin (m + 1),
        refractorMap κ ρ x i * fderiv ℝ (fun u ↦ refractorMap κ ρ u i) x (Pi.single k 1)) =
      ∑ i : Fin (m + 1), refractorMap κ ρ x i * refractorFullJacobian κ ρ x i (Fin.castSucc k)
      from Finset.sum_congr rfl fun i _ ↦ by simp [refractorFullJacobian]] at heval
    linarith
  rw [det_border_col_eq hlast (hy_sq x hx hρ_pos ht) hOrtho
    (fun _ ↦ by simp [refractorFullJacobian])]
  congr 2
  ext i j
  simp [refractorFullJacobian, vecJacobian_apply, refractorProjMap]

end Papers.arxiv_2603_11092
