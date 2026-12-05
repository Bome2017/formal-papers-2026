module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2603_11092.NegativeRefraction.EllipsoidRefractor
public import Papers.arxiv_2603_11092.NegativeRefraction.HyperboloidRefractor
public import Papers.arxiv_2603_11092.NegativeRefraction.MongeAmpereArea
public import Papers.arxiv_2603_11092.NegativeRefraction.RefractorCalculus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Repaired Monge–Ampère Inequality and Chart-to-Refractor Identification

Formalizes the local Monge–Ampère determinant bound from Jacobian and spherical energy estimates,
second-order continuity data for `C^2` charts, openness of upper hemisphere chart lifts, and
chart-to-refractor normal and direction identification for hyperboloid and ellipsoid refractors.

## Main declarations

* **Determinant bounds and `C^2` chart continuity**:
  `det_vecJacobian_refractorProjMap_eq_zero_of_omega_eq_zero`,
  `refractorDen_eq_neg_mul_omega`, `refractorAuxOmega_ne_zero_iff_den_ne_zero`,
  `refractorAuxOmega_ne_zero_of_den_ne_zero`, `mongeAmpere_inequality_of_jacobian_bound`,
  `mongeAmpere_inequality_of_energy_inequality`, `refractor_c2_cont_data`,
  `isOpen_upperSphereUnit_image`.
* **Chart-to-refractor direction identification**: `isHyperboloidRefractor_eq_refractorMap`,
  `isEllipsoidRefractor_eq_refractorMap`.

## Source correspondence

Formalizes `manuscript.tex` (`arXiv:2603.11092v1`), Section 5
(`\label{thm5.1}`, `\label{5.24}`–`\label{5.29}`).

## Source notes

See `MongeAmpereWeak.lean` for the weak-solution Monge–Ampère theorems and counterexamples to the
unadjusted literal form of `(5.6)`.
-/

@[expose] public section
open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix Pointwise Topology
noncomputable section
namespace Papers.arxiv_2603_11092

/-! ### 1. Monge–Ampère Inequality from Jacobian and Energy Bounds -/

/-- When `refractorAuxOmega κ x (ρ x) (coordGrad ρ x) = 0`, the refracted unit direction lies on
the equator so its first `m` coordinates form a nonzero left-null vector of the projected Jacobian
`Dy(x)`, forcing `(vecJacobian (refractorProjMap κ ρ) x).det = 0`. -/
theorem det_vecJacobian_refractorProjMap_eq_zero_of_omega_eq_zero {m : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {ρ : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (hx : x ⬝ᵥ x < 1) (hρ_pos : 0 < ρ x)
    (hρ_diff : DifferentiableAt ℝ ρ x) (hp_diff : DifferentiableAt ℝ (coordGrad ρ) x)
    (ht : 0 < (ρ x / Real.sqrt (normalRadicand x (ρ x) (coordGrad ρ x))) ^ 2 - (1 - κ ^ 2))
    (hω : refractorAuxOmega κ x (ρ x) (coordGrad ρ x) = 0) :
    (vecJacobian (refractorProjMap κ ρ) x).det = 0 := by
  have hy_sq : ∀ u : Fin m → ℝ, u ⬝ᵥ u < 1 → 0 < ρ u →
      0 < (ρ u / Real.sqrt (normalRadicand u (ρ u) (coordGrad ρ u))) ^ 2 - (1 - κ ^ 2) →
      ∑ i : Fin (m + 1), refractorMap κ ρ u i * refractorMap κ ρ u i = 1 := fun u hu hρu htu ↦ by
    have hnorm : ‖refractorMap κ ρ u‖ = 1 := norm_refractDir_eq_one hκ
      (upperSphereLift_norm_eq_one hu.le) (norm_refractorOuterNormal_eq_one _ hu hρu.ne')
      (by rw [inner_upperSphereLift_refractorOuterNormal _ _ hu.le]; linarith)
    have hsq : ‖refractorMap κ ρ u‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at hsq
    simpa [sq] using hsq
  have hlast0 : refractorMap κ ρ x (Fin.last m) = 0 := by
    rw [refractorMap_def, refractDir_upperSphere_last κ _ hx.le, hω]; ring
  let y' : Fin m → ℝ := refractorProjMap κ ρ x
  have hy'_dot : y' ⬝ᵥ y' = 1 := by
    have h1 := hy_sq x hx hρ_pos ht
    rw [Fin.sum_univ_castSucc, hlast0, mul_zero, add_zero] at h1
    exact h1
  have hy'_ne : y' ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hy'_dot; norm_num at hy'_dot
  have hdot_ev : (fun u : Fin m → ℝ ↦
      ∑ i : Fin (m + 1), refractorMap κ ρ u i * refractorMap κ ρ u i) =ᶠ[𝓝 x]
      (fun _ ↦ (1 : ℝ)) := by
    have hc : Continuous (fun u : Fin m → ℝ ↦ u ⬝ᵥ u) :=
      continuous_finsetSum _ fun k _ ↦ (continuous_apply k).mul (continuous_apply k)
    have hQ_c : ContinuousAt (fun u ↦ normalRadicand u (ρ u) (coordGrad ρ u)) x := by
      simp only [normalRadicand_def]
      exact (hρ_diff.continuousAt.pow 2 |>.add
        (continuousAt_dotProduct hp_diff.continuousAt hp_diff.continuousAt)).sub
        ((continuousAt_dotProduct hp_diff.continuousAt continuousAt_id).pow 2)
    have hrad_c : ContinuousAt (fun u ↦ (ρ u / Real.sqrt (normalRadicand u (ρ u)
        (coordGrad ρ u))) ^ 2 - (1 - κ ^ 2)) x :=
      ((hρ_diff.continuousAt.div hQ_c.sqrt (Real.sqrt_pos.mpr
        (normalRadicand_pos_of_ne_zero _ hx hρ_pos.ne')).ne').pow 2).sub continuousAt_const
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hx,
      hρ_diff.continuousAt.eventually ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds hρ_pos),
      hrad_c.eventually ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds ht)] with u hu hρu htu using
        hy_sq u hu hρu htu
  have hsum_diff : HasFDerivAt
      (fun u : Fin m → ℝ ↦ ∑ i : Fin (m + 1), refractorMap κ ρ u i * refractorMap κ ρ u i)
      (∑ i : Fin (m + 1), (refractorMap κ ρ x i • fderiv ℝ (fun u ↦ refractorMap κ ρ u i) x +
        refractorMap κ ρ x i • fderiv ℝ (fun u ↦ refractorMap κ ρ u i) x)) x := by
    convert HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (differentiableAt_refractorMap_coord hκ hx hρ_pos hρ_diff hp_diff ht i).hasFDerivAt.mul
        (differentiableAt_refractorMap_coord hκ hx hρ_pos hρ_diff hp_diff ht i).hasFDerivAt using 1
    ext u
    simp [Finset.sum_apply]
  have hmul : (vecJacobian (refractorProjMap κ ρ) x)ᵀ *ᵥ y' = 0 := by
    ext k
    have heval := congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ ↦ L (Pi.single k 1))
      (((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hdot_ev).unique hsum_diff)
    simp only [zero_apply, sum_apply, add_apply, smul_apply, smul_eq_mul, ← two_mul,
      ← Finset.mul_sum] at heval
    have hsum0 : ∑ i : Fin (m + 1),
        refractorMap κ ρ x i * fderiv ℝ (fun u ↦ refractorMap κ ρ u i) x (Pi.single k 1) = 0 := by
      linarith
    rw [Fin.sum_univ_castSucc, hlast0, zero_mul, add_zero] at hsum0
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, vecJacobian_apply]
    simpa [y', refractorProjMap_apply, mul_comm] using hsum0
  let A := vecJacobian (refractorProjMap κ ρ) x
  have hdet_smul : A.det • y' = 0 := by
    calc A.det • y'
        = (Aᵀ).det • y' := by rw [Matrix.det_transpose]
      _ = ((Aᵀ).adjugate * Aᵀ) *ᵥ y' := by
          rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (Aᵀ).adjugate *ᵥ (Aᵀ *ᵥ y') := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact (smul_eq_zero.mp hdet_smul).resolve_right hy'_ne

/-- Exact algebraic identity relating the `C` Sherman–Morrison denominator
`1 - h⁻¹ * ((z / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ D_p h` to `refractorAuxOmega κ x z p`. -/
theorem refractorDen_eq_neg_mul_omega {m : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {x : Fin m → ℝ} {z : ℝ} {p : Fin m → ℝ} (hx : x ⬝ᵥ x < 1) (hz : 0 < z)
    (ht : 0 < (z / Real.sqrt (normalRadicand x z p)) ^ 2 - (1 - κ ^ 2)) :
    1 - (refractorAuxH κ x z p)⁻¹ * ((z / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ
        refractorGradPH κ x z p =
      -(z / (Real.sqrt (normalRadicand x z p) *
        Real.sqrt ((z / Real.sqrt (normalRadicand x z p)) ^ 2 - (1 - κ ^ 2)))) *
        refractorAuxOmega κ x z p := by
  have hQ : 0 < normalRadicand x z p := normalRadicand_pos_of_ne_zero p hx hz.ne'
  set s := Real.sqrt (normalRadicand x z p)
  set t := z / s
  set u := Real.sqrt (t ^ 2 - (1 - κ ^ 2))
  set Φ := refractionPhi κ t
  set Φ' := 1 + t / u
  set cQ := -(Φ' * z / (2 * s ^ 4) + Φ / (2 * s ^ 3))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hQ
  have hs_sq : s ^ 2 = normalRadicand x z p := Real.sq_sqrt hQ.le
  have hu_pos : 0 < u := Real.sqrt_pos.mpr ht
  have h1x_ne : 1 - x ⬝ᵥ x ≠ 0 := (sub_pos.mpr hx).ne'
  have hΦ_eq : Φ = t + u := refractionPhi_eq_sqrt hκ t
  have hΦ_ne : z / s + u ≠ 0 := (add_pos (div_pos hz hs_pos) hu_pos).ne'
  have hh_eq : refractorAuxH κ x z p = Φ / s := rfl
  obtain ⟨-, -, hdph⟩ := refractorAuxH_partials_eq hκ hQ ht
  have hpp : p ⬝ᵥ p = s ^ 2 - z ^ 2 + (p ⬝ᵥ x) ^ 2 := by
    rw [hs_sq, normalRadicand_def]; ring
  have hdot : ((z / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ ((2 * cQ) • p - (2 * cQ * (p ⬝ᵥ x)) • x) =
      2 * cQ * (z * (z + p ⬝ᵥ x) - s ^ 2) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm x p]
    rw [hpp]
    field_simp [h1x_ne]
    ring
  have hdph' : refractorGradPH κ x z p = (2 * cQ) • p - (2 * cQ * (p ⬝ᵥ x)) • x := hdph
  rw [refractorAuxOmega_def, hh_eq, hdph', hdot]
  dsimp only [cQ, Φ']
  rw [hΦ_eq]
  dsimp only [t]
  field_simp [hs_pos.ne', hu_pos.ne', hΦ_ne]
  ring

/-- Nonvanishing of `refractorAuxOmega κ x z p` is equivalent to nonvanishing of the `C`
Sherman–Morrison denominator `1 - h⁻¹ * ((z / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ D_p h`. -/
theorem refractorAuxOmega_ne_zero_iff_den_ne_zero {m : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {x : Fin m → ℝ} {z : ℝ} {p : Fin m → ℝ} (hx : x ⬝ᵥ x < 1) (hz : 0 < z)
    (ht : 0 < (z / Real.sqrt (normalRadicand x z p)) ^ 2 - (1 - κ ^ 2)) :
    refractorAuxOmega κ x z p ≠ 0 ↔
      1 - (refractorAuxH κ x z p)⁻¹ * ((z / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ
        refractorGradPH κ x z p ≠ 0 := by
  have hs_pos : 0 < Real.sqrt (normalRadicand x z p) :=
    Real.sqrt_pos.mpr (normalRadicand_pos_of_ne_zero p hx hz.ne')
  have hu_pos : 0 < Real.sqrt ((z / Real.sqrt (normalRadicand x z p)) ^ 2 - (1 - κ ^ 2)) :=
    Real.sqrt_pos.mpr ht
  have hpref_ne : -(z / (Real.sqrt (normalRadicand x z p) *
      Real.sqrt ((z / Real.sqrt (normalRadicand x z p)) ^ 2 - (1 - κ ^ 2)))) ≠ 0 :=
    neg_ne_zero.mpr (div_pos hz (mul_pos hs_pos hu_pos)).ne'
  rw [refractorDen_eq_neg_mul_omega hκ hx hz ht, mul_ne_zero_iff, and_iff_right hpref_ne]

/-- Nonvanishing of the `C` Sherman–Morrison denominator implies `refractorAuxOmega κ x z p ≠ 0`. -/
theorem refractorAuxOmega_ne_zero_of_den_ne_zero {m : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {x : Fin m → ℝ} {z : ℝ} {p : Fin m → ℝ} (hx : x ⬝ᵥ x < 1) (hz : 0 < z)
    (ht : 0 < (z / Real.sqrt (normalRadicand x z p)) ^ 2 - (1 - κ ^ 2))
    (hden : 1 - (refractorAuxH κ x z p)⁻¹ * ((z / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ
      refractorGradPH κ x z p ≠ 0) :
    refractorAuxOmega κ x z p ≠ 0 :=
  (refractorAuxOmega_ne_zero_iff_den_ne_zero hκ hx hz ht).mpr hden

/-- Repaired Monge–Ampère determinant bound from the spherical Jacobian bound on `unitBall m`. -/
theorem mongeAmpere_inequality_of_jacobian_bound {m : ℕ} (hm : 1 ≤ m) {κ : ℝ} (hκ : κ < 0)
    {ρ : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (hx : x ⬝ᵥ x < 1) (hρ_pos : 0 < ρ x)
    (hρ_diff : DifferentiableAt ℝ ρ x) (hp_diff : DifferentiableAt ℝ (coordGrad ρ) x)
    (ht : 0 < (ρ x / Real.sqrt (normalRadicand x (ρ x) (coordGrad ρ x))) ^ 2 - (1 - κ ^ 2))
    (hden : 1 - (refractorAuxH κ x (ρ x) (coordGrad ρ x))⁻¹ *
      ((ρ x / (1 - x ⬝ᵥ x)) • x - coordGrad ρ x) ⬝ᵥ
        refractorGradPH κ x (ρ x) (coordGrad ρ x) ≠ 0)
    {fVal tVal gVal : ℝ} (hg_pos : 0 < gVal)
    (hJac : |(refractorFullJacobian κ ρ x).det| ≤ fVal * tVal / (Real.sqrt (1 - x ⬝ᵥ x) * gVal)) :
    let p := coordGrad ρ x; let h := refractorAuxH κ x (ρ x) p
    let ω := refractorAuxOmega κ x (ρ x) p; let dxh := refractorGradXH κ x (ρ x) p
    let hz := refractorDerivZH κ x (ρ x) p; let dph := refractorGradPH κ x (ρ x) p
    let B := refractorMatB x p dxh (ρ x) h hz; let CInv := refractorMatCInv x p dph (ρ x) h
    |(coordHessian ρ x + CInv * B).det| ≤ fVal * tVal * |κ| ^ (m - 1) * |ω| /
      (gVal * (1 - x ⬝ᵥ x) * h ^ m * |1 - h⁻¹ * ((ρ x / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ dph|) := by
  intro p h ω dxh hz dph B CInv
  have hω_ne : ω ≠ 0 := refractorAuxOmega_ne_zero_of_den_ne_zero hκ.ne hx hρ_pos ht hden
  have hh_pos := refractorAuxH_pos κ p hx hρ_pos
  have h1x_pos : 0 < 1 - x ⬝ᵥ x := sub_pos.mpr hx
  have hs_pos : 0 < Real.sqrt (1 - x ⬝ᵥ x) := Real.sqrt_pos.mpr h1x_pos
  have hlast_eq : refractorMap κ ρ x (Fin.last m) = κ⁻¹ * ω * Real.sqrt (1 - x ⬝ᵥ x) :=
    refractDir_upperSphere_last κ p hx.le
  have hlast_ne : refractorMap κ ρ x (Fin.last m) ≠ 0 := by
    rw [hlast_eq]; exact mul_ne_zero (mul_ne_zero (inv_ne_zero hκ.ne) hω_ne) hs_pos.ne'
  have hJ_det := det_refractorFullJacobian_eq hκ.ne hx hρ_pos hρ_diff hp_diff ht hlast_ne
  have hDy_det : (vecJacobian (refractorProjMap κ ρ) x).det =
      (κ⁻¹) ^ m * (refractorMatC x p dph (ρ x) h).det * (CInv * B + coordHessian ρ x).det := by
    rw [refractorProjJacobian_eq hκ.ne hx hρ_pos hρ_diff hp_diff ht]
    simpa [Fintype.card_fin] using
      det_inv_smul_refractorMatC_add_mul hh_pos.ne' h1x_pos.ne' hden κ B (coordHessian ρ x)
  have hC_det : (refractorMatC x p dph (ρ x) h).det =
      h ^ m * (1 - x ⬝ᵥ x) * (1 - h⁻¹ * ((ρ x / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ dph) := by
    simpa [Fintype.card_fin] using det_refractorMatC p dph (ρ x) hh_pos.ne' h1x_pos.ne'
  have hC_ne : (refractorMatC x p dph (ρ x) h).det ≠ 0 := by
    rw [hC_det]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero m hh_pos.ne') h1x_pos.ne') hden
  have hDy_bound : |(vecJacobian (refractorProjMap κ ρ) x).det| ≤
      fVal * tVal * |ω| / (|κ| * gVal) := by
    have hmul := mul_le_mul_of_nonneg_left hJac (abs_nonneg (refractorMap κ ρ x (Fin.last m)))
    rw [← abs_mul, hJ_det, ← mul_assoc, mul_inv_cancel₀ hlast_ne, one_mul, hlast_eq, abs_mul,
      abs_mul, abs_inv, abs_of_pos hs_pos] at hmul
    exact hmul.trans_eq (by field_simp [hs_pos.ne', hκ.ne, hg_pos.ne'])
  have hκm : |κ| ^ m = |κ| * |κ| ^ (m - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have hC_abs : |(refractorMatC x p dph (ρ x) h).det| =
      h ^ m * (1 - x ⬝ᵥ x) * |1 - h⁻¹ * ((ρ x / (1 - x ⬝ᵥ x)) • x - p) ⬝ᵥ dph| := by
    rw [hC_det, abs_mul, abs_mul, abs_of_pos (pow_pos hh_pos m), abs_of_pos h1x_pos]
  rw [add_comm (coordHessian ρ x), show |(CInv * B + coordHessian ρ x).det| =
      |κ| ^ m * |(vecJacobian (refractorProjMap κ ρ) x).det| /
        |(refractorMatC x p dph (ρ x) h).det| by
    rw [eq_div_iff (abs_ne_zero.mpr hC_ne), mul_comm, ← abs_mul,
      show (refractorMatC x p dph (ρ x) h).det * (CInv * B + coordHessian ρ x).det =
        κ ^ m * (vecJacobian (refractorProjMap κ ρ) x).det by
        rw [hDy_det, inv_pow]; field_simp [hκ.ne], abs_mul, abs_pow]]
  have hnum : |κ| ^ m * |(vecJacobian (refractorProjMap κ ρ) x).det| ≤
      fVal * tVal * |κ| ^ (m - 1) * |ω| / gVal :=
    (mul_le_mul_of_nonneg_left hDy_bound (by positivity)).trans_eq
      (by rw [hκm]; field_simp [hκ.ne, hg_pos.ne'])
  exact (div_le_div_of_nonneg_right hnum (abs_nonneg _)).trans_eq
    (by rw [hC_abs]; field_simp [hg_pos.ne', hh_pos.ne', h1x_pos.ne', hden])

private lemma contDiffAt_two_properties {m : ℕ} {ρ : (Fin m → ℝ) → ℝ} {x₀ : Fin m → ℝ}
    (hρ : ContDiffAt ℝ 2 ρ x₀) :
    (∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ ρ x) ∧ (∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ (coordGrad ρ) x) ∧
      ContinuousAt (coordGrad ρ) x₀ ∧ ContinuousAt (coordHessian ρ) x₀ := by
  obtain ⟨f', ⟨u, hu, hff'⟩, hf'_c1⟩ :=
    contDiffAt_succ_iff_hasFDerivAt.mp (hρ : ContDiffAt ℝ ((1 : ℕ) + 1) ρ x₀)
  obtain ⟨f'', ⟨u', hu', hff''⟩, hf''_c0⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf'_c1
  obtain ⟨W, hW_sub, hW_open, hx₀W⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hu hu')
  have hW_nhds : W ∈ 𝓝 x₀ := hW_open.mem_nhds hx₀W
  have hgrad_W : ∀ x ∈ W, (fun x i ↦ f' x (Pi.single i 1)) x = coordGrad ρ x := fun x hxW ↦
    funext fun i ↦ by rw [coordGrad_apply, (hff' x (hW_sub hxW).1).fderiv]
  have hdiff_grad_f' : ∀ x ∈ W, HasFDerivAt (fun x i ↦ f' x (Pi.single i 1))
      (ContinuousLinearMap.pi fun i ↦
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Fin m → ℝ)).comp (f'' x)) x :=
    fun x hxW ↦ hasFDerivAt_pi.mpr fun i ↦
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Fin m → ℝ)).hasFDerivAt.comp x
        (hff'' x (hW_sub hxW).2)
  have hhess_ev : coordHessian ρ =ᶠ[𝓝 x₀]
      fun x ↦ Matrix.of fun i j ↦ f'' x (Pi.single j 1) (Pi.single i 1) := by
    filter_upwards [hW_nhds] with x hxW
    have hd := (hdiff_grad_f' x hxW).congr_of_eventuallyEq
      (eventually_of_mem (hW_open.mem_nhds hxW) fun y hy ↦ (hgrad_W y hy).symm)
    ext i j; rw [coordHessian_apply, Matrix.of_apply, fderiv_apply hd.differentiableAt i, hd.fderiv]
    simp
  refine ⟨eventually_of_mem hW_nhds fun x hxW ↦ (hff' x (hW_sub hxW).1).differentiableAt,
    eventually_of_mem hW_nhds fun x hxW ↦ ((hdiff_grad_f' x hxW).congr_of_eventuallyEq
      (eventually_of_mem (hW_open.mem_nhds hxW) fun y hy ↦ (hgrad_W y hy).symm)).differentiableAt,
    ((hdiff_grad_f' x₀ hx₀W).continuousAt).congr_of_eventuallyEq
      (eventually_of_mem hW_nhds fun x hx ↦ (hgrad_W x hx).symm), ?_⟩
  exact (continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Fin m → ℝ)).continuous.continuousAt.comp
      (((ContinuousLinearMap.apply ℝ ((Fin m → ℝ) →L[ℝ] ℝ)
        (Pi.single j (1 : ℝ) : Fin m → ℝ)).continuous.continuousAt).comp
        hf''_c0.continuousAt))).congr_of_eventuallyEq hhess_ev

/-- Continuity of second-order chart data and the refracted direction map near a `C^2` point
`x₀`. -/
lemma refractor_c2_cont_data {m : ℕ} {κ : ℝ} (hκ : κ ≠ 0) {x₀ : Fin m → ℝ}
    (hx₀ : x₀ ⬝ᵥ x₀ < 1) {ρ : (Fin m → ℝ) → ℝ} (hρ_c2 : ContDiffAt ℝ 2 ρ x₀)
    (hρ_pos : 0 < ρ x₀)
    (ht : 0 < (ρ x₀ / Real.sqrt (normalRadicand x₀ (ρ x₀) (coordGrad ρ x₀))) ^ 2 - (1 - κ ^ 2)) :
    let p := coordGrad ρ; let h := fun x ↦ refractorAuxH κ x (ρ x) (p x)
    let M := fun x : Fin m → ℝ ↦ κ⁻¹ • (refractorMatB x (p x)
        (refractorGradXH κ x (ρ x) (p x)) (ρ x) (h x) (refractorDerivZH κ x (ρ x) (p x)) +
      refractorMatC x (p x) (refractorGradPH κ x (ρ x) (p x)) (ρ x) (h x) * coordHessian ρ x)
    (∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ ρ x) ∧ (∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ p x) ∧
      (∀ᶠ x in 𝓝 x₀, 0 < ρ x) ∧
      (∀ᶠ x in 𝓝 x₀, 0 < (ρ x / Real.sqrt (normalRadicand x (ρ x) (p x))) ^ 2 - (1 - κ ^ 2)) ∧
      ContinuousAt M x₀ ∧ ContinuousAt (refractorMap κ ρ) x₀ := by
  obtain ⟨hdiff_ρ, hdiff_grad, hcont_grad, hcont_hess⟩ := contDiffAt_two_properties hρ_c2
  have hρ_c := hρ_c2.continuousAt
  have hp_c : ∀ j : Fin m, ContinuousAt (fun x ↦ coordGrad ρ x j) x₀ :=
    fun j ↦ continuousAt_pi.mp hcont_grad j
  have hsQ_pos := Real.sqrt_pos.mpr (normalRadicand_pos_of_ne_zero (coordGrad ρ x₀) hx₀ hρ_pos.ne')
  let sQ := fun x : Fin m → ℝ ↦ Real.sqrt (normalRadicand x (ρ x) (coordGrad ρ x))
  have hs_c : ContinuousAt sQ x₀ := ContinuousAt.sqrt <| by
    simp_rw [normalRadicand_def]
    exact (hρ_c.pow 2 |>.add (continuousAt_dotProduct hcont_grad hcont_grad)).sub
      ((continuousAt_dotProduct hcont_grad continuousAt_id).pow 2)
  let tFn := fun x : Fin m → ℝ ↦ ρ x / sQ x
  let Φ'Fn := fun x : Fin m → ℝ ↦ 1 + tFn x / Real.sqrt (tFn x ^ 2 - (1 - κ ^ 2))
  let cQFn := fun x : Fin m → ℝ ↦
    -(Φ'Fn x * ρ x / (2 * sQ x ^ 4) + refractionPhi κ (tFn x) / (2 * sQ x ^ 3))
  have htFn_c : ContinuousAt tFn x₀ := hρ_c.div hs_c hsQ_pos.ne'
  have hdot_c : Continuous (fun x : Fin m → ℝ ↦ x ⬝ᵥ x) :=
    continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_dotProduct continuousAt_id continuousAt_id
  have hρ_ev : ∀ᶠ x in 𝓝 x₀, 0 < ρ x := hρ_c.eventually (isOpen_Ioi.mem_nhds hρ_pos)
  have ht_ev : ∀ᶠ x in 𝓝 x₀, 0 < tFn x ^ 2 - (1 - κ ^ 2) :=
    ((htFn_c.pow 2).sub continuousAt_const).eventually (isOpen_Ioi.mem_nhds ht)
  have hh_c : ContinuousAt (fun x ↦ refractorAuxH κ x (ρ x) (coordGrad ρ x)) x₀ := by
    simp_rw [refractorAuxH_def]
    exact ((continuous_refractionPhi κ).continuousAt.comp htFn_c).div hs_c hsQ_pos.ne'
  have hpx_c := continuousAt_dotProduct hcont_grad continuousAt_id; have hsum_c := hρ_c.add hpx_c
  have hΦ'_c : ContinuousAt Φ'Fn x₀ := continuousAt_const.add
    (htFn_c.div ((htFn_c.pow 2).sub continuousAt_const).sqrt (Real.sqrt_pos.mpr ht).ne')
  have hcQ_c : ContinuousAt cQFn x₀ :=
    ((hΦ'_c.mul hρ_c).div (continuousAt_const.mul (hs_c.pow 4))
      (mul_ne_zero (by norm_num) (pow_ne_zero 4 hsQ_pos.ne'))).add
      (((continuous_refractionPhi κ).continuousAt.comp htFn_c).div
        (continuousAt_const.mul (hs_c.pow 3))
        (mul_ne_zero (by norm_num) (pow_ne_zero 3 hsQ_pos.ne'))) |>.neg
  have hev : ∀ᶠ x in 𝓝 x₀,
      refractorGradXH κ x (ρ x) (coordGrad ρ x) =
        (-2 * cQFn x * (coordGrad ρ x ⬝ᵥ x)) • coordGrad ρ x ∧
      refractorDerivZH κ x (ρ x) (coordGrad ρ x) = Φ'Fn x / sQ x ^ 2 + 2 * cQFn x * ρ x ∧
      refractorGradPH κ x (ρ x) (coordGrad ρ x) =
        (2 * cQFn x) • coordGrad ρ x - (2 * cQFn x * (coordGrad ρ x ⬝ᵥ x)) • x := by
    filter_upwards [(isOpen_lt hdot_c continuous_const).mem_nhds hx₀, hρ_ev, ht_ev] with
      x hbx hρx htx
    exact refractorAuxH_partials_eq hκ (normalRadicand_pos_of_ne_zero _ hbx hρx.ne') htx
  have hdxh_c : ContinuousAt (fun x ↦ refractorGradXH κ x (ρ x) (coordGrad ρ x)) x₀ :=
    ((continuousAt_const.mul hcQ_c |>.mul hpx_c).smul hcont_grad).congr_of_eventuallyEq
      (hev.mono fun _ h ↦ h.1)
  have hhz_c : ContinuousAt (fun x ↦ refractorDerivZH κ x (ρ x) (coordGrad ρ x)) x₀ :=
    ((hΦ'_c.div (hs_c.pow 2) (pow_ne_zero 2 hsQ_pos.ne')).add
      ((continuousAt_const.mul hcQ_c).mul hρ_c)).congr_of_eventuallyEq (hev.mono fun _ h ↦ h.2.1)
  have hdph_c : ContinuousAt (fun x ↦ refractorGradPH κ x (ρ x) (coordGrad ρ x)) x₀ :=
    (((continuousAt_const.mul hcQ_c).smul hcont_grad).sub
      (((continuousAt_const.mul hcQ_c).mul hpx_c).smul continuousAt_id)).congr_of_eventuallyEq
      (hev.mono fun _ h ↦ h.2.2)
  have hmat_c : ContinuousAt (fun x ↦ κ⁻¹ • (refractorMatB x (coordGrad ρ x)
      (refractorGradXH κ x (ρ x) (coordGrad ρ x)) (ρ x) (refractorAuxH κ x (ρ x) (coordGrad ρ x))
      (refractorDerivZH κ x (ρ x) (coordGrad ρ x)) + refractorMatC x (coordGrad ρ x)
      (refractorGradPH κ x (ρ x) (coordGrad ρ x)) (ρ x) (refractorAuxH κ x (ρ x) (coordGrad ρ x)) *
      coordHessian ρ x)) x₀ := by
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ continuousAt_const.mul ?_
    simp only [Matrix.add_apply, Matrix.mul_apply]
    have hB : ContinuousAt (fun x ↦ refractorMatB x (coordGrad ρ x) (refractorGradXH κ x (ρ x)
        (coordGrad ρ x)) (ρ x) (refractorAuxH κ x (ρ x) (coordGrad ρ x))
        (refractorDerivZH κ x (ρ x) (coordGrad ρ x)) i j) x₀ := by
      simp only [refractorMatB_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact ((((continuousAt_const.sub (hsum_c.mul hh_c)).mul continuousAt_const).sub
        (((hsum_c.mul (continuous_apply i).continuousAt).sub (hp_c i)).mul
          (continuousAt_pi.mp hdxh_c j))).sub ((continuous_apply i).continuousAt.mul
        (((continuousAt_const.mul hh_c).add (hhz_c.mul hsum_c)).mul (hp_c j)))).add
        (hhz_c.mul ((hp_c i).mul (hp_c j)))
    have hC : ∀ k : Fin m, ContinuousAt (fun x ↦ refractorMatC x (coordGrad ρ x)
        (refractorGradPH κ x (ρ x) (coordGrad ρ x)) (ρ x) (refractorAuxH κ x (ρ x) (coordGrad ρ x))
        i k) x₀ := fun k ↦ by
      simp only [refractorMatC_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (((hsum_c.neg.mul (continuous_apply i).continuousAt).add (hp_c i)).mul
        (continuousAt_pi.mp hdph_c k)).add (hh_c.mul (continuousAt_const.sub
          ((continuous_apply i).continuousAt.mul (continuous_apply k).continuousAt)))
    exact hB.add (tendsto_finsetSum _ fun k _ ↦
      (hC k).mul (continuousAt_pi.mp (continuousAt_pi.mp hcont_hess k) j))
  have hmap_c : ContinuousAt (refractorMap κ ρ) x₀ := by
    have hX_c : ContinuousAt upperSphereLift x₀ := by
      rw [← funext hemisphereLift_one]; exact (continuous_hemisphereLift 1).continuousAt
    have hvec_c : ContinuousAt (fun x ↦ liftVec ((ρ x + coordGrad ρ x ⬝ᵥ x) • x - coordGrad ρ x)
        (Real.sqrt (1 - x ⬝ᵥ x) * (ρ x + coordGrad ρ x ⬝ᵥ x))) x₀ := by
      convert (liftVecCLM m).continuous.continuousAt.comp (((hsum_c.smul continuousAt_id).sub
        hcont_grad).prodMk (((continuousAt_const (y := (1 : ℝ))).sub hdot_c.continuousAt).sqrt.mul
          hsum_c)) using 1; ext x i; simp [liftVecCLM_apply]
    have hν_c : ContinuousAt (fun x ↦ refractorOuterNormal x (coordGrad ρ x) (ρ x)) x₀ := by
      simp_rw [refractorOuterNormal_def]; exact (hs_c.inv₀ hsQ_pos.ne').smul hvec_c
    change ContinuousAt (fun x ↦ refractorMap κ ρ x) x₀; simp_rw [refractorMap_def, refractDir_def]
    exact (continuousAt_const (y := κ⁻¹)).smul (hX_c.sub
      (((continuous_refractionPhi κ).continuousAt.comp (hX_c.inner hν_c)).smul hν_c))
  exact ⟨hdiff_ρ, hdiff_grad, hρ_ev, ht_ev, hmat_c, hmap_c⟩

/-- Repaired Monge–Ampère determinant bound from the local spherical energy inequality on an open
neighborhood `U₀ ⊆ unitBall m`. -/
theorem mongeAmpere_inequality_of_energy_inequality {m : ℕ} (hm : 1 ≤ m) {κ : ℝ} (hκ : κ < 0)
    {U₀ : Set (Fin m → ℝ)} (hU₀_open : IsOpen U₀) (hU₀_sub : U₀ ⊆ unitBall m)
    {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ U₀) {ρ : (Fin m → ℝ) → ℝ} (hρ_c2 : ContDiffAt ℝ 2 ρ x₀)
    (hρ_pos : 0 < ρ x₀)
    (ht : 0 < (ρ x₀ / Real.sqrt (normalRadicand x₀ (ρ x₀) (coordGrad ρ x₀))) ^ 2 - (1 - κ ^ 2))
    (hden : 1 - (refractorAuxH κ x₀ (ρ x₀) (coordGrad ρ x₀))⁻¹ *
      ((ρ x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - coordGrad ρ x₀) ⬝ᵥ
        refractorGradPH κ x₀ (ρ x₀) (coordGrad ρ x₀) ≠ 0)
    {T : (Fin m → ℝ) → UnitSphere (m + 1)}
    (hT_eq : ∀ x ∈ U₀, (T x : EuclideanSpace ℝ (Fin (m + 1))) = refractorMap κ ρ x)
    (hT_inj : InjOn T U₀) {f t g : UnitSphere (m + 1) → ℝ}
    (hf_int : IntegrableOn (fun u ↦ f u * t u) (upperSphereUnit '' U₀) (sphereMeasure (m + 1)))
    (hg_int : IntegrableOn g (T '' U₀) (sphereMeasure (m + 1)))
    (hf_cont : ContinuousAt f (upperSphereUnit x₀)) (ht_cont : ContinuousAt t (upperSphereUnit x₀))
    (hg_cont : ContinuousAt g (T x₀)) (hg_pos : 0 < g (T x₀))
    (hEnergy : ∀ U, IsOpen U → U ⊆ U₀ →
      ∫ u in T '' U, g u ∂(sphereMeasure (m + 1)) ≤
        ∫ u in upperSphereUnit '' U, f u * t u ∂(sphereMeasure (m + 1))) :
    let p := coordGrad ρ x₀; let h := refractorAuxH κ x₀ (ρ x₀) p
    let ω := refractorAuxOmega κ x₀ (ρ x₀) p; let dxh := refractorGradXH κ x₀ (ρ x₀) p
    let hz := refractorDerivZH κ x₀ (ρ x₀) p; let dph := refractorGradPH κ x₀ (ρ x₀) p
    let B := refractorMatB x₀ p dxh (ρ x₀) h hz; let CInv := refractorMatCInv x₀ p dph (ρ x₀) h
    |(coordHessian ρ x₀ + CInv * B).det| ≤ f (upperSphereUnit x₀) * t (upperSphereUnit x₀) *
      |κ| ^ (m - 1) * |ω| / (g (T x₀) * (1 - x₀ ⬝ᵥ x₀) * h ^ m *
        |1 - h⁻¹ * ((ρ x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - p) ⬝ᵥ dph|) := by
  obtain ⟨hdiff_ρ, hdiff_grad, hρ_ev, ht_ev, hmat_c, hmap_c⟩ :=
    refractor_c2_cont_data hκ.ne (hU₀_sub hx₀) hρ_c2 hρ_pos ht
  obtain ⟨V, hV_sub, hV_open, hx₀V⟩ := _root_.mem_nhds_iff.mp
    (Filter.inter_mem (hU₀_open.mem_nhds hx₀) (hdiff_ρ.and (hdiff_grad.and (hρ_ev.and ht_ev))))
  have hV_U0 : V ⊆ U₀ := fun x hxV ↦ (hV_sub hxV).1
  have hV_nhds : V ∈ 𝓝 x₀ := hV_open.mem_nhds hx₀V
  have hω_ne : refractorAuxOmega κ x₀ (ρ x₀) (coordGrad ρ x₀) ≠ 0 :=
    refractorAuxOmega_ne_zero_of_den_ne_zero hκ.ne (hU₀_sub hx₀) hρ_pos ht hden
  let y : (Fin m → ℝ) → (Fin m → ℝ) := fun u i ↦ (T u : EuclideanSpace ℝ (Fin (m + 1))) i.castSucc
  have hy_ev : ∀ x ∈ V, y =ᶠ[𝓝 x] refractorProjMap κ ρ := fun x hxV ↦
    eventually_of_mem (hV_open.mem_nhds hxV) fun u hu ↦ funext fun i ↦
      congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v i.castSucc) (hT_eq u (hV_U0 hu))
  have hy_diff : ∀ x ∈ V, DifferentiableAt ℝ y x := fun x hxV ↦
    ((hasFDerivAt_refractorProjMap hκ.ne (hU₀_sub (hV_U0 hxV)) (hV_sub hxV).2.2.2.1
      (hV_sub hxV).2.1 (hV_sub hxV).2.2.1 (hV_sub hxV).2.2.2.2).differentiableAt
    ).congr_of_eventuallyEq (hy_ev x hxV)
  have hDetCont : ContinuousAt (fun x ↦ (fderiv ℝ y x).det) x₀ :=
    ((continuous_id.matrix_det).continuousAt.comp hmat_c).congr_of_eventuallyEq
      (eventually_of_mem hV_nhds fun x hxV ↦ by
        have hp_x := (hasFDerivAt_refractorProjMap hκ.ne (hU₀_sub (hV_U0 hxV))
          (hV_sub hxV).2.2.2.1 (hV_sub hxV).2.1 (hV_sub hxV).2.2.1
          (hV_sub hxV).2.2.2.2).differentiableAt; dsimp only
        rw [(hy_ev x hxV).fderiv_eq, det_fderiv_eq_vecJacobian_det hp_x,
          refractorProjJacobian_eq hκ.ne (hU₀_sub (hV_U0 hxV)) (hV_sub hxV).2.2.2.1
            (hV_sub hxV).2.1 (hV_sub hxV).2.2.1 (hV_sub hxV).2.2.2.2]; rfl)
  have hContT : ContinuousAt T x₀ := tendsto_subtype_rng.mpr (hmap_c.congr_of_eventuallyEq
    (eventually_of_mem hV_nhds fun x hxV ↦ hT_eq x (hV_U0 hxV)))
  have hy_last : (T x₀ : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) ≠ 0 := by
    rw [hT_eq x₀ hx₀, refractorMap_def, refractDir_upperSphere_last κ _ (hU₀_sub hx₀).le]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hκ.ne) hω_ne)
      (Real.sqrt_pos.mpr (sub_pos.mpr (hU₀_sub hx₀))).ne'
  have hJac := jacobian_bound_of_energy_inequality hV_open (hV_U0.trans hU₀_sub) hx₀V
    (hT_inj.mono hV_U0) hy_diff hDetCont hContT hy_last
    (hf_int.mono_set (Set.image_mono hV_U0)) (hg_int.mono_set (Set.image_mono hV_U0))
    hf_cont ht_cont hg_cont hg_pos fun U hUo hUV ↦ hEnergy U hUo (hUV.trans hV_U0)
  rw [← show |(refractorFullJacobian κ ρ x₀).det| =
      |((T x₀ : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m))⁻¹ * (fderiv ℝ y x₀).det| by
    rw [det_refractorFullJacobian_eq hκ.ne (hU₀_sub hx₀) hρ_pos (hV_sub hx₀V).2.1
      (hV_sub hx₀V).2.2.1 ht (by simpa [hT_eq x₀ hx₀] using hy_last),
      (hy_ev x₀ hx₀V).fderiv_eq, det_fderiv_eq_vecJacobian_det
      ((hasFDerivAt_refractorProjMap hκ.ne (hU₀_sub hx₀) hρ_pos (hV_sub hx₀V).2.1
        (hV_sub hx₀V).2.2.1 ht).differentiableAt),
      show (T x₀ : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) =
        refractorMap κ ρ x₀ (Fin.last m) from
        congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v (Fin.last m)) (hT_eq x₀ hx₀)]] at hJac
  exact mongeAmpere_inequality_of_jacobian_bound hm hκ (hU₀_sub hx₀) hρ_pos
    (hV_sub hx₀V).2.1 (hV_sub hx₀V).2.2.1 ht hden hg_pos hJac

/-! ### 2. Chart-to-Refractor Normal and Direction Identification -/

private lemma refractorOuterNormal_eq_of_isLocalExtr {m : ℕ} {κ : ℝ} (hκ : κ < 0) (hκ1 : κ ≠ -1)
    {x : Fin m → ℝ} (hx_ball : x ⬝ᵥ x < 1) {ρ : (Fin m → ℝ) → ℝ}
    (hρ_diff : DifferentiableAt ℝ ρ x) (hρ_pos : 0 < ρ x) {m₀ : UnitSphere (m + 1)}
    (hextr : IsLocalExtr (fun u ↦ ρ u - κ * ⟪(m₀ : EuclideanSpace ℝ (Fin (m + 1))),
      refractorSurface ρ u⟫_ℝ) x)
    (hOut : 0 < 1 - κ * ⟪(upperSphereUnit x : EuclideanSpace ℝ (Fin (m + 1))),
      (m₀ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)
    (hsnell : ∃ ν, SnellRefracts κ (upperSphereUnit x) m₀ ν) :
    (m₀ : EuclideanSpace ℝ (Fin (m + 1))) = refractorMap κ ρ x ∧
      refractorOuterNormal x (coordGrad ρ x) (ρ x) =
        ‖upperSphereLift x - κ • (m₀ : EuclideanSpace ℝ (Fin (m + 1)))‖⁻¹ •
          (upperSphereLift x - κ • (m₀ : EuclideanSpace ℝ (Fin (m + 1)))) := by
  let E := EuclideanSpace ℝ (Fin (m + 1)); let w : E := upperSphereLift x - κ • (m₀ : E)
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm (sub_eq_zero.mp h0)
    rw [upperSphereLift_norm_eq_one hx_ball.le, norm_smul, Real.norm_eq_abs,
      norm_eq_of_mem_sphere m₀, mul_one, abs_of_neg hκ] at hn; exact hκ1 (by linarith)
  let ν : E := ‖w‖⁻¹ • w
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have hSurf_diff := (hasFDerivAt_refractorSurface hx_ball hρ_diff).differentiableAt
  have hOrtho : ∀ k : Fin m, ⟪fderiv ℝ (refractorSurface ρ) x (Pi.single k 1), ν⟫_ℝ = 0 := by
    intro k
    have hm_fd := ((innerSL ℝ (m₀ : E)).hasFDerivAt.comp x hSurf_diff.hasFDerivAt).const_mul κ
    have hk0 := congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ ↦ L (Pi.single k 1))
      ((hρ_diff.hasFDerivAt.sub hm_fd).fderiv.symm.trans (IsLocalExtr.fderiv_eq_zero hextr))
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      zero_apply, smul_eq_mul] at hk0
    have hX_inner : ⟪upperSphereLift x, fderiv ℝ (refractorSurface ρ) x (Pi.single k 1)⟫_ℝ =
        fderiv ℝ ρ x (Pi.single k 1) := by
      rw [fderiv_refractorSurface_single hx_ball hρ_diff k, upperSphereLift_def, liftVec_inner,
        ← coordGrad_apply ρ x k]
      have h1x_pos : 0 < 1 - x ⬝ᵥ x := sub_pos.mpr hx_ball
      have hs_ne : Real.sqrt (1 - x ⬝ᵥ x) ≠ 0 := (Real.sqrt_pos.mpr h1x_pos).ne'
      have hdiv : Real.sqrt (1 - x ⬝ᵥ x) * (ρ x * x k / Real.sqrt (1 - x ⬝ᵥ x)) = ρ x * x k := by
        field_simp [hs_ne]
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_single, smul_eq_mul,
        smul_eq_mul, mul_one, mul_sub, mul_comm (coordGrad ρ x k) (Real.sqrt _),
        ← mul_assoc (Real.sqrt _), Real.mul_self_sqrt h1x_pos.le, hdiv]; ring
    have hw_inner : ⟪fderiv ℝ (refractorSurface ρ) x (Pi.single k 1), w⟫_ℝ = 0 := by
      rw [real_inner_comm, inner_sub_left, real_inner_smul_left, hX_inner, hk0]
    rw [real_inner_smul_right, hw_inner, mul_zero]
  have hOut_pos : 0 < ⟪upperSphereLift x, ν⟫_ℝ := by
    have hxw : ⟪upperSphereLift x, w⟫_ℝ = 1 - κ * ⟪(upperSphereUnit x : E), (m₀ : E)⟫_ℝ := by
      dsimp only [w]; rw [← upperSphereUnit_coe_of_le hx_ball.le, inner_sub_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, real_inner_smul_right]
    rw [real_inner_smul_right, hxw]; exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hw_ne)) hOut
  have hν_eq : ν = refractorOuterNormal x (coordGrad ρ x) (ρ x) :=
    refractorOuterNormal_unique hx_ball hρ_pos hρ_diff hν_norm hOrtho hOut_pos
  obtain ⟨ν', hsnell'⟩ := hsnell
  have hν'_eq : (ν' : E) = refractorOuterNormal x (coordGrad ρ x) (ρ x) := by
    rw [snellRefracts_normal_eq hκ hκ1 hsnell', upperSphereUnit_coe_of_le hx_ball.le]; exact hν_eq
  exact ⟨by rw [← snellRefracts_refractDir_eq hκ.ne hsnell', hν'_eq,
    upperSphereUnit_coe_of_le hx_ball.le, refractorMap_def], hν_eq.symm⟩

/-- Supporting hyperboloid directions identify with `refractorMap`, with positive Snell radicand. -/
theorem isHyperboloidRefractor_eq_refractorMap {m : ℕ} {κ ε : ℝ} (hκ : κ < -1) (hε : 0 < ε)
    {U₀ : Set (Fin m → ℝ)} (hU₀_open : IsOpen U₀) (hU₀_sub : U₀ ⊆ unitBall m)
    {x : Fin m → ℝ} (hx : x ∈ U₀) {S : Set (UnitSphere (m + 1))} (hUS : upperSphereUnit '' U₀ ⊆ S)
    {ρ : UnitSphere (m + 1) → ℝ} (hρ_diff : DifferentiableAt ℝ (fun u ↦ ρ (upperSphereUnit u)) x)
    (hρ_pos : 0 < ρ (upperSphereUnit x)) {m₀ : UnitSphere (m + 1)} {b : ℝ}
    (hsep : 1 / κ + ε ≤ ⟪(upperSphereUnit x : EuclideanSpace ℝ (Fin (m + 1))),
      (m₀ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)
    (hsupp : IsSupportingHyperboloid κ S ρ (upperSphereUnit x) m₀ b) :
    let ρChart : (Fin m → ℝ) → ℝ := fun u ↦ ρ (upperSphereUnit u)
    (m₀ : EuclideanSpace ℝ (Fin (m + 1))) = refractorMap κ ρChart x ∧
      0 < (ρChart x / Real.sqrt (normalRadicand x (ρChart x) (coordGrad ρChart x))) ^ 2 -
        (1 - κ ^ 2) := by
  intro ρChart; let E := EuclideanSpace ℝ (Fin (m + 1))
  let g : (Fin m → ℝ) → ℝ := fun u ↦ ρChart u - κ * ⟪(m₀ : E), refractorSurface ρChart u⟫_ℝ
  have hden_pos : 0 < 1 - κ * ⟪(m₀ : E), (upperSphereUnit x : E)⟫_ℝ :=
    one_sub_mul_inner_pos_of_inv_add_le (by linarith) hε (by rwa [real_inner_comm])
  have hden_cont : Continuous fun u : Fin m → ℝ ↦ 1 - κ * ⟪(m₀ : E), (upperSphereUnit u : E)⟫_ℝ :=
    continuous_const.sub (continuous_const.mul (continuous_const.inner
      (continuous_subtype_val.comp (continuous_hemisphereUnit 1 (by norm_num)))))
  have hmin : IsLocalMin g x := by
    have hg_eq : ∀ u ∈ U₀, g u = ρ (upperSphereUnit u) *
        (1 - κ * ⟪(m₀ : E), (upperSphereUnit u : E)⟫_ℝ) := fun u hu ↦ by
      dsimp [g, ρChart]
      rw [refractorSurface_def, inner_smul_right, ← upperSphereUnit_coe_of_le (hU₀_sub hu).le]; ring
    have hgx : g x = b := by
      rw [hg_eq x hx, hsupp.2.1, hyperboloidRadius_def, div_mul_cancel₀ _ hden_pos.ne']
    filter_upwards [Filter.inter_mem (hU₀_open.mem_nhds hx)
      ((isOpen_lt continuous_const hden_cont).mem_nhds hden_pos)] with u ⟨hu, hden_u⟩
    rw [hgx, hg_eq u hu]; exact (div_le_iff₀ hden_u).mp (hsupp.2.2 _ (hUS ⟨u, hu, rfl⟩))
  have hm₀_eq := (refractorOuterNormal_eq_of_isLocalExtr (by linarith) (by linarith) (hU₀_sub hx)
    hρ_diff hρ_pos (Or.inl hmin) (by rwa [real_inner_comm])
    ((snellRefracts_iff_inner_ge_inv hκ (upperSphereUnit x) m₀).mpr (by linarith))).1
  have hκsq : 1 < κ ^ 2 := by nlinarith
  exact ⟨hm₀_eq, by nlinarith [sq_nonneg (ρChart x /
    Real.sqrt (normalRadicand x (ρChart x) (coordGrad ρChart x)))]⟩

/-- Supporting ellipsoid directions identify with `refractorMap`, with positive Snell radicand. -/
theorem isEllipsoidRefractor_eq_refractorMap {m : ℕ} {κ ε : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    (hε : 0 < ε) {U₀ : Set (Fin m → ℝ)} (hU₀_open : IsOpen U₀) (hU₀_sub : U₀ ⊆ unitBall m)
    {x : Fin m → ℝ} (hx : x ∈ U₀) {S : Set (UnitSphere (m + 1))} (hUS : upperSphereUnit '' U₀ ⊆ S)
    {ρ : UnitSphere (m + 1) → ℝ} (hρ_diff : DifferentiableAt ℝ (fun u ↦ ρ (upperSphereUnit u)) x)
    (hρ_pos : 0 < ρ (upperSphereUnit x)) {m₀ : UnitSphere (m + 1)} {b : ℝ}
    (hsep : κ + ε ≤ ⟪(upperSphereUnit x : EuclideanSpace ℝ (Fin (m + 1))),
      (m₀ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)
    (hsupp : IsSupportingEllipsoid κ S ρ (upperSphereUnit x) m₀ b) :
    let ρChart : (Fin m → ℝ) → ℝ := fun u ↦ ρ (upperSphereUnit u)
    (m₀ : EuclideanSpace ℝ (Fin (m + 1))) = refractorMap κ ρChart x ∧
      0 < (ρChart x / Real.sqrt (normalRadicand x (ρChart x) (coordGrad ρChart x))) ^ 2 -
        (1 - κ ^ 2) := by
  intro ρChart; let E := EuclideanSpace ℝ (Fin (m + 1))
  let g : (Fin m → ℝ) → ℝ := fun u ↦ ρChart u - κ * ⟪(m₀ : E), refractorSurface ρChart u⟫_ℝ
  have hg_eq : ∀ u ∈ U₀, g u = ρ (upperSphereUnit u) *
      (1 - κ * ⟪(m₀ : E), (upperSphereUnit u : E)⟫_ℝ) := fun u hu ↦ by
    dsimp [g, ρChart]
    rw [refractorSurface_def, inner_smul_right, ← upperSphereUnit_coe_of_le (hU₀_sub hu).le]; ring
  have hmax : IsLocalMax g x := by
    have hgx : g x = b := by rw [hg_eq x hx, supporting_ellipsoid_b_eq hκ₁ hκ₂ hsupp]
    filter_upwards [hU₀_open.mem_nhds hx] with u hu
    rw [hgx, hg_eq u hu]; exact (le_div_iff₀ (one_sub_mul_inner_pos_of_neg_one_lt_unit hκ₁ hκ₂ m₀
      (upperSphereUnit u))).mp (hsupp.2.2 _ (hUS ⟨u, hu, rfl⟩))
  obtain ⟨hm₀_eq, hrad_eq⟩ := refractorOuterNormal_eq_of_isLocalExtr hκ₂ hκ₁.ne' (hU₀_sub hx)
    hρ_diff hρ_pos (Or.inr hmax) (one_sub_mul_inner_pos_of_neg_one_lt_unit hκ₁ hκ₂
      (upperSphereUnit x) m₀) ((snellRefracts_iff_inner_ge hκ₁ hκ₂ (upperSphereUnit x) m₀).mpr
      (by linarith))
  refine ⟨hm₀_eq, ?_⟩
  let w : E := (upperSphereUnit x : E) - κ • (m₀ : E)
  have hw_sq : ‖w‖ ^ 2 = 1 - 2 * κ * ⟪(upperSphereUnit x : E), (m₀ : E)⟫_ℝ + κ ^ 2 := by
    dsimp [w]; rw [norm_sub_sq_real, norm_smul, norm_eq_of_mem_sphere (upperSphereUnit x),
      norm_eq_of_mem_sphere m₀, one_pow, mul_one, real_inner_smul_right, Real.norm_eq_abs, sq_abs]
    ring
  have hc_le : ⟪(upperSphereUnit x : E), (m₀ : E)⟫_ℝ ≤ 1 := by
    simpa [norm_eq_of_mem_sphere] using real_inner_le_norm (upperSphereUnit x : E) (m₀ : E)
  have hw_pos : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
  have hcos_eq : ρChart x / Real.sqrt (normalRadicand x (ρChart x) (coordGrad ρChart x)) =
      (1 - κ * ⟪(upperSphereUnit x : E), (m₀ : E)⟫_ℝ) / ‖w‖ := by
    rw [← inner_upperSphereLift_refractorOuterNormal (coordGrad ρChart x) (ρChart x)
      (hU₀_sub hx).le, hrad_eq, ← upperSphereUnit_coe_of_le (hU₀_sub hx).le,
      real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere,
      one_pow, real_inner_smul_right, div_eq_inv_mul]
  rw [hcos_eq, div_pow, sub_pos, lt_div_iff₀ (sq_pos_of_pos hw_pos)]
  have hid : (1 - κ * ⟪(upperSphereUnit x : E), (m₀ : E)⟫_ℝ) ^ 2 - (1 - κ ^ 2) * ‖w‖ ^ 2 =
      κ ^ 2 * (⟪(upperSphereUnit x : E), (m₀ : E)⟫_ℝ - κ) ^ 2 := by rw [hw_sq]; ring
  nlinarith [mul_pos (sq_pos_of_ne_zero hκ₂.ne) (sq_pos_of_pos (by linarith :
    0 < ⟪(upperSphereUnit x : E), (m₀ : E)⟫_ℝ - κ))]

/-- Openness of the upper-hemisphere lift `upperSphereUnit '' U` for an open subset
`U ⊆ unitBall m`. -/
lemma isOpen_upperSphereUnit_image {m : ℕ} {U : Set (Fin m → ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ unitBall m) : IsOpen (upperSphereUnit '' U) := by
  rw [← hemisphereLiftSet_one_eq_image hU_sub, show hemisphereLiftSet 1 U =
      hemisphereSet m 1 ∩ sphereProj ⁻¹' U by ext u; simp [mem_hemisphereLiftSet_iff]]
  exact (isOpen_hemisphereSet m 1).inter (hU_open.preimage (continuous_pi fun i ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i.castSucc).comp continuous_subtype_val))

end Papers.arxiv_2603_11092
