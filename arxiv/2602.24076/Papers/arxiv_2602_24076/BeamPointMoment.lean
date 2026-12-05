module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Borković, Michael H. Gfrerer,
   Roger A. Sauer, "A computational model for short-range van der Waals interactions between
   beams and shells", arXiv:2602.24076 (v1), https://arxiv.org/abs/2602.24076v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24076.BeamLinearization

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Consistent Linearization of External Point-Moment Virtual Work

This module formalizes Appendix B Eq. (B7) (`beamshell03.tex`, lines `4345-4362`, linearizing
`\label{eq:varmom}` from Section 3.2.3) of Borković, Gfrerer,
and Sauer (`arXiv:2602.24076v1`) on smooth space curves `ℝ → EuclideanSpace ℝ (Fin 3)`, proved
under standard Lean axioms. All definitions and theorems live inside
`namespace Papers.arxiv_2602_24076`.

## Main declarations

* `Papers.arxiv_2602_24076.beamPointMomentL1`,
  `Papers.arxiv_2602_24076.beamPointMomentL2`, and
  `Papers.arxiv_2602_24076.beamPointMomentL3`: tangent operators `l_1`, `l_2`, and `l_3` of
  Eq. (B7), together with `_def`/`_apply` API lemmas, orthogonality of `l_1` to `t`, the structural
  relation of `l_2` to `beamC1Block21`, and the skew-symmetric part of `l_3`.
* `Papers.arxiv_2602_24076.deltaBeamPointMomentVirtualWork`: consistent linear increment
  `Δ(δΠ_{ext,M})` pairing `δφ` against `l_1` and `δu_{B,1}` against `(l_2 + l_3) Δu_{B,1}`.
* `Papers.arxiv_2602_24076.hasDerivAt_beamPointMomentVirtualWork` and
  `Papers.arxiv_2602_24076.hasDerivAt_beamPointMomentVirtualWork_deformed`: exact `HasDerivAt`
  linearization of `beamPointMomentVirtualWork` along `r_B + ε • Δu_B` at `ε = 0` under minimal
  regularity (`DifferentiableAt` of `r_B` and `Δu_B` at `ξ_c`, `a_1(ξ_c) ≠ 0`, `t_T(ξ_c) ≠ 0`).
  Note that `beamPointMomentVirtualWork` is independent of the twist angle field `φ`, so a
  perturbation `φ + ε • Δφ` produces no `Δφ` contribution.
* `Papers.arxiv_2602_24076.deltaBeamPointMomentVirtualWork_not_symm`: concrete smooth regular
  3D beam witness confirming that a constant spatial point moment `M` yields a non-symmetric
  tangent operator (non-conservative external moment loading).

## Source correspondence

* `beamshell03.tex`, Appendix B (`4345-4362`, referencing `\label{eq:varmom}`
  at `1053`):
  - `4349-4350`: directional increment `Δ(δΠ_{ext})` in terms of `l_1`, `l_2`, `l_3`.
  - `4358-4360`: explicit definitions of `l_1`, `l_2`, `l_3`.

## Formalization Notes

* `beamshell03.tex`, Appendix B (`4360`, `arXiv:2602.24076v1`): line `4360` prints
  `\ve{l}_3 := \frac{1}{a} (\ve{M}_\times - 2 (\ve{M}\times \ve{t}) \otimes \ve{t}.` omitting the
  closing parenthesis around `(\ve{M}_\times - 2 (\ve{M}\times \ve{t}) \otimes \ve{t})`. Symbolic
  and formal differentiation confirm that every sign, coefficient, metric exponent, and tensor
  ordering in printed `l_1`, `l_2`, and `l_3` is otherwise mathematically exact (no mathematical
  erratum beyond the missing closing delimiter).
-/

public section

noncomputable section

open Filter Function Real InnerProductSpace Set WithLp
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2602_24076

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local infixl:70 " ×₃ " => beamCross
local infixl:75 " ⊗₃ " => beamOuterProd

/-! ### Private vector and calculus helpers -/

private theorem ext_ofLp3 {u v : ℝ³} (h : ∀ i : Fin 3, u.ofLp i = v.ofLp i) : u = v := by
  ext i; exact h i

private theorem inner_toLp3 (a b c d e f : ℝ) :
    ⟪(toLp 2 ![a, b, c] : ℝ³), (toLp 2 ![d, e, f] : ℝ³)⟫ = a * d + b * e + c * f := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial]
  ring

private theorem cross_toLp3 (a b c d e f : ℝ) :
    (toLp 2 ![a, b, c] : ℝ³) ×₃ (toLp 2 ![d, e, f] : ℝ³) =
      toLp 2 ![b * f - c * e, c * d - a * f, a * e - b * d] :=
  ext_ofLp3 fun i ↦ by fin_cases i <;> simp [beamCross_apply, cross_apply]

private theorem beamMetricScalar_ne_zero {f : ℝ → ℝ³} {ξ : ℝ} (h : beamTangentVec f ξ ≠ 0) :
    beamMetricScalar f ξ ≠ 0 := by
  rw [beamMetricScalar_def]; exact (inner_self_ne_zero (𝕜 := ℝ)).mpr h

private theorem beamJacobian_ne_zero {f : ℝ → ℝ³} {ξ : ℝ} (h : beamTangentVec f ξ ≠ 0) :
    beamJacobian f ξ ≠ 0 :=
  norm_ne_zero_iff.mpr h

private theorem sqrt_beamMetricScalar_ne_zero {f : ℝ → ℝ³} {ξ : ℝ} (h : beamTangentVec f ξ ≠ 0) :
    √(beamMetricScalar f ξ) ≠ 0 := by
  rw [← beamJacobian_eq_sqrt]; exact beamJacobian_ne_zero h

private theorem hasDerivAt_beamCross_affine (u v w : ℝ³) :
    HasDerivAt (fun ε : ℝ ↦ u ×₃ (v + ε • w)) (u ×₃ w) (0 : ℝ) := by
  have heq : (fun ε : ℝ ↦ u ×₃ (v + ε • w)) = fun ε : ℝ ↦ u ×₃ v + ε • (u ×₃ w) :=
    funext fun ε ↦ by rw [beamCross_add_right, beamCross_smul_right]
  rw [heq]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u ×₃ w)).const_add (u ×₃ v)

/-! ### Appendix B Eq. (B7): Point-moment tangent operators `l₁, l₂, l₃` -/

/-- First point-moment linearization vector `l_1 = (M · t_I) / √a = (1 / √a) • (t_I M)`
(Appendix B, Eq. B7, line `4358`). -/
def beamPointMomentL1 (M t : ℝ³) (sqa : ℝ) : ℝ³ :=
  (1 / sqa) • beamNormalProj t M

theorem beamPointMomentL1_def (M t : ℝ³) (sqa : ℝ) :
    beamPointMomentL1 M t sqa = (1 / sqa) • beamNormalProj t M := by rfl

@[simp, grind =]
theorem beamPointMomentL1_apply (M t : ℝ³) (sqa : ℝ) :
    beamPointMomentL1 M t sqa = sqa⁻¹ • (M - ⟪t, M⟫ • t) := by
  rw [beamPointMomentL1_def, beamNormalProj_apply, one_div]

/-- Second point-moment linearization operator
`l_2 = (1 / (a t_T)) * ((M · t) (2 (T × t) ⊗ t - T_× + ((T × t) ⊗ (t_I T)) / t_T) -
(T × t) ⊗ (M · t_I))` (Appendix B, Eq. B7, line `4359`). -/
def beamPointMomentL2 (M T₀ t : ℝ³) (a : ℝ) : ℝ³ →L[ℝ] ℝ³ :=
  let t_T := srDenom T₀ t
  let Tct := T₀ ×₃ t
  (1 / (a * t_T)) •
    (⟪M, t⟫ • (2 • (Tct ⊗₃ t) - beamSkewOp T₀ +
      (1 / t_T) • (Tct ⊗₃ beamNormalProj t T₀)) -
      (Tct ⊗₃ beamNormalProj t M))

theorem beamPointMomentL2_def (M T₀ t : ℝ³) (a : ℝ) :
    beamPointMomentL2 M T₀ t a =
      let t_T := srDenom T₀ t
      let Tct := T₀ ×₃ t
      (1 / (a * t_T)) •
        (⟪M, t⟫ • (2 • (Tct ⊗₃ t) - beamSkewOp T₀ +
          (1 / t_T) • (Tct ⊗₃ beamNormalProj t T₀)) -
          (Tct ⊗₃ beamNormalProj t M)) := by rfl

@[simp, grind =]
theorem beamPointMomentL2_apply (M T₀ t : ℝ³) (a : ℝ) (v : ℝ³) :
    beamPointMomentL2 M T₀ t a v =
      (a * (1 + ⟪T₀, t⟫))⁻¹ •
        (⟪M, t⟫ • ((2 * ⟪t, v⟫) • (T₀ ×₃ t) - T₀ ×₃ v +
          (⟪T₀ - ⟪t, T₀⟫ • t, v⟫ / (1 + ⟪T₀, t⟫)) • (T₀ ×₃ t)) -
          ⟪M - ⟪t, M⟫ • t, v⟫ • (T₀ ×₃ t)) := by
  rw [beamPointMomentL2_def]
  simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, sub_apply, add_apply, smul_apply,
    beamOuterProd_apply, beamSkewOp_apply, beamNormalProj_apply, srDenom_apply, one_div]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Third point-moment linearization operator
`l_3 = (1 / a) (M_× - 2 (M × t) ⊗ t)` (Appendix B, Eq. B7, line `4360`, supplying the missing
closing parenthesis). -/
def beamPointMomentL3 (M t : ℝ³) (a : ℝ) : ℝ³ →L[ℝ] ℝ³ :=
  (1 / a) • (beamSkewOp M - 2 • ((M ×₃ t) ⊗₃ t))

theorem beamPointMomentL3_def (M t : ℝ³) (a : ℝ) :
    beamPointMomentL3 M t a = (1 / a) • (beamSkewOp M - 2 • ((M ×₃ t) ⊗₃ t)) := by rfl

@[simp, grind =]
theorem beamPointMomentL3_apply (M t : ℝ³) (a : ℝ) (v : ℝ³) :
    beamPointMomentL3 M t a v =
      a⁻¹ • (M ×₃ v - (2 * ⟪t, v⟫) • (M ×₃ t)) := by
  rw [beamPointMomentL3_def]
  simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, sub_apply, smul_apply,
    beamOuterProd_apply, beamSkewOp_apply, one_div]
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `beamPointMomentL1` is orthogonal to any unit tangent `t`. -/
theorem beamPointMomentL1_inner_tangent {M t : ℝ³} (ht : ‖t‖ = 1) (sqa : ℝ) :
    ⟪t, beamPointMomentL1 M t sqa⟫ = 0 := by
  have ht2 : ⟪t, t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ht, one_pow]
  rw [beamPointMomentL1_apply, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    ht2, mul_one, sub_self, mul_zero]

/-- Structural identity expressing `beamPointMomentL2` in terms of the torsional off-diagonal
block `beamC1Block21` from `BeamLinearization.lean`. -/
theorem beamPointMomentL2_eq_c1Block21 (M T₀ t : ℝ³) (a : ℝ) :
    beamPointMomentL2 M T₀ t a =
      ⟪M, t⟫ • beamC1Block21 T₀ t a -
        (1 / (a * srDenom T₀ t)) • ((T₀ ×₃ t) ⊗₃ beamNormalProj t M) := by
  ext v i
  rw [sub_apply, smul_apply, smul_apply, beamOuterProd_apply, beamPointMomentL2_apply,
    beamC1Block21_apply]
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, beamNormalProj_apply,
    srDenom_apply, div_eq_mul_inv, one_mul, sq, mul_inv]
  ring

/-- Skew-symmetric part of `beamPointMomentL3` on unit tangents `t`:
`⟪p, l_3 m⟫ - ⟪m, l_3 p⟫ = -(2 ⟪M, t⟫ / a) ⟪t, p ×₃ m⟫`. -/
theorem beamPointMomentL3_skew {M t : ℝ³} (ht : ‖t‖ = 1) (a : ℝ) (p m : ℝ³) :
    ⟪p, beamPointMomentL3 M t a m⟫ - ⟪m, beamPointMomentL3 M t a p⟫ =
      -((2 * ⟪M, t⟫) / a) * ⟪t, p ×₃ m⟫ := by
  have ht2 : ⟪t, t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ht, one_pow]
  have hskew_M : ⟪p, M ×₃ m⟫ - ⟪m, M ×₃ p⟫ = -(2 * ⟪M, p ×₃ m⟫) := by
    rw [real_inner_comm (M ×₃ m) p, inner_beamCross_left, beamCross_anticomm m p,
      inner_neg_right, real_inner_comm (M ×₃ p) m, inner_beamCross_left]
    ring
  have hbac : (M ×₃ t) ×₃ t = ⟪M, t⟫ • t - M := by
    rw [beamCross_beamCross_left, ht2, one_smul]
  have houter := inner_beamOuterProd_skew (M ×₃ t) t p m
  simp only [beamOuterProd_apply, real_inner_smul_right] at houter
  have hl : ⟪p, beamPointMomentL3 M t a m⟫ - ⟪m, beamPointMomentL3 M t a p⟫ =
      a⁻¹ * ((⟪p, M ×₃ m⟫ - ⟪m, M ×₃ p⟫) -
        2 * (⟪t, m⟫ * ⟪p, M ×₃ t⟫ - ⟪t, p⟫ * ⟪m, M ×₃ t⟫)) := by
    simp only [beamPointMomentL3_apply, real_inner_smul_right, inner_sub_right]
    ring
  rw [hl, hskew_M, houter, hbac, inner_sub_left, real_inner_smul_left]
  ring

/-! ### Consistent linearization of external point-moment virtual work -/

/-- Consistent linear increment `Δ(δΠ_{ext,M})` of the external point-moment virtual work along
`r_B + ε • Δu_B` (Appendix B, Eq. B7, line `4350`):
`δφ * ⟪l_1, Δu_{B,1}⟫ + ⟪δu_{B,1}, l_2 Δu_{B,1}⟫ + ⟪δu_{B,1}, l_3 Δu_{B,1}⟫`. -/
def deltaBeamPointMomentVirtualWork (M T : ℝ³) (r_B δu_B Δu_B : ℝ → ℝ³)
    (δφ ξ_c : ℝ) : ℝ :=
  let t := beamUnitTangent r_B ξ_c
  let a := beamMetricScalar r_B ξ_c
  let sqa := √a
  δφ * ⟪beamPointMomentL1 M t sqa, beamTangentVec Δu_B ξ_c⟫ +
    ⟪beamTangentVec δu_B ξ_c, beamPointMomentL2 M T t a (beamTangentVec Δu_B ξ_c)⟫ +
    ⟪beamTangentVec δu_B ξ_c, beamPointMomentL3 M t a (beamTangentVec Δu_B ξ_c)⟫

theorem deltaBeamPointMomentVirtualWork_def (M T : ℝ³) (r_B δu_B Δu_B : ℝ → ℝ³)
    (δφ ξ_c : ℝ) :
    deltaBeamPointMomentVirtualWork M T r_B δu_B Δu_B δφ ξ_c =
      let t := beamUnitTangent r_B ξ_c
      let a := beamMetricScalar r_B ξ_c
      let sqa := √a
      δφ * ⟪beamPointMomentL1 M t sqa, beamTangentVec Δu_B ξ_c⟫ +
        ⟪beamTangentVec δu_B ξ_c, beamPointMomentL2 M T t a (beamTangentVec Δu_B ξ_c)⟫ +
        ⟪beamTangentVec δu_B ξ_c, beamPointMomentL3 M t a (beamTangentVec Δu_B ξ_c)⟫ := by rfl

@[simp, grind =]
theorem deltaBeamPointMomentVirtualWork_apply (M T : ℝ³) (r_B δu_B Δu_B : ℝ → ℝ³)
    (δφ ξ_c : ℝ) :
    deltaBeamPointMomentVirtualWork M T r_B δu_B Δu_B δφ ξ_c =
      δφ * ⟪beamPointMomentL1 M (beamUnitTangent r_B ξ_c) (√(beamMetricScalar r_B ξ_c)),
          beamTangentVec Δu_B ξ_c⟫ +
        ⟪beamTangentVec δu_B ξ_c,
          beamPointMomentL2 M T (beamUnitTangent r_B ξ_c) (beamMetricScalar r_B ξ_c)
            (beamTangentVec Δu_B ξ_c)⟫ +
        ⟪beamTangentVec δu_B ξ_c,
          beamPointMomentL3 M (beamUnitTangent r_B ξ_c) (beamMetricScalar r_B ξ_c)
            (beamTangentVec Δu_B ξ_c)⟫ := by rfl

private theorem hasDerivAt_pointMomentTerm1 {M : ℝ³} {r_B Δu_B : ℝ → ℝ³} {δφ ξ_c : ℝ}
    (hr : DifferentiableAt ℝ r_B ξ_c) (hΔu : DifferentiableAt ℝ Δu_B ξ_c)
    (hreg : beamTangentVec r_B ξ_c ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦
        ⟪M, beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c⟫ * δφ)
      (δφ * ⟪beamPointMomentL1 M (beamUnitTangent r_B ξ_c) (√(beamMetricScalar r_B ξ_c)),
        beamTangentVec Δu_B ξ_c⟫) (0 : ℝ) := by
  have ht := hasDerivAt_beamUnitTangent_eps hr hΔu hreg
  have hdot : HasDerivAt (fun ε : ℝ ↦ ⟪M, beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c⟫)
      ⟪M, (1 / √(beamMetricScalar r_B ξ_c)) • (beamTangentVec Δu_B ξ_c -
        ⟪beamUnitTangent r_B ξ_c, beamTangentVec Δu_B ξ_c⟫ • beamUnitTangent r_B ξ_c)⟫ (0 : ℝ) := by
    refine ((hasDerivAt_const (0 : ℝ) M).inner ℝ ht).congr_deriv ?_
    simp
  refine (hdot.mul_const δφ).congr_deriv ?_
  rw [beamPointMomentL1_apply, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, one_div,
    real_inner_comm (beamUnitTangent r_B ξ_c) M]
  ring

private theorem hasDerivAt_pointMomentTerm2 {M T : ℝ³} {r_B δu_B Δu_B : ℝ → ℝ³} {ξ_c : ℝ}
    (hr : DifferentiableAt ℝ r_B ξ_c) (hΔu : DifferentiableAt ℝ Δu_B ξ_c)
    (hreg : beamTangentVec r_B ξ_c ≠ 0) (hd : srDenom T (beamUnitTangent r_B ξ_c) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦
        -(⟪M, beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c⟫ *
          (⟪T ×₃ beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c, beamTangentVec δu_B ξ_c⟫ /
            (√(beamMetricScalar (fun s ↦ r_B s + ε • Δu_B s) ξ_c) *
              srDenom T (beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c)))))
      ⟪beamTangentVec δu_B ξ_c,
        beamPointMomentL2 M T (beamUnitTangent r_B ξ_c) (beamMetricScalar r_B ξ_c)
          (beamTangentVec Δu_B ξ_c)⟫ (0 : ℝ) := by
  let a₁ := beamTangentVec r_B ξ_c
  let Δu₁ := beamTangentVec Δu_B ξ_c
  let δu₁ := beamTangentVec δu_B ξ_c
  let t₀ := beamUnitTangent r_B ξ_c
  let a₀ := beamMetricScalar r_B ξ_c
  let sqa₀ := √a₀
  let t_T₀ := srDenom T t₀
  have hr0 : (fun s ↦ r_B s + (0 : ℝ) • Δu_B s) = r_B := by funext s; simp
  have ha_ne : a₀ ≠ 0 := beamMetricScalar_ne_zero hreg
  have hsq_ne : sqa₀ ≠ 0 := sqrt_beamMetricScalar_ne_zero hreg
  have hsq_sq : sqa₀ ^ 2 = a₀ := Real.sq_sqrt (beamMetricScalar_nonneg r_B ξ_c)
  have ha1_eq : a₁ = sqa₀ • t₀ := by
    dsimp only [a₁, sqa₀, a₀, t₀]
    rw [← beamJacobian_eq_sqrt, beamTangentVec_eq_smul_beamUnitTangent]
  have ht_d := hasDerivAt_beamUnitTangent_eps hr hΔu hreg
  have hf_d : HasDerivAt (fun ε : ℝ ↦ ⟪M, beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c⟫)
      ⟪M, (1 / sqa₀) • (Δu₁ - ⟪t₀, Δu₁⟫ • t₀)⟫ (0 : ℝ) := by
    refine ((hasDerivAt_const (0 : ℝ) M).inner ℝ ht_d).congr_deriv ?_
    simp [sqa₀, a₀, t₀, Δu₁]
  have ha_d := hasDerivAt_beamMetricScalar_eps hr hΔu
  have htT_d : HasDerivAt
      (fun ε : ℝ ↦ srDenom T (beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c))
      ⟪T, (1 / sqa₀) • (Δu₁ - ⟪t₀, Δu₁⟫ • t₀)⟫ (0 : ℝ) := by
    refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
      ((hasDerivAt_const (0 : ℝ) T).inner ℝ ht_d)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    simp [sqa₀, a₀, t₀, Δu₁]
  have ha1_eps : ∀ ε : ℝ,
      beamTangentVec (fun s ↦ r_B s + ε • Δu_B s) ξ_c = a₁ + ε • Δu₁ := fun ε ↦ by
    dsimp only [a₁, Δu₁]
    rw [beamTangentVec_def, beamTangentVec_def, beamTangentVec_def]
    exact (hr.hasDerivAt.add (hΔu.hasDerivAt.const_smul ε)).deriv
  have hg_d : HasDerivAt
      (fun ε : ℝ ↦ ⟪T ×₃ beamTangentVec (fun s ↦ r_B s + ε • Δu_B s) ξ_c, δu₁⟫)
      ⟪T ×₃ Δu₁, δu₁⟫ (0 : ℝ) := by
    have hcr : HasDerivAt (fun ε : ℝ ↦ T ×₃ beamTangentVec (fun s ↦ r_B s + ε • Δu_B s) ξ_c)
        (T ×₃ Δu₁) (0 : ℝ) := by
      simpa only [ha1_eps] using hasDerivAt_beamCross_affine T a₁ Δu₁
    refine (hcr.inner ℝ (hasDerivAt_const (0 : ℝ) δu₁)).congr_deriv ?_
    simp
  have hden_d : HasDerivAt
      (fun ε : ℝ ↦
        beamMetricScalar (fun s ↦ r_B s + ε • Δu_B s) ξ_c *
          srDenom T (beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c))
      ((2 * ⟪a₁, Δu₁⟫) * t_T₀ + a₀ * ⟪T, (1 / sqa₀) • (Δu₁ - ⟪t₀, Δu₁⟫ • t₀)⟫) (0 : ℝ) := by
    refine (ha_d.fun_mul htT_d).congr_deriv ?_
    rw [hr0]
  have hden_ne :
      beamMetricScalar (fun s ↦ r_B s + (0 : ℝ) • Δu_B s) ξ_c *
        srDenom T (beamUnitTangent (fun s ↦ r_B s + (0 : ℝ) • Δu_B s) ξ_c) ≠ 0 := by
    rw [hr0]; exact mul_ne_zero ha_ne hd
  have hquo_d := hg_d.fun_div hden_d hden_ne
  have heq :
      (fun ε : ℝ ↦
        -(⟪M, beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c⟫ *
          (⟪T ×₃ beamTangentVec (fun s ↦ r_B s + ε • Δu_B s) ξ_c, δu₁⟫ /
            (beamMetricScalar (fun s ↦ r_B s + ε • Δu_B s) ξ_c *
              srDenom T (beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c))))) =
      fun ε : ℝ ↦
        -(⟪M, beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c⟫ *
          (⟪T ×₃ beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c, beamTangentVec δu_B ξ_c⟫ /
            (√(beamMetricScalar (fun s ↦ r_B s + ε • Δu_B s) ξ_c) *
              srDenom T (beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c)))) := by
    funext ε
    let rε : ℝ → ℝ³ := fun s ↦ r_B s + ε • Δu_B s
    change -(⟪M, beamUnitTangent rε ξ_c⟫ *
        (⟪T ×₃ beamTangentVec rε ξ_c, δu₁⟫ /
          (beamMetricScalar rε ξ_c * srDenom T (beamUnitTangent rε ξ_c)))) =
      -(⟪M, beamUnitTangent rε ξ_c⟫ *
        (⟪T ×₃ beamUnitTangent rε ξ_c, δu₁⟫ /
          (√(beamMetricScalar rε ξ_c) * srDenom T (beamUnitTangent rε ξ_c))))
    rw [← beamJacobian_eq_sqrt rε ξ_c, ← beamJacobian_sq rε ξ_c, beamUnitTangent_def]
    by_cases hj : beamJacobian rε ξ_c = 0
    · rw [hj, zero_pow two_ne_zero, zero_mul, div_zero, mul_zero, inv_zero, zero_smul,
        beamCross_zero_right, inner_zero_left, zero_div, mul_zero]
    · rw [beamCross_smul_right, real_inner_smul_left]
      congr 2
      field_simp [hj]
  rw [← heq]
  refine (hf_d.fun_mul hquo_d).fun_neg.congr_deriv ?_
  rw [hr0]
  have hg0 : ⟪T ×₃ beamTangentVec r_B ξ_c, δu₁⟫ = sqa₀ * ⟪δu₁, T ×₃ t₀⟫ := by
    change ⟪T ×₃ a₁, δu₁⟫ = _
    rw [ha1_eq, beamCross_smul_right, real_inner_smul_left, real_inner_comm (T ×₃ t₀) δu₁]
  have ha1_dot : ⟪a₁, Δu₁⟫ = sqa₀ * ⟪t₀, Δu₁⟫ := by
    rw [ha1_eq, real_inner_smul_left]
  have hf_d_eq : ⟪M, (1 / sqa₀) • (Δu₁ - ⟪t₀, Δu₁⟫ • t₀)⟫ =
      (1 / sqa₀) * ⟪M - ⟪t₀, M⟫ • t₀, Δu₁⟫ := by
    rw [real_inner_smul_right, inner_sub_right, inner_sub_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_comm M t₀]
    ring
  have htT_d_eq : ⟪T, (1 / sqa₀) • (Δu₁ - ⟪t₀, Δu₁⟫ • t₀)⟫ =
      (1 / sqa₀) * ⟪T - ⟪t₀, T⟫ • t₀, Δu₁⟫ := by
    rw [real_inner_smul_right, inner_sub_right, inner_sub_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_comm T t₀]
    ring
  have hcomm_cr : ⟪T ×₃ Δu₁, δu₁⟫ = ⟪δu₁, T ×₃ Δu₁⟫ := real_inner_comm _ _
  have hrhs : ⟪δu₁, beamPointMomentL2 M T t₀ a₀ Δu₁⟫ =
      (a₀ * t_T₀)⁻¹ *
        (⟪M, t₀⟫ * (2 * ⟪t₀, Δu₁⟫ * ⟪δu₁, T ×₃ t₀⟫ - ⟪δu₁, T ×₃ Δu₁⟫ +
          (⟪T - ⟪t₀, T⟫ • t₀, Δu₁⟫ / t_T₀) * ⟪δu₁, T ×₃ t₀⟫) -
          ⟪M - ⟪t₀, M⟫ • t₀, Δu₁⟫ * ⟪δu₁, T ×₃ t₀⟫) := by
    rw [beamPointMomentL2_apply]
    dsimp only [t_T₀]
    rw [srDenom_def]
    simp only [real_inner_smul_right, inner_sub_right, inner_add_right]
  rw [show beamTangentVec δu_B ξ_c = δu₁ from rfl,
    show beamUnitTangent r_B ξ_c = t₀ from rfl,
    show beamMetricScalar r_B ξ_c = a₀ from rfl,
    show beamTangentVec Δu_B ξ_c = Δu₁ from rfl, hrhs]
  change -(⟪M, (1 / sqa₀) • (Δu₁ - ⟪t₀, Δu₁⟫ • t₀)⟫ *
        (⟪T ×₃ beamTangentVec r_B ξ_c, δu₁⟫ / (a₀ * t_T₀)) +
      ⟪M, t₀⟫ *
        ((⟪T ×₃ Δu₁, δu₁⟫ * (a₀ * t_T₀) -
            ⟪T ×₃ beamTangentVec r_B ξ_c, δu₁⟫ *
              ((2 * ⟪a₁, Δu₁⟫) * t_T₀ + a₀ * ⟪T, (1 / sqa₀) • (Δu₁ - ⟪t₀, Δu₁⟫ • t₀)⟫)) /
          (a₀ * t_T₀) ^ 2)) = _
  rw [hg0, ha1_dot, hf_d_eq, htT_d_eq, hcomm_cr]
  have hd' : t_T₀ ≠ 0 := hd
  field_simp [ha_ne, hsq_ne, hd']
  rw [hsq_sq]
  ring

private theorem hasDerivAt_pointMomentTerm3 {M : ℝ³} {r_B δu_B Δu_B : ℝ → ℝ³} {ξ_c : ℝ}
    (hr : DifferentiableAt ℝ r_B ξ_c) (hΔu : DifferentiableAt ℝ Δu_B ξ_c)
    (hreg : beamTangentVec r_B ξ_c ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦
        ⟪(1 / √(beamMetricScalar (fun s ↦ r_B s + ε • Δu_B s) ξ_c)) •
            (M ×₃ beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c),
          beamTangentVec δu_B ξ_c⟫)
      ⟪beamTangentVec δu_B ξ_c,
        beamPointMomentL3 M (beamUnitTangent r_B ξ_c) (beamMetricScalar r_B ξ_c)
          (beamTangentVec Δu_B ξ_c)⟫ (0 : ℝ) := by
  let a₁ := beamTangentVec r_B ξ_c
  let Δu₁ := beamTangentVec Δu_B ξ_c
  let δu₁ := beamTangentVec δu_B ξ_c
  let t₀ := beamUnitTangent r_B ξ_c
  let a₀ := beamMetricScalar r_B ξ_c
  let sqa₀ := √a₀
  have hr0 : (fun s ↦ r_B s + (0 : ℝ) • Δu_B s) = r_B := by funext s; simp
  have ha_ne : a₀ ≠ 0 := beamMetricScalar_ne_zero hreg
  have hsq_sq : sqa₀ ^ 2 = a₀ := Real.sq_sqrt (beamMetricScalar_nonneg r_B ξ_c)
  have ha1_eq : a₁ = sqa₀ • t₀ := by
    dsimp only [a₁, sqa₀, a₀, t₀]
    rw [← beamJacobian_eq_sqrt, beamTangentVec_eq_smul_beamUnitTangent]
  have ha1_eps : ∀ ε : ℝ,
      beamTangentVec (fun s ↦ r_B s + ε • Δu_B s) ξ_c = a₁ + ε • Δu₁ := fun ε ↦ by
    dsimp only [a₁, Δu₁]
    rw [beamTangentVec_def, beamTangentVec_def, beamTangentVec_def]
    exact (hr.hasDerivAt.add (hΔu.hasDerivAt.const_smul ε)).deriv
  have hp_d : HasDerivAt
      (fun ε : ℝ ↦ ⟪M ×₃ beamTangentVec (fun s ↦ r_B s + ε • Δu_B s) ξ_c, δu₁⟫)
      ⟪M ×₃ Δu₁, δu₁⟫ (0 : ℝ) := by
    have hcr : HasDerivAt (fun ε : ℝ ↦ M ×₃ beamTangentVec (fun s ↦ r_B s + ε • Δu_B s) ξ_c)
        (M ×₃ Δu₁) (0 : ℝ) := by
      simpa only [ha1_eps] using hasDerivAt_beamCross_affine M a₁ Δu₁
    refine (hcr.inner ℝ (hasDerivAt_const (0 : ℝ) δu₁)).congr_deriv ?_
    simp
  have ha_d := hasDerivAt_beamMetricScalar_eps hr hΔu
  have hquo_d := hp_d.fun_div ha_d (by rw [hr0]; exact ha_ne)
  have heq :
      (fun ε : ℝ ↦
        ⟪M ×₃ beamTangentVec (fun s ↦ r_B s + ε • Δu_B s) ξ_c, δu₁⟫ /
          beamMetricScalar (fun s ↦ r_B s + ε • Δu_B s) ξ_c) =
      fun ε : ℝ ↦
        ⟪(1 / √(beamMetricScalar (fun s ↦ r_B s + ε • Δu_B s) ξ_c)) •
            (M ×₃ beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c),
          beamTangentVec δu_B ξ_c⟫ := by
    funext ε
    let rε : ℝ → ℝ³ := fun s ↦ r_B s + ε • Δu_B s
    change ⟪M ×₃ beamTangentVec rε ξ_c, δu₁⟫ / beamMetricScalar rε ξ_c =
      ⟪(1 / √(beamMetricScalar rε ξ_c)) • (M ×₃ beamUnitTangent rε ξ_c), δu₁⟫
    rw [← beamJacobian_eq_sqrt rε ξ_c, ← beamJacobian_sq rε ξ_c, beamUnitTangent_def,
      beamCross_smul_right, smul_smul, real_inner_smul_left]
    by_cases hj : beamJacobian rε ξ_c = 0
    · rw [hj, zero_pow two_ne_zero, div_zero, div_zero, inv_zero, mul_zero, zero_mul]
    · field_simp [hj]
  rw [← heq]
  refine hquo_d.congr_deriv ?_
  rw [hr0]
  have hp0 : ⟪M ×₃ beamTangentVec r_B ξ_c, δu₁⟫ = sqa₀ * ⟪δu₁, M ×₃ t₀⟫ := by
    change ⟪M ×₃ a₁, δu₁⟫ = _
    rw [ha1_eq, beamCross_smul_right, real_inner_smul_left, real_inner_comm (M ×₃ t₀) δu₁]
  have ha1_dot : ⟪a₁, Δu₁⟫ = sqa₀ * ⟪t₀, Δu₁⟫ := by
    rw [ha1_eq, real_inner_smul_left]
  have hcomm_cr : ⟪M ×₃ Δu₁, δu₁⟫ = ⟪δu₁, M ×₃ Δu₁⟫ := real_inner_comm _ _
  have hrhs : ⟪δu₁, beamPointMomentL3 M t₀ a₀ Δu₁⟫ =
      a₀⁻¹ * (⟪δu₁, M ×₃ Δu₁⟫ - 2 * ⟪t₀, Δu₁⟫ * ⟪δu₁, M ×₃ t₀⟫) := by
    rw [beamPointMomentL3_apply, real_inner_smul_right, inner_sub_right, real_inner_smul_right]
  rw [show beamTangentVec δu_B ξ_c = δu₁ from rfl,
    show beamUnitTangent r_B ξ_c = t₀ from rfl,
    show beamMetricScalar r_B ξ_c = a₀ from rfl,
    show beamTangentVec Δu_B ξ_c = Δu₁ from rfl, hrhs]
  change (⟪M ×₃ Δu₁, δu₁⟫ * a₀ - ⟪M ×₃ beamTangentVec r_B ξ_c, δu₁⟫ * (2 * ⟪a₁, Δu₁⟫)) /
      a₀ ^ 2 = _
  rw [hp0, ha1_dot, hcomm_cr]
  field_simp [ha_ne]
  rw [hsq_sq]
  ring

/-- **Consistent linearization of the point-moment external virtual work** (Appendix B, Eq. B7):
along `r_B + ε • Δu_B`, the derivative of `beamPointMomentVirtualWork` at `ε = 0` equals
`deltaBeamPointMomentVirtualWork M T r_B δu_B Δu_B δφ ξ_c`. Because `beamPointMomentVirtualWork`
is independent of the twist angle `φ`, varying `φ + ε • Δφ` adds no `Δφ` term. -/
theorem hasDerivAt_beamPointMomentVirtualWork {M T : ℝ³} {r_B δu_B Δu_B : ℝ → ℝ³}
    {δφ ξ_c : ℝ} (hr : DifferentiableAt ℝ r_B ξ_c) (hΔu : DifferentiableAt ℝ Δu_B ξ_c)
    (hreg : beamTangentVec r_B ξ_c ≠ 0) (hd : srDenom T (beamUnitTangent r_B ξ_c) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦ beamPointMomentVirtualWork M T (fun s ↦ r_B s + ε • Δu_B s) δu_B δφ ξ_c)
      (deltaBeamPointMomentVirtualWork M T r_B δu_B Δu_B δφ ξ_c) (0 : ℝ) := by
  have heq :
      (fun ε : ℝ ↦ beamPointMomentVirtualWork M T (fun s ↦ r_B s + ε • Δu_B s) δu_B δφ ξ_c) =
      fun ε : ℝ ↦
        ⟪M, beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c⟫ * δφ +
        -(⟪M, beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c⟫ *
          (⟪T ×₃ beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c, beamTangentVec δu_B ξ_c⟫ /
            (√(beamMetricScalar (fun s ↦ r_B s + ε • Δu_B s) ξ_c) *
              srDenom T (beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c)))) +
        ⟪(1 / √(beamMetricScalar (fun s ↦ r_B s + ε • Δu_B s) ξ_c)) •
            (M ×₃ beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ_c),
          beamTangentVec δu_B ξ_c⟫ := by
    funext ε; rw [beamPointMomentVirtualWork_eq]; ring
  rw [heq, deltaBeamPointMomentVirtualWork_apply]
  exact ((hasDerivAt_pointMomentTerm1 hr hΔu hreg).fun_add
    (hasDerivAt_pointMomentTerm2 hr hΔu hreg hd)).fun_add
      (hasDerivAt_pointMomentTerm3 hr hΔu hreg)

/-- Linearization of `beamPointMomentVirtualWork` along a perturbed deformed beam axis
`deformedBeamAxis R_B (fun s ↦ u_B s + ε • Δu_B s)`. -/
theorem hasDerivAt_beamPointMomentVirtualWork_deformed {M T : ℝ³}
    {R_B u_B δu_B Δu_B : ℝ → ℝ³} {δφ ξ_c : ℝ}
    (hR : DifferentiableAt ℝ R_B ξ_c) (hu : DifferentiableAt ℝ u_B ξ_c)
    (hΔu : DifferentiableAt ℝ Δu_B ξ_c)
    (hreg : beamTangentVec (deformedBeamAxis R_B u_B) ξ_c ≠ 0)
    (hd : srDenom T (beamUnitTangent (deformedBeamAxis R_B u_B) ξ_c) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦
        beamPointMomentVirtualWork M T
          (deformedBeamAxis R_B (fun s ↦ u_B s + ε • Δu_B s)) δu_B δφ ξ_c)
      (deltaBeamPointMomentVirtualWork M T (deformedBeamAxis R_B u_B) δu_B Δu_B δφ ξ_c)
      (0 : ℝ) := by
  have heq :
      (fun ε : ℝ ↦
        beamPointMomentVirtualWork M T
          (deformedBeamAxis R_B (fun s ↦ u_B s + ε • Δu_B s)) δu_B δφ ξ_c) =
      fun ε : ℝ ↦
        beamPointMomentVirtualWork M T
          (fun s ↦ deformedBeamAxis R_B u_B s + ε • Δu_B s) δu_B δφ ξ_c := by
    funext ε
    congr 1
    funext s
    rw [deformedBeamAxis_apply, deformedBeamAxis_apply, add_assoc]
  rw [heq]
  exact hasDerivAt_beamPointMomentVirtualWork (hR.add hu) hΔu hreg hd

/-! ### Non-conservativity (non-symmetry) witness for constant spatial point moments -/

/-- **Non-symmetry of external point-moment tangent stiffness**: on the smooth regular straight
unit-speed beam `r_B(s) = (s, 0, 0)` with unit reference tangent `T = (1, 0, 0)`, axial point
moment `M = (1, 0, 0)`, smooth perturbations `δu_B(s) = (0, s, 0)`, `Δu_B(s) = (0, 0, s)`, and
`δφ = Δφ = 1`, we have `Δ(δΠ_{ext})(δu_B, δφ; Δu_B) = -1 / 2 ≠ 1 / 2 =
Δ(δΠ_{ext})(Δu_B, Δφ; δu_B)`. -/
theorem deltaBeamPointMomentVirtualWork_not_symm :
    ∃ (M T : ℝ³) (r_B δu_B Δu_B : ℝ → ℝ³) (δφ Δφ : ℝ),
      ‖T‖ = 1 ∧ M ≠ 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) r_B ∧ ContDiff ℝ (⊤ : ℕ∞) δu_B ∧ ContDiff ℝ (⊤ : ℕ∞) Δu_B ∧
      0 < beamJacobian r_B 0 ∧ srDenom T (beamUnitTangent r_B 0) ≠ 0 ∧
      beamTangentVec δu_B 0 ≠ 0 ∧ beamTangentVec Δu_B 0 ≠ 0 ∧
      δφ ≠ 0 ∧ Δφ ≠ 0 ∧
      deltaBeamPointMomentVirtualWork M T r_B δu_B Δu_B δφ 0 ≠
        deltaBeamPointMomentVirtualWork M T r_B Δu_B δu_B Δφ 0 := by
  let e₁ : ℝ³ := toLp 2 ![1, 0, 0]
  let e₂ : ℝ³ := toLp 2 ![0, 1, 0]
  let e₃ : ℝ³ := toLp 2 ![0, 0, 1]
  let r_B : ℝ → ℝ³ := fun s ↦ s • e₁
  let δu_B : ℝ → ℝ³ := fun s ↦ s • e₂
  let Δu_B : ℝ → ℝ³ := fun s ↦ s • e₃
  have he₁_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, show e₁ = toLp 2 ![1, 0, 0] from rfl, inner_toLp3]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg e₁) zero_le_one).mp hsq
  have he₁_ne : e₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₁_norm; norm_num at he₁_norm
  have he₂_ne : e₂ ≠ 0 := by
    intro h0
    have h := congr_arg (fun v : ℝ³ ↦ v.ofLp 1) h0
    simp [e₂] at h
  have he₃_ne : e₃ ≠ 0 := by
    intro h0
    have h := congr_arg (fun v : ℝ³ ↦ v.ofLp 2) h0
    simp [e₃] at h
  have hr_tan : beamTangentVec r_B 0 = e₁ := by
    rw [beamTangentVec_def]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₁).deriv
  have hδu_tan : beamTangentVec δu_B 0 = e₂ := by
    rw [beamTangentVec_def]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₂).deriv
  have hΔu_tan : beamTangentVec Δu_B 0 = e₃ := by
    rw [beamTangentVec_def]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₃).deriv
  have hr_j : beamJacobian r_B 0 = 1 := by
    rw [beamJacobian_def, hr_tan, he₁_norm]
  have hr_m : beamMetricScalar r_B 0 = 1 := by
    rw [← beamJacobian_sq, hr_j, one_pow]
  have ht0 : beamUnitTangent r_B 0 = e₁ := by
    rw [beamUnitTangent_def, hr_j, hr_tan, inv_one, one_smul]
  have hd0 : srDenom e₁ (beamUnitTangent r_B 0) = 2 := by
    rw [srDenom_def, ht0, show e₁ = toLp 2 ![1, 0, 0] from rfl, inner_toLp3]
    norm_num
  have hc1 : e₁ ×₃ e₁ = 0 := beamCross_self e₁
  have hc2 : e₁ ×₃ e₂ = e₃ := by
    dsimp only [e₁, e₂, e₃]; rw [cross_toLp3]; simp
  have hc3 : e₁ ×₃ e₃ = -e₂ := by
    dsimp only [e₁, e₂, e₃]; rw [cross_toLp3]; exact ext_ofLp3 fun i ↦ by fin_cases i <;> simp
  have hin12 : ⟪e₁, e₂⟫ = 0 := by dsimp only [e₁, e₂]; rw [inner_toLp3]; norm_num
  have hin13 : ⟪e₁, e₃⟫ = 0 := by dsimp only [e₁, e₃]; rw [inner_toLp3]; norm_num
  have hin22 : ⟪e₂, e₂⟫ = 1 := by dsimp only [e₂]; rw [inner_toLp3]; norm_num
  have hin33 : ⟪e₃, e₃⟫ = 1 := by dsimp only [e₃]; rw [inner_toLp3]; norm_num
  have hval1 : deltaBeamPointMomentVirtualWork e₁ e₁ r_B δu_B Δu_B 1 0 = -1 / 2 := by
    rw [deltaBeamPointMomentVirtualWork_apply, ht0, hr_m, Real.sqrt_one, hδu_tan, hΔu_tan,
      beamPointMomentL1_apply, beamPointMomentL2_apply, beamPointMomentL3_apply,
      show ⟪e₁, e₁⟫ = 1 by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow],
      hc1, hin13]
    simp only [one_smul, sub_self, inner_zero_left, smul_zero, mul_zero, add_zero,
      zero_sub, sub_zero, hc3, inner_neg_right, real_inner_smul_right, hin22, inv_one]
    norm_num
  have hval2 : deltaBeamPointMomentVirtualWork e₁ e₁ r_B Δu_B δu_B 1 0 = 1 / 2 := by
    rw [deltaBeamPointMomentVirtualWork_apply, ht0, hr_m, Real.sqrt_one, hδu_tan, hΔu_tan,
      beamPointMomentL1_apply, beamPointMomentL2_apply, beamPointMomentL3_apply,
      show ⟪e₁, e₁⟫ = 1 by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow],
      hc1, hin12]
    simp only [one_smul, sub_self, inner_zero_left, smul_zero, mul_zero, add_zero,
      zero_sub, sub_zero, hc2, inner_neg_right, real_inner_smul_right, hin33, inv_one]
    norm_num
  refine ⟨e₁, e₁, r_B, δu_B, Δu_B, 1, 1, he₁_norm, he₁_ne,
    contDiff_id.smul contDiff_const, contDiff_id.smul contDiff_const,
    contDiff_id.smul contDiff_const, by rw [hr_j]; norm_num, by rw [hd0]; norm_num,
    by rw [hδu_tan]; exact he₂_ne, by rw [hΔu_tan]; exact he₃_ne, one_ne_zero, one_ne_zero, ?_⟩
  rw [hval1, hval2]
  norm_num

end Papers.arxiv_2602_24076
end
