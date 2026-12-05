module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Szücs, Tamás Fülöp, "Exact
   analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat
   conduction with heat-transfer boundary condition", arXiv:2608.13164 (v1),
   https://arxiv.org/abs/2608.13164v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_13164.Eigenproblem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Adjoint Integration by Parts, Dissipativity, and Biorthogonality

This module formalizes the inner-product Green identity, strict dissipativity, biorthogonality,
and biorthonormal normalization of Mátyás Szücs and Tamás Fülöp, *Exact analytical solution for
the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat conduction with heat-transfer
boundary condition* (`arXiv:2608.13164v1`, Subsections II.B and II.E Step 2), verified under
standard Lean axioms:

* Integration-by-parts Green identity `mcvInner_mcvOp_eq_mcvAdjointOp`, boundary-vanishing
  characterization `adjointBC_iff_boundary_vanishes` of `AdjointBC`, and strict dissipativity
  `μ.re < 0` for all right and adjoint eigenvalues when `\hat{τ} > 0` and `Bi > 0`.
* General biorthogonality `(μ - star μtilde) * mcvInner τHat Ψtilde Ψ = 0` and vanishing of the
  cross inner products for distinct roots in `InRootHalfPlane`.
* Exact trigonometric integrals, biorthonormalization `mcvInner = 1` under uniform
  `νtilde = star ν`, Kronecker-delta relation `mcvInner_leftEigenfn_rightEigenfn_kronecker`, and
  inner product of the special affine mode at `μ = -1 / \hat{τ}` (vanishing at `\hat{τ} = 1 / 3`).

## Source correspondence

* `mcv-dual.tex`, Subsection II.B, eqs. `ftd`, `ftb`, `ftg`–`fth` (lines 804–863)
* `mcv-dual.tex`, Subsubsection II.B.1, lines 869–927
* `mcv-dual.tex`, Subsection II.E, Step 2 (lines 1060–1067)

## Formalization Notes

* **Footnote on line 905**: Claims that only `\mathrm{Im}\,\tilde{\nu}_m^* = 0` needs to be checked
  for `star ν` to stay in `InRootHalfPlane`. In fact, `star_inRootHalfPlane_iff` shows that when
  `ν ∈ InRootHalfPlane`, `star ν ∈ InRootHalfPlane ↔ 0 < ν.re ∨ ν.im = 0`; purely imaginary roots
  `ν = i β` (`β > 0`) are flipped out of `InRootHalfPlane` by conjugation.
* **Line 910 branch rule**: Sets `\tilde{\nu}_n = \nu_n` when `\tilde{\mu}_n` is real and
  `\tilde{\nu}_n = \nu_n^*` otherwise. When `\nu` is purely imaginary (`ν = i β`, `β > 0`),
  `μ(ν)` is real, yet `line910_real_eigenvalue_branch_counterexample` constructs explicit parameters
  `Bi = 10`, `\hat{τ} = (sinh^2 1 + 10 sinh 1 cosh 1) / (100 cosh^2 1) > 0`, `ν = i` giving
  `mcvInner τHat (leftEigenfn τHat Bi ν) (rightEigenfn Bi ν) = -1 ≠ 1`, whereas uniform
  `νtilde = star ν` (as later written in Subsection II.E Step 1, line 1053) restores `+1`.
-/

public section

namespace Papers.arxiv_2608_13164

open MeasureTheory Set
open scoped Interval Topology

/-! ### Continuity, conjugation, and integration-by-parts helpers -/

/-- Interval integrability of the `mcvInner` integrand for continuous fields on `[0, 1]`. -/
theorem mcvInner_integrable_of_continuousOn (τHat : ℝ) {Ψ₁ Ψ₂ : ℝ → ℂ × ℂ}
    (h1 : ContinuousOn Ψ₁ (Icc 0 1)) (h2 : ContinuousOn Ψ₂ (Icc 0 1)) :
    IntervalIntegrable
      (fun x ↦ star (Ψ₁ x).1 * (Ψ₂ x).1 + (τHat : ℂ) * star (Ψ₁ x).2 * (Ψ₂ x).2)
      volume 0 1 := by
  have hc11 : ContinuousOn (fun x ↦ (Ψ₁ x).1) (Icc 0 1) := continuous_fst.comp_continuousOn h1
  have hc12 : ContinuousOn (fun x ↦ (Ψ₁ x).2) (Icc 0 1) := continuous_snd.comp_continuousOn h1
  have hc21 : ContinuousOn (fun x ↦ (Ψ₂ x).1) (Icc 0 1) := continuous_fst.comp_continuousOn h2
  have hc22 : ContinuousOn (fun x ↦ (Ψ₂ x).2) (Icc 0 1) := continuous_snd.comp_continuousOn h2
  have hc : ContinuousOn
      (fun x ↦ star (Ψ₁ x).1 * (Ψ₂ x).1 + (τHat : ℂ) * star (Ψ₁ x).2 * (Ψ₂ x).2)
      (Icc 0 1) :=
    ((continuous_star.comp_continuousOn hc11).mul hc21).add
      ((continuous_const.continuousOn.mul (continuous_star.comp_continuousOn hc12)).mul hc22)
  exact hc.intervalIntegrable_of_Icc zero_le_one

/-- Global continuity of `rightEigenfn Bi ν`. -/
theorem continuous_rightEigenfn (Bi : ℝ) (ν : ℂ) : Continuous (rightEigenfn Bi ν) := by
  rw [show rightEigenfn Bi ν = fun x : ℝ ↦
      (Complex.tan ν / (Bi : ℂ) * Complex.cos (ν * x), Complex.sin (ν * x)) from
    funext fun x ↦ Prod.ext (rightEigenfn_fst Bi ν x) (rightEigenfn_snd Bi ν x)]
  fun_prop

/-- Global continuity of `leftEigenfn τHat Bi νtilde`. -/
theorem continuous_leftEigenfn (τHat Bi : ℝ) (νtilde : ℂ) :
    Continuous (leftEigenfn τHat Bi νtilde) := by
  rw [show leftEigenfn τHat Bi νtilde = fun x : ℝ ↦
      (leftNormFactor τHat Bi νtilde *
        (-Complex.tan νtilde / (Bi : ℂ) * Complex.cos (νtilde * x)),
       leftNormFactor τHat Bi νtilde * Complex.sin (νtilde * x)) from
    funext fun x ↦ Prod.ext (leftEigenfn_fst τHat Bi νtilde x) (leftEigenfn_snd τHat Bi νtilde x)]
  fun_prop

private theorem hasDerivWithinAt_star {f : ℝ → ℂ} {s : Set ℝ} {x : ℝ}
    (hf : DifferentiableWithinAt ℝ f s x) :
    HasDerivWithinAt (fun y ↦ star (f y)) (star (derivWithin f s x)) s x :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt x hf.hasDerivWithinAt

private theorem integral_star_mul_derivWithin {u v : ℝ → ℂ}
    (hu : DifferentiableOn ℝ u (Icc 0 1))
    (hcu : ContinuousOn (derivWithin u (Icc 0 1)) (Icc 0 1))
    (hv : DifferentiableOn ℝ v (Icc 0 1))
    (hcv : ContinuousOn (derivWithin v (Icc 0 1)) (Icc 0 1)) :
    ∫ x in (0 : ℝ)..1, star (u x) * derivWithin v (Icc 0 1) x =
      star (u 1) * v 1 - star (u 0) * v 0 -
        ∫ x in (0 : ℝ)..1, star (derivWithin u (Icc 0 1) x) * v x := by
  have hu' : ∀ x ∈ [[(0 : ℝ), 1]],
      HasDerivWithinAt (fun y ↦ star (u y)) (star (derivWithin u (Icc 0 1) x))
        [[(0 : ℝ), 1]] x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx ⊢
    exact hasDerivWithinAt_star (hu x hx)
  have hv' : ∀ x ∈ [[(0 : ℝ), 1]],
      HasDerivWithinAt v (derivWithin v (Icc 0 1) x) [[(0 : ℝ), 1]] x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx ⊢
    exact (hv x hx).hasDerivWithinAt
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu' hv'
    ((continuous_star.comp_continuousOn hcu).intervalIntegrable_of_Icc zero_le_one)
    (hcv.intervalIntegrable_of_Icc zero_le_one)

private theorem mcvOp_continuousOn {τHat : ℝ} {Ψ : ℝ → ℂ × ℂ}
    (hΨ : DiffOnUnitInterval Ψ)
    (hc : ContinuousOn (derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1)) (Icc 0 1) ∧
          ContinuousOn (derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1)) (Icc 0 1)) :
    ContinuousOn (mcvOp τHat Ψ) (Icc 0 1) := by
  rw [diffOnUnitInterval_iff] at hΨ
  have hc2 : ContinuousOn (fun x ↦ (Ψ x).2) (Icc 0 1) := hΨ.2.continuousOn
  have h1 : ContinuousOn (fun x ↦ (mcvOp τHat Ψ x).1) (Icc 0 1) :=
    hc.2.neg.congr (fun x _ ↦ mcvOp_fst τHat Ψ x)
  have h2 : ContinuousOn (fun x ↦ (mcvOp τHat Ψ x).2) (Icc 0 1) :=
    ((continuous_const.continuousOn.mul hc.1).sub
      (continuous_const.continuousOn.mul hc2)).congr (fun x _ ↦ mcvOp_snd τHat Ψ x)
  exact h1.prodMk h2

private theorem mcvAdjointOp_continuousOn {τHat : ℝ} {Ψ : ℝ → ℂ × ℂ}
    (hΨ : DiffOnUnitInterval Ψ)
    (hc : ContinuousOn (derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1)) (Icc 0 1) ∧
          ContinuousOn (derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1)) (Icc 0 1)) :
    ContinuousOn (mcvAdjointOp τHat Ψ) (Icc 0 1) := by
  rw [diffOnUnitInterval_iff] at hΨ
  have hc2 : ContinuousOn (fun x ↦ (Ψ x).2) (Icc 0 1) := hΨ.2.continuousOn
  have h1 : ContinuousOn (fun x ↦ (mcvAdjointOp τHat Ψ x).1) (Icc 0 1) :=
    hc.2.congr (fun x _ ↦ mcvAdjointOp_fst τHat Ψ x)
  have h2 : ContinuousOn (fun x ↦ (mcvAdjointOp τHat Ψ x).2) (Icc 0 1) :=
    ((continuous_const.continuousOn.mul hc.1).sub
      (continuous_const.continuousOn.mul hc2)).congr (fun x _ ↦ mcvAdjointOp_snd τHat Ψ x)
  exact h1.prodMk h2

private theorem diffOnUnitInterval_continuousOn {Ψ : ℝ → ℂ × ℂ} (hΨ : DiffOnUnitInterval Ψ) :
    ContinuousOn Ψ (Icc 0 1) := by
  rw [diffOnUnitInterval_iff] at hΨ
  exact hΨ.1.continuousOn.prodMk hΨ.2.continuousOn

/-! ### Green identity and adjoint boundary condition characterization -/

/-- Conjugate symmetry of the weighted MCV scalar product `mcvInner` for continuous fields on
`[0, 1]`. -/
theorem mcvInner_conj_symm (τHat : ℝ) {Ψ₁ Ψ₂ : ℝ → ℂ × ℂ}
    (h1 : ContinuousOn Ψ₁ (Icc 0 1)) (h2 : ContinuousOn Ψ₂ (Icc 0 1)) :
    star (mcvInner τHat Ψ₁ Ψ₂) = mcvInner τHat Ψ₂ Ψ₁ := by
  rw [mcvInner_def, mcvInner_def]
  have hint := mcvInner_integrable_of_continuousOn τHat h1 h2
  have hcomm := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← RCLike.star_def] at hcomm
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [star_add, star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- Automatic continuity on `[0, 1]` of both component derivatives of any right eigenfunction. -/
theorem isRightEigenpair_continuousOn_deriv {τHat Bi : ℝ} {μ : ℂ} {Ψ : ℝ → ℂ × ℂ}
    (hτ : τHat ≠ 0) (h : IsRightEigenpair τHat Bi μ Ψ) :
    ContinuousOn (derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1)) (Icc 0 1) ∧
    ContinuousOn (derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1)) (Icc 0 1) := by
  have hcomp : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1) x = -μ * (Ψ x).1 ∧
      derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1) x = -(1 + (τHat : ℂ) * μ) * (Ψ x).2 :=
    fun x hx ↦ rightEigenpair_componentwise hτ h hx
  rw [isRightEigenpair_iff, diffOnUnitInterval_iff] at h
  refine ⟨?_, ?_⟩
  · exact (continuous_const.continuousOn.mul h.1.2.continuousOn).congr
      (fun x hx ↦ (hcomp x hx).2)
  · exact (continuous_const.continuousOn.mul h.1.1.continuousOn).congr
      (fun x hx ↦ (hcomp x hx).1)

/-- Automatic continuity on `[0, 1]` of both component derivatives of any adjoint eigenfunction. -/
theorem isAdjointEigenpair_continuousOn_deriv {τHat Bi : ℝ} {μ : ℂ} {Ψ : ℝ → ℂ × ℂ}
    (hτ : τHat ≠ 0) (h : IsAdjointEigenpair τHat Bi μ Ψ) :
    ContinuousOn (derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1)) (Icc 0 1) ∧
    ContinuousOn (derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1)) (Icc 0 1) := by
  have hr := (isAdjointEigenpair_iff_rightEigenpair_parityFlip τHat Bi μ Ψ).mp h
  have hcr := isRightEigenpair_continuousOn_deriv hτ hr
  have hr_diff : DifferentiableOn ℝ (fun y ↦ (parityFlip Ψ y).1) (Icc 0 1) := by
    rw [isRightEigenpair_iff, diffOnUnitInterval_iff] at hr
    exact hr.1.1
  have hd1 : EqOn (derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1))
      (fun x ↦ -derivWithin (fun y ↦ (parityFlip Ψ y).1) (Icc 0 1) x) (Icc 0 1) := by
    intro x hx
    have hdiff := (hr_diff x hx).hasDerivWithinAt.neg
    have hcongr : (-fun y ↦ (parityFlip Ψ y).1) = fun y ↦ (Ψ y).1 := by
      ext y; simp
    rw [hcongr] at hdiff
    exact hdiff.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  have hd2 : EqOn (derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1))
      (derivWithin (fun y ↦ (parityFlip Ψ y).2) (Icc 0 1)) (Icc 0 1) := by
    intro x _; simp
  exact ⟨hcr.1.neg.congr hd1, hcr.2.congr hd2⟩

/-- Integration-by-parts Green identity relating `mcvOp` and `mcvAdjointOp` on `[0, 1]`. -/
theorem mcvInner_mcvOp_eq_mcvAdjointOp {τHat : ℝ} (hτ : τHat ≠ 0) {Ψ₁ Ψ₂ : ℝ → ℂ × ℂ}
    (h1 : DiffOnUnitInterval Ψ₁)
    (hc1 : ContinuousOn (derivWithin (fun y ↦ (Ψ₁ y).1) (Icc 0 1)) (Icc 0 1) ∧
           ContinuousOn (derivWithin (fun y ↦ (Ψ₁ y).2) (Icc 0 1)) (Icc 0 1))
    (h2 : DiffOnUnitInterval Ψ₂)
    (hc2 : ContinuousOn (derivWithin (fun y ↦ (Ψ₂ y).1) (Icc 0 1)) (Icc 0 1) ∧
           ContinuousOn (derivWithin (fun y ↦ (Ψ₂ y).2) (Icc 0 1)) (Icc 0 1)) :
    mcvInner τHat Ψ₁ (mcvOp τHat Ψ₂) =
      mcvInner τHat (mcvAdjointOp τHat Ψ₁) Ψ₂ -
        (star (Ψ₁ 1).1 * (Ψ₂ 1).2 + star (Ψ₁ 1).2 * (Ψ₂ 1).1 -
          (star (Ψ₁ 0).1 * (Ψ₂ 0).2 + star (Ψ₁ 0).2 * (Ψ₂ 0).1)) := by
  have hτc : (τHat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  rw [diffOnUnitInterval_iff] at h1 h2
  let fI1 : ℝ → ℂ := fun x ↦ star (Ψ₁ x).1 * derivWithin (fun y ↦ (Ψ₂ y).2) (Icc 0 1) x
  let fI2 : ℝ → ℂ := fun x ↦ star (Ψ₁ x).2 * derivWithin (fun y ↦ (Ψ₂ y).1) (Icc 0 1) x
  let fI3 : ℝ → ℂ := fun x ↦ star (Ψ₁ x).2 * (Ψ₂ x).2
  let fJ1 : ℝ → ℂ := fun x ↦ star (derivWithin (fun y ↦ (Ψ₁ y).2) (Icc 0 1) x) * (Ψ₂ x).1
  let fJ2 : ℝ → ℂ := fun x ↦ star (derivWithin (fun y ↦ (Ψ₁ y).1) (Icc 0 1) x) * (Ψ₂ x).2
  have hi_I1 : IntervalIntegrable fI1 volume 0 1 :=
    ((continuous_star.comp_continuousOn h1.1.continuousOn).mul hc2.2).intervalIntegrable_of_Icc
      zero_le_one
  have hi_I2 : IntervalIntegrable fI2 volume 0 1 :=
    ((continuous_star.comp_continuousOn h1.2.continuousOn).mul hc2.1).intervalIntegrable_of_Icc
      zero_le_one
  have hi_I3 : IntervalIntegrable fI3 volume 0 1 :=
    ((continuous_star.comp_continuousOn h1.2.continuousOn).mul
      h2.2.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hi_J1 : IntervalIntegrable fJ1 volume 0 1 :=
    ((continuous_star.comp_continuousOn hc1.2).mul h2.1.continuousOn).intervalIntegrable_of_Icc
      zero_le_one
  have hi_J2 : IntervalIntegrable fJ2 volume 0 1 :=
    ((continuous_star.comp_continuousOn hc1.1).mul h2.2.continuousOn).intervalIntegrable_of_Icc
      zero_le_one
  have hLHS : mcvInner τHat Ψ₁ (mcvOp τHat Ψ₂) =
      -(∫ x in (0 : ℝ)..1, fI1 x) - (∫ x in (0 : ℝ)..1, fI2 x) - (∫ x in (0 : ℝ)..1, fI3 x) := by
    rw [mcvInner_def]
    have hcongr : EqOn
        (fun x ↦ star (Ψ₁ x).1 * (mcvOp τHat Ψ₂ x).1 +
          (τHat : ℂ) * star (Ψ₁ x).2 * (mcvOp τHat Ψ₂ x).2)
        (fun x ↦ (-fI1 x - fI2 x) - fI3 x) (Icc 0 1) := by
      intro x _
      simp only [fI1, fI2, fI3, mcvOp_fst, mcvOp_snd]
      field_simp; ring
    have hi_neg1 : IntervalIntegrable (fun x ↦ -fI1 x) volume 0 1 := hi_I1.neg
    have hi12 : IntervalIntegrable (fun x ↦ -fI1 x - fI2 x) volume 0 1 := hi_neg1.sub hi_I2
    rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le zero_le_one]),
      intervalIntegral.integral_sub hi12 hi_I3,
      intervalIntegral.integral_sub hi_neg1 hi_I2,
      intervalIntegral.integral_neg]
  have hRHS : mcvInner τHat (mcvAdjointOp τHat Ψ₁) Ψ₂ =
      (∫ x in (0 : ℝ)..1, fJ1 x) + (∫ x in (0 : ℝ)..1, fJ2 x) - (∫ x in (0 : ℝ)..1, fI3 x) := by
    rw [mcvInner_def]
    have hcongr : EqOn
        (fun x ↦ star (mcvAdjointOp τHat Ψ₁ x).1 * (Ψ₂ x).1 +
          (τHat : ℂ) * star (mcvAdjointOp τHat Ψ₁ x).2 * (Ψ₂ x).2)
        (fun x ↦ (fJ1 x + fJ2 x) - fI3 x) (Icc 0 1) := by
      intro x _
      simp only [fJ1, fJ2, fI3, mcvAdjointOp_fst, mcvAdjointOp_snd,
        star_sub, star_mul', star_div₀, star_one, RCLike.star_def, Complex.conj_ofReal]
      field_simp; ring
    have hj12 : IntervalIntegrable (fun x ↦ fJ1 x + fJ2 x) volume 0 1 := hi_J1.add hi_J2
    rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le zero_le_one]),
      intervalIntegral.integral_sub hj12 hi_I3,
      intervalIntegral.integral_add hi_J1 hi_J2]
  have hibp1 := integral_star_mul_derivWithin h1.1 hc1.1 h2.2 hc2.2
  have hibp2 := integral_star_mul_derivWithin h1.2 hc1.2 h2.1 hc2.1
  linear_combination hLHS - hRHS - hibp1 - hibp2

/-- Exact adjoint symmetry
`mcvInner τHat Ψ₁ (mcvOp τHat Ψ₂) = mcvInner τHat (mcvAdjointOp τHat Ψ₁) Ψ₂`
under `AdjointBC Bi Ψ₁` and `RightBC Bi Ψ₂`. -/
theorem mcvInner_mcvOp_eq_mcvAdjointOp_of_bc {τHat Bi : ℝ} (hτ : τHat ≠ 0) {Ψ₁ Ψ₂ : ℝ → ℂ × ℂ}
    (h1 : DiffOnUnitInterval Ψ₁)
    (hc1 : ContinuousOn (derivWithin (fun y ↦ (Ψ₁ y).1) (Icc 0 1)) (Icc 0 1) ∧
           ContinuousOn (derivWithin (fun y ↦ (Ψ₁ y).2) (Icc 0 1)) (Icc 0 1))
    (h2 : DiffOnUnitInterval Ψ₂)
    (hc2 : ContinuousOn (derivWithin (fun y ↦ (Ψ₂ y).1) (Icc 0 1)) (Icc 0 1) ∧
           ContinuousOn (derivWithin (fun y ↦ (Ψ₂ y).2) (Icc 0 1)) (Icc 0 1))
    (hbc1 : AdjointBC Bi Ψ₁) (hbc2 : RightBC Bi Ψ₂) :
    mcvInner τHat Ψ₁ (mcvOp τHat Ψ₂) = mcvInner τHat (mcvAdjointOp τHat Ψ₁) Ψ₂ := by
  rw [mcvInner_mcvOp_eq_mcvAdjointOp hτ h1 hc1 h2 hc2]
  rw [adjointBC_iff] at hbc1
  rw [rightBC_iff] at hbc2
  have hbr : star (Ψ₁ 1).1 * (Ψ₂ 1).2 + star (Ψ₁ 1).2 * (Ψ₂ 1).1 -
      (star (Ψ₁ 0).1 * (Ψ₂ 0).2 + star (Ψ₁ 0).2 * (Ψ₂ 0).1) = 0 := by
    rw [hbc1.1, hbc1.2, hbc2.1, hbc2.2]
    simp only [star_zero, zero_mul, mul_zero, add_zero, sub_zero, star_mul', star_neg,
      RCLike.star_def, Complex.conj_ofReal]
    ring
  rw [hbr, sub_zero]

/-- Characterization of `AdjointBC Bi Ψ₁` as vanishing of the integration-by-parts boundary bracket
for all `Ψ₂` satisfying `RightBC Bi Ψ₂`. -/
theorem adjointBC_iff_boundary_vanishes (Bi : ℝ) (Ψ₁ : ℝ → ℂ × ℂ) :
    AdjointBC Bi Ψ₁ ↔
      ∀ Ψ₂ : ℝ → ℂ × ℂ, RightBC Bi Ψ₂ →
        star (Ψ₁ 1).1 * (Ψ₂ 1).2 + star (Ψ₁ 1).2 * (Ψ₂ 1).1 -
          (star (Ψ₁ 0).1 * (Ψ₂ 0).2 + star (Ψ₁ 0).2 * (Ψ₂ 0).1) = 0 := by
  constructor
  · intro hbc1 Ψ₂ hbc2
    rw [adjointBC_iff] at hbc1
    rw [rightBC_iff] at hbc2
    rw [hbc1.1, hbc1.2, hbc2.1, hbc2.2]
    simp only [star_zero, zero_mul, mul_zero, add_zero, sub_zero, star_mul', star_neg,
      RCLike.star_def, Complex.conj_ofReal]
    ring
  · intro h
    have h1 := h (fun x ↦ ((x : ℂ), (Bi : ℂ) * x)) (by rw [rightBC_iff]; simp)
    have h0 := h (fun x ↦ (((1 - x : ℝ) : ℂ), 0)) (by rw [rightBC_iff]; simp)
    simp only [Complex.ofReal_zero, mul_zero, Complex.ofReal_one, mul_one, sub_zero, add_zero,
      zero_add, sub_self, zero_sub] at h1 h0
    rw [adjointBC_iff]
    refine ⟨star_eq_zero.mp (neg_eq_zero.mp h0), ?_⟩
    have hs : star ((Ψ₁ 1).2 + (Bi : ℂ) * (Ψ₁ 1).1) = 0 := by
      simpa [star_add, star_mul', RCLike.star_def, Complex.conj_ofReal, mul_comm, add_comm]
        using h1
    linear_combination star_eq_zero.mp hs

/-- Smooth-test-function characterization of `AdjointBC Bi Ψ₁` directly via the Green identity
`\langle Ψ₁, \mathcal{L} Ψ₂ \rangle = \langle \mathcal{L}^\dagger Ψ₁, Ψ₂ \rangle`. -/
theorem adjointBC_iff_mcvInner_mcvOp_eq {τHat : ℝ} (hτ : τHat ≠ 0) (Bi : ℝ) {Ψ₁ : ℝ → ℂ × ℂ}
    (h1 : DiffOnUnitInterval Ψ₁)
    (hc1 : ContinuousOn (derivWithin (fun y ↦ (Ψ₁ y).1) (Icc 0 1)) (Icc 0 1) ∧
           ContinuousOn (derivWithin (fun y ↦ (Ψ₁ y).2) (Icc 0 1)) (Icc 0 1)) :
    AdjointBC Bi Ψ₁ ↔
      ∀ Ψ₂ : ℝ → ℂ × ℂ, DiffOnUnitInterval Ψ₂ →
        ContinuousOn (derivWithin (fun y ↦ (Ψ₂ y).1) (Icc 0 1)) (Icc 0 1) →
        ContinuousOn (derivWithin (fun y ↦ (Ψ₂ y).2) (Icc 0 1)) (Icc 0 1) →
        RightBC Bi Ψ₂ →
        mcvInner τHat Ψ₁ (mcvOp τHat Ψ₂) = mcvInner τHat (mcvAdjointOp τHat Ψ₁) Ψ₂ := by
  constructor
  · exact fun hbc1 Ψ₂ h2 hc21 hc22 hbc2 ↦
      mcvInner_mcvOp_eq_mcvAdjointOp_of_bc hτ h1 hc1 h2 ⟨hc21, hc22⟩ hbc1 hbc2
  · intro h
    have htest : ∀ (Ψ₂ : ℝ → ℂ × ℂ), DiffOnUnitInterval Ψ₂ →
        ContinuousOn (derivWithin (fun y ↦ (Ψ₂ y).1) (Icc 0 1)) (Icc 0 1) →
        ContinuousOn (derivWithin (fun y ↦ (Ψ₂ y).2) (Icc 0 1)) (Icc 0 1) →
        RightBC Bi Ψ₂ →
        star (Ψ₁ 1).1 * (Ψ₂ 1).2 + star (Ψ₁ 1).2 * (Ψ₂ 1).1 -
          (star (Ψ₁ 0).1 * (Ψ₂ 0).2 + star (Ψ₁ 0).2 * (Ψ₂ 0).1) = 0 := by
      intro Ψ₂ h2 hc21 hc22 hbc2
      have heq := h Ψ₂ h2 hc21 hc22 hbc2
      rw [mcvInner_mcvOp_eq_mcvAdjointOp hτ h1 hc1 h2 ⟨hc21, hc22⟩] at heq
      linear_combination -heq
    have hd_id : ∀ x ∈ Icc (0 : ℝ) 1,
        derivWithin (fun y : ℝ ↦ (y : ℂ)) (Icc 0 1) x = 1 := fun x hx ↦
      (((hasDerivAt_id x).ofReal_comp).hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc zero_lt_one x hx)
    have hd_bix : ∀ x ∈ Icc (0 : ℝ) 1,
        derivWithin (fun y : ℝ ↦ (Bi : ℂ) * (y : ℂ)) (Icc 0 1) x = (Bi : ℂ) := fun x hx ↦ by
      simpa using (((hasDerivAt_id x).ofReal_comp.const_mul (Bi : ℂ)).hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc zero_lt_one x hx)
    have hd_const : ∀ x ∈ Icc (0 : ℝ) 1,
        derivWithin (fun _ : ℝ ↦ (0 : ℂ)) (Icc 0 1) x = 0 := fun x hx ↦
      (hasDerivWithinAt_const x (Icc 0 1) (0 : ℂ)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one x hx)
    have hd_one_sub : ∀ x ∈ Icc (0 : ℝ) 1,
        derivWithin (fun y : ℝ ↦ (((1 - y : ℝ) : ℂ))) (Icc 0 1) x = -1 := fun x hx ↦ by
      have hh : HasDerivAt (fun y : ℝ ↦ ((1 - y : ℝ) : ℂ)) (-1) x := by
        simpa using ((hasDerivAt_id x).const_sub 1).ofReal_comp
      exact hh.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
    have hbr1 := htest (fun x ↦ ((x : ℂ), (Bi : ℂ) * x))
      ((diffOnUnitInterval_iff _).mpr
        ⟨Complex.ofRealCLM.differentiable.differentiableOn,
          (Complex.ofRealCLM.differentiable.differentiableOn).const_mul (Bi : ℂ)⟩)
      (continuous_const.continuousOn.congr (fun x hx ↦ hd_id x hx))
      (continuous_const.continuousOn.congr (fun x hx ↦ hd_bix x hx))
      (by rw [rightBC_iff]; simp)
    have hbr0 := htest (fun x ↦ (((1 - x : ℝ) : ℂ), 0))
      ((diffOnUnitInterval_iff _).mpr
        ⟨(Complex.ofRealCLM.differentiable.comp
          ((differentiable_const (1 : ℝ)).sub differentiable_id)).differentiableOn,
          differentiableOn_const 0⟩)
      (continuous_const.continuousOn.congr (fun x hx ↦ hd_one_sub x hx))
      (continuous_const.continuousOn.congr (fun x hx ↦ hd_const x hx))
      (by rw [rightBC_iff]; simp)
    simp only [Complex.ofReal_zero, mul_zero, Complex.ofReal_one, mul_one, sub_zero, add_zero,
      zero_add, sub_self, zero_sub] at hbr1 hbr0
    rw [adjointBC_iff]
    refine ⟨star_eq_zero.mp (neg_eq_zero.mp hbr0), ?_⟩
    have hs : star ((Ψ₁ 1).2 + (Bi : ℂ) * (Ψ₁ 1).1) = 0 := by
      simpa [star_add, star_mul', RCLike.star_def, Complex.conj_ofReal, mul_comm, add_comm]
        using hbr1
    linear_combination star_eq_zero.mp hs

/-! ### Strict dissipativity (`μ.re < 0`) -/

/-- Exact real-part dissipativity identity for `mcvOp` under `RightBC Bi`. -/
theorem mcvInner_mcvOp_re_eq {τHat Bi : ℝ} (hτ : 0 < τHat) {Ψ : ℝ → ℂ × ℂ}
    (hΨ : DiffOnUnitInterval Ψ)
    (hc : ContinuousOn (derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1)) (Icc 0 1) ∧
          ContinuousOn (derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1)) (Icc 0 1))
    (hbc : RightBC Bi Ψ) :
    2 * (mcvInner τHat Ψ (mcvOp τHat Ψ)).re =
      -2 * Bi * ‖(Ψ 1).1‖ ^ 2 - 2 * ∫ x in (0 : ℝ)..1, ‖(Ψ x).2‖ ^ 2 := by
  have hgreen := mcvInner_mcvOp_eq_mcvAdjointOp hτ.ne' hΨ hc hΨ hc
  have hconj := mcvInner_conj_symm τHat (diffOnUnitInterval_continuousOn hΨ)
    (@mcvOp_continuousOn τHat Ψ hΨ hc)
  have hsum_op : mcvInner τHat (mcvAdjointOp τHat Ψ) Ψ + mcvInner τHat (mcvOp τHat Ψ) Ψ =
      ∫ x in (0 : ℝ)..1, (-2 * ((‖(Ψ x).2‖ ^ 2 : ℝ) : ℂ)) := by
    have hiA := mcvInner_integrable_of_continuousOn τHat
      (@mcvAdjointOp_continuousOn τHat Ψ hΨ hc) (diffOnUnitInterval_continuousOn hΨ)
    have hiB := mcvInner_integrable_of_continuousOn τHat
      (@mcvOp_continuousOn τHat Ψ hΨ hc) (diffOnUnitInterval_continuousOn hΨ)
    rw [mcvInner_def, mcvInner_def, ← intervalIntegral.integral_add hiA hiB]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hτc : (τHat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    simp only [mcvAdjointOp_fst, mcvAdjointOp_snd, mcvOp_fst, mcvOp_snd, star_sub, star_neg,
      star_mul', star_div₀, star_one, RCLike.star_def, Complex.conj_ofReal]
    have hnorm : star (Ψ x).2 * (Ψ x).2 = ((‖(Ψ x).2‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul']; norm_cast
    rw [← hnorm, RCLike.star_def]
    field_simp; ring
  have hbr : star (Ψ 1).1 * (Ψ 1).2 + star (Ψ 1).2 * (Ψ 1).1 -
      (star (Ψ 0).1 * (Ψ 0).2 + star (Ψ 0).2 * (Ψ 0).1) =
      (((2 * Bi * ‖(Ψ 1).1‖ ^ 2 : ℝ)) : ℂ) := by
    rw [rightBC_iff] at hbc
    rw [hbc.1, hbc.2]
    have hnorm : star (Ψ 1).1 * (Ψ 1).1 = (‖(Ψ 1).1‖ : ℂ) ^ 2 := by
      rw [RCLike.star_def, Complex.conj_mul']
    simp only [star_zero, zero_mul, mul_zero, add_zero, sub_zero, star_mul',
      RCLike.star_def, Complex.conj_ofReal]
    push_cast
    rw [← hnorm, RCLike.star_def]
    ring
  have hcomb : mcvInner τHat Ψ (mcvOp τHat Ψ) + star (mcvInner τHat Ψ (mcvOp τHat Ψ)) =
      -(((2 * Bi * ‖(Ψ 1).1‖ ^ 2 : ℝ)) : ℂ) -
        (((2 * ∫ x in (0 : ℝ)..1, ‖(Ψ x).2‖ ^ 2 : ℝ)) : ℂ) := by
    rw [hconj, hgreen, hbr]
    have hadd : mcvInner τHat (mcvAdjointOp τHat Ψ) Ψ -
        (((2 * Bi * ‖(Ψ 1).1‖ ^ 2 : ℝ)) : ℂ) + mcvInner τHat (mcvOp τHat Ψ) Ψ =
        (mcvInner τHat (mcvAdjointOp τHat Ψ) Ψ + mcvInner τHat (mcvOp τHat Ψ) Ψ) -
          (((2 * Bi * ‖(Ψ 1).1‖ ^ 2 : ℝ)) : ℂ) := by ring
    rw [hadd, hsum_op]
    have hint_real : (∫ x in (0 : ℝ)..1, (-2 * ((‖(Ψ x).2‖ ^ 2 : ℝ) : ℂ))) =
        -(((2 * ∫ x in (0 : ℝ)..1, ‖(Ψ x).2‖ ^ 2 : ℝ)) : ℂ) := by
      have hcongr : (fun x : ℝ ↦ -2 * ((‖(Ψ x).2‖ ^ 2 : ℝ) : ℂ)) =
          fun x : ℝ ↦ (((-2 * ‖(Ψ x).2‖ ^ 2 : ℝ)) : ℂ) := by
        ext x; push_cast; ring
      rw [hcongr, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
      push_cast; ring
    rw [hint_real]; ring
  have hre := congrArg Complex.re hcomb
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.sub_re,
    Complex.neg_re, Complex.ofReal_re] at hre
  linarith

/-- Positivity and reality of `mcvInner τHat Ψ Ψ` for any nonzero continuous field on `[0, 1]`
when `\hat{τ} > 0`. -/
theorem mcvInner_self_pos_of_continuousOn {τHat : ℝ} (hτ : 0 < τHat) {Ψ : ℝ → ℂ × ℂ}
    (hcont : ContinuousOn Ψ (Icc 0 1)) (hne : ∃ x ∈ Icc (0 : ℝ) 1, Ψ x ≠ 0) :
    (mcvInner τHat Ψ Ψ).im = 0 ∧ 0 < (mcvInner τHat Ψ Ψ).re := by
  have hreal : mcvInner τHat Ψ Ψ =
      (((∫ x in (0 : ℝ)..1, (‖(Ψ x).1‖ ^ 2 + τHat * ‖(Ψ x).2‖ ^ 2 : ℝ)) : ℝ) : ℂ) := by
    rw [mcvInner_def, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hn1 : star (Ψ x).1 * (Ψ x).1 = (‖(Ψ x).1‖ : ℂ) ^ 2 := by
      rw [RCLike.star_def, Complex.conj_mul']
    have hn2 : star (Ψ x).2 * (Ψ x).2 = (‖(Ψ x).2‖ : ℂ) ^ 2 := by
      rw [RCLike.star_def, Complex.conj_mul']
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc (τHat : ℂ),
      hn1, hn2]
  rw [hreal, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  rcases hne with ⟨x₀, hx₀, hne0⟩
  have hc1 : ContinuousOn (fun x ↦ (Ψ x).1) (Icc 0 1) := continuous_fst.comp_continuousOn hcont
  have hc2 : ContinuousOn (fun x ↦ (Ψ x).2) (Icc 0 1) := continuous_snd.comp_continuousOn hcont
  have hcf : ContinuousOn (fun x ↦ ‖(Ψ x).1‖ ^ 2 + τHat * ‖(Ψ x).2‖ ^ 2) (Icc 0 1) :=
    (hc1.norm.pow 2).add (continuous_const.continuousOn.mul (hc2.norm.pow 2))
  refine intervalIntegral.integral_pos zero_lt_one hcf ?_ ⟨x₀, hx₀, ?_⟩
  · intro x _
    positivity
  · by_cases h1 : (Ψ x₀).1 ≠ 0
    · have hp1 : 0 < ‖(Ψ x₀).1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
      have hp2 : 0 ≤ τHat * ‖(Ψ x₀).2‖ ^ 2 := by positivity
      linarith
    · have h2 : (Ψ x₀).2 ≠ 0 := fun h2 ↦ hne0 (Prod.ext (not_not.mp h1) h2)
      have hp1 : 0 ≤ ‖(Ψ x₀).1‖ ^ 2 := sq_nonneg _
      have hp2 : 0 < τHat * ‖(Ψ x₀).2‖ ^ 2 := mul_pos hτ (sq_pos_of_pos (norm_pos_iff.mpr h2))
      linarith

/-- Every right eigenvalue of the MCV operator satisfies `\mathrm{Re}\,\mu < 0` when `\hat{τ} > 0`
and `Bi > 0`. -/
theorem rightEigenpair_re_lt_zero {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi)
    {μ : ℂ} {Ψ : ℝ → ℂ × ℂ} (h : IsRightEigenpair τHat Bi μ Ψ) : μ.re < 0 := by
  have hc := isRightEigenpair_continuousOn_deriv hτ.ne' h
  have hcomp : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1) x = -μ * (Ψ x).1 ∧
      derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1) x = -(1 + (τHat : ℂ) * μ) * (Ψ x).2 :=
    fun x hx ↦ rightEigenpair_componentwise hτ.ne' h hx
  rw [isRightEigenpair_iff] at h
  rcases h with ⟨hΨ, hbc, hne, heig⟩
  have hself := mcvInner_self_pos_of_continuousOn hτ (diffOnUnitInterval_continuousOn hΨ) hne
  have hmcv : mcvInner τHat Ψ (mcvOp τHat Ψ) = μ * mcvInner τHat Ψ Ψ := by
    rw [mcvInner_def, mcvInner_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [heig x hx]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hre_op := mcvInner_mcvOp_re_eq hτ hΨ hc hbc
  have hmcv_re : (mcvInner τHat Ψ (mcvOp τHat Ψ)).re = μ.re * (mcvInner τHat Ψ Ψ).re := by
    rw [hmcv, Complex.mul_re, hself.1, mul_zero, sub_zero]
  have hpos_diss : 0 < Bi * ‖(Ψ 1).1‖ ^ 2 + ∫ x in (0 : ℝ)..1, ‖(Ψ x).2‖ ^ 2 := by
    by_cases h2 : ∃ x ∈ Icc (0 : ℝ) 1, (Ψ x).2 ≠ 0
    · rcases h2 with ⟨x₂, hx₂, hx2ne⟩
      have hc2 : ContinuousOn (fun x ↦ ‖(Ψ x).2‖ ^ 2) (Icc 0 1) :=
        ((continuous_snd.comp_continuousOn (diffOnUnitInterval_continuousOn hΨ)).norm).pow 2
      have hint_pos : 0 < ∫ x in (0 : ℝ)..1, ‖(Ψ x).2‖ ^ 2 :=
        intervalIntegral.integral_pos zero_lt_one hc2 (fun x _ ↦ sq_nonneg _)
          ⟨x₂, hx₂, sq_pos_of_pos (norm_pos_iff.mpr hx2ne)⟩
      have hbi_nonneg : 0 ≤ Bi * ‖(Ψ 1).1‖ ^ 2 := by positivity
      linarith
    · push Not at h2
      have hd1 : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1) x = 0 := by
        intro x hx
        rw [(hcomp x hx).2, h2 x hx, mul_zero]
      rw [diffOnUnitInterval_iff] at hΨ
      rcases hne with ⟨x₀, hx₀, hne0⟩
      have hconst := constant_of_derivWithin_zero hΨ.1 (fun y hy ↦ hd1 y ⟨hy.1, hy.2.le⟩)
      have h10 : (Ψ 1).1 = (Ψ x₀).1 :=
        (hconst 1 ⟨zero_le_one, le_rfl⟩).trans (hconst x₀ hx₀).symm
      have h1ne : (Ψ 1).1 ≠ 0 := by
        intro hzero
        exact hne0 (Prod.ext (h10.symm.trans hzero) (h2 x₀ hx₀))
      have hbi_pos : 0 < Bi * ‖(Ψ 1).1‖ ^ 2 :=
        mul_pos hBi (sq_pos_of_pos (norm_pos_iff.mpr h1ne))
      have hint_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, ‖(Ψ x).2‖ ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one (fun x _ ↦ sq_nonneg _)
      linarith
  have hneg : 2 * μ.re * (mcvInner τHat Ψ Ψ).re < 0 := by
    linarith [hmcv_re, hre_op, hpos_diss]
  nlinarith [hself.2]

/-- Every adjoint (left) eigenvalue of `\mathcal{L}^\dagger` satisfies
`\mathrm{Re}\,\tilde{\mu} < 0` when `\hat{τ} > 0` and `Bi > 0`. -/
theorem adjointEigenpair_re_lt_zero {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi)
    {μ : ℂ} {Ψ : ℝ → ℂ × ℂ} (h : IsAdjointEigenpair τHat Bi μ Ψ) : μ.re < 0 :=
  rightEigenpair_re_lt_zero hτ hBi
    ((isAdjointEigenpair_iff_rightEigenpair_parityFlip τHat Bi μ Ψ).mp h)

/-! ### Biorthogonality of right and adjoint eigenfunctions -/

/-- Fundamental biorthogonality identity
`(\mu - \tilde{\mu}^*) \langle \tilde{\Psi}, \Psi \rangle = 0` for any right and adjoint
eigenpairs. -/
theorem eigenvalue_sub_conj_mul_mcvInner_eq_zero {τHat Bi : ℝ} (hτ : τHat ≠ 0)
    {μ μtilde : ℂ} {Ψ Ψtilde : ℝ → ℂ × ℂ}
    (hR : IsRightEigenpair τHat Bi μ Ψ) (hA : IsAdjointEigenpair τHat Bi μtilde Ψtilde) :
    (μ - star μtilde) * mcvInner τHat Ψtilde Ψ = 0 := by
  have hcR := isRightEigenpair_continuousOn_deriv hτ hR
  have hcA := isAdjointEigenpair_continuousOn_deriv hτ hA
  rw [isRightEigenpair_iff] at hR
  rw [isAdjointEigenpair_iff] at hA
  have hsym := mcvInner_mcvOp_eq_mcvAdjointOp_of_bc hτ hA.1 hcA hR.1 hcR hA.2.1 hR.2.1
  have hLHS : mcvInner τHat Ψtilde (mcvOp τHat Ψ) = μ * mcvInner τHat Ψtilde Ψ := by
    rw [mcvInner_def, mcvInner_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [hR.2.2.2 x hx]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hRHS : mcvInner τHat (mcvAdjointOp τHat Ψtilde) Ψ =
      star μtilde * mcvInner τHat Ψtilde Ψ := by
    rw [mcvInner_def, mcvInner_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [hA.2.2.2 x hx]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, star_mul']
    ring
  rw [hLHS, hRHS] at hsym
  linear_combination hsym

/-- Biorthogonality: if `μ ≠ star μtilde`, then `mcvInner τHat Ψtilde Ψ = 0`. -/
theorem mcvInner_eq_zero_of_ne_star {τHat Bi : ℝ} (hτ : τHat ≠ 0)
    {μ μtilde : ℂ} {Ψ Ψtilde : ℝ → ℂ × ℂ}
    (hR : IsRightEigenpair τHat Bi μ Ψ) (hA : IsAdjointEigenpair τHat Bi μtilde Ψtilde)
    (hne : μ ≠ star μtilde) : mcvInner τHat Ψtilde Ψ = 0 :=
  (mul_eq_zero.mp (eigenvalue_sub_conj_mul_mcvInner_eq_zero hτ hR hA)).resolve_left
    (sub_ne_zero.mpr hne)

/-- If `mcvInner τHat Ψtilde Ψ ≠ 0`, then `μ = star μtilde`. -/
theorem eq_star_of_mcvInner_ne_zero {τHat Bi : ℝ} (hτ : τHat ≠ 0)
    {μ μtilde : ℂ} {Ψ Ψtilde : ℝ → ℂ × ℂ}
    (hR : IsRightEigenpair τHat Bi μ Ψ) (hA : IsAdjointEigenpair τHat Bi μtilde Ψtilde)
    (hne : mcvInner τHat Ψtilde Ψ ≠ 0) : μ = star μtilde :=
  sub_eq_zero.mp ((mul_eq_zero.mp (eigenvalue_sub_conj_mul_mcvInner_eq_zero hτ hR hA)).resolve_right
    hne)

/-- Biorthogonality of unnormalized left and right eigenfunctions for distinct roots
`ν₁ ≠ ν₂` in `InRootHalfPlane`. -/
theorem mcvInner_unnormalizedLeftEigenfn_rightEigenfn_eq_zero {τHat Bi : ℝ}
    (hτ : 0 < τHat) (hBi : 0 < Bi) {ν₁ ν₂ : ℂ}
    (h₁ : InRootHalfPlane ν₁) (h₂ : InRootHalfPlane ν₂)
    (htr₁ : transcendentalEq τHat Bi ν₁ = 0) (htr₂ : transcendentalEq τHat Bi ν₂ = 0)
    (hne : ν₁ ≠ ν₂) :
    mcvInner τHat (unnormalizedLeftEigenfn Bi (star ν₁)) (rightEigenfn Bi ν₂) = 0 := by
  have htr₁_star : transcendentalEq τHat Bi (star ν₁) = 0 := by
    rw [transcendentalEq_star, htr₁, star_zero]
  have hν₁_star_ne : star ν₁ ≠ 0 := star_ne_zero.mpr h₁.ne_zero
  have hR := isRightEigenpair_rightEigenfn hτ hBi h₂.ne_zero htr₂
  have hA := isAdjointEigenpair_unnormalizedLeftEigenfn hτ hBi hν₁_star_ne htr₁_star
  refine mcvInner_eq_zero_of_ne_star hτ.ne' hR hA fun heq ↦ hne ?_
  rw [← eigenvalueOfRoot_star, star_star] at heq
  exact eigenvalueOfRoot_injOn_roots hτ hBi h₁ h₂ htr₁ htr₂ heq.symm

/-- Biorthogonality of normalized left and right eigenfunctions for distinct roots `ν₁ ≠ ν₂`
in `InRootHalfPlane`. -/
theorem mcvInner_leftEigenfn_rightEigenfn_eq_zero {τHat Bi : ℝ}
    (hτ : 0 < τHat) (hBi : 0 < Bi) {ν₁ ν₂ : ℂ}
    (h₁ : InRootHalfPlane ν₁) (h₂ : InRootHalfPlane ν₂)
    (htr₁ : transcendentalEq τHat Bi ν₁ = 0) (htr₂ : transcendentalEq τHat Bi ν₂ = 0)
    (hne : ν₁ ≠ ν₂) :
    mcvInner τHat (leftEigenfn τHat Bi (star ν₁)) (rightEigenfn Bi ν₂) = 0 := by
  have hfac : mcvInner τHat (leftEigenfn τHat Bi (star ν₁)) (rightEigenfn Bi ν₂) =
      star (leftNormFactor τHat Bi (star ν₁)) *
        mcvInner τHat (unnormalizedLeftEigenfn Bi (star ν₁)) (rightEigenfn Bi ν₂) := by
    rw [mcvInner_def, mcvInner_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [leftEigenfn_fst, leftEigenfn_snd, unnormalizedLeftEigenfn_fst,
      unnormalizedLeftEigenfn_snd, star_mul']
    ring
  rw [hfac, mcvInner_unnormalizedLeftEigenfn_rightEigenfn_eq_zero hτ hBi h₁ h₂ htr₁ htr₂ hne,
    mul_zero]

/-! ### Trigonometric integrals, biorthonormality, special mode, and line 905/910 errata -/

/-- Exact integral of `Complex.cos (ν * x) ^ 2` over `[0, 1]` for nonzero `ν`. -/
theorem integral_cos_mul_sq {ν : ℂ} (hν : ν ≠ 0) :
    ∫ x in (0 : ℝ)..1, Complex.cos (ν * x) ^ 2 = (1 + Complex.sin (2 * ν) / (2 * ν)) / 2 := by
  let F : ℝ → ℂ := fun x ↦ (x : ℂ) / 2 + Complex.sin (2 * ν * x) / (4 * ν)
  have hF : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt F (Complex.cos (ν * x) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) / 2) (1 / 2) x :=
      ((hasDerivAt_id x).ofReal_comp).div_const 2
    have hsin : HasDerivAt (fun y : ℝ ↦ Complex.sin (2 * ν * y))
        (Complex.cos (2 * ν * x) * (2 * ν)) x :=
      (((hasDerivAt_id (x : ℂ)).const_mul (2 * ν)).congr_deriv (mul_one (2 * ν))).csin.comp_ofReal
    have h2 : HasDerivAt (fun y : ℝ ↦ Complex.sin (2 * ν * y) / (4 * ν))
        (Complex.cos (2 * ν * x) * (2 * ν) / (4 * ν)) x :=
      hsin.div_const (4 * ν)
    refine (h1.add h2).congr_deriv ?_
    have hcos2 : Complex.cos (2 * ν * x) = 2 * Complex.cos (ν * x) ^ 2 - 1 := by
      rw [show 2 * ν * (x : ℂ) = 2 * (ν * x) by ring, Complex.cos_two_mul']
      linear_combination -Complex.sin_sq_add_cos_sq (ν * x)
    rw [hcos2]
    field_simp; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.cos (ν * x) ^ 2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F, Complex.ofReal_one, Complex.ofReal_zero, zero_div, mul_zero,
    Complex.sin_zero, add_zero, sub_zero, mul_one]
  field_simp; ring

/-- Exact integral of `Complex.sin (ν * x) ^ 2` over `[0, 1]` for nonzero `ν`. -/
theorem integral_sin_mul_sq {ν : ℂ} (hν : ν ≠ 0) :
    ∫ x in (0 : ℝ)..1, Complex.sin (ν * x) ^ 2 = (1 - Complex.sin (2 * ν) / (2 * ν)) / 2 := by
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℂ)) volume 0 1 :=
    Continuous.intervalIntegrable continuous_const 0 1
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ Complex.cos (ν * x) ^ 2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hcongr : (fun x : ℝ ↦ Complex.sin (ν * x) ^ 2) =
      fun x : ℝ ↦ 1 - Complex.cos (ν * x) ^ 2 := by
    ext x; linear_combination Complex.sin_sq_add_cos_sq (ν * x)
  rw [hcongr, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const,
    sub_zero, one_smul, integral_cos_mul_sq hν]
  ring

/-- Exact inner product of unnormalized left (`star ν`) and right (`ν`) eigenfunctions. -/
theorem mcvInner_unnormalizedLeftEigenfn_rightEigenfn (τHat : ℝ) {Bi : ℝ} (hBi : Bi ≠ 0)
    {ν : ℂ} (hν : ν ≠ 0) :
    mcvInner τHat (unnormalizedLeftEigenfn Bi (star ν)) (rightEigenfn Bi ν) =
      -(1 / (2 * (Bi : ℂ) ^ 2)) * leftNormDenom τHat Bi ν := by
  have hBic : (Bi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hBi
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ Complex.cos (ν * x) ^ 2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ Complex.sin (ν * x) ^ 2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hrewrite : mcvInner τHat (unnormalizedLeftEigenfn Bi (star ν)) (rightEigenfn Bi ν) =
      -(Complex.tan ν ^ 2 / (Bi : ℂ) ^ 2) * (∫ x in (0 : ℝ)..1, Complex.cos (ν * x) ^ 2) +
        (τHat : ℂ) * (∫ x in (0 : ℝ)..1, Complex.sin (ν * x) ^ 2) := by
    rw [mcvInner_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [unnormalizedLeftEigenfn_fst, unnormalizedLeftEigenfn_snd, rightEigenfn_fst,
      rightEigenfn_snd, star_mul', star_div₀, star_neg, RCLike.star_def, Complex.conj_ofReal,
      ← Complex.tan_conj, ← Complex.cos_conj, ← Complex.sin_conj, map_mul, Complex.conj_conj]
    ring
  rw [hrewrite, integral_cos_mul_sq hν, integral_sin_mul_sq hν, leftNormDenom_def]
  field_simp; ring

/-- Biorthonormality `mcvInner τHat (leftEigenfn τHat Bi (star ν)) (rightEigenfn Bi ν) = 1`
under the uniform conjugation convention `νtilde = star ν`. -/
theorem mcvInner_leftEigenfn_rightEigenfn_eq_one {τHat Bi : ℝ} (hBi : Bi ≠ 0) {ν : ℂ}
    (hν : ν ≠ 0) (hden : leftNormDenom τHat Bi (star ν) ≠ 0) :
    mcvInner τHat (leftEigenfn τHat Bi (star ν)) (rightEigenfn Bi ν) = 1 := by
  have hBic : (Bi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hBi
  have hden' : leftNormDenom τHat Bi ν ≠ 0 := by
    rwa [leftNormDenom_star, star_ne_zero] at hden
  have hfac : mcvInner τHat (leftEigenfn τHat Bi (star ν)) (rightEigenfn Bi ν) =
      star (leftNormFactor τHat Bi (star ν)) *
        mcvInner τHat (unnormalizedLeftEigenfn Bi (star ν)) (rightEigenfn Bi ν) := by
    rw [mcvInner_def, mcvInner_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [leftEigenfn_fst, leftEigenfn_snd, unnormalizedLeftEigenfn_fst,
      unnormalizedLeftEigenfn_snd, star_mul']
    ring
  rw [hfac, ← leftNormFactor_star, star_star, leftNormFactor_def,
    mcvInner_unnormalizedLeftEigenfn_rightEigenfn τHat hBi hν]
  field_simp

/-- Kronecker-delta biorthonormality for any injective family of roots in `InRootHalfPlane`. -/
theorem mcvInner_leftEigenfn_rightEigenfn_kronecker {ι : Type*} [DecidableEq ι]
    {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi) {ν : ι → ℂ} (hinj : Function.Injective ν)
    (hhp : ∀ i, InRootHalfPlane (ν i))
    (htr : ∀ i, transcendentalEq τHat Bi (ν i) = 0)
    (hden : ∀ i, leftNormDenom τHat Bi (star (ν i)) ≠ 0) (m n : ι) :
    mcvInner τHat (leftEigenfn τHat Bi (star (ν m))) (rightEigenfn Bi (ν n)) =
      if m = n then 1 else 0 := by
  split_ifs with hmn
  · subst hmn
    exact mcvInner_leftEigenfn_rightEigenfn_eq_one hBi.ne' (hhp m).ne_zero (hden m)
  · exact mcvInner_leftEigenfn_rightEigenfn_eq_zero hτ hBi (hhp m) (hhp n) (htr m) (htr n)
      (fun h ↦ hmn (hinj h))

/-- Inner product of the left and right special affine modes at `μ = -1 / \hat{τ}`:
equals `-1 + 1 / (3 \hat{τ})`, explaining the degeneracy at `\hat{τ} = 1 / 3`. -/
theorem mcvInner_specialRightEigenfn {τHat : ℝ} (hτ : τHat ≠ 0) :
    mcvInner τHat (parityFlip (specialRightEigenfn τHat)) (specialRightEigenfn τHat) =
      -1 + 1 / (3 * (τHat : ℂ)) := by
  have hτc : (τHat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  let F : ℝ → ℂ := fun x ↦ -(x : ℂ) + (x : ℂ) ^ 3 / (3 * (τHat : ℂ))
  have hF : ∀ x ∈ [[(0 : ℝ), 1]],
      HasDerivAt F (-1 + (x : ℂ) ^ 2 / (τHat : ℂ)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y : ℂ)) (-1) x :=
      ((hasDerivAt_id x).ofReal_comp).neg
    have h2 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 3 / (3 * (τHat : ℂ)))
        ((3 * (x : ℂ) ^ 2 * 1) / (3 * (τHat : ℂ))) x :=
      (((hasDerivAt_id x).ofReal_comp).pow 3).div_const (3 * (τHat : ℂ))
    refine (h1.add h2).congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable (fun x : ℝ ↦ (-1 : ℂ) + (x : ℂ) ^ 2 / (τHat : ℂ)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hcongr : mcvInner τHat (parityFlip (specialRightEigenfn τHat))
      (specialRightEigenfn τHat) =
      ∫ x in (0 : ℝ)..1, ((-1 : ℂ) + (x : ℂ) ^ 2 / (τHat : ℂ)) := by
    rw [mcvInner_def]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [parityFlip_fst, parityFlip_snd, specialRightEigenfn_fst, specialRightEigenfn_snd,
      star_neg, star_one, star_div₀, RCLike.star_def, Complex.conj_ofReal]
    field_simp
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [F]

/-- Degeneracy witness at `\hat{τ} = 1 / 3` (`Bi = 3`): the special affine right and adjoint
modes are orthogonal to each other. -/
theorem mcvInner_specialRightEigenfn_one_third :
    mcvInner (1 / 3) (parityFlip (specialRightEigenfn (1 / 3)))
      (specialRightEigenfn (1 / 3)) = 0 := by
  rw [mcvInner_specialRightEigenfn (by norm_num)]
  norm_num

/-- Characterization of when `star ν` remains in `InRootHalfPlane` for `ν ∈ InRootHalfPlane`:
purely imaginary roots (`ν.re = 0`, `ν.im > 0`) violate `InRootHalfPlane` under conjugation,
refuting the claim in footnote line 905 that only `\mathrm{Im}\,\tilde{\nu}_m^* = 0` occurs. -/
theorem star_inRootHalfPlane_iff {ν : ℂ} (h : InRootHalfPlane ν) :
    InRootHalfPlane (star ν) ↔ 0 < ν.re ∨ ν.im = 0 := by
  rw [inRootHalfPlane_iff] at h
  rw [inRootHalfPlane_iff]
  simp only [RCLike.star_def, Complex.conj_re, Complex.conj_im]
  rcases h with hre | ⟨hre, him⟩
  · exact ⟨fun _ ↦ Or.inl hre, fun _ ↦ Or.inl hre⟩
  · constructor
    · rintro (hpos | ⟨_, himneg⟩) <;> linarith
    · rintro (hpos | him0) <;> linarith

/-- Explicit counterexample to footnote line 905: every purely imaginary root `i β` (`β > 0`) lies
in `InRootHalfPlane`, whereas its conjugate `-i β` does not. -/
theorem not_inRootHalfPlane_star_of_pure_imag {β : ℝ} (hβ : 0 < β) :
    InRootHalfPlane ((β : ℂ) * Complex.I) ∧ ¬ InRootHalfPlane (star ((β : ℂ) * Complex.I)) := by
  have hp : InRootHalfPlane ((β : ℂ) * Complex.I) := by
    rw [inRootHalfPlane_iff]; right; simp [hβ]
  refine ⟨hp, ?_⟩
  rw [star_inRootHalfPlane_iff hp]
  simp [hβ.ne']

private theorem leftNormDenom_neg (τHat Bi : ℝ) (ν : ℂ) :
    leftNormDenom τHat Bi (-ν) = leftNormDenom τHat Bi ν := by
  rw [leftNormDenom_def, leftNormDenom_def, Complex.tan_neg]
  simp [Complex.sin_neg, neg_div_neg_eq]

private theorem leftEigenfn_neg (τHat Bi : ℝ) (ν : ℂ) (x : ℝ) :
    leftEigenfn τHat Bi (-ν) x = (-1 : ℂ) • leftEigenfn τHat Bi ν x := by
  ext
  · simp only [leftEigenfn_fst, leftNormFactor_def, leftNormDenom_neg, Complex.tan_neg,
      Prod.smul_fst, smul_eq_mul, Complex.cos_neg, neg_mul]
    ring
  · simp only [leftEigenfn_snd, leftNormFactor_def, leftNormDenom_neg, Complex.sin_neg,
      Prod.smul_snd, smul_eq_mul, neg_mul]
    ring

/-- Explicit counterexample to the line 910 branch-selection rule `\tilde{\nu}_n = \nu_n` for real
eigenvalues: at `Bi = 10`, `\hat{τ} = (\sinh^2 1 + 10 \sinh 1 \cosh 1) / (100 \cosh^2 1) > 0`,
and `ν = i`, the eigenvalue `μ(i)` is real and all eigenpair hypotheses hold, yet choosing
`νtilde = ν` yields `mcvInner = -1 ≠ 1`, whereas uniform `νtilde = star ν` yields `+1`. -/
theorem line910_real_eigenvalue_branch_counterexample :
    let Bi : ℝ := 10
    let τHat : ℝ :=
      (Real.sinh 1 ^ 2 + 10 * Real.sinh 1 * Real.cosh 1) / (100 * Real.cosh 1 ^ 2)
    let ν : ℂ := Complex.I
    0 < Bi ∧ 0 < τHat ∧
    InRootHalfPlane ν ∧
    transcendentalEq τHat Bi ν = 0 ∧
    (eigenvalueOfRoot Bi ν).im = 0 ∧
    leftNormDenom τHat Bi ν ≠ 0 ∧
    IsRightEigenpair τHat Bi (eigenvalueOfRoot Bi ν) (rightEigenfn Bi ν) ∧
    IsAdjointEigenpair τHat Bi (eigenvalueOfRoot Bi ν) (leftEigenfn τHat Bi ν) ∧
    mcvInner τHat (leftEigenfn τHat Bi ν) (rightEigenfn Bi ν) = -1 ∧
    mcvInner τHat (leftEigenfn τHat Bi (star ν)) (rightEigenfn Bi ν) = 1 := by
  intro Bi τHat ν
  have hBi : 0 < Bi := by norm_num [Bi]
  have he_gt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_inv : (Real.exp 1)⁻¹ < (2.7 : ℝ)⁻¹ := (inv_lt_inv₀ he_pos (by norm_num)).mpr he_gt
  have hs_gt : (1.1 : ℝ) < Real.sinh 1 := by
    rw [Real.sinh_eq, Real.exp_neg]
    linarith
  have hs_pos : 0 < Real.sinh 1 := by linarith
  have hc_pos : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hτ : 0 < τHat := by dsimp [τHat]; positivity
  have hhp : InRootHalfPlane ν := by rw [inRootHalfPlane_iff]; right; simp [ν]
  have hsinI : Complex.sin Complex.I = Complex.sinh 1 * Complex.I := by
    simpa using Complex.sin_mul_I 1
  have hcosI : Complex.cos Complex.I = Complex.cosh 1 := by
    simpa using Complex.cos_mul_I 1
  have htanI : Complex.tan Complex.I = (Complex.sinh 1 / Complex.cosh 1) * Complex.I := by
    rw [Complex.tan_eq_sin_div_cos, hsinI, hcosI]
    ring
  have hch0 : Complex.cosh 1 ≠ 0 := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, ← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have htr : transcendentalEq τHat Bi ν = 0 := by
    dsimp [τHat, Bi, ν]
    rw [transcendentalEq_apply, hsinI, hcosI]
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  have him : (eigenvalueOfRoot Bi ν).im = 0 :=
    eigenvalueOfRoot_im_eq_zero_of_re_eq_zero Complex.I_re
  have hden : leftNormDenom τHat Bi ν ≠ 0 := by
    have hc_lt : Real.cosh 1 < Real.sinh 1 + 1 := by
      have hid := Real.cosh_sq_sub_sinh_sq 1
      have hsq : Real.cosh 1 ^ 2 < (Real.sinh 1 + 1) ^ 2 := by nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have hnum_pos :
        0 < 10 * Real.sinh 1 * Real.cosh 1 * (Real.sinh 1 * Real.cosh 1 - 1) -
          2 * Real.sinh 1 ^ 2 := by
      have hc_sq : Real.cosh 1 ^ 2 = Real.sinh 1 ^ 2 + 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq 1]
      have hsub : 10 * Real.sinh 1 * Real.cosh 1 ^ 2 - 10 * Real.cosh 1 - 2 * Real.sinh 1 >
          10 * Real.sinh 1 * (Real.sinh 1 ^ 2 + 1) - 10 * (Real.sinh 1 + 1) -
            2 * Real.sinh 1 := by
        nlinarith
      have hpoly : 10 * Real.sinh 1 * (Real.sinh 1 ^ 2 + 1) - 10 * (Real.sinh 1 + 1) -
          2 * Real.sinh 1 > 0 := by nlinarith [sq_nonneg (Real.sinh 1)]
      have hfac : 10 * Real.sinh 1 * Real.cosh 1 * (Real.sinh 1 * Real.cosh 1 - 1) -
          2 * Real.sinh 1 ^ 2 =
          Real.sinh 1 * (10 * Real.sinh 1 * Real.cosh 1 ^ 2 - 10 * Real.cosh 1 -
            2 * Real.sinh 1) := by ring
      rw [hfac]
      exact mul_pos hs_pos (by linarith)
    have hsin2I : Complex.sin (2 * Complex.I) =
        2 * Complex.sinh 1 * Complex.cosh 1 * Complex.I := by
      rw [Complex.sin_two_mul, hsinI, hcosI]
      ring
    have hval : leftNormDenom τHat Bi ν =
        (((10 * Real.sinh 1 * Real.cosh 1 * (Real.sinh 1 * Real.cosh 1 - 1) -
          2 * Real.sinh 1 ^ 2) / Real.cosh 1 ^ 2 : ℝ) : ℂ) := by
      dsimp [τHat, Bi, ν]
      rw [leftNormDenom_def, htanI, hsin2I]
      push_cast
      field_simp
      rw [Complex.I_sq]
      ring
    rw [hval, Complex.ofReal_ne_zero]
    exact (div_pos hnum_pos (sq_pos_of_pos hc_pos)).ne'
  have hden_star : leftNormDenom τHat Bi (star ν) ≠ 0 := by
    rwa [leftNormDenom_star, star_ne_zero]
  have hR := isRightEigenpair_rightEigenfn hτ hBi hhp.ne_zero htr
  have hA := isAdjointEigenpair_leftEigenfn hτ hBi hhp.ne_zero htr hden
  have h_one : mcvInner τHat (leftEigenfn τHat Bi (star ν)) (rightEigenfn Bi ν) = 1 :=
    mcvInner_leftEigenfn_rightEigenfn_eq_one hBi.ne' hhp.ne_zero hden_star
  have h_neg_one : mcvInner τHat (leftEigenfn τHat Bi ν) (rightEigenfn Bi ν) = -1 := by
    have hflip : leftEigenfn τHat Bi ν =
        fun x ↦ (-1 : ℂ) • leftEigenfn τHat Bi (star ν) x := by
      ext x
      · have h := congrArg Prod.fst (leftEigenfn_neg τHat Bi (star ν) x)
        have hst : -(star ν) = ν := by simp [ν]
        rwa [hst] at h
      · have h := congrArg Prod.snd (leftEigenfn_neg τHat Bi (star ν) x)
        have hst : -(star ν) = ν := by simp [ν]
        rwa [hst] at h
    have hmul : mcvInner τHat (leftEigenfn τHat Bi ν) (rightEigenfn Bi ν) =
        (-1 : ℂ) * mcvInner τHat (leftEigenfn τHat Bi (star ν)) (rightEigenfn Bi ν) := by
      rw [hflip, mcvInner_def, mcvInner_def, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, star_mul', star_neg, star_one]
      ring
    rw [hmul, h_one]; ring
  exact ⟨hBi, hτ, hhp, htr, him, hden, hR, hA, h_neg_one, h_one⟩

end Papers.arxiv_2608_13164

end
