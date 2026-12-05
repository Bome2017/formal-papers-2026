/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedetta Bertoli, Benjamin D. Goddard,
   Grigorios A. Pavliotis, "Critical coupling thresholds for tilted Kuramoto-Vicsek models with
   a confining potential", arXiv:2603.18185 (v1), https://arxiv.org/abs/2603.18185. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2603_18185.LinearisedOperator
public import Papers.arxiv_2603_18185.StationaryExpansion
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
public import TauCeti.Analysis.Sobolev.Circle.Rotation

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2603_18185.CircleHarmonics
import Papers.arxiv_2603_18185.ComplexMoments
import Papers.arxiv_2603_18185.HomogeneousBessel
import Papers.arxiv_2603_18185.StationaryBranch
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Linearised Operator Perturbation Theory Around `ρ_h`

Formalization of the full linearised Fokker–Planck operator `L_{h, γ}`, its unperturbed and
first-order operators `L_0` and `L_1`, symmetries, and explicit first- and second-order Kato
eigenvalue perturbation coefficients (`λ_1 = 0`, `a`, `b`, `φ_1`, `λ_2`, and `Re(λ_2)|_{α_0 = 0}`)
for Section 4.2 (`subsec:linearisation-h`, lines 627–752, including Remark `rem:general-kappa`) of
Bertoli, Goddard, and Pavliotis (`arXiv:2603.18185v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.18185».homogLinearisedOp`, `analyticAt_homogLinearisedOp`,
  `homogLinearisedOp_neg_h`, `conjSobolev`, `homogLinearisedOp_conjSobolev`: complex-analytic
  linearised operator `L_{h, γ} : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ`, mean-zero range,
  `π`-rotation conjugation symmetry, and complex-conjugation branch symmetry.
* `Papers.«arxiv-2603.18185».homogL0`, `homogL0Eigenvalue`, `homogLinearisedOp_zero_h`,
  `perturbQ1`, `homogL1`, `hasDerivAt_homogLinearisedOp_h`,
  `coeff_one_deriv2_homogLinearisedOp_single_one`: unperturbed operator `L_0` with Fourier
  spectrum `μ_n`, first-order perturbation operator `L_1`, first `h`-derivative of `L_{h, γ}` at
  `h = 0`, and vanishing of `((∂_h^2 L|_{h=0}) e_1).coeff 1`.
* `Papers.«arxiv-2603.18185».lambda0Perturb`, `lambda1Perturb`, `lambda1Perturb_eq_zero`,
  `perturbCoeffA`, `phi1Perturb`, `perturbCoeffB`, `lambda2Perturb`, `lambda2Perturb_eq_ab`,
  `re_lambda2Perturb_of_alpha_zero`: explicit Kato expansion coefficients and negativity of
  `Re(λ_2)` at the critical threshold `α_0 = 0`.

## Source correspondence

* `main_draft.tex` (lines 627–752), `arXiv:2603.18185v1`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter TauCeti
open scoped Topology

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosLinPert : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Part 1: Full linearised operator `L_{h, γ}`, analyticity, and symmetries -/

/-- Full complexified linearised Fokker–Planck operator
`L_{h, γ} : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ` around the stationary branch `ρ_{h, γ}`
with spatial kernel normalisation constant `κ`. -/
def homogLinearisedOp (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) (p : ℂ × ℂ) :
    CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  -derivMulC1Op (branchDriftCℂ F hF hΓ κ γ₀ p) (branchDriftDerivCℂ F hF hΓ κ γ₀ p) +
    (p.2 * (κ : ℂ)) •
      (derivMulC1Op (branchDensityCℂ F hF hΓ κ γ₀ p)
        (branchDensityDerivCℂ F hF hΓ κ γ₀ p)).comp (homogAlignOp 2 2) +
    (Γ : ℂ) • deriv2Circle20

theorem homogLinearisedOp_def (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ)
    (p : ℂ × ℂ) :
    homogLinearisedOp F hF hΓ κ γ₀ p =
      -derivMulC1Op (branchDriftCℂ F hF hΓ κ γ₀ p) (branchDriftDerivCℂ F hF hΓ κ γ₀ p) +
        (p.2 * (κ : ℂ)) •
          (derivMulC1Op (branchDensityCℂ F hF hΓ κ γ₀ p)
            (branchDensityDerivCℂ F hF hΓ κ γ₀ p)).comp (homogAlignOp 2 2) +
        (Γ : ℂ) • deriv2Circle20 := by
  rfl

theorem homogLinearisedOp_apply (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ)
    (p : ℂ × ℂ) (η : CircleSobolev 2 ℂ) :
    homogLinearisedOp F hF hΓ κ γ₀ p η =
      -derivMulC1Op (branchDriftCℂ F hF hΓ κ γ₀ p) (branchDriftDerivCℂ F hF hΓ κ γ₀ p) η +
        (p.2 * (κ : ℂ)) •
          derivMulC1Op (branchDensityCℂ F hF hΓ κ γ₀ p)
            (branchDensityDerivCℂ F hF hΓ κ γ₀ p) (homogAlignOp 2 2 η) +
        (Γ : ℂ) • deriv2Circle20 η := by
  rfl

@[simp]
theorem coeff_zero_homogLinearisedOp (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ)
    (p : ℂ × ℂ) (η : CircleSobolev 2 ℂ) :
    (homogLinearisedOp F hF hΓ κ γ₀ p η).coeff 0 = 0 := by
  rw [homogLinearisedOp_apply]
  simp only [CircleSobolev.coeff_add, CircleSobolev.coeff_neg, CircleSobolev.coeff_smul,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    coeff_derivMulC1Op_of_hasDerivAt (hasDerivAt_branchDriftCℂ_theta F hF hΓ κ γ₀ p),
    coeff_derivMulC1Op_of_hasDerivAt (hasDerivAt_branchDensityCℂ_theta F hF hΓ κ γ₀ p),
    coeff_deriv2Circle20, Int.cast_zero, mul_zero, zero_mul, neg_zero, add_zero]
  ring

private def derivMulC1OpCLM :
    (C(AddCircle (2 * π), ℂ) × C(AddCircle (2 * π), ℂ)) →L[ℂ]
      (CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ) :=
  (((ContinuousLinearMap.compL ℂ (CircleSobolev 2 ℂ) (CircleSobolev 1 ℂ)
      (CircleSobolev 0 ℂ)).flip
    (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2))).comp mulContToH0).comp
      (ContinuousLinearMap.snd ℂ _ _) +
  (((ContinuousLinearMap.compL ℂ (CircleSobolev 2 ℂ) (CircleSobolev 1 ℂ)
      (CircleSobolev 0 ℂ)).flip
    (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2))).comp mulContToH0).comp
      (ContinuousLinearMap.fst ℂ _ _)

private theorem derivMulC1OpCLM_apply (q : C(AddCircle (2 * π), ℂ) × C(AddCircle (2 * π), ℂ)) :
    derivMulC1OpCLM q = derivMulC1Op q.1 q.2 := by
  rw [derivMulC1Op_def]
  rfl

/-- Joint complex analyticity of `L_{h, γ}` at `(0, γ₀)`. -/
theorem analyticAt_homogLinearisedOp {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    AnalyticAt ℂ (homogLinearisedOp F hF hΓ κ γ₀) (0, (γ₀ : ℂ)) := by
  let p₀ : ℂ × ℂ := (0, (γ₀ : ℂ))
  have hdrift : AnalyticAt ℂ
      (fun p : ℂ × ℂ ↦
        derivMulC1Op (branchDriftCℂ F hF hΓ κ γ₀ p) (branchDriftDerivCℂ F hF hΓ κ γ₀ p)) p₀ := by
    have hcomp : AnalyticAt ℂ
        (fun p : ℂ × ℂ ↦
          derivMulC1OpCLM (branchDriftCℂ F hF hΓ κ γ₀ p, branchDriftDerivCℂ F hF hΓ κ γ₀ p)) p₀ :=
      (derivMulC1OpCLM.analyticAt _).comp_of_eq
        ((analyticAt_branchDriftCℂ hF hΓ κ γ₀).prod
          (analyticAt_branchDriftDerivCℂ hF hΓ κ γ₀)) rfl
    exact hcomp.congr (Eventually.of_forall fun p ↦ derivMulC1OpCLM_apply _)
  have hdens : AnalyticAt ℂ
      (fun p : ℂ × ℂ ↦
        (derivMulC1Op (branchDensityCℂ F hF hΓ κ γ₀ p)
          (branchDensityDerivCℂ F hF hΓ κ γ₀ p)).comp (homogAlignOp 2 2)) p₀ := by
    let postAlign : (CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ) →L[ℂ]
        (CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ) :=
      (ContinuousLinearMap.compL ℂ (CircleSobolev 2 ℂ) (CircleSobolev 2 ℂ)
        (CircleSobolev 0 ℂ)).flip (homogAlignOp 2 2)
    have h1 : AnalyticAt ℂ
        (fun p : ℂ × ℂ ↦
          derivMulC1OpCLM
            (branchDensityCℂ F hF hΓ κ γ₀ p, branchDensityDerivCℂ F hF hΓ κ γ₀ p)) p₀ :=
      (derivMulC1OpCLM.analyticAt _).comp_of_eq
        ((analyticAt_branchDensityCℂ hF hΓ κ γ₀).prod
          (analyticAt_branchDensityDerivCℂ hF hΓ κ γ₀)) rfl
    exact ((postAlign.analyticAt _).comp h1).congr
      (Eventually.of_forall fun p ↦ congrArg postAlign (derivMulC1OpCLM_apply _))
  have hp2 : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ p.2 * (κ : ℂ)) p₀ :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p₀).mul (analyticAt_const (v := (κ : ℂ)))
  refine ((hdrift.neg.add (hp2.smul hdens)).add
    (analyticAt_const (v := (Γ : ℂ) • deriv2Circle20))).congr (Eventually.of_forall fun p ↦ ?_)
  rw [homogLinearisedOp_def]
  rfl

/-- Fourier matrix elements `(L_{h, γ} (c e_m)).coeff n` on single Fourier modes. -/
theorem coeff_homogLinearisedOp_single (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ)
    (p : ℂ × ℂ) (m : ℤ) (c : ℂ) (n : ℤ) :
    (homogLinearisedOp F hF hΓ κ γ₀ p (CircleSobolev.single m c)).coeff n =
      (-(Complex.I * (n : ℂ)) *
          fourierCoeff (branchDriftCℂ F hF hΓ κ γ₀ p) (n - m) +
        (p.2 * (κ : ℂ)) * (Complex.I * (n : ℂ)) *
          fourierCoeff (branchDensityCℂ F hF hΓ κ γ₀ p) (n - m) *
          (if m = 1 then -Complex.I * π else if m = -1 then Complex.I * π else 0) +
        (Γ : ℂ) * (if n = m then -((n : ℂ) ^ 2) else 0)) * c := by
  rw [homogLinearisedOp_apply]
  simp only [CircleSobolev.coeff_add, CircleSobolev.coeff_neg, CircleSobolev.coeff_smul,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    coeff_derivMulC1Op_single (hasDerivAt_branchDriftCℂ_theta F hF hΓ κ γ₀ p),
    coeff_deriv2Circle20, CircleSobolev.coeff_single, Pi.single_apply, homogAlignOp_single]
  rcases eq_or_ne m 1 with rfl | hm1
  · simp only [↓reduceIte, map_smul, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
      coeff_derivMulC1Op_single (hasDerivAt_branchDensityCℂ_theta F hF hΓ κ γ₀ p)]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp; ring
    · simp [hn1]; ring
  · rcases eq_or_ne m (-1) with rfl | hmn1
    · simp only [hm1, ↓reduceIte, map_smul, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
        coeff_derivMulC1Op_single (hasDerivAt_branchDensityCℂ_theta F hF hΓ κ γ₀ p)]
      rcases eq_or_ne n (-1) with rfl | hnn1
      · simp; ring
      · simp [hnn1]; ring
    · simp only [hm1, hmn1, ↓reduceIte, map_zero, CircleSobolev.coeff_zero, Pi.zero_apply]
      rcases eq_or_ne n m with rfl | hnm
      · simp; ring
      · simp [hnm]

private theorem fourier_pi_sq_eq_one (m : ℤ) :
    fourier (T := 2 * π) m (π : AddCircle (2 * π)) *
      fourier (T := 2 * π) m (π : AddCircle (2 * π)) = 1 := by
  rw [fourier_coe_apply, ← Complex.exp_add]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp : 2 * (π : ℂ) * Complex.I * (m : ℂ) * (π : ℂ) / ((2 * π : ℝ) : ℂ) +
      2 * (π : ℂ) * Complex.I * (m : ℂ) * (π : ℂ) / ((2 * π : ℝ) : ℂ) =
      (m : ℂ) * (2 * (π : ℂ) * Complex.I) := by
    push_cast; field_simp [hpi]; ring
  rw [hexp]
  exact Complex.exp_int_mul_two_pi_mul_I m

private theorem fourier_neg_pi_eq (m : ℤ) :
    fourier (T := 2 * π) (-m) (π : AddCircle (2 * π)) =
      fourier (T := 2 * π) m (π : AddCircle (2 * π)) := by
  have h1 : fourier (T := 2 * π) m (π : AddCircle (2 * π)) *
      fourier (T := 2 * π) (-m) (π : AddCircle (2 * π)) = 1 := by
    rw [← fourier_add, add_neg_cancel, fourier_zero]
  calc
    fourier (T := 2 * π) (-m) (π : AddCircle (2 * π)) =
        (fourier (T := 2 * π) m (π : AddCircle (2 * π)) *
          fourier (T := 2 * π) m (π : AddCircle (2 * π))) *
          fourier (T := 2 * π) (-m) (π : AddCircle (2 * π)) := by
      rw [fourier_pi_sq_eq_one, one_mul]
    _ = fourier (T := 2 * π) m (π : AddCircle (2 * π)) *
        (fourier (T := 2 * π) m (π : AddCircle (2 * π)) *
          fourier (T := 2 * π) (-m) (π : AddCircle (2 * π))) := by
      ring
    _ = fourier (T := 2 * π) m (π : AddCircle (2 * π)) := by
      rw [h1, mul_one]

private theorem fourier_pi_mul_fourier_pi (m n : ℤ) :
    fourier (T := 2 * π) n (π : AddCircle (2 * π)) *
      fourier (T := 2 * π) m (π : AddCircle (2 * π)) =
      fourier (T := 2 * π) (n - m) (π : AddCircle (2 * π)) := by
  rw [← fourier_neg_pi_eq m, ← fourier_add, sub_eq_add_neg]

private theorem fourierCoeff_shift_pi {f g : C(AddCircle (2 * π), ℂ)}
    (hfg : ∀ θ : AddCircle (2 * π), g θ = f (θ + (π : AddCircle (2 * π)))) (k : ℤ) :
    fourierCoeff g k = fourier (T := 2 * π) k (π : AddCircle (2 * π)) * fourierCoeff f k := by
  have hpi2 : (π : AddCircle (2 * π)) + (π : AddCircle (2 * π)) = 0 := by
    rw [← QuotientAddGroup.mk_add, show π + π = 2 * π by ring, AddCircle.coe_period]
  have hcongr : (fun θ : AddCircle (2 * π) ↦ fourier (T := 2 * π) (-k) θ • g θ) =
      fun θ ↦
        (fun φ : AddCircle (2 * π) ↦
          fourier (T := 2 * π) (-k) (φ + (π : AddCircle (2 * π))) • f φ)
          (θ + (π : AddCircle (2 * π))) := by
    ext θ
    dsimp only
    rw [hfg θ, add_assoc, hpi2, add_zero]
  change ∫ θ : AddCircle (2 * π), fourier (T := 2 * π) (-k) θ • g θ ∂AddCircle.haarAddCircle = _
  rw [hcongr,
    MeasureTheory.integral_add_right_eq_self
      (fun φ : AddCircle (2 * π) ↦
        fourier (T := 2 * π) (-k) (φ + (π : AddCircle (2 * π))) • f φ)
      (π : AddCircle (2 * π))]
  have hchar : ∀ φ : AddCircle (2 * π),
      fourier (T := 2 * π) (-k) (φ + (π : AddCircle (2 * π))) • f φ =
        fourier (T := 2 * π) k (π : AddCircle (2 * π)) *
          (fourier (T := 2 * π) (-k) φ • f φ) := fun φ ↦ by
    have hadd : fourier (T := 2 * π) (-k) (φ + (π : AddCircle (2 * π))) =
        fourier (T := 2 * π) (-k) φ * fourier (T := 2 * π) (-k) (π : AddCircle (2 * π)) := by
      induction φ using QuotientAddGroup.induction_on with | H x =>
      rw [← QuotientAddGroup.mk_add, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hadd, fourier_neg_pi_eq k]
    simp only [smul_eq_mul]
    ring
  simp_rw [hchar]
  rw [integral_const_mul]
  rfl

private theorem branchDriftCℂ_neg_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)), ∀ θ : AddCircle (2 * π),
      branchDriftCℂ F hF hΓ κ γ₀ (-p.1, p.2) θ =
        branchDriftCℂ F hF hΓ κ γ₀ p (θ + (π : AddCircle (2 * π))) := by
  filter_upwards [branchMomentsℂ_neg_h hF hΓ κ γ₀] with p hneg θ
  rw [branchDriftCℂ_def, branchDriftCℂ_def, hneg]
  simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, ContinuousMap.smul_apply,
    smul_eq_mul, Prod.fst_neg, Prod.snd_neg, circleSinℂ_apply, circleCosℂ_apply,
    circleSin_add_pi, circleCos_add_pi, zpow_one, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_one]
  ring

/-- `π`-rotation conjugation symmetry `L_{-h, γ} = R_π ∘ L_{h, γ} ∘ R_π` near `(0, γ₀)`. -/
theorem homogLinearisedOp_neg_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)),
      homogLinearisedOp F hF hΓ κ γ₀ (-p.1, p.2) =
        (CircleSobolev.rotate
          (π : AddCircle (2 * π))).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((homogLinearisedOp F hF hΓ κ γ₀ p).comp
            (CircleSobolev.rotate
              (π : AddCircle (2 * π))).toContinuousLinearEquiv.toContinuousLinearMap) := by
  filter_upwards [branchDensityCℂ_neg_h hF hΓ κ γ₀, branchDriftCℂ_neg_h hF hΓ κ γ₀] with p hρ hb
  refine CircleSobolev.continuousLinearMap_ext_single fun m c ↦
    CircleSobolev.coeff_injective (funext fun n ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, CircleSobolev.rotate_single,
    CircleSobolev.coeff_rotate, smul_eq_mul]
  rw [coeff_homogLinearisedOp_single, coeff_homogLinearisedOp_single,
    fourierCoeff_shift_pi hb (n - m), fourierCoeff_shift_pi hρ (n - m), ← fourier_pi_mul_fourier_pi]
  rcases eq_or_ne n m with rfl | hnm
  · simp only [↓reduceIte]
    linear_combination ((Γ : ℂ) * ((n : ℂ) ^ 2) * c) * (fourier_pi_sq_eq_one n)
  · simp only [hnm, ↓reduceIte]
    ring

/-- Pointwise complex conjugation `(conjSobolev s φ).coeff n = star (φ.coeff (-n))` on
`CircleSobolev s ℂ` (corresponding to `φ(θ) ↦ star (φ(θ))`). -/
def conjSobolev (s : ℝ) : CircleSobolev s ℂ ≃ₗᵢ⋆[ℂ] CircleSobolev s ℂ :=
  let toFun : CircleSobolev s ℂ → CircleSobolev s ℂ := fun φ ↦
    CircleSobolev.ofℓ2 (s := s)
      ⟨fun n ↦ CircleSobolev.weight s n • star ((CircleSobolev.reflect φ).coeff n),
        CircleSobolev.memℓp_of_forall_le (a := CircleSobolev.reflect φ) (C := 1) fun n ↦ by
          rw [norm_star, one_mul]⟩
  have hcoeff : ∀ (φ : CircleSobolev s ℂ) (n : ℤ),
      (toFun φ).coeff n = star (φ.coeff (-n)) := fun φ n ↦ by
    dsimp only [toFun]
    rw [CircleSobolev.coeff_ofℓ2]
    change (CircleSobolev.weight (-s) n : ℂ) *
        ((CircleSobolev.weight s n : ℂ) * star ((CircleSobolev.reflect φ).coeff n)) = _
    rw [CircleSobolev.coeff_reflect, ← mul_assoc, ← Complex.ofReal_mul,
      mul_comm (CircleSobolev.weight (-s) n) (CircleSobolev.weight s n),
      CircleSobolev.weight_mul_weight_neg, Complex.ofReal_one, one_mul]
  have hinv : ∀ φ : CircleSobolev s ℂ, toFun (toFun φ) = φ := fun φ ↦
    CircleSobolev.coeff_injective (funext fun n ↦ by
      rw [hcoeff, hcoeff, neg_neg, star_star])
  have hnorm_le : ∀ φ : CircleSobolev s ℂ, ‖toFun φ‖ ≤ ‖φ‖ := fun φ ↦ by
    have hle := CircleSobolev.norm_le_of_forall_le (a := CircleSobolev.reflect φ)
      (b := toFun φ) (C := 1) fun n ↦ by
      rw [hcoeff, CircleSobolev.coeff_reflect, norm_star, one_mul]
    rwa [one_mul, LinearIsometryEquiv.norm_map] at hle
  { toFun := toFun
    invFun := toFun
    left_inv := hinv
    right_inv := hinv
    map_add' := fun φ ψ ↦ CircleSobolev.coeff_injective (funext fun n ↦ by
      simp [hcoeff])
    map_smul' := fun c φ ↦ CircleSobolev.coeff_injective (funext fun n ↦ by
      simp [hcoeff, RCLike.star_def])
    norm_map' := fun φ ↦ by
      change ‖toFun φ‖ = ‖φ‖
      exact le_antisymm (hnorm_le φ) (by simpa only [hinv φ] using hnorm_le (toFun φ)) }

@[simp]
theorem coeff_conjSobolev (s : ℝ) (φ : CircleSobolev s ℂ) (n : ℤ) :
    (conjSobolev s φ).coeff n = star (φ.coeff (-n)) := by
  change (CircleSobolev.ofℓ2 (s := s) _).coeff n = _
  rw [CircleSobolev.coeff_ofℓ2]
  change (CircleSobolev.weight (-s) n : ℂ) *
      ((CircleSobolev.weight s n : ℂ) * star ((CircleSobolev.reflect φ).coeff n)) = _
  rw [CircleSobolev.coeff_reflect, ← mul_assoc, ← Complex.ofReal_mul,
    mul_comm (CircleSobolev.weight (-s) n) (CircleSobolev.weight s n),
    CircleSobolev.weight_mul_weight_neg, Complex.ofReal_one, one_mul]

@[simp]
theorem conjSobolev_single (s : ℝ) (n : ℤ) (c : ℂ) :
    conjSobolev s (CircleSobolev.single n c) = CircleSobolev.single (-n) (star c) := by
  refine CircleSobolev.coeff_injective (funext fun m ↦ ?_)
  rw [coeff_conjSobolev, CircleSobolev.coeff_single, CircleSobolev.coeff_single,
    Pi.single_apply, Pi.single_apply]
  rcases eq_or_ne m (-n) with rfl | hmn
  · simp
  · have hne : -m ≠ n := fun h ↦ hmn (by omega)
    simp [hmn, hne]

@[simp]
theorem inclusion_conjSobolev {s t : ℝ} (h : t ≤ s) (φ : CircleSobolev s ℂ) :
    CircleSobolev.inclusion h (conjSobolev s φ) = conjSobolev t (CircleSobolev.inclusion h φ) := by
  refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
  simp [CircleSobolev.coeff_inclusion]

private theorem fourierCoeff_star_eq {f g : C(AddCircle (2 * π), ℂ)}
    (hfg : ∀ θ : AddCircle (2 * π), g θ = star (f θ)) (k : ℤ) :
    fourierCoeff g (-k) = star (fourierCoeff f k) := by
  rw [fourierCoeff_eq_intervalIntegral g (-k) 0, fourierCoeff_eq_intervalIntegral f k 0]
  simp only [zero_add, neg_neg, smul_eq_mul, Complex.real_smul, one_div, RCLike.star_def,
    map_mul, Complex.conj_ofReal, ← intervalIntegral.intervalIntegral_conj]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hgt := hfg (x : AddCircle (2 * π))
  rw [RCLike.star_def] at hgt
  rw [hgt, fourier_neg, Complex.conj_conj]

private theorem branchDriftCℂ_star {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)), ∀ θ : AddCircle (2 * π),
      branchDriftCℂ F hF hΓ κ γ₀ (star p) θ =
        star (branchDriftCℂ F hF hΓ κ γ₀ p θ) := by
  filter_upwards [branchMomentsℂ_star hF hΓ κ γ₀] with p hst θ
  rw [branchDriftCℂ_def, branchDriftCℂ_def, hst]
  simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, ContinuousMap.smul_apply,
    smul_eq_mul, Prod.fst_star, Prod.snd_star, circleSinℂ_apply, circleCosℂ_apply,
    RCLike.star_def, map_sub, map_mul, Complex.conj_ofReal]

/-- Complex-conjugation symmetry `L_{star p} (conjSobolev 2 η) = conjSobolev 0 (L_p η)` near
`(0, γ₀)`, mapping the `n = +1` branch to the `n = -1` conjugate branch. -/
theorem homogLinearisedOp_conjSobolev {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)), ∀ η : CircleSobolev 2 ℂ,
      homogLinearisedOp F hF hΓ κ γ₀ (star p) (conjSobolev 2 η) =
        conjSobolev 0 (homogLinearisedOp F hF hΓ κ γ₀ p η) := by
  filter_upwards [branchDensityCℂ_star hF hΓ κ γ₀, branchDriftCℂ_star hF hΓ κ γ₀] with p hρ hb η
  let lhs : CircleSobolev 2 ℂ → CircleSobolev 0 ℂ :=
    fun u ↦ homogLinearisedOp F hF hΓ κ γ₀ (star p) (conjSobolev 2 u)
  let rhs : CircleSobolev 2 ℂ → CircleSobolev 0 ℂ :=
    fun u ↦ conjSobolev 0 (homogLinearisedOp F hF hΓ κ γ₀ p u)
  have hlhs_cont : Continuous lhs :=
    (homogLinearisedOp F hF hΓ κ γ₀ (star p)).continuous.comp (conjSobolev 2).continuous
  have hrhs_cont : Continuous rhs :=
    (conjSobolev 0).continuous.comp (homogLinearisedOp F hF hΓ κ γ₀ p).continuous
  have hsingle : ∀ (m : ℤ) (c : ℂ),
      lhs (CircleSobolev.single m c) = rhs (CircleSobolev.single m c) := fun m c ↦ by
    refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
    dsimp only [lhs, rhs]
    rw [conjSobolev_single, coeff_conjSobolev, coeff_homogLinearisedOp_single,
      coeff_homogLinearisedOp_single]
    have hsub : n - -m = -(-n - m) := by omega
    rw [hsub, fourierCoeff_star_eq hb (-n - m), fourierCoeff_star_eq hρ (-n - m)]
    simp only [Prod.snd_star, RCLike.star_def, map_mul, map_add, map_neg, Complex.conj_I,
      Complex.conj_ofReal, map_intCast]
    rcases eq_or_ne m 1 with rfl | hm1
    · rcases eq_or_ne n (-1) with rfl | hnn1
      · simp
      · have hne : -n ≠ (1 : ℤ) := fun h ↦ hnn1 (by omega)
        simp [hnn1, hne]
    · rcases eq_or_ne m (-1) with rfl | hmn1
      · rcases eq_or_ne n 1 with rfl | hn1
        · simp
        · have hne : -n ≠ (-1 : ℤ) := fun h ↦ hn1 (by omega)
          simp [hn1, hne]
      · have hne1 : -m ≠ (1 : ℤ) := fun h ↦ hmn1 (by omega)
        have hne2 : -m ≠ (-1 : ℤ) := fun h ↦ hm1 (by omega)
        rcases eq_or_ne n (-m) with rfl | hnm
        · simp [hm1, hmn1, hne1, hne2]
        · have hne3 : -n ≠ m := fun h ↦ hnm (by omega)
          simp [hm1, hmn1, hne1, hne2, hnm, hne3]
  have hsum_η := CircleSobolev.hasSum_single η
  let lhsAdd : CircleSobolev 2 ℂ →+ CircleSobolev 0 ℂ :=
    { toFun := lhs
      map_zero' := by dsimp only [lhs]; rw [map_zero, map_zero]
      map_add' := fun u v ↦ by dsimp only [lhs]; rw [map_add, map_add] }
  let rhsAdd : CircleSobolev 2 ℂ →+ CircleSobolev 0 ℂ :=
    { toFun := rhs
      map_zero' := by dsimp only [rhs]; rw [map_zero, map_zero]
      map_add' := fun u v ↦ by dsimp only [rhs]; rw [map_add, map_add] }
  have h1 : HasSum (fun m ↦ lhs (CircleSobolev.single m (η.coeff m))) (lhs η) :=
    hsum_η.map lhsAdd hlhs_cont
  have h2 : HasSum (fun m ↦ rhs (CircleSobolev.single m (η.coeff m))) (rhs η) :=
    hsum_η.map rhsAdd hrhs_cont
  simp_rw [hsingle] at h1
  exact h1.unique h2

/-- For real `(h, γ)` near `(0, γ₀)`, complex conjugation maps any eigenpair `(μ, φ)` of
`L_{h, γ}` to the conjugate eigenpair `(star μ, conjSobolev 2 φ)`. -/
theorem homogLinearisedOp_ofReal_conjSobolev_eigenpair {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (0, γ₀), ∀ (μ : ℂ) (φ : CircleSobolev 2 ℂ),
      homogLinearisedOp F hF hΓ κ γ₀ ((q.1 : ℂ), (q.2 : ℂ)) φ =
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ →
      homogLinearisedOp F hF hΓ κ γ₀ ((q.1 : ℂ), (q.2 : ℂ)) (conjSobolev 2 φ) =
        star μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (conjSobolev 2 φ) := by
  have hmap : Tendsto (fun q : ℝ × ℝ ↦ ((q.1 : ℂ), (q.2 : ℂ))) (𝓝 (0, γ₀))
      (𝓝 (0, (γ₀ : ℂ))) := by
    have hc : Continuous (fun q : ℝ × ℝ ↦ ((q.1 : ℂ), (q.2 : ℂ))) :=
      (Complex.continuous_ofReal.comp continuous_fst).prodMk
        (Complex.continuous_ofReal.comp continuous_snd)
    have hpt : (((0 : ℝ) : ℂ), (γ₀ : ℂ)) = (0, (γ₀ : ℂ)) := by simp
    exact hpt ▸ hc.continuousAt.tendsto
  filter_upwards [hmap.eventually (homogLinearisedOp_conjSobolev hF hΓ κ γ₀)] with q hconj μ φ heig
  have hst : (star ((q.1 : ℂ), (q.2 : ℂ)) : ℂ × ℂ) = ((q.1 : ℂ), (q.2 : ℂ)) := by
    ext <;> simp [RCLike.star_def]
  have hc := hconj φ
  rw [hst, heig, map_smulₛₗ, ← RCLike.star_def, ← inclusion_conjSobolev] at hc
  exact hc

/-! ### Part 2: Unperturbed operator `L_0` and first-order operator `L_1` -/

/-- Unperturbed linearised operator `L_0 : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ` around the
uniform stationary state `ρ_0 = (2π)⁻¹` with spatial kernel constant `κ`. -/
def homogL0 (F Γ κ : ℝ) (γ : ℂ) : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  -(F : ℂ) • (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 2)) +
    (Γ : ℂ) • deriv2Circle20 +
    (γ * (κ : ℂ) * (2 * π : ℂ)⁻¹) •
      (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 2)).comp (homogAlignOp 2 2)

theorem homogL0_def (F Γ κ : ℝ) (γ : ℂ) :
    homogL0 F Γ κ γ =
      -(F : ℂ) • (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 2)) +
        (Γ : ℂ) • deriv2Circle20 +
        (γ * (κ : ℂ) * (2 * π : ℂ)⁻¹) •
          (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 2)).comp
            (homogAlignOp 2 2) := by
  rfl

theorem homogL0_apply (F Γ κ : ℝ) (γ : ℂ) (η : CircleSobolev 2 ℂ) :
    homogL0 F Γ κ γ η =
      -(F : ℂ) • CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 2) η +
        (Γ : ℂ) • deriv2Circle20 η +
        (γ * (κ : ℂ) * (2 * π : ℂ)⁻¹) •
          CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 2)
            (homogAlignOp 2 2 η) := by
  rfl

/-- Fourier eigenvalue `μ_n` of the unperturbed operator `L_0` on mode `e^{i n θ}`. -/
def homogL0Eigenvalue (F Γ κ : ℝ) (γ : ℂ) (n : ℤ) : ℂ :=
  if n = 0 then 0
  else if n = 1 then (γ * (κ : ℂ) / 2 - Γ) - Complex.I * F
  else if n = -1 then (γ * (κ : ℂ) / 2 - Γ) + Complex.I * F
  else -((n : ℂ) ^ 2) * Γ - Complex.I * (n : ℂ) * F

theorem homogL0Eigenvalue_def (F Γ κ : ℝ) (γ : ℂ) (n : ℤ) :
    homogL0Eigenvalue F Γ κ γ n =
      if n = 0 then 0
      else if n = 1 then (γ * (κ : ℂ) / 2 - Γ) - Complex.I * F
      else if n = -1 then (γ * (κ : ℂ) / 2 - Γ) + Complex.I * F
      else -((n : ℂ) ^ 2) * Γ - Complex.I * (n : ℂ) * F := by
  rfl

@[simp]
theorem homogL0Eigenvalue_zero (F Γ κ : ℝ) (γ : ℂ) :
    homogL0Eigenvalue F Γ κ γ 0 = 0 := by
  simp [homogL0Eigenvalue]

@[simp]
theorem homogL0Eigenvalue_one (F Γ κ : ℝ) (γ : ℂ) :
    homogL0Eigenvalue F Γ κ γ 1 = (γ * (κ : ℂ) / 2 - Γ) - Complex.I * F := by
  simp [homogL0Eigenvalue]

@[simp]
theorem homogL0Eigenvalue_neg_one (F Γ κ : ℝ) (γ : ℂ) :
    homogL0Eigenvalue F Γ κ γ (-1) = (γ * (κ : ℂ) / 2 - Γ) + Complex.I * F := by
  simp [homogL0Eigenvalue]

@[simp]
theorem homogL0Eigenvalue_two (F Γ κ : ℝ) (γ : ℂ) :
    homogL0Eigenvalue F Γ κ γ 2 = -4 * (Γ : ℂ) - 2 * Complex.I * F := by
  simp [homogL0Eigenvalue_def]; ring

/-- Explicit Fourier eigenvalue formula `μ_n = -n² Γ - i n F` on higher modes `|n| ≥ 2`. -/
theorem homogL0Eigenvalue_of_ne (F Γ κ : ℝ) (γ : ℂ) {n : ℤ}
    (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnn1 : n ≠ -1) :
    homogL0Eigenvalue F Γ κ γ n = -((n : ℂ) ^ 2) * Γ - Complex.I * (n : ℂ) * F := by
  simp [homogL0Eigenvalue, hn0, hn1, hnn1]

/-- Real part `-n² Γ` of the unperturbed Fourier eigenvalue `μ_n` on higher modes `|n| ≥ 2`. -/
theorem re_homogL0Eigenvalue_of_ne (F Γ κ : ℝ) (γ : ℂ) {n : ℤ}
    (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnn1 : n ≠ -1) :
    (homogL0Eigenvalue F Γ κ γ n).re = -((n : ℝ) ^ 2) * Γ := by
  rw [homogL0Eigenvalue_of_ne F Γ κ γ hn0 hn1 hnn1]
  have hcast : -((n : ℂ) ^ 2) * (Γ : ℂ) - Complex.I * (n : ℂ) * (F : ℂ) =
      ((-((n : ℝ) ^ 2) * Γ : ℝ) : ℂ) + Complex.I * ((-(n : ℝ) * F : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im]
  ring

@[simp]
theorem coeff_homogL0 (F Γ κ : ℝ) (γ : ℂ) (η : CircleSobolev 2 ℂ) (n : ℤ) :
    (homogL0 F Γ κ γ η).coeff n = homogL0Eigenvalue F Γ κ γ n * η.coeff n := by
  rw [homogL0_apply, homogL0Eigenvalue_def]
  simp only [CircleSobolev.coeff_add, CircleSobolev.coeff_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    CircleSobolev.coeff_derivative, coeff_deriv2Circle20, coeff_homogAlignOp]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfac : 2 * (π : ℂ) * Complex.I * (n : ℂ) / ((2 * π : ℝ) : ℂ) = Complex.I * (n : ℂ) := by
    push_cast; field_simp [hpi]
  rw [hfac]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp only [hn0, ↓reduceIte, Int.cast_one, mul_one, one_pow]
      field_simp [hpi]
      ring_nf
      rw [Complex.I_sq]
      ring
    · rcases eq_or_ne n (-1) with rfl | hnn1
      · simp only [hn0, hn1, ↓reduceIte, Int.cast_neg, Int.cast_one, mul_neg, mul_one,
          even_two.neg_pow, one_pow]
        field_simp [hpi]
        ring_nf
        rw [Complex.I_sq]
        ring
      · simp only [hn0, hn1, hnn1, ↓reduceIte]
        ring

/-- Diagonal action of `L_0` on single Fourier modes `c e_n`. -/
theorem homogL0_single (F Γ κ : ℝ) (γ : ℂ) (n : ℤ) (c : ℂ) :
    homogL0 F Γ κ γ (CircleSobolev.single n c) =
      CircleSobolev.single n (homogL0Eigenvalue F Γ κ γ n * c) := by
  refine CircleSobolev.coeff_injective (funext fun m ↦ ?_)
  rw [coeff_homogL0, CircleSobolev.coeff_single, CircleSobolev.coeff_single,
    Pi.single_apply, Pi.single_apply]
  rcases eq_or_ne m n with rfl | hmn
  · simp
  · simp [hmn]

private theorem fourierCoeff_const_c (c : ℂ) (k : ℤ) :
    fourierCoeff (ContinuousMap.const (AddCircle (2 * π)) c) k = if k = 0 then c else 0 := by
  rw [fourierCoeff_eq_intervalIntegral _ k 0, zero_add]
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [↓reduceIte, neg_zero, fourier_zero, ContinuousMap.const_apply,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, Complex.real_smul, one_div]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]
  · simp only [hk, ↓reduceIte, ContinuousMap.const_apply, smul_eq_mul,
      intervalIntegral.integral_mul_const]
    have hint : ∫ x in (0 : ℝ)..(2 * π),
        fourier (T := 2 * π) (-k) (x : AddCircle (2 * π)) = 0 := by
      have hf := congrFun (fourierCoeff_fourier (T := 2 * π) 0) k
      rw [fourierCoeff_eq_intervalIntegral _ k 0, zero_add, Pi.single_eq_of_ne hk] at hf
      simp only [fourier_zero, smul_eq_mul, mul_one, Complex.real_smul, one_div] at hf
      have h2pi : (((2 * π)⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero Real.two_pi_pos.ne')
      exact (mul_eq_zero.mp hf).resolve_left h2pi
    rw [hint]
    simp

/-- At `h = 0`, the full linearised operator `L_{0, γ}` equals `homogL0` near `γ₀`. -/
theorem homogLinearisedOp_zero_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℂ in 𝓝 (γ₀ : ℂ),
      homogLinearisedOp F hF hΓ κ γ₀ (0, γ) = homogL0 F Γ κ γ := by
  filter_upwards [branchDensityCℂ_zero_h hF hΓ κ γ₀, branchMomentsℂ_zero_h hF hΓ κ γ₀]
    with γ hρ0 hm0
  have hb0 : branchDriftCℂ F hF hΓ κ γ₀ (0, γ) =
      ContinuousMap.const (AddCircle (2 * π)) (F : ℂ) := by
    rw [branchDriftCℂ_def, hm0]
    ext θ; simp
  refine CircleSobolev.continuousLinearMap_ext_single fun m c ↦
    CircleSobolev.coeff_injective (funext fun n ↦ ?_)
  rw [coeff_homogLinearisedOp_single, hb0, hρ0, fourierCoeff_const_c, fourierCoeff_const_c,
    coeff_homogL0, CircleSobolev.coeff_single, Pi.single_apply, homogL0Eigenvalue_def]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rcases eq_or_ne n m with rfl | hnm
  · simp only [sub_self, ↓reduceIte]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp only [hn0, ↓reduceIte, Int.cast_one, mul_one, one_pow]
        field_simp [hpi]
        ring_nf
        rw [Complex.I_sq]
        ring
      · rcases eq_or_ne n (-1) with rfl | hnn1
        · simp only [hn0, hn1, ↓reduceIte, Int.cast_neg, Int.cast_one, mul_neg, mul_one,
            even_two.neg_pow, one_pow]
          field_simp [hpi]
          ring_nf
          rw [Complex.I_sq]
          ring
        · simp only [hn0, hn1, hnn1, ↓reduceIte]
          ring
  · have hsub : n - m ≠ 0 := sub_ne_zero.mpr hnm
    simp [hnm, hsub]

/-- Angular derivative `∂_θ ρ₁(θ) = -A sin θ + B cos θ` of `branchRho1C` in
`C(AddCircle (2 * π), ℂ)`. -/
def branchRho1DerivC (F Γ κ γ : ℝ) : C(AddCircle (2 * π), ℂ) :=
  -(branchAGen F Γ κ γ : ℂ) • circleSinℂ 1 + (branchBGen F Γ κ γ : ℂ) • circleCosℂ 1

theorem branchRho1DerivC_def (F Γ κ γ : ℝ) :
    branchRho1DerivC F Γ κ γ =
      -(branchAGen F Γ κ γ : ℂ) • circleSinℂ 1 + (branchBGen F Γ κ γ : ℂ) • circleCosℂ 1 := by
  rfl

@[simp]
theorem branchRho1DerivC_apply (F Γ κ γ : ℝ) (θ : AddCircle (2 * π)) :
    branchRho1DerivC F Γ κ γ θ =
      -(branchAGen F Γ κ γ : ℂ) * circleSinℂ 1 θ +
        (branchBGen F Γ κ γ : ℂ) * circleCosℂ 1 θ := by
  simp [branchRho1DerivC]

/-- Angular derivative identity `∂_θ ρ₁(θ) = branchRho1DerivC` along `ℝ → AddCircle (2 * π)`. -/
theorem hasDerivAt_branchRho1C_theta (F Γ κ γ θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ branchRho1C F Γ κ γ (φ : AddCircle (2 * π)))
      (branchRho1DerivC F Γ κ γ (θ : AddCircle (2 * π))) θ := by
  have hcos_der : HasDerivAt (fun x : ℝ ↦ Complex.cos (x : ℂ)) (-Complex.sin (θ : ℂ)) θ :=
    ((Complex.hasDerivAt_cos (θ : ℂ)).comp θ Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
  have hsin_der : HasDerivAt (fun x : ℝ ↦ Complex.sin (x : ℂ)) (Complex.cos (θ : ℂ)) θ :=
    ((Complex.hasDerivAt_sin (θ : ℂ)).comp θ Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
  have hfun : (fun φ : ℝ ↦ branchRho1C F Γ κ γ (φ : AddCircle (2 * π))) =
      fun φ : ℝ ↦ (branchAGen F Γ κ γ : ℂ) * Complex.cos (φ : ℂ) +
        (branchBGen F Γ κ γ : ℂ) * Complex.sin (φ : ℂ) := by
    ext φ
    rw [branchRho1C_def]
    simp
  rw [hfun, branchRho1DerivC_apply, circleSinℂ_coe, circleCosℂ_coe]
  simp only [Int.cast_one, one_mul]
  exact ((hcos_der.const_mul (branchAGen F Γ κ γ : ℂ)).add
    (hsin_der.const_mul (branchBGen F Γ κ γ : ℂ))).congr_deriv (by ring)

/-- First-order drift perturbation `q^{(1)}(θ) = -sin θ - γ κ I[ρ₁](θ)` in
`C(AddCircle (2 * π), ℂ)`. -/
def perturbQ1 (F Γ κ γ : ℝ) : C(AddCircle (2 * π), ℂ) :=
  -circleSinℂ 1 - ((γ : ℂ) * (κ : ℂ)) •
    CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2)
      (homogAlignOp 0 2 (CircleSobolev.ofContinuousMap (2 * π) (branchRho1C F Γ κ γ)))

theorem perturbQ1_def (F Γ κ γ : ℝ) :
    perturbQ1 F Γ κ γ =
      -circleSinℂ 1 - ((γ : ℂ) * (κ : ℂ)) •
        CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2)
          (homogAlignOp 0 2 (CircleSobolev.ofContinuousMap (2 * π) (branchRho1C F Γ κ γ))) := by
  rfl

@[simp]
theorem perturbQ1_apply (F Γ κ γ : ℝ) (θ : AddCircle (2 * π)) :
    perturbQ1 F Γ κ γ θ =
      -circleSinℂ 1 θ - ((γ : ℂ) * (κ : ℂ)) *
        CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2)
          (homogAlignOp 0 2 (CircleSobolev.ofContinuousMap (2 * π) (branchRho1C F Γ κ γ))) θ := by
  simp [perturbQ1, smul_eq_mul]

/-- Angular derivative `∂_θ q^{(1)}` of `perturbQ1` in `C(AddCircle (2 * π), ℂ)`. -/
def perturbQ1Deriv (F Γ κ γ : ℝ) : C(AddCircle (2 * π), ℂ) :=
  -circleCosℂ 1 - ((γ : ℂ) * (κ : ℂ)) •
    CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
      (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (homogAlignOp 0 2 (CircleSobolev.ofContinuousMap (2 * π) (branchRho1C F Γ κ γ))))

theorem perturbQ1Deriv_def (F Γ κ γ : ℝ) :
    perturbQ1Deriv F Γ κ γ =
      -circleCosℂ 1 - ((γ : ℂ) * (κ : ℂ)) •
        CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
          (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2)
            (homogAlignOp 0 2 (CircleSobolev.ofContinuousMap (2 * π) (branchRho1C F Γ κ γ)))) := by
  rfl

@[simp]
theorem perturbQ1Deriv_apply (F Γ κ γ : ℝ) (θ : AddCircle (2 * π)) :
    perturbQ1Deriv F Γ κ γ θ =
      -circleCosℂ 1 θ - ((γ : ℂ) * (κ : ℂ)) *
        CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
          (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2)
            (homogAlignOp 0 2
              (CircleSobolev.ofContinuousMap (2 * π) (branchRho1C F Γ κ γ)))) θ := by
  simp [perturbQ1Deriv, smul_eq_mul]

/-- Angular derivative identity `∂_θ q^{(1)}(θ) = perturbQ1Deriv` along `ℝ → AddCircle (2 * π)`. -/
theorem hasDerivAt_perturbQ1_theta (F Γ κ γ θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ perturbQ1 F Γ κ γ (φ : AddCircle (2 * π)))
      (perturbQ1Deriv F Γ κ γ (θ : AddCircle (2 * π))) θ := by
  have hsin_der : HasDerivAt (fun φ : ℝ ↦ circleSinℂ 1 (φ : AddCircle (2 * π)))
      (circleCosℂ 1 (θ : AddCircle (2 * π))) θ := by
    have hfun : (fun φ : ℝ ↦ circleSinℂ 1 (φ : AddCircle (2 * π))) =
        fun φ : ℝ ↦ Complex.sin (φ : ℂ) := funext fun φ ↦ by simp
    rw [hfun, circleCosℂ_coe, Int.cast_one, one_mul]
    exact ((Complex.hasDerivAt_sin (θ : ℂ)).comp θ Complex.ofRealCLM.hasDerivAt).congr_deriv
      (by simp)
  have halign_der := CircleSobolev.hasDerivAt_toContinuousMap (T := 2 * π)
    (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) + 1 ≤ 2)
    (homogAlignOp 0 2 (CircleSobolev.ofContinuousMap (2 * π) (branchRho1C F Γ κ γ))) θ
  exact ((hsin_der.neg.sub (halign_der.const_mul ((γ : ℂ) * (κ : ℂ)))).congr_of_eventuallyEq
    (Eventually.of_forall fun φ ↦ (perturbQ1_apply F Γ κ γ (φ : AddCircle (2 * π))).symm))
    |>.congr_deriv (by rw [perturbQ1Deriv_apply])

/-- First-harmonic expansion of the drift perturbation `q^{(1)}` in terms of `branchMoments1ℂ`. -/
theorem perturbQ1_eq_harmonics (F Γ κ γ : ℝ) :
    perturbQ1 F Γ κ γ =
      -circleSinℂ 1 - ((γ : ℂ) * (κ : ℂ)) •
        ((branchMoments1ℂ F Γ κ (γ : ℂ)).1 • circleSinℂ 1 -
          (branchMoments1ℂ F Γ κ (γ : ℂ)).2 • circleCosℂ 1) := by
  ext θ
  rw [perturbQ1_apply, toContinuousMap_homogAlignOp_ofContinuousMap]
  have hcon : ∀ θ' : AddCircle (2 * π),
      (circleSin 1 (θ - θ') : ℂ) * branchRho1C F Γ κ γ θ' =
        circleSinℂ 1 θ * Complex.ofRealCLM (circleCos 1 θ' * branchRho1 F Γ κ γ θ') -
          circleCosℂ 1 θ * Complex.ofRealCLM (circleSin 1 θ' * branchRho1 F Γ κ γ θ') := fun θ' ↦ by
    rw [circleSin_sub, branchRho1C_apply]
    simp only [Complex.ofRealCLM_apply, circleSinℂ_apply, circleCosℂ_apply]
    push_cast
    ring
  simp_rw [hcon]
  have hi1_r : Integrable (fun θ' : AddCircle (2 * π) ↦
      circleCos 1 θ' * branchRho1 F Γ κ γ θ') volume :=
    ((circleCos 1).continuous.mul (branchRho1 F Γ κ γ).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2_r : Integrable (fun θ' : AddCircle (2 * π) ↦
      circleSin 1 θ' * branchRho1 F Γ κ γ θ') volume :=
    ((circleSin 1).continuous.mul (branchRho1 F Γ κ γ).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi1 : Integrable (fun θ' : AddCircle (2 * π) ↦
      circleSinℂ 1 θ * Complex.ofRealCLM (circleCos 1 θ' * branchRho1 F Γ κ γ θ')) volume :=
    (Complex.ofRealCLM.integrable_comp hi1_r).const_mul _
  have hi2 : Integrable (fun θ' : AddCircle (2 * π) ↦
      circleCosℂ 1 θ * Complex.ofRealCLM (circleSin 1 θ' * branchRho1 F Γ κ γ θ')) volume :=
    (Complex.ofRealCLM.integrable_comp hi2_r).const_mul _
  rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
    Complex.ofRealCLM.integral_comp_comm hi1_r, Complex.ofRealCLM.integral_comp_comm hi2_r]
  simp only [Complex.ofRealCLM_apply, ← cosMoment_def, ← sinMoment_def, branchMoments1ℂ_ofReal,
    ContinuousMap.sub_apply, ContinuousMap.neg_apply, ContinuousMap.smul_apply, smul_eq_mul]
  ring

private theorem eq_of_forall_fourierCoeff_eq' {f g : C(AddCircle (2 * π), ℂ)}
    (h : ∀ n : ℤ, fourierCoeff f n = fourierCoeff g n) : f = g := by
  have hf : Integrable f AddCircle.haarAddCircle :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g AddCircle.haarAddCircle :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ContinuousMap.coe_injective
    ((f.continuous.ae_eq_iff_eq AddCircle.haarAddCircle g.continuous).mp
      (hf.ae_eq_of_forall_fourierCoeff_eq hg h))

/-- First-harmonic expansion of `∂_θ q^{(1)}` in terms of `branchMoments1ℂ`. -/
theorem perturbQ1Deriv_eq_harmonics (F Γ κ γ : ℝ) :
    perturbQ1Deriv F Γ κ γ =
      -circleCosℂ 1 - ((γ : ℂ) * (κ : ℂ)) •
        ((branchMoments1ℂ F Γ κ (γ : ℂ)).1 • circleCosℂ 1 +
          (branchMoments1ℂ F Γ κ (γ : ℂ)).2 • circleSinℂ 1) := by
  let rhs : C(AddCircle (2 * π), ℂ) :=
    -circleCosℂ 1 - ((γ : ℂ) * (κ : ℂ)) •
      ((branchMoments1ℂ F Γ κ (γ : ℂ)).1 • circleCosℂ 1 +
        (branchMoments1ℂ F Γ κ (γ : ℂ)).2 • circleSinℂ 1)
  have hrhs_der : ∀ θ : ℝ, HasDerivAt (fun φ : ℝ ↦ perturbQ1 F Γ κ γ (φ : AddCircle (2 * π)))
      (rhs (θ : AddCircle (2 * π))) θ := fun θ ↦ by
    have hcos_der : HasDerivAt (fun x : ℝ ↦ Complex.cos (x : ℂ)) (-Complex.sin (θ : ℂ)) θ :=
      ((Complex.hasDerivAt_cos (θ : ℂ)).comp θ Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
    have hsin_der : HasDerivAt (fun x : ℝ ↦ Complex.sin (x : ℂ)) (Complex.cos (θ : ℂ)) θ :=
      ((Complex.hasDerivAt_sin (θ : ℂ)).comp θ Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
    have hfun : (fun φ : ℝ ↦ perturbQ1 F Γ κ γ (φ : AddCircle (2 * π))) =
        fun φ : ℝ ↦ -Complex.sin (φ : ℂ) - ((γ : ℂ) * (κ : ℂ)) *
          ((branchMoments1ℂ F Γ κ (γ : ℂ)).1 * Complex.sin (φ : ℂ) -
            (branchMoments1ℂ F Γ κ (γ : ℂ)).2 * Complex.cos (φ : ℂ)) := by
      ext φ
      rw [perturbQ1_eq_harmonics]
      simp
    rw [hfun]
    dsimp only [rhs]
    simp only [ContinuousMap.sub_apply, ContinuousMap.neg_apply, ContinuousMap.smul_apply,
      ContinuousMap.add_apply, smul_eq_mul, circleCosℂ_coe, circleSinℂ_coe, Int.cast_one, one_mul]
    exact ((hsin_der.neg).sub
      (((hsin_der.const_mul (branchMoments1ℂ F Γ κ (γ : ℂ)).1).sub
        (hcos_der.const_mul (branchMoments1ℂ F Γ κ (γ : ℂ)).2)).const_mul
        ((γ : ℂ) * (κ : ℂ)))).congr_deriv (by ring)
  ext θ
  induction θ using QuotientAddGroup.induction_on with | H x =>
  exact (hasDerivAt_perturbQ1_theta F Γ κ γ x).unique (hrhs_der x)

/-- First-order linearised perturbation operator
`L_1 : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ`, given by
`L_1 η = -∂_θ(q^{(1)} η) + γ κ ∂_θ(ρ_1 I[η])`. -/
def homogL1 (F Γ κ γ : ℝ) : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  -derivMulC1Op (perturbQ1 F Γ κ γ) (perturbQ1Deriv F Γ κ γ) +
    ((γ : ℂ) * (κ : ℂ)) •
      (derivMulC1Op (branchRho1C F Γ κ γ) (branchRho1DerivC F Γ κ γ)).comp (homogAlignOp 2 2)

theorem homogL1_def (F Γ κ γ : ℝ) :
    homogL1 F Γ κ γ =
      -derivMulC1Op (perturbQ1 F Γ κ γ) (perturbQ1Deriv F Γ κ γ) +
        ((γ : ℂ) * (κ : ℂ)) •
          (derivMulC1Op (branchRho1C F Γ κ γ) (branchRho1DerivC F Γ κ γ)).comp
            (homogAlignOp 2 2) := by
  rfl

theorem homogL1_apply (F Γ κ γ : ℝ) (η : CircleSobolev 2 ℂ) :
    homogL1 F Γ κ γ η =
      -derivMulC1Op (perturbQ1 F Γ κ γ) (perturbQ1Deriv F Γ κ γ) η +
        ((γ : ℂ) * (κ : ℂ)) •
          derivMulC1Op (branchRho1C F Γ κ γ) (branchRho1DerivC F Γ κ γ)
            (homogAlignOp 2 2 η) := by
  rfl

@[simp]
theorem coeff_zero_homogL1 (F Γ κ γ : ℝ) (η : CircleSobolev 2 ℂ) :
    (homogL1 F Γ κ γ η).coeff 0 = 0 := by
  rw [homogL1_apply]
  simp only [CircleSobolev.coeff_add, CircleSobolev.coeff_neg, CircleSobolev.coeff_smul,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    coeff_derivMulC1Op_of_hasDerivAt (hasDerivAt_perturbQ1_theta F Γ κ γ),
    coeff_derivMulC1Op_of_hasDerivAt (hasDerivAt_branchRho1C_theta F Γ κ γ),
    Int.cast_zero, mul_zero, zero_mul, neg_zero, add_zero]

private theorem branchDensityDerivCℂ_deriv_h_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀,
      HasDerivAt (fun h : ℂ ↦ branchDensityDerivCℂ F hF hΓ κ γ₀ (h, (γ : ℂ)))
        (branchRho1DerivC F Γ κ γ) 0 := by
  have han_ρ' := (analyticAt_branchDensityDerivCℂ hF hΓ κ γ₀).eventually_analyticAt
  have hmap : Tendsto (fun γ : ℝ ↦ ((0 : ℂ), (γ : ℂ))) (𝓝 γ₀) (𝓝 ((0 : ℂ), (γ₀ : ℂ))) :=
    (Continuous.prodMk continuous_const Complex.continuous_ofReal).continuousAt.tendsto
  filter_upwards [branchDensityCℂ_deriv_h_zero hF hΓ κ γ₀, hmap.eventually han_ρ']
    with γ hρ_der hρ'_an
  let ρ : ℂ → C(AddCircle (2 * π), ℂ) := fun h ↦ branchDensityCℂ F hF hΓ κ γ₀ (h, (γ : ℂ))
  let ρ' : ℂ → C(AddCircle (2 * π), ℂ) := fun h ↦ branchDensityDerivCℂ F hF hΓ κ γ₀ (h, (γ : ℂ))
  have hsl : DifferentiableAt ℂ (fun h : ℂ ↦ (h, (γ : ℂ))) 0 :=
    differentiableAt_id.prodMk (differentiableAt_const (γ : ℂ))
  have hρ'_diff : DifferentiableAt ℂ ρ' 0 :=
    hρ'_an.differentiableAt.comp (0 : ℂ) hsl
  let cand := deriv ρ' 0
  have hρ'_der : HasDerivAt ρ' cand 0 := hρ'_diff.hasDerivAt
  suffices hcand : cand = branchRho1DerivC F Γ κ γ by rwa [← hcand]
  refine eq_of_forall_fourierCoeff_eq' fun n ↦ ?_
  let fcCLM : C(AddCircle (2 * π), ℂ) →L[ℂ] ℂ :=
    (CircleSobolev.coeffCLM n).comp (CircleSobolev.ofContinuousMap (2 * π))
  have hfc_app : ∀ f : C(AddCircle (2 * π), ℂ), fcCLM f = fourierCoeff f n := fun f ↦
    (CircleSobolev.coeffCLM_apply n _).trans (CircleSobolev.coeff_ofContinuousMap (2 * π) f n)
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfac : 2 * (π : ℂ) * Complex.I * (n : ℂ) / ((2 * π : ℝ) : ℂ) = Complex.I * (n : ℂ) := by
    push_cast; field_simp [hpi]
  have hrel : ∀ h : ℂ, fcCLM (ρ' h) = (Complex.I * (n : ℂ)) * fcCLM (ρ h) := fun h ↦ by
    rw [hfc_app, hfc_app]
    have hf := TauCeti.fourierCoeff_of_hasDerivAt (T := 2 * π)
      (hasDerivAt_branchDensityCℂ_theta F hF hΓ κ γ₀ (h, (γ : ℂ))) (ρ' h).continuous n
    rw [hfac, smul_eq_mul] at hf
    exact hf
  have hd1 : HasDerivAt (fun h : ℂ ↦ fcCLM (ρ' h)) (fcCLM cand) 0 :=
    fcCLM.hasFDerivAt.comp_hasDerivAt 0 hρ'_der
  have hd2 : HasDerivAt (fun h : ℂ ↦ fcCLM (ρ' h))
      ((Complex.I * (n : ℂ)) * fcCLM (branchRho1C F Γ κ γ)) 0 :=
    ((fcCLM.hasFDerivAt.comp_hasDerivAt 0 hρ_der).const_mul
      (Complex.I * (n : ℂ))).congr_of_eventuallyEq (Eventually.of_forall hrel)
  have hcand_fc : fourierCoeff cand n =
      (Complex.I * (n : ℂ)) * fourierCoeff (branchRho1C F Γ κ γ) n := by
    simpa only [hfc_app] using hd1.unique hd2
  have hrho1_fc : fourierCoeff (branchRho1DerivC F Γ κ γ) n =
      (Complex.I * (n : ℂ)) * fourierCoeff (branchRho1C F Γ κ γ) n := by
    have hf := TauCeti.fourierCoeff_of_hasDerivAt (T := 2 * π)
      (hasDerivAt_branchRho1C_theta F Γ κ γ) (branchRho1DerivC F Γ κ γ).continuous n
    rw [hfac, smul_eq_mul] at hf
    exact hf
  exact hcand_fc.trans hrho1_fc.symm

/-- First `h`-derivative of the linearised operator `L_{h, γ}` at `h = 0` equals `homogL1`. -/
theorem hasDerivAt_homogLinearisedOp_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀,
      HasDerivAt (fun h : ℂ ↦ homogLinearisedOp F hF hΓ κ γ₀ (h, (γ : ℂ)))
        (homogL1 F Γ κ γ) 0 := by
  filter_upwards [hasDerivAt_branchMomentsℂ_h hF hΓ κ γ₀,
    branchDensityCℂ_deriv_h_zero hF hΓ κ γ₀,
    branchDensityDerivCℂ_deriv_h_zero hF hΓ κ γ₀] with γ hmom hρ hρ'
  have hrc : HasDerivAt (fun h : ℂ ↦ (branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))).1)
      (branchMoments1ℂ F Γ κ (γ : ℂ)).1 0 :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hmom
  have hrs : HasDerivAt (fun h : ℂ ↦ (branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))).2)
      (branchMoments1ℂ F Γ κ (γ : ℂ)).2 0 :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hmom
  have hb : HasDerivAt (fun h : ℂ ↦ branchDriftCℂ F hF hΓ κ γ₀ (h, (γ : ℂ)))
      (perturbQ1 F Γ κ γ) 0 := by
    have hd := ((hasDerivAt_const (0 : ℂ)
        (ContinuousMap.const (AddCircle (2 * π)) (F : ℂ))).sub
      ((hasDerivAt_id' (0 : ℂ)).smul_const (circleSinℂ 1))).sub
      (((hrc.smul_const (circleSinℂ 1)).sub (hrs.smul_const (circleCosℂ 1))).const_smul
        ((γ : ℂ) * (κ : ℂ)))
    exact hd.congr_of_eventuallyEq
      (Eventually.of_forall fun h ↦ by rw [branchDriftCℂ_def]; rfl)
      |>.congr_deriv (by rw [perturbQ1_eq_harmonics]; simp [sub_eq_add_neg])
  have hb' : HasDerivAt (fun h : ℂ ↦ branchDriftDerivCℂ F hF hΓ κ γ₀ (h, (γ : ℂ)))
      (perturbQ1Deriv F Γ κ γ) 0 := by
    have hd := (((hasDerivAt_id' (0 : ℂ)).neg).smul_const (circleCosℂ 1)).sub
      (((hrc.smul_const (circleCosℂ 1)).add (hrs.smul_const (circleSinℂ 1))).const_smul
        ((γ : ℂ) * (κ : ℂ)))
    exact hd.congr_of_eventuallyEq
      (Eventually.of_forall fun h ↦ by rw [branchDriftDerivCℂ_def]; rfl)
      |>.congr_deriv (by rw [perturbQ1Deriv_eq_harmonics]; simp)
  have hdrift_op : HasDerivAt
      (fun h : ℂ ↦ derivMulC1Op (branchDriftCℂ F hF hΓ κ γ₀ (h, (γ : ℂ)))
        (branchDriftDerivCℂ F hF hΓ κ γ₀ (h, (γ : ℂ))))
      (derivMulC1Op (perturbQ1 F Γ κ γ) (perturbQ1Deriv F Γ κ γ)) 0 := by
    have hp : HasDerivAt
        (fun h : ℂ ↦ (branchDriftCℂ F hF hΓ κ γ₀ (h, (γ : ℂ)),
          branchDriftDerivCℂ F hF hΓ κ γ₀ (h, (γ : ℂ))))
        (perturbQ1 F Γ κ γ, perturbQ1Deriv F Γ κ γ) 0 :=
      (HasFDerivAt.hasDerivAt (hb.hasFDerivAt.prodMk hb'.hasFDerivAt)).congr_deriv (by
        ext <;> simp)
    exact (derivMulC1OpCLM.hasFDerivAt.comp_hasDerivAt 0 hp).congr_of_eventuallyEq
      (Eventually.of_forall fun h ↦ (derivMulC1OpCLM_apply _).symm)
      |>.congr_deriv (derivMulC1OpCLM_apply _)
  let postAlign : (CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ) →L[ℂ]
      (CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ) :=
    (ContinuousLinearMap.compL ℂ (CircleSobolev 2 ℂ) (CircleSobolev 2 ℂ)
      (CircleSobolev 0 ℂ)).flip (homogAlignOp 2 2)
  have hdens_op : HasDerivAt
      (fun h : ℂ ↦ (derivMulC1Op (branchDensityCℂ F hF hΓ κ γ₀ (h, (γ : ℂ)))
        (branchDensityDerivCℂ F hF hΓ κ γ₀ (h, (γ : ℂ)))).comp (homogAlignOp 2 2))
      ((derivMulC1Op (branchRho1C F Γ κ γ) (branchRho1DerivC F Γ κ γ)).comp
        (homogAlignOp 2 2)) 0 := by
    have hp : HasDerivAt
        (fun h : ℂ ↦ (branchDensityCℂ F hF hΓ κ γ₀ (h, (γ : ℂ)),
          branchDensityDerivCℂ F hF hΓ κ γ₀ (h, (γ : ℂ))))
        (branchRho1C F Γ κ γ, branchRho1DerivC F Γ κ γ) 0 :=
      (HasFDerivAt.hasDerivAt (hρ.hasFDerivAt.prodMk hρ'.hasFDerivAt)).congr_deriv (by
        ext <;> simp)
    exact ((postAlign.comp derivMulC1OpCLM).hasFDerivAt.comp_hasDerivAt 0 hp)
      |>.congr_of_eventuallyEq
        (Eventually.of_forall fun h ↦ congrArg postAlign (derivMulC1OpCLM_apply _).symm)
      |>.congr_deriv (congrArg postAlign (derivMulC1OpCLM_apply _))
  exact (((hdrift_op.neg.add (hdens_op.const_smul ((γ : ℂ) * (κ : ℂ)))).add
    (hasDerivAt_const (0 : ℂ) ((Γ : ℂ) • deriv2Circle20)))).congr_of_eventuallyEq
      (Eventually.of_forall fun h ↦ (homogLinearisedOp_def F hF hΓ κ γ₀ (h, (γ : ℂ))).symm)
    |>.congr_deriv (by rw [homogL1_def, add_zero])

private theorem fourierCoeff_zero_circleSinℂ_one :
    fourierCoeff (circleSinℂ 1) 0 = 0 := by
  rw [fourierCoeff_eq_intervalIntegral _ 0 0]
  simp only [neg_zero, fourier_zero, one_smul]
  rw [AddCircle.intervalIntegral_preimage (2 * π) 0 (circleSinℂ 1)]
  have hi : Integrable (circleSin 1) volume :=
    (circleSin 1).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfn : (fun θ : AddCircle (2 * π) ↦ circleSinℂ 1 θ) =
      fun θ ↦ Complex.ofRealCLM (circleSin 1 θ) := funext fun θ ↦ by simp
  rw [hfn, Complex.ofRealCLM.integral_comp_comm hi, integral_circleSin_int 1, map_zero, smul_zero]

private theorem fourierCoeff_zero_circleCosℂ_one :
    fourierCoeff (circleCosℂ 1) 0 = 0 := by
  rw [fourierCoeff_eq_intervalIntegral _ 0 0]
  simp only [neg_zero, fourier_zero, one_smul]
  rw [AddCircle.intervalIntegral_preimage (2 * π) 0 (circleCosℂ 1)]
  have hi : Integrable (circleCos 1) volume :=
    (circleCos 1).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfn : (fun θ : AddCircle (2 * π) ↦ circleCosℂ 1 θ) =
      fun θ ↦ Complex.ofRealCLM (circleCos 1 θ) := funext fun θ ↦ by simp
  rw [hfn, Complex.ofRealCLM.integral_comp_comm hi, integral_circleCos_int one_ne_zero, map_zero,
    smul_zero]

private theorem fourierCoeff_zero_branchDriftCℂ (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) (p : ℂ × ℂ) :
    fourierCoeff (branchDriftCℂ F hF hΓ κ γ₀ p) 0 = F := by
  let fc0 : C(AddCircle (2 * π), ℂ) →L[ℂ] ℂ :=
    (CircleSobolev.coeffCLM 0).comp (CircleSobolev.ofContinuousMap (2 * π))
  have hfc0 : ∀ f : C(AddCircle (2 * π), ℂ), fc0 f = fourierCoeff f 0 := fun f ↦
    (CircleSobolev.coeffCLM_apply 0 _).trans (CircleSobolev.coeff_ofContinuousMap (2 * π) f 0)
  rw [← hfc0, branchDriftCℂ_def, map_sub, map_sub, map_smul, map_smul, map_sub, map_smul,
    map_smul, hfc0, hfc0, hfc0, fourierCoeff_const_c, fourierCoeff_zero_circleSinℂ_one,
    fourierCoeff_zero_circleCosℂ_one]
  simp

/-- Exact constancy in `h` of the `(1, 1)` Fourier matrix element `(L_{h, γ} e_1).coeff 1` near
`(0, γ₀)`: it equals `(p.2 * κ / 2 - Γ) - i F` identically for all `(h, γ)` near `(0, γ₀)`. -/
theorem coeff_one_homogLinearisedOp_single_one {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)),
      (homogLinearisedOp F hF hΓ κ γ₀ p (CircleSobolev.single 1 1)).coeff 1 =
        (p.2 * (κ : ℂ) / 2 - Γ) - Complex.I * F := by
  filter_upwards [branchDensityCℂ_fourierCoeff_zero hF hΓ κ γ₀] with p hρ0
  rw [coeff_homogLinearisedOp_single]
  simp only [sub_self, ↓reduceIte, Int.cast_one, mul_one, one_pow,
    fourierCoeff_zero_branchDriftCℂ F hF hΓ κ γ₀ p, hρ0]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Vanishing of the `(1, 1)` Fourier matrix element of the second `h`-derivative of `L_{h, γ}`
at `h = 0`. -/
theorem coeff_one_deriv2_homogLinearisedOp_single_one {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀,
      ((deriv (deriv (fun h : ℂ ↦ homogLinearisedOp F hF hΓ κ γ₀ (h, (γ : ℂ)))) 0)
        (CircleSobolev.single 1 1)).coeff 1 = 0 := by
  have han := (analyticAt_homogLinearisedOp hF hΓ κ γ₀).eventually_analyticAt
  have hc11 := (coeff_one_homogLinearisedOp_single_one hF hΓ κ γ₀).eventually_nhds
  have hmap : Tendsto (fun γ : ℝ ↦ ((0 : ℂ), (γ : ℂ))) (𝓝 γ₀) (𝓝 ((0 : ℂ), (γ₀ : ℂ))) :=
    (Continuous.prodMk continuous_const Complex.continuous_ofReal).continuousAt.tendsto
  filter_upwards [hmap.eventually han, hmap.eventually hc11] with γ hanγ hc11γ
  let g : ℂ → (CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ) :=
    fun h ↦ homogLinearisedOp F hF hΓ κ γ₀ (h, (γ : ℂ))
  let ev11 : (CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ) →L[ℂ] ℂ :=
    (CircleSobolev.coeffCLM 1).comp
      (ContinuousLinearMap.apply ℂ (CircleSobolev 0 ℂ) (CircleSobolev.single 1 1))
  have hev11 : ∀ T : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ,
      ev11 T = (T (CircleSobolev.single 1 1)).coeff 1 := fun T ↦
    CircleSobolev.coeffCLM_apply 1 (T (CircleSobolev.single 1 1))
  have hg_an : AnalyticAt ℂ g 0 :=
    hanγ.comp_of_eq (analyticAt_id.prod (analyticAt_const (v := (γ : ℂ)))) rfl
  have hg'_diff : DifferentiableAt ℂ (deriv g) 0 := hg_an.deriv.differentiableAt
  have hev_const : ∀ᶠ h : ℂ in 𝓝 0, ev11 (g h) =
      ((γ : ℂ) * (κ : ℂ) / 2 - Γ) - Complex.I * F := by
    filter_upwards [((continuousAt_id.prodMk continuousAt_const).tendsto).eventually hc11γ]
      with h hh
    rw [hev11]
    exact hh
  have hev_d1 : ∀ᶠ h : ℂ in 𝓝 0, ev11 (deriv g h) = 0 := by
    filter_upwards [hg_an.eventually_analyticAt, hev_const.eventually_nhds] with h hgan hconst
    have hd1 : HasDerivAt (fun z : ℂ ↦ ev11 (g z)) (ev11 (deriv g h)) h :=
      ev11.hasFDerivAt.comp_hasDerivAt h hgan.differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (fun z : ℂ ↦ ev11 (g z)) 0 h :=
      (hasDerivAt_const h (((γ : ℂ) * (κ : ℂ) / 2 - Γ) - Complex.I * F)).congr_of_eventuallyEq
        hconst
    exact hd1.unique hd2
  have hd2_1 : HasDerivAt (fun h : ℂ ↦ ev11 (deriv g h)) (ev11 (deriv (deriv g) 0)) 0 :=
    ev11.hasFDerivAt.comp_hasDerivAt 0 hg'_diff.hasDerivAt
  have hd2_2 : HasDerivAt (fun h : ℂ ↦ ev11 (deriv g h)) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hev_d1
  simpa only [hev11] using hd2_1.unique hd2_2

/-! ### Part 3: Explicit Kato perturbation coefficients `λ_1 = 0`, `a`, `b`, `φ_1`, and `λ_2` -/

/-- Unperturbed critical eigenvalue `λ_0 = α_0 - i F` of `L_0` on the `e_1` mode. -/
def lambda0Perturb (F Γ κ γ : ℝ) : ℂ :=
  (branchAlphaGen Γ κ γ : ℂ) - Complex.I * F

theorem lambda0Perturb_def (F Γ κ γ : ℝ) :
    lambda0Perturb F Γ κ γ = (branchAlphaGen Γ κ γ : ℂ) - Complex.I * F := by
  rfl

/-- Compatibility `μ_1 = λ_0` between `homogL0Eigenvalue` at `n = 1` and `lambda0Perturb`. -/
theorem homogL0Eigenvalue_one_ofReal (F Γ κ γ : ℝ) :
    homogL0Eigenvalue F Γ κ (γ : ℂ) 1 = lambda0Perturb F Γ κ γ := by
  rw [homogL0Eigenvalue_one, lambda0Perturb_def, branchAlphaGen_def]
  push_cast
  ring

/-- First-order Kato eigenvalue correction `λ_1 = ⟨e_1, L_1 e_1⟩ / ⟨e_1, e_1⟩`. -/
def lambda1Perturb (F Γ κ γ : ℝ) : ℂ :=
  (homogL1 F Γ κ γ (CircleSobolev.single 1 1)).coeff 1

theorem lambda1Perturb_def (F Γ κ γ : ℝ) :
    lambda1Perturb F Γ κ γ = (homogL1 F Γ κ γ (CircleSobolev.single 1 1)).coeff 1 := by
  rfl

private theorem fourierCoeff_circleSinℂ_one_val (n : ℤ) :
    fourierCoeff (circleSinℂ 1) n =
      if n = 1 then (2 * Complex.I)⁻¹ else if n = -1 then -(2 * Complex.I)⁻¹ else 0 := by
  have heq : circleSinℂ 1 =
      ((2 * Complex.I)⁻¹ : ℂ) • fourier (T := 2 * π) 1 -
        ((2 * Complex.I)⁻¹ : ℂ) • fourier (T := 2 * π) (-1) := by
    ext θ
    rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
      circleSinℂ_apply, circleSin_one_eq_fourier]
    simp only [smul_eq_mul]
    ring
  let fc : C(AddCircle (2 * π), ℂ) →L[ℂ] ℂ :=
    (CircleSobolev.coeffCLM n).comp (CircleSobolev.ofContinuousMap (2 * π))
  have hfc : ∀ f : C(AddCircle (2 * π), ℂ), fc f = fourierCoeff f n := fun f ↦
    (CircleSobolev.coeffCLM_apply n _).trans (CircleSobolev.coeff_ofContinuousMap (2 * π) f n)
  have hf1 : fourierCoeff (fourier (T := 2 * π) 1) n = if n = 1 then 1 else 0 := by
    simpa [Pi.single_apply] using congrFun (fourierCoeff_fourier (T := 2 * π) 1) n
  have hfn1 : fourierCoeff (fourier (T := 2 * π) (-1)) n = if n = -1 then 1 else 0 := by
    simpa [Pi.single_apply] using congrFun (fourierCoeff_fourier (T := 2 * π) (-1)) n
  rw [← hfc, heq, map_sub, map_smul, map_smul, hfc, hfc, hf1, hfn1]
  simp only [smul_eq_mul]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · rcases eq_or_ne n (-1) with rfl | hnn1
    · simp
    · simp [hn1, hnn1]

/-- Explicit Fourier coefficients of the first-order drift perturbation `q^{(1)}`. -/
theorem fourierCoeff_perturbQ1 (F Γ κ γ : ℝ) (n : ℤ) :
    fourierCoeff (perturbQ1 F Γ κ γ) n =
      if n = 1 then -(2 * Complex.I)⁻¹ + ((γ : ℂ) * (κ : ℂ)) * (Complex.I * π) * branchC1 F Γ κ γ
      else if n = -1 then
        (2 * Complex.I)⁻¹ - ((γ : ℂ) * (κ : ℂ)) * (Complex.I * π) * branchCNeg1 F Γ κ γ
      else 0 := by
  let fc : C(AddCircle (2 * π), ℂ) →L[ℂ] ℂ :=
    (CircleSobolev.coeffCLM n).comp (CircleSobolev.ofContinuousMap (2 * π))
  have hfc : ∀ f : C(AddCircle (2 * π), ℂ), fc f = fourierCoeff f n := fun f ↦
    (CircleSobolev.coeffCLM_apply n _).trans (CircleSobolev.coeff_ofContinuousMap (2 * π) f n)
  have halign_fc : fourierCoeff
      (CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2)
        (homogAlignOp 0 2 (CircleSobolev.ofContinuousMap (2 * π) (branchRho1C F Γ κ γ)))) n =
      if n = 1 then (-Complex.I * π) * branchC1 F Γ κ γ
      else if n = -1 then (Complex.I * π) * branchCNeg1 F Γ κ γ else 0 := by
    simp only [CircleSobolev.fourierCoeff_toContinuousMap, coeff_homogAlignOp,
      CircleSobolev.coeff_ofContinuousMap, fourierCoeff_branchRho1C]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · rcases eq_or_ne n (-1) with rfl | hnn1
      · simp
      · simp [hn1, hnn1]
  rw [← hfc, perturbQ1_def, map_sub, map_neg, map_smul, hfc, hfc,
    fourierCoeff_circleSinℂ_one_val, halign_fc]
  simp only [smul_eq_mul]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp; ring
  · rcases eq_or_ne n (-1) with rfl | hnn1
    · simp; ring
    · simp [hn1, hnn1]

/-- Fourier matrix elements `(L_1 (c e_m)).coeff n` of the first-order perturbation operator. -/
theorem coeff_homogL1_single (F Γ κ γ : ℝ) (m : ℤ) (c : ℂ) (n : ℤ) :
    (homogL1 F Γ κ γ (CircleSobolev.single m c)).coeff n =
      (-(Complex.I * (n : ℂ)) * fourierCoeff (perturbQ1 F Γ κ γ) (n - m) +
        ((γ : ℂ) * (κ : ℂ)) * (Complex.I * (n : ℂ)) *
          fourierCoeff (branchRho1C F Γ κ γ) (n - m) *
          (if m = 1 then -Complex.I * π else if m = -1 then Complex.I * π else 0)) * c := by
  rw [homogL1_apply]
  simp only [CircleSobolev.coeff_add, CircleSobolev.coeff_neg, CircleSobolev.coeff_smul,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    coeff_derivMulC1Op_single (hasDerivAt_perturbQ1_theta F Γ κ γ),
    homogAlignOp_single]
  rcases eq_or_ne m 1 with rfl | hm1
  · simp only [↓reduceIte, map_smul, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
      coeff_derivMulC1Op_single (hasDerivAt_branchRho1C_theta F Γ κ γ)]
    ring
  · rcases eq_or_ne m (-1) with rfl | hmn1
    · simp only [hm1, ↓reduceIte, map_smul, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
        coeff_derivMulC1Op_single (hasDerivAt_branchRho1C_theta F Γ κ γ)]
      ring
    · simp only [hm1, hmn1, ↓reduceIte, map_zero, CircleSobolev.coeff_zero, Pi.zero_apply]
      ring

/-- Nearest-neighbour selection rule `(L_1 (c e_m)).coeff n = 0` when `n ≠ m ± 1`. -/
theorem coeff_homogL1_single_of_ne (F Γ κ γ : ℝ) {m n : ℤ}
    (h1 : n ≠ m + 1) (h2 : n ≠ m - 1) (c : ℂ) :
    (homogL1 F Γ κ γ (CircleSobolev.single m c)).coeff n = 0 := by
  have hd1 : n - m ≠ 1 := fun h ↦ h1 (by omega)
  have hd2 : n - m ≠ -1 := fun h ↦ h2 (by omega)
  rw [coeff_homogL1_single, fourierCoeff_perturbQ1, fourierCoeff_branchRho1C]
  simp [hd1, hd2]

/-- Vanishing of the first-order eigenvalue correction `λ_1 = 0`. -/
@[simp]
theorem lambda1Perturb_eq_zero (F Γ κ γ : ℝ) :
    lambda1Perturb F Γ κ γ = 0 := by
  rw [lambda1Perturb_def]
  exact coeff_homogL1_single_of_ne F Γ κ γ (by omega) (by omega) 1

/-- Coupling coefficient `a = ⟨e_2, L_1 e_1⟩ / ⟨e_2, e_2⟩ = (F - i(2Γ + α_0)) / (F + i α_0)`. -/
def perturbCoeffA (F Γ κ γ : ℝ) : ℂ :=
  ((F : ℂ) - Complex.I * (2 * (Γ : ℂ) + branchAlphaGen Γ κ γ)) /
    ((F : ℂ) + Complex.I * branchAlphaGen Γ κ γ)

theorem perturbCoeffA_def (F Γ κ γ : ℝ) :
    perturbCoeffA F Γ κ γ =
      ((F : ℂ) - Complex.I * (2 * (Γ : ℂ) + branchAlphaGen Γ κ γ)) /
        ((F : ℂ) + Complex.I * branchAlphaGen Γ κ γ) := by
  rfl

/-- Evaluation of the `(2, 1)` Fourier matrix element `(L_1 e_1).coeff 2 = perturbCoeffA`. -/
theorem coeff_two_homogL1_single_one {F : ℝ} (hF : F ≠ 0) (Γ κ γ : ℝ) :
    (homogL1 F Γ κ γ (CircleSobolev.single 1 1)).coeff 2 = perturbCoeffA F Γ κ γ := by
  rw [coeff_homogL1_single, show (2 : ℤ) - 1 = 1 by rfl, fourierCoeff_perturbQ1,
    fourierCoeff_branchRho1C]
  simp only [↓reduceIte, mul_one]
  rw [branchC1_eq hF, perturbCoeffA_def]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden1 : (branchAlphaGen Γ κ γ : ℂ) - Complex.I * (F : ℂ) ≠ 0 :=
    fun h0 ↦ hF (by simpa using congrArg Complex.im h0)
  have hden2 : (F : ℂ) + Complex.I * (branchAlphaGen Γ κ γ : ℂ) ≠ 0 :=
    fun h0 ↦ hF (by simpa using congrArg Complex.re h0)
  have hγκ : (γ : ℂ) * (κ : ℂ) = 2 * ((branchAlphaGen Γ κ γ : ℂ) + (Γ : ℂ)) := by
    rw [branchAlphaGen_def]; push_cast; ring
  rw [hγκ]
  field_simp [hpi, Complex.I_ne_zero, hden1, hden2]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ring_nf
  simp only [hI3, Complex.I_sq]
  ring

/-- Action of `L_1` on the critical mode `e_1`: `L_1 e_1 = a e_2` with zero `e_0` projection. -/
theorem homogL1_single_one {F : ℝ} (hF : F ≠ 0) (Γ κ γ : ℝ) :
    homogL1 F Γ κ γ (CircleSobolev.single 1 1) =
      CircleSobolev.single 2 (perturbCoeffA F Γ κ γ) := by
  refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
  rw [CircleSobolev.coeff_single, Pi.single_apply]
  rcases eq_or_ne n 2 with rfl | hn2
  · simpa using coeff_two_homogL1_single_one hF Γ κ γ
  · simp only [hn2, ↓reduceIte]
    rcases eq_or_ne n 0 with rfl | hn0
    · exact coeff_zero_homogL1 F Γ κ γ _
    · exact coeff_homogL1_single_of_ne F Γ κ γ hn2 hn0 1

/-- First-order eigenvector correction `φ_1 = -(a / (μ_2 - λ_0)) e_2` in `CircleSobolev 2 ℂ`. -/
def phi1Perturb (F Γ κ γ : ℝ) : CircleSobolev 2 ℂ :=
  CircleSobolev.single 2
    (-perturbCoeffA F Γ κ γ / (homogL0Eigenvalue F Γ κ (γ : ℂ) 2 - lambda0Perturb F Γ κ γ))

theorem phi1Perturb_def (F Γ κ γ : ℝ) :
    phi1Perturb F Γ κ γ =
      CircleSobolev.single 2
        (-perturbCoeffA F Γ κ γ /
          (homogL0Eigenvalue F Γ κ (γ : ℂ) 2 - lambda0Perturb F Γ κ γ)) := by
  rfl

/-- Spectral isolation `μ_n ≠ λ_0` for every mode `n ≠ 1` when `F ≠ 0`. -/
theorem homogL0Eigenvalue_ne_lambda0Perturb {F : ℝ} (hF : F ≠ 0) (Γ κ γ : ℝ) {n : ℤ}
    (hn : n ≠ 1) :
    homogL0Eigenvalue F Γ κ (γ : ℂ) n ≠ lambda0Perturb F Γ κ γ := by
  intro heq
  have him := congrArg Complex.im heq
  rw [lambda0Perturb_def] at him
  rcases eq_or_ne n 0 with rfl | hn0
  · exact hF (by simpa using him)
  · rcases eq_or_ne n (-1) with rfl | hnn1
    · rw [homogL0Eigenvalue_neg_one] at him
      have hcast : ((γ : ℂ) * (κ : ℂ) / 2 - (Γ : ℂ)) + Complex.I * (F : ℂ) =
          ((γ * κ / 2 - Γ : ℝ) : ℂ) + Complex.I * (F : ℂ) := by push_cast; ring
      rw [hcast] at him
      simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add,
        zero_sub] at him
      exact hF (by linarith)
    · rw [homogL0Eigenvalue_of_ne F Γ κ (γ : ℂ) hn0 hn hnn1] at him
      have hcast : -((n : ℂ) ^ 2) * (Γ : ℂ) - Complex.I * (n : ℂ) * (F : ℂ) =
          ((-((n : ℝ) ^ 2) * Γ : ℝ) : ℂ) + Complex.I * ((-(n : ℝ) * F : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast] at him
      simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add,
        zero_sub] at him
      have hn' : (n : ℝ) ≠ 1 := by exact_mod_cast hn
      have hsub : ((n : ℝ) - 1) * F = 0 := by linarith
      exact sub_ne_zero.mpr hn' ((mul_eq_zero.mp hsub).resolve_right hF)

/-- Explicit spectral gap `μ_2 - λ_0 = -(4Γ + α_0 + i F)` between modes `n = 2` and `n = 1`. -/
theorem homogL0Eigenvalue_two_sub_lambda0Perturb (F Γ κ γ : ℝ) :
    homogL0Eigenvalue F Γ κ (γ : ℂ) 2 - lambda0Perturb F Γ κ γ =
      -(4 * (Γ : ℂ) + branchAlphaGen Γ κ γ + Complex.I * F) := by
  rw [homogL0Eigenvalue_two, lambda0Perturb_def]
  ring

/-- `phi1Perturb` solves the first-order Kato equation `(L_0 - λ_0) φ_1 = -L_1 e_1`. -/
theorem homogL0_sub_lambda0_phi1Perturb {F : ℝ} (hF : F ≠ 0) (Γ κ γ : ℝ) :
    homogL0 F Γ κ (γ : ℂ) (phi1Perturb F Γ κ γ) -
        lambda0Perturb F Γ κ γ •
          CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (phi1Perturb F Γ κ γ) =
      -homogL1 F Γ κ γ (CircleSobolev.single 1 1) := by
  have hne : homogL0Eigenvalue F Γ κ (γ : ℂ) 2 - lambda0Perturb F Γ κ γ ≠ 0 :=
    sub_ne_zero.mpr (homogL0Eigenvalue_ne_lambda0Perturb hF Γ κ γ (by omega))
  refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
  rw [homogL1_single_one hF, phi1Perturb_def]
  simp only [CircleSobolev.coeff_sub, CircleSobolev.coeff_smul, CircleSobolev.coeff_neg,
    Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, coeff_homogL0,
    CircleSobolev.coeff_inclusion, CircleSobolev.coeff_single, Pi.single_apply]
  rcases eq_or_ne n 2 with rfl | hn2
  · simp only [↓reduceIte]
    field_simp [hne]
    ring
  · simp [hn2]

/-- Uniqueness of `phi1Perturb` among vectors orthogonal to `e_1` (`η.coeff 1 = 0`) solving
`(L_0 - λ_0) η = -L_1 e_1`. -/
theorem eq_phi1Perturb_of_first_order_eq {F : ℝ} (hF : F ≠ 0) (Γ κ γ : ℝ)
    {η : CircleSobolev 2 ℂ} (hcoeff1 : η.coeff 1 = 0)
    (heq : homogL0 F Γ κ (γ : ℂ) η -
      lambda0Perturb F Γ κ γ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) η =
        -homogL1 F Γ κ γ (CircleSobolev.single 1 1)) :
    η = phi1Perturb F Γ κ γ := by
  refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [hcoeff1, phi1Perturb_def, CircleSobolev.coeff_single, Pi.single_eq_of_ne (by omega)]
  · have hdiff := congrArg (fun u : CircleSobolev 0 ℂ ↦ u.coeff n)
      (heq.trans (homogL0_sub_lambda0_phi1Perturb hF Γ κ γ).symm)
    simp only [CircleSobolev.coeff_sub, CircleSobolev.coeff_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, coeff_homogL0, CircleSobolev.coeff_inclusion] at hdiff
    have hmul : (homogL0Eigenvalue F Γ κ (γ : ℂ) n - lambda0Perturb F Γ κ γ) *
        (η.coeff n - (phi1Perturb F Γ κ γ).coeff n) = 0 := by
      linear_combination hdiff
    have hne : homogL0Eigenvalue F Γ κ (γ : ℂ) n - lambda0Perturb F Γ κ γ ≠ 0 :=
      sub_ne_zero.mpr (homogL0Eigenvalue_ne_lambda0Perturb hF Γ κ γ hn1)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)

/-- Return coupling coefficient `b = ⟨e_1, L_1 e_2⟩ / ⟨e_1, e_1⟩ = -(F + i Γ) / (2(F - i α_0))`. -/
def perturbCoeffB (F Γ κ γ : ℝ) : ℂ :=
  -((F : ℂ) + Complex.I * (Γ : ℂ)) / (2 * ((F : ℂ) - Complex.I * branchAlphaGen Γ κ γ))

theorem perturbCoeffB_def (F Γ κ γ : ℝ) :
    perturbCoeffB F Γ κ γ =
      -((F : ℂ) + Complex.I * (Γ : ℂ)) / (2 * ((F : ℂ) - Complex.I * branchAlphaGen Γ κ γ)) := by
  rfl

/-- Evaluation of the `(1, 2)` Fourier matrix element `(L_1 e_2).coeff 1 = perturbCoeffB`. -/
theorem coeff_one_homogL1_single_two {F : ℝ} (hF : F ≠ 0) (Γ κ γ : ℝ) :
    (homogL1 F Γ κ γ (CircleSobolev.single 2 1)).coeff 1 = perturbCoeffB F Γ κ γ := by
  rw [coeff_homogL1_single, show (1 : ℤ) - 2 = -1 by rfl, fourierCoeff_perturbQ1]
  simp only [show (2 : ℤ) ≠ 1 by omega, show (2 : ℤ) ≠ -1 by omega,
    show (-1 : ℤ) ≠ 1 by omega, ↓reduceIte, Int.cast_one, mul_one, mul_zero, add_zero]
  rw [branchCNeg1_eq hF, perturbCoeffB_def]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden1 : (branchAlphaGen Γ κ γ : ℂ) + Complex.I * (F : ℂ) ≠ 0 :=
    fun h0 ↦ hF (by simpa using congrArg Complex.im h0)
  have hden2 : (F : ℂ) - Complex.I * (branchAlphaGen Γ κ γ : ℂ) ≠ 0 :=
    fun h0 ↦ hF (by simpa using congrArg Complex.re h0)
  have hγκ : (γ : ℂ) * (κ : ℂ) = 2 * ((branchAlphaGen Γ κ γ : ℂ) + (Γ : ℂ)) := by
    rw [branchAlphaGen_def]; push_cast; ring
  rw [hγκ]
  field_simp [hpi, Complex.I_ne_zero, hden1, hden2]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ring_nf
  simp only [hI3, Complex.I_sq]
  ring

/-- Second-order Kato eigenvalue correction `λ_2 = ⟨e_1, L_1 φ_1⟩ / ⟨e_1, e_1⟩`. -/
def lambda2Perturb (F Γ κ γ : ℝ) : ℂ :=
  (homogL1 F Γ κ γ (phi1Perturb F Γ κ γ)).coeff 1

theorem lambda2Perturb_def (F Γ κ γ : ℝ) :
    lambda2Perturb F Γ κ γ = (homogL1 F Γ κ γ (phi1Perturb F Γ κ γ)).coeff 1 := by
  rfl

/-- Second-order eigenvalue correction `λ_2 = -a b / (μ_2 - λ_0)`. -/
theorem lambda2Perturb_eq_ab {F : ℝ} (hF : F ≠ 0) (Γ κ γ : ℝ) :
    lambda2Perturb F Γ κ γ =
      -perturbCoeffA F Γ κ γ * perturbCoeffB F Γ κ γ /
        (homogL0Eigenvalue F Γ κ (γ : ℂ) 2 - lambda0Perturb F Γ κ γ) := by
  let c : ℂ :=
    -perturbCoeffA F Γ κ γ / (homogL0Eigenvalue F Γ κ (γ : ℂ) 2 - lambda0Perturb F Γ κ γ)
  have hsingle : CircleSobolev.single (s := 2) 2 c = c • CircleSobolev.single 2 (1 : ℂ) := by
    refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
    simp only [CircleSobolev.coeff_single, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    rcases eq_or_ne n 2 with rfl | hn2
    · simp
    · simp [hn2]
  rw [lambda2Perturb_def, phi1Perturb_def]
  change (homogL1 F Γ κ γ (CircleSobolev.single 2 c)).coeff 1 = _
  rw [hsingle, map_smul, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
    coeff_one_homogL1_single_two hF]
  dsimp only [c]
  ring

/-- Explicit rational formula for the second-order eigenvalue correction `λ_2` as a function of
`(F, Γ, κ, γ)`. -/
theorem lambda2Perturb_eq_formula {F : ℝ} (hF : F ≠ 0) (Γ κ γ : ℝ) :
    lambda2Perturb F Γ κ γ =
      (4 * (Γ : ℂ) + branchAlphaGen Γ κ γ + Complex.I * F)⁻¹ *
        (-(((F : ℂ) - Complex.I * (2 * (Γ : ℂ) + branchAlphaGen Γ κ γ)) /
          ((F : ℂ) + Complex.I * branchAlphaGen Γ κ γ))) *
        (((F : ℂ) + Complex.I * (Γ : ℂ)) /
          (2 * ((F : ℂ) - Complex.I * branchAlphaGen Γ κ γ))) := by
  rw [lambda2Perturb_eq_ab hF, homogL0Eigenvalue_two_sub_lambda0Perturb, div_neg,
    perturbCoeffA_def, perturbCoeffB_def]
  ring

/-- Explicit formula for `Re(λ_2)` at the unperturbed critical threshold `α_0 = 0`:
`Re(λ_2)|_{α_0 = 0} = -Γ (3 F^2 + 8 Γ^2) / (2 F^2 (16 Γ^2 + F^2))`. -/
theorem re_lambda2Perturb_of_alpha_zero {F : ℝ} (hF : F ≠ 0) (Γ κ γ : ℝ)
    (hα : branchAlphaGen Γ κ γ = 0) :
    (lambda2Perturb F Γ κ γ).re =
      -Γ * (3 * F ^ 2 + 8 * Γ ^ 2) / (2 * F ^ 2 * (16 * Γ ^ 2 + F ^ 2)) := by
  rw [lambda2Perturb_eq_formula hF, hα]
  simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_zero]
  have hFc : (F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF
  have hden_re : 16 * Γ ^ 2 + F ^ 2 ≠ 0 := by positivity
  have hden_c : (16 : ℂ) * (Γ : ℂ) ^ 2 + (F : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_re
  have h4c : 4 * (Γ : ℂ) + Complex.I * (F : ℂ) ≠ 0 :=
    fun h0 ↦ hF (by simpa using congrArg Complex.im h0)
  have hd : (F : ℂ) ^ 2 + (Γ : ℂ) ^ 2 * 16 ≠ 0 :=
    fun h ↦ hden_c (by linear_combination h)
  have hD : ((F : ℂ) ^ 2 + (Γ : ℂ) ^ 2 * 16) * ((F : ℂ) ^ 2 + (Γ : ℂ) ^ 2 * 16)⁻¹ = 1 :=
    mul_inv_cancel₀ hd
  have hval : (4 * (Γ : ℂ) + Complex.I * (F : ℂ))⁻¹ *
      (-(((F : ℂ) - Complex.I * (2 * (Γ : ℂ))) / (F : ℂ))) *
      (((F : ℂ) + Complex.I * (Γ : ℂ)) / (2 * (F : ℂ))) =
      ((-Γ * (3 * F ^ 2 + 8 * Γ ^ 2) / (2 * F ^ 2 * (16 * Γ ^ 2 + F ^ 2)) : ℝ) : ℂ) +
        Complex.I *
          (((F ^ 3 + 6 * F * Γ ^ 2) / (2 * F ^ 2 * (16 * Γ ^ 2 + F ^ 2)) : ℝ) : ℂ) := by
    push_cast
    field_simp [hFc, h4c]
    ring_nf
    simp only [Complex.I_sq]
    linear_combination -((F : ℂ) * (Γ : ℂ) * Complex.I - (F : ℂ) ^ 2 - (Γ : ℂ) ^ 2 * 2) * hD
  rw [hval, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im]
  ring

/-- Specialisation of `Re(λ_2)` at `κ = 1, γ = 2 Γ`. -/
theorem re_lambda2Perturb_two_mul_gamma {F : ℝ} (hF : F ≠ 0) (Γ : ℝ) :
    (lambda2Perturb F Γ 1 (2 * Γ)).re =
      -Γ * (3 * F ^ 2 + 8 * Γ ^ 2) / (2 * F ^ 2 * (16 * Γ ^ 2 + F ^ 2)) :=
  re_lambda2Perturb_of_alpha_zero hF Γ 1 (2 * Γ) (by rw [branchAlphaGen_def]; ring)

/-- Strict negativity of `Re(λ_2)` at the critical threshold `α_0 = 0` for `F ≠ 0` and `0 < Γ`,
showing that the confining potential shifts the instability threshold upward (`δγ > 0`). -/
theorem re_lambda2Perturb_neg_of_alpha_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ)
    (κ γ : ℝ) (hα : branchAlphaGen Γ κ γ = 0) :
    (lambda2Perturb F Γ κ γ).re < 0 := by
  rw [re_lambda2Perturb_of_alpha_zero hF Γ κ γ hα]
  have hnum : 0 < Γ * (3 * F ^ 2 + 8 * Γ ^ 2) := by positivity
  have hden : 0 < 2 * F ^ 2 * (16 * Γ ^ 2 + F ^ 2) := by positivity
  rw [neg_mul, neg_div]
  exact neg_lt_zero.mpr (div_pos hnum hden)

end Papers.arxiv_2603_18185
