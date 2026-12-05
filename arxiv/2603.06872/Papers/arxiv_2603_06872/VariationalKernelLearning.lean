module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boumediene Hamzi, Houman Owhadi, Umesh Vaidya, "Kernel Methods for Some Transport Equations with
Application to Learning Kernels for the Approximation of Koopman Eigenfunctions: A Unified Approach
via Variational Methods, Green's Functions and the Method of Characteristics", arXiv:2603.06872
(2026-03-06, v1), https://arxiv.org/abs/2603.06872v1. Original paper copyright (c) 2026 Boumediene
Hamzi, Houman Owhadi, Umesh Vaidya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
proofs, and formalization notes translated into Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2603_06872.BoundaryRegularization

/-!
# Variational Kernel Learning, Optimal Rescaled Alignment, and 2D Polynomial Eigenfunction Recovery

Formalization under standard Lean axioms of optimal eigenfunction rescaling and RMSE alignment,
exact polynomial-RKHS realization of both nonlinear Koopman eigenfunctions `φ2d₁` (`λ₁ = -1`,
degree `2`) and `φ2d₂` (`λ₂ = 3`, degree `4`) of the 2D benchmark system `f2d`, and concrete
`C¹`-RKHS instantiation of the origin-gradient-anchored Lions / variational kernel learning solver
on `Poly2dRKHS` from Sections 4.2 and 4.3 of `arXiv:2603.06872v1` (all declarations in
`namespace Papers.arxiv_2603_06872`):

1. **Optimal rescaled alignment**: orthogonal projection scalar `optimalAlignScalar`, rescaled
   observable `rescaledAlign`, residual orthogonality, closed-form minimum squared error, exact
   quadratic decomposition, strict global optimality and uniqueness
   `existsUnique_isMinOn_norm_smul_sub_sq`, and zero-RMSE recovery on nonzero scalar multiples.
2. **Exact polynomial-RKHS recovery of `φ2d₁` and `φ2d₂`**: explicit finite kernel-section
   realizations `φ2d₁PolySection : Poly2dRKHS` (`polyKernel 1 (1/2) 2`) and
   `φ2d₂PolySection : Poly2dDeg4RKHS` (`polyKernel 1 (3/2) 4`) with zero Koopman PDE residual on
   `ℝ²`, exact left-eigenvector origin gradients `proj 0` and `proj 1`, and zero rescaled
   alignment error in both RKHS and `L²(closedBall 0 1)`.
3. **Origin-gradient-anchored Lions solver on `Poly2dRKHS` for `f2d`**: concrete instantiation of
   `c1RkhsTransportCLM` (`poly2dKoopmanResidualCLM`) and continuous origin-gradient evaluation
   `poly2dGradZeroCLM` on the full 6-dimensional quadratic RKHS `Poly2dRKHS` over the unit disk,
   verifying nontrivial nullspace, nontrivial range, and nonzero hard- and soft-anchored Lions
   minimizers (`poly2d_anchoredLions_benchmark`).

## Main declarations

* `optimalAlignScalar`, `rescaledAlign`, `inner_optimalAlignScalar_smul_sub_eq_zero`,
  `norm_optimalAlignScalar_smul_sub_sq`, `norm_smul_sub_sq_eq_optimalAlignScalar`,
  `existsUnique_isMinOn_norm_smul_sub_sq`, `norm_rescaledAlign_smul_sub_eq_zero`: optimal
  eigenfunction rescaling and alignment residual theory.
* `posSemidef_polyKernel_degTwo_half`, `Poly2dRKHS`, `φ2d₁PolySection`,
  `φ2d₁PolySection_koopmanPDE_residual_eq_zero`, `φ2d₁PolySection_fderiv_zero`,
  `φ2d₁_polyKernel_exact_recovery`: exact quadratic polynomial-kernel recovery of `φ2d₁`.
* `posSemidef_polyKernel_degFour_threeHalves`, `Poly2dDeg4RKHS`, `φ2d₂PolySection`,
  `φ2d₂PolySection_koopmanPDE_residual_eq_zero`, `φ2d₂PolySection_fderiv_zero`,
  `φ2d₂_polyKernel_exact_recovery`: exact degree-4 polynomial-kernel recovery of `φ2d₂`.
* `poly2dUnitBallMeasure`, `poly2dFDerivCLM`, `poly2dGradZeroCLM`, `poly2dKoopmanResidualCLM`,
  `poly2d_anchoredLions_benchmark`: concrete `C¹`-RKHS origin-gradient-anchored Lions solver on
  `Poly2dRKHS` for `f2d`.

## Source correspondence

* `main_koopman.tex` (`arXiv:2603.06872v1`):
  - Sections 4.2 & 4.3 (optimal alignment scalar and rescaled RMSE, lines 1091–1094 & 1163–1180):
    `optimalAlignScalar`, `rescaledAlign`, `inner_optimalAlignScalar_smul_sub_eq_zero`,
    `norm_optimalAlignScalar_smul_sub_sq`, `norm_smul_sub_sq_eq_optimalAlignScalar`,
    `existsUnique_isMinOn_norm_smul_sub_sq`, `norm_rescaledAlign_smul_sub_eq_zero`.
  - Sections 4.2 & 4.3 (2D nonlinear system `f2d`, polynomial kernels `degree = 2, coef0 = 0.5`
    and `degree = 4, coef0 = 1.5`, and recovery of `φ_{λ₁}` and `φ_{λ₂}`, lines 1051–1116 &
    1154–1241): `Poly2dRKHS`, `φ2d₁PolySection`, `φ2d₁_polyKernel_exact_recovery`,
    `Poly2dDeg4RKHS`, `φ2d₂PolySection`, `φ2d₂_polyKernel_exact_recovery`.
  - Sections 4.2 & 4.3 (origin-gradient left-eigenvector anchoring `∇φ(0) = e_L` in Lions / MKL
    variational solver, lines 1078–1082 & 1135–1146): `poly2dFDerivCLM`, `poly2dGradZeroCLM`,
    `poly2dKoopmanResidualCLM`, `poly2d_anchoredLions_benchmark`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_06872

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory RKHS Set
open scoped BigOperators InnerProductSpace

/-! ### 1. Optimal Eigenfunction Rescaling and Alignment Residual Theory -/

section OptimalAlignment
variable {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℝ K₀]

/-- Optimal rescaling factor `⟪φ, φTrue⟫_ℝ / ‖φ‖ ^ 2` minimizing `c ↦ ‖c • φ - φTrue‖ ^ 2`. -/
def optimalAlignScalar (φ φTrue : K₀) : ℝ := ⟪φ, φTrue⟫_ℝ / ‖φ‖ ^ 2
theorem optimalAlignScalar_def (φ φTrue : K₀) :
    optimalAlignScalar φ φTrue = ⟪φ, φTrue⟫_ℝ / ‖φ‖ ^ 2 := by rfl
@[simp, grind =] theorem optimalAlignScalar_apply (φ φTrue : K₀) :
    optimalAlignScalar φ φTrue = ⟪φ, φTrue⟫_ℝ / ‖φ‖ ^ 2 := by rfl

/-- Optimally rescaled vector `optimalAlignScalar φ φTrue • φ`. -/
def rescaledAlign (φ φTrue : K₀) : K₀ := optimalAlignScalar φ φTrue • φ
theorem rescaledAlign_def (φ φTrue : K₀) :
    rescaledAlign φ φTrue = optimalAlignScalar φ φTrue • φ := by rfl
@[simp, grind =] theorem rescaledAlign_apply (φ φTrue : K₀) :
    rescaledAlign φ φTrue = (⟪φ, φTrue⟫_ℝ / ‖φ‖ ^ 2) • φ := by rfl

/-- Orthogonality of `(optimalAlignScalar φ φTrue • φ - φTrue)` to `φ` whenever `φ ≠ 0`. -/
theorem inner_optimalAlignScalar_smul_sub_eq_zero {φ : K₀} (hφ : φ ≠ 0) (φTrue : K₀) :
    ⟪optimalAlignScalar φ φTrue • φ - φTrue, φ⟫_ℝ = 0 := by
  have hsq : ‖φ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hφ)
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, optimalAlignScalar_def,
    div_mul_cancel₀ _ hsq, real_inner_comm φTrue φ, sub_self]

/-- Closed-form squared alignment residual
`‖optimalAlignScalar φ φTrue • φ - φTrue‖ ^ 2 = ‖φTrue‖ ^ 2 - ⟪φ, φTrue⟫_ℝ ^ 2 / ‖φ‖ ^ 2`. -/
theorem norm_optimalAlignScalar_smul_sub_sq {φ : K₀} (hφ : φ ≠ 0) (φTrue : K₀) :
    ‖optimalAlignScalar φ φTrue • φ - φTrue‖ ^ 2 =
      ‖φTrue‖ ^ 2 - ⟪φ, φTrue⟫_ℝ ^ 2 / ‖φ‖ ^ 2 := by
  have hsq : ‖φ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hφ)
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    optimalAlignScalar_def]
  field_simp [hsq]; ring

/-- Exact quadratic decomposition of `‖c • φ - φTrue‖ ^ 2` around `c = optimalAlignScalar φ φTrue`
when `φ ≠ 0`. -/
theorem norm_smul_sub_sq_eq_optimalAlignScalar {φ : K₀} (hφ : φ ≠ 0) (φTrue : K₀) (c : ℝ) :
    ‖c • φ - φTrue‖ ^ 2 =
      (‖φTrue‖ ^ 2 - ⟪φ, φTrue⟫_ℝ ^ 2 / ‖φ‖ ^ 2) +
        (c - optimalAlignScalar φ φTrue) ^ 2 * ‖φ‖ ^ 2 := by
  set cStar := optimalAlignScalar φ φTrue
  have hsplit : c • φ - φTrue = (c - cStar) • φ + (cStar • φ - φTrue) := by rw [sub_smul]; abel
  have horth : ⟪(c - cStar) • φ, cStar • φ - φTrue⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_comm _ φ, inner_optimalAlignScalar_smul_sub_eq_zero hφ,
      mul_zero]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, norm_optimalAlignScalar_smul_sub_sq hφ, add_comm]

/-- Strict global optimality and uniqueness of `c = optimalAlignScalar φ φTrue` minimizing
`c ↦ ‖c • φ - φTrue‖ ^ 2` whenever `φ ≠ 0`. -/
theorem existsUnique_isMinOn_norm_smul_sub_sq {φ : K₀} (hφ : φ ≠ 0) (φTrue : K₀) :
    (∀ c : ℝ, c ≠ optimalAlignScalar φ φTrue →
      ‖optimalAlignScalar φ φTrue • φ - φTrue‖ ^ 2 < ‖c • φ - φTrue‖ ^ 2) ∧
      IsMinOn (fun c : ℝ ↦ ‖c • φ - φTrue‖ ^ 2) Set.univ (optimalAlignScalar φ φTrue) ∧
      ∃! c : ℝ, IsMinOn (fun r : ℝ ↦ ‖r • φ - φTrue‖ ^ 2) Set.univ c := by
  have hnorm_pos : 0 < ‖φ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ)
  have hstrict (c : ℝ) (hc : c ≠ optimalAlignScalar φ φTrue) :
      ‖optimalAlignScalar φ φTrue • φ - φTrue‖ ^ 2 < ‖c • φ - φTrue‖ ^ 2 := by
    rw [norm_smul_sub_sq_eq_optimalAlignScalar hφ φTrue c,
      norm_optimalAlignScalar_smul_sub_sq hφ φTrue]
    linarith [mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hc)) hnorm_pos]
  have hmin : IsMinOn (fun c : ℝ ↦ ‖c • φ - φTrue‖ ^ 2) Set.univ (optimalAlignScalar φ φTrue) := by
    rw [isMinOn_univ_iff]; intro c
    rcases eq_or_ne c (optimalAlignScalar φ φTrue) with rfl | hc
    · exact le_rfl
    · exact (hstrict c hc).le
  refine ⟨hstrict, hmin, optimalAlignScalar φ φTrue, hmin, fun c hc ↦ ?_⟩
  by_contra hne; exact not_lt_of_ge (isMinOn_univ_iff.mp hc _) (hstrict c hne)

/-- Any nonzero scalar multiple `a • φTrue` (`a ≠ 0`, `φTrue ≠ 0`) achieves zero rescaled alignment
error against `φTrue`. -/
theorem norm_rescaledAlign_smul_sub_eq_zero {φTrue : K₀} (hφ : φTrue ≠ 0) {a : ℝ} (ha : a ≠ 0) :
    optimalAlignScalar (a • φTrue) φTrue = a⁻¹ ∧
      ‖optimalAlignScalar (a • φTrue) φTrue • (a • φTrue) - φTrue‖ = 0 := by
  have hsq : ‖φTrue‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hφ)
  have hopt : optimalAlignScalar (a • φTrue) φTrue = a⁻¹ := by
    rw [optimalAlignScalar_def, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [ha, hsq]
  exact ⟨hopt, by rw [hopt, inv_smul_smul₀ ha, sub_self, norm_zero]⟩
end OptimalAlignment

/-! ### 2. Exact Polynomial-RKHS Realizations of `φ2d₁` (`λ₁ = -1`) and `φ2d₂` (`λ₂ = 3`) -/

section Poly2dRecovery

/-- Lebesgue measure restricted to `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
def poly2dUnitBallMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.closedBall 0 1)

private instance instIsFiniteMeasurePoly2dUnitBall : IsFiniteMeasure poly2dUnitBallMeasure :=
  ⟨by rw [poly2dUnitBallMeasure, Measure.restrict_apply_univ]
      exact (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).measure_lt_top⟩

private lemma exists_nonzero_memLp_on_unitBall {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcont : Continuous g) {p₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball p₀ r ⊆ Metric.closedBall 0 1)
    (hne : ∀ x ∈ Metric.ball p₀ r, g x ≠ 0) :
    ∃ gLp : Lp ℝ 2 poly2dUnitBallMeasure, (⇑gLp =ᵐ[poly2dUnitBallMeasure] g) ∧ gLp ≠ 0 ∧
      ∀ a : ℝ, a ≠ 0 → ‖optimalAlignScalar (a • gLp) gLp • (a • gLp) - gLp‖ = 0 := by
  obtain ⟨C, hC⟩ := (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    1).exists_bound_of_continuousOn hcont.continuousOn
  have hmem : MemLp g 2 poly2dUnitBallMeasure := by
    refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
    rw [poly2dUnitBallMeasure, ae_restrict_iff' measurableSet_closedBall]
    exact Eventually.of_forall hC
  let gLp : Lp ℝ 2 poly2dUnitBallMeasure := hmem.toLp g
  have hgLp_ne : gLp ≠ 0 := fun h0 ↦ by
    have hae0 : g =ᵐ[poly2dUnitBallMeasure] 0 :=
      hmem.coeFn_toLp.symm.trans ((show hmem.toLp g = 0 from h0) ▸
        Lp.coeFn_zero ℝ 2 poly2dUnitBallMeasure)
    have hpos : 0 < volume (Metric.ball p₀ r) := Metric.measure_ball_pos volume p₀ hr
    have hnull : poly2dUnitBallMeasure {x | g x ≠ 0} = 0 := ae_iff.mp hae0
    rw [poly2dUnitBallMeasure, Measure.restrict_apply' measurableSet_closedBall] at hnull
    have hsub' : Metric.ball p₀ r ⊆ {x | g x ≠ 0} ∩ Metric.closedBall 0 1 :=
      fun x hx ↦ ⟨hne x hx, hsub hx⟩
    exact hpos.ne' (measure_mono_null hsub' hnull)
  exact ⟨gLp, hmem.coeFn_toLp, hgLp_ne,
    fun a ha ↦ (norm_rescaledAlign_smul_sub_eq_zero hgLp_ne ha).2⟩

/-- Positive semidefiniteness of `polyKernel 1 (1 / 2) 2` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem posSemidef_polyKernel_degTwo_half :
    Matrix.PosSemidef (polyKernel (E := EuclideanSpace ℝ (Fin 2)) 1 (1 / 2) 2) :=
  posSemidef_polyKernel zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) 2

/-- Kolmogorov RKHS of `polyKernel 1 (1 / 2) 2` on `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Poly2dRKHS : Type := Matrix.PosSemidef.KolmogorovSpace posSemidef_polyKernel_degTwo_half

/-- Explicit 5-point linear combination of `kerFun` sections in `Poly2dRKHS` realizing the first
Koopman eigenfunction `φ2d₁ x = x 0 - (x 1) ^ 2` of `f2d`. -/
def φ2d₁PolySection : Poly2dRKHS :=
  (1 / 2 : ℝ) • kerFun Poly2dRKHS !₂[1, 0] 1 - (1 / 2 : ℝ) • kerFun Poly2dRKHS !₂[-1, 0] 1 -
    (1 / 2 : ℝ) • kerFun Poly2dRKHS !₂[0, 1] 1 - (1 / 2 : ℝ) • kerFun Poly2dRKHS !₂[0, -1] 1 +
    kerFun Poly2dRKHS !₂[0, 0] 1

private lemma polyKernel_degTwo_half_eval (x z : EuclideanSpace ℝ (Fin 2)) :
    kerFun Poly2dRKHS z 1 x = (x 0 * z 0 + x 1 * z 1 + 1 / 2) ^ 2 := by
  rw [kerFun_apply, thm1_forward posSemidef_polyKernel_degTwo_half x z, polyKernel_apply,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

@[simp, grind =] theorem φ2d₁PolySection_apply (x : EuclideanSpace ℝ (Fin 2)) :
    φ2d₁PolySection x = φ2d₁ x := by
  simp only [φ2d₁PolySection, coe_add, coe_sub, coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, polyKernel_degTwo_half_eval, Matrix.cons_val_zero,
    Matrix.cons_val_one, φ2d₁_apply]; ring

/-- Function-level equality `⇑φ2d₁PolySection = φ2d₁`. -/
theorem φ2d₁PolySection_coe_eq : (⇑φ2d₁PolySection : EuclideanSpace ℝ (Fin 2) → ℝ) = φ2d₁ :=
  funext φ2d₁PolySection_apply

/-- `φ2d₁PolySection` is a nonzero element of `Poly2dRKHS`. -/
theorem φ2d₁PolySection_ne_zero : φ2d₁PolySection ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun f : Poly2dRKHS ↦ f !₂[1, 0]) h0
  rw [φ2d₁PolySection_apply, RKHS.coe_zero, Pi.zero_apply, φ2d₁_apply] at h1; norm_num at h1

/-- `φ2d₁PolySection` achieves identically zero Koopman PDE residual on `ℝ²` at `λ₁ = -1`. -/
theorem φ2d₁PolySection_koopmanPDE_residual_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ φ2d₁PolySection x (f2d x) - (-1 : ℝ) * φ2d₁PolySection x = 0 := by
  rw [φ2d₁PolySection_coe_eq, φ2d₁_koopmanPDE x, sub_self]

/-- Exact origin-gradient identity `fderiv ℝ φ2d₁PolySection 0 = EuclideanSpace.proj 0`. -/
theorem φ2d₁PolySection_fderiv_zero :
    fderiv ℝ φ2d₁PolySection 0 = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
  rw [φ2d₁PolySection_coe_eq, (hasFDerivAt_φ2d₁ 0).fderiv]; simp

private lemma coord_bounds_of_sub_half (x : EuclideanSpace ℝ (Fin 2)) :
    |x 0 - 1 / 2| ≤ ‖x - !₂[1 / 2, 0]‖ ∧ |x 1| ≤ ‖x - !₂[1 / 2, 0]‖ := by
  have h0 := PiLp.norm_apply_le (x - !₂[1 / 2, 0]) (0 : Fin 2)
  have h1 := PiLp.norm_apply_le (x - !₂[1 / 2, 0]) (1 : Fin 2)
  change ‖x 0 - 1 / 2‖ ≤ _ at h0; change ‖x 1 - 0‖ ≤ _ at h1
  rw [Real.norm_eq_abs] at h0; rw [sub_zero, Real.norm_eq_abs] at h1
  exact ⟨h0, h1⟩

private lemma ball_half_e0_sub_unitBall :
    Metric.ball (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) (1 / 4) ⊆ Metric.closedBall 0 1 := by
  intro x hx; rw [Metric.mem_closedBall, dist_zero_right]
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hp₀ : ‖(!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 / 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, show (1 / 2 : ℝ) ^ 2 + 0 ^ 2 = (1 / 2 : ℝ) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have htri : ‖x‖ ≤ ‖x - !₂[1 / 2, 0]‖ + ‖(!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ := by
    have h := norm_add_le (x - !₂[1 / 2, 0]) !₂[1 / 2, 0]; rwa [sub_add_cancel] at h
  linarith

/-- **Exact quadratic polynomial-kernel recovery of `φ2d₁`**: `φ2d₁PolySection : Poly2dRKHS`
equals `φ2d₁` everywhere on `ℝ²`, achieves zero Koopman PDE residual and exact origin gradient
`proj 0`, and attains zero rescaled alignment error in both `Poly2dRKHS` and
`Lp ℝ 2 poly2dUnitBallMeasure`. -/
theorem φ2d₁_polyKernel_exact_recovery :
    (∀ x : EuclideanSpace ℝ (Fin 2), φ2d₁PolySection x = φ2d₁ x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ φ2d₁PolySection x (f2d x) - (-1 : ℝ) * φ2d₁PolySection x = 0) ∧
      fderiv ℝ φ2d₁PolySection 0 = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) ∧
      (∀ a : ℝ, a ≠ 0 →
        ‖optimalAlignScalar (a • φ2d₁PolySection) φ2d₁PolySection • (a • φ2d₁PolySection) -
          φ2d₁PolySection‖ = 0) ∧
      ∃ φLp : Lp ℝ 2 poly2dUnitBallMeasure, (⇑φLp =ᵐ[poly2dUnitBallMeasure] ⇑φ2d₁PolySection) ∧
        φLp ≠ 0 ∧ ∀ a : ℝ, a ≠ 0 → ‖optimalAlignScalar (a • φLp) φLp • (a • φLp) - φLp‖ = 0 := by
  have hcont : Continuous (⇑φ2d₁PolySection) := by
    rw [φ2d₁PolySection_coe_eq]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.pow 2)
  refine ⟨φ2d₁PolySection_apply, φ2d₁PolySection_koopmanPDE_residual_eq_zero,
    φ2d₁PolySection_fderiv_zero,
    fun a ha ↦ (norm_rescaledAlign_smul_sub_eq_zero φ2d₁PolySection_ne_zero ha).2,
    exists_nonzero_memLp_on_unitBall hcont (by norm_num) ball_half_e0_sub_unitBall fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx
  obtain ⟨hx0, hx1⟩ := coord_bounds_of_sub_half x
  have h1_sq : (x 1) ^ 2 < 1 / 16 := by nlinarith [abs_lt.mp (hx1.trans_lt hx)]
  have hx0_lo : 1 / 4 < x 0 := by linarith [(abs_lt.mp (hx0.trans_lt hx)).1]
  rw [φ2d₁PolySection_apply, φ2d₁_apply]; linarith

/-! #### Exact realization of `φ2d₂` (`λ₂ = 3`) in `Poly2dDeg4RKHS` (`degree = 4, coef0 = 1.5`) -/

/-- Positive semidefiniteness of `polyKernel 1 (3 / 2) 4` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem posSemidef_polyKernel_degFour_threeHalves :
    Matrix.PosSemidef (polyKernel (E := EuclideanSpace ℝ (Fin 2)) 1 (3 / 2) 4) :=
  posSemidef_polyKernel zero_le_one (by norm_num : (0 : ℝ) ≤ 3 / 2) 4

/-- Kolmogorov RKHS of `polyKernel 1 (3 / 2) 4` on `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Poly2dDeg4RKHS : Type :=
  Matrix.PosSemidef.KolmogorovSpace posSemidef_polyKernel_degFour_threeHalves

/-- Explicit 13-point rational linear combination of `kerFun` sections in `Poly2dDeg4RKHS`
realizing the second Koopman eigenfunction `φ2d₂ x = -(x 0)^2 + x 1 + 2 * x 0 * (x 1)^2 - (x 1)^4`
(`λ₂ = 3`) of `f2d`. -/
def φ2d₂PolySection : Poly2dDeg4RKHS :=
  (-17 / 108 : ℝ) • kerFun Poly2dDeg4RKHS !₂[0, 0] 1 +
    (-17 / 162 : ℝ) • kerFun Poly2dDeg4RKHS !₂[1, 0] 1 +
    (1 / 162 : ℝ) • kerFun Poly2dDeg4RKHS !₂[-1, 0] 1 +
    (1 / 324 : ℝ) • kerFun Poly2dDeg4RKHS !₂[2, 0] 1 +
    (1 / 324 : ℝ) • kerFun Poly2dDeg4RKHS !₂[-2, 0] 1 +
    (35 / 162 : ℝ) • kerFun Poly2dDeg4RKHS !₂[0, 1] 1 +
    (19 / 162 : ℝ) • kerFun Poly2dDeg4RKHS !₂[0, -1] 1 +
    (-31 / 648 : ℝ) • kerFun Poly2dDeg4RKHS !₂[0, 2] 1 +
    (-23 / 648 : ℝ) • kerFun Poly2dDeg4RKHS !₂[0, -2] 1 +
    (1 / 36 : ℝ) • kerFun Poly2dDeg4RKHS !₂[1, 1] 1 +
    (1 / 36 : ℝ) • kerFun Poly2dDeg4RKHS !₂[1, -1] 1 +
    (-1 / 36 : ℝ) • kerFun Poly2dDeg4RKHS !₂[-1, 1] 1 +
    (-1 / 36 : ℝ) • kerFun Poly2dDeg4RKHS !₂[-1, -1] 1

private lemma polyKernel_degFour_threeHalves_eval (x z : EuclideanSpace ℝ (Fin 2)) :
    kerFun Poly2dDeg4RKHS z 1 x = (x 0 * z 0 + x 1 * z 1 + 3 / 2) ^ 4 := by
  rw [kerFun_apply, thm1_forward posSemidef_polyKernel_degFour_threeHalves x z, polyKernel_apply,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

@[simp, grind =] theorem φ2d₂PolySection_apply (x : EuclideanSpace ℝ (Fin 2)) :
    φ2d₂PolySection x = φ2d₂ x := by
  simp only [φ2d₂PolySection, coe_add, coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    polyKernel_degFour_threeHalves_eval, Matrix.cons_val_zero, Matrix.cons_val_one, φ2d₂_apply]
  ring

/-- Function-level equality `⇑φ2d₂PolySection = φ2d₂`. -/
theorem φ2d₂PolySection_coe_eq : (⇑φ2d₂PolySection : EuclideanSpace ℝ (Fin 2) → ℝ) = φ2d₂ :=
  funext φ2d₂PolySection_apply

/-- `φ2d₂PolySection` is a nonzero element of `Poly2dDeg4RKHS`. -/
theorem φ2d₂PolySection_ne_zero : φ2d₂PolySection ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun f : Poly2dDeg4RKHS ↦ f !₂[1, 0]) h0
  rw [φ2d₂PolySection_apply, RKHS.coe_zero, Pi.zero_apply, φ2d₂_apply] at h1; norm_num at h1

/-- `φ2d₂PolySection` achieves identically zero Koopman PDE residual on `ℝ²` at `λ₂ = 3`. -/
theorem φ2d₂PolySection_koopmanPDE_residual_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ φ2d₂PolySection x (f2d x) - (3 : ℝ) * φ2d₂PolySection x = 0 := by
  rw [φ2d₂PolySection_coe_eq, φ2d₂_koopmanPDE x, sub_self]

/-- Exact origin-gradient identity `fderiv ℝ φ2d₂PolySection 0 = EuclideanSpace.proj 1`. -/
theorem φ2d₂PolySection_fderiv_zero :
    fderiv ℝ φ2d₂PolySection 0 = EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
  rw [φ2d₂PolySection_coe_eq, (hasFDerivAt_φ2d₂ 0).fderiv]; simp

/-- **Exact degree-4 polynomial-kernel recovery of `φ2d₂`**: `φ2d₂PolySection : Poly2dDeg4RKHS`
(`polyKernel 1 (3/2) 4`) equals `φ2d₂` everywhere on `ℝ²`, achieves zero Koopman PDE residual at
`λ₂ = 3` and exact origin gradient `proj 1`, and attains zero rescaled alignment error in both
`Poly2dDeg4RKHS` and `Lp ℝ 2 poly2dUnitBallMeasure`. -/
theorem φ2d₂_polyKernel_exact_recovery :
    (∀ x : EuclideanSpace ℝ (Fin 2), φ2d₂PolySection x = φ2d₂ x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ φ2d₂PolySection x (f2d x) - (3 : ℝ) * φ2d₂PolySection x = 0) ∧
      fderiv ℝ φ2d₂PolySection 0 = EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) ∧
      (∀ a : ℝ, a ≠ 0 →
        ‖optimalAlignScalar (a • φ2d₂PolySection) φ2d₂PolySection • (a • φ2d₂PolySection) -
          φ2d₂PolySection‖ = 0) ∧
      ∃ φLp : Lp ℝ 2 poly2dUnitBallMeasure, (⇑φLp =ᵐ[poly2dUnitBallMeasure] ⇑φ2d₂PolySection) ∧
        φLp ≠ 0 ∧ ∀ a : ℝ, a ≠ 0 → ‖optimalAlignScalar (a • φLp) φLp • (a • φLp) - φLp‖ = 0 := by
  have hcont : Continuous (⇑φ2d₂PolySection) := by
    rw [φ2d₂PolySection_coe_eq]
    have c0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have c1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (((c0.pow 2).neg.add c1).add ((continuous_const.mul c0).mul (c1.pow 2))).sub (c1.pow 4)
  refine ⟨φ2d₂PolySection_apply, φ2d₂PolySection_koopmanPDE_residual_eq_zero,
    φ2d₂PolySection_fderiv_zero,
    fun a ha ↦ (norm_rescaledAlign_smul_sub_eq_zero φ2d₂PolySection_ne_zero ha).2,
    exists_nonzero_memLp_on_unitBall hcont (by norm_num : (0 : ℝ) < 1 / 8)
      (fun x hx ↦ ball_half_e0_sub_unitBall (Metric.ball_subset_ball (by norm_num) hx))
      fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx
  obtain ⟨hx0, hx1⟩ := coord_bounds_of_sub_half x
  have h0_lo : 3 / 8 < x 0 := by linarith [(abs_lt.mp (hx0.trans_lt hx)).1]
  have h0_hi : x 0 < 5 / 8 := by linarith [(abs_lt.mp (hx0.trans_lt hx)).2]
  have h1_lo : -1 / 8 < x 1 := by linarith [(abs_lt.mp (hx1.trans_lt hx)).1]
  have h1_hi : x 1 < 1 / 8 := by linarith [(abs_lt.mp (hx1.trans_lt hx)).2]
  have hsq0 : 9 / 64 < (x 0) ^ 2 := by nlinarith
  have hsq1 : (x 1) ^ 2 < 1 / 64 := by nlinarith
  have h4 : 0 ≤ (x 1) ^ 4 := by positivity
  rw [φ2d₂PolySection_apply, φ2d₂_apply]; nlinarith
end Poly2dRecovery

/-! ### 3. Concrete `C¹`-RKHS Anchored Lions Solver on `Poly2dRKHS` for `f2d` -/

section Poly2dAnchoredLions

private def m₀₀ : Poly2dRKHS := (4 : ℝ) • kerFun Poly2dRKHS !₂[0, 0] 1
private def m₁₀ : Poly2dRKHS :=
  (1 / 2 : ℝ) • (kerFun Poly2dRKHS !₂[1, 0] 1 - kerFun Poly2dRKHS !₂[-1, 0] 1)
private def m₀₁ : Poly2dRKHS :=
  (1 / 2 : ℝ) • (kerFun Poly2dRKHS !₂[0, 1] 1 - kerFun Poly2dRKHS !₂[0, -1] 1)
private def m₂₀ : Poly2dRKHS :=
  (1 / 2 : ℝ) • (kerFun Poly2dRKHS !₂[1, 0] 1 + kerFun Poly2dRKHS !₂[-1, 0] 1) - (1 / 4 : ℝ) • m₀₀
private def m₀₂ : Poly2dRKHS :=
  (1 / 2 : ℝ) • (kerFun Poly2dRKHS !₂[0, 1] 1 + kerFun Poly2dRKHS !₂[0, -1] 1) - (1 / 4 : ℝ) • m₀₀
private def m₁₁ : Poly2dRKHS :=
  (1 / 2 : ℝ) • (kerFun Poly2dRKHS !₂[1, 1] 1 - m₂₀ - m₀₂ - m₁₀ - m₀₁ - (1 / 4 : ℝ) • m₀₀)

private lemma poly2d_basis_eval (y : EuclideanSpace ℝ (Fin 2)) :
    m₀₀ y = 1 ∧ m₁₀ y = y 0 ∧ m₀₁ y = y 1 ∧ m₂₀ y = (y 0) ^ 2 ∧
      m₀₂ y = (y 1) ^ 2 ∧ m₁₁ y = y 0 * y 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [m₁₁, m₂₀, m₀₂, m₁₀, m₀₁, m₀₀, coe_add, coe_sub, coe_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, polyKernel_degTwo_half_eval, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> ring

private lemma poly2dRKHS_apply_decomp (φ : Poly2dRKHS) (x : EuclideanSpace ℝ (Fin 2)) :
    φ x = (1 / 4 : ℝ) * ⟪m₀₀, φ⟫_ℝ + ⟪m₁₀, φ⟫_ℝ * x 0 + ⟪m₀₁, φ⟫_ℝ * x 1 +
      ⟪m₂₀, φ⟫_ℝ * (x 0) ^ 2 + (2 * ⟪m₁₁, φ⟫_ℝ) * (x 0 * x 1) + ⟪m₀₂, φ⟫_ℝ * (x 1) ^ 2 := by
  have hker : kerFun Poly2dRKHS x 1 = (1 / 4 : ℝ) • m₀₀ + x 0 • m₁₀ + x 1 • m₀₁ +
      (x 0) ^ 2 • m₂₀ + (2 * x 0 * x 1) • m₁₁ + (x 1) ^ 2 • m₀₂ := by
    refine RKHS.ext fun y ↦ ?_
    obtain ⟨h00, h10, h01, h20, h02, h11⟩ := poly2d_basis_eval y
    simp only [polyKernel_degTwo_half_eval, coe_add, coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, h00, h10, h01, h20, h02, h11]; ring
  have hx : φ x = ⟪kerFun Poly2dRKHS x 1, φ⟫_ℝ := by
    rw [kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
  rw [hx, hker]
  simp only [inner_add_left, real_inner_smul_left]; ring

/-- Continuous Fréchet-derivative evaluation operator
`Poly2dRKHS →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)` at `x ∈ ℝ²`. -/
def poly2dFDerivCLM (x : EuclideanSpace ℝ (Fin 2)) :
    Poly2dRKHS →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  (innerSL ℝ m₁₀ + (2 * x 0) • innerSL ℝ m₂₀ + (2 * x 1) • innerSL ℝ m₁₁).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
    (innerSL ℝ m₀₁ + (2 * x 0) • innerSL ℝ m₁₁ + (2 * x 1) • innerSL ℝ m₀₂).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

/-- Continuous origin-gradient evaluation operator `φ ↦ ∇φ(0) ∈ EuclideanSpace ℝ (Fin 2)` on
`Poly2dRKHS`, satisfying `⟪poly2dGradZeroCLM φ, v⟫_ℝ = fderiv ℝ φ 0 v`. -/
def poly2dGradZeroCLM : Poly2dRKHS →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (innerSL ℝ m₁₀).smulRight !₂[1, 0] + (innerSL ℝ m₀₁).smulRight !₂[0, 1]

private lemma hasFDerivAt_poly2dRKHS (φ : Poly2dRKHS) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (⇑φ) (poly2dFDerivCLM x φ) x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have heq : (⇑φ : EuclideanSpace ℝ (Fin 2) → ℝ) = fun y ↦
      (1 / 4 : ℝ) * ⟪m₀₀, φ⟫_ℝ + ⟪m₁₀, φ⟫_ℝ * p0 y + ⟪m₀₁, φ⟫_ℝ * p1 y +
        ⟪m₂₀, φ⟫_ℝ * (p0 y) ^ 2 + (2 * ⟪m₁₁, φ⟫_ℝ) * (p0 y * p1 y) + ⟪m₀₂, φ⟫_ℝ * (p1 y) ^ 2 :=
    funext (poly2dRKHS_apply_decomp φ)
  rw [heq]
  have d0 := p0.hasFDerivAt (x := x)
  have d1 := p1.hasFDerivAt (x := x)
  have hd := (((((hasFDerivAt_const ((1 / 4 : ℝ) * ⟪m₀₀, φ⟫_ℝ) x).add
    (d0.const_mul ⟪m₁₀, φ⟫_ℝ)).add (d1.const_mul ⟪m₀₁, φ⟫_ℝ)).add
    ((d0.pow 2).const_mul ⟪m₂₀, φ⟫_ℝ)).add
    ((d0.mul d1).const_mul (2 * ⟪m₁₁, φ⟫_ℝ))).add ((d1.pow 2).const_mul ⟪m₀₂, φ⟫_ℝ)
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [poly2dFDerivCLM, p0, p1, zero_apply, add_apply, smul_apply, smulRight_apply,
    innerSL_apply_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring

private lemma f2d_coord_eq (x : EuclideanSpace ℝ (Fin 2)) :
    f2d x 0 = -(x 0) + x 1 * (6 * φ2d₂ x - 4 * (φ2d₁ x) ^ 2 + x 1) ∧
      f2d x 1 = 3 * φ2d₂ x - 2 * (φ2d₁ x) ^ 2 := by
  rw [f2d_apply_zero, f2d_apply_one, φ2d₁_apply, φ2d₂_apply]; constructor <;> ring

private lemma aestronglyMeasurable_transportOp_poly2d (φ : Poly2dRKHS) :
    AEStronglyMeasurable (transportOp f2d (-1 : ℝ) (⇑φ)) poly2dUnitBallMeasure := by
  have c0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have c1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hc_φ1 : Continuous φ2d₁ := by rw [funext φ2d₁_apply]; exact c0.sub (c1.pow 2)
  have hc_φ2 : Continuous φ2d₂ := by
    rw [funext φ2d₂_apply]
    exact (((c0.pow 2).neg.add c1).add ((continuous_const.mul c0).mul (c1.pow 2))).sub (c1.pow 4)
  have hcont_φ : Continuous (⇑φ) := by
    rw [funext (poly2dRKHS_apply_decomp φ)]
    exact (((((continuous_const.add (continuous_const.mul c0)).add
      (continuous_const.mul c1)).add (continuous_const.mul (c0.pow 2))).add
      (continuous_const.mul (c0.mul c1))).add (continuous_const.mul (c1.pow 2)))
  have hcont_f0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ f2d x 0 := by
    rw [show (fun x ↦ f2d x 0) = fun x ↦ -(x 0) + x 1 * (6 * φ2d₂ x - 4 * (φ2d₁ x) ^ 2 + x 1) from
      funext fun x ↦ (f2d_coord_eq x).1]
    exact c0.neg.add (c1.mul (((continuous_const.mul hc_φ2).sub
      (continuous_const.mul (hc_φ1.pow 2))).add c1))
  have hcont_f1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ f2d x 1 := by
    rw [show (fun x ↦ f2d x 1) = fun x ↦ 3 * φ2d₂ x - 2 * (φ2d₁ x) ^ 2 from
      funext fun x ↦ (f2d_coord_eq x).2]
    exact (continuous_const.mul hc_φ2).sub (continuous_const.mul (hc_φ1.pow 2))
  have heq : transportOp f2d (-1 : ℝ) (⇑φ) = fun x ↦
      (⟪m₁₀, φ⟫_ℝ + 2 * x 0 * ⟪m₂₀, φ⟫_ℝ + 2 * x 1 * ⟪m₁₁, φ⟫_ℝ) * f2d x 0 +
        (⟪m₀₁, φ⟫_ℝ + 2 * x 0 * ⟪m₁₁, φ⟫_ℝ + 2 * x 1 * ⟪m₀₂, φ⟫_ℝ) * f2d x 1 -
        (-1 : ℝ) * φ x := by
    ext x; rw [transportOp_apply, (hasFDerivAt_poly2dRKHS φ x).fderiv]
    simp only [poly2dFDerivCLM, add_apply, smul_apply, smulRight_apply, innerSL_apply_apply,
      EuclideanSpace.coe_proj, smul_eq_mul]
  rw [heq]
  have hlin (a b c : ℝ) : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      a + 2 * x 0 * b + 2 * x 1 * c :=
    (continuous_const.add ((continuous_const.mul c0).mul continuous_const)).add
      ((continuous_const.mul c1).mul continuous_const)
  exact ((((hlin _ _ _).mul hcont_f0).add ((hlin _ _ _).mul hcont_f1)).sub
    (continuous_const.mul hcont_φ)).aestronglyMeasurable

private lemma norm_f2d_le_sixty {x : EuclideanSpace ℝ (Fin 2)} (hx0 : |x 0| ≤ 1)
    (hx1 : |x 1| ≤ 1) : ‖f2d x‖ ≤ 60 := by
  have h0b := abs_le.mp hx0; have h1b := abs_le.mp hx1
  have h0_sq : 0 ≤ (x 0) ^ 2 ∧ (x 0) ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith⟩
  have h1_sq : 0 ≤ (x 1) ^ 2 ∧ (x 1) ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith⟩
  have h1_4 : 0 ≤ (x 1) ^ 4 ∧ (x 1) ^ 4 ≤ 1 :=
    ⟨by positivity, by rw [show (x 1) ^ 4 = ((x 1) ^ 2) ^ 2 by ring]; nlinarith⟩
  have hφ1_b : -2 ≤ φ2d₁ x ∧ φ2d₁ x ≤ 2 := by rw [φ2d₁_apply]; constructor <;> linarith
  have hφ1_sq : 0 ≤ (φ2d₁ x) ^ 2 ∧ (φ2d₁ x) ^ 2 ≤ 4 := ⟨sq_nonneg _, by nlinarith⟩
  have hφ2_b : -5 ≤ φ2d₂ x ∧ φ2d₂ x ≤ 5 := by
    have hm : -1 ≤ x 0 * (x 1) ^ 2 ∧ x 0 * (x 1) ^ 2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    rw [φ2d₂_apply]; constructor <;> linarith
  have hf0_b : -48 ≤ f2d x 0 ∧ f2d x 0 ≤ 48 := by
    have hinner : -47 ≤ 6 * φ2d₂ x - 4 * (φ2d₁ x) ^ 2 + x 1 ∧
        6 * φ2d₂ x - 4 * (φ2d₁ x) ^ 2 + x 1 ≤ 47 := ⟨by linarith, by linarith⟩
    rw [(f2d_coord_eq x).1]; constructor <;> nlinarith
  have hf1_b : -23 ≤ f2d x 1 ∧ f2d x 1 ≤ 23 := by
    rw [(f2d_coord_eq x).2]; constructor <;> linarith
  have hsq : ‖f2d x‖ ^ 2 ≤ 60 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]; nlinarith
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num)))

private def poly2dFDerivA₀ : Poly2dRKHS →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  (innerSL ℝ m₁₀).smulRight (EuclideanSpace.proj 0) +
    (innerSL ℝ m₀₁).smulRight (EuclideanSpace.proj 1)
private def poly2dFDerivA₁ : Poly2dRKHS →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  ((2 : ℝ) • innerSL ℝ m₂₀).smulRight (EuclideanSpace.proj 0) +
    ((2 : ℝ) • innerSL ℝ m₁₁).smulRight (EuclideanSpace.proj 1)
private def poly2dFDerivA₂ : Poly2dRKHS →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  ((2 : ℝ) • innerSL ℝ m₁₁).smulRight (EuclideanSpace.proj 0) +
    ((2 : ℝ) • innerSL ℝ m₀₂).smulRight (EuclideanSpace.proj 1)

private lemma poly2d_transport_bdd :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂poly2dUnitBallMeasure,
      ‖poly2dFDerivCLM x‖ * ‖f2d x‖ + |(-1 : ℝ)| * ‖kerFun Poly2dRKHS x 1‖ ≤ C := by
  have hM0 : 0 ≤ ‖poly2dFDerivA₀‖ + ‖poly2dFDerivA₁‖ + ‖poly2dFDerivA₂‖ :=
    add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  refine ⟨(‖poly2dFDerivA₀‖ + ‖poly2dFDerivA₁‖ + ‖poly2dFDerivA₂‖) * 60 + 3 / 2,
    by linarith, ?_⟩
  rw [poly2dUnitBallMeasure, ae_restrict_iff' measurableSet_closedBall]
  refine Eventually.of_forall fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hx0 : |x 0| ≤ 1 := by
    have h := (PiLp.norm_apply_le x (0 : Fin 2)).trans hx; rwa [Real.norm_eq_abs] at h
  have hx1 : |x 1| ≤ 1 := by
    have h := (PiLp.norm_apply_le x (1 : Fin 2)).trans hx; rwa [Real.norm_eq_abs] at h
  have hD_eq : poly2dFDerivCLM x =
      poly2dFDerivA₀ + x 0 • poly2dFDerivA₁ + x 1 • poly2dFDerivA₂ := by
    ext φ v; simp only [poly2dFDerivCLM, poly2dFDerivA₀, poly2dFDerivA₁, poly2dFDerivA₂, add_apply,
      smul_apply, smulRight_apply, innerSL_apply_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring
  have hD_le : ‖poly2dFDerivCLM x‖ ≤
      ‖poly2dFDerivA₀‖ + ‖poly2dFDerivA₁‖ + ‖poly2dFDerivA₂‖ := by
    rw [hD_eq]
    have h12 := (norm_add_le (poly2dFDerivA₀ + x 0 • poly2dFDerivA₁)
      (x 1 • poly2dFDerivA₂)).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h12
    linarith [mul_le_of_le_one_left (norm_nonneg poly2dFDerivA₁) hx0,
      mul_le_of_le_one_left (norm_nonneg poly2dFDerivA₂) hx1]
  have hf_le := norm_f2d_le_sixty hx0 hx1
  have hker_norm : ‖kerFun Poly2dRKHS x 1‖ = ‖x‖ ^ 2 + 1 / 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_kerFun_one,
      thm1_forward posSemidef_polyKernel_degTwo_half x x, polyKernel_apply,
      real_inner_self_eq_norm_sq, one_mul, Real.sqrt_sq (by positivity)]
  have hx_sq : ‖x‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg x) hx 2
  rw [abs_neg, abs_one, one_mul, hker_norm]
  linarith [mul_le_mul hD_le hf_le (norm_nonneg (f2d x)) hM0]

/-- Concrete `C¹`-RKHS Koopman transport residual operator
`Poly2dRKHS →L[ℝ] Lp ℝ 2 poly2dUnitBallMeasure` for `f2d` at eigenvalue `λ₁ = -1`. -/
def poly2dKoopmanResidualCLM : Poly2dRKHS →L[ℝ] Lp ℝ 2 poly2dUnitBallMeasure :=
  c1RkhsTransportCLM f2d (-1 : ℝ) poly2dFDerivCLM
    (fun φ ↦ Eventually.of_forall (hasFDerivAt_poly2dRKHS φ))
    aestronglyMeasurable_transportOp_poly2d poly2d_transport_bdd

/-- **2D nonlinear benchmark theorem for the origin-gradient-anchored Lions solver on
`Poly2dRKHS`**: `poly2dKoopmanResidualCLM` realizes the squared `L²(closedBall 0 1)` Koopman PDE
residual of `f2d` at `λ₁ = -1` with nontrivial nullspace (`φ2d₁PolySection ∈ ker L`) and nontrivial
range, `poly2dGradZeroCLM` represents `fderiv ℝ φ 0` on all of `Poly2dRKHS`, and both hard- and
soft-anchored Lions minimizers with left-eigenvector target `!₂[1, 0]` are nonzero and uniquely
optimal for all `0 < η, 0 < γc`. -/
theorem poly2d_anchoredLions_benchmark {η γc : ℝ} (hη : 0 < η) (hγc : 0 < γc) :
    let eL : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    (∀ φ : Poly2dRKHS, ‖poly2dKoopmanResidualCLM φ‖ ^ 2 =
      ∫ x, (fderiv ℝ (⇑φ) x (f2d x) - (-1 : ℝ) * φ x) ^ 2 ∂poly2dUnitBallMeasure) ∧
      (∀ φ : Poly2dRKHS, ∀ v : EuclideanSpace ℝ (Fin 2),
        ⟪poly2dGradZeroCLM φ, v⟫_ℝ = fderiv ℝ (⇑φ) 0 v) ∧
      poly2dGradZeroCLM φ2d₁PolySection = eL ∧
      φ2d₁PolySection ∈
        LinearMap.ker (poly2dKoopmanResidualCLM : Poly2dRKHS →ₗ[ℝ] Lp ℝ 2 poly2dUnitBallMeasure) ∧
      LinearMap.ker (poly2dKoopmanResidualCLM : Poly2dRKHS →ₗ[ℝ] Lp ℝ 2 poly2dUnitBallMeasure) ≠
        ⊥ ∧
      poly2dKoopmanResidualCLM ≠ 0 ∧
      hardAnchoredLionsMinimizer poly2dKoopmanResidualCLM hη poly2dGradZeroCLM φ2d₁PolySection ≠
        0 ∧
      anchoredLionsMinimizer poly2dKoopmanResidualCLM poly2dGradZeroCLM eL hη γc ≠ 0 ∧
      ∃! φStar : Poly2dRKHS, IsMinOn (anchoredLionsObjective poly2dKoopmanResidualCLM
        poly2dGradZeroCLM eL η γc) Set.univ φStar := by
  intro eL
  have hnorm_sq (φ : Poly2dRKHS) : ‖poly2dKoopmanResidualCLM φ‖ ^ 2 =
      ∫ x, (fderiv ℝ (⇑φ) x (f2d x) - (-1 : ℝ) * φ x) ^ 2 ∂poly2dUnitBallMeasure :=
    norm_c1RkhsTransportCLM_sq f2d (-1 : ℝ) poly2dFDerivCLM _ _ _ φ
  have hgrad0 (φ : Poly2dRKHS) (v : EuclideanSpace ℝ (Fin 2)) :
      ⟪poly2dGradZeroCLM φ, v⟫_ℝ = fderiv ℝ (⇑φ) 0 v := by
    rw [(hasFDerivAt_poly2dRKHS φ 0).fderiv]
    simp only [poly2dGradZeroCLM, poly2dFDerivCLM, add_apply, smul_apply, smulRight_apply,
      innerSL_apply_apply, PiLp.zero_apply, mul_zero, zero_smul, add_zero, EuclideanSpace.coe_proj,
      PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, smul_eq_mul]; ring
  have hB_φ1 : poly2dGradZeroCLM φ2d₁PolySection = eL := by
    have hdiff_zero : ⟪poly2dGradZeroCLM φ2d₁PolySection - eL,
        poly2dGradZeroCLM φ2d₁PolySection - eL⟫_ℝ = 0 := by
      have hall (v : EuclideanSpace ℝ (Fin 2)) :
          ⟪poly2dGradZeroCLM φ2d₁PolySection - eL, v⟫_ℝ = 0 := by
        rw [inner_sub_left, hgrad0, φ2d₁PolySection_fderiv_zero, EuclideanSpace.coe_proj,
          PiLp.inner_apply, Fin.sum_univ_two]
        simp only [eL, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        ring
      exact hall _
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff_zero)
  have hker_φ1 : φ2d₁PolySection ∈
      LinearMap.ker (poly2dKoopmanResidualCLM : Poly2dRKHS →ₗ[ℝ] Lp ℝ 2 poly2dUnitBallMeasure) := by
    rw [LinearMap.mem_ker]
    have hsq : ‖poly2dKoopmanResidualCLM φ2d₁PolySection‖ ^ 2 = 0 := by
      rw [hnorm_sq]; simp only [φ2d₁PolySection_koopmanPDE_residual_eq_zero, zero_pow two_ne_zero,
        integral_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hker_ne :
      LinearMap.ker (poly2dKoopmanResidualCLM : Poly2dRKHS →ₗ[ℝ] Lp ℝ 2 poly2dUnitBallMeasure) ≠
        ⊥ := fun hbot ↦ φ2d₁PolySection_ne_zero (by rwa [hbot, Submodule.mem_bot] at hker_φ1)
  have hL_ne : poly2dKoopmanResidualCLM ≠ 0 := fun h0 ↦ by
    have hm0 : ⇑m₀₀ = fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) :=
      funext fun y ↦ (poly2d_basis_eval y).1
    have hfun : (fun x ↦ (fderiv ℝ (⇑m₀₀) x (f2d x) - (-1 : ℝ) * m₀₀ x) ^ 2) = fun _ ↦ 1 :=
      funext fun x ↦ by rw [hm0]; dsimp only; rw [fderiv_const_apply, zero_apply]; ring
    have hsq := hnorm_sq m₀₀
    rw [h0, zero_apply, norm_zero, zero_pow two_ne_zero, hfun, integral_const, smul_eq_mul,
      mul_one] at hsq
    have hpos : 0 < poly2dUnitBallMeasure.real Set.univ := ENNReal.toReal_pos
      (by rw [poly2dUnitBallMeasure, Measure.restrict_apply_univ]
          exact (lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2))
            zero_lt_one) (measure_mono Metric.ball_subset_closedBall)).ne')
      (measure_ne_top _ _)
    linarith
  have heL_ne : eL ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [eL] at h1
  have hadj_ne : poly2dGradZeroCLM.adjoint eL ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun w : Poly2dRKHS ↦ ⟪w, φ2d₁PolySection⟫_ℝ) h0
    rw [adjoint_inner_left, inner_zero_left, hB_φ1, real_inner_self_eq_norm_sq] at h1
    exact heL_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
  exact ⟨hnorm_sq, hgrad0, hB_φ1, hker_φ1, hker_ne, hL_ne,
    hardAnchoredLionsMinimizer_ne_zero poly2dKoopmanResidualCLM hη poly2dGradZeroCLM
      (hB_φ1.symm ▸ heL_ne),
    anchoredLionsMinimizer_ne_zero poly2dKoopmanResidualCLM poly2dGradZeroCLM hη hγc hadj_ne,
    (existsUnique_isMinOn_anchoredLionsObjective poly2dKoopmanResidualCLM poly2dGradZeroCLM eL
      hη hγc.le).2⟩
end Poly2dAnchoredLions

end Papers.arxiv_2603_06872
