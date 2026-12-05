/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald R. Coifman, Jacques Peyrière,
   "Blaschke products and unwinding in higher dimensions", arXiv:2603.07258,
   https://arxiv.org/abs/2603.07258. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07258.Defs

import PaperLib.Analysis.MvPolynomial.TorusGelfond.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Torus Boundary Symbols, Multiplication Operators, and Blaschke Subspaces on `H²_d`

This module constructs the `L∞(𝕋^d)` boundary symbols `P`, `1/P`, `P*/P` for `P ∈ 𝒫_d`, proves
invariance of `hardyTorusSubmodule d` under multiplication by `P`, `1/P`, and `P*/P` (via Cauchy's
theorem on coordinate slices of `𝔻^d`), defines the bounded multiplication operators
`polyMulOp`, `invPolyMulOp`, `blaschkeMulOp`, the normalized reproducing vector
`nu P • invPolyElem P`, and finite partial Blaschke products/subspaces.

## Main declarations

* `Papers.arxiv_2603_07258.polyBoundary`, `Papers.arxiv_2603_07258.invPolyBoundary`,
  `Papers.arxiv_2603_07258.blaschkeBoundary`, `Papers.arxiv_2603_07258.contToLinfty`:
  continuous boundary symbols on `𝕋^d` and their `L^∞(𝕋^d)` classes.
* `Papers.arxiv_2603_07258.polyBoundary_mul_mem_hardyTorusSubmodule`,
  `Papers.arxiv_2603_07258.invPolyBoundary_toLp_mem_hardyTorusSubmodule`,
  `Papers.arxiv_2603_07258.invPolyBoundary_mul_mem_hardyTorusSubmodule`,
  `Papers.arxiv_2603_07258.blaschkeBoundary_mul_mem_hardyTorusSubmodule`: invariance of the
  Hardy subspace under multiplication by `P`, `1/P`, and `P*/P`.
* `Papers.arxiv_2603_07258.hardyMulOp`, `Papers.arxiv_2603_07258.polyMulOp`,
  `Papers.arxiv_2603_07258.invPolyMulOp`, `Papers.arxiv_2603_07258.blaschkeMulOp`,
  `Papers.arxiv_2603_07258.invPolyElem`, `Papers.arxiv_2603_07258.nu`: Hardy multiplication
  operators, isometry of `blaschkeMulOp`, and `ν(P) = ‖P⁻¹‖⁻¹`.
* `Papers.arxiv_2603_07258.blaschkeSubspace`, `Papers.arxiv_2603_07258.partialBlaschkeFun`,
  `Papers.arxiv_2603_07258.normPartialBlaschkeFun`, `Papers.arxiv_2603_07258.partialBlaschkeOp`,
  `Papers.arxiv_2603_07258.partialBlaschkeSubspace`: invariant subspaces `(P*/P) H²_d` and
  partial Blaschke products `B_n`.

## Source correspondence

Corresponds to Section 2 ("Notation") and Section 3 ("Blaschke products") of `Blaschke-nD.tex`
(`arXiv:2603.07258`, lines 98–170).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2603_07258

private theorem isProb_volume (d : ℕ) :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance

/-- The continuous boundary function `θ ↦ P(toTorusPoint θ)` on `UnitAddTorus (Fin d)`. -/
noncomputable def polyBoundary {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    C(UnitAddTorus (Fin d), ℂ) :=
  MvPolynomial.toUnitAddTorus (Fin d) P

@[simp]
theorem polyBoundary_apply {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (θ : UnitAddTorus (Fin d)) :
    polyBoundary P θ = MvPolynomial.eval (toTorusPoint θ) P := by
  rw [polyBoundary, MvPolynomial.toUnitAddTorus_apply, toTorusPoint_eq_fun]

/-- The continuous boundary function `θ ↦ (P(toTorusPoint θ))⁻¹` for `P ∈ 𝒫_d`. -/
noncomputable def invPolyBoundary {d : ℕ} (P : AdmissiblePoly d) :
    C(UnitAddTorus (Fin d), ℂ) :=
  ⟨fun θ ↦ (polyBoundary P.poly θ)⁻¹,
    (polyBoundary P.poly).continuous.inv₀ fun θ ↦ by
      rw [polyBoundary_apply]
      exact P.no_zero_boundary (toTorusPoint θ) (toTorusPoint_mem_distinguishedBoundary θ)⟩

@[simp]
theorem invPolyBoundary_apply {d : ℕ} (P : AdmissiblePoly d) (θ : UnitAddTorus (Fin d)) :
    invPolyBoundary P θ = (MvPolynomial.eval (toTorusPoint θ) P.poly)⁻¹ := by
  change (polyBoundary P.poly θ)⁻¹ = _
  rw [polyBoundary_apply]

/-- The continuous boundary function `θ ↦ P*(toTorusPoint θ) / P(toTorusPoint θ)` for `P ∈ 𝒫_d`. -/
noncomputable def blaschkeBoundary {d : ℕ} (P : AdmissiblePoly d) :
    C(UnitAddTorus (Fin d), ℂ) :=
  polyBoundary (recipPoly P.poly) * invPolyBoundary P

@[simp]
theorem blaschkeBoundary_apply {d : ℕ} (P : AdmissiblePoly d) (θ : UnitAddTorus (Fin d)) :
    blaschkeBoundary P θ = blaschkeFun P (toTorusPoint θ) := by
  rw [blaschkeBoundary, ContinuousMap.mul_apply, polyBoundary_apply, invPolyBoundary_apply,
    blaschkeFun_def, div_eq_mul_inv]

/-- Any continuous function `u : C(UnitAddTorus (Fin d), ℂ)` gives an `L^∞` element. -/
noncomputable def contToLinfty {d : ℕ} (u : C(UnitAddTorus (Fin d), ℂ)) :
    Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin d))) :=
  have := isProb_volume d
  ContinuousMap.toLp (E := ℂ) ∞ volume ℂ u

theorem contToLinfty_ae {d : ℕ} (u : C(UnitAddTorus (Fin d), ℂ)) :
    (contToLinfty u : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] u := by
  have := isProb_volume d
  exact ContinuousMap.coeFn_toLp (p := ∞) (μ := (volume : Measure (UnitAddTorus (Fin d)))) u

/-- Multiplication by a polynomial `P` maps `hardyTorusSubmodule d` into itself. -/
theorem polyBoundary_mul_mem_hardyTorusSubmodule {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    {g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))} (hg : g ∈ hardyTorusSubmodule d) :
    MeasureTheory.Lp.multiplicationOperator (contToLinfty (polyBoundary P)) g ∈
      hardyTorusSubmodule d := by
  let M := MeasureTheory.Lp.multiplicationOperator
    (E := ℂ) (μ := (volume : Measure (UnitAddTorus (Fin d)))) (contToLinfty (polyBoundary P))
  change M g ∈ hardyTorusSubmodule d
  have hclosed : IsClosed ((hardyTorusSubmodule d).comap M.toLinearMap :
      Set (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))) :=
    (isClosed_hardyTorusSubmodule d).preimage M.continuous
  let spanSub : Submodule ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
    Submodule.span ℂ
      (Set.range fun α : Fin d →₀ ℕ ↦ mFourierLpVol (d := d) (finsuppToInt α))
  have hspan : spanSub ≤ (hardyTorusSubmodule d).comap M.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    change M (mFourierLpVol (d := d) (finsuppToInt α)) ∈ hardyTorusSubmodule d
    have hPsum : polyBoundary P = ∑ m ∈ P.support,
        P.coeff m • UnitAddTorus.mFourier (d := Fin d) (finsuppToInt m) := by
      conv_lhs => rw [polyBoundary, P.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [MvPolynomial.toUnitAddTorus_monomial, finsuppToInt_eq_fun]
    have hMeq : M (mFourierLpVol (d := d) (finsuppToInt α)) =
        ∑ m ∈ P.support, P.coeff m • mFourierLpVol (d := d) (finsuppToInt (m + α)) := by
      apply MeasureTheory.Lp.ext
      have hae1 := MeasureTheory.Lp.multiplicationOperator_ae (contToLinfty (polyBoundary P))
        (mFourierLpVol (d := d) (finsuppToInt α))
      have hae2 := contToLinfty_ae (polyBoundary P)
      have hae3 := coeFn_mFourierLpVol (d := d) (finsuppToInt α)
      have hsum_ae : ((∑ m ∈ P.support, P.coeff m •
          mFourierLpVol (d := d) (finsuppToInt (m + α)) :
            Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
          fun θ ↦ ∑ m ∈ P.support, P.coeff m *
            UnitAddTorus.mFourier (d := Fin d) (finsuppToInt (m + α)) θ := by
        induction P.support using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact Lp.coeFn_zero _ _ _
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards
            [Lp.coeFn_add
              (P.coeff a • mFourierLpVol (d := d) (finsuppToInt (a + α)))
              (∑ m ∈ s, P.coeff m • mFourierLpVol (d := d) (finsuppToInt (m + α))),
            Lp.coeFn_smul (E := ℂ) (p := 2) (μ := (volume : Measure (UnitAddTorus (Fin d))))
              (P.coeff a) (mFourierLpVol (d := d) (finsuppToInt (a + α))),
            coeFn_mFourierLpVol (d := d) (finsuppToInt (a + α)), ih]
            with θ hadd hsmul hfa hih
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hfa, hih,
            Finset.sum_insert ha]
      filter_upwards [hae1, hae2, hae3, hsum_ae] with θ h1 h2 h3 h4
      rw [h1, smul_eq_mul, h2, h3, h4, hPsum]
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [finsuppToInt_add, UnitAddTorus.mFourier_add, mul_assoc]
    rw [hMeq, hardyTorusSubmodule_eq_topologicalClosure]
    exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ <|
      Submodule.le_topologicalClosure _ <| Submodule.subset_span ⟨m + α, rfl⟩
  have hg' : g ∈ spanSub.topologicalClosure := by
    simpa [spanSub, hardyTorusSubmodule_eq_topologicalClosure] using hg
  exact Submodule.topologicalClosure_minimal spanSub hspan hclosed hg'

/-- The `L²(𝕋^d)` class of `1 / P` for `P ∈ 𝒫_d`. -/
noncomputable def invPolyBoundaryLp {d : ℕ} (P : AdmissiblePoly d) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  have := isProb_volume d
  ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ (invPolyBoundary P)

theorem coeFn_invPolyBoundaryLp {d : ℕ} (P : AdmissiblePoly d) :
    (invPolyBoundaryLp P : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] invPolyBoundary P := by
  have := isProb_volume d
  rw [invPolyBoundaryLp]
  exact ContinuousMap.coeFn_toLp (E := ℂ) (p := 2)
    (μ := (volume : Measure (UnitAddTorus (Fin d)))) (invPolyBoundary P)

/-- For `P ∈ 𝒫_d`, the inverse `1 / P` on `𝕋^d` belongs to `hardyTorusSubmodule d`. -/
theorem invPolyBoundary_toLp_mem_hardyTorusSubmodule {d : ℕ} (P : AdmissiblePoly d) :
    invPolyBoundaryLp P ∈ hardyTorusSubmodule d := by
  have := isProb_volume d
  have hcomp := isCompact_closedPolydiskSet d
  have hpos_dist : ∃ R : ℝ, 1 < R ∧
      ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ ≤ R) → MvPolynomial.eval z P.poly ≠ 0 := by
    let U : Set (Fin d → ℂ) := {z | MvPolynomial.eval z P.poly ≠ 0}
    have hU_open : IsOpen U := isOpen_ne.preimage (MvPolynomial.continuous_eval P.poly)
    have hsub : closedPolydiskSet d ⊆ U := fun z hz ↦ P.no_zero_closedPolydisk hz
    obtain ⟨δ, hδ, hthick⟩ := hcomp.exists_thickening_subset_open hU_open hsub
    refine ⟨1 + δ / 2, by linarith, fun z hz ↦ hthick ?_⟩
    rw [Metric.mem_thickening_iff]
    let w : Fin d → ℂ := fun i ↦ if ‖z i‖ ≤ 1 then z i else (‖z i‖⁻¹ : ℂ) * z i
    have hw : w ∈ closedPolydiskSet d := mem_closedPolydiskSet_iff.mpr fun i ↦ by
      by_cases hi : ‖z i‖ ≤ 1
      · simp [w, hi]
      · have hpos : 0 < ‖z i‖ := by linarith [norm_nonneg (z i)]
        simp [w, hi, inv_mul_cancel₀ hpos.ne']
    refine ⟨w, hw, ?_⟩
    rw [dist_pi_lt_iff hδ]
    intro i
    by_cases hi : ‖z i‖ ≤ 1
    · simpa [w, hi] using hδ
    · push Not at hi
      have hpos : 0 < ‖z i‖ := lt_trans zero_lt_one hi
      have hdiff : z i - w i = ((1 - ‖z i‖⁻¹ : ℝ) : ℂ) * z i := by
        simp only [w, not_le.mpr hi, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_inv]
        ring
      rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hi.le))]
      have hcalc : (1 - ‖z i‖⁻¹) * ‖z i‖ = ‖z i‖ - 1 := by
        rw [sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
      rw [hcalc]
      linarith [hz i]
  obtain ⟨R, hR1, hR_ne⟩ := hpos_dist
  rw [mem_hardyTorusSubmodule_iff]
  intro n ⟨i₀, hi₀⟩
  have hcoe_eq : UnitAddTorus.mFourierCoeff
      ((invPolyBoundaryLp P :
        Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : UnitAddTorus (Fin d) → ℂ) n =
      UnitAddTorus.mFourierCoeff (invPolyBoundary P) n := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_invPolyBoundaryLp P] with θ hθ
    rw [hθ]
  rw [hcoe_eq, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have h1D : ∀ (θ' : {j : Fin d // j ≠ i₀} → UnitAddCircle),
      ∫ t : UnitAddCircle,
        fourier (T := (1 : ℝ)) (-n i₀) t *
          (MvPolynomial.eval
            (Function.update (fun j ↦ if h : j = i₀ then 0 else fourier (1 : ℤ) (θ' ⟨j, h⟩))
              i₀ (fourier (1 : ℤ) t)) P.poly)⁻¹ ∂AddCircle.haarAddCircle = 0 := by
    intro θ'
    let w : Fin d → ℂ := fun j ↦
      if h : j = i₀ then 0 else fourier (T := (1 : ℝ)) (1 : ℤ) (θ' ⟨j, h⟩)
    let g : ℂ → ℂ := fun ζ ↦ (MvPolynomial.eval (Function.update w i₀ ζ) P.poly)⁻¹
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) := by
      refine DifferentiableOn.inv ?_ ?_
      · let p1 : Polynomial ℂ := MvPolynomial.aeval
          (Function.update (fun j ↦ Polynomial.C (w j)) i₀ Polynomial.X) P.poly
        have heq : (fun ζ ↦ MvPolynomial.eval (Function.update w i₀ ζ) P.poly) =
            fun ζ ↦ p1.eval ζ := by
          ext ζ
          have hhom : (Polynomial.evalRingHom ζ).comp
              (MvPolynomial.aeval
                (Function.update (fun j ↦ Polynomial.C (w j)) i₀ Polynomial.X)).toRingHom =
              MvPolynomial.eval (Function.update w i₀ ζ) := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp
            · intro j
              by_cases hj : j = i₀
              · subst hj; simp
              · simp [hj]
          exact (congrArg (fun φ ↦ φ P.poly) hhom).symm
        rw [heq]; exact p1.differentiable.differentiableOn
      · intro ζ hζ
        apply hR_ne
        intro j
        by_cases hj : j = i₀
        · subst hj
          simp only [Function.update_self]
          exact (by simpa [Metric.mem_ball] using hζ : ‖ζ‖ < R).le
        · simp only [Function.update_of_ne hj, w, dite_eq_right hj, fourier_one, Circle.norm_coe]
          exact hR1.le
    let k : ℕ := (-n i₀ - 1).toNat
    have hk : (-n i₀ : ℤ) = (k : ℤ) + 1 := by omega
    have hpow_diff : DifferentiableOn ℂ (fun ζ : ℂ ↦ ζ ^ k * g ζ) (Metric.ball (0 : ℂ) R) :=
      (differentiableOn_id.pow k).mul hg_diff
    have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R :=
      Metric.closedBall_subset_ball hR1
    have hcauchy : (∮ ζ in C((0 : ℂ), (1 : ℝ)), ζ ^ k * g ζ) = 0 :=
      Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one
        Set.countable_empty (hpow_diff.mono hsub).continuousOn fun ζ hζ ↦
        hpow_diff.differentiableAt
          (Metric.isOpen_ball.mem_nhds (hsub (Metric.ball_subset_closedBall hζ.1)))
    rw [circleIntegral] at hcauchy
    have hscale : ∫ t in (0 : ℝ)..1,
        fourier (T := (1 : ℝ)) (-n i₀) (t : UnitAddCircle) *
          g (fourier (T := (1 : ℝ)) (1 : ℤ) (t : UnitAddCircle)) = 0 := by
      have hconv_eq : ∀ t : ℝ,
          fourier (T := (1 : ℝ)) (-n i₀) (t : UnitAddCircle) *
            g (fourier (T := (1 : ℝ)) (1 : ℤ) (t : UnitAddCircle)) =
          (-Complex.I) * (deriv (circleMap 0 1) (2 * Real.pi * t) *
            ((circleMap 0 1 (2 * Real.pi * t)) ^ k * g (circleMap 0 1 (2 * Real.pi * t)))) := by
        intro t
        rw [fourier_coe_apply, fourier_coe_apply]
        simp only [Complex.ofReal_one, div_one, deriv_circleMap, circleMap, zero_add, one_mul,
          hk, Int.cast_add, Int.cast_natCast, Int.cast_one]
        have hexp1 : Complex.exp (2 * ↑Real.pi * Complex.I * (↑k + 1) * ↑t) =
            Complex.exp ((↑(2 * Real.pi * t) * Complex.I)) *
              (Complex.exp (↑(2 * Real.pi * t) * Complex.I)) ^ k := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1; push_cast; ring
        have hexp2 : Complex.exp (2 * ↑Real.pi * Complex.I * 1 * ↑t) =
            Complex.exp (↑(2 * Real.pi * t) * Complex.I) := by
          congr 1; push_cast; ring
        rw [hexp1, hexp2]
        have hi2 : -Complex.I * Complex.I = 1 := by simp
        linear_combination
          (Complex.exp (↑(2 * Real.pi * t) * Complex.I) ^ k *
            Complex.exp (↑(2 * Real.pi * t) * Complex.I) *
            g (Complex.exp (↑(2 * Real.pi * t) * Complex.I))) * hi2.symm
      simp_rw [hconv_eq, intervalIntegral.integral_const_mul]
      have hch := intervalIntegral.integral_comp_mul_left
        (f := fun θ : ℝ ↦ deriv (circleMap 0 1) θ *
          ((circleMap 0 1 θ) ^ k * g (circleMap 0 1 θ)))
        (a := (0 : ℝ)) (b := 1) (c := 2 * Real.pi)
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      simp only [mul_zero, mul_one] at hch
      have hzero : ∫ θ in (0 : ℝ)..2 * Real.pi,
          deriv (circleMap 0 1) θ * ((circleMap 0 1 θ) ^ k * g (circleMap 0 1 θ)) = 0 := by
        simpa [smul_eq_mul] using hcauchy
      have hch' : ∫ t in (0 : ℝ)..1,
          deriv (circleMap 0 1) (2 * Real.pi * t) *
            ((circleMap 0 1 (2 * Real.pi * t)) ^ k * g (circleMap 0 1 (2 * Real.pi * t))) = 0 := by
        rw [hch h2pi, hzero, smul_zero]
      rw [hch', mul_zero]
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
    have hper := AddCircle.integral_preimage (T := (1 : ℝ)) (t := (0 : ℝ))
      (fun t : UnitAddCircle ↦
        fourier (T := (1 : ℝ)) (-n i₀) t * g (fourier (T := (1 : ℝ)) (1 : ℤ) t))
    rw [← hper, zero_add, ← intervalIntegral.integral_of_le zero_le_one]
    exact hscale
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ UnitAddCircle) (fun j ↦ j = i₀)
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin d ↦ AddCircle.haarAddCircle (T := (1 : ℝ))) (fun j ↦ j = i₀)
  let e1 : ({j : Fin d // j = i₀} → UnitAddCircle) ≃ᵐ UnitAddCircle :=
    MeasurableEquiv.funUnique {j : Fin d // j = i₀} UnitAddCircle
  have hmp1 := MeasureTheory.measurePreserving_funUnique
    (AddCircle.haarAddCircle (T := (1 : ℝ))) {j : Fin d // j = i₀}
  have hpi_eq : @Measure.pi {j : Fin d // j = i₀} (fun _ ↦ UnitAddCircle)
      (Subtype.fintype fun j ↦ j = i₀) _ (fun _ ↦ AddCircle.haarAddCircle (T := (1 : ℝ))) =
      @Measure.pi {j : Fin d // j = i₀} (fun _ ↦ UnitAddCircle)
      (Fintype.subtypeEq i₀) _ (fun _ ↦ AddCircle.haarAddCircle (T := (1 : ℝ))) := by
    congr 1; exact Subsingleton.elim _ _
  let E := e.trans (e1.prodCongr (MeasurableEquiv.refl _))
  have hmpE : MeasurePreserving E
      (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle (T := (1 : ℝ)))
      ((AddCircle.haarAddCircle (T := (1 : ℝ))).prod
        (Measure.pi fun _ : {j : Fin d // j ≠ i₀} ↦ AddCircle.haarAddCircle (T := (1 : ℝ)))) := by
    have hmp' : MeasurePreserving e
        (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle (T := (1 : ℝ)))
        ((@Measure.pi {j : Fin d // j = i₀} (fun _ ↦ UnitAddCircle)
          (Fintype.subtypeEq i₀) _ (fun _ ↦ AddCircle.haarAddCircle (T := (1 : ℝ)))).prod
          (Measure.pi fun _ : {j : Fin d // j ≠ i₀} ↦ AddCircle.haarAddCircle (T := (1 : ℝ)))) :=
      hpi_eq ▸ hmp
    exact (hmp1.prod (MeasurePreserving.id _)).comp hmp'
  let F : UnitAddTorus (Fin d) → ℂ := fun θ ↦
    UnitAddTorus.mFourier (-n) θ • invPolyBoundary P θ
  have hF_int : Integrable (fun p : UnitAddCircle × ({j : Fin d // j ≠ i₀} → UnitAddCircle) ↦
      F (E.symm p))
      ((AddCircle.haarAddCircle (T := (1 : ℝ))).prod
        (Measure.pi fun _ : {j : Fin d // j ≠ i₀} ↦ AddCircle.haarAddCircle (T := (1 : ℝ)))) := by
    have hF_cont : Continuous F :=
      (UnitAddTorus.mFourier (-n)).continuous.smul (invPolyBoundary P).continuous
    have hF_int0 : Integrable F
        (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle (T := (1 : ℝ))) :=
      hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact hmpE.symm.integrable_comp_emb E.symm.measurableEmbedding |>.mpr hF_int0
  have hchange : ∫ θ, F θ ∂(Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle (T := (1 : ℝ))) =
      ∫ p, F (E.symm p) ∂((AddCircle.haarAddCircle (T := (1 : ℝ))).prod
        (Measure.pi fun _ : {j : Fin d // j ≠ i₀} ↦ AddCircle.haarAddCircle (T := (1 : ℝ)))) :=
    (hmpE.symm.integral_comp' (g := F)).symm
  change ∫ θ, F θ ∂(Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle (T := (1 : ℝ))) = 0
  rw [hchange, MeasureTheory.integral_prod_symm _ hF_int]
  refine MeasureTheory.integral_eq_zero_of_ae (Eventually.of_forall fun θ' ↦ ?_)
  let C : ℂ := ∏ j : {j : Fin d // j ≠ i₀}, fourier (T := (1 : ℝ)) (-n j.1) (θ' j)
  have hfact' : ∀ t : UnitAddCircle,
      F (E.symm (t, θ')) =
        C * (fourier (T := (1 : ℝ)) (-n i₀) t *
          (MvPolynomial.eval
            (Function.update (fun j ↦ if h : j = i₀ then 0 else fourier (1 : ℤ) (θ' ⟨j, h⟩))
              i₀ (fourier (1 : ℤ) t)) P.poly)⁻¹) := fun t ↦ by
    have hEsymm : ∀ j : Fin d, E.symm (t, θ') j =
        if h : j = i₀ then t else θ' ⟨j, h⟩ := fun j ↦ by
      change (MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : Fin d ↦ UnitAddCircle) (fun j ↦ j = i₀)).symm (e1.symm t, θ') j = _
      by_cases hj : j = i₀
      · simp [hj, e1, MeasurableEquiv.piEquivPiSubtypeProd]
      · simp [hj, MeasurableEquiv.piEquivPiSubtypeProd]
    have hmF : UnitAddTorus.mFourier (-n) (E.symm (t, θ')) =
        C * fourier (T := (1 : ℝ)) (-n i₀) t := by
      change (∏ j : Fin d, fourier (T := (1 : ℝ)) ((-n) j) (E.symm (t, θ') j)) = _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), mul_comm]
      congr 1
      · rw [Finset.prod_subtype (Finset.univ.erase i₀) (p := fun j ↦ j ≠ i₀)
            (fun j ↦ by simp)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [Pi.neg_apply, hEsymm j.1, dite_eq_right j.2]
      · simp only [Pi.neg_apply, hEsymm i₀, dite_true]
    have hpt : toTorusPoint (E.symm (t, θ')) =
        Function.update (fun j ↦ if h : j = i₀ then 0 else fourier (1 : ℤ) (θ' ⟨j, h⟩))
          i₀ (fourier (1 : ℤ) t) := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [toTorusPoint_apply, hEsymm]
      · simp [toTorusPoint_apply, hEsymm j, hj]
    simp only [F, smul_eq_mul, invPolyBoundary_apply, hmF, hpt, mul_assoc]
  change (∫ t : UnitAddCircle, F (E.symm (t, θ')) ∂AddCircle.haarAddCircle) = 0
  simp_rw [hfact', MeasureTheory.integral_const_mul, h1D θ', mul_zero]

/-- Multiplication by `1 / P` maps `hardyTorusSubmodule d` into itself for `P ∈ 𝒫_d`. -/
theorem invPolyBoundary_mul_mem_hardyTorusSubmodule {d : ℕ} (P : AdmissiblePoly d)
    {g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))} (hg : g ∈ hardyTorusSubmodule d) :
    MeasureTheory.Lp.multiplicationOperator (contToLinfty (invPolyBoundary P)) g ∈
      hardyTorusSubmodule d := by
  have := isProb_volume d
  let M := MeasureTheory.Lp.multiplicationOperator
    (E := ℂ) (μ := (volume : Measure (UnitAddTorus (Fin d)))) (contToLinfty (invPolyBoundary P))
  change M g ∈ hardyTorusSubmodule d
  have hclosed : IsClosed ((hardyTorusSubmodule d).comap M.toLinearMap :
      Set (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))) :=
    (isClosed_hardyTorusSubmodule d).preimage M.continuous
  let spanSub : Submodule ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
    Submodule.span ℂ
      (Set.range fun α : Fin d →₀ ℕ ↦ mFourierLpVol (d := d) (finsuppToInt α))
  have hspan : spanSub ≤ (hardyTorusSubmodule d).comap M.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    change M (mFourierLpVol (d := d) (finsuppToInt α)) ∈ hardyTorusSubmodule d
    have hcomm : M (mFourierLpVol (d := d) (finsuppToInt α)) =
        MeasureTheory.Lp.multiplicationOperator
          (contToLinfty (polyBoundary (MvPolynomial.monomial α (1 : ℂ))))
          (invPolyBoundaryLp P) := by
      apply MeasureTheory.Lp.ext
      filter_upwards
        [MeasureTheory.Lp.multiplicationOperator_ae
          (contToLinfty (invPolyBoundary P)) (mFourierLpVol (d := d) (finsuppToInt α)),
        MeasureTheory.Lp.multiplicationOperator_ae
          (contToLinfty (polyBoundary (MvPolynomial.monomial α (1 : ℂ))))
          (invPolyBoundaryLp P),
        contToLinfty_ae (invPolyBoundary P),
        contToLinfty_ae (polyBoundary (MvPolynomial.monomial α (1 : ℂ))),
        coeFn_mFourierLpVol (d := d) (finsuppToInt α),
        coeFn_invPolyBoundaryLp P] with θ h1 h2 h3 h4 h5 h6
      rw [h1, h2, smul_eq_mul, smul_eq_mul, h3, h4, h5, h6]
      have hm : polyBoundary (MvPolynomial.monomial α (1 : ℂ)) θ =
          UnitAddTorus.mFourier (d := Fin d) (finsuppToInt α) θ := by
        rw [polyBoundary, MvPolynomial.toUnitAddTorus_monomial, finsuppToInt_eq_fun, one_smul]
      rw [hm, mul_comm]
    rw [hcomm]
    exact polyBoundary_mul_mem_hardyTorusSubmodule (MvPolynomial.monomial α 1)
      (invPolyBoundary_toLp_mem_hardyTorusSubmodule P)
  have hg' : g ∈ spanSub.topologicalClosure := by
    simpa [spanSub, hardyTorusSubmodule_eq_topologicalClosure] using hg
  exact Submodule.topologicalClosure_minimal spanSub hspan hclosed hg'

/-- Multiplication by `blaschkeBoundary P` preserves `hardyTorusSubmodule d`. -/
theorem blaschkeBoundary_mul_mem_hardyTorusSubmodule {d : ℕ} (P : AdmissiblePoly d)
    {g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))} (hg : g ∈ hardyTorusSubmodule d) :
    MeasureTheory.Lp.multiplicationOperator (contToLinfty (blaschkeBoundary P)) g ∈
      hardyTorusSubmodule d := by
  have hcomp : MeasureTheory.Lp.multiplicationOperator (E := ℂ)
      (contToLinfty (blaschkeBoundary P)) =
      MeasureTheory.Lp.multiplicationOperator (contToLinfty (polyBoundary (recipPoly P.poly))) ∘L
        MeasureTheory.Lp.multiplicationOperator (contToLinfty (invPolyBoundary P)) := by
    rw [MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator]
    congr 1
    apply MeasureTheory.Lp.ext
    filter_upwards [contToLinfty_ae (blaschkeBoundary P),
      Lp.coeFn_mul (contToLinfty (polyBoundary (recipPoly P.poly)))
        (contToLinfty (invPolyBoundary P)),
      contToLinfty_ae (polyBoundary (recipPoly P.poly)),
      contToLinfty_ae (invPolyBoundary P)] with θ h1 h2 h3 h4
    rw [h1, h2, Pi.mul_apply, h3, h4]
    rfl
  rw [hcomp, ContinuousLinearMap.comp_apply]
  exact polyBoundary_mul_mem_hardyTorusSubmodule (recipPoly P.poly)
    (invPolyBoundary_mul_mem_hardyTorusSubmodule P hg)

/-- General helper constructing a multiplication operator on `HardyPolydisk d` from a continuous
boundary symbol `u ∈ C(𝕋^d, ℂ)` preserving `hardyTorusSubmodule d`. -/
noncomputable def hardyMulOp {d : ℕ} (u : C(UnitAddTorus (Fin d), ℂ))
    (hu : ∀ g ∈ hardyTorusSubmodule d,
      MeasureTheory.Lp.multiplicationOperator (contToLinfty u) g ∈ hardyTorusSubmodule d) :
    HardyPolydisk d →L[ℂ] HardyPolydisk d :=
  let M := MeasureTheory.Lp.multiplicationOperator
    (E := ℂ) (μ := (volume : Measure (UnitAddTorus (Fin d)))) (contToLinfty u)
  let Mres : hardyTorusSubmodule d →L[ℂ] hardyTorusSubmodule d :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ⟨M g.1, hu g.1 g.2⟩
        map_add' := fun g₁ g₂ ↦ Subtype.ext (map_add M g₁.1 g₂.1)
        map_smul' := fun c g ↦ Subtype.ext (map_smul M c g.1) }
      ‖M‖ (fun g ↦ M.le_opNorm g.1)
  (hardyTorusEquiv d).symm.toLinearIsometry.toContinuousLinearMap ∘L
    Mres ∘L (hardyTorusEquiv d).toLinearIsometry.toContinuousLinearMap

theorem toTorusL2_hardyMulOp {d : ℕ} (u : C(UnitAddTorus (Fin d), ℂ))
    (hu : ∀ g ∈ hardyTorusSubmodule d,
      MeasureTheory.Lp.multiplicationOperator (contToLinfty u) g ∈ hardyTorusSubmodule d)
    (f : HardyPolydisk d) :
    toTorusL2 d (hardyMulOp u hu f) =
      MeasureTheory.Lp.multiplicationOperator (contToLinfty u) (toTorusL2 d f) := by
  rw [← coe_hardyTorusEquiv_apply, hardyMulOp]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  change MeasureTheory.Lp.multiplicationOperator (contToLinfty u)
      ((hardyTorusEquiv d f : hardyTorusSubmodule d) :
        Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) =
    MeasureTheory.Lp.multiplicationOperator (contToLinfty u) (toTorusL2 d f)
  rw [coe_hardyTorusEquiv_apply]

/-- Multiplication operator `f ↦ P · f` on `H²_d`. -/
noncomputable def polyMulOp {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    HardyPolydisk d →L[ℂ] HardyPolydisk d :=
  hardyMulOp (polyBoundary P) (fun _ hg ↦ polyBoundary_mul_mem_hardyTorusSubmodule P hg)

/-- Multiplication operator `f ↦ f / P` on `H²_d` for `P ∈ 𝒫_d`. -/
noncomputable def invPolyMulOp {d : ℕ} (P : AdmissiblePoly d) :
    HardyPolydisk d →L[ℂ] HardyPolydisk d :=
  hardyMulOp (invPolyBoundary P) (fun _ hg ↦ invPolyBoundary_mul_mem_hardyTorusSubmodule P hg)

/-- Multiplication operator `f ↦ (P*/P) · f` on `H²_d` for `P ∈ 𝒫_d`. -/
noncomputable def blaschkeMulOp {d : ℕ} (P : AdmissiblePoly d) :
    HardyPolydisk d →L[ℂ] HardyPolydisk d :=
  hardyMulOp (blaschkeBoundary P) (fun _ hg ↦ blaschkeBoundary_mul_mem_hardyTorusSubmodule P hg)

/-- The element `1 / P ∈ H²_d` for `P ∈ 𝒫_d`. -/
noncomputable def invPolyElem {d : ℕ} (P : AdmissiblePoly d) : HardyPolydisk d :=
  invPolyMulOp P (HardyMultidisk.constVec (Fin d) 1)

/-- The normalization factor `ν(P) = ‖P⁻¹‖⁻¹` (Section 2). -/
noncomputable def nu {d : ℕ} (P : AdmissiblePoly d) : ℝ :=
  ‖invPolyElem P‖⁻¹

theorem toTorusL2_polyMulOp {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (f : HardyPolydisk d) :
    toTorusL2 d (polyMulOp P f) =
      MeasureTheory.Lp.multiplicationOperator (contToLinfty (polyBoundary P)) (toTorusL2 d f) :=
  toTorusL2_hardyMulOp _ _ f

theorem toTorusL2_invPolyMulOp {d : ℕ} (P : AdmissiblePoly d) (f : HardyPolydisk d) :
    toTorusL2 d (invPolyMulOp P f) =
      MeasureTheory.Lp.multiplicationOperator (contToLinfty (invPolyBoundary P)) (toTorusL2 d f) :=
  toTorusL2_hardyMulOp _ _ f

theorem toTorusL2_blaschkeMulOp {d : ℕ} (P : AdmissiblePoly d) (f : HardyPolydisk d) :
    toTorusL2 d (blaschkeMulOp P f) =
      MeasureTheory.Lp.multiplicationOperator (contToLinfty (blaschkeBoundary P)) (toTorusL2 d f) :=
  toTorusL2_hardyMulOp _ _ f

theorem polyMulOp_comp_invPolyMulOp {d : ℕ} (P : AdmissiblePoly d) :
    polyMulOp P.poly ∘L invPolyMulOp P = ContinuousLinearMap.id ℂ (HardyPolydisk d) := by
  refine ContinuousLinearMap.ext fun f ↦ (toTorusL2 d).injective ?_
  rw [ContinuousLinearMap.comp_apply, toTorusL2_polyMulOp, toTorusL2_invPolyMulOp,
    ← ContinuousLinearMap.comp_apply,
    MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator]
  have hone : contToLinfty (polyBoundary P.poly) * contToLinfty (invPolyBoundary P) =ᵐ[volume]
      fun _ ↦ (1 : ℂ) := by
    filter_upwards [Lp.coeFn_mul (contToLinfty (polyBoundary P.poly))
        (contToLinfty (invPolyBoundary P)),
      contToLinfty_ae (polyBoundary P.poly), contToLinfty_ae (invPolyBoundary P)] with θ h1 h2 h3
    rw [h1, Pi.mul_apply, h2, h3, polyBoundary_apply, invPolyBoundary_apply]
    exact mul_inv_cancel₀
      (P.no_zero_boundary (toTorusPoint θ) (toTorusPoint_mem_distinguishedBoundary θ))
  rw [MeasureTheory.Lp.multiplicationOperator_of_ae_eq_const hone]
  simp

theorem invPolyMulOp_comp_polyMulOp {d : ℕ} (P : AdmissiblePoly d) :
    invPolyMulOp P ∘L polyMulOp P.poly = ContinuousLinearMap.id ℂ (HardyPolydisk d) := by
  refine ContinuousLinearMap.ext fun f ↦ (toTorusL2 d).injective ?_
  rw [ContinuousLinearMap.comp_apply, toTorusL2_invPolyMulOp, toTorusL2_polyMulOp,
    ← ContinuousLinearMap.comp_apply,
    MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator]
  have hone : contToLinfty (invPolyBoundary P) * contToLinfty (polyBoundary P.poly) =ᵐ[volume]
      fun _ ↦ (1 : ℂ) := by
    filter_upwards [Lp.coeFn_mul (contToLinfty (invPolyBoundary P))
        (contToLinfty (polyBoundary P.poly)),
      contToLinfty_ae (invPolyBoundary P), contToLinfty_ae (polyBoundary P.poly)] with θ h1 h2 h3
    rw [h1, Pi.mul_apply, h2, h3, polyBoundary_apply, invPolyBoundary_apply]
    exact inv_mul_cancel₀
      (P.no_zero_boundary (toTorusPoint θ) (toTorusPoint_mem_distinguishedBoundary θ))
  rw [MeasureTheory.Lp.multiplicationOperator_of_ae_eq_const hone]
  simp

theorem blaschkeMulOp_eq_comp {d : ℕ} (P : AdmissiblePoly d) :
    blaschkeMulOp P = polyMulOp (recipPoly P.poly) ∘L invPolyMulOp P := by
  refine ContinuousLinearMap.ext fun f ↦ (toTorusL2 d).injective ?_
  rw [toTorusL2_blaschkeMulOp, ContinuousLinearMap.comp_apply, toTorusL2_polyMulOp,
    toTorusL2_invPolyMulOp, ← ContinuousLinearMap.comp_apply,
    MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator]
  have heq : contToLinfty (blaschkeBoundary P) =
      contToLinfty (polyBoundary (recipPoly P.poly)) * contToLinfty (invPolyBoundary P) := by
    apply MeasureTheory.Lp.ext
    filter_upwards [contToLinfty_ae (blaschkeBoundary P),
      Lp.coeFn_mul (contToLinfty (polyBoundary (recipPoly P.poly)))
        (contToLinfty (invPolyBoundary P)),
      contToLinfty_ae (polyBoundary (recipPoly P.poly)),
      contToLinfty_ae (invPolyBoundary P)] with θ h1 h2 h3 h4
    rw [h1, h2, Pi.mul_apply, h3, h4]; rfl
  rw [heq]

theorem blaschkeMulOp_isometry {d : ℕ} (P : AdmissiblePoly d) :
    Isometry (blaschkeMulOp P) := by
  refine AddMonoidHomClass.isometry_of_norm (blaschkeMulOp P) fun f ↦ ?_
  rw [← (toTorusL2 d).norm_map (blaschkeMulOp P f), toTorusL2_blaschkeMulOp,
    MeasureTheory.Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one,
    (toTorusL2 d).norm_map]
  filter_upwards [contToLinfty_ae (blaschkeBoundary P)] with θ hθ
  rw [hθ, blaschkeBoundary_apply]
  exact norm_blaschkeFun_on_distinguishedBoundary P (toTorusPoint_mem_distinguishedBoundary θ)

theorem inner_blaschkeMulOp {d : ℕ} (P : AdmissiblePoly d) (f g : HardyPolydisk d) :
    ⟪blaschkeMulOp P f, blaschkeMulOp P g⟫_ℂ = ⟪f, g⟫_ℂ := by
  let L : HardyPolydisk d →ₗᵢ[ℂ] HardyPolydisk d :=
    { toLinearMap := (blaschkeMulOp P).toLinearMap
      norm_map' := fun x ↦ (blaschkeMulOp_isometry P).norm_map_of_map_zero (map_zero _) x }
  exact L.inner_map_map f g

/-- Pointwise evaluation of `polyMulOp P f` on `𝔻^d` equals `P(z) * f(z)`. -/
theorem evalPolydisk_polyMulOp {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (f : HardyPolydisk d)
    {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk (polyMulOp P f) z = MvPolynomial.eval z P * evalPolydisk f z := by
  have hz' := toMultidiskAmbient_mem_multidisk_iff.mpr hz
  have hclm : HardyMultidisk.evalAt (E := ℂ) (toMultidiskAmbient z) hz' ∘L polyMulOp P =
      MvPolynomial.eval z P • HardyMultidisk.evalAt (E := ℂ) (toMultidiskAmbient z) hz' := by
    refine ContinuousLinearMap.ext_on HardyMultidisk.dense_span_monomialVec ?_
    rintro _ ⟨α, c, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      HardyMultidisk.evalAt_monomialVec, smul_eq_mul]
    have hmul : polyMulOp P (HardyMultidisk.monomialVec (Fin d) α c) =
        ∑ m ∈ P.support, HardyMultidisk.monomialVec (Fin d) (m + α) (P.coeff m * c) := by
      apply (toTorusL2 d).injective
      rw [toTorusL2_polyMulOp, toTorusL2_monomialVec, map_sum]
      apply MeasureTheory.Lp.ext
      have hPsum : polyBoundary P = ∑ m ∈ P.support,
          P.coeff m • UnitAddTorus.mFourier (d := Fin d) (finsuppToInt m) := by
        conv_lhs => rw [polyBoundary, P.as_sum, map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [MvPolynomial.toUnitAddTorus_monomial, finsuppToInt_eq_fun]
      have hsum_ae : ((∑ m ∈ P.support,
          toTorusL2 d (HardyMultidisk.monomialVec (Fin d) (m + α) (P.coeff m * c)) :
            Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
          fun θ ↦ ∑ m ∈ P.support, (P.coeff m * c) *
            UnitAddTorus.mFourier (d := Fin d) (finsuppToInt (m + α)) θ := by
        induction P.support using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact Lp.coeFn_zero _ _ _
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, toTorusL2_monomialVec]
          filter_upwards
            [Lp.coeFn_add
              ((P.coeff a * c) • mFourierLpVol (d := d) (finsuppToInt (a + α)))
              (∑ m ∈ s, toTorusL2 d (HardyMultidisk.monomialVec (Fin d) (m + α) (P.coeff m * c))),
            Lp.coeFn_smul (E := ℂ) (p := 2) (μ := (volume : Measure (UnitAddTorus (Fin d))))
              (P.coeff a * c) (mFourierLpVol (d := d) (finsuppToInt (a + α))),
            coeFn_mFourierLpVol (d := d) (finsuppToInt (a + α)), ih]
            with θ hadd hsmul hfa hih
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hfa, hih,
            Finset.sum_insert ha]
      filter_upwards
        [MeasureTheory.Lp.multiplicationOperator_ae
          (contToLinfty (polyBoundary P)) (c • mFourierLpVol (d := d) (finsuppToInt α)),
        contToLinfty_ae (polyBoundary P),
        Lp.coeFn_smul (E := ℂ) (p := 2) (μ := (volume : Measure (UnitAddTorus (Fin d))))
          c (mFourierLpVol (d := d) (finsuppToInt α)),
        coeFn_mFourierLpVol (d := d) (finsuppToInt α), hsum_ae]
        with θ h1 h2 h3 h4 h5
      rw [h1, smul_eq_mul, h2, h3, Pi.smul_apply, smul_eq_mul, h4, h5, hPsum]
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [finsuppToInt_add, UnitAddTorus.mFourier_add]; ring
    rw [hmul, map_sum]
    simp_rw [HardyMultidisk.evalAt_monomialVec, smul_eq_mul, HardyMultidisk.monomialEval_add]
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [HardyMultidisk.monomialEval_def]
    simp only [toMultidiskAmbient_apply]
    have hprod_eq : (∏ x ∈ m.support, z x ^ m x) = ∏ i : Fin d, z i ^ m i :=
      Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [hprod_eq]; ring
  rw [evalPolydisk_of_mem _ hz, evalPolydisk_of_mem _ hz]
  exact congrArg (fun T : HardyPolydisk d →L[ℂ] ℂ ↦ T f) hclm

theorem evalPolydisk_invPolyMulOp {d : ℕ} (P : AdmissiblePoly d) (f : HardyPolydisk d)
    {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk (invPolyMulOp P f) z = evalPolydisk f z / MvPolynomial.eval z P.poly := by
  have h1 : evalPolydisk (polyMulOp P.poly (invPolyMulOp P f)) z = evalPolydisk f z := by
    have hcomp := congrArg (fun T : HardyPolydisk d →L[ℂ] HardyPolydisk d ↦ T f)
      (polyMulOp_comp_invPolyMulOp P)
    simpa using congrArg (fun g ↦ evalPolydisk g z) hcomp
  rw [evalPolydisk_polyMulOp P.poly _ hz] at h1
  exact eq_div_of_mul_eq (P.no_zero_polydisk z hz) ((mul_comm _ _).trans h1)

theorem evalPolydisk_blaschkeMulOp {d : ℕ} (P : AdmissiblePoly d) (f : HardyPolydisk d)
    {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk (blaschkeMulOp P f) z = blaschkeFun P z * evalPolydisk f z := by
  rw [blaschkeMulOp_eq_comp, ContinuousLinearMap.comp_apply,
    evalPolydisk_polyMulOp _ _ hz, evalPolydisk_invPolyMulOp P f hz, blaschkeFun_def]
  ring

theorem invPolyElem_def {d : ℕ} (P : AdmissiblePoly d) :
    invPolyElem P = invPolyMulOp P (HardyMultidisk.constVec (Fin d) 1) := by
  rw [invPolyElem]

theorem nu_def {d : ℕ} (P : AdmissiblePoly d) :
    nu P = ‖invPolyElem P‖⁻¹ := by
  rw [nu]

theorem evalPolydisk_invPolyElem {d : ℕ} (P : AdmissiblePoly d)
    {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk (invPolyElem P) z = (MvPolynomial.eval z P.poly)⁻¹ := by
  rw [invPolyElem, evalPolydisk_invPolyMulOp P _ hz, evalPolydisk_of_mem _ hz,
    HardyMultidisk.evalAt_constVec, one_div]

theorem invPolyElem_ne_zero {d : ℕ} (P : AdmissiblePoly d) : invPolyElem P ≠ 0 := by
  intro h0
  have h := congrArg (fun f ↦ evalPolydisk f 0) h0
  rw [evalPolydisk_invPolyElem P (zero_mem_polydiskSet d), evalPolydisk_zero_point] at h
  exact inv_ne_zero P.eval_zero_ne_zero (by simpa using h)

theorem nu_pos {d : ℕ} (P : AdmissiblePoly d) : 0 < nu P :=
  inv_pos.mpr (norm_pos_iff.mpr (invPolyElem_ne_zero P))

@[simp]
theorem norm_nu_smul_invPolyElem {d : ℕ} (P : AdmissiblePoly d) :
    ‖nu P • invPolyElem P‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (nu_pos P).le, nu,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (invPolyElem_ne_zero P))]

theorem norm_coe_nu_smul_invPolyElem {d : ℕ} (P : AdmissiblePoly d) :
    ‖(nu P : ℂ) • invPolyElem P‖ = 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (nu_pos P).le, nu,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (invPolyElem_ne_zero P))]

/-! ### Shift-invariant subspaces `B H²_d` and partial Blaschke products -/

/-- The closed invariant subspace `(P*/P) H²_d = range (blaschkeMulOp P)`. -/
noncomputable def blaschkeSubspace {d : ℕ} (P : AdmissiblePoly d) :
    Submodule ℂ (HardyPolydisk d) :=
  LinearMap.range (blaschkeMulOp P).toLinearMap

@[simp]
theorem mem_blaschkeSubspace_iff {d : ℕ} (P : AdmissiblePoly d) (f : HardyPolydisk d) :
    f ∈ blaschkeSubspace P ↔ ∃ g : HardyPolydisk d, blaschkeMulOp P g = f := by
  rw [blaschkeSubspace]; rfl

theorem blaschkeMulOp_mem_blaschkeSubspace {d : ℕ} (P : AdmissiblePoly d) (g : HardyPolydisk d) :
    blaschkeMulOp P g ∈ blaschkeSubspace P :=
  (mem_blaschkeSubspace_iff P _).mpr ⟨g, rfl⟩

theorem isClosed_blaschkeSubspace {d : ℕ} (P : AdmissiblePoly d) :
    IsClosed (blaschkeSubspace P : Set (HardyPolydisk d)) :=
  (blaschkeMulOp_isometry P).isClosedEmbedding.isClosed_range

/-- Finite partial Blaschke product `B_n(z) = ∏_{j < n} (P_j*(z) / P_j(z))`. -/
noncomputable def partialBlaschkeFun {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ)
    (z : Fin d → ℂ) : ℂ :=
  ∏ j ∈ Finset.range n, blaschkeFun (P j) z

/-- Normalized finite partial Blaschke product `∏_{j < n} β(P_j) (P_j*(z) / P_j(z))`. -/
noncomputable def normPartialBlaschkeFun {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ)
    (z : Fin d → ℂ) : ℂ :=
  ∏ j ∈ Finset.range n, (beta (P j) * blaschkeFun (P j) z)

theorem partialBlaschkeFun_def {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ) (z : Fin d → ℂ) :
    partialBlaschkeFun P n z = ∏ j ∈ Finset.range n, blaschkeFun (P j) z := by
  rw [partialBlaschkeFun]

theorem normPartialBlaschkeFun_def {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ) (z : Fin d → ℂ) :
    normPartialBlaschkeFun P n z = ∏ j ∈ Finset.range n, (beta (P j) * blaschkeFun (P j) z) := by
  rw [normPartialBlaschkeFun]

/-- Partial Blaschke multiplication operator `M_{B_n}` on `H²_d` defined inductively by
`M_{B_0} = id`, `M_{B_{n+1}} = M_{B_n} ∘ M_{P_n*/P_n}`. -/
noncomputable def partialBlaschkeOp {d : ℕ} (P : ℕ → AdmissiblePoly d) :
    ℕ → (HardyPolydisk d →L[ℂ] HardyPolydisk d)
  | 0 => ContinuousLinearMap.id ℂ (HardyPolydisk d)
  | n + 1 => partialBlaschkeOp P n ∘L blaschkeMulOp (P n)

/-- The closed subspace `B_n H²_d = range (partialBlaschkeOp P n)`. -/
noncomputable def partialBlaschkeSubspace {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ) :
    Submodule ℂ (HardyPolydisk d) :=
  LinearMap.range (partialBlaschkeOp P n).toLinearMap

@[simp]
theorem mem_partialBlaschkeSubspace_iff {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ)
    (f : HardyPolydisk d) :
    f ∈ partialBlaschkeSubspace P n ↔ ∃ g : HardyPolydisk d, partialBlaschkeOp P n g = f := by
  rw [partialBlaschkeSubspace]; rfl

@[simp]
theorem partialBlaschkeFun_zero {d : ℕ} (P : ℕ → AdmissiblePoly d) (z : Fin d → ℂ) :
    partialBlaschkeFun P 0 z = 1 := by
  simp [partialBlaschkeFun]

theorem partialBlaschkeFun_succ {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ) (z : Fin d → ℂ) :
    partialBlaschkeFun P (n + 1) z = partialBlaschkeFun P n z * blaschkeFun (P n) z :=
  Finset.prod_range_succ _ n

@[simp]
theorem normPartialBlaschkeFun_zero {d : ℕ} (P : ℕ → AdmissiblePoly d) (z : Fin d → ℂ) :
    normPartialBlaschkeFun P 0 z = 1 := by
  simp [normPartialBlaschkeFun]

theorem normPartialBlaschkeFun_succ {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ) (z : Fin d → ℂ) :
    normPartialBlaschkeFun P (n + 1) z =
      normPartialBlaschkeFun P n z * (beta (P n) * blaschkeFun (P n) z) :=
  Finset.prod_range_succ _ n

theorem normPartialBlaschkeFun_apply_zero {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ) :
    normPartialBlaschkeFun P n 0 = ∏ j ∈ Finset.range n, (‖alpha (P j)‖ : ℂ) := by
  simp [normPartialBlaschkeFun, beta_mul_alpha]

@[simp]
theorem partialBlaschkeOp_zero {d : ℕ} (P : ℕ → AdmissiblePoly d) :
    partialBlaschkeOp P 0 = ContinuousLinearMap.id ℂ (HardyPolydisk d) := by
  rw [partialBlaschkeOp]

theorem partialBlaschkeOp_succ {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ) :
    partialBlaschkeOp P (n + 1) = partialBlaschkeOp P n ∘L blaschkeMulOp (P n) := by
  rw [partialBlaschkeOp]

theorem partialBlaschkeOp_isometry {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ) :
    Isometry (partialBlaschkeOp P n) := by
  induction n with
  | zero => rw [partialBlaschkeOp_zero]; exact isometry_id
  | succ n ih => rw [partialBlaschkeOp_succ]; exact ih.comp (blaschkeMulOp_isometry (P n))

theorem inner_partialBlaschkeOp {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ)
    (f g : HardyPolydisk d) :
    ⟪partialBlaschkeOp P n f, partialBlaschkeOp P n g⟫_ℂ = ⟪f, g⟫_ℂ := by
  let L : HardyPolydisk d →ₗᵢ[ℂ] HardyPolydisk d :=
    { toLinearMap := (partialBlaschkeOp P n).toLinearMap
      norm_map' := fun x ↦ (partialBlaschkeOp_isometry P n).norm_map_of_map_zero (map_zero _) x }
  exact L.inner_map_map f g

theorem evalPolydisk_partialBlaschkeOp {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ)
    (f : HardyPolydisk d) {z : Fin d → ℂ} (hz : z ∈ polydiskSet d) :
    evalPolydisk (partialBlaschkeOp P n f) z = partialBlaschkeFun P n z * evalPolydisk f z := by
  induction n generalizing f with
  | zero => simp [partialBlaschkeOp_zero, partialBlaschkeFun]
  | succ n ih =>
    rw [partialBlaschkeOp_succ, ContinuousLinearMap.comp_apply, ih,
      evalPolydisk_blaschkeMulOp _ _ hz, partialBlaschkeFun_succ, mul_assoc]

theorem isClosed_partialBlaschkeSubspace {d : ℕ} (P : ℕ → AdmissiblePoly d) (n : ℕ) :
    IsClosed (partialBlaschkeSubspace P n : Set (HardyPolydisk d)) :=
  (partialBlaschkeOp_isometry P n).isClosedEmbedding.isClosed_range

theorem partialBlaschkeSubspace_antitone {d : ℕ} (P : ℕ → AdmissiblePoly d) :
    Antitone (partialBlaschkeSubspace P) := by
  refine antitone_nat_of_succ_le fun n f hf ↦ ?_
  rcases hf with ⟨g, rfl⟩
  exact ⟨blaschkeMulOp (P n) g, rfl⟩

end Papers.arxiv_2603_07258
