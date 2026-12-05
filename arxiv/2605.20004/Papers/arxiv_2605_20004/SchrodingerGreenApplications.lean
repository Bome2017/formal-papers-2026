module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20004.JetAndMomentRecovery
public import Papers.arxiv_2605_20004.RadialSphericalHarmonics
public import Papers.arxiv_2605_20004.SchrodingerGreenRecovery

import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Mean, Variance, Two-Atom Rigidity, and Finite-Dimensional Recovery for Schrödinger Green Operators

Applications of the localized interior symbol calculus for averaged Schrödinger Dirichlet Green's
operators $\overline{G} = \mathbb{E} G_q$ in Lean with standard Lean axioms for Cătălin I. Cârstea,
*"A note on several inverse problems with generally random coefficients"* (`arXiv:2605.20004`).

## Main declarations

* `pointwiseVarPotential`, `pointwiseVarPotential_def`, `pointwiseVarPotential_nonneg`,
  `meanSmoothNonnegPotential_eq_neg_rpow_mul_interiorSymbolCoeff_sub`,
  `pointwiseVarPotential_eq_rpow_mul_interiorSymbolCoeff_sub`,
  `mean_and_pointwiseVar_eq_of_symbol_eq`, `mean_and_pointwiseVar_eq_of_averagedSchrodingerGreen_eq`
* `twoAtomGreenOp`, `twoAtomGreenOp_def`, `hasInteriorRightSymbol_twoAtomGreenOp`,
  `twoAtomMoment_eqOn_of_symbol_eq`, `twoAtomMeasure_eq_of_symbol_eq`,
  `twoAtomMeasure_eq_of_twoAtomGreenOp_eq`, `twoAtomGreenOp_rigidity`
* `interiorSymbolCoeff_schrodingerGreen_1d_six`, `general_random_green_moment_obstruction`
* `isUniformlyCNBoundedPotential_of_finiteDim`, `finiteDim_mvMoments_eq_of_symbol_eq`,
  `finiteDim_law_eq_of_symbol_eq`, `finiteDim_law_eq_of_averagedSchrodingerGreen_eq`,
  `exists_nondegenerate_finiteDim_green_model`

## Source correspondence

* `\label{prop:Green-mean-variance}`, `\eqref{eq:recover-mean-symbol}`,
  `\eqref{eq:recover-var-symbol}`: `pointwiseVarPotential`,
  `meanSmoothNonnegPotential_eq_neg_rpow_mul_interiorSymbolCoeff_sub`,
  `pointwiseVarPotential_eq_rpow_mul_interiorSymbolCoeff_sub`,
  `mean_and_pointwiseVar_eq_of_symbol_eq`,
  `mean_and_pointwiseVar_eq_of_averagedSchrodingerGreen_eq`.
* `\label{prop:two-atom-Green-moments}`: `twoAtomGreenOp`, `hasInteriorRightSymbol_twoAtomGreenOp`,
  `twoAtomMoment_eqOn_of_symbol_eq`, `twoAtomMeasure_eq_of_symbol_eq`,
  `twoAtomMeasure_eq_of_twoAtomGreenOp_eq`.
* `\label{cor:Green-rigidity-potential}`: `twoAtomGreenOp_rigidity`.
* `\label{rem:general-random-obstruction}`: `interiorSymbolCoeff_schrodingerGreen_1d_six`,
  `general_random_green_moment_obstruction`.
* `\label{prop:finite-dimensional-Green-model}`: `isUniformlyCNBoundedPotential_of_finiteDim`,
  `finiteDim_mvMoments_eq_of_symbol_eq`, `finiteDim_law_eq_of_symbol_eq`,
  `finiteDim_law_eq_of_averagedSchrodingerGreen_eq`, `exists_nondegenerate_finiteDim_green_model`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set
open TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ContDiff ENNReal NNReal Real RealInnerProductSpace

local notation:max "eVec " j:max => EuclideanSpace.single j (1 : ℝ)

/-! ### Private Symbol Congruence and Integrability Helpers -/

section Helpers
private lemma eVec_zero_ne_zero (n : ℕ) [NeZero n] :
    (eVec (0 : Fin n) : CoordinateSpace n) ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun v : CoordinateSpace n ↦ v 0) h0; simp at h1
private lemma interiorSymbolCoeff_op_congr {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T₁ T₂ : L2Space Ω →L[ℝ] L2Space Ω} (hT : T₁ = T₂)
    (s₁ : HasInteriorRightSymbol Ω T₁ (-2) (by norm_num))
    (s₂ : HasInteriorRightSymbol Ω T₂ (-2) (by norm_num)) (j : ℕ) (x ξ : CoordinateSpace n) :
    interiorSymbolCoeff s₁ j x ξ = interiorSymbolCoeff s₂ j x ξ := by
  subst hT; exact interiorSymbolCoeff_congr s₁ s₂ j x ξ
private lemma prod_of_deg_eq_one {d : ℕ} (hd : d = 1) (f : Fin d → ℂ) :
    (∏ ν : Fin d, f ν) = f ⟨0, by omega⟩ := by subst hd; simp
private lemma smoothNonnegPotential_eq_of_eval_eqOn_open {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} {q₁ q₂ : SmoothNonnegPotential Ω}
    (h : ∀ x ∈ Ω, q₁.eval x = q₂.eval x) : q₁ = q₂ := by
  refine SmoothNonnegPotential.ext_of_eqOn_open fun x hx ↦ ?_; have hpt := h x hx
  rwa [SmoothNonnegPotential.eval_eq_toSmooth_eval, SmoothOnClosure.eval_of_mem _ hx,
    SmoothNonnegPotential.toSmooth_apply, SmoothNonnegPotential.eval_eq_toSmooth_eval,
    SmoothOnClosure.eval_of_mem _ hx, SmoothNonnegPotential.toSmooth_apply] at hpt
private lemma integrable_smoothNonnegPotential_pow_eval {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsFiniteMeasure μ] {q : 𝒳 → SmoothNonnegPotential Ω}
    (hq : IsUniformlyCNBoundedPotential hΩ μ q) {x : CoordinateSpace n} (hx : x ∈ Ω) (k : ℕ) :
    Integrable (fun s ↦ (q s).eval x ^ k) μ := by
  obtain ⟨C₀, hC₀⟩ := hq.2 0
  have hmeas : Measurable fun s ↦ (q s).eval x := by
    simp_rw [SmoothNonnegPotential.eval_eq_toSmooth_eval]
    exact (SmoothOnClosure.continuous_eval_pt x).measurable.comp
      (SmoothNonnegPotential.continuous_toSmooth.measurable.comp hq.1)
  refine (integrable_const (max 0 C₀ ^ k)).mono' (hmeas.pow_const k).aestronglyMeasurable
    (hC₀.mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, SmoothNonnegPotential.eval_eq_toSmooth_eval,
    SmoothOnClosure.eval_of_mem _ hx]
  exact pow_le_pow_left₀ (abs_nonneg _) (((q s).toSmooth.abs_apply_le_cNorm hΩ 0
    ⟨x, subset_closure hx⟩).trans (hs.trans (le_max_right 0 C₀))) k
private lemma integrable_smoothNonnegPotential_coordDeriv_eval {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsFiniteMeasure μ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    (w : List (Fin n)) {x : CoordinateSpace n} (hx : x ∈ Ω) :
    Integrable (fun s ↦ coordinateDeriv (A := ℝ) w (q s).eval x) μ := by
  obtain ⟨Cw, hCw⟩ := hq.2 w.length
  have heq : (fun s ↦ coordinateDeriv (A := ℝ) w (q s).eval x) = fun s ↦
      ((q s).toSmooth.iteratedCoordDeriv w).eval x := funext fun s ↦ by
    rw [SmoothNonnegPotential.eval_eq_toSmooth_eval,
      ← SmoothOnClosure.iteratedCoordDeriv_eval_of_mem w _ hx]
  have hmeas : Measurable fun s ↦ coordinateDeriv (A := ℝ) w (q s).eval x :=
    heq ▸ (SmoothOnClosure.continuous_eval_pt x).measurable.comp
      ((SmoothOnClosure.continuous_iteratedCoordDeriv w).measurable.comp
        (SmoothNonnegPotential.continuous_toSmooth.measurable.comp hq.1))
  refine (integrable_const (max 0 Cw)).mono' hmeas.aestronglyMeasurable (hCw.mono fun s hs ↦ ?_)
  rw [congrFun heq s, Real.norm_eq_abs, SmoothOnClosure.eval_of_mem _ hx]
  have hcd := (q s).toSmooth.cNorm_iteratedCoordDeriv_le hΩ 0 w; rw [zero_add] at hcd
  exact (((q s).toSmooth.iteratedCoordDeriv w).abs_apply_le_cNorm hΩ 0
    ⟨x, subset_closure hx⟩ |>.trans hcd |>.trans (hs.trans (le_max_right 0 Cw)))
end Helpers

/-! ### 1. Mean and Pointwise Variance Recovery -/

section MeanVarianceRecovery
/-- Pointwise variance $\mathrm{Var}(q)(x) = \mathbb{E}[(q(x) - \mathbb{E}q(x))^2]$ of a
uniformly $C^N$-bounded random nonnegative potential on a bounded domain $\Omega$. -/
@[expose] def pointwiseVarPotential {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {q : 𝒳 → SmoothNonnegPotential Ω}
    (hq : IsUniformlyCNBoundedPotential hΩ μ q) (x : CoordinateSpace n) : ℝ :=
  ∫ s, ((q s).eval x - (meanSmoothNonnegPotential hΩ hq).eval x) ^ 2 ∂μ

theorem pointwiseVarPotential_def {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {q : 𝒳 → SmoothNonnegPotential Ω}
    (hq : IsUniformlyCNBoundedPotential hΩ μ q) (x : CoordinateSpace n) :
    pointwiseVarPotential hΩ hq x =
      ∫ s, ((q s).eval x - (meanSmoothNonnegPotential hΩ hq).eval x) ^ 2 ∂μ := rfl

theorem pointwiseVarPotential_nonneg {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {q : 𝒳 → SmoothNonnegPotential Ω}
    (hq : IsUniformlyCNBoundedPotential hΩ μ q) (x : CoordinateSpace n) :
    0 ≤ pointwiseVarPotential hΩ hq x := integral_nonneg fun _ ↦ sq_nonneg _
private lemma pointwiseVarPotential_eq_integral_sq_sub {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {q : 𝒳 → SmoothNonnegPotential Ω}
    (hq : IsUniformlyCNBoundedPotential hΩ μ q) {x : CoordinateSpace n} (hx : x ∈ Ω) :
    pointwiseVarPotential hΩ hq x =
      (∫ s, (q s).eval x ^ 2 ∂μ) - (meanSmoothNonnegPotential hΩ hq).eval x ^ 2 := by
  set qbar := (meanSmoothNonnegPotential hΩ hq).eval x
  have h1 := integrable_smoothNonnegPotential_eval hΩ hq hx
  have h2 := integrable_smoothNonnegPotential_pow_eval hΩ hq hx 2
  have hpt : (fun s ↦ ((q s).eval x - qbar) ^ 2) =
      fun s ↦ ((q s).eval x ^ 2 - 2 * qbar * (q s).eval x) + qbar ^ 2 := funext fun s ↦ by ring
  rw [pointwiseVarPotential_def, hpt,
    integral_add (f := fun s ↦ (q s).eval x ^ 2 - 2 * qbar * (q s).eval x)
      (g := fun _ ↦ qbar ^ 2) (h2.sub (h1.const_mul (2 * qbar))) (integrable_const _),
    integral_sub (f := fun s ↦ (q s).eval x ^ 2) (g := fun s ↦ 2 * qbar * (q s).eval x)
      h2 (h1.const_mul (2 * qbar)), integral_const_mul,
    ← meanSmoothNonnegPotential_eval hΩ hq x, integral_const, probReal_univ, one_smul]
  dsimp only [qbar]; ring

/-- Recovery of $\mathbb{E}q(x)$ from $\sigma_{-4}(\overline{G} - G_0)$
(`\label{prop:Green-mean-variance}`, `\eqref{eq:recover-mean-symbol}`). -/
theorem meanSmoothNonnegPotential_eq_neg_rpow_mul_interiorSymbolCoeff_sub {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    (hSub : HasInteriorRightSymbol Ω (averagedSchrodingerGreen hΩ hq - laplacianGreen hΩ)
      (-2) (by norm_num)) {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    ((meanSmoothNonnegPotential hΩ hq).eval x : ℂ) =
      -((‖ξ‖ ^ (4 : ℝ) : ℝ) : ℂ) * interiorSymbolCoeff hSub 2 x ξ := by
  rw [interiorSymbolCoeff_congr hSub ((hasInteriorRightSymbol_averagedSchrodingerGreen hΩ hq).sub
      (hasInteriorRightSymbol_laplacianGreen hΩ)) 2 x ξ,
    interiorSymbolCoeff_sub (hasInteriorRightSymbol_averagedSchrodingerGreen hΩ hq)
      (hasInteriorRightSymbol_laplacianGreen hΩ) 2 x ξ,
    interiorSymbolCoeff_averagedSchrodingerGreen_two hΩ hq hx hξ,
    interiorSymbolCoeff_laplacianGreen_succ hΩ 1 x ξ, sub_zero]
  have hnormC : ((‖ξ‖ ^ (4 : ℝ) : ℝ) : ℂ) * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (norm_pos_iff.mpr hξ)]; norm_num
  push_cast; linear_combination ((meanSmoothNonnegPotential hΩ hq).eval x : ℂ) * hnormC.symm

/-- Recovery of $\mathrm{Var}(q)(x)$ from $\sigma_{-6}(\overline{G} - G_{\overline{q}})$
(`\label{prop:Green-mean-variance}`, `\eqref{eq:recover-var-symbol}`). -/
theorem pointwiseVarPotential_eq_rpow_mul_interiorSymbolCoeff_sub {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {q : 𝒳 → SmoothNonnegPotential Ω} (hq : IsUniformlyCNBoundedPotential hΩ μ q)
    (hSub : HasInteriorRightSymbol Ω
      (averagedSchrodingerGreen hΩ hq - (meanSmoothNonnegPotential hΩ hq).greenOp hΩ)
      (-2) (by norm_num)) {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    ((pointwiseVarPotential hΩ hq x : ℝ) : ℂ) =
      ((‖ξ‖ ^ (6 : ℝ) : ℝ) : ℂ) * interiorSymbolCoeff hSub 4 x ξ := by
  set qbar := meanSmoothNonnegPotential hΩ hq
  rw [interiorSymbolCoeff_congr hSub ((hasInteriorRightSymbol_averagedSchrodingerGreen hΩ hq).sub
      (hasInteriorRightSymbol_schrodingerGreen hΩ qbar)) 4 x ξ,
    interiorSymbolCoeff_sub (hasInteriorRightSymbol_averagedSchrodingerGreen hΩ hq)
      (hasInteriorRightSymbol_schrodingerGreen hΩ qbar) 4 x ξ,
    interiorSymbolCoeff_averagedSchrodingerGreen hΩ hq 4 x ξ]
  let w₀ : Fin (schrodLowerMonomialCount n 2) → List (Fin n) := fun i ↦
    schrodLowerMonomialWord n 2 i ⟨0, by rw [schrodLowerMonomialDeg_two]; omega⟩
  have hexp : ∀ p : SmoothNonnegPotential Ω,
      interiorSymbolCoeff (hasInteriorRightSymbol_schrodingerGreen hΩ p) 4 x ξ =
        ((p.eval x ^ 2 * ‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ) + ∑ i : Fin (schrodLowerMonomialCount n 2),
          schrodLowerMonomialCoeff n 2 ξ i *
            (coordinateDeriv (A := ℝ) (w₀ i) p.eval x : ℂ) := fun p ↦ by
    change interiorSymbolCoeff (hasInteriorRightSymbol_schrodingerGreen hΩ p) (2 * 2) x ξ = _
    rw [interiorSymbolCoeff_schrodingerGreen_even_eq hΩ p (k := 2) (by norm_num) hx hξ,
      show -(2 * ((2 : ℕ) : ℝ) + 2) = (-6 : ℝ) by norm_num]
    refine congrArg₂ (· + ·) (by norm_num) (Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_)
    exact prod_of_deg_eq_one (schrodLowerMonomialDeg_two n i) fun ν ↦
      (coordinateDeriv (A := ℝ) (schrodLowerMonomialWord n 2 i ν) p.eval x : ℂ)
  have hInt_sq : Integrable (fun s ↦ (((q s).eval x ^ 2 * ‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ)) μ := by
    simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integrable_comp
      (integrable_smoothNonnegPotential_pow_eval hΩ hq hx 2)).mul_const ((‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ)
  have hInt_term : ∀ i : Fin (schrodLowerMonomialCount n 2), Integrable (fun s ↦
      schrodLowerMonomialCoeff n 2 ξ i *
        (coordinateDeriv (A := ℝ) (w₀ i) (q s).eval x : ℂ)) μ := fun i ↦
    (Complex.ofRealCLM.integrable_comp
      (integrable_smoothNonnegPotential_coordDeriv_eval hΩ hq (w₀ i) hx)).const_mul _
  have hSum_eq : (∑ i : Fin (schrodLowerMonomialCount n 2), ∫ s, schrodLowerMonomialCoeff n 2 ξ i *
      (coordinateDeriv (A := ℝ) (w₀ i) (q s).eval x : ℂ) ∂μ) =
      ∑ i : Fin (schrodLowerMonomialCount n 2), schrodLowerMonomialCoeff n 2 ξ i *
        (coordinateDeriv (A := ℝ) (w₀ i) qbar.eval x : ℂ) := Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_const_mul, show (fun s ↦ (coordinateDeriv (A := ℝ) (w₀ i) (q s).eval x :
          ℂ)) = fun s ↦ Complex.ofRealCLM (coordinateDeriv (A := ℝ) (w₀ i) (q s).eval x)
          from rfl, Complex.ofRealCLM.integral_comp_comm
          (integrable_smoothNonnegPotential_coordDeriv_eval hΩ hq (w₀ i) hx),
        Complex.ofRealCLM_apply, coordinateDeriv_meanSmoothNonnegPotential_eval hΩ hq (w₀ i) hx]
  have hInt_sq_eq : (∫ s, (((q s).eval x ^ 2 * ‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ) ∂μ) =
      (((∫ s, (q s).eval x ^ 2 ∂μ) * ‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ) := by
    rw [show (fun s ↦ (((q s).eval x ^ 2 * ‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ)) = fun s ↦
        Complex.ofRealCLM ((q s).eval x ^ 2) * ((‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ) from funext fun s ↦ by
          simp [Complex.ofRealCLM_apply], integral_mul_const,
      Complex.ofRealCLM.integral_comp_comm (integrable_smoothNonnegPotential_pow_eval hΩ hq hx 2),
      Complex.ofRealCLM_apply, ← Complex.ofReal_mul]
  have hnorm : ((‖ξ‖ ^ (6 : ℝ) : ℝ) : ℂ) * ((‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (norm_pos_iff.mpr hξ)]; norm_num
  rw [integral_congr_ae (.of_forall fun s ↦ hexp (q s)), hexp qbar,
    integral_add hInt_sq (integrable_finsetSum _ fun i _ ↦ hInt_term i),
    integral_finsetSum _ fun i _ ↦ hInt_term i, hSum_eq, add_sub_add_right_eq_sub, hInt_sq_eq,
    ← Complex.ofReal_sub, ← sub_mul, ← pointwiseVarPotential_eq_integral_sq_sub hΩ hq hx,
    Complex.ofReal_mul, ← mul_assoc, mul_comm ((‖ξ‖ ^ (6 : ℝ) : ℝ) : ℂ), mul_assoc, hnorm, mul_one]

/-- Equality of interior symbols of $\overline{G}$ determines `meanSmoothNonnegPotential` and
`pointwiseVarPotential` on $\Omega$. -/
theorem mean_and_pointwiseVar_eq_of_symbol_eq {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳₁ : Type*} [MeasurableSpace 𝒳₁] {μ₁ : Measure 𝒳₁} [IsProbabilityMeasure μ₁]
    {q₁ : 𝒳₁ → SmoothNonnegPotential Ω} (hq₁ : IsUniformlyCNBoundedPotential hΩ μ₁ q₁)
    {𝒳₂ : Type*} [MeasurableSpace 𝒳₂] {μ₂ : Measure 𝒳₂} [IsProbabilityMeasure μ₂]
    {q₂ : 𝒳₂ → SmoothNonnegPotential Ω} (hq₂ : IsUniformlyCNBoundedPotential hΩ μ₂ q₂)
    (hSym : ∀ j x ξ, x ∈ Ω → ξ ≠ 0 →
      interiorSymbolCoeff (hasInteriorRightSymbol_averagedSchrodingerGreen hΩ hq₁) j x ξ =
        interiorSymbolCoeff (hasInteriorRightSymbol_averagedSchrodingerGreen hΩ hq₂) j x ξ) :
    meanSmoothNonnegPotential hΩ hq₁ = meanSmoothNonnegPotential hΩ hq₂ ∧
      ∀ x ∈ Ω, pointwiseVarPotential hΩ hq₁ x = pointwiseVarPotential hΩ hq₂ x := by
  have hξ₀ := eVec_zero_ne_zero n
  let sA₁ := hasInteriorRightSymbol_averagedSchrodingerGreen hΩ hq₁
  let sA₂ := hasInteriorRightSymbol_averagedSchrodingerGreen hΩ hq₂
  let sL := hasInteriorRightSymbol_laplacianGreen hΩ
  have hmean : meanSmoothNonnegPotential hΩ hq₁ = meanSmoothNonnegPotential hΩ hq₂ := by
    refine smoothNonnegPotential_eq_of_eval_eqOn_open fun x hx ↦ Complex.ofReal_injective ?_
    rw [meanSmoothNonnegPotential_eq_neg_rpow_mul_interiorSymbolCoeff_sub hΩ hq₁
        (sA₁.sub sL) hx hξ₀,
      meanSmoothNonnegPotential_eq_neg_rpow_mul_interiorSymbolCoeff_sub hΩ hq₂
        (sA₂.sub sL) hx hξ₀,
      interiorSymbolCoeff_sub sA₁ sL 2 x (eVec 0), interiorSymbolCoeff_sub sA₂ sL 2 x (eVec 0),
      hSym 2 x (eVec 0) hx hξ₀]
  refine ⟨hmean, fun x hx ↦ Complex.ofReal_injective ?_⟩
  let sM₁ := hasInteriorRightSymbol_schrodingerGreen hΩ (meanSmoothNonnegPotential hΩ hq₁)
  let sM₂ := hasInteriorRightSymbol_schrodingerGreen hΩ (meanSmoothNonnegPotential hΩ hq₂)
  have hqbar_sym := interiorSymbolCoeff_op_congr
    (congrArg (fun p : SmoothNonnegPotential Ω ↦ p.greenOp hΩ) hmean) sM₁ sM₂ 4 x (eVec 0)
  rw [pointwiseVarPotential_eq_rpow_mul_interiorSymbolCoeff_sub hΩ hq₁ (sA₁.sub sM₁) hx hξ₀,
    pointwiseVarPotential_eq_rpow_mul_interiorSymbolCoeff_sub hΩ hq₂ (sA₂.sub sM₂) hx hξ₀,
    interiorSymbolCoeff_sub sA₁ sM₁ 4 x (eVec 0), interiorSymbolCoeff_sub sA₂ sM₂ 4 x (eVec 0),
    hSym 4 x (eVec 0) hx hξ₀, hqbar_sym]

/-- Equality of $\overline{G}_1 = \overline{G}_2$ determines `meanSmoothNonnegPotential` and
`pointwiseVarPotential` on $\Omega$. -/
theorem mean_and_pointwiseVar_eq_of_averagedSchrodingerGreen_eq {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳₁ : Type*} [MeasurableSpace 𝒳₁] {μ₁ : Measure 𝒳₁} [IsProbabilityMeasure μ₁]
    {q₁ : 𝒳₁ → SmoothNonnegPotential Ω} (hq₁ : IsUniformlyCNBoundedPotential hΩ μ₁ q₁)
    {𝒳₂ : Type*} [MeasurableSpace 𝒳₂] {μ₂ : Measure 𝒳₂} [IsProbabilityMeasure μ₂]
    {q₂ : 𝒳₂ → SmoothNonnegPotential Ω} (hq₂ : IsUniformlyCNBoundedPotential hΩ μ₂ q₂)
    (hG : averagedSchrodingerGreen hΩ hq₁ = averagedSchrodingerGreen hΩ hq₂) :
    meanSmoothNonnegPotential hΩ hq₁ = meanSmoothNonnegPotential hΩ hq₂ ∧
      ∀ x ∈ Ω, pointwiseVarPotential hΩ hq₁ x = pointwiseVarPotential hΩ hq₂ x :=
  mean_and_pointwiseVar_eq_of_symbol_eq hΩ hq₁ hq₂ fun j x ξ _ _ ↦
    interiorSymbolCoeff_op_congr hG _ _ j x ξ
end MeanVarianceRecovery

/-! ### 2. Two-Atom Averaged Green's Operators and Rigidity -/

section TwoAtomGreenRecovery
/-- Convex combination $E = \tau G_{q_1} + (1 - \tau) G_{q_2}$ of two deterministic Schrödinger
Dirichlet Green's operators. -/
@[expose] def twoAtomGreenOp {n : ℕ} [NeZero n] {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (τ : ℝ)
    (q₁ q₂ : SmoothNonnegPotential Ω) : L2Space Ω →L[ℝ] L2Space Ω :=
  τ • q₁.greenOp hΩ + (1 - τ) • q₂.greenOp hΩ

theorem twoAtomGreenOp_def {n : ℕ} [NeZero n] {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (τ : ℝ) (q₁ q₂ : SmoothNonnegPotential Ω) :
    twoAtomGreenOp hΩ τ q₁ q₂ = τ • q₁.greenOp hΩ + (1 - τ) • q₂.greenOp hΩ := rfl
private def twoAtomBoolMeasure {τ : ℝ} (_hτ₀ : 0 < τ) (_hτ₁ : τ < 1) : Measure Bool :=
  ENNReal.ofReal τ • Measure.dirac true + ENNReal.ofReal (1 - τ) • Measure.dirac false
private lemma isProbabilityMeasure_twoAtomBoolMeasure {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    IsProbabilityMeasure (twoAtomBoolMeasure hτ₀ hτ₁) where
  measure_univ := by
    rw [twoAtomBoolMeasure, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add hτ₀.le (by linarith)]; norm_num
private lemma integral_twoAtomBoolMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (f : Bool → E) :
    ∫ b, f b ∂(twoAtomBoolMeasure hτ₀ hτ₁) = τ • f true + (1 - τ) • f false := by
  rw [twoAtomBoolMeasure, integral_add_measure ((integrable_dirac (by simp)).smul_measure
      ENNReal.ofReal_ne_top) ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hτ₀.le, ENNReal.toReal_ofReal (by linarith)]
private lemma isUniformlyCNBoundedPotential_twoAtomBool {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (q₁ q₂ : SmoothNonnegPotential Ω) :
    IsUniformlyCNBoundedPotential hΩ (twoAtomBoolMeasure hτ₀ hτ₁) (fun b ↦ cond b q₁ q₂) :=
  ⟨measurable_of_countable _, fun N ↦ ⟨max (q₁.toSmooth.cNorm hΩ N) (q₂.toSmooth.cNorm hΩ N),
    .of_forall fun b ↦ by cases b <;> [exact le_max_right _ _; exact le_max_left _ _]⟩⟩
private lemma averagedSchrodingerGreen_twoAtomBool_eq {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (q₁ q₂ : SmoothNonnegPotential Ω) :
    let _ := isProbabilityMeasure_twoAtomBoolMeasure hτ₀ hτ₁
    averagedSchrodingerGreen hΩ (isUniformlyCNBoundedPotential_twoAtomBool hΩ hτ₀ hτ₁ q₁ q₂) =
      twoAtomGreenOp hΩ τ q₁ q₂ := by
  let _ := isProbabilityMeasure_twoAtomBoolMeasure hτ₀ hτ₁
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
  rw [inner_averagedSchrodingerGreen, integral_twoAtomBoolMeasure hτ₀ hτ₁, twoAtomGreenOp_def]
  simp only [Bool.cond_true, Bool.cond_false, smul_eq_mul, add_apply, smul_apply,
    inner_add_left, inner_smul_left, RCLike.conj_to_real]

/-- For $0 < \tau < 1$, `twoAtomGreenOp hΩ τ q₁ q₂` has an interior symbol of order `-2`. -/
theorem hasInteriorRightSymbol_twoAtomGreenOp {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (q₁ q₂ : SmoothNonnegPotential Ω) :
    HasInteriorRightSymbol Ω (twoAtomGreenOp hΩ τ q₁ q₂) (-2) (by norm_num) := by
  let _ := isProbabilityMeasure_twoAtomBoolMeasure hτ₀ hτ₁
  exact (averagedSchrodingerGreen_twoAtomBool_eq hΩ hτ₀ hτ₁ q₁ q₂) ▸
    hasInteriorRightSymbol_averagedSchrodingerGreen hΩ
      (isUniformlyCNBoundedPotential_twoAtomBool hΩ hτ₀ hτ₁ q₁ q₂)
private lemma interiorSymbolCoeff_twoAtomGreenOp_even_eq {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (q₁ q₂ : SmoothNonnegPotential Ω)
    (hSym : HasInteriorRightSymbol Ω (twoAtomGreenOp hΩ τ q₁ q₂) (-2) (by norm_num))
    {k : ℕ} (hk : 1 ≤ k) {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    interiorSymbolCoeff hSym (2 * k) x ξ = ((-1 : ℂ) ^ k) *
        ((twoAtomMoment τ q₁.eval q₂.eval k x * ‖ξ‖ ^ (-(2 * (k : ℝ) + 2)) : ℝ) : ℂ) +
      (τ • ∑ i : Fin (schrodLowerMonomialCount n k), (∏ ν : Fin (schrodLowerMonomialDeg n k i),
          coordinateDeriv (A := ℝ) (schrodLowerMonomialWord n k i ν) q₁.eval x) •
          schrodLowerMonomialCoeff n k ξ i + (1 - τ) • ∑ i : Fin (schrodLowerMonomialCount n k),
          (∏ ν : Fin (schrodLowerMonomialDeg n k i),
            coordinateDeriv (A := ℝ) (schrodLowerMonomialWord n k i ν) q₂.eval x) •
            schrodLowerMonomialCoeff n k ξ i) := by
  let _ := isProbabilityMeasure_twoAtomBoolMeasure hτ₀ hτ₁
  let hqB := isUniformlyCNBoundedPotential_twoAtomBool hΩ hτ₀ hτ₁ q₁ q₂
  have hprod : ∀ (p : SmoothNonnegPotential Ω) (i : Fin (schrodLowerMonomialCount n k)),
      schrodLowerMonomialCoeff n k ξ i * (∏ ν : Fin (schrodLowerMonomialDeg n k i),
        (coordinateDeriv (A := ℝ) (schrodLowerMonomialWord n k i ν) p.eval x : ℂ)) =
        ((∏ ν : Fin (schrodLowerMonomialDeg n k i), coordinateDeriv (A := ℝ)
          (schrodLowerMonomialWord n k i ν) p.eval x : ℝ) : ℂ) *
          schrodLowerMonomialCoeff n k ξ i := fun p i ↦ by rw [mul_comm, Complex.ofReal_prod]
  rw [interiorSymbolCoeff_op_congr (averagedSchrodingerGreen_twoAtomBool_eq hΩ hτ₀ hτ₁ q₁ q₂).symm
      hSym (hasInteriorRightSymbol_averagedSchrodingerGreen hΩ hqB) (2 * k) x ξ,
    interiorSymbolCoeff_averagedSchrodingerGreen hΩ hqB (2 * k) x ξ,
    integral_twoAtomBoolMeasure hτ₀ hτ₁]
  simp only [Bool.cond_true, Bool.cond_false, Complex.real_smul,
    interiorSymbolCoeff_schrodingerGreen_even_eq hΩ q₁ hk hx hξ,
    interiorSymbolCoeff_schrodingerGreen_even_eq hΩ q₂ hk hx hξ, twoAtomMoment_def]
  simp_rw [hprod]; push_cast; ring
private lemma contDiffOn_smoothNonnegPotential_eval {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (p : SmoothNonnegPotential Ω) : ContDiffOn ℝ ∞ p.eval (Ω : Set (CoordinateSpace n)) :=
  SmoothNonnegPotential.eval_eq_toSmooth_eval p ▸ p.toSmooth.contDiffOn_eval

/-- **Two-atom moment recovery**: for $0 < \tau < 1$, the
interior symbol of $\tau G_{q_1} + (1 - \tau) G_{q_2}$ determines $m_k$ ($k \ge 1$) on $\Omega$. -/
theorem twoAtomMoment_eqOn_of_symbol_eq {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) {q₁ q₂ qt₁ qt₂ : SmoothNonnegPotential Ω}
    (hSym₁ : HasInteriorRightSymbol Ω (twoAtomGreenOp hΩ τ q₁ q₂) (-2) (by norm_num))
    (hSym₂ : HasInteriorRightSymbol Ω (twoAtomGreenOp hΩ τ qt₁ qt₂) (-2) (by norm_num))
    (hSym : ∀ j x ξ, x ∈ Ω → ξ ≠ 0 →
      interiorSymbolCoeff hSym₁ j x ξ = interiorSymbolCoeff hSym₂ j x ξ) : ∀ k, 1 ≤ k →
      Set.EqOn (twoAtomMoment τ q₁.eval q₂.eval k) (twoAtomMoment τ qt₁.eval qt₂.eval k) Ω := by
  have hξ₀ := eVec_zero_ne_zero n; intro k hk; induction k using Nat.strong_induction_on with
  | _ k ih =>
    let lowerSum : SmoothNonnegPotential Ω → CoordinateSpace n → ℂ := fun p x ↦
      ∑ i : Fin (schrodLowerMonomialCount n k), (∏ ν : Fin (schrodLowerMonomialDeg n k i),
        coordinateDeriv (A := ℝ) (schrodLowerMonomialWord n k i ν) p.eval x) •
        schrodLowerMonomialCoeff n k (eVec 0) i
    have hlow : Set.EqOn (fun x ↦ τ • lowerSum q₁ x + (1 - τ) • lowerSum q₂ x)
        (fun x ↦ τ • lowerSum qt₁ x + (1 - τ) • lowerSum qt₂ x) Ω :=
      twoAtomJet_module_eqOn_of_moments_eqOn Finset.univ Ω.isOpen hτ₀ hτ₁
        (contDiffOn_smoothNonnegPotential_eval q₁) (contDiffOn_smoothNonnegPotential_eval q₂)
        (contDiffOn_smoothNonnegPotential_eval qt₁) (contDiffOn_smoothNonnegPotential_eval qt₂)
        (d := k - 1) (fun i _ ↦ schrodLowerMonomialCoeff n k (eVec 0) i)
        (schrodLowerMonomialDeg n k) (fun i _ ↦ schrodLowerMonomialDeg_le n k i)
        (schrodLowerMonomialWord n k) fun j hj1 _ ↦ ih j (by omega) hj1
    intro x hx; have heq := hSym (2 * k) x (eVec 0) hx hξ₀
    rw [interiorSymbolCoeff_twoAtomGreenOp_even_eq hΩ hτ₀ hτ₁ q₁ q₂ hSym₁ hk hx hξ₀,
      interiorSymbolCoeff_twoAtomGreenOp_even_eq hΩ hτ₀ hτ₁ qt₁ qt₂ hSym₂ hk hx hξ₀,
      show τ • lowerSum q₁ x + (1 - τ) • lowerSum q₂ x =
        τ • lowerSum qt₁ x + (1 - τ) • lowerSum qt₂ x from hlow hx] at heq
    have hnorm_ne : ((‖(eVec (0 : Fin n) : CoordinateSpace n)‖ ^
        (-(2 * (k : ℝ) + 2)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ₀) _).ne'
    have hmul_eq : ((twoAtomMoment τ q₁.eval q₂.eval k x : ℝ) : ℂ) *
        ((‖(eVec (0 : Fin n) : CoordinateSpace n)‖ ^ (-(2 * (k : ℝ) + 2)) : ℝ) : ℂ) =
        ((twoAtomMoment τ qt₁.eval qt₂.eval k x : ℝ) : ℂ) *
          ((‖(eVec (0 : Fin n) : CoordinateSpace n)‖ ^ (-(2 * (k : ℝ) + 2)) : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_mul] using
        mul_left_cancel₀ (pow_ne_zero k (by norm_num)) (add_right_cancel heq)
    exact Complex.ofReal_injective (mul_right_cancel₀ hnorm_ne hmul_eq)

/-- **Two-atom pointwise measure recovery**: for
$0 < \tau < 1$, the interior symbol of $\tau G_{q_1} + (1 - \tau) G_{q_2}$ determines
$\tau \delta_{q_1(x)} + (1 - \tau) \delta_{q_2(x)}$ at every $x \in \Omega$. -/
theorem twoAtomMeasure_eq_of_symbol_eq {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) {q₁ q₂ qt₁ qt₂ : SmoothNonnegPotential Ω}
    (hSym₁ : HasInteriorRightSymbol Ω (twoAtomGreenOp hΩ τ q₁ q₂) (-2) (by norm_num))
    (hSym₂ : HasInteriorRightSymbol Ω (twoAtomGreenOp hΩ τ qt₁ qt₂) (-2) (by norm_num))
    (hSym : ∀ j x ξ, x ∈ Ω → ξ ≠ 0 →
      interiorSymbolCoeff hSym₁ j x ξ = interiorSymbolCoeff hSym₂ j x ξ) :
    ∀ x ∈ Ω, twoAtomMeasure τ (q₁.eval x) (q₂.eval x) =
      twoAtomMeasure τ (qt₁.eval x) (qt₂.eval x) := by
  have hmom := twoAtomMoment_eqOn_of_symbol_eq hΩ hτ₀ hτ₁ hSym₁ hSym₂ hSym
  exact fun x hx ↦ twoAtomMeasure_eq_of_forall_moments_eq hτ₀ hτ₁ fun k hk ↦ hmom k hk hx

/-- Operator-equality form of two-atom pointwise measure recovery. -/
theorem twoAtomMeasure_eq_of_twoAtomGreenOp_eq {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) {q₁ q₂ qt₁ qt₂ : SmoothNonnegPotential Ω}
    (hG : twoAtomGreenOp hΩ τ q₁ q₂ = twoAtomGreenOp hΩ τ qt₁ qt₂) :
    ∀ x ∈ Ω, twoAtomMeasure τ (q₁.eval x) (q₂.eval x) =
      twoAtomMeasure τ (qt₁.eval x) (qt₂.eval x) := twoAtomMeasure_eq_of_symbol_eq hΩ hτ₀ hτ₁
    (hasInteriorRightSymbol_twoAtomGreenOp hΩ hτ₀ hτ₁ q₁ q₂)
    (hasInteriorRightSymbol_twoAtomGreenOp hΩ hτ₀ hτ₁ qt₁ qt₂)
    fun j x ξ _ _ ↦ interiorSymbolCoeff_op_congr hG _ _ j x ξ

/-- **Two-atom Schrödinger Green rigidity**: if
$q, q_1, q_2 \in \mathcal{Q}_+^\infty(\Omega)$, $0 < \tau < 1$, and
$G_q = \tau G_{q_1} + (1 - \tau) G_{q_2}$, then $q_1 = q$ and $q_2 = q$. -/
theorem twoAtomGreenOp_rigidity {n : ℕ} [NeZero n] {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {q q₁ q₂ : SmoothNonnegPotential Ω}
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hG : q.greenOp hΩ = twoAtomGreenOp hΩ τ q₁ q₂) : q₁ = q ∧ q₂ = q := by
  have hsame : twoAtomGreenOp hΩ τ q q = q.greenOp hΩ := by
    rw [twoAtomGreenOp_def, ← add_smul τ (1 - τ) (q.greenOp hΩ), add_sub_cancel, one_smul]
  have hmom := twoAtomMoment_eqOn_of_symbol_eq hΩ hτ₀ hτ₁
    (hasInteriorRightSymbol_twoAtomGreenOp hΩ hτ₀ hτ₁ q₁ q₂)
    (hasInteriorRightSymbol_twoAtomGreenOp hΩ hτ₀ hτ₁ q q)
    fun j x ξ _ _ ↦ interiorSymbolCoeff_op_congr (hG.symm.trans hsame.symm) _ _ j x ξ
  have hpt : ∀ x ∈ Ω, q₁.eval x = q.eval x ∧ q₂.eval x = q.eval x := fun x hx ↦ by
    have hm1 : τ * q₁.eval x + (1 - τ) * q₂.eval x = q.eval x := by
      simpa [twoAtomMoment_one, twoAtomMoment_same] using hmom 1 le_rfl hx
    have hm2 : twoAtomMoment τ q₁.eval q₂.eval 2 x = q.eval x ^ 2 := by
      simpa [twoAtomMoment_same] using hmom 2 (by omega) hx
    have h12 : q₁.eval x = q₂.eval x := (twoAtomVariance_eq_zero_iff hτ₀ hτ₁ _ _ x).mp <| by
      rw [twoAtomVariance_def, hm2, twoAtomMoment_one, hm1, sub_self]
    have h1q : q₁.eval x = q.eval x := by linear_combination hm1 + (1 - τ) * h12
    exact ⟨h1q, h12.symm.trans h1q⟩
  exact ⟨smoothNonnegPotential_eq_of_eval_eqOn_open fun x hx ↦ (hpt x hx).1,
    smoothNonnegPotential_eq_of_eval_eqOn_open fun x hx ↦ (hpt x hx).2⟩
end TwoAtomGreenRecovery

/-! ### 3. General Random Obstruction in One Dimension -/

section GeneralRandomObstruction
local notation "idC" => ContinuousLinearMap.id ℂ ℂ
private def schrodPoly1D (q_ext : CoordinateSpace 1 → ℝ) : ℕ → CoordinateSpace 1 → ℂ
  | 0 => fun _ ↦ 1
  | 1 => fun _ ↦ 0
  | s + 2 => fun y ↦ 2 * Complex.I * coordinateDeriv [0] (schrodPoly1D q_ext (s + 1)) y +
      coordinateDeriv [0, 0] (schrodPoly1D q_ext s) y - (q_ext y : ℂ) * schrodPoly1D q_ext s y
private lemma contDiff_schrodPoly1D (q_ext : CoordinateSpace 1 → ℝ) (hq : ContDiff ℝ ∞ q_ext) :
    ∀ m : ℕ, ContDiff ℝ ∞ (schrodPoly1D q_ext m)
  | 0 | 1 => contDiff_const
  | s + 2 => ((contDiff_const.mul ((contDiff_schrodPoly1D q_ext hq (s + 1)).coordinateDeriv
      [0])).add ((contDiff_schrodPoly1D q_ext hq s).coordinateDeriv [0, 0])).sub
      ((Complex.ofRealCLM.contDiff.comp hq).mul (contDiff_schrodPoly1D q_ext hq s))
private lemma coord0_ne_zero_of_ne_zero {ξ : CoordinateSpace 1} (hξ : ξ ≠ 0) : ξ 0 ≠ 0 :=
  fun h0 ↦ hξ (by ext i; fin_cases i; exact h0)
private lemma norm_sq_1d (η : CoordinateSpace 1) : ‖η‖ ^ 2 = η 0 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, sq]
private lemma coordDeriv0_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : CoordinateSpace 1 → E) (x : CoordinateSpace 1) :
    coordinateDeriv [0] f x = fderiv ℝ f x (eVec 0) := by
  rw [coordinateDeriv_cons, coordinateDeriv_nil]
private lemma coordDeriv_cons_1d {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : List (Fin 1)) (f : CoordinateSpace 1 → E) (x : CoordinateSpace 1) :
    coordinateDeriv (0 :: w) f x = coordinateDeriv [0] (coordinateDeriv w f) x := by
  rw [← List.singleton_append, coordinateDeriv_append]
private lemma coordDeriv_complex_smul_id_1d (f : CoordinateSpace 1 → ℂ) {x : CoordinateSpace 1}
    (hf : DifferentiableAt ℝ f x) : coordinateDeriv [0] (fun y ↦ f y • idC) x =
      coordinateDeriv [0] f x • idC := by
  have hfg : HasFDerivAt (fun y ↦ f y • idC)
      ((fderiv ℝ f x).smulRight (idC)) x := hf.hasFDerivAt.smul_const (idC)
  rw [coordDeriv0_eq_fderiv, coordDeriv0_eq_fderiv, hfg.fderiv]; rfl
private lemma coordDeriv2_complex_smul_id_1d (f : CoordinateSpace 1 → ℂ) (hf : ContDiff ℝ ∞ f)
    (x : CoordinateSpace 1) : coordinateDeriv [0, 0] (fun y ↦ f y • idC) x =
      coordinateDeriv [0, 0] f x • idC := by
  have hev : coordinateDeriv [0] (fun z ↦ f z • idC) = fun y ↦ coordinateDeriv [0] f y • idC :=
    funext fun y ↦ coordDeriv_complex_smul_id_1d f (hf.differentiable (by simp) y)
  rw [coordDeriv_cons_1d [0], coordDeriv_cons_1d [0], hev,
    coordDeriv_complex_smul_id_1d _ ((hf.coordinateDeriv [0]).differentiable (by simp) x)]
private noncomputable def realIdCLM : ℝ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
  ContinuousLinearMap.smulRight Complex.ofRealCLM (idC)
private lemma coordDeriv1_xi_term0_1d {q_ext : CoordinateSpace 1 → ℝ} (hq : ContDiff ℝ ∞ q_ext)
    (y : CoordinateSpace 1) {ξ : CoordinateSpace 1} (hξ : ξ ≠ 0) :
    coordinateDeriv [0] (fun η ↦ ((divSchrodClassical (fun _ ↦ 1) q_ext contDiff_const
      hq).term 0).coefficient (y, η)) ξ = (2 * (ξ 0 : ℂ)) • idC := by
  have hev : (fun η ↦ ((divSchrodClassical (fun _ ↦ 1) q_ext contDiff_const hq).term 0).coefficient
      (y, η)) =ᶠ[𝓝 ξ] fun η ↦ ((1 * ‖η‖ ^ 2 : ℝ) : ℂ) • idC :=
    Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hξ) fun η hη ↦ by
      rw [term_divSchrodClassical_zero, HomogeneousSymbol.coefficient_castDegree,
        coefficient_divSchrodPrincipal_of_ne_zero _ _ y hη]
  have hfn : (fun η : CoordinateSpace 1 ↦ ((1 * ‖η‖ ^ 2 : ℝ) : ℂ) •
      idC) = realIdCLM ∘ fun η : CoordinateSpace 1 ↦ η 0 ^ 2 :=
    funext fun η ↦ by simp [realIdCLM, ContinuousLinearMap.smulRight_apply, norm_sq_1d]
  have hp0 : ContDiff ℝ ∞ (fun η : CoordinateSpace 1 ↦ η 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : CoordinateSpace 1 →L[ℝ] ℝ).contDiff
  have hd : HasFDerivAt (fun η : CoordinateSpace 1 ↦ η 0 ^ 2)
      ((2 * ξ 0) • (EuclideanSpace.proj (0 : Fin 1) : CoordinateSpace 1 →L[ℝ] ℝ)) ξ := by
    simpa [pow_one, mul_comm] using
      (EuclideanSpace.proj (0 : Fin 1) : CoordinateSpace 1 →L[ℝ] ℝ).hasFDerivAt.pow 2
  rw [(hev.coordinateDeriv [0]).eq_of_nhds, hfn, realIdCLM.coordinateDeriv_comp_left [0]
    ((hp0.pow 2).of_le (by simp)) ξ, coordDeriv0_eq_fderiv, hd.fderiv]
  simp [realIdCLM, ContinuousLinearMap.smulRight_apply]
private lemma coordDeriv2_xi_term0_1d {q_ext : CoordinateSpace 1 → ℝ} (hq : ContDiff ℝ ∞ q_ext)
    (y : CoordinateSpace 1) {ξ : CoordinateSpace 1} (hξ : ξ ≠ 0) :
    coordinateDeriv [0, 0] (fun η ↦ ((divSchrodClassical (fun _ ↦ 1) q_ext contDiff_const
      hq).term 0).coefficient (y, η)) ξ = (2 : ℂ) • idC := by
  have hev : (fun η ↦ coordinateDeriv [0] (fun ζ ↦ ((divSchrodClassical (fun _ ↦ 1) q_ext
      contDiff_const hq).term 0).coefficient (y, ζ)) η) =ᶠ[𝓝 ξ] fun η ↦ (2 * (η 0 : ℂ)) • idC :=
    Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hξ) fun η hη ↦ coordDeriv1_xi_term0_1d hq y hη
  have hfn : (fun η : CoordinateSpace 1 ↦ (2 * (η 0 : ℂ)) • idC) =
      realIdCLM ∘ fun η : CoordinateSpace 1 ↦ 2 * η 0 :=
    funext fun η ↦ by simp [realIdCLM, ContinuousLinearMap.smulRight_apply]
  have hp0 : ContDiff ℝ ∞ (fun η : CoordinateSpace 1 ↦ 2 * η 0) :=
    contDiff_const.mul (EuclideanSpace.proj (0 : Fin 1) : CoordinateSpace 1 →L[ℝ] ℝ).contDiff
  have hd : HasFDerivAt (fun η : CoordinateSpace 1 ↦ 2 * η 0)
      ((2 : ℝ) • (EuclideanSpace.proj (0 : Fin 1) : CoordinateSpace 1 →L[ℝ] ℝ)) ξ :=
    (EuclideanSpace.proj (0 : Fin 1) : CoordinateSpace 1 →L[ℝ] ℝ).hasFDerivAt.const_mul 2
  rw [coordDeriv_cons_1d [0], (hev.coordinateDeriv [0]).eq_of_nhds, hfn,
    realIdCLM.coordinateDeriv_comp_left [0] (hp0.of_le (by simp)) ξ, coordDeriv0_eq_fderiv,
    hd.fderiv]; simp [realIdCLM, ContinuousLinearMap.smulRight_apply]
private lemma coordDeriv_add3_xi_term0_1d {q_ext : CoordinateSpace 1 → ℝ} (hq : ContDiff ℝ ∞ q_ext)
    (r : ℕ) (y : CoordinateSpace 1) {ξ : CoordinateSpace 1} (hξ : ξ ≠ 0) :
    coordinateDeriv (List.replicate (r + 3) 0) (fun η ↦ ((divSchrodClassical (fun _ ↦ 1)
      q_ext contDiff_const hq).term 0).coefficient (y, η)) ξ = 0 := by
  have hev : (fun η ↦ coordinateDeriv [0, 0] (fun ζ ↦ ((divSchrodClassical (fun _ ↦ 1) q_ext
      contDiff_const hq).term 0).coefficient (y, ζ)) η) =ᶠ[𝓝 ξ] fun _ ↦ (2 : ℂ) • idC :=
    Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hξ) fun η hη ↦ coordDeriv2_xi_term0_1d hq y hη
  rw [show List.replicate (r + 3) (0 : Fin 1) = List.replicate (r + 1) 0 ++ [0, 0] by
      rw [show r + 3 = (r + 1) + 2 by omega, List.replicate_add]; rfl,
    coordinateDeriv_append, (hev.coordinateDeriv (List.replicate (r + 1) 0)).eq_of_nhds,
    coordinateDeriv_const _ (by simp), Pi.zero_apply]
private lemma sharpTerm_zero_left_1d {d₁ d₂ : ℝ} (k : ℕ)
    (S : HomogeneousSymbol (CoordinateSpace 1) (CoordinateSpace 1) ℂ ℂ d₂)
    {y ξ : CoordinateSpace 1} (hξ : ξ ≠ 0) :
    (HomogeneousSymbol.sharpTerm k (0 : HomogeneousSymbol (CoordinateSpace 1)
      (CoordinateSpace 1) ℂ ℂ d₁) S).coefficient (y, ξ) = 0 := by
  rw [HomogeneousSymbol.coefficient_sharpTerm _ _ k hξ]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
  rw [show (fun η ↦ (0 : HomogeneousSymbol (CoordinateSpace 1)
      (CoordinateSpace 1) ℂ ℂ d₁).coefficient (y, η)) = 0 from by ext η; simp,
    coordinateDeriv_zero, Pi.zero_apply, ContinuousLinearMap.zero_comp]
private lemma smul_id_comp_smul_id (a b : ℂ) : (a • idC).comp (b • idC) =
      (a * b) • idC := by ext; simp [mul_comm]
private lemma schrod_rightInverseTerms_1d_eq {q_ext : CoordinateSpace 1 → ℝ}
    (hq : ContDiff ℝ ∞ q_ext) (hp : (divSchrodClassical (fun _ : CoordinateSpace 1 ↦ 1)
      q_ext contDiff_const hq).principal.IsElliptic) :
    ∀ (m : ℕ) (y : CoordinateSpace 1) {ξ : CoordinateSpace 1}, ξ ≠ 0 →
      ((divSchrodClassical (fun _ ↦ 1) q_ext contDiff_const hq).rightInverseTerms hp m).coefficient
        (y, ξ) = (schrodPoly1D q_ext m y * (ξ 0 : ℂ)⁻¹ ^ (m + 2)) • idC := by
  let P := divSchrodClassical (fun _ : CoordinateSpace 1 ↦ 1) q_ext contDiff_const hq
  have hterm1 : P.term 1 = 0 := HomogeneousSymbol.ext <| funext fun ⟨y, ξ⟩ ↦
    ContinuousLinearMap.ext_ring <| by
      rcases eq_or_ne ξ 0 with rfl | hξ; · simp
      simp [P, term_divSchrodClassical_one, coefficient_divSchrodOrder1_of_ne_zero _ _ _ hξ,
        (differentiableAt_const (1 : ℝ)).lineDeriv_eq_fderiv]
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y ξ hξ
    have hu_ne : (ξ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (coord0_ne_zero_of_ne_zero hξ)
    have hinv2 : ((1 * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ = (ξ 0 : ℂ)⁻¹ ^ 2 := by
      rw [one_mul, norm_sq_1d, Complex.ofReal_pow, inv_pow]
    rcases m with _ | _ | s
    · apply ContinuousLinearMap.ext_ring; rw [schrod_rightInverseTerms_zero hq hp y hξ]
      have hpow2 : (‖ξ‖ ^ (-2 : ℝ) : ℝ) = (ξ 0)⁻¹ ^ 2 := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (norm_nonneg ξ),
          Real.rpow_natCast, norm_sq_1d, inv_pow]
      simp [schrodPoly1D, hpow2]
    · apply ContinuousLinearMap.ext_ring
      rw [schrod_rightInverseTerms_one hq hp y hξ]; simp [schrodPoly1D]
    · have hsplit_i : ∀ j ∈ Finset.range (s + 2),
          (∑ i ∈ Finset.range (s + 3), if i + j ≤ s + 2 then (HomogeneousSymbol.sharpTerm
            (s + 2 - (i + j)) (P.term i) (P.rightInverseTerms hp j)).coefficient (y, ξ) else 0) =
          (HomogeneousSymbol.sharpTerm (s + 2 - j) (P.term 0)
            (P.rightInverseTerms hp j)).coefficient (y, ξ) + if 2 + j ≤ s + 2 then
            (HomogeneousSymbol.sharpTerm (s + 2 - (2 + j)) (P.term 2)
              (P.rightInverseTerms hp j)).coefficient (y, ξ) else 0 := fun j hj ↦ by
        have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.1 hj)
        have hsub : ({0, 2} : Finset ℕ) ⊆ Finset.range (s + 3) := fun i hi ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
        rw [← Finset.sum_subset hsub fun i _ hi ↦ ?_, Finset.sum_pair (by norm_num),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))), Nat.zero_add]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; split_ifs
        · rcases i with _ | _ | _ | r
          · exact False.elim (hi.1 rfl)
          · rw [hterm1]; exact sharpTerm_zero_left_1d _ _ hξ
          · exact False.elim (hi.2 rfl)
          · rw [term_divSchrodClassical_add_three _ _ _ _ r]; exact sharpTerm_zero_left_1d _ _ hξ
        · rfl
      have hsum0 : (∑ j ∈ Finset.range (s + 2), (HomogeneousSymbol.sharpTerm (s + 2 - j)
          (P.term 0) (P.rightInverseTerms hp j)).coefficient (y, ξ)) =
          (HomogeneousSymbol.sharpTerm 1 (P.term 0) (P.rightInverseTerms hp (s + 1))).coefficient
            (y, ξ) + (HomogeneousSymbol.sharpTerm 2 (P.term 0)
            (P.rightInverseTerms hp s)).coefficient (y, ξ) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ ?_,
          zero_add, show s + 2 - s = 2 by omega, show s + 2 - (s + 1) = 1 by omega, add_comm]
        have hj_lt := Finset.mem_range.1 hj
        obtain ⟨r, hr⟩ : ∃ r, s + 2 - j = r + 3 := ⟨s - j - 1, by omega⟩
        rw [hr, HomogeneousSymbol.coefficient_sharpTerm _ _ (r + 3) hξ]
        refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
        rw [show List.ofFn w = List.replicate (r + 3) 0 by
            rw [show w = fun _ ↦ 0 from funext fun i ↦ Fin.eq_zero (w i), List.ofFn_const],
          coordDeriv_add3_xi_term0_1d hq r y hξ, ContinuousLinearMap.zero_comp]
      have hsum2 : (∑ j ∈ Finset.range (s + 2), if 2 + j ≤ s + 2 then (HomogeneousSymbol.sharpTerm
          (s + 2 - (2 + j)) (P.term 2) (P.rightInverseTerms hp j)).coefficient (y, ξ) else 0) =
          (HomogeneousSymbol.sharpTerm 0 (P.term 2) (P.rightInverseTerms hp s)).coefficient
            (y, ξ) := by
        rw [Finset.sum_range_succ, ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero,
          Finset.sum_range_succ, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))),
          show s + 2 - (2 + s) = 0 by omega, Finset.sum_eq_zero fun j hj ↦ ?_, zero_add]
        have hj_lt := Finset.mem_range.1 hj
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))),
          HomogeneousSymbol.coefficient_sharpTerm _ _ _ hξ]
        refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
        have hev : (fun η ↦ (P.term 2).coefficient (y, η)) =ᶠ[𝓝 ξ]
            fun _ ↦ (q_ext y : ℂ) • idC :=
          Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hξ) fun η hη ↦ by
            simp [P, term_divSchrodClassical_two, coefficient_divSchrodOrder0_of_ne_zero _ _ y hη]
        rw [(hev.coordinateDeriv (List.ofFn w)).self_of_nhds, coordinateDeriv_const _ fun hnil ↦ by
            have hlen := congrArg List.length hnil; simp at hlen; omega,
          Pi.zero_apply, ContinuousLinearMap.zero_comp]
      have hcmul1 (c : ℂ) (f : CoordinateSpace 1 → ℂ) {z : CoordinateSpace 1}
          (hf : DifferentiableAt ℝ f z) : coordinateDeriv [0] (fun w ↦ (f w * c) • idC) z =
            (coordinateDeriv [0] f z * c) • idC := by
        rw [show (fun w ↦ (f w * c) • idC) = fun w ↦ (c • f) w • idC from funext fun w ↦ by
            simp [mul_comm], coordDeriv_complex_smul_id_1d (c • f) (hf.const_smul c),
          coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      have hcmul2 (c : ℂ) (f : CoordinateSpace 1 → ℂ) (hf : ContDiff ℝ ∞ f) :
          coordinateDeriv [0, 0] (fun w ↦ (f w * c) • idC) y =
            (coordinateDeriv [0, 0] f y * c) • idC := by
        rw [show (fun w ↦ (f w * c) • idC) = fun w ↦ (c • f) w • idC from funext fun w ↦ by
            simp [mul_comm], coordDeriv2_complex_smul_id_1d (c • f) (hf.const_smul c) y,
          coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      have htermA : (HomogeneousSymbol.sharpTerm 1 (P.term 0)
          (P.rightInverseTerms hp (s + 1))).coefficient (y, ξ) = (-2 * Complex.I *
          coordinateDeriv [0] (schrodPoly1D q_ext (s + 1)) y * (ξ 0 : ℂ)⁻¹ ^ (s + 2)) • idC := by
        rw [HomogeneousSymbol.coefficient_sharpTerm _ _ 1 hξ, Fintype.sum_unique,
          show List.ofFn (default : Fin 1 → Fin 1) = [0] from rfl, coordDeriv1_xi_term0_1d hq y hξ,
          show (fun z ↦ (P.rightInverseTerms hp (s + 1)).coefficient (z, ξ)) = fun z ↦
            (schrodPoly1D q_ext (s + 1) z * (ξ 0 : ℂ)⁻¹ ^ (s + 3)) • idC from funext fun z ↦
              ih (s + 1) (by omega) z hξ,
          hcmul1 _ _ ((contDiff_schrodPoly1D q_ext hq (s + 1)).differentiable (by simp) y),
          smul_id_comp_smul_id, smul_smul]
        congr 1; simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]; rw [pow_succ']
        linear_combination (ξ 0 : ℂ)⁻¹ ^ (s + 2) * (-2 * Complex.I *
          coordinateDeriv [0] (schrodPoly1D q_ext (s + 1)) y) * mul_inv_cancel₀ hu_ne
      have htermB : (HomogeneousSymbol.sharpTerm 2 (P.term 0)
          (P.rightInverseTerms hp s)).coefficient (y, ξ) = (-coordinateDeriv [0, 0]
          (schrodPoly1D q_ext s) y * (ξ 0 : ℂ)⁻¹ ^ (s + 2)) • idC := by
        rw [HomogeneousSymbol.coefficient_sharpTerm _ _ 2 hξ, Fintype.sum_unique,
          show List.ofFn (default : Fin 2 → Fin 1) = [0, 0] from rfl,
          coordDeriv2_xi_term0_1d hq y hξ,
          show (fun z ↦ (P.rightInverseTerms hp s).coefficient (z, ξ)) = fun z ↦
            (schrodPoly1D q_ext s z * (ξ 0 : ℂ)⁻¹ ^ (s + 2)) • idC from
            funext fun z ↦ ih s (by omega) z hξ,
          hcmul2 _ _ (contDiff_schrodPoly1D q_ext hq s), smul_id_comp_smul_id, smul_smul]
        congr 1; rw [show (-Complex.I) ^ 2 / ((Nat.factorial 2 : ℕ) : ℂ) = -(1 / 2 : ℂ) by
          norm_num [Complex.I_sq]]; ring
      have htermC : (HomogeneousSymbol.sharpTerm 0 (P.term 2)
          (P.rightInverseTerms hp s)).coefficient (y, ξ) = ((q_ext y : ℂ) * schrodPoly1D q_ext s y *
          (ξ 0 : ℂ)⁻¹ ^ (s + 2)) • idC := by
        rw [HomogeneousSymbol.coefficient_sharpTerm_zero, term_divSchrodClassical_two,
          HomogeneousSymbol.coefficient_castDegree, coefficient_divSchrodOrder0_of_ne_zero _ _ y hξ,
          ih s (by omega) y hξ, smul_id_comp_smul_id, mul_assoc]
      rw [ClassicalSymbol.coefficient_rightInverseTerms_succ, principal_divSchrodClassical,
        coefficient_divSchrodPrincipal_of_ne_zero _ _ y hξ, ContinuousLinearMap.inverse_smul,
        ContinuousLinearMap.inverse_id, hinv2, Finset.sum_congr rfl hsplit_i,
          Finset.sum_add_distrib,
        hsum0, hsum2, add_assoc, htermA, htermB, htermC, ← add_smul, ← add_smul,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
        smul_smul, ← neg_smul]
      congr 1; rw [schrodPoly1D, show s + 2 + 2 = (s + 2) + 2 from rfl, pow_add _ (s + 2) 2]; ring
private lemma coordDeriv0_mul_1d (f g : CoordinateSpace 1 → ℂ) {x : CoordinateSpace 1}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordinateDeriv [0] (fun y ↦ f y * g y) x =
      f x * coordinateDeriv [0] g x + coordinateDeriv [0] f x * g x := by
  have hfg : HasFDerivAt (fun y ↦ f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [coordDeriv0_eq_fderiv, coordDeriv0_eq_fderiv, coordDeriv0_eq_fderiv, hfg.fderiv]; simp; ring
private lemma coordDeriv0_add_1d (f g : CoordinateSpace 1 → ℂ) {x : CoordinateSpace 1}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordinateDeriv [0] (fun y ↦ f y + g y) x =
      coordinateDeriv [0] f x + coordinateDeriv [0] g x := by
  have hfg : HasFDerivAt (fun y ↦ f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [coordDeriv0_eq_fderiv, coordDeriv0_eq_fderiv, coordDeriv0_eq_fderiv, hfg.fderiv, add_apply]
private lemma coordDeriv0_const_mul_1d (c : ℂ) (f : CoordinateSpace 1 → ℂ)
    {x : CoordinateSpace 1} (hf : DifferentiableAt ℝ f x) :
    coordinateDeriv [0] (fun y ↦ c * f y) x = c * coordinateDeriv [0] f x := by
  have hcf : HasFDerivAt (fun y ↦ c * f y) (c • fderiv ℝ f x) x := hf.hasFDerivAt.const_mul c
  rw [coordDeriv0_eq_fderiv, coordDeriv0_eq_fderiv, hcf.fderiv, smul_apply, smul_eq_mul]
private lemma coordDeriv0_neg_1d (f : CoordinateSpace 1 → ℂ) {x : CoordinateSpace 1}
    (hf : DifferentiableAt ℝ f x) :
    coordinateDeriv [0] (fun y ↦ -f y) x = -coordinateDeriv [0] f x := by
  have hnf : HasFDerivAt (fun y ↦ -f y) (-fderiv ℝ f x) x := hf.hasFDerivAt.neg
  rw [coordDeriv0_eq_fderiv, coordDeriv0_eq_fderiv, hnf.fderiv, neg_apply]
private lemma coordDeriv_ofReal_1d (w : List (Fin 1)) {q_ext : CoordinateSpace 1 → ℝ}
    (hq : ContDiff ℝ ∞ q_ext) (x : CoordinateSpace 1) :
    coordinateDeriv w (fun y ↦ (q_ext y : ℂ)) x = (coordinateDeriv (A := ℝ) w q_ext x : ℂ) := by
  induction w generalizing x with
  | nil => simp [coordinateDeriv_nil]
  | cons j w ih =>
    obtain rfl := Fin.eq_zero j
    rw [coordinateDeriv_cons, show coordinateDeriv w (fun y ↦ (q_ext y : ℂ)) =
        fun y ↦ (coordinateDeriv (A := ℝ) w q_ext y : ℂ) from funext ih, coordinateDeriv_cons]
    have hcomp := Complex.ofRealCLM.hasFDerivAt.comp x
      ((hq.coordinateDeriv w).differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ (Complex.ofRealCLM ∘ coordinateDeriv (A := ℝ) w q_ext) x (eVec 0) = _
    rw [hcomp.fderiv]; simp
private lemma schrodPoly1D_six_eq {q_ext : CoordinateSpace 1 → ℝ} (hq : ContDiff ℝ ∞ q_ext)
    (x : CoordinateSpace 1) : schrodPoly1D q_ext 6 x = -((q_ext x : ℂ) ^ 3 +
      13 * (q_ext x : ℂ) * (coordinateDeriv (A := ℝ) (List.replicate 2 0) q_ext x : ℂ) +
      10 * (coordinateDeriv (A := ℝ) (List.replicate 1 0) q_ext x : ℂ) ^ 2 +
      5 * (coordinateDeriv (A := ℝ) (List.replicate 4 0) q_ext x : ℂ)) := by
  let qC : CoordinateSpace 1 → ℂ := fun y ↦ (q_ext y : ℂ)
  have hqC : ContDiff ℝ ∞ qC := Complex.ofRealCLM.contDiff.comp hq
  have hd0 := hqC.differentiable (by simp) x
  have hd1 := (hqC.coordinateDeriv [0]).differentiable (by simp) x
  have hd3 := (hqC.coordinateDeriv [0, 0, 0]).differentiable (by simp) x
  have h2 : schrodPoly1D q_ext 2 = fun y ↦ -qC y := funext fun y ↦ by
    simp [schrodPoly1D, qC, coordinateDeriv_const _ (by simp : ([0] : List (Fin 1)) ≠ []),
      coordinateDeriv_const _ (by simp : ([0, 0] : List (Fin 1)) ≠ [])]
  have h3 : schrodPoly1D q_ext 3 = fun y ↦ -2 * Complex.I * coordinateDeriv [0] qC y :=
    funext fun y ↦ by
      rw [schrodPoly1D, h2]; dsimp only
      rw [coordDeriv0_neg_1d qC (hqC.differentiable (by simp) y)]
      simp only [schrodPoly1D, Pi.zero_apply,
        coordinateDeriv_const _ (by simp : ([0, 0] : List (Fin 1)) ≠ [])]; ring
  have h4 : schrodPoly1D q_ext 4 = fun y ↦ qC y ^ 2 + 3 * coordinateDeriv [0, 0] qC y :=
    funext fun y ↦ by
      have hd1y := (hqC.coordinateDeriv [0]).differentiable (by simp) y
      rw [schrodPoly1D, h3, h2]; dsimp only
      rw [coordDeriv0_const_mul_1d (-2 * Complex.I) _ hd1y, ← coordDeriv_cons_1d [0] qC,
        coordDeriv_cons_1d [0] (fun y ↦ -qC y), show coordinateDeriv [0] (fun y ↦ -qC y) =
          fun y ↦ -coordinateDeriv [0] qC y from funext fun z ↦ coordDeriv0_neg_1d qC
          (hqC.differentiable (by simp) z), coordDeriv0_neg_1d _ hd1y, ← coordDeriv_cons_1d [0] qC]
      linear_combination -4 * coordinateDeriv [0, 0] qC y * Complex.I_mul_I
  have h4_d0 : coordinateDeriv [0] (fun z ↦ qC z ^ 2 + 3 * coordinateDeriv [0, 0] qC z) = fun y ↦
      2 * qC y * coordinateDeriv [0] qC y + 3 * coordinateDeriv [0, 0, 0] qC y := funext fun y ↦ by
    have hd0y := hqC.differentiable (by simp) y
    have hd2y := (hqC.coordinateDeriv [0, 0]).differentiable (by simp) y
    rw [coordDeriv0_add_1d (fun z ↦ qC z ^ 2) (fun z ↦ 3 * coordinateDeriv [0, 0] qC z)
        (hd0y.pow 2) (hd2y.const_mul 3),
      show (fun z ↦ qC z ^ 2) = fun z ↦ qC z * qC z from funext fun z ↦ sq _,
      coordDeriv0_mul_1d qC qC hd0y hd0y, coordDeriv0_const_mul_1d 3 _ hd2y,
      ← coordDeriv_cons_1d [0, 0] qC y]; ring
  have h5 : schrodPoly1D q_ext 5 = fun y ↦ Complex.I * (6 * qC y * coordinateDeriv [0] qC y +
      4 * coordinateDeriv [0, 0, 0] qC y) := funext fun y ↦ by
    have h3_d00 : coordinateDeriv [0, 0] (fun z ↦ -2 * Complex.I * coordinateDeriv [0] qC z) y =
        -2 * Complex.I * coordinateDeriv [0, 0, 0] qC y := by
      rw [coordDeriv_cons_1d [0], show coordinateDeriv [0] (fun w ↦ -2 * Complex.I *
          coordinateDeriv [0] qC w) = fun w ↦ -2 * Complex.I * coordinateDeriv [0, 0] qC w from
          funext fun w ↦ by rw [coordDeriv0_const_mul_1d (-2 * Complex.I) _
            ((hqC.coordinateDeriv [0]).differentiable (by simp) w), ← coordDeriv_cons_1d [0] qC w],
        coordDeriv0_const_mul_1d (-2 * Complex.I) _ ((hqC.coordinateDeriv [0, 0]).differentiable
          (by simp) y), ← coordDeriv_cons_1d [0, 0] qC y]
    rw [schrodPoly1D, h4, h3]; dsimp only; rw [congrFun h4_d0 y, h3_d00]; ring
  have hderiv_quad (a b : ℂ) : coordinateDeriv [0] (fun y ↦ a * qC y * coordinateDeriv [0] qC y +
      b * coordinateDeriv [0, 0, 0] qC y) x = a * (qC x * coordinateDeriv [0, 0] qC x +
        coordinateDeriv [0] qC x ^ 2) + b * coordinateDeriv [0, 0, 0, 0] qC x := by
    rw [coordDeriv0_add_1d (fun y ↦ a * qC y * coordinateDeriv [0] qC y)
        (fun y ↦ b * coordinateDeriv [0, 0, 0] qC y) ((hd0.const_mul a).mul hd1)
        (hd3.const_mul b), coordDeriv0_mul_1d (fun y ↦ a * qC y) (coordinateDeriv [0] qC)
        (hd0.const_mul a) hd1, coordDeriv0_const_mul_1d a qC hd0, ← coordDeriv_cons_1d [0] qC,
      coordDeriv0_const_mul_1d b _ hd3, ← coordDeriv_cons_1d [0, 0, 0] qC x]; ring
  have h5_d0 : coordinateDeriv [0] (fun y ↦ Complex.I * (6 * qC y * coordinateDeriv [0] qC y +
      4 * coordinateDeriv [0, 0, 0] qC y)) x =
        Complex.I * (6 * (qC x * coordinateDeriv [0, 0] qC x +
        coordinateDeriv [0] qC x ^ 2) + 4 * coordinateDeriv [0, 0, 0, 0] qC x) := by
    rw [coordDeriv0_const_mul_1d Complex.I (fun y ↦ 6 * qC y * coordinateDeriv [0] qC y +
      4 * coordinateDeriv [0, 0, 0] qC y)
      (((hd0.const_mul 6).mul hd1).add (hd3.const_mul 4)), hderiv_quad 6 4]
  rw [schrodPoly1D, h5, h4]; dsimp only
  rw [h5_d0, coordDeriv_cons_1d [0] (fun z ↦ qC z ^ 2 + 3 * coordinateDeriv [0, 0] qC z) x,
    h4_d0, hderiv_quad 2 3, show List.replicate 1 (0 : Fin 1) = [0] from rfl,
    show List.replicate 2 (0 : Fin 1) = [0, 0] from rfl,
    show List.replicate 4 (0 : Fin 1) = [0, 0, 0, 0] from rfl, ← coordDeriv_ofReal_1d [0] hq x,
    ← coordDeriv_ofReal_1d [0, 0] hq x, ← coordDeriv_ofReal_1d [0, 0, 0, 0] hq x]
  linear_combination 2 * (6 * (qC x * coordinateDeriv [0, 0] qC x +
    coordinateDeriv [0] qC x ^ 2) + 4 * coordinateDeriv [0, 0, 0, 0] qC x) * Complex.I_mul_I

/-- **Explicit order-`-8` (`j = 6`) 1D Kohn--Nirenberg interior symbol of $G_q$**:
$\sigma_{-8}(G_q)(x, \xi) = -(q(x)^3 + 13 q(x) q''(x) + 10 (q'(x))^2 + 5 q^{(4)}(x)) |\xi|^{-8}$. -/
theorem interiorSymbolCoeff_schrodingerGreen_1d_six
    {Ω : Opens (CoordinateSpace 1)} (hΩ : IsBounded (Ω : Set (CoordinateSpace 1)))
    (q : SmoothNonnegPotential Ω) {x ξ : CoordinateSpace 1} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    interiorSymbolCoeff (hasInteriorRightSymbol_schrodingerGreen hΩ q) 6 x ξ = -(((q.eval x ^ 3 +
          13 * q.eval x * coordinateDeriv (A := ℝ) (List.replicate 2 0) q.eval x +
          10 * coordinateDeriv (A := ℝ) (List.replicate 1 0) q.eval x ^ 2 +
          5 * coordinateDeriv (A := ℝ) (List.replicate 4 0) q.eval x) *
        ‖ξ‖ ^ (-8 : ℝ) : ℝ) : ℂ) := by
  obtain ⟨η, hη, -⟩ :=
    exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  have hp := isElliptic_principal_divSchrodClassical (fun _ : CoordinateSpace 1 ↦ 1)
    (smoothExtPotential q η) contDiff_const (contDiff_smoothExtPotential q η) (fun _ ↦ one_ne_zero)
  have hev := smoothExtPotential_eventuallyEq q (hη x rfl)
  have hpow8 : (ξ 0 : ℂ)⁻¹ ^ (6 + 2) = ((‖ξ‖ ^ (-8 : ℝ) : ℝ) : ℂ) := by
    have h2 : (ξ 0 : ℂ)⁻¹ ^ 2 = ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (norm_nonneg ξ),
        Real.rpow_natCast, norm_sq_1d, inv_pow]; push_cast; rfl
    rw [show 6 + 2 = 2 * 4 by norm_num, pow_mul, h2, ← Complex.ofReal_pow,
      ← Real.rpow_natCast (‖ξ‖ ^ (-2 : ℝ)) 4, ← Real.rpow_mul (norm_nonneg ξ)]; norm_num
  rw [interiorSymbolCoeff_schrodingerGreen_eq_rightInverse hΩ q hx hξ (hη x rfl) hp 6,
    schrod_rightInverseTerms_1d_eq (contDiff_smoothExtPotential q η) hp 6 x hξ, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
    schrodPoly1D_six_eq (contDiff_smoothExtPotential q η) x, hev.self_of_nhds,
    (hev.coordinateDeriv (List.replicate 2 0)).self_of_nhds,
    (hev.coordinateDeriv (List.replicate 1 0)).self_of_nhds,
    (hev.coordinateDeriv (List.replicate 4 0)).self_of_nhds, hpow8]; push_cast; ring
private lemma contDiffOn_linear1D (c : ℝ) :
    ContDiffOn ℝ ∞ (fun y : CoordinateSpace 1 ↦ 2 + c * y 0) univ :=
  (contDiff_const.add (contDiff_const.mul
    (EuclideanSpace.proj (0 : Fin 1) : CoordinateSpace 1 →L[ℝ] ℝ).contDiff)).contDiffOn
private noncomputable def linear1DPotential (c : ℝ) (hc : |c| ≤ 2) :
    SmoothNonnegPotential (unitBallOpens 1) :=
  SmoothNonnegPotential.ofContDiffOn isOpen_univ (subset_univ _)
    (fun y : CoordinateSpace 1 ↦ 2 + c * y 0) (contDiffOn_linear1D c) fun y hy ↦ by
      have hy0 : |y 0| ≤ 1 := (PiLp.norm_apply_le y 0).trans (mem_closedBall_zero_iff.mp
        (isClosed_closedBall.closure_subset_iff.mpr
          (coe_unitBallOpens 1 ▸ ball_subset_closedBall) hy))
      nlinarith [abs_le.mp hc, abs_le.mp hy0]
private lemma linear1DPotential_eval {c : ℝ} (hc : |c| ≤ 2) {y : CoordinateSpace 1}
    (hy : y ∈ unitBallOpens 1) : (linear1DPotential c hc).eval y = 2 + c * y 0 := by
  rw [SmoothNonnegPotential.eval_eq_toSmooth_eval, SmoothOnClosure.eval_of_mem _ hy,
    SmoothNonnegPotential.toSmooth_apply, linear1DPotential,
    SmoothNonnegPotential.ofContDiffOn_apply]
private lemma linear1DPotential_deriv1_eq {c : ℝ} (hc : |c| ≤ 2) {y : CoordinateSpace 1}
    (hy : y ∈ unitBallOpens 1) :
    coordinateDeriv (A := ℝ) [0] (linear1DPotential c hc).eval y = c := by
  have hev : (linear1DPotential c hc).eval =ᶠ[𝓝 y] fun z ↦ 2 + c * z 0 :=
    Filter.eventuallyEq_of_mem ((unitBallOpens 1).isOpen.mem_nhds hy)
      fun _ hz ↦ linear1DPotential_eval hc hz
  have hd : HasFDerivAt (fun z : CoordinateSpace 1 ↦ 2 + c * z 0)
      (c • (EuclideanSpace.proj (0 : Fin 1) : CoordinateSpace 1 →L[ℝ] ℝ)) y :=
    ((EuclideanSpace.proj (0 : Fin 1) : CoordinateSpace 1 →L[ℝ] ℝ).hasFDerivAt.const_mul
      c).const_add 2
  rw [(hev.coordinateDeriv [0]).self_of_nhds, coordDeriv0_eq_fderiv, hd.fderiv]; simp
private lemma linear1DPotential_deriv2_eq {c : ℝ} (hc : |c| ≤ 2) {y : CoordinateSpace 1}
    (hy : y ∈ unitBallOpens 1) :
    coordinateDeriv (A := ℝ) [0, 0] (linear1DPotential c hc).eval y = 0 := by
  have hev : coordinateDeriv (A := ℝ) [0] (linear1DPotential c hc).eval =ᶠ[𝓝 y]
      fun _ ↦ c := Filter.eventuallyEq_of_mem ((unitBallOpens 1).isOpen.mem_nhds hy)
    fun _ hz ↦ linear1DPotential_deriv1_eq hc hz
  rw [coordDeriv_cons_1d [0], (hev.coordinateDeriv [0]).self_of_nhds,
    coordinateDeriv_const _ (by simp : ([0] : List (Fin 1)) ≠ []), Pi.zero_apply]
private lemma linear1DPotential_deriv4_zero {c : ℝ} (hc : |c| ≤ 2) :
    coordinateDeriv (A := ℝ) (List.replicate 4 0) (linear1DPotential c hc).eval 0 = 0 := by
  have h0_mem : (0 : CoordinateSpace 1) ∈ unitBallOpens 1 := by
    rw [← SetLike.mem_coe, coe_unitBallOpens]; exact mem_ball_self zero_lt_one
  have hev : coordinateDeriv (A := ℝ) [0, 0] (linear1DPotential c hc).eval =ᶠ[
      𝓝 (0 : CoordinateSpace 1)] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem ((unitBallOpens 1).isOpen.mem_nhds h0_mem)
      fun _ hy ↦ linear1DPotential_deriv2_eq hc hy
  rw [show List.replicate 4 (0 : Fin 1) = [0, 0] ++ [0, 0] from rfl,
    coordinateDeriv_append, (hev.coordinateDeriv [0, 0]).self_of_nhds,
    coordinateDeriv_const _ (by simp), Pi.zero_apply]
private lemma symbol6_linear1D (c : ℝ) (hc : |c| ≤ 2) {ξ : CoordinateSpace 1} (hξ : ξ ≠ 0) :
    interiorSymbolCoeff (hasInteriorRightSymbol_schrodingerGreen (isBounded_unitBallOpens 1)
      (linear1DPotential c hc)) 6 0 ξ = -(((8 + 10 * c ^ 2 : ℝ) * ‖ξ‖ ^ (-8 : ℝ) : ℝ) : ℂ) := by
  have h0 : (0 : CoordinateSpace 1) ∈ unitBallOpens 1 := by
    rw [← SetLike.mem_coe, coe_unitBallOpens]; exact mem_ball_self zero_lt_one
  rw [interiorSymbolCoeff_schrodingerGreen_1d_six _ _ h0 hξ, linear1DPotential_eval hc h0,
    show List.replicate 1 (0 : Fin 1) = [0] from rfl, linear1DPotential_deriv1_eq hc h0,
    show List.replicate 2 (0 : Fin 1) = [0, 0] from rfl, linear1DPotential_deriv2_eq hc h0,
    linear1DPotential_deriv4_zero hc, show (0 : CoordinateSpace 1) 0 = 0 from rfl]; push_cast; ring

/-- **General random-field moment obstruction**:
two uniformly $C^N$-bounded random potentials $q_A, q_B$ on $B(0, 1) \subset \mathbb{R}^1$ can
have identical pointwise distribution and pointwise moments $\mathbb{E}[q(0)^k]$ of all orders
$k \ge 0$ (and identical $\mathbb{E} q$), yet $\sigma_{-8}(\overline{G}_A)(0, \xi) \ne
\sigma_{-8}(\overline{G}_B)(0, \xi)$ and $\overline{G}_A \ne \overline{G}_B$. -/
theorem general_random_green_moment_obstruction :
    let Ω := unitBallOpens 1; let hΩ := isBounded_unitBallOpens 1
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (qA qB : Bool → SmoothNonnegPotential Ω)
      (hqA : IsUniformlyCNBoundedPotential hΩ μ qA)
      (hqB : IsUniformlyCNBoundedPotential hΩ μ qB), qA true ≠ qA false ∧
      meanSmoothNonnegPotential hΩ hqA = meanSmoothNonnegPotential hΩ hqB ∧
      Measure.map (fun b ↦ (qA b).eval 0) μ = Measure.map (fun b ↦ (qB b).eval 0) μ ∧
      (∀ k : ℕ, ∫ b, (qA b).eval 0 ^ k ∂μ = ∫ b, (qB b).eval 0 ^ k ∂μ) ∧
      (∀ ξ : CoordinateSpace 1, ξ ≠ 0 →
        interiorSymbolCoeff (hasInteriorRightSymbol_averagedSchrodingerGreen hΩ hqA) 6 0 ξ ≠
          interiorSymbolCoeff (hasInteriorRightSymbol_averagedSchrodingerGreen hΩ hqB) 6 0 ξ) ∧
      averagedSchrodingerGreen hΩ hqA ≠ averagedSchrodingerGreen hΩ hqB := by
  let μ := twoAtomBoolMeasure (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_twoAtomBoolMeasure _ _
  let qPlus := linear1DPotential 1 (by norm_num)
  let qMinus := linear1DPotential (-1) (by norm_num)
  let qTwo := linear1DPotential 0 (by norm_num)
  let qA : Bool → SmoothNonnegPotential (unitBallOpens 1) := fun b ↦ cond b qPlus qMinus
  let qB : Bool → SmoothNonnegPotential (unitBallOpens 1) := fun _ ↦ qTwo
  have hqA := isUniformlyCNBoundedPotential_twoAtomBool (isBounded_unitBallOpens 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) qPlus qMinus
  have hqB := IsUniformlyCNBoundedPotential.const (isBounded_unitBallOpens 1) μ qTwo
  have h0_mem : (0 : CoordinateSpace 1) ∈ unitBallOpens 1 := by
    rw [← SetLike.mem_coe, coe_unitBallOpens]; exact mem_ball_self zero_lt_one
  have hqA0 (b : Bool) : (qA b).eval 0 = 2 := by
    cases b <;> [change qMinus.eval 0 = 2; change qPlus.eval 0 = 2] <;>
      rw [linear1DPotential_eval _ h0_mem] <;> norm_num
  have hqB0 (b : Bool) : (qB b).eval 0 = 2 := by
    change qTwo.eval 0 = 2; rw [linear1DPotential_eval _ h0_mem]; norm_num
  have hsym6_ne (ξ : CoordinateSpace 1) (hξ : ξ ≠ 0) :
      interiorSymbolCoeff (hasInteriorRightSymbol_averagedSchrodingerGreen
        (isBounded_unitBallOpens 1) hqA) 6 0 ξ ≠
      interiorSymbolCoeff (hasInteriorRightSymbol_averagedSchrodingerGreen
        (isBounded_unitBallOpens 1) hqB) 6 0 ξ := fun heq ↦ by
    rw [interiorSymbolCoeff_averagedSchrodingerGreen (isBounded_unitBallOpens 1) hqA 6 0 ξ,
      interiorSymbolCoeff_averagedSchrodingerGreen (isBounded_unitBallOpens 1) hqB 6 0 ξ,
      integral_twoAtomBoolMeasure, integral_twoAtomBoolMeasure] at heq
    simp only [Bool.cond_true, Bool.cond_false, symbol6_linear1D 1 (by norm_num) hξ,
      symbol6_linear1D (-1) (by norm_num) hξ, symbol6_linear1D 0 (by norm_num) hξ] at heq
    norm_num at heq
    have hre : (2⁻¹ : ℝ) * -((18 : ℝ) * ‖ξ‖ ^ (-8 : ℝ)) + (2⁻¹ : ℝ) * -((18 : ℝ) *
        ‖ξ‖ ^ (-8 : ℝ)) = (2⁻¹ : ℝ) * -((8 : ℝ) * ‖ξ‖ ^ (-8 : ℝ)) +
        (2⁻¹ : ℝ) * -((8 : ℝ) * ‖ξ‖ ^ (-8 : ℝ)) :=
      Complex.ofReal_injective (by simpa [smul_eq_mul] using heq)
    nlinarith [Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ) (-8 : ℝ)]
  refine ⟨μ, inferInstance, qA, qB, hqA, hqB, ?_, ?_, ?_, ?_, hsym6_ne, ?_⟩
  · intro heq; let x₁ : CoordinateSpace 1 := EuclideanSpace.single 0 (1 / 2 : ℝ)
    have hx₁ : x₁ ∈ unitBallOpens 1 := by
      rw [← SetLike.mem_coe, coe_unitBallOpens, mem_ball_zero_iff, PiLp.norm_single]; norm_num
    have hval := congrArg (fun p : SmoothNonnegPotential (unitBallOpens 1) ↦ p.eval x₁) heq
    dsimp only [qA, Bool.cond_true, Bool.cond_false] at hval
    rw [linear1DPotential_eval _ hx₁, linear1DPotential_eval _ hx₁,
      show x₁ 0 = 1 / 2 by simp [x₁]] at hval; norm_num at hval
  · refine smoothNonnegPotential_eq_of_eval_eqOn_open fun x hx ↦ ?_
    rw [meanSmoothNonnegPotential_eval, meanSmoothNonnegPotential_eval,
      integral_twoAtomBoolMeasure, integral_twoAtomBoolMeasure]
    simp only [qA, qB, Bool.cond_true, Bool.cond_false, smul_eq_mul]
    rw [linear1DPotential_eval _ hx, linear1DPotential_eval _ hx, linear1DPotential_eval _ hx]
    ring
  · rw [show (fun b ↦ (qA b).eval 0) = fun _ ↦ (2 : ℝ) from funext hqA0,
      show (fun b ↦ (qB b).eval 0) = fun _ ↦ (2 : ℝ) from funext hqB0]
  · intro k; simp_rw [hqA0, hqB0]
  · exact fun hG ↦ hsym6_ne (eVec 0) (eVec_zero_ne_zero 1) (interiorSymbolCoeff_op_congr hG
      (hasInteriorRightSymbol_averagedSchrodingerGreen (isBounded_unitBallOpens 1) hqA)
      (hasInteriorRightSymbol_averagedSchrodingerGreen (isBounded_unitBallOpens 1) hqB) 6 0
      (eVec 0))
end GeneralRandomObstruction

/-! ### 4. Finite-Dimensional Random Potential Models -/

section FiniteDimensionalModel
private lemma cNorm_sum_le {n : ℕ} {ι : Type*} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (N : ℕ) (s : Finset ι)
    (f : ι → SmoothOnClosure Ω) : (∑ j ∈ s, f j).cNorm hΩ N ≤ ∑ j ∈ s, (f j).cNorm hΩ N := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hsm := (0 : SmoothOnClosure Ω).cNorm_smul hΩ N 0
    rw [show (0 : ℝ) • (0 : SmoothOnClosure Ω) = 0 from SmoothOnClosure.ext fun _ ↦ by simp,
      abs_zero, zero_mul] at hsm; simp [hsm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((f a).cNorm_add_le hΩ N _).trans (add_le_add le_rfl ih)
private lemma ae_mem_of_map_compl_eq_zero {𝒳 α : Type*} [MeasurableSpace 𝒳] [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure 𝒳} {X : 𝒳 → α}
    (hX : Measurable X) {K : Set α} (hK : IsCompact K) (hsupp : (μ.map X) Kᶜ = 0) :
    ∀ᵐ s ∂μ, X s ∈ K := by
  rw [ae_iff]; exact (Measure.map_apply hX hK.isClosed.measurableSet.compl).symm.trans hsupp

/-- A compactly supported finite-dimensional random potential
$q_X = q_0 + \sum_{j=1}^d X_j V_j \in \mathcal{Q}_+^\infty(\Omega)$ is uniformly
$C^N(\overline{\Omega})$-bounded. -/
theorem isUniformlyCNBoundedPotential_of_finiteDim {n d : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (q₀ : SmoothOnClosure Ω)
    (V : Fin d → SmoothOnClosure Ω) {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {X : 𝒳 → Fin d → ℝ} (hX : Measurable X) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hsupp : (μ.map X) Kᶜ = 0) {qX : 𝒳 → SmoothNonnegPotential Ω} (hqX_meas : Measurable qX)
    (hqX_eq : ∀ᵐ s ∂μ, (qX s).toSmooth = q₀ + ∑ j : Fin d, X s j • V j) :
    IsUniformlyCNBoundedPotential hΩ μ qX := by
  refine ⟨hqX_meas, fun N ↦ ?_⟩; obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨q₀.cNorm hΩ N + ∑ j : Fin d, max 0 R * (V j).cNorm hΩ N, ?_⟩
  filter_upwards [ae_mem_of_map_compl_eq_zero hX hK hsupp, hqX_eq] with s hsK hs_eq; rw [hs_eq]
  refine (q₀.cNorm_add_le hΩ N _).trans (add_le_add le_rfl ((cNorm_sum_le hΩ N _ _).trans ?_))
  refine Finset.sum_le_sum fun j _ ↦ ?_; rw [SmoothOnClosure.cNorm_smul]
  exact mul_le_mul_of_nonneg_right (((Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm
    (X s) j).trans (mem_closedBall_zero_iff.mp (hR hsK)))).trans (le_max_right 0 R))
    ((V j).cNorm_nonneg hΩ N)
private lemma iteratedCoordDeriv_add {n : ℕ} {Ω : Opens (CoordinateSpace n)} (w : List (Fin n))
    (q₁ q₂ : SmoothOnClosure Ω) :
    (q₁ + q₂).iteratedCoordDeriv w = q₁.iteratedCoordDeriv w + q₂.iteratedCoordDeriv w := by
  induction w with
  | nil => simp
  | cons i w ih => simp only [SmoothOnClosure.iteratedCoordDeriv_cons, ih]; ext; simp
private lemma iteratedCoordDeriv_sum {n : ℕ} {ι : Type*} {Ω : Opens (CoordinateSpace n)}
    (w : List (Fin n)) (s : Finset ι) (f : ι → SmoothOnClosure Ω) :
    (∑ j ∈ s, f j).iteratedCoordDeriv w = ∑ j ∈ s, (f j).iteratedCoordDeriv w := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    induction w with
    | nil => simp
    | cons i w ih => simp only [SmoothOnClosure.iteratedCoordDeriv_cons, ih]; ext; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, iteratedCoordDeriv_add, ih]
private lemma smoothOnClosure_eval_sum_of_mem {n : ℕ} {ι : Type*} {Ω : Opens (CoordinateSpace n)}
    {x : CoordinateSpace n} (hx : x ∈ Ω) (s : Finset ι) (f : ι → SmoothOnClosure Ω) :
    (∑ j ∈ s, f j).eval x = ∑ j ∈ s, (f j).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp [SmoothOnClosure.eval_of_mem _ hx]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothOnClosure.eval_of_mem _ hx,
      SmoothOnClosure.add_apply, ← SmoothOnClosure.eval_of_mem (f a) hx,
      ← SmoothOnClosure.eval_of_mem (∑ j ∈ s, f j) hx, ih]
private lemma coordinateDeriv_finiteDim_eval {n d : ℕ} {Ω : Opens (CoordinateSpace n)}
    (q₀ : SmoothOnClosure Ω) (V : Fin d → SmoothOnClosure Ω) (y : Fin d → ℝ) (w : List (Fin n))
    {x : CoordinateSpace n} (hx : x ∈ Ω) :
    coordinateDeriv (A := ℝ) w (q₀ + ∑ j : Fin d, y j • V j).eval x =
      coordinateDeriv (A := ℝ) w q₀.eval x +
        ∑ j : Fin d, y j * coordinateDeriv (A := ℝ) w (V j).eval x := by
  have hsmul : ∀ (c : ℝ) (q : SmoothOnClosure Ω),
      (c • q).iteratedCoordDeriv w = c • q.iteratedCoordDeriv w := fun c q ↦ by
    induction w with
    | nil => simp
    | cons i w ih => simp only [SmoothOnClosure.iteratedCoordDeriv_cons, ih]; ext; simp
  rw [← SmoothOnClosure.iteratedCoordDeriv_eval_of_mem w _ hx, iteratedCoordDeriv_add,
    iteratedCoordDeriv_sum, SmoothOnClosure.eval_of_mem _ hx, SmoothOnClosure.add_apply,
    ← SmoothOnClosure.eval_of_mem (q₀.iteratedCoordDeriv w) hx,
    ← SmoothOnClosure.eval_of_mem (∑ j : Fin d, (y j • V j).iteratedCoordDeriv w) hx,
    SmoothOnClosure.iteratedCoordDeriv_eval_of_mem w q₀ hx, smoothOnClosure_eval_sum_of_mem hx]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [hsmul, SmoothOnClosure.eval_of_mem _ hx, SmoothOnClosure.smul_apply,
    ← SmoothOnClosure.eval_of_mem ((V j).iteratedCoordDeriv w) hx,
    SmoothOnClosure.iteratedCoordDeriv_eval_of_mem w (V j) hx]
private lemma mvMonomial_integrable_of_compactSupport {d : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsFiniteMeasure μ] {X : 𝒳 → Fin d → ℝ} (hX : Measurable X)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hsupp : (μ.map X) Kᶜ = 0) (β : Fin d → ℕ) :
    Integrable (fun s ↦ ∏ j : Fin d, X s j ^ β j) μ := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hmeas : Measurable fun s ↦ ∏ j : Fin d, X s j ^ β j := Finset.measurable_prod Finset.univ
    fun j _ ↦ ((continuous_apply j).measurable.comp hX).pow_const (β j)
  refine (integrable_const (∏ j : Fin d, max 1 R ^ β j)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_mem_of_map_compl_eq_zero hX hK hsupp] with s hsK
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_; rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (((Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm
    (X s) j).trans (mem_closedBall_zero_iff.mp (hR hsK)))).trans (le_max_right 1 R)) (β j)
private def affineFiberDeg {d r : ℕ} (t : Finset (Fin r)) (p : ∀ ν ∈ t, Fin d) : Fin d → ℕ :=
  fun j ↦ {x ∈ t.attach | p x.1 x.2 = j}.card
private lemma sum_affineFiberDeg_le {d r : ℕ} (t : Finset (Fin r)) (p : ∀ ν ∈ t, Fin d) :
    ∑ j : Fin d, affineFiberDeg t p j ≤ r := by
  have hcard := Finset.card_eq_sum_card_fiberwise (s := t.attach)
    (t := (Finset.univ : Finset (Fin d))) (f := fun x ↦ p x.1 x.2) (fun _ _ ↦ Finset.mem_univ _)
  have hle : t.attach.card ≤ r := by simpa using Finset.card_le_univ t
  change ∑ j : Fin d, {x ∈ t.attach | p x.1 x.2 = j}.card ≤ r; omega
private lemma integral_prod_affine_aux {d r : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsFiniteMeasure μ] {X : 𝒳 → Fin d → ℝ} (hX : Measurable X)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hsupp : (μ.map X) Kᶜ = 0)
    (a : Fin r → ℝ) (b : Fin r → Fin d → ℝ) :
    (∫ s, (∏ ν : Fin r, (a ν + ∑ j : Fin d, X s j * b ν j)) ∂μ) =
      ∑ t ∈ (Finset.univ : Finset (Fin r)).powerset,
        ∑ p ∈ t.pi (fun _ ↦ (Finset.univ : Finset (Fin d))),
          ((∏ ν ∈ Finset.univ \ t, a ν) * ∏ x ∈ t.attach, b x.1 (p x.1 x.2)) *
            ∫ s, (∏ j : Fin d, X s j ^ affineFiberDeg t p j) ∂μ := by
  have hpt : ∀ y : Fin d → ℝ, (∏ ν : Fin r, (a ν + ∑ j : Fin d, y j * b ν j)) =
      ∑ t ∈ (Finset.univ : Finset (Fin r)).powerset,
        ∑ p ∈ t.pi (fun _ ↦ (Finset.univ : Finset (Fin d))),
          ((∏ ν ∈ Finset.univ \ t, a ν) * ∏ x ∈ t.attach, b x.1 (p x.1 x.2)) *
            ∏ j : Fin d, y j ^ affineFiberDeg t p j := fun y ↦ by
    simp_rw [add_comm (a _)]; rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.prod_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.prod_mul_distrib]
    have hfib : (∏ x ∈ t.attach, y (p x.1 x.2)) = ∏ j : Fin d, y j ^ affineFiberDeg t p j := by
      rw [← Finset.prod_fiberwise_of_maps_to (s := t.attach) (t := (Finset.univ : Finset (Fin d)))
        (g := fun x ↦ p x.1 x.2) (fun _ _ ↦ Finset.mem_univ _) (fun x ↦ y (p x.1 x.2))]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [Finset.prod_congr rfl fun x hx ↦ congrArg y (Finset.mem_filter.mp hx).2,
          Finset.prod_const]; rfl
    rw [hfib]; ring
  have hIp : ∀ (t : Finset (Fin r)) (p : ∀ ν ∈ t, Fin d), Integrable (fun s ↦
      ((∏ ν ∈ Finset.univ \ t, a ν) * ∏ x ∈ t.attach, b x.1 (p x.1 x.2)) *
        ∏ j : Fin d, X s j ^ affineFiberDeg t p j) μ := fun t p ↦
    (mvMonomial_integrable_of_compactSupport hX hK hsupp (affineFiberDeg t p)).const_mul _
  simp_rw [hpt]; rw [integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun p _ ↦ hIp t p]
  exact Finset.sum_congr rfl fun t _ ↦ (integral_finsetSum _ fun p _ ↦ hIp t p).trans
    (Finset.sum_congr rfl fun p _ ↦ integral_const_mul _ _)
private lemma integrable_lowerMonomialProd {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsFiniteMeasure μ] {q : 𝒳 → SmoothNonnegPotential Ω}
    (hq : IsUniformlyCNBoundedPotential hΩ μ q) {x : CoordinateSpace n} (hx : x ∈ Ω)
    (k : ℕ) (m : Fin (schrodLowerMonomialCount n k)) :
    Integrable (fun s ↦ ∏ ν : Fin (schrodLowerMonomialDeg n k m),
      coordinateDeriv (A := ℝ) (schrodLowerMonomialWord n k m ν) (q s).eval x) μ := by
  let r := schrodLowerMonomialDeg n k m
  choose Cw hCw using fun ν : Fin r ↦ hq.2 (schrodLowerMonomialWord n k m ν).length
  let C : ℝ := 1 + ∑ ν : Fin r, max 0 (Cw ν)
  have hmeas_fac (ν : Fin r) : Measurable fun s ↦ coordinateDeriv (A := ℝ)
      (schrodLowerMonomialWord n k m ν) (q s).eval x := by
    rw [show (fun s ↦ coordinateDeriv (A := ℝ) (schrodLowerMonomialWord n k m ν) (q s).eval x) =
        fun s ↦ ((q s).toSmooth.iteratedCoordDeriv (schrodLowerMonomialWord n k m ν)).eval x from
        funext fun s ↦ by rw [SmoothNonnegPotential.eval_eq_toSmooth_eval,
          ← SmoothOnClosure.iteratedCoordDeriv_eval_of_mem _ _ hx]]
    exact (SmoothOnClosure.continuous_eval_pt x).measurable.comp
      ((SmoothOnClosure.continuous_iteratedCoordDeriv _).measurable.comp
        (SmoothNonnegPotential.continuous_toSmooth.measurable.comp hq.1))
  refine (integrable_const (C ^ r)).mono' (Finset.measurable_prod Finset.univ
    fun ν _ ↦ hmeas_fac ν).aestronglyMeasurable ((ae_all_iff.mpr hCw).mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun ν _ ↦ ?_).trans_eq
    (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  rw [SmoothNonnegPotential.eval_eq_toSmooth_eval,
    ← SmoothOnClosure.iteratedCoordDeriv_eval_of_mem _ _ hx, SmoothOnClosure.eval_of_mem _ hx]
  have hcd := (q s).toSmooth.cNorm_iteratedCoordDeriv_le hΩ 0 (schrodLowerMonomialWord n k m ν)
  rw [zero_add] at hcd
  exact (((q s).toSmooth.iteratedCoordDeriv (schrodLowerMonomialWord n k m
    ν)).abs_apply_le_cNorm hΩ 0 ⟨x, subset_closure hx⟩ |>.trans hcd |>.trans (hs ν)).trans
    ((le_max_right 0 (Cw ν)).trans ((Finset.single_le_sum (fun _ _ ↦ le_max_left 0 _)
      (Finset.mem_univ ν)).trans (le_add_of_nonneg_left zero_le_one)))
private lemma integral_schrodSymbol_even_aux {n : ℕ} [NeZero n] {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {qX : 𝒳 → SmoothNonnegPotential Ω}
    (hqX : IsUniformlyCNBoundedPotential hΩ μ qX) {k : ℕ} (hk : 1 ≤ k)
    {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    (∫ s, interiorSymbolCoeff (hasInteriorRightSymbol_schrodingerGreen hΩ (qX s))
      (2 * k) x ξ ∂μ) = ((-1 : ℂ) ^ k * ((∫ s, (qX s).eval x ^ k ∂μ : ℝ) : ℂ) *
      ((‖ξ‖ ^ (-(2 * (k : ℝ) + 2)) : ℝ) : ℂ)) +
    ∑ m : Fin (schrodLowerMonomialCount n k), schrodLowerMonomialCoeff n k ξ m *
      ((∫ s, (∏ ν : Fin (schrodLowerMonomialDeg n k m), coordinateDeriv (A := ℝ)
        (schrodLowerMonomialWord n k m ν) (qX s).eval x) ∂μ : ℝ) : ℂ) := by
  simp_rw [interiorSymbolCoeff_schrodingerGreen_even_eq hΩ _ hk hx hξ]
  have hInt1 : Integrable (fun s ↦ (-1 : ℂ) ^ k *
      (((qX s).eval x ^ k * ‖ξ‖ ^ (-(2 * (k : ℝ) + 2)) : ℝ) : ℂ)) μ := by
    simpa [Complex.ofRealCLM_apply] using ((Complex.ofRealCLM.integrable_comp
      (integrable_smoothNonnegPotential_pow_eval hΩ hqX hx k)).mul_const
      ((‖ξ‖ ^ (-(2 * (k : ℝ) + 2)) : ℝ) : ℂ)).const_mul ((-1 : ℂ) ^ k)
  have hInt2 (m) : Integrable (fun s ↦ schrodLowerMonomialCoeff n k ξ m *
      ∏ ν : Fin (schrodLowerMonomialDeg n k m), (coordinateDeriv (A := ℝ)
        (schrodLowerMonomialWord n k m ν) (qX s).eval x : ℂ)) μ := by
    simpa [Complex.ofRealCLM_apply, Complex.ofReal_prod] using (Complex.ofRealCLM.integrable_comp
      (integrable_lowerMonomialProd hΩ hqX hx k m)).const_mul (schrodLowerMonomialCoeff n k ξ m)
  rw [integral_add hInt1 (integrable_finsetSum _ fun m _ ↦ hInt2 m),
    integral_finsetSum _ fun m _ ↦ hInt2 m]; congr 1
  · rw [show (fun s ↦ (-1 : ℂ) ^ k * (((qX s).eval x ^ k * ‖ξ‖ ^ (-(2 * (k : ℝ) + 2)) : ℝ) : ℂ)) =
        fun s ↦ (-1 : ℂ) ^ k * Complex.ofRealCLM ((qX s).eval x ^ k) *
        ((‖ξ‖ ^ (-(2 * (k : ℝ) + 2)) : ℝ) : ℂ) from
        funext fun s ↦ by simp [Complex.ofRealCLM_apply, mul_assoc],
      integral_mul_const, integral_const_mul, Complex.ofRealCLM.integral_comp_comm
        (integrable_smoothNonnegPotential_pow_eval hΩ hqX hx k), Complex.ofRealCLM_apply]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [integral_const_mul]; congr 1
    rw [show (fun s ↦ ∏ ν : Fin (schrodLowerMonomialDeg n k m), (coordinateDeriv (A := ℝ)
          (schrodLowerMonomialWord n k m ν) (qX s).eval x : ℂ)) = fun s ↦ Complex.ofRealCLM
        (∏ ν : Fin (schrodLowerMonomialDeg n k m), coordinateDeriv (A := ℝ)
          (schrodLowerMonomialWord n k m ν) (qX s).eval x) from
        funext fun s ↦ by simp [Complex.ofRealCLM_apply],
      Complex.ofRealCLM.integral_comp_comm (integrable_lowerMonomialProd hΩ hqX hx k m),
      Complex.ofRealCLM_apply]
private lemma integral_finiteDim_eval_pow_aux {n d : ℕ} {Ω : Opens (CoordinateSpace n)}
    (q₀ : SmoothOnClosure Ω) (V : Fin d → SmoothOnClosure Ω) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsFiniteMeasure μ] {X : 𝒳 → Fin d → ℝ} (hX : Measurable X)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hsupp : (μ.map X) Kᶜ = 0)
    {qX : 𝒳 → SmoothNonnegPotential Ω}
    (hqX_eq : ∀ᵐ s ∂μ, (qX s).toSmooth = q₀ + ∑ j : Fin d, X s j • V j)
    {x : CoordinateSpace n} (hx : x ∈ Ω) (k : ℕ) : (∫ s, (qX s).eval x ^ k ∂μ) =
      (∑ ℓ ∈ Finset.range k, ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag ℓ,
        ((k.choose ℓ : ℝ) * q₀.eval x ^ (k - ℓ) * (Nat.multinomial Finset.univ α : ℝ) *
          ∏ j : Fin d, (V j).eval x ^ α j) * ∫ s, (∏ j : Fin d, X s j ^ α j) ∂μ) +
      ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag k,
        ((Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin d, (V j).eval x ^ α j) *
          ∫ s, (∏ j : Fin d, X s j ^ α j) ∂μ := by
  have hae_pow : (fun s ↦ (qX s).eval x ^ k) =ᵐ[μ] fun s ↦
      (∑ ℓ ∈ Finset.range k, ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag ℓ,
        ((k.choose ℓ : ℝ) * q₀.eval x ^ (k - ℓ) * (Nat.multinomial Finset.univ α : ℝ) *
          ∏ j : Fin d, (V j).eval x ^ α j) * ∏ j : Fin d, X s j ^ α j) +
      ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag k,
        ((Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin d, (V j).eval x ^ α j) *
          ∏ j : Fin d, X s j ^ α j := by
    filter_upwards [hqX_eq] with s hs
    have hcd := coordinateDeriv_finiteDim_eval q₀ V (X s)
      [] hx; simp_rw [coordinateDeriv_nil] at hcd
    have hterm (m) : (∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m,
        (Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin d, (X s j * (V j).eval x) ^ α j) =
        ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m, ((Nat.multinomial Finset.univ α : ℝ) *
          ∏ j : Fin d, (V j).eval x ^ α j) * ∏ j : Fin d, X s j ^ α j :=
      Finset.sum_congr rfl fun α _ ↦ by simp_rw [mul_pow, Finset.prod_mul_distrib]; ring
    rw [SmoothNonnegPotential.eval_eq_toSmooth_eval, hs, hcd, add_comm (q₀.eval x), add_pow,
      Finset.sum_range_succ]; congr 1
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.sum_pow_eq_sum_piAntidiag, hterm, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
    · rw [Finset.sum_pow_eq_sum_piAntidiag, hterm]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
  have hIc (c : ℝ) (α : Fin d → ℕ) : Integrable (fun s ↦ c * ∏ j : Fin d, X s j ^ α j) μ :=
    (mvMonomial_integrable_of_compactSupport hX hK hsupp α).const_mul c
  rw [integral_congr_ae hae_pow, integral_add (integrable_finsetSum _ fun ℓ _ ↦
      integrable_finsetSum _ fun α _ ↦ hIc _ α) (integrable_finsetSum _ fun α _ ↦ hIc _ α),
    integral_finsetSum _ fun ℓ _ ↦ integrable_finsetSum _ fun α _ ↦ hIc _ α,
    integral_finsetSum _ fun α _ ↦ hIc _ α]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun ℓ _ ↦ (integral_finsetSum _ fun α _ ↦
      hIc _ α).trans (Finset.sum_congr rfl fun α _ ↦ integral_const_mul _ _))
    (Finset.sum_congr rfl fun α _ ↦ integral_const_mul _ _)
private lemma finiteDim_prod_coordDeriv_ae {n d r : ℕ} {Ω : Opens (CoordinateSpace n)}
    (q₀ : SmoothOnClosure Ω) (V : Fin d → SmoothOnClosure Ω) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {X : 𝒳 → Fin d → ℝ} {qX : 𝒳 → SmoothNonnegPotential Ω}
    (hqX : ∀ᵐ s ∂μ, (qX s).toSmooth = q₀ + ∑ j : Fin d, X s j • V j)
    {x : CoordinateSpace n} (hx : x ∈ Ω) (w : Fin r → List (Fin n)) :
    (fun s ↦ ∏ ν : Fin r, coordinateDeriv (A := ℝ) (w ν) (qX s).eval x) =ᵐ[μ]
      fun s ↦ ∏ ν : Fin r, (coordinateDeriv (A := ℝ) (w ν) q₀.eval x +
        ∑ j : Fin d, X s j * coordinateDeriv (A := ℝ) (w ν) (V j).eval x) :=
  hqX.mono fun s hs ↦ Finset.prod_congr rfl fun ν _ ↦ by
    rw [SmoothNonnegPotential.eval_eq_toSmooth_eval, hs, coordinateDeriv_finiteDim_eval _ _ _ _ hx]

/-- **Finite-dimensional random potential mixed-moment recovery**: if $q_X = q_0 + \sum_{j=1}^d
X_j V_j$ with $X$
compactly supported and $V^\alpha$ ($|\alpha| = k$) linearly independent on a nonempty open
$U \Subset \Omega$ for every $k \ge 1$, the symbol of $\overline{G}_{q_X}$ determines
$\mathbb{E}[X^\alpha]$. -/
theorem finiteDim_mvMoments_eq_of_symbol_eq {n d : ℕ} [NeZero n] {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (q₀ : SmoothOnClosure Ω)
    (V : Fin d → SmoothOnClosure Ω) {U : Set (CoordinateSpace n)}
    (hU_sub : closure U ⊆ (Ω : Set (CoordinateSpace n)))
    (hV_lin : ∀ k : ℕ, 1 ≤ k → LinearIndependent ℝ
      (fun (α : {α : Fin d → ℕ // ∑ j, α j = k}) (x : U) ↦ ∏ j, (V j).eval x ^ α.1 j))
    {𝒳₁ : Type*} [MeasurableSpace 𝒳₁] {μ₁ : Measure 𝒳₁} [IsProbabilityMeasure μ₁]
    {X₁ : 𝒳₁ → Fin d → ℝ} (hX₁ : Measurable X₁) {K₁ : Set (Fin d → ℝ)} (hK₁ : IsCompact K₁)
    (hsupp₁ : (μ₁.map X₁) K₁ᶜ = 0) {qX₁ : 𝒳₁ → SmoothNonnegPotential Ω}
    (hqX₁_meas : Measurable qX₁) (hqX₁_eq : ∀ᵐ s ∂μ₁, (qX₁ s).toSmooth = q₀ + ∑ j, X₁ s j • V j)
    {𝒳₂ : Type*} [MeasurableSpace 𝒳₂] {μ₂ : Measure 𝒳₂} [IsProbabilityMeasure μ₂]
    {X₂ : 𝒳₂ → Fin d → ℝ} (hX₂ : Measurable X₂) {K₂ : Set (Fin d → ℝ)} (hK₂ : IsCompact K₂)
    (hsupp₂ : (μ₂.map X₂) K₂ᶜ = 0) {qX₂ : 𝒳₂ → SmoothNonnegPotential Ω}
    (hqX₂_meas : Measurable qX₂) (hqX₂_eq : ∀ᵐ s ∂μ₂, (qX₂ s).toSmooth = q₀ + ∑ j, X₂ s j • V j)
    (hSym : ∀ j x ξ, x ∈ Ω → ξ ≠ 0 → interiorSymbolCoeff
      (hasInteriorRightSymbol_averagedSchrodingerGreen hΩ
        (isUniformlyCNBoundedPotential_of_finiteDim
          hΩ q₀ V hX₁ hK₁ hsupp₁ hqX₁_meas hqX₁_eq)) j x ξ = interiorSymbolCoeff
      (hasInteriorRightSymbol_averagedSchrodingerGreen hΩ
        (isUniformlyCNBoundedPotential_of_finiteDim
          hΩ q₀ V hX₂ hK₂ hsupp₂ hqX₂_meas hqX₂_eq)) j x ξ) :
    ∀ α : Fin d → ℕ, ∫ s, (∏ j, X₁ s j ^ α j) ∂μ₁ = ∫ s, (∏ j, X₂ s j ^ α j) ∂μ₂ := by
  let hq₁ := isUniformlyCNBoundedPotential_of_finiteDim hΩ q₀ V hX₁ hK₁ hsupp₁ hqX₁_meas hqX₁_eq
  let hq₂ := isUniformlyCNBoundedPotential_of_finiteDim hΩ q₀ V hX₂ hK₂ hsupp₂ hqX₂_meas hqX₂_eq
  have hξ₀ := eVec_zero_ne_zero n
  have hdeg : ∀ (k : ℕ) (α : Fin d → ℕ), ∑ j : Fin d, α j = k →
      ∫ s, (∏ j, X₁ s j ^ α j) ∂μ₁ = ∫ s, (∏ j, X₂ s j ^ α j) ∂μ₂ := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · intro α hα; simp [fun j : Fin d ↦ Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hα.le)]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hpt_mom : ∀ x ∈ Ω, ∫ s, (qX₁ s).eval x ^ k ∂μ₁ = ∫ s, (qX₂ s).eval x ^ k ∂μ₂ := by
          intro x hx; have heq := hSym (2 * k) x (eVec 0) hx hξ₀
          have hlow_eq : ∀ m : Fin (schrodLowerMonomialCount n k),
              (∫ s, (∏ ν : Fin (schrodLowerMonomialDeg n k m), coordinateDeriv (A := ℝ)
                (schrodLowerMonomialWord n k m ν) (qX₁ s).eval x) ∂μ₁) =
              ∫ s, (∏ ν : Fin (schrodLowerMonomialDeg n k m), coordinateDeriv (A := ℝ)
                (schrodLowerMonomialWord n k m ν) (qX₂ s).eval x) ∂μ₂ := fun m ↦ by
            have hr_lt := Nat.lt_of_le_of_lt (schrodLowerMonomialDeg_le n k m)
              (Nat.sub_lt hk1 zero_lt_one)
            rw [integral_congr_ae (finiteDim_prod_coordDeriv_ae q₀ V hqX₁_eq hx _),
              integral_congr_ae (finiteDim_prod_coordDeriv_ae q₀ V hqX₂_eq hx _),
              integral_prod_affine_aux hX₁ hK₁ hsupp₁, integral_prod_affine_aux hX₂ hK₂ hsupp₂]
            exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun p _ ↦
              by rw [ih _ (Nat.lt_of_le_of_lt (sum_affineFiberDeg_le t p) hr_lt) _ rfl]
          rw [interiorSymbolCoeff_averagedSchrodingerGreen hΩ hq₁ (2 * k) x (eVec 0),
            interiorSymbolCoeff_averagedSchrodingerGreen hΩ hq₂ (2 * k) x (eVec 0),
            integral_schrodSymbol_even_aux hΩ hq₁ hk1 hx hξ₀,
            integral_schrodSymbol_even_aux hΩ hq₂ hk1 hx hξ₀,
            Finset.sum_congr rfl fun m _ ↦ by rw [hlow_eq m]] at heq
          have hnorm_ne : ((‖(eVec (0 : Fin n) : CoordinateSpace n)‖ ^
              (-(2 * (k : ℝ) + 2)) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ₀) _).ne'
          have hlead := add_right_cancel heq; simp only [mul_assoc] at hlead
          exact Complex.ofReal_injective
            (mul_right_cancel₀ hnorm_ne (mul_left_cancel₀ (pow_ne_zero k (by norm_num)) hlead))
        let S : Finset {α : Fin d → ℕ // ∑ j, α j = k} :=
          ((Finset.univ : Finset (Fin d)).piAntidiag k).subtype fun α ↦ ∑ j, α j = k
        let g : {α : Fin d → ℕ // ∑ j, α j = k} → ℝ := fun α ↦ (Nat.multinomial Finset.univ
          α.1 : ℝ) * (∫ s, (∏ j, X₁ s j ^ α.1 j) ∂μ₁ - ∫ s, (∏ j, X₂ s j ^ α.1 j) ∂μ₂)
        have hsum_zero : (∑ α ∈ S, g α • (fun x : U ↦ ∏ j, (V j).eval x ^ α.1 j)) = 0 := by
          ext ⟨x, hxU⟩; have hx : x ∈ Ω := hU_sub (subset_closure hxU); have h12 := hpt_mom x hx
          rw [integral_finiteDim_eval_pow_aux q₀ V hX₁ hK₁ hsupp₁ hqX₁_eq hx k,
            integral_finiteDim_eval_pow_aux q₀ V hX₂ hK₂ hsupp₂ hqX₂_eq hx k,
            Finset.sum_congr rfl fun ℓ hℓ ↦ Finset.sum_congr rfl fun α hα ↦ by
              rw [ih ℓ (Finset.mem_range.mp hℓ) α (Finset.mem_piAntidiag.mp hα).1]] at h12
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, S, g]
          rw [Finset.sum_subtype_of_mem (fun α : Fin d → ℕ ↦ ((Nat.multinomial Finset.univ α : ℝ) *
              (∫ s, (∏ j : Fin d, X₁ s j ^ α j) ∂μ₁ - ∫ s, (∏ j : Fin d, X₂ s j ^ α j) ∂μ₂)) *
              ∏ j : Fin d, (V j).eval x ^ α j) (fun α hα ↦ (Finset.mem_piAntidiag.mp hα).1)]
          simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero,
            mul_right_comm _ _ (∏ j : Fin d, (V j).eval x ^ _)]; exact add_left_cancel h12
        intro α hα
        have hg_zero := linearIndependent_iff'.mp (hV_lin k hk1) S g hsum_zero ⟨α, hα⟩
          (Finset.mem_subtype.mpr (Finset.mem_piAntidiag.mpr ⟨hα, fun j _ ↦ Finset.mem_univ j⟩))
        exact sub_eq_zero.mp ((mul_eq_zero.mp hg_zero).resolve_left
          (Nat.cast_ne_zero.mpr (Nat.multinomial_pos Finset.univ α).ne'))
  exact fun α ↦ hdeg (∑ j : Fin d, α j) α rfl

/-- **Finite-dimensional random potential law recovery**: under the hypotheses of
`finiteDim_mvMoments_eq_of_symbol_eq`, the symbol of $\overline{G}_{q_X}$ determines the law of
$X$. -/
theorem finiteDim_law_eq_of_symbol_eq {n d : ℕ} [NeZero n] {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (q₀ : SmoothOnClosure Ω)
    (V : Fin d → SmoothOnClosure Ω) {U : Set (CoordinateSpace n)}
    (hU_sub : closure U ⊆ (Ω : Set (CoordinateSpace n))) (hV_lin : ∀ k : ℕ,
      1 ≤ k → LinearIndependent ℝ (fun (α : {α : Fin d → ℕ // ∑ j, α j = k}) (x : U) ↦
        ∏ j, (V j).eval x ^ α.1 j)) {𝒳₁ : Type*} [MeasurableSpace 𝒳₁] {μ₁ : Measure 𝒳₁}
    [IsProbabilityMeasure μ₁] {X₁ : 𝒳₁ → Fin d → ℝ} (hX₁ : Measurable X₁) {K₁ : Set (Fin d → ℝ)}
    (hK₁ : IsCompact K₁) (hsupp₁ : (μ₁.map X₁) K₁ᶜ = 0) {qX₁ : 𝒳₁ → SmoothNonnegPotential Ω}
    (hqX₁_meas : Measurable qX₁) (hqX₁_eq : ∀ᵐ s ∂μ₁, (qX₁ s).toSmooth = q₀ + ∑ j, X₁ s j • V j)
    {𝒳₂ : Type*} [MeasurableSpace 𝒳₂] {μ₂ : Measure 𝒳₂} [IsProbabilityMeasure μ₂]
    {X₂ : 𝒳₂ → Fin d → ℝ} (hX₂ : Measurable X₂) {K₂ : Set (Fin d → ℝ)} (hK₂ : IsCompact K₂)
    (hsupp₂ : (μ₂.map X₂) K₂ᶜ = 0) {qX₂ : 𝒳₂ → SmoothNonnegPotential Ω}
    (hqX₂_meas : Measurable qX₂) (hqX₂_eq : ∀ᵐ s ∂μ₂, (qX₂ s).toSmooth = q₀ + ∑ j, X₂ s j • V j)
    (hSym : ∀ j x ξ, x ∈ Ω → ξ ≠ 0 → interiorSymbolCoeff
      (hasInteriorRightSymbol_averagedSchrodingerGreen hΩ
        (isUniformlyCNBoundedPotential_of_finiteDim hΩ q₀ V hX₁ hK₁ hsupp₁ hqX₁_meas hqX₁_eq))
      j x ξ = interiorSymbolCoeff (hasInteriorRightSymbol_averagedSchrodingerGreen hΩ
        (isUniformlyCNBoundedPotential_of_finiteDim hΩ q₀ V hX₂ hK₂ hsupp₂ hqX₂_meas hqX₂_eq))
      j x ξ) : μ₁.map X₁ = μ₂.map X₂ := by
  have hmom := finiteDim_mvMoments_eq_of_symbol_eq hΩ q₀ V hU_sub hV_lin
    hX₁ hK₁ hsupp₁ hqX₁_meas hqX₁_eq hX₂ hK₂ hsupp₂ hqX₂_meas hqX₂_eq hSym
  have _ : IsFiniteMeasure (μ₁.map X₁) := ⟨by rw [Measure.map_apply hX₁ .univ]; simp⟩
  have _ : IsFiniteMeasure (μ₂.map X₂) := ⟨by rw [Measure.map_apply hX₂ .univ]; simp⟩
  refine measure_eq_of_compactSupport_mvMoments_eq (hK₁.union hK₂)
    (measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_left) hsupp₁)
    (measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_right) hsupp₂) fun α ↦ ?_
  have hf_meas : Measurable fun x : Fin d → ℝ ↦ ∏ i, x i ^ α i :=
    Finset.measurable_prod Finset.univ fun i _ ↦ (continuous_apply i).measurable.pow_const (α i)
  rw [integral_map hX₁.aemeasurable hf_meas.aestronglyMeasurable,
    integral_map hX₂.aemeasurable hf_meas.aestronglyMeasurable]; exact hmom α

/-- Operator-equality form of finite-dimensional random potential law recovery. -/
theorem finiteDim_law_eq_of_averagedSchrodingerGreen_eq {n d : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (q₀ : SmoothOnClosure Ω) (V : Fin d → SmoothOnClosure Ω) {U : Set (CoordinateSpace n)}
    (hU_sub : closure U ⊆ (Ω : Set (CoordinateSpace n)))
    (hV_lin : ∀ k : ℕ, 1 ≤ k → LinearIndependent ℝ (fun (α : {α : Fin d → ℕ // ∑ j, α j = k})
      (x : U) ↦ ∏ j, (V j).eval x ^ α.1 j)) {𝒳₁ : Type*} [MeasurableSpace 𝒳₁] {μ₁ : Measure 𝒳₁}
    [IsProbabilityMeasure μ₁] {X₁ : 𝒳₁ → Fin d → ℝ} (hX₁ : Measurable X₁) {K₁ : Set (Fin d → ℝ)}
    (hK₁ : IsCompact K₁) (hsupp₁ : (μ₁.map X₁) K₁ᶜ = 0) {qX₁ : 𝒳₁ → SmoothNonnegPotential Ω}
    (hqX₁_meas : Measurable qX₁) (hqX₁_eq : ∀ᵐ s ∂μ₁, (qX₁ s).toSmooth = q₀ + ∑ j, X₁ s j • V j)
    {𝒳₂ : Type*} [MeasurableSpace 𝒳₂] {μ₂ : Measure 𝒳₂} [IsProbabilityMeasure μ₂]
    {X₂ : 𝒳₂ → Fin d → ℝ} (hX₂ : Measurable X₂) {K₂ : Set (Fin d → ℝ)} (hK₂ : IsCompact K₂)
    (hsupp₂ : (μ₂.map X₂) K₂ᶜ = 0) {qX₂ : 𝒳₂ → SmoothNonnegPotential Ω}
    (hqX₂_meas : Measurable qX₂) (hqX₂_eq : ∀ᵐ s ∂μ₂, (qX₂ s).toSmooth = q₀ + ∑ j, X₂ s j • V j)
    (hG : averagedSchrodingerGreen hΩ (isUniformlyCNBoundedPotential_of_finiteDim
        hΩ q₀ V hX₁ hK₁ hsupp₁ hqX₁_meas hqX₁_eq) = averagedSchrodingerGreen hΩ
        (isUniformlyCNBoundedPotential_of_finiteDim hΩ q₀ V hX₂ hK₂ hsupp₂ hqX₂_meas hqX₂_eq)) :
    μ₁.map X₁ = μ₂.map X₂ :=
  finiteDim_law_eq_of_symbol_eq hΩ q₀ V hU_sub hV_lin hX₁ hK₁ hsupp₁ hqX₁_meas
    hqX₁_eq hX₂ hK₂ hsupp₂ hqX₂_meas hqX₂_eq
    fun j x ξ _ _ ↦ interiorSymbolCoeff_op_congr hG _ _ j x ξ

/-- Joint satisfiability and nondegeneracy witness for `\label{prop:finite-dimensional-Green-model}`
on $B(0, 1) \subset \mathbb{R}^2$ with $d = 2$: $q_0 \equiv 10$, $V_j(x) = x_j$, $U = B(0, 1/2)$,
and $X$ uniform on $\{(1, 1), (-1, -1)\}$. -/
theorem exists_nondegenerate_finiteDim_green_model :
    let Ω := unitBallOpens 2
    ∃ (q₀ : SmoothOnClosure Ω) (V : Fin 2 → SmoothOnClosure Ω)
      (U : Set (CoordinateSpace 2)) (_ : IsOpen U) (_ : U.Nonempty)
      (_ : closure U ⊆ (Ω : Set (CoordinateSpace 2)))
      (_ : ∀ k : ℕ, 1 ≤ k → LinearIndependent ℝ
        (fun (α : {α : Fin 2 → ℕ // ∑ j, α j = k}) (x : U) ↦ ∏ j, (V j).eval x ^ α.1 j))
      (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (X : Bool → Fin 2 → ℝ) (_ : Measurable X)
      (K : Set (Fin 2 → ℝ)) (_ : IsCompact K) (_ : (μ.map X) Kᶜ = 0)
      (qX : Bool → SmoothNonnegPotential Ω) (_ : Measurable qX),
      (∀ s, (qX s).toSmooth = q₀ + ∑ j : Fin 2, X s j • V j) ∧
      X true ≠ X false ∧ qX true ≠ qX false := by
  let Ω := unitBallOpens 2; let q₀ : SmoothOnClosure Ω := SmoothOnClosure.const 10
  let V : Fin 2 → SmoothOnClosure Ω := fun j ↦ SmoothOnClosure.ofContDiffOn isOpen_univ
    (subset_univ _) (fun x : CoordinateSpace 2 ↦ x j)
    (EuclideanSpace.proj j : CoordinateSpace 2 →L[ℝ] ℝ).contDiff.contDiffOn
  have hV_pt (j : Fin 2) (x : closure (Ω : Set (CoordinateSpace 2))) : V j x = x.1 j :=
    SmoothOnClosure.ofContDiffOn_apply _ _ _ _ x
  let U : Set (CoordinateSpace 2) := ball 0 (1 / 2)
  have hU_sub : closure U ⊆ (Ω : Set (CoordinateSpace 2)) := coe_unitBallOpens 2 ▸
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  have hV_eval (j : Fin 2) {x : CoordinateSpace 2} (hxU : x ∈ U) : (V j).eval x = x j :=
    SmoothOnClosure.ofContDiffOn_eval _ _ _ _ (subset_closure (hU_sub (subset_closure hxU)))
  have hV_lin : ∀ k : ℕ, 1 ≤ k → LinearIndependent ℝ
      (fun (α : {α : Fin 2 → ℕ // ∑ j, α j = k}) (x : U) ↦ ∏ j, (V j).eval x ^ α.1 j) := by
    intro k _; refine linearIndependent_iff'.mpr fun s g hsum α hα ↦ ?_
    let P : Polynomial ℝ := ∑ β ∈ s,
      Polynomial.C (g β * (1 / 4 : ℝ) ^ (β.1 1)) * Polynomial.X ^ (β.1 0)
    have hP_root : Set.Ioo (0 : ℝ) (1 / 4) ⊆ {t : ℝ | P.IsRoot t} := fun t ht ↦ by
      let xt : CoordinateSpace 2 := t • eVec 0 + (1 / 4 : ℝ) • eVec 1
      have hxt : xt ∈ U := mem_ball_zero_iff.mpr <| (norm_add_le _ _).trans_lt <| by
        rw [norm_smul, norm_smul, PiLp.norm_single, PiLp.norm_single, Real.norm_of_nonneg ht.1.le,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), norm_one, mul_one, mul_one]
        linarith [ht.2]
      have hev := congrFun hsum ⟨xt, hxt⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
      change (Polynomial.evalRingHom t) P = 0; dsimp only [P]; rw [map_sum, ← hev]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Fin.prod_univ_two, hV_eval 0 hxt, hV_eval 1 hxt,
        show xt 0 = t by simp [xt], show xt 1 = 1 / 4 by simp [xt]]; ring
    have hcoeff : (Polynomial.lcoeff ℝ (α.1 0)) P = 0 := by
      rw [Polynomial.eq_zero_of_infinite_isRoot
      P ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1 / 4)).mono hP_root), map_zero]
    rw [map_sum, Finset.sum_eq_single α] at hcoeff
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
      exact (mul_eq_zero.mp hcoeff).resolve_right (pow_ne_zero _ (by norm_num))
    · intro β _ hβα; simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h0
      · exfalso; apply hβα; ext j; have ha := α.2; have hb := β.2; rw [Fin.sum_univ_two] at ha hb
        fin_cases j <;> simp <;> omega
      · rfl
    · exact fun hnot ↦ False.elim (hnot hα)
  let μ := twoAtomBoolMeasure (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let X : Bool → Fin 2 → ℝ := fun b _ ↦ cond b 1 (-1)
  let K : Set (Fin 2 → ℝ) := Set.pi univ fun _ : Fin 2 ↦ Icc (-1 : ℝ) 1
  have hsupp : (μ.map X) Kᶜ = 0 := by
    rw [Measure.map_apply (measurable_of_countable X)
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).isClosed.measurableSet.compl,
      show X ⁻¹' Kᶜ = ∅ from Set.eq_empty_of_forall_notMem fun b hb ↦
        hb fun j _ ↦ by cases b <;> simp [X], measure_empty]
  let qX : Bool → SmoothNonnegPotential Ω := fun b ↦ ⟨q₀ + ∑ j : Fin 2, X b j • V j, fun x ↦ by
    have hx_b := isClosed_closedBall.closure_subset_iff.mpr
      (coe_unitBallOpens 2 ▸ ball_subset_closedBall) x.2
    have hx0 : |x.1 0| ≤ 1 := (PiLp.norm_apply_le x.1 0).trans (mem_closedBall_zero_iff.mp hx_b)
    have hx1 : |x.1 1| ≤ 1 := (PiLp.norm_apply_le x.1 1).trans (mem_closedBall_zero_iff.mp hx_b)
    simp only [SmoothOnClosure.add_apply, SmoothOnClosure.const_apply, Fin.sum_univ_two,
      SmoothOnClosure.smul_apply, q₀, hV_pt]
    cases b <;> simp [X] <;> linarith [abs_le.mp hx0, abs_le.mp hx1]⟩
  refine ⟨q₀, V, U, isOpen_ball, ⟨0, mem_ball_self (by norm_num)⟩, hU_sub, hV_lin, μ,
    isProbabilityMeasure_twoAtomBoolMeasure _ _, X, measurable_of_countable X, K,
    isCompact_univ_pi fun _ ↦ isCompact_Icc, hsupp, qX, measurable_of_countable qX,
    fun _ ↦ rfl, fun heq ↦ by have h0 := congrFun heq 0; simp [X] at h0; norm_num at h0,
    fun heq ↦ ?_⟩
  let x₁ : CoordinateSpace 2 := (1 / 2 : ℝ) • eVec 0
  have hx₁ : x₁ ∈ closure (Ω : Set (CoordinateSpace 2)) := subset_closure <| by
    change x₁ ∈ (unitBallOpens 2 : Set (CoordinateSpace 2))
    rw [coe_unitBallOpens, mem_ball_zero_iff, norm_smul, PiLp.norm_single]; norm_num
  have hval := congrArg (fun p : SmoothNonnegPotential Ω ↦ p.toSmooth ⟨x₁, hx₁⟩) heq
  simp [qX, q₀, hV_pt, X, x₁] at hval; norm_num at hval
end FiniteDimensionalModel

end Papers.arxiv_2605_20004
