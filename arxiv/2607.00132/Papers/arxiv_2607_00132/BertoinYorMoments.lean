module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Minchev, "On a moment determinacy
   conjecture of Bertoin and Yor", arXiv:2607.00132v1, https://arxiv.org/abs/2607.00132v1, DOI:
   https://doi.org/10.1214/26-ecp829. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2607_00132.Defs

import PaperLib.Probability.LevyProcess.BertoinYorIdentity
import PaperLib.Probability.LevyProcess.RealLevySemigroup
import PaperLib.Probability.Moments.Hamburger
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bertoin–Yor Moment Formula and Reverse Direction of the Determinacy Theorem

Formalizes the Bertoin–Yor negative-moment identity (`eq:BY`) and the reverse implication of the
main theorem (`thm:main`: absence of positive jumps implies moment determinacy of `1 / I_ξ`) from
Martin Minchev, *"On a moment determinacy conjecture of Bertoin and Yor"* (`arXiv:2607.00132`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.00132».bertoinYor_moment_eq` and
  `Papers.«arxiv-2607.00132».integral_pow_lawRecipExpFunctional_eq_bertoinYor`:
  the Bertoin–Yor identity `𝔼[X_ξ ^ k] = 𝔼[ξ 1] * ∏ j ∈ [1, k), ψ(j) / (k - 1)!` for `k ≥ 1`,
  alongside `derivWithin_laplaceExponent_zero` and `bertoinYor_moment_eq_derivWithin`.
* `Papers.«arxiv-2607.00132».exists_laplaceExponent_le_mul_sq_of_levyMeasure_Ioi_eq_zero`:
  quadratic upper bound `ψ(q) ≤ C * q ^ 2` for `q ≥ 1` when `Π (0, ∞) = 0`.
* `Papers.«arxiv-2607.00132».exists_integral_pow_recipExpFunctional_le_mul_factorial`:
  sub-factorial moment bound `𝔼[X_ξ ^ k] ≤ C ^ k * k!` for all `k ≥ 1`.
* `Papers.«arxiv-2607.00132».exists_pos_integrable_exp_mul_recipExpFunctional`:
  existence of a finite positive exponential moment `𝔼[exp (θ * X_ξ)] < ∞` for some `θ > 0`.
* `Papers.«arxiv-2607.00132».isMomentDeterminate_lawRecipExpFunctional_of_levyMeasure_Ioi_eq_zero`:
  moment determinacy of `lawRecipExpFunctional hξ` when `Π (0, ∞) = 0`.
* `Papers.«arxiv-2607.00132».isMomentDeterminate_linearDrift_witness`:
  positive non-vacuity witness via deterministic positive linear drift.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_00132

open MeasureTheory ProbabilityTheory

section BertoinYorFormula

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ → Ω → ℝ}

/-- Right-derivative value `ψ'(0+) = 𝔼[ξ 1]` of the Laplace exponent under the standing
assumptions. -/
theorem derivWithin_laplaceExponent_zero (hξ : IsStandingLevy P ξ) :
    derivWithin (laplaceExponent P ξ) (Set.Ici 0) 0 = ∫ ω, ξ 1 ω ∂P :=
  (hasDerivWithinAt_laplaceExponent_zero hξ).derivWithin
    (uniqueDiffWithinAt_Ici (0 : ℝ))

/-- **Bertoin–Yor moment identity** (`eq:BY`): under the standing assumptions, for every
`k ≥ 1`, `𝔼[X_ξ ^ k] = 𝔼[ξ 1] * (∏ j ∈ [1, k), ψ(j)) / (k - 1)!`. -/
theorem bertoinYor_moment_eq (hξ : IsStandingLevy P ξ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, recipExpFunctional ξ ω ^ k ∂P =
      (∫ ω, ξ 1 ω ∂P) * (∏ j ∈ Finset.Ico 1 k, laplaceExponent P ξ (j : ℝ)) /
        ((k - 1).factorial : ℝ) := by
  simp_rw [recipExpFunctional_apply, laplaceExponent_apply]
  exact integral_inv_pow_expFunctional_eq hξ.isLevyProcess hξ.integrable_exp_mul
    hξ.integrable_one hξ.mean_one_pos hk

/-- **Bertoin–Yor moment identity in terms of `ψ'(0+)`**: under the standing assumptions, for
every `k ≥ 1`, `𝔼[X_ξ ^ k] = ψ'(0+) * (∏ j ∈ [1, k), ψ(j)) / (k - 1)!`. -/
theorem bertoinYor_moment_eq_derivWithin (hξ : IsStandingLevy P ξ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, recipExpFunctional ξ ω ^ k ∂P =
      derivWithin (laplaceExponent P ξ) (Set.Ici 0) 0 *
          (∏ j ∈ Finset.Ico 1 k, laplaceExponent P ξ (j : ℝ)) /
        ((k - 1).factorial : ℝ) := by
  rw [bertoinYor_moment_eq hξ hk, derivWithin_laplaceExponent_zero hξ]

/-- **Bertoin–Yor moment identity for `lawRecipExpFunctional`**: for every `k ≥ 1`, the `k`-th
moment of the Borel probability law of `X_ξ = 1 / I_ξ` equals
`𝔼[ξ 1] * (∏ j ∈ [1, k), ψ(j)) / (k - 1)!`. -/
theorem integral_pow_lawRecipExpFunctional_eq_bertoinYor (hξ : IsStandingLevy P ξ) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ x : ℝ, x ^ k ∂(lawRecipExpFunctional hξ : Measure ℝ) =
      (∫ ω, ξ 1 ω ∂P) * (∏ j ∈ Finset.Ico 1 k, laplaceExponent P ξ (j : ℝ)) /
        ((k - 1).factorial : ℝ) := by
  rw [integral_pow_lawRecipExpFunctional_eq hξ k, bertoinYor_moment_eq hξ hk]

end BertoinYorFormula

section ReverseDirection

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ → Ω → ℝ}

/-- If the Lévy measure of `ξ` assigns zero mass to `(0, ∞)`, then the Laplace exponent grows at
most quadratically: `∃ C > 0, ∀ q ≥ 1, ψ(q) ≤ C * q ^ 2`. -/
theorem exists_laplaceExponent_le_mul_sq_of_levyMeasure_Ioi_eq_zero (hξ : IsStandingLevy P ξ)
    (hno : levyMeasureOf hξ (Set.Ioi 0) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 ≤ q → laplaceExponent P ξ q ≤ C * q ^ 2 := by
  have hno' : hξ.isLevyProcess.realLevyTriplet.levyMeasure (Set.Ioi 0) = 0 := by
    rwa [levyMeasureOf_def] at hno
  obtain ⟨C, hC, hcum⟩ :=
    realLevyCumulant_le_of_nonpos hξ.isLevyProcess.realLevyTriplet hno'
  refine ⟨C, hC, fun q hq ↦ ?_⟩
  rw [laplaceExponent_apply,
    hξ.isLevyProcess.cgf_eq_mul_realLevyCumulant zero_le_one
      (hξ.integrable_exp_mul q (zero_le_one.trans hq)),
    one_mul]
  exact hcum q hq

private lemma prod_Ico_one_cast_eq_factorial {k : ℕ} (hk : 1 ≤ k) :
    (∏ j ∈ Finset.Ico 1 k, (j : ℝ)) = ((k - 1).factorial : ℝ) := by
  have hnat : (∏ j ∈ Finset.Ico 1 k, j) = (k - 1).factorial := by
    simpa [Nat.sub_add_cancel hk] using Finset.prod_Ico_id_eq_factorial (k - 1)
  simpa [Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℝ) hnat

/-- When `Π (0, ∞) = 0`, the Bertoin–Yor formula yields the factorial moment growth bound
`∃ C > 0, ∀ k ≥ 1, 𝔼[X_ξ ^ k] ≤ C ^ k * k!`. -/
theorem exists_integral_pow_recipExpFunctional_le_mul_factorial (hξ : IsStandingLevy P ξ)
    (hno : levyMeasureOf hξ (Set.Ioi 0) = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ k : ℕ, 1 ≤ k → ∫ ω, recipExpFunctional ξ ω ^ k ∂P ≤ C ^ k * (k.factorial : ℝ) := by
  obtain ⟨C₀, hC₀, hψ⟩ :=
    exists_laplaceExponent_le_mul_sq_of_levyMeasure_Ioi_eq_zero hξ hno
  let m : ℝ := ∫ ω, ξ 1 ω ∂P
  let C : ℝ := max C₀ m + 1
  have hm_pos : 0 < m := hξ.mean_one_pos
  have hC_pos : 0 < C := by positivity
  have hC₀_le : C₀ ≤ C := (le_max_left C₀ m).trans (by linarith)
  have hm_le : m ≤ C := (le_max_right C₀ m).trans (by linarith)
  refine ⟨C, hC_pos, fun k hk ↦ ?_⟩
  rw [bertoinYor_moment_eq hξ hk]
  have hprod :
      ∏ j ∈ Finset.Ico 1 k, laplaceExponent P ξ (j : ℝ) ≤
        ∏ j ∈ Finset.Ico 1 k, C * (j : ℝ) ^ 2 := by
    refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_Ico] at hj
      have hj1 : 1 ≤ j := hj.1
      exact (laplaceExponent_pos_of_pos hξ (by exact_mod_cast hj1 : (0 : ℝ) < j)).le
    · rw [Finset.mem_Ico] at hj
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      exact (hψ (j : ℝ) hj1).trans (mul_le_mul_of_nonneg_right hC₀_le (sq_nonneg _))
  have hprod_rhs :
      (∏ j ∈ Finset.Ico 1 k, C * (j : ℝ) ^ 2) =
        C ^ (k - 1) * ((k - 1).factorial : ℝ) ^ 2 := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, Finset.prod_pow,
      prod_Ico_one_cast_eq_factorial hk]
  have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac_le : ((k - 1).factorial : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le k 1)
  have hpow_k : C * C ^ (k - 1) = C ^ k := by
    conv_rhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
  calc
    m * (∏ j ∈ Finset.Ico 1 k, laplaceExponent P ξ (j : ℝ)) / ((k - 1).factorial : ℝ)
    _ ≤ C * (C ^ (k - 1) * ((k - 1).factorial : ℝ) ^ 2) / ((k - 1).factorial : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hfac_pos.le
          exact mul_le_mul hm_le (hprod.trans_eq hprod_rhs)
            (Finset.prod_nonneg fun j hj ↦ by
              rw [Finset.mem_Ico] at hj
              exact (laplaceExponent_pos_of_pos hξ
                (by exact_mod_cast hj.1 : (0 : ℝ) < j)).le)
            hC_pos.le
    _ = (C * C ^ (k - 1)) * ((k - 1).factorial : ℝ) := by
          field_simp [hfac_pos.ne']
    _ = C ^ k * ((k - 1).factorial : ℝ) := by rw [hpow_k]
    _ ≤ C ^ k * (k.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hfac_le (pow_nonneg hC_pos.le k)

private lemma exists_even_moment_le_pow_mul_factorial (hξ : IsStandingLevy P ξ)
    (hno : levyMeasureOf hξ (Set.Ioi 0) = 0) :
    ∃ R : ℝ, 0 < R ∧
      RepresentsHamburgerMoment (lawRecipExpFunctional hξ : Measure ℝ)
        (fun k ↦ ∫ x : ℝ, x ^ k ∂(lawRecipExpFunctional hξ : Measure ℝ)) ∧
      ∀ m : ℕ, ∫ x : ℝ, x ^ (2 * m) ∂(lawRecipExpFunctional hξ : Measure ℝ) ≤
        1 * R ^ (2 * m) * ((2 * m).factorial : ℝ) := by
  obtain ⟨C, hC, hpow⟩ :=
    exists_integral_pow_recipExpFunctional_le_mul_factorial hξ hno
  let R : ℝ := max C 1
  have hR : 0 < R := one_pos.trans_le (le_max_right C 1)
  have hCR : C ≤ R := le_max_left C 1
  have hrep : RepresentsHamburgerMoment (lawRecipExpFunctional hξ : Measure ℝ)
      (fun k ↦ ∫ x : ℝ, x ^ k ∂(lawRecipExpFunctional hξ : Measure ℝ)) :=
    ⟨inferInstance, fun k ↦ ⟨integrable_pow_lawRecipExpFunctional hξ k, rfl⟩⟩
  refine ⟨R, hR, hrep, fun m ↦ ?_⟩
  rcases m with _ | m
  · have hprob : IsProbabilityMeasure (lawRecipExpFunctional hξ : Measure ℝ) :=
      (lawRecipExpFunctional hξ).prop
    simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, integral_const,
      smul_eq_mul, Measure.real, hprob.measure_univ, ENNReal.toReal_one, le_refl]
  · have hm1 : 1 ≤ 2 * (m + 1) := by omega
    rw [integral_pow_lawRecipExpFunctional_eq hξ (2 * (m + 1)), one_mul]
    exact (hpow (2 * (m + 1)) hm1).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC.le hCR _) (Nat.cast_nonneg _))

/-- When `Π (0, ∞) = 0`, the reciprocal exponential functional `X_ξ = 1 / I_ξ` has a finite
exponential moment in a right neighborhood of `0`:
`∃ θ > 0, Integrable (fun ω ↦ exp (θ * X_ξ ω)) P`. -/
theorem exists_pos_integrable_exp_mul_recipExpFunctional (hξ : IsStandingLevy P ξ)
    (hno : levyMeasureOf hξ (Set.Ioi 0) = 0) :
    ∃ θ : ℝ, 0 < θ ∧ Integrable (fun ω ↦ Real.exp (θ * recipExpFunctional ξ ω)) P := by
  obtain ⟨R, hR, hrep, heven⟩ := exists_even_moment_le_pow_mul_factorial hξ hno
  let θ : ℝ := (2 * R)⁻¹
  have hθ : 0 < θ := inv_pos.mpr (by positivity)
  have hθR : θ < R⁻¹ := inv_strictAnti₀ hR (by linarith)
  have hint_law :
      Integrable (fun x : ℝ ↦ Real.exp (θ * |x|)) (lawRecipExpFunctional hξ : Measure ℝ) :=
    integrable_exp_mul_abs_of_even_moment_le hrep zero_le_one hR heven hθ hθR
  rw [coe_lawRecipExpFunctional,
    integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
      (measurable_recipExpFunctional hξ).aemeasurable] at hint_law
  have heq_fn :
      (fun ω ↦ Real.exp (θ * |recipExpFunctional ξ ω|)) =
        fun ω ↦ Real.exp (θ * recipExpFunctional ξ ω) := by
    ext ω
    rw [abs_of_nonneg (recipExpFunctional_nonneg ξ ω)]
  exact ⟨θ, hθ, heq_fn ▸ hint_law⟩

/-- **Reverse direction of `thm:main`**: under the standing assumptions, if the Lévy measure `Π`
assigns zero mass to `(0, ∞)` (no positive jumps), then the law of `X_ξ = 1 / I_ξ` is
moment-determinate. -/
theorem isMomentDeterminate_lawRecipExpFunctional_of_levyMeasure_Ioi_eq_zero
    (hξ : IsStandingLevy P ξ) (hno : levyMeasureOf hξ (Set.Ioi 0) = 0) :
    IsMomentDeterminate (lawRecipExpFunctional hξ) := by
  obtain ⟨R, hR, hrep, heven⟩ := exists_even_moment_le_pow_mul_factorial hξ hno
  refine isMomentDeterminate_iff.mpr ⟨integrable_pow_lawRecipExpFunctional hξ, fun ν hν ↦ ?_⟩
  have hrep_ν : RepresentsHamburgerMoment (ν : Measure ℝ)
      (fun k ↦ ∫ x : ℝ, x ^ k ∂(lawRecipExpFunctional hξ : Measure ℝ)) :=
    ⟨inferInstance, hν⟩
  exact ProbabilityMeasure.toMeasure_injective
    (eq_of_representsHamburgerMoment_of_even_moment_le hrep_ν hrep zero_le_one hR heven)

/-- Positive non-vacuity witness for the reverse direction: for any `c > 0`, the deterministic
positive linear drift `ξ t () = t * c` under `Measure.dirac ()` satisfies `IsStandingLevy`, has
zero Lévy measure, and has a moment-determinate reciprocal exponential functional law. -/
theorem isMomentDeterminate_linearDrift_witness {c : ℝ} (hc : 0 < c) :
    ∃ h : IsStandingLevy (Measure.dirac ()) (fun t (_ : Unit) ↦ t * c),
      levyMeasureOf h = 0 ∧ IsMomentDeterminate (lawRecipExpFunctional h) := by
  obtain ⟨h, hno⟩ := isStandingLevy_linearDrift hc
  exact ⟨h, hno,
    isMomentDeterminate_lawRecipExpFunctional_of_levyMeasure_Ioi_eq_zero h (by simp [hno])⟩

end ReverseDirection

end Papers.arxiv_2607_00132
