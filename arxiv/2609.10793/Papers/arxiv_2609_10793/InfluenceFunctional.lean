module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri N. Berdinsky, "Henstock--Kurzweil
   Gauge Integral in the Non--Gaussian Regime: A Machine--Verified Construction",
   arXiv:2609.10793 (v1), https://arxiv.org/abs/2609.10793. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10793.CylindricalGauge
public import Papers.arxiv_2609_10793.OneMode
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Non-Gaussian Influence Functional, Factorisation, and Applications

This module formalizes Section 4 (`\label{sec:influence}`), the improper Henstock--Kurzweil (HK)
gauge identifications for Sections 3--4, the illustrative applications in Section 6
(`\label{sec:applications}`), a non-degenerate `M = 2` intended-domain witness, and the half-open
tag Cousin counterexample explaining Definition 2.2 of Yuri N. Berdinsky, *"Henstock--Kurzweil
Gauge Integral in the Non--Gaussian Regime: A Machine--Verified Construction"*,
`arXiv:2609.10793v1`. All results are proved under standard Lean axioms.

## Main declarations

* Section 3 HK identifications: `hasImproperHKIntegral_pow_mul_oneModeWeight`,
  `hasImproperHKIntegral_oneModeWeight`.
* Section 4.1 (`\eqref{eq:influence}`, Theorem 4.1 `\label{thm:factor}`): `influenceWeight`,
  `nonGaussianInfluenceFunctional`, `influenceQuarticMoment`, `integrable_influenceWeight`,
  `integrable_pow_sum_quartic_mul_influenceWeight`,
  `hasImproperHKIntegral_nonGaussianInfluenceFunctional`,
  `hasImproperHKIntegral_nonGaussianInfluenceFunctional_matrix`,
  `nonGaussianInfluenceFactorises`, `nonGaussianInfluenceFactorises_matrix`.
* Section 4.1 (Theorem 4.2 `\label{thm:influencebounds}`): `nonGaussianInfluencePos`,
  `nonGaussianInfluenceAntitone`, `nonGaussianInfluenceBounded`, `nonGaussianInfluenceFreeValue`,
  `posDef_diagonal`, `nonGaussianInfluenceFreeValue_matrix`,
  `contDiffOn_Ioi_nonGaussianInfluenceFunctional`,
  `contDiffOn_Ici_nonGaussianInfluenceFunctional`, `hasDerivAt_influenceQuarticMoment`,
  `hasDerivWithinAt_influenceQuarticMoment_zero`, `hasDerivWithinAt_influenceQuarticMoment`,
  `hasDerivAt_nonGaussianInfluenceFunctional`,
  `hasDerivWithinAt_nonGaussianInfluenceFunctional_zero`,
  `hasDerivWithinAt_nonGaussianInfluenceFunctional`,
  `iteratedDeriv_nonGaussianInfluenceFunctional`,
  `iteratedDerivWithin_Ici_nonGaussianInfluenceFunctional`.
* Section 6 (`\label{sec:applications}`): `hasImproperHKIntegral_duffingWeight`,
  `duffingVariance`, `duffing_rescaled_variance_deriv_zero`,
  `duffing_physical_variance_deriv_zero`, `duffing_unrescaled_variance_deriv_counterexample`,
  `hasDerivWithinAt_log_nonGaussianInfluenceFunctional_zero`, `wilsonCowan_influence_eq`,
  `wilsonCowan_influence_bounds`.
* Witnesses and convention checks: `exists_nondegenerate_influenceFunctional_witness`,
  `strictHalfOpenTag_cousin_counterexample`.

## Formalization notes

See `Papers/arxiv-2609.10793/README.md` (`## Formalization Notes`) for Section 6.1 Duffing
variance derivative with unrescaled vs. rescaled coupling parameter, and Section 2.2 closed vs.
half-open tag convention.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_10793

open MeasureTheory Set Filter Finset
open scoped BigOperators ContDiff Topology

/-! ### 1. Improper HK gauge integral identifications for one-mode weights -/

/-- For `ω > 0`, `j ∈ ℝ`, `λ ≥ 0`, and `m ∈ ℕ`, the polynomial-weighted one-mode integrand
`x ↦ (x 0)^m w_{ω, j, λ}(x 0)` on `Fin 1 → ℝ` has improper full-space HK integral equal to
`M_m(ω, j, λ)`. -/
theorem hasImproperHKIntegral_pow_mul_oneModeWeight (om j lam : ℝ)
    (hom : 0 < om) (hlam : 0 ≤ lam) (m : ℕ) :
    HasImproperHKIntegral
      (fun x : Fin 1 → ℝ ↦ (x 0) ^ m * oneModeWeight om j lam (x 0))
      (oneModeMoment om j lam m) := by
  let f : Fin 1 → ℝ → ℝ := fun _ t ↦ t ^ m * oneModeWeight om j lam t
  have h1d : Integrable (fun t : ℝ ↦ t ^ m * oneModeWeight om j lam t) :=
    integrable_pow_mul_oneModeWeight om j lam hom hlam m
  have hint : Integrable (fun x : Fin 1 → ℝ ↦ (x 0) ^ m * oneModeWeight om j lam (x 0)) := by
    have hprod : Integrable (fun x : Fin 1 → ℝ ↦ ∏ i : Fin 1, f i (x i)) :=
      Integrable.fintype_prod (f := f) (μ := fun _ ↦ volume) fun _ ↦ h1d
    refine hprod.congr (Eventually.of_forall fun x ↦ ?_)
    simp [f]
  have hint_eq :
      (∫ x : Fin 1 → ℝ, (x 0) ^ m * oneModeWeight om j lam (x 0)) =
        oneModeMoment om j lam m := by
    have hcongr :
        (fun x : Fin 1 → ℝ ↦ (x 0) ^ m * oneModeWeight om j lam (x 0)) =
          fun x : Fin 1 → ℝ ↦ ∏ i : Fin 1, f i (x i) := by
      ext x
      simp [f]
    rw [hcongr, integral_fin_nat_prod_volume_eq_prod f]
    simp [f, oneModeMoment_def]
  rw [← hint_eq]
  exact hasImproperHKIntegral_of_integrable hint

/-- For `ω > 0`, `j ∈ ℝ`, and `λ ≥ 0`, the one-mode weight `x ↦ w_{ω, j, λ}(x 0)` on
`Fin 1 → ℝ` has improper full-space HK integral equal to `I(ω, j, λ)`. -/
theorem hasImproperHKIntegral_oneModeWeight (om j lam : ℝ)
    (hom : 0 < om) (hlam : 0 ≤ lam) :
    HasImproperHKIntegral
      (fun x : Fin 1 → ℝ ↦ oneModeWeight om j lam (x 0))
      (nonGaussianOneModeIntegral om j lam) := by
  simpa using hasImproperHKIntegral_pow_mul_oneModeWeight om j lam hom hlam 0

/-! ### 2. Influence functional, quartic moments, and matrix representation -/

/-- The `M`-mode non-Gaussian Boltzmann weight
`exp(-(1/2) ∑_i ω_i φ_i² + ∑_i j_i φ_i - λ ∑_i φ_i⁴)`. -/
def influenceWeight {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ) (φ : Fin M → ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * (∑ i : Fin M, om i * φ i ^ 2) +
    (∑ i : Fin M, j i * φ i) - lam * (∑ i : Fin M, φ i ^ 4))

/-- Unapplied formula for `influenceWeight`. -/
theorem influenceWeight_def {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ) :
    influenceWeight om j lam =
      fun φ ↦ Real.exp (-(1 / 2 : ℝ) * (∑ i : Fin M, om i * φ i ^ 2) +
        (∑ i : Fin M, j i * φ i) - lam * (∑ i : Fin M, φ i ^ 4)) := by
  rfl

/-- Pointwise formula for `influenceWeight`. -/
@[simp]
theorem influenceWeight_apply {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ) (φ : Fin M → ℝ) :
    influenceWeight om j lam φ =
      Real.exp (-(1 / 2 : ℝ) * (∑ i : Fin M, om i * φ i ^ 2) +
        (∑ i : Fin M, j i * φ i) - lam * (∑ i : Fin M, φ i ^ 4)) := by
  rfl

/-- Strict positivity of `influenceWeight`. -/
theorem influenceWeight_pos {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ) (φ : Fin M → ℝ) :
    0 < influenceWeight om j lam φ := by
  rw [influenceWeight_apply]
  exact Real.exp_pos _

/-- Nonnegativity of `influenceWeight`. -/
theorem influenceWeight_nonneg {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ) (φ : Fin M → ℝ) :
    0 ≤ influenceWeight om j lam φ :=
  (influenceWeight_pos om j lam φ).le

/-- Increasing the quartic coupling `λ` decreases `influenceWeight` pointwise. -/
theorem influenceWeight_antitone {M : ℕ} (om j : Fin M → ℝ) (φ : Fin M → ℝ) {l₁ l₂ : ℝ}
    (h : l₁ ≤ l₂) :
    influenceWeight om j l₂ φ ≤ influenceWeight om j l₁ φ := by
  rw [influenceWeight_apply, influenceWeight_apply]
  apply Real.exp_le_exp.2
  have h4 : (0 : ℝ) ≤ ∑ i : Fin M, φ i ^ 4 :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  nlinarith

/-- Continuity of `φ ↦ influenceWeight om j lam φ`. -/
theorem continuous_influenceWeight {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ) :
    Continuous (influenceWeight om j lam) := by
  rw [influenceWeight_def]
  fun_prop

/-- Factorization of the `M`-mode weight into one-mode weights across coordinates. -/
theorem influenceWeight_eq_prod_oneModeWeight {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ)
    (φ : Fin M → ℝ) :
    influenceWeight om j lam φ = ∏ i : Fin M, oneModeWeight (om i) (j i) lam (φ i) := by
  rw [influenceWeight_apply]
  simp_rw [oneModeWeight_def]
  rw [← Real.exp_sum]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hq : (∑ i : Fin M, -(om i / 2) * φ i ^ 2) =
      -(1 / 2 : ℝ) * ∑ i : Fin M, om i * φ i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hq]

/-- Equivalence between `influenceWeight` and the diagonal-matrix action expression
`exp(-S_0(φ) + j · φ - λ ∑_i φ_i⁴)` with `A = diag(ω)`. -/
theorem influenceWeight_eq_matrix {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ) (φ : Fin M → ℝ) :
    influenceWeight om j lam φ =
      Real.exp (-gaussianQuadraticAction (Matrix.diagonal om) φ + dotProduct j φ -
        lam * ∑ i : Fin M, φ i ^ 4) := by
  rw [influenceWeight_apply, gaussianQuadraticAction_apply]
  congr 1
  have hquad : dotProduct φ ((Matrix.diagonal om).mulVec φ) =
      ∑ i : Fin M, om i * φ i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdot : dotProduct j φ = ∑ i : Fin M, j i * φ i := rfl
  rw [hquad, hdot]
  ring

private theorem influenceWeight_eq_exp_mul_zero {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ)
    (φ : Fin M → ℝ) :
    influenceWeight om j lam φ =
      Real.exp (-(lam * ∑ i : Fin M, φ i ^ 4)) * influenceWeight om j 0 φ := by
  rw [influenceWeight_apply, influenceWeight_apply, ← Real.exp_add]
  congr 1
  ring

/-- The `M`-mode non-Gaussian influence functional
`ℱ_λ(j) = ∫ φ, exp(-(1/2) ∑_i ω_i φ_i² + ∑_i j_i φ_i - λ ∑_i φ_i⁴)`. -/
def nonGaussianInfluenceFunctional {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ) : ℝ :=
  ∫ φ : Fin M → ℝ, influenceWeight om j lam φ

/-- Explicit integral formula for `nonGaussianInfluenceFunctional`. -/
theorem nonGaussianInfluenceFunctional_def {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ) :
    nonGaussianInfluenceFunctional om j lam = ∫ φ : Fin M → ℝ, influenceWeight om j lam φ := by
  rfl

/-- Matrix-action integral representation of `nonGaussianInfluenceFunctional` corresponding to
`\eqref{eq:influence}` with `A = diag(ω)`. -/
theorem nonGaussianInfluenceFunctional_eq_integral_matrix {M : ℕ} (om j : Fin M → ℝ)
    (lam : ℝ) :
    nonGaussianInfluenceFunctional om j lam =
      ∫ φ : Fin M → ℝ,
        Real.exp (-gaussianQuadraticAction (Matrix.diagonal om) φ + dotProduct j φ -
          lam * ∑ i : Fin M, φ i ^ 4) := by
  rw [nonGaussianInfluenceFunctional_def]
  exact integral_congr_ae (Eventually.of_forall (influenceWeight_eq_matrix om j lam))

/-- The `k`-th quartic moment of the `M`-mode Boltzmann weight,
`∫ φ, (∑_i φ_i⁴)^k influenceWeight om j lam φ`. -/
def influenceQuarticMoment {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ) (k : ℕ) : ℝ :=
  ∫ φ : Fin M → ℝ, (∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j lam φ

/-- Explicit integral formula for `influenceQuarticMoment`. -/
theorem influenceQuarticMoment_def {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ) (k : ℕ) :
    influenceQuarticMoment om j lam k =
      ∫ φ : Fin M → ℝ, (∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j lam φ := by
  rfl

/-- At `k = 0`, `influenceQuarticMoment` equals `nonGaussianInfluenceFunctional`. -/
@[simp]
theorem influenceQuarticMoment_zero {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ) :
    influenceQuarticMoment om j lam 0 = nonGaussianInfluenceFunctional om j lam := by
  simp [influenceQuarticMoment_def, nonGaussianInfluenceFunctional_def]

/-- Lebesgue integrability of `influenceWeight om j lam` for `ω_i > 0` and `λ ≥ 0`. -/
theorem integrable_influenceWeight {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ)
    (hom : ∀ i : Fin M, 0 < om i) (hlam : 0 ≤ lam) :
    Integrable (influenceWeight om j lam) := by
  have hprod :
      Integrable (fun φ : Fin M → ℝ ↦ ∏ i : Fin M, oneModeWeight (om i) (j i) lam (φ i)) :=
    Integrable.fintype_prod (f := fun i t ↦ oneModeWeight (om i) (j i) lam t)
      (μ := fun _ ↦ volume) fun i ↦ nonGaussianOneModeFinite (om i) (j i) lam (hom i) hlam
  refine hprod.congr (Eventually.of_forall fun φ ↦ ?_)
  exact (influenceWeight_eq_prod_oneModeWeight om j lam φ).symm

private theorem integrable_coord_pow_mul_influenceWeight {M : ℕ} (om j : Fin M → ℝ)
    (lam : ℝ) (hom : ∀ i : Fin M, 0 < om i) (hlam : 0 ≤ lam) (i₀ : Fin M) (m : ℕ) :
    Integrable (fun φ : Fin M → ℝ ↦ φ i₀ ^ m * influenceWeight om j lam φ) := by
  classical
  let f : Fin M → ℝ → ℝ := fun r t ↦
    (if r = i₀ then t ^ m else 1) * oneModeWeight (om r) (j r) lam t
  have hprod : Integrable (fun φ : Fin M → ℝ ↦ ∏ r : Fin M, f r (φ r)) := by
    refine Integrable.fintype_prod (f := f) (μ := fun _ ↦ volume) fun r ↦ ?_
    dsimp only [f]
    by_cases hr : r = i₀
    · simp only [hr, ↓reduceIte]
      exact integrable_pow_mul_oneModeWeight (om i₀) (j i₀) lam (hom i₀) hlam m
    · simp only [hr, ↓reduceIte, one_mul]
      exact nonGaussianOneModeFinite (om r) (j r) lam (hom r) hlam
  refine hprod.congr (Eventually.of_forall fun φ ↦ ?_)
  dsimp only [f]
  rw [Finset.prod_mul_distrib, ← influenceWeight_eq_prod_oneModeWeight om j lam φ]
  have hsel : (∏ r : Fin M, if r = i₀ then φ r ^ m else 1) = φ i₀ ^ m := by
    rw [Finset.prod_eq_single i₀]
    · simp
    · intro r _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  rw [hsel]

private theorem sum_pow_le_one_add_card_pow_mul_sum {M : ℕ} (a : Fin M → ℝ)
    (ha : ∀ i, 0 ≤ a i) (k : ℕ) :
    (∑ i : Fin M, a i) ^ k ≤ 1 + (M : ℝ) ^ k * ∑ i : Fin M, a i ^ k := by
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · cases k <;> simp
  · have hM : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hMpos⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ a hM
    have hsum : ∑ i : Fin M, a i ≤ (M : ℝ) * a i₀ := by
      calc ∑ i : Fin M, a i
          ≤ ∑ _i : Fin M, a i₀ := Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)
        _ = (M : ℝ) * a i₀ := by simp
    have hpow : (∑ i : Fin M, a i) ^ k ≤ ((M : ℝ) * a i₀) ^ k :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ ha i) hsum k
    have hsingle : a i₀ ^ k ≤ ∑ i : Fin M, a i ^ k :=
      Finset.single_le_sum (fun i _ ↦ pow_nonneg (ha i) k) (Finset.mem_univ i₀)
    have hle : ((M : ℝ) * a i₀) ^ k ≤ (M : ℝ) ^ k * ∑ i : Fin M, a i ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hsingle (by positivity)
    linarith [hpow.trans hle]

/-- For `ω_i > 0`, `λ ≥ 0`, and `k ∈ ℕ`, `(∑_i φ_i⁴)^k influenceWeight om j lam φ` is Lebesgue
integrable on `ℝ^M`. -/
theorem integrable_pow_sum_quartic_mul_influenceWeight {M : ℕ} (om j : Fin M → ℝ)
    (lam : ℝ) (hom : ∀ i : Fin M, 0 < om i) (hlam : 0 ≤ lam) (k : ℕ) :
    Integrable (fun φ : Fin M → ℝ ↦ (∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j lam φ) := by
  have hcont_sum : Continuous fun φ : Fin M → ℝ ↦ (∑ i : Fin M, φ i ^ 4) ^ k := by fun_prop
  have hmeas :
      AEStronglyMeasurable
        (fun φ : Fin M → ℝ ↦ (∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j lam φ)
        volume :=
    (hcont_sum.mul (continuous_influenceWeight om j lam)).aestronglyMeasurable
  have hsum_int :
      Integrable
        (fun φ : Fin M → ℝ ↦
          ∑ i : Fin M, (φ i ^ (4 * k) * influenceWeight om j lam φ)) :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      integrable_coord_pow_mul_influenceWeight om j lam hom hlam i (4 * k)
  have hdom :
      Integrable
        (fun φ : Fin M → ℝ ↦
          influenceWeight om j lam φ +
            (M : ℝ) ^ k * ∑ i : Fin M, (φ i ^ (4 * k) * influenceWeight om j lam φ)) :=
    (integrable_influenceWeight om j lam hom hlam).add (hsum_int.const_mul ((M : ℝ) ^ k))
  refine hdom.mono' hmeas (Eventually.of_forall fun φ ↦ ?_)
  have hwpos : 0 ≤ influenceWeight om j lam φ := influenceWeight_nonneg om j lam φ
  have hspos : 0 ≤ ∑ i : Fin M, φ i ^ 4 := Finset.sum_nonneg fun i _ ↦ by positivity
  have hnorm :
      ‖(∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j lam φ‖ =
        (∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j lam φ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hspos k) hwpos)]
  rw [hnorm]
  have hbound := sum_pow_le_one_add_card_pow_mul_sum (fun i ↦ φ i ^ 4) (fun i ↦ by positivity) k
  have hmul :
      (∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j lam φ ≤
        (1 + (M : ℝ) ^ k * ∑ i : Fin M, (φ i ^ 4) ^ k) * influenceWeight om j lam φ :=
    mul_le_mul_of_nonneg_right hbound hwpos
  refine hmul.trans_eq ?_
  have hpow4 : ∀ i : Fin M, (φ i ^ 4) ^ k = φ i ^ (4 * k) := fun i ↦ (pow_mul (φ i) 4 k).symm
  simp_rw [hpow4, add_mul, one_mul, mul_assoc, Finset.sum_mul]

/-- For `ω_i > 0` and `λ ≥ 0`, `influenceWeight om j lam` has improper full-space HK integral
equal to `nonGaussianInfluenceFunctional om j lam`. -/
theorem hasImproperHKIntegral_nonGaussianInfluenceFunctional {M : ℕ} (om j : Fin M → ℝ)
    (lam : ℝ) (hom : ∀ i : Fin M, 0 < om i) (hlam : 0 ≤ lam) :
    HasImproperHKIntegral (influenceWeight om j lam)
      (nonGaussianInfluenceFunctional om j lam) := by
  rw [nonGaussianInfluenceFunctional_def]
  exact hasImproperHKIntegral_of_integrable (integrable_influenceWeight om j lam hom hlam)

/-- For `ω_i > 0` and `λ ≥ 0`, the matrix-action integrand
`φ ↦ exp(-S_0(φ) + j · φ - λ ∑_i φ_i⁴)` has improper full-space HK integral equal to
`nonGaussianInfluenceFunctional om j lam`. -/
theorem hasImproperHKIntegral_nonGaussianInfluenceFunctional_matrix {M : ℕ}
    (om j : Fin M → ℝ) (lam : ℝ) (hom : ∀ i : Fin M, 0 < om i) (hlam : 0 ≤ lam) :
    HasImproperHKIntegral
      (fun φ : Fin M → ℝ ↦
        Real.exp (-gaussianQuadraticAction (Matrix.diagonal om) φ + dotProduct j φ -
          lam * ∑ i : Fin M, φ i ^ 4))
      (nonGaussianInfluenceFunctional om j lam) := by
  have h := hasImproperHKIntegral_nonGaussianInfluenceFunctional om j lam hom hlam
  have heq :
      (fun φ : Fin M → ℝ ↦
        Real.exp (-gaussianQuadraticAction (Matrix.diagonal om) φ + dotProduct j φ -
          lam * ∑ i : Fin M, φ i ^ 4)) =
        influenceWeight om j lam := by
    ext φ
    exact (influenceWeight_eq_matrix om j lam φ).symm
  rwa [heq]

/-! ### 3. Theorem 4.1: Factorisation of the influence functional -/

/-- **Theorem 4.1 (Factorisation)**: in the eigenmode basis, the `M`-mode non-Gaussian influence
functional factors into the product of `M` one-mode integrals:
`ℱ_λ(j) = ∏_{i=1}^M I(ω_i, j_i, λ)`. -/
theorem nonGaussianInfluenceFactorises {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ) :
    nonGaussianInfluenceFunctional om j lam =
      ∏ i : Fin M, nonGaussianOneModeIntegral (om i) (j i) lam := by
  rw [nonGaussianInfluenceFunctional_def]
  have hcongr :
      (fun φ : Fin M → ℝ ↦ influenceWeight om j lam φ) =
        fun φ : Fin M → ℝ ↦ ∏ i : Fin M, oneModeWeight (om i) (j i) lam (φ i) := by
    ext φ
    exact influenceWeight_eq_prod_oneModeWeight om j lam φ
  rw [hcongr, integral_fin_nat_prod_volume_eq_prod (fun i t ↦ oneModeWeight (om i) (j i) lam t)]
  exact Finset.prod_congr rfl fun i _ ↦ (nonGaussianOneModeIntegral_def (om i) (j i) lam).symm

/-- Matrix-action form of Theorem 4.1 (`nonGaussianInfluenceFactorises`). -/
theorem nonGaussianInfluenceFactorises_matrix {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ) :
    (∫ φ : Fin M → ℝ,
      Real.exp (-gaussianQuadraticAction (Matrix.diagonal om) φ + dotProduct j φ -
        lam * ∑ i : Fin M, φ i ^ 4)) =
      ∏ i : Fin M, nonGaussianOneModeIntegral (om i) (j i) lam := by
  rw [← nonGaussianInfluenceFunctional_eq_integral_matrix]
  exact nonGaussianInfluenceFactorises om j lam

/-! ### 4. Theorem 4.2: Bounds, determinant form, and smoothness -/

/-- Strict positivity of `ℱ_λ(j)` for `ω_i > 0` and `λ ≥ 0`. -/
theorem nonGaussianInfluencePos {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ)
    (hom : ∀ i : Fin M, 0 < om i) (hlam : 0 ≤ lam) :
    0 < nonGaussianInfluenceFunctional om j lam := by
  rw [nonGaussianInfluenceFactorises]
  exact Finset.prod_pos fun i _ ↦ nonGaussianOneModePos (om i) (j i) lam (hom i) hlam

/-- Monotonicity of `λ ↦ ℱ_λ(j)` on `[0, ∞)` for `ω_i > 0`: `0 ≤ λ₁ ≤ λ₂` implies
`ℱ_{λ₂}(j) ≤ ℱ_{λ₁}(j)`. -/
theorem nonGaussianInfluenceAntitone {M : ℕ} (om j : Fin M → ℝ)
    (hom : ∀ i : Fin M, 0 < om i) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h : l₁ ≤ l₂) :
    nonGaussianInfluenceFunctional om j l₂ ≤ nonGaussianInfluenceFunctional om j l₁ := by
  rw [nonGaussianInfluenceFactorises, nonGaussianInfluenceFactorises]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · exact (nonGaussianOneModePos (om i) (j i) l₂ (hom i) (h₁.trans h)).le
  · exact nonGaussianOneModeAntitone (om i) (j i) (hom i) h₁ h

/-- **Theorem 4.2 (Bounds)**: for `ω_i > 0` and `λ ≥ 0`, `0 < ℱ_λ(j) ≤ ℱ_0(j)`. -/
theorem nonGaussianInfluenceBounded {M : ℕ} (om j : Fin M → ℝ) (lam : ℝ)
    (hom : ∀ i : Fin M, 0 < om i) (hlam : 0 ≤ lam) :
    0 < nonGaussianInfluenceFunctional om j lam ∧
      nonGaussianInfluenceFunctional om j lam ≤ nonGaussianInfluenceFunctional om j 0 :=
  ⟨nonGaussianInfluencePos om j lam hom hlam,
    nonGaussianInfluenceAntitone om j hom le_rfl hlam⟩

/-- Product evaluation of the free Gaussian influence functional `ℱ_0(j)` for `ω_i > 0`:
`ℱ_0(j) = ∏_i √(2π / ω_i) exp(j_i² / (2ω_i))`. -/
theorem nonGaussianInfluenceFreeValue {M : ℕ} (om j : Fin M → ℝ)
    (hom : ∀ i : Fin M, 0 < om i) :
    nonGaussianInfluenceFunctional om j 0 =
      ∏ i : Fin M, Real.sqrt (2 * Real.pi / om i) * Real.exp (j i ^ 2 / (2 * om i)) := by
  rw [nonGaussianInfluenceFactorises]
  exact Finset.prod_congr rfl fun i _ ↦ nonGaussianOneModeFreeValue (om i) (j i) (hom i)

/-- A diagonal matrix with strictly positive diagonal entries `ω_i > 0` is symmetric positive
definite. -/
theorem posDef_diagonal {M : ℕ} (om : Fin M → ℝ) (hom : ∀ i : Fin M, 0 < om i) :
    (Matrix.diagonal om).PosDef := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  exact Matrix.PosDef.diagonal hom

/-- **Theorem 4.2 (Determinant form)**: for `ω_i > 0` and `A = diag(ω)`,
`ℱ_0(j) = (2π)^{M/2} (det A)^{-1/2} exp((1/2) j^T A⁻¹ j)`. -/
theorem nonGaussianInfluenceFreeValue_matrix {M : ℕ} (om j : Fin M → ℝ)
    (hom : ∀ i : Fin M, 0 < om i) :
    nonGaussianInfluenceFunctional om j 0 =
      gaussianPartitionValue (Matrix.diagonal om) *
        Real.exp ((1 / 2 : ℝ) * dotProduct j ((Matrix.diagonal om)⁻¹.mulVec j)) := by
  rw [nonGaussianInfluenceFreeValue om j hom, Finset.prod_mul_distrib]
  have hdet : 0 < (Matrix.diagonal om).det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ ↦ hom i
  have hpart :
      gaussianPartitionValue (Matrix.diagonal om) =
        ∏ i : Fin M, Real.sqrt (2 * Real.pi / om i) := by
    rw [gaussianPartitionValue_eq_sqrt _ hdet, Matrix.det_diagonal]
    have hsqrt_prod :
        Real.sqrt (∏ i : Fin M, om i) = ∏ i : Fin M, Real.sqrt (om i) := by
      simp_rw [Real.sqrt_eq_rpow]
      exact (Real.finsetProd_rpow Finset.univ om (fun i _ ↦ (hom i).le) (1 / 2 : ℝ)).symm
    have hnum : Real.sqrt (2 * Real.pi) ^ M = ∏ _i : Fin M, Real.sqrt (2 * Real.pi) := by
      rw [Finset.prod_const, Finset.card_fin]
    rw [hsqrt_prod, hnum, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.sqrt_div (by positivity)]
  have hinv : (Matrix.diagonal om)⁻¹ = Matrix.diagonal (fun i ↦ (om i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i ↦ om i * (om i)⁻¹) = fun _ ↦ (1 : ℝ) := by
      ext i
      exact mul_inv_cancel₀ (hom i).ne'
    rw [h1, Matrix.diagonal_one]
  have hexp :
      Real.exp ((1 / 2 : ℝ) * dotProduct j ((Matrix.diagonal om)⁻¹.mulVec j)) =
        ∏ i : Fin M, Real.exp (j i ^ 2 / (2 * om i)) := by
    rw [hinv, ← Real.exp_sum]
    congr 1
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : om i ≠ 0 := (hom i).ne'
    field_simp [hi]
  rw [hpart, hexp]

/-- **Theorem 4.2 (Interior smoothness)**: for `ω_i > 0`, `λ ↦ ℱ_λ(j)` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_Ioi_nonGaussianInfluenceFunctional {M : ℕ} (om j : Fin M → ℝ)
    (hom : ∀ i : Fin M, 0 < om i) :
    ContDiffOn ℝ ∞ (fun l ↦ nonGaussianInfluenceFunctional om j l) (Ioi 0) := by
  have hcongr :
      (fun l ↦ nonGaussianInfluenceFunctional om j l) =
        fun l ↦ ∏ i : Fin M, nonGaussianOneModeIntegral (om i) (j i) l := by
    ext l
    exact nonGaussianInfluenceFactorises om j l
  rw [hcongr]
  exact contDiffOn_prod fun i _ ↦ contDiffOn_nonGaussianOneModeIntegral (om i) (j i) (hom i)

/-- **Theorem 4.2 (Boundary smoothness)**: for `ω_i > 0`, `λ ↦ ℱ_λ(j)` is `C^∞` on the closed
half-line `[0, ∞)` in the sense of one-sided derivatives at `0`. -/
theorem contDiffOn_Ici_nonGaussianInfluenceFunctional {M : ℕ} (om j : Fin M → ℝ)
    (hom : ∀ i : Fin M, 0 < om i) :
    ContDiffOn ℝ ∞ (fun l ↦ nonGaussianInfluenceFunctional om j l) (Ici 0) := by
  have hcongr :
      (fun l ↦ nonGaussianInfluenceFunctional om j l) =
        fun l ↦ ∏ i : Fin M, nonGaussianOneModeIntegral (om i) (j i) l := by
    ext l
    exact nonGaussianInfluenceFactorises om j l
  rw [hcongr]
  exact contDiffOn_prod fun i _ ↦ contDiffOn_Ici_nonGaussianOneModeIntegral (om i) (j i) (hom i)

/-- For `ω_i > 0`, `k ∈ ℕ`, and interior coupling `λ > 0`, the quartic moment
`l ↦ influenceQuarticMoment om j l k` is differentiable at `λ` with derivative
`-influenceQuarticMoment om j lam (k + 1)`. -/
theorem hasDerivAt_influenceQuarticMoment {M : ℕ} (om j : Fin M → ℝ)
    (hom : ∀ i : Fin M, 0 < om i) (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun l ↦ influenceQuarticMoment om j l k)
      (-influenceQuarticMoment om j lam (k + 1)) lam := by
  have hhalf : 0 ≤ lam / 2 := by linarith
  have hbound_int :
      Integrable
        (fun φ : Fin M → ℝ ↦
          (∑ i : Fin M, φ i ^ 4) ^ (k + 1) * influenceWeight om j (lam / 2) φ) :=
    integrable_pow_sum_quartic_mul_influenceWeight om j (lam / 2) hom hhalf (k + 1)
  have hmeas : ∀ᶠ l in 𝓝 lam,
      AEStronglyMeasurable
        (fun φ : Fin M → ℝ ↦ (∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j l φ)
        volume := by
    filter_upwards with l
    have hcont : Continuous fun φ : Fin M → ℝ ↦ (∑ i : Fin M, φ i ^ 4) ^ k := by fun_prop
    exact (hcont.mul (continuous_influenceWeight om j l)).aestronglyMeasurable
  have hFint :
      Integrable
        (fun φ : Fin M → ℝ ↦ (∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j lam φ) :=
    integrable_pow_sum_quartic_mul_influenceWeight om j lam hom hlam.le k
  have hF'meas :
      AEStronglyMeasurable
        (fun φ : Fin M → ℝ ↦
          -((∑ i : Fin M, φ i ^ 4) ^ (k + 1) * influenceWeight om j lam φ))
        volume := by
    have hcont : Continuous fun φ : Fin M → ℝ ↦ (∑ i : Fin M, φ i ^ 4) ^ (k + 1) := by fun_prop
    exact ((hcont.mul (continuous_influenceWeight om j lam)).neg).aestronglyMeasurable
  have h_bound : ∀ᵐ φ ∂(volume : Measure (Fin M → ℝ)), ∀ l ∈ Metric.ball lam (lam / 2),
      ‖-((∑ i : Fin M, φ i ^ 4) ^ (k + 1) * influenceWeight om j l φ)‖ ≤
        (∑ i : Fin M, φ i ^ 4) ^ (k + 1) * influenceWeight om j (lam / 2) φ := by
    filter_upwards with φ l hl
    have hl2 : lam / 2 ≤ l := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hl
      linarith [hl.1]
    have hs : 0 ≤ ∑ i : Fin M, φ i ^ 4 := Finset.sum_nonneg fun i _ ↦ by positivity
    have hw : influenceWeight om j l φ ≤ influenceWeight om j (lam / 2) φ :=
      influenceWeight_antitone om j φ hl2
    rw [norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (pow_nonneg hs (k + 1)) (influenceWeight_nonneg om j l φ))]
    exact mul_le_mul_of_nonneg_left hw (pow_nonneg hs (k + 1))
  have h_diff : ∀ᵐ φ ∂(volume : Measure (Fin M → ℝ)), ∀ l ∈ Metric.ball lam (lam / 2),
      HasDerivAt
        (fun l ↦ (∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j l φ)
        (-((∑ i : Fin M, φ i ^ 4) ^ (k + 1) * influenceWeight om j l φ)) l := by
    filter_upwards with φ l _
    set S : ℝ := ∑ i : Fin M, φ i ^ 4
    have h0 : HasDerivAt (fun l : ℝ ↦ l * S) S l := by
      simpa using (hasDerivAt_id l).mul_const S
    have hg :
        HasDerivAt
          (fun l : ℝ ↦
            -(1 / 2 : ℝ) * (∑ i : Fin M, om i * φ i ^ 2) + (∑ i : Fin M, j i * φ i) - l * S)
          (-S) l :=
      h0.const_sub _
    have hres := hg.exp.const_mul (S ^ k)
    have heqfn :
        (fun l ↦ S ^ k * influenceWeight om j l φ) =
          fun l ↦
            S ^ k * Real.exp (-(1 / 2 : ℝ) * (∑ i : Fin M, om i * φ i ^ 2) +
              (∑ i : Fin M, j i * φ i) - l * S) := rfl
    rw [heqfn]
    convert hres using 1
    rw [influenceWeight_apply, pow_succ']
    ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds lam (by linarith : (0 : ℝ) < lam / 2))
    hmeas hFint hF'meas h_bound hbound_int h_diff
  have h2 := hmain.2
  rw [integral_neg] at h2
  exact h2

private lemma exp_neg_sub_one_add_le_inf (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (-u) - 1 + u ≤ u ^ 2 := by
  have h1 : (1 : ℝ) + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpos : (0 : ℝ) < 1 + u := by linarith
  have h2 : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hpos h1
  have h3 : 1 / (1 + u) ≤ 1 - u + u ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

private lemma exp_neg_sub_one_add_nonneg_inf (u : ℝ) :
    0 ≤ Real.exp (-u) - 1 + u := by
  have h := Real.add_one_le_exp (-u)
  linarith

/-- At the boundary `λ = 0`, `l ↦ influenceQuarticMoment om j l k` admits a right derivative
within `[0, ∞)` equal to `-influenceQuarticMoment om j 0 (k + 1)`. -/
theorem hasDerivWithinAt_influenceQuarticMoment_zero {M : ℕ} (om j : Fin M → ℝ)
    (hom : ∀ i : Fin M, 0 < om i) (k : ℕ) :
    HasDerivWithinAt (fun l ↦ influenceQuarticMoment om j l k)
      (-influenceQuarticMoment om j 0 (k + 1)) (Ici 0) 0 := by
  set f : ℝ → ℝ := fun l ↦ influenceQuarticMoment om j l k with hf
  set C : ℝ := influenceQuarticMoment om j 0 (k + 2) with hC
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have key :
      ∀ l : ℝ, 0 < l →
        ‖slope f 0 l - (-influenceQuarticMoment om j 0 (k + 1))‖ ≤ l * C := by
    intro l hl
    have hint_l := integrable_pow_sum_quartic_mul_influenceWeight om j l hom hl.le k
    have hint_0 := integrable_pow_sum_quartic_mul_influenceWeight om j 0 hom le_rfl k
    have hint_k1 := integrable_pow_sum_quartic_mul_influenceWeight om j 0 hom le_rfl (k + 1)
    have hint_k2 := integrable_pow_sum_quartic_mul_influenceWeight om j 0 hom le_rfl (k + 2)
    have hI1 :
        Integrable
          (fun φ : Fin M → ℝ ↦
            ((∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j l φ -
              (∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j 0 φ) / l)
          volume :=
      (hint_l.sub hint_0).div_const l
    have hslope :
        slope f 0 l =
          (∫ φ : Fin M → ℝ,
            ((∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j l φ -
              (∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j 0 φ)) / l := by
      rw [slope_def_field, hf]
      simp only [influenceQuarticMoment_def, sub_zero]
      rw [integral_sub hint_l hint_0]
    have hrepr :
        slope f 0 l - (-influenceQuarticMoment om j 0 (k + 1)) =
          ∫ φ : Fin M → ℝ,
            (((∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j l φ -
              (∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j 0 φ) / l +
              (∑ i : Fin M, φ i ^ 4) ^ (k + 1) * influenceWeight om j 0 φ) := by
      rw [hslope, sub_neg_eq_add, influenceQuarticMoment_def, ← integral_div,
        integral_add hI1 hint_k1]
    rw [hrepr]
    have hbound :
        ∀ φ : Fin M → ℝ,
          ‖((∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j l φ -
              (∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j 0 φ) / l +
              (∑ i : Fin M, φ i ^ 4) ^ (k + 1) * influenceWeight om j 0 φ‖ ≤
            l * ((∑ i : Fin M, φ i ^ 4) ^ (k + 2) * influenceWeight om j 0 φ) := by
      intro φ
      set S : ℝ := ∑ i : Fin M, φ i ^ 4
      have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ by positivity
      have hu : 0 ≤ l * S := mul_nonneg hl.le hS
      set u : ℝ := l * S with hu_def
      have hexpr :
          (S ^ k * influenceWeight om j l φ - S ^ k * influenceWeight om j 0 φ) / l +
              S ^ (k + 1) * influenceWeight om j 0 φ =
            S ^ k * (((Real.exp (-u) - 1 + u) / l) * influenceWeight om j 0 φ) := by
        rw [influenceWeight_eq_exp_mul_zero om j l φ, pow_succ]
        change (S ^ k * (Real.exp (-(l * S)) * influenceWeight om j 0 φ) -
            S ^ k * influenceWeight om j 0 φ) / l +
          S ^ k * S * influenceWeight om j 0 φ =
            S ^ k * (((Real.exp (-u) - 1 + u) / l) * influenceWeight om j 0 φ)
        simp only [← hu_def]
        field_simp
        rw [hu_def]
      rw [hexpr, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hS k), abs_of_pos (influenceWeight_pos om j 0 φ)]
      have h1 : 0 ≤ (Real.exp (-u) - 1 + u) / l :=
        div_nonneg (exp_neg_sub_one_add_nonneg_inf u) hl.le
      rw [abs_of_nonneg h1]
      have h2 : (Real.exp (-u) - 1 + u) / l ≤ l * S ^ 2 := by
        rw [div_le_iff₀ hl]
        calc Real.exp (-u) - 1 + u ≤ u ^ 2 := exp_neg_sub_one_add_le_inf u hu
          _ = l * S ^ 2 * l := by rw [hu_def]; ring
      calc S ^ k * ((Real.exp (-u) - 1 + u) / l * influenceWeight om j 0 φ)
          ≤ S ^ k * (l * S ^ 2 * influenceWeight om j 0 φ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2 (influenceWeight_nonneg om j 0 φ))
              (pow_nonneg hS k)
        _ = l * (S ^ (k + 2) * influenceWeight om j 0 φ) := by rw [pow_add]; ring
    calc
      ‖∫ φ : Fin M → ℝ,
          (((∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j l φ -
            (∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j 0 φ) / l +
            (∑ i : Fin M, φ i ^ 4) ^ (k + 1) * influenceWeight om j 0 φ)‖
        ≤ ∫ φ : Fin M → ℝ,
            l * ((∑ i : Fin M, φ i ^ 4) ^ (k + 2) * influenceWeight om j 0 φ) :=
          norm_integral_le_of_norm_le (hint_k2.const_mul l) (Eventually.of_forall hbound)
      _ = l * C := by rw [hC, influenceQuarticMoment_def, integral_const_mul]
  have hsq : Tendsto (fun l : ℝ ↦ l * C) (𝓝[Ici (0 : ℝ) \ {0}] 0) (𝓝 0) := by
    have h : Tendsto (fun l : ℝ ↦ l * C) (𝓝 0) (𝓝 (0 * C)) :=
      (continuous_id.mul continuous_const).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hsq
  filter_upwards [self_mem_nhdsWithin] with l hl
  have hl0 : 0 < l := lt_of_le_of_ne hl.1 (Ne.symm hl.2)
  simpa using key l hl0

/-- For `ω_i > 0`, `k ∈ ℕ`, and `λ ≥ 0`, `l ↦ influenceQuarticMoment om j l k` has derivative
within `[0, ∞)` equal to `-influenceQuarticMoment om j lam (k + 1)`. -/
theorem hasDerivWithinAt_influenceQuarticMoment {M : ℕ} (om j : Fin M → ℝ)
    (hom : ∀ i : Fin M, 0 < om i) (k : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    HasDerivWithinAt (fun l ↦ influenceQuarticMoment om j l k)
      (-influenceQuarticMoment om j lam (k + 1)) (Ici 0) lam := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · exact hasDerivWithinAt_influenceQuarticMoment_zero om j hom k
  · exact (hasDerivAt_influenceQuarticMoment om j hom k hpos).hasDerivWithinAt

/-- For `ω_i > 0` and interior coupling `λ > 0`, `l ↦ ℱ_l(j)` has derivative
`-influenceQuarticMoment om j lam 1` at `λ`. -/
theorem hasDerivAt_nonGaussianInfluenceFunctional {M : ℕ} (om j : Fin M → ℝ)
    (hom : ∀ i : Fin M, 0 < om i) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun l ↦ nonGaussianInfluenceFunctional om j l)
      (-influenceQuarticMoment om j lam 1) lam := by
  simpa using hasDerivAt_influenceQuarticMoment om j hom 0 hlam

/-- At `λ = 0`, `l ↦ ℱ_l(j)` admits a right derivative within `[0, ∞)` equal to
`-influenceQuarticMoment om j 0 1`. -/
theorem hasDerivWithinAt_nonGaussianInfluenceFunctional_zero {M : ℕ} (om j : Fin M → ℝ)
    (hom : ∀ i : Fin M, 0 < om i) :
    HasDerivWithinAt (fun l ↦ nonGaussianInfluenceFunctional om j l)
      (-influenceQuarticMoment om j 0 1) (Ici 0) 0 := by
  simpa using hasDerivWithinAt_influenceQuarticMoment_zero om j hom 0

/-- For `ω_i > 0` and `λ ≥ 0`, `l ↦ ℱ_l(j)` has derivative within `[0, ∞)` equal to
`-influenceQuarticMoment om j lam 1`. -/
theorem hasDerivWithinAt_nonGaussianInfluenceFunctional {M : ℕ} (om j : Fin M → ℝ)
    (hom : ∀ i : Fin M, 0 < om i) {lam : ℝ} (hlam : 0 ≤ lam) :
    HasDerivWithinAt (fun l ↦ nonGaussianInfluenceFunctional om j l)
      (-influenceQuarticMoment om j lam 1) (Ici 0) lam := by
  simpa using hasDerivWithinAt_influenceQuarticMoment om j hom 0 hlam

private theorem iteratedDeriv_influenceQuarticMoment {M : ℕ} (om j : Fin M → ℝ)
    (hom : ∀ i : Fin M, 0 < om i) (m k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    iteratedDeriv k (fun l ↦ influenceQuarticMoment om j l m) lam =
      (-1 : ℝ) ^ k * influenceQuarticMoment om j lam (m + k) := by
  induction k generalizing lam with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq :
        iteratedDeriv k (fun l ↦ influenceQuarticMoment om j l m) =ᶠ[𝓝 lam]
          fun l ↦ (-1 : ℝ) ^ k * influenceQuarticMoment om j l (m + k) := by
      filter_upwards [isOpen_Ioi.mem_nhds hlam] with l hl
      exact ih hl
    rw [heq.deriv_eq,
      ((hasDerivAt_influenceQuarticMoment om j hom (m + k) hlam).const_mul ((-1 : ℝ) ^ k)).deriv]
    have hidx : m + k + 1 = m + (k + 1) := by omega
    rw [hidx, pow_succ]
    ring

/-- **Theorem 4.2 (Interior higher coupling derivatives)**: for `ω_i > 0`, `k ∈ ℕ`, and `λ > 0`,
`d^k/dλ^k ℱ_λ(j) = (-1)^k ∫ φ, (∑_i φ_i⁴)^k influenceWeight om j lam φ`. -/
theorem iteratedDeriv_nonGaussianInfluenceFunctional {M : ℕ} (om j : Fin M → ℝ)
    (hom : ∀ i : Fin M, 0 < om i) (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    iteratedDeriv k (fun l ↦ nonGaussianInfluenceFunctional om j l) lam =
      (-1 : ℝ) ^ k *
        ∫ φ : Fin M → ℝ, (∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j lam φ := by
  have h := iteratedDeriv_influenceQuarticMoment om j hom 0 k hlam
  simp only [influenceQuarticMoment_zero, zero_add] at h
  rw [h, influenceQuarticMoment_def]

private theorem iteratedDerivWithin_Ici_influenceQuarticMoment {M : ℕ} (om j : Fin M → ℝ)
    (hom : ∀ i : Fin M, 0 < om i) (m k : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    iteratedDerivWithin k (fun l ↦ influenceQuarticMoment om j l m) (Ici 0) lam =
      (-1 : ℝ) ^ k * influenceQuarticMoment om j lam (m + k) := by
  have hs : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  induction k generalizing lam with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ]
    have hcongr :
        EqOn (iteratedDerivWithin k (fun l ↦ influenceQuarticMoment om j l m) (Ici 0))
          (fun l ↦ (-1 : ℝ) ^ k * influenceQuarticMoment om j l (m + k)) (Ici 0) :=
      fun l hl ↦ ih hl
    rw [derivWithin_congr hcongr (ih hlam),
      ((hasDerivWithinAt_influenceQuarticMoment om j hom (m + k) hlam).const_mul
        ((-1 : ℝ) ^ k)).derivWithin (hs lam hlam)]
    have hidx : m + k + 1 = m + (k + 1) := by omega
    rw [hidx, pow_succ]
    ring

/-- **Theorem 4.2 (Higher coupling derivatives on `[0, ∞)`)**: for `ω_i > 0`, `k ∈ ℕ`, and
`λ ≥ 0` (including the boundary `λ = 0`), the `k`-th derivative within `[0, ∞)` is
`(-1)^k ∫ φ, (∑_i φ_i⁴)^k influenceWeight om j lam φ`. -/
theorem iteratedDerivWithin_Ici_nonGaussianInfluenceFunctional {M : ℕ} (om j : Fin M → ℝ)
    (hom : ∀ i : Fin M, 0 < om i) (k : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    iteratedDerivWithin k (fun l ↦ nonGaussianInfluenceFunctional om j l) (Ici 0) lam =
      (-1 : ℝ) ^ k *
        ∫ φ : Fin M → ℝ, (∑ i : Fin M, φ i ^ 4) ^ k * influenceWeight om j lam φ := by
  have h := iteratedDerivWithin_Ici_influenceQuarticMoment om j hom 0 k hlam
  simp only [influenceQuarticMoment_zero, zero_add] at h
  rw [h, influenceQuarticMoment_def]

/-! ### 5. Section 6 illustrative applications -/

/-- **Section 6.1 (Duffing stationary partition function)**: for temperature `T > 0` and coupling
`λ ≥ 0`, the unrescaled Duffing stationary weight `exp(-(1/T)(x²/2 + λx⁴))` has improper HK
integral equal to `I(1/T, 0, λ/T)`. -/
theorem hasImproperHKIntegral_duffingWeight (T lam : ℝ) (hT : 0 < T) (hlam : 0 ≤ lam) :
    HasImproperHKIntegral
      (fun x : Fin 1 → ℝ ↦ Real.exp (-(1 / T) * ((x 0) ^ 2 / 2 + lam * (x 0) ^ 4)))
      (nonGaussianOneModeIntegral (1 / T) 0 (lam / T)) := by
  have h := hasImproperHKIntegral_oneModeWeight (1 / T) 0 (lam / T)
    (one_div_pos.mpr hT) (div_nonneg hlam hT.le)
  have heq :
      (fun x : Fin 1 → ℝ ↦ oneModeWeight (1 / T) 0 (lam / T) (x 0)) =
        fun x : Fin 1 → ℝ ↦ Real.exp (-(1 / T) * ((x 0) ^ 2 / 2 + lam * (x 0) ^ 4)) := by
    ext x
    rw [oneModeWeight_def]
    congr 1
    ring
  rwa [heq] at h

/-- Stationary variance `⟨x²⟩_λ = M_2(1/T, 0, λ/T) / M_0(1/T, 0, λ/T)` of the classical Duffing
oscillator at temperature `T > 0` and physical quartic coupling `λ`. -/
def duffingVariance (T lam : ℝ) : ℝ :=
  oneModeMoment (1 / T) 0 (lam / T) 2 / oneModeMoment (1 / T) 0 (lam / T) 0

/-- Unapplied formula for `duffingVariance`. -/
theorem duffingVariance_def (T : ℝ) :
    duffingVariance T =
      fun lam ↦ oneModeMoment (1 / T) 0 (lam / T) 2 / oneModeMoment (1 / T) 0 (lam / T) 0 := by
  rfl

/-- Applied formula for `duffingVariance`. -/
@[simp]
theorem duffingVariance_apply (T lam : ℝ) :
    duffingVariance T lam =
      oneModeMoment (1 / T) 0 (lam / T) 2 / oneModeMoment (1 / T) 0 (lam / T) 0 := by
  rfl

/-- **Section 6.1 (Rescaled Duffing variance derivative)**: with the rescaled coupling `λ̃ = λ/T`,
the derivative of `M_2(1/T, 0, λ̃) / M_0(1/T, 0, λ̃)` with respect to `λ̃` at `λ̃ = 0` is
`-12 T³`. -/
theorem duffing_rescaled_variance_deriv_zero (T : ℝ) (hT : 0 < T) :
    HasDerivWithinAt
      (fun l ↦ oneModeMoment (1 / T) 0 l 2 / oneModeMoment (1 / T) 0 l 0)
      (-12 * T ^ 3) (Ici 0) 0 := by
  have hom : 0 < 1 / T := one_div_pos.mpr hT
  have hnum := hasDerivWithinAt_oneModeMoment_zero (1 / T) 0 hom 2
  have hden := hasDerivWithinAt_oneModeMoment_zero (1 / T) 0 hom 0
  have hm0_pos : 0 < oneModeMoment (1 / T) 0 0 0 := by
    rw [oneModeMoment_zero]
    exact nonGaussianOneModePos (1 / T) 0 0 hom le_rfl
  have hquot := hnum.div hden hm0_pos.ne'
  have hdiv : 2 * Real.pi / (1 / T) = 2 * Real.pi * T := by field_simp [hT.ne']
  have h0 : oneModeMoment (1 / T) 0 0 0 = Real.sqrt (2 * Real.pi * T) := by
    rw [oneModeMoment_zero, nonGaussianOneModeFreeValue (1 / T) 0 hom, hdiv]
    simp
  have h2 : oneModeMoment (1 / T) 0 0 2 = T * Real.sqrt (2 * Real.pi * T) := by
    rw [oneModeMoment_two_free_general (1 / T) hom, hdiv]
    field_simp [hT.ne']
  have h4 : oneModeMoment (1 / T) 0 0 4 = 3 * T ^ 2 * Real.sqrt (2 * Real.pi * T) := by
    rw [oneModeMoment_four_free_general (1 / T) hom, hdiv]
    field_simp [hT.ne']
  have h6 : oneModeMoment (1 / T) 0 0 6 = 15 * T ^ 3 * Real.sqrt (2 * Real.pi * T) := by
    rw [oneModeMoment_six_free_general (1 / T) hom, hdiv]
    field_simp [hT.ne']
  have hs_ne : Real.sqrt (2 * Real.pi * T) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  convert hquot using 1
  rw [h0, h2, h4, h6]
  field_simp [hs_ne]
  ring

/-- **Section 6.1 (Physical Duffing variance derivative)**: with respect to the unrescaled
physical coupling `λ` in `exp(-(1/T)(x²/2 + λx⁴))`, the right derivative of `duffingVariance T`
at `λ = 0` is `-12 T²`. -/
theorem duffing_physical_variance_deriv_zero (T : ℝ) (hT : 0 < T) :
    HasDerivWithinAt (fun l ↦ duffingVariance T l) (-12 * T ^ 2) (Ici 0) 0 := by
  have hres :
      HasDerivWithinAt
        (fun l ↦ oneModeMoment (1 / T) 0 l 2 / oneModeMoment (1 / T) 0 l 0)
        (-12 * T ^ 3) (Ici 0) (0 / T) := by
    simpa using duffing_rescaled_variance_deriv_zero T hT
  have hlin : HasDerivWithinAt (fun l : ℝ ↦ l / T) (1 / T) (Ici 0) 0 := by
    simpa [div_eq_mul_inv] using ((hasDerivWithinAt_id (0 : ℝ) (Ici 0)).mul_const (T⁻¹))
  have hmaps : MapsTo (fun l : ℝ ↦ l / T) (Ici 0) (Ici 0) :=
    fun _ hl ↦ div_nonneg hl hT.le
  have hcomp := hres.comp (0 : ℝ) hlin hmaps
  have hcomp' :
      HasDerivWithinAt (fun l ↦ duffingVariance T l) ((-12 * T ^ 3) * (1 / T)) (Ici 0) 0 := by
    simpa only [Function.comp_def, duffingVariance_def] using hcomp
  have heq : (-12 * T ^ 3) * (1 / T) = -12 * T ^ 2 := by
    field_simp [hT.ne']
  rwa [heq] at hcomp'

/-- **Section 6.1 (Counterexample at `T = 2`)**: for the unrescaled physical Duffing stationary
weight `exp(-(1/T)(x²/2 + λx⁴))` at `T = 2`, the right derivative of the variance at `λ = 0` is
`-12 * 2² ≠ -12 * 2³`, so the formula `-12 T³` requires the rescaled parameter `λ / T`. -/
theorem duffing_unrescaled_variance_deriv_counterexample :
    HasDerivWithinAt (fun l ↦ duffingVariance 2 l) (-12 * (2 : ℝ) ^ 2) (Ici 0) 0 ∧
      (-12 * (2 : ℝ) ^ 2 : ℝ) ≠ -12 * (2 : ℝ) ^ 3 ∧
      ¬ HasDerivWithinAt (fun l ↦ duffingVariance 2 l) (-12 * (2 : ℝ) ^ 3) (Ici 0) 0 := by
  have hphys := duffing_physical_variance_deriv_zero 2 (by norm_num)
  have hne : (-12 * (2 : ℝ) ^ 2 : ℝ) ≠ -12 * (2 : ℝ) ^ 3 := by norm_num
  refine ⟨hphys, hne, fun hbad ↦ hne ?_⟩
  have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 le_rfl
  exact (hphys.derivWithin hu).symm.trans (hbad.derivWithin hu)

/-- **Section 6.2 & 6.4 (Logarithmic derivative at `λ = 0`)**: for `ω_i > 0`,
`∂_λ log ℱ_λ(j)|_{λ=0} = -∑_i M_4(ω_i, j_i, 0) / M_0(ω_i, j_i, 0)`. -/
theorem hasDerivWithinAt_log_nonGaussianInfluenceFunctional_zero {M : ℕ} (om j : Fin M → ℝ)
    (hom : ∀ i : Fin M, 0 < om i) :
    HasDerivWithinAt (fun l ↦ Real.log (nonGaussianInfluenceFunctional om j l))
      (-(∑ i : Fin M, oneModeMoment (om i) (j i) 0 4 / oneModeMoment (om i) (j i) 0 0))
      (Ici 0) 0 := by
  have hterm :
      ∀ i ∈ (Finset.univ : Finset (Fin M)),
        HasDerivWithinAt (fun l ↦ Real.log (nonGaussianOneModeIntegral (om i) (j i) l))
          (-(oneModeMoment (om i) (j i) 0 4 / oneModeMoment (om i) (j i) 0 0)) (Ici 0) 0 := by
    intro i _
    have hi := hasDerivWithinAt_oneModeIntegral_zero (om i) (j i) (hom i)
    have hpos : nonGaussianOneModeIntegral (om i) (j i) 0 ≠ 0 :=
      (nonGaussianOneModePos (om i) (j i) 0 (hom i) le_rfl).ne'
    have hcomp := (Real.hasDerivAt_log hpos).comp_hasDerivWithinAt 0 hi
    have heq_d :
        (nonGaussianOneModeIntegral (om i) (j i) 0)⁻¹ * (-oneModeMoment (om i) (j i) 0 4) =
          -(oneModeMoment (om i) (j i) 0 4 / oneModeMoment (om i) (j i) 0 0) := by
      rw [oneModeMoment_zero]
      ring
    rw [← heq_d]
    exact hcomp
  have hsum := HasDerivWithinAt.fun_sum hterm
  have hlog :
      ∀ l ∈ Ici (0 : ℝ),
        Real.log (nonGaussianInfluenceFunctional om j l) =
          ∑ i : Fin M, Real.log (nonGaussianOneModeIntegral (om i) (j i) l) := by
    intro l hl
    rw [nonGaussianInfluenceFactorises]
    exact Real.log_prod fun i _ ↦
      (nonGaussianOneModePos (om i) (j i) l (hom i) hl).ne'
  have heq :
      (-(∑ i : Fin M, oneModeMoment (om i) (j i) 0 4 / oneModeMoment (om i) (j i) 0 0)) =
        ∑ i : Fin M, -(oneModeMoment (om i) (j i) 0 4 / oneModeMoment (om i) (j i) 0 0) := by
    simp
  rw [heq]
  exact hsum.congr (fun l hl ↦ hlog l hl) (hlog 0 le_rfl)

/-- **Section 6.3 (Wilson--Cowan neural field)**: at quartic coupling `λ = 1 / 3` and `ω_i > 0`,
the matrix-action functional integral has improper HK integral equal to
`∏_i I(ω_i, j_i, 1 / 3)`. -/
theorem wilsonCowan_influence_eq {M : ℕ} (om j : Fin M → ℝ) (hom : ∀ i : Fin M, 0 < om i) :
    HasImproperHKIntegral
      (fun φ : Fin M → ℝ ↦
        Real.exp (-gaussianQuadraticAction (Matrix.diagonal om) φ + dotProduct j φ -
          (1 / 3 : ℝ) * ∑ i : Fin M, φ i ^ 4))
      (∏ i : Fin M, nonGaussianOneModeIntegral (om i) (j i) (1 / 3)) := by
  have h := hasImproperHKIntegral_nonGaussianInfluenceFunctional_matrix om j (1 / 3) hom
    (by norm_num)
  rwa [nonGaussianInfluenceFactorises] at h

/-- **Section 6.3 (Wilson--Cowan Gaussian bounds)**: at `λ = 1 / 3` and `ω_i > 0`, the stationary
influence functional satisfies `0 < ℱ_{1/3}(j) ≤ ℱ_0(j)`. -/
theorem wilsonCowan_influence_bounds {M : ℕ} (om j : Fin M → ℝ) (hom : ∀ i : Fin M, 0 < om i) :
    0 < nonGaussianInfluenceFunctional om j (1 / 3) ∧
      nonGaussianInfluenceFunctional om j (1 / 3) ≤ nonGaussianInfluenceFunctional om j 0 :=
  nonGaussianInfluenceBounded om j (1 / 3) hom (by norm_num)

/-! ### 6. Non-degenerate `M = 2` witness and Definition 2.2 half-open tag counterexample -/

/-- Concrete non-degenerate `M = 2` intended-domain witness with distinct positive frequencies
`ω = ![1, 4]`, nonzero asymmetric sources `j = ![1, -2]`, and positive quartic coupling
`λ = 1 / 2`, jointly satisfying positive definiteness, improper HK integrability, factorisation,
strict Gaussian upper bound, interior derivative, and boundary logarithmic derivative. -/
theorem exists_nondegenerate_influenceFunctional_witness :
    ∃ (om j : Fin 2 → ℝ) (lam : ℝ),
      (∀ i : Fin 2, 0 < om i) ∧
      om 0 ≠ om 1 ∧
      j 0 ≠ 0 ∧ j 1 ≠ 0 ∧
      0 < lam ∧
      (Matrix.diagonal om).PosDef ∧
      HasImproperHKIntegral (influenceWeight om j lam)
        (nonGaussianInfluenceFunctional om j lam) ∧
      nonGaussianInfluenceFunctional om j lam =
        nonGaussianOneModeIntegral (om 0) (j 0) lam *
          nonGaussianOneModeIntegral (om 1) (j 1) lam ∧
      0 < nonGaussianInfluenceFunctional om j lam ∧
      nonGaussianInfluenceFunctional om j lam < nonGaussianInfluenceFunctional om j 0 ∧
      HasDerivAt (fun l ↦ nonGaussianInfluenceFunctional om j l)
        (-influenceQuarticMoment om j lam 1) lam ∧
      HasDerivWithinAt (fun l ↦ Real.log (nonGaussianInfluenceFunctional om j l))
        (-(oneModeMoment (om 0) (j 0) 0 4 / oneModeMoment (om 0) (j 0) 0 0 +
          oneModeMoment (om 1) (j 1) 0 4 / oneModeMoment (om 1) (j 1) 0 0)) (Ici 0) 0 := by
  let om : Fin 2 → ℝ := ![1, 4]
  let j : Fin 2 → ℝ := ![1, -2]
  let lam : ℝ := 1 / 2
  have hom : ∀ i : Fin 2, 0 < om i := by
    intro i
    fin_cases i <;> norm_num [om]
  have hlam : 0 < lam := by norm_num [lam]
  have h0 : nonGaussianOneModeIntegral (om 0) (j 0) lam <
      nonGaussianOneModeIntegral (om 0) (j 0) 0 :=
    (nonGaussianOneModeStrictAntiOn (om 0) (j 0) (hom 0)) le_rfl hlam.le hlam
  have h1 : nonGaussianOneModeIntegral (om 1) (j 1) lam <
      nonGaussianOneModeIntegral (om 1) (j 1) 0 :=
    (nonGaussianOneModeStrictAntiOn (om 1) (j 1) (hom 1)) le_rfl hlam.le hlam
  have hstrict :
      nonGaussianInfluenceFunctional om j lam < nonGaussianInfluenceFunctional om j 0 := by
    rw [nonGaussianInfluenceFactorises, nonGaussianInfluenceFactorises,
      Fin.prod_univ_two, Fin.prod_univ_two]
    exact mul_lt_mul h0 h1.le (nonGaussianOneModePos _ _ _ (hom 1) hlam.le)
      (nonGaussianOneModePos _ _ _ (hom 0) le_rfl).le
  refine ⟨om, j, lam, hom, ?_, ?_, ?_, hlam, posDef_diagonal om hom,
    hasImproperHKIntegral_nonGaussianInfluenceFunctional om j lam hom hlam.le, ?_,
    nonGaussianInfluencePos om j lam hom hlam.le, hstrict,
    hasDerivAt_nonGaussianInfluenceFunctional om j hom hlam, ?_⟩
  · norm_num [om]
  · norm_num [j]
  · norm_num [j]
  · rw [nonGaussianInfluenceFactorises, Fin.prod_univ_two]
  · simpa [Fin.sum_univ_two] using
      hasDerivWithinAt_log_nonGaussianInfluenceFunctional_zero om j hom

/-- **Definition 2.2 half-open tag counterexample**: on the half-open unit interval `(0, 1]` in
`Fin 1 → ℝ` with gauge `δ(x) = x 0 / 2` (for `x 0 > 0`) and `δ(x) = 1` (for `x 0 ≤ 0`), no finite
partition `π` with strict half-open tags `tag J ∈ (J : Set (Fin 1 → ℝ))` can be `δ`-fine. This
explains why Cousin's lemma (`exists_isDeltaFine_taggedCylindricalPartition`) uses closed-box
Henstock tags `tag J ∈ Box.Icc J`. -/
theorem strictHalfOpenTag_cousin_counterexample :
    let I₀ : BoxIntegral.Box (Fin 1) :=
      { lower := fun _ ↦ 0
        upper := fun _ ↦ 1
        lower_lt_upper := fun _ ↦ zero_lt_one }
    let δ : Gauge (Fin 1 → ℝ) :=
      fun x ↦ ⟨if 0 < x 0 then x 0 / 2 else 1, by
        split_ifs with h
        · exact half_pos h
        · exact zero_lt_one⟩
    ∀ (π : BoxIntegral.Prepartition I₀), π.IsPartition →
      ∀ (tag : BoxIntegral.Box (Fin 1) → (Fin 1 → ℝ)),
        (∀ J ∈ π, tag J ∈ (J : Set (Fin 1 → ℝ))) →
        ¬ (∀ J ∈ π, ∀ y ∈ (J : Set (Fin 1 → ℝ)), ‖y - tag J‖ < (δ (tag J) : ℝ)) := by
  intro I₀ δ π hπ tag htag hfine
  obtain ⟨J₀, hJ₀, hmin⟩ := Finset.exists_min_image π.boxes (fun J ↦ J.lower 0) hπ.nonempty_boxes
  have hJ₀_le : J₀ ≤ I₀ := π.le_of_mem' J₀ hJ₀
  have hlow_nonneg : 0 ≤ J₀.lower 0 := (BoxIntegral.Box.le_iff_bounds.mp hJ₀_le).1 0
  have hlow_zero : J₀.lower 0 = 0 := by
    by_contra hne
    have hlow_pos : 0 < J₀.lower 0 := lt_of_le_of_ne hlow_nonneg (Ne.symm hne)
    let x : Fin 1 → ℝ := fun _ ↦ min (J₀.lower 0 / 2) (1 / 2)
    have hx_mem : x ∈ (I₀ : Set (Fin 1 → ℝ)) := by
      rw [BoxIntegral.Box.mem_coe, BoxIntegral.Box.mem_def]
      intro i
      rw [Fin.eq_zero i]
      refine ⟨?_, ?_⟩
      · exact lt_min (half_pos hlow_pos) (by norm_num)
      · exact (min_le_right _ _).trans (by norm_num)
    rw [← hπ.iUnion_eq, BoxIntegral.Prepartition.mem_iUnion] at hx_mem
    obtain ⟨J, hJ, hxJ⟩ := hx_mem
    rw [BoxIntegral.Box.mem_def] at hxJ
    have hJ_min : J₀.lower 0 ≤ J.lower 0 := hmin J hJ
    have hx_lt : J.lower 0 < x 0 := (hxJ 0).1
    have hx_le : x 0 ≤ J₀.lower 0 / 2 := min_le_left _ _
    linarith
  have htagJ₀ : tag J₀ ∈ (J₀ : Set (Fin 1 → ℝ)) := htag J₀ hJ₀
  rw [BoxIntegral.Box.mem_coe, BoxIntegral.Box.mem_def] at htagJ₀
  have htag_pos : 0 < tag J₀ 0 := by
    have := (htagJ₀ 0).1
    linarith [hlow_zero]
  have htag_le : tag J₀ 0 ≤ J₀.upper 0 := (htagJ₀ 0).2
  let y : Fin 1 → ℝ := fun _ ↦ tag J₀ 0 / 4
  have hy_mem : y ∈ (J₀ : Set (Fin 1 → ℝ)) := by
    rw [BoxIntegral.Box.mem_coe, BoxIntegral.Box.mem_def]
    intro i
    rw [Fin.eq_zero i]
    refine ⟨?_, ?_⟩
    · dsimp only [y]
      linarith [hlow_zero]
    · dsimp only [y]
      linarith
  have hlt := hfine J₀ hJ₀ y hy_mem
  have hδ_val : (δ (tag J₀) : ℝ) = tag J₀ 0 / 2 := by
    dsimp only [δ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd htag_pos h]
  have hdist : (3 / 4 : ℝ) * tag J₀ 0 ≤ ‖y - tag J₀‖ := by
    have h1 : |y 0 - tag J₀ 0| ≤ ‖y - tag J₀‖ :=
      Real.norm_eq_abs _ ▸ norm_le_pi_norm (y - tag J₀) 0
    have h2 : y 0 - tag J₀ 0 = -(3 / 4 : ℝ) * tag J₀ 0 := by
      dsimp only [y]
      ring
    rw [h2, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
      abs_of_pos htag_pos] at h1
    exact h1
  linarith

end Papers.arxiv_2609_10793
