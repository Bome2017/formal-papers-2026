module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, Â. Macedo, "On a
   measure-theoretic reading of $\beta$-Gr\"uss-type inequalities", arXiv:2607.06439,
   https://arxiv.org/abs/2607.06439, DOI: https://doi.org/10.1007/s40324-026-00441-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.06439/README.md.
-/

public import Papers.arxiv_2607_06439.AtomicMeasure
public import PaperLib.Probability.Moments.Gruss
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Measure-Theoretic Recovery of $\beta$-Gr\"uss and $\beta$-pre-Gr\"uss Inequalities

This module formalizes Sections 2, 3 (grid constant $\kappa_\beta$ and strict separation witness),
and 4 of `beta_revised.tex`:
- Paper-level probability preliminaries (`lem:centred-covariance`, `lem:korkine`,
  `lem:product-holder`, `lem:cauchy-covariance`, `lem:variance-bound`,
  `thm:measure-sensitive-gruss`, `thm:general-gruss`, `thm:general-pre-gruss`).
- The grid constant $\kappa_\beta := \kappa(P_\beta)$, its bounds $0 \le \kappa_\beta \le 1/4$,
  and the interior Jackson grid $\beta(t) = t/3$ on $[-1/6, 1]$ with $\kappa_\beta = 12/49 < 1/4$.
- Recovery of all Section 4 $\beta$-Chebyshev identities and inequalities (`rem:L1-domain`,
  `cor:beta-variance-identity`, `cor:beta-korkine-holder`, `cor:beta-gruss`, `cor:CHM-415` with
  sharpness and non-monotonicity witnesses, `cor:beta-one-sided`, `cor:beta-pre-gruss`, and the
  convex product counterexample).

## Main declarations

- `Papers.«arxiv-2607.06439».centred_product_integrable`,
  `Papers.«arxiv-2607.06439».centred_covariance_shift`,
  `Papers.«arxiv-2607.06439».centred_covariance`,
  `Papers.«arxiv-2607.06439».korkine_iterated_integral`,
  `Papers.«arxiv-2607.06439».korkine_iterated_integral_of_memLp_conjExponent`,
  `Papers.«arxiv-2607.06439».product_holder_bound`,
  `Papers.«arxiv-2607.06439».korkine_holder_bound`,
  `Papers.«arxiv-2607.06439».cauchy_schwarz_covariance`,
  `Papers.«arxiv-2607.06439».bhatia_davis_popoviciu_variance_bound`,
  `Papers.«arxiv-2607.06439».measure_sensitive_gruss_bounds`,
  `Papers.«arxiv-2607.06439».measure_sensitive_variance_optimal`,
  `Papers.«arxiv-2607.06439».measure_sensitive_mad_optimal`,
  `Papers.«arxiv-2607.06439».measure_sensitive_covariance_optimal`,
  `Papers.«arxiv-2607.06439».general_gruss_inequality`,
  `Papers.«arxiv-2607.06439».general_pre_gruss_L1`,
  `Papers.«arxiv-2607.06439».general_pre_gruss_L2`: Section 2 probability-space
  preliminaries (`lem:centred-covariance` through `thm:general-pre-gruss`).
- `Papers.«arxiv-2607.06439».BetaGrid.betaKappa`: grid constant $\kappa_\beta := \kappa(P_\beta)$.
- `Papers.«arxiv-2607.06439».BetaGrid.jacksonThirdNegSixthOne_betaKappa`: exact evaluation
  $\kappa_\beta = 12/49 < 1/4$ on $[-1/6, 1]$ with $\beta(t) = t/3$.
- `Papers.«arxiv-2607.06439».BetaGrid.integrable_l1NotL2Witness`,
  `Papers.«arxiv-2607.06439».BetaGrid.not_memLp_two_l1NotL2Witness`: explicit
  $L^1(P_\beta) \setminus L^2(P_\beta)$ function on $[-1, 1]$ with $\beta(t) = t/2$.
- `Papers.«arxiv-2607.06439».BetaGrid.beta_variance_identity`,
  `Papers.«arxiv-2607.06439».BetaGrid.beta_variance_centered_integral`,
  `Papers.«arxiv-2607.06439».BetaGrid.beta_variance_nonneg`,
  `Papers.«arxiv-2607.06439».BetaGrid.beta_korkine_identity`,
  `Papers.«arxiv-2607.06439».BetaGrid.beta_korkine_holder_bound`,
  `Papers.«arxiv-2607.06439».BetaGrid.beta_gruss_inequality`,
  `Papers.«arxiv-2607.06439».BetaGrid.beta_gruss_nonneg_factor_ae`,
  `Papers.«arxiv-2607.06439».BetaGrid.beta_gruss_nonneg_factor`,
  `Papers.«arxiv-2607.06439».BetaGrid.beta_one_sided_gruss`,
  `Papers.«arxiv-2607.06439».BetaGrid.beta_pre_gruss_L1`,
  `Papers.«arxiv-2607.06439».BetaGrid.beta_pre_gruss_L2`: $\beta$-Chebyshev covariance
  specializations.
- `Papers.«arxiv-2607.06439».BetaGrid.beta_gruss_nonneg_factor_sharp_witness`,
  `Papers.«arxiv-2607.06439».BetaGrid.betaIntegral_nonmonotone_counterexample`,
  `Papers.«arxiv-2607.06439».BetaGrid.chm_convex_product_counterexample`: sharpness and
  counterexample witnesses from Section 4.

## Source correspondence

Source file: `beta_revised.tex` (Section 2, lines 208--631;
Section 3, lines 887--928; Section 4, lines 973--1443).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory

namespace Papers.arxiv_2607_06439

/-! ### Section 2: Measure-theoretic preliminaries -/

section ProbabilityPreliminaries

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Lemma `lem:centred-covariance` (integrability of centred product). -/
theorem centred_product_integrable [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hfg : Integrable (f * g) P) :
    Integrable (fun ω ↦ (f ω - P[f]) * (g ω - P[g])) P :=
  ProbabilityTheory.integrable_sub_integral_mul_sub_integral_of_integrable_mul hf hg hfg

/-- Lemma `lem:centred-covariance` (general shift by $c \in \mathbb{R}$). -/
theorem centred_covariance_shift [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hfg : Integrable (f * g) P) (c : ℝ) :
    cov[f, g; P] = ∫ ω, (f ω - c) * (g ω - P[g]) ∂P :=
  ProbabilityTheory.covariance_eq_integral_sub_const_mul_sub_integral hf hg hfg c

/-- Lemma `lem:centred-covariance` (centred form at $c = \mathbb{E}_P f$). -/
theorem centred_covariance [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hfg : Integrable (f * g) P) :
    cov[f, g; P] = ∫ ω, (f ω - P[f]) * (g ω - P[g]) ∂P :=
  ProbabilityTheory.covariance_eq_integral_sub_const_mul_sub_integral hf hg hfg P[f]

/-- Lemma `lem:korkine` (Korkine's symmetrization identity under $f, g, fg \in L^1(P)$). -/
theorem korkine_iterated_integral [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hfg : Integrable (f * g) P) :
    cov[f, g; P] = (1 / 2 : ℝ) * ∫ x, (∫ y, (f x - f y) * (g x - g y) ∂P) ∂P :=
  ProbabilityTheory.covariance_eq_half_iterated_integral_of_integrable_mul hf hg hfg

/-- Lemma `lem:korkine` (conjugate exponents $1/p + 1/q = 1$, $p, q > 1$). -/
theorem korkine_iterated_integral_of_memLp_conjExponent [IsProbabilityMeasure P]
    {p q : ℝ} (hpq : p.HolderConjugate q) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal q) P) :
    cov[f, g; P] = (1 / 2 : ℝ) * ∫ x, (∫ y, (f x - f y) * (g x - g y) ∂P) ∂P :=
  ProbabilityTheory.covariance_eq_half_iterated_integral_of_memLp_conjExponent hpq hf hg

/-- Lemma `lem:product-holder` (H\"older's inequality on $\Omega \times \Omega$). -/
theorem product_holder_bound {p q : ℝ} (hpq : p.HolderConjugate q) {F G : Ω × Ω → ℝ}
    (hF : MemLp F (ENNReal.ofReal p) (P.prod P)) (hG : MemLp G (ENNReal.ofReal q) (P.prod P)) :
    ∫ z, |F z * G z| ∂(P.prod P) ≤
      (∫ z, |F z| ^ p ∂(P.prod P)) ^ (1 / p) * (∫ z, |G z| ^ q ∂(P.prod P)) ^ (1 / q) :=
  ProbabilityTheory.integral_abs_mul_prod_le_of_memLp_conjExponent hpq hF hG

/-- Lemma `lem:product-holder` (iterated $L^p$--$L^q$ covariance bound). -/
theorem korkine_holder_bound [IsProbabilityMeasure P] {p q : ℝ} (hpq : p.HolderConjugate q)
    {f g : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal q) P) :
    |cov[f, g; P]| ≤
      (1 / 2 : ℝ) *
        (∫ x, (∫ y, |f x - f y| ^ p ∂P) ∂P) ^ (1 / p) *
        (∫ x, (∫ y, |g x - g y| ^ q ∂P) ∂P) ^ (1 / q) :=
  ProbabilityTheory.abs_covariance_le_half_iterated_rpow_of_memLp_conjExponent hpq hf hg

/-- Lemma `lem:cauchy-covariance` (Cauchy--Schwarz inequality for covariance). -/
theorem cauchy_schwarz_covariance [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |cov[f, g; P]| ≤ √Var[f; P] * √Var[g; P] :=
  ProbabilityTheory.abs_covariance_le_sqrt_variance_mul hf hg

/-- Lemma `lem:variance-bound` (Bhatia--Davis and Popoviciu variance bounds). -/
theorem bhatia_davis_popoviciu_variance_bound [IsProbabilityMeasure P] {m M : ℝ} {f : Ω → ℝ}
    (hf : AEMeasurable f P) (hbdd : ∀ᵐ ω ∂P, f ω ∈ Icc m M) :
    Var[f; P] ≤ (M - P[f]) * (P[f] - m) ∧ (M - P[f]) * (P[f] - m) ≤ (M - m) ^ 2 / 4 :=
  ProbabilityTheory.variance_le_sub_mul_sub_and_quarter_sq hf hbdd

/-- Theorem `thm:measure-sensitive-gruss` (variance, MAD, and covariance bounds). -/
theorem measure_sensitive_gruss_bounds [IsProbabilityMeasure P] {m M n N : ℝ} {f g : Ω → ℝ}
    (hf : AEMeasurable f P) (hfbdd : ∀ᵐ ω ∂P, f ω ∈ Icc m M)
    (hg : AEMeasurable g P) (hgbdd : ∀ᵐ ω ∂P, g ω ∈ Icc n N) :
    0 ≤ ProbabilityTheory.grussKappa P ∧
      ProbabilityTheory.grussKappa P ≤ 1 / 4 ∧
      Var[f; P] ≤ ProbabilityTheory.grussKappa P * (M - m) ^ 2 ∧
      (∫ ω, |f ω - P[f]| ∂P) ≤ 2 * ProbabilityTheory.grussKappa P * (M - m) ∧
      |cov[f, g; P]| ≤ ProbabilityTheory.grussKappa P * (M - m) * (N - n) ∧
      ProbabilityTheory.grussKappa P * (M - m) * (N - n) ≤ (1 / 4 : ℝ) * (M - m) * (N - n) := by
  obtain ⟨_, hfm, hfM⟩ := hfbdd.exists
  obtain ⟨_, hgn, hgN⟩ := hgbdd.exists
  exact ⟨ProbabilityTheory.grussKappa_nonneg P, ProbabilityTheory.grussKappa_le_quarter P,
    ProbabilityTheory.variance_le_grussKappa_mul_sq hf hfbdd,
    ProbabilityTheory.integral_abs_sub_integral_le_two_mul_grussKappa_mul hf hfbdd,
    ProbabilityTheory.abs_covariance_le_grussKappa_mul hf hfbdd hg hgbdd,
    ProbabilityTheory.grussKappa_mul_le_quarter_mul P
      (sub_nonneg.mpr (hfm.trans hfM)) (sub_nonneg.mpr (hgn.trans hgN))⟩

/-- Theorem `thm:measure-sensitive-gruss` (fixed-space variance optimality of $\kappa(P)$). -/
theorem measure_sensitive_variance_optimal [IsProbabilityMeasure P] :
    IsLeast {C : ℝ | ∀ (m M : ℝ) (f : Ω → ℝ),
      AEMeasurable f P → (∀ᵐ ω ∂P, f ω ∈ Icc m M) → Var[f; P] ≤ C * (M - m) ^ 2}
      (ProbabilityTheory.grussKappa P) :=
  ProbabilityTheory.isLeast_variance_grussKappa

/-- Theorem `thm:measure-sensitive-gruss` (fixed-space MAD optimality of $2\kappa(P)$). -/
theorem measure_sensitive_mad_optimal [IsProbabilityMeasure P] :
    IsLeast {C : ℝ | ∀ (m M : ℝ) (f : Ω → ℝ), AEMeasurable f P →
      (∀ᵐ ω ∂P, f ω ∈ Icc m M) → (∫ ω, |f ω - P[f]| ∂P) ≤ C * (M - m)}
      (2 * ProbabilityTheory.grussKappa P) :=
  ProbabilityTheory.isLeast_mad_two_mul_grussKappa

/-- Theorem `thm:measure-sensitive-gruss` (fixed-space covariance optimality of $\kappa(P)$). -/
theorem measure_sensitive_covariance_optimal [IsProbabilityMeasure P] :
    IsLeast {C : ℝ | ∀ (m M n N : ℝ) (f g : Ω → ℝ), AEMeasurable f P →
      (∀ᵐ ω ∂P, f ω ∈ Icc m M) → AEMeasurable g P → (∀ᵐ ω ∂P, g ω ∈ Icc n N) →
      |cov[f, g; P]| ≤ C * (M - m) * (N - n)} (ProbabilityTheory.grussKappa P) :=
  ProbabilityTheory.isLeast_covariance_grussKappa

/-- Theorem `thm:general-gruss` (universal Gr\"uss covariance inequality). -/
theorem general_gruss_inequality [IsProbabilityMeasure P] {m M n N : ℝ} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hfbdd : ∀ᵐ ω ∂P, f ω ∈ Icc m M) (hgbdd : ∀ᵐ ω ∂P, g ω ∈ Icc n N) :
    |cov[f, g; P]| ≤ (1 / 4 : ℝ) * (M - m) * (N - n) :=
  ProbabilityTheory.abs_covariance_le_quarter_mul_of_memLp_two hf hg hfbdd hgbdd

/-- Theorem `thm:general-pre-gruss` ($L^\infty$--$L^1$ pre-Gr\"uss bound). -/
theorem general_pre_gruss_L1 [IsProbabilityMeasure P] {m M : ℝ} {f g : Ω → ℝ}
    (hf : AEMeasurable f P) (hfbdd : ∀ᵐ ω ∂P, f ω ∈ Icc m M) (hg : Integrable g P) :
    |cov[f, g; P]| ≤ (M - m) / 2 * ∫ ω, |g ω - P[g]| ∂P :=
  ProbabilityTheory.abs_covariance_le_half_mul_integral_abs_sub hf hfbdd hg

/-- Theorem `thm:general-pre-gruss` ($L^\infty$--$L^2$ pre-Gr\"uss bound). -/
theorem general_pre_gruss_L2 [IsProbabilityMeasure P] {m M : ℝ} {f g : Ω → ℝ}
    (hf : AEMeasurable f P) (hfbdd : ∀ᵐ ω ∂P, f ω ∈ Icc m M) (hg : MemLp g 2 P) :
    |cov[f, g; P]| ≤ (M - m) / 2 * √Var[g; P] :=
  ProbabilityTheory.abs_covariance_le_half_mul_sqrt_variance hf hfbdd hg

end ProbabilityPreliminaries

/-! ### Section 3: The grid constant $\kappa_\beta$ and strict separation witness -/

namespace BetaGrid

variable (G : BetaGrid)

/-- The grid constant $\kappa_\beta := \kappa(P_\beta)$ associated with a $\beta$-grid. -/
noncomputable def betaKappa : ℝ :=
  ProbabilityTheory.grussKappa G.betaProbMeasure

theorem betaKappa_def : G.betaKappa = ProbabilityTheory.grussKappa G.betaProbMeasure := rfl

private lemma betaProbMeasure_apply_eq (s : Set ℝ) :
    G.betaProbMeasure s = (ENNReal.ofReal (G.b - G.a))⁻¹ * G.betaMeasure s := rfl

private lemma jackson_a (q a b : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hab : a < b) (ha0 : a ≤ 0) (hb0 : 0 ≤ b) :
    (BetaGrid.jackson q a b hq0 hq1 hab ha0 hb0).a = a := rfl

private lemma jackson_b (q a b : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hab : a < b) (ha0 : a ≤ 0) (hb0 : 0 ≤ b) :
    (BetaGrid.jackson q a b hq0 hq1 hab ha0 hb0).b = b := rfl

private lemma jackson_s₀ (q a b : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hab : a < b) (ha0 : a ≤ 0) (hb0 : 0 ≤ b) :
    (BetaGrid.jackson q a b hq0 hq1 hab ha0 hb0).s₀ = 0 := rfl

theorem betaIntegral_const_mul (c : ℝ) (f : ℝ → ℝ) :
    G.betaIntegral (fun x ↦ c * f x) = c * G.betaIntegral f :=
  integral_const_mul c f

/-- Normalization relation $P_\beta(A) = \mu_\beta(A) / (b - a)$ for real-valued measures. -/
theorem betaProbMeasure_real_eq (s : Set ℝ) :
    G.betaProbMeasure.real s = G.betaMeasure.real s / (G.b - G.a) := by
  have hpos : 0 < G.b - G.a := sub_pos.mpr G.a_lt_b
  rw [Measure.real, Measure.real, G.betaProbMeasure_apply_eq,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le, div_eq_inv_mul]

/-- Subset supremum formula $\kappa_\beta = \sup_{A \subseteq [a, b]_\beta}
\frac{\mu_\beta(A)}{b - a}\bigl(1 - \frac{\mu_\beta(A)}{b - a}\bigr)$. -/
theorem betaKappa_eq_sSup_gridSet :
    G.betaKappa =
      sSup ((fun A : Set ℝ ↦
        (G.betaMeasure.real A / (G.b - G.a)) * (1 - G.betaMeasure.real A / (G.b - G.a))) ''
        {A | A ⊆ G.gridSet}) := by
  rw [betaKappa_def, ProbabilityTheory.grussKappa_def]
  congr 1
  ext y
  simp only [mem_image, mem_ofPred_eq, G.betaProbMeasure_real_eq]
  constructor
  · rintro ⟨A, _, rfl⟩
    refine ⟨A ∩ G.gridSet, inter_subset_right, ?_⟩
    have hdiff : G.betaMeasure (A \ G.gridSet) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) G.betaMeasure_compl_gridSet
    have hsplit : G.betaMeasure A = G.betaMeasure (A ∩ G.gridSet) := by
      have h := measure_inter_add_sdiff A G.measurableSet_gridSet (μ := G.betaMeasure)
      rw [hdiff, add_zero] at h
      exact h.symm
    simp only [Measure.real, hsplit]
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, G.measurableSet_of_subset_gridSet hA, rfl⟩

@[simp]
theorem betaKappa_nonneg : 0 ≤ G.betaKappa :=
  ProbabilityTheory.grussKappa_nonneg G.betaProbMeasure

theorem betaKappa_le_quarter : G.betaKappa ≤ 1 / 4 :=
  ProbabilityTheory.grussKappa_le_quarter G.betaProbMeasure

/-- Almost-everywhere membership in $[a, b]_\beta$ under $P_\beta$. -/
theorem ae_mem_gridSet_betaProbMeasure : ∀ᵐ x ∂G.betaProbMeasure, x ∈ G.gridSet := by
  rw [ae_iff]
  change G.betaProbMeasure G.gridSetᶜ = 0
  rw [G.betaProbMeasure_apply_eq, G.betaMeasure_compl_gridSet, mul_zero]

/-- Pointwise bounds on $[a, b]_\beta$ imply $P_\beta$-almost-everywhere bounds. -/
theorem ae_Icc_of_forall_gridSet {m M : ℝ} {f : ℝ → ℝ} (hf : ∀ x ∈ G.gridSet, f x ∈ Icc m M) :
    ∀ᵐ x ∂G.betaProbMeasure, f x ∈ Icc m M :=
  G.ae_mem_gridSet_betaProbMeasure.mono hf

private lemma betaProbMeasure_real_singleton_rightNode (hsb : G.s₀ < G.b) (k : ℕ) :
    G.betaProbMeasure.real {G.rightNode k} = G.rightWeight k / (G.b - G.a) := by
  rw [G.betaProbMeasure_real_eq, Measure.real, betaMeasure_apply]
  have hr : ∀ n : ℕ, ENNReal.ofReal (G.rightWeight n) *
      Measure.dirac (G.rightNode n) {G.rightNode k} =
      if n = k then ENNReal.ofReal (G.rightWeight k) else 0 := fun n ↦ by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hnk : n = k
    · subst hnk; simp
    · simp [hnk, (G.strictAnti_rightNode_of_lt hsb).injective.ne (Ne.symm hnk)]
  have hl : ∀ n : ℕ, ENNReal.ofReal (G.leftWeight n) *
      Measure.dirac (G.leftNode n) {G.rightNode k} = 0 := fun n ↦ by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hne : G.rightNode k ≠ G.leftNode n := by
      linarith [G.s₀_lt_rightNode_of_lt hsb k, G.leftNode_le_s₀ n]
    simp [hne]
  rw [tsum_congr hr, tsum_congr hl, tsum_ite_eq, tsum_zero, add_zero,
    ENNReal.toReal_ofReal (G.rightWeight_nonneg k)]

private lemma betaProbMeasure_real_singleton_leftNode (has : G.a < G.s₀) (k : ℕ) :
    G.betaProbMeasure.real {G.leftNode k} = G.leftWeight k / (G.b - G.a) := by
  rw [G.betaProbMeasure_real_eq, Measure.real, betaMeasure_apply]
  have hr : ∀ n : ℕ, ENNReal.ofReal (G.rightWeight n) *
      Measure.dirac (G.rightNode n) {G.leftNode k} = 0 := fun n ↦ by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hne : G.leftNode k ≠ G.rightNode n := by
      linarith [G.leftNode_lt_s₀_of_lt has k, G.s₀_le_rightNode n]
    simp [hne]
  have hl : ∀ n : ℕ, ENNReal.ofReal (G.leftWeight n) *
      Measure.dirac (G.leftNode n) {G.leftNode k} =
      if n = k then ENNReal.ofReal (G.leftWeight k) else 0 := fun n ↦ by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hnk : n = k
    · subst hnk; simp
    · simp [hnk, (G.strictMono_leftNode_of_lt has).injective.ne (Ne.symm hnk)]
  rw [tsum_congr hr, tsum_congr hl, tsum_zero, zero_add, tsum_ite_eq,
    ENNReal.toReal_ofReal (G.leftWeight_nonneg k)]

/-- Interior Jackson grid $\beta(t) = t/3$ on $[-1/6, 1]$ used in Section 3 to separate
$\kappa_\beta$ from $1/4$. -/
noncomputable def jacksonThirdNegSixthOne : BetaGrid :=
  BetaGrid.jackson (1 / 3) (-1 / 6) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Right-orbit atom probabilities $P_\beta(\{3^{-k}\}) = \frac{4}{7} 3^{-k}$ for
$\beta(t) = t/3$ on $[-1/6, 1]$. -/
theorem jacksonThirdNegSixthOne_betaProbMeasure_rightSingleton (k : ℕ) :
    jacksonThirdNegSixthOne.betaProbMeasure.real {(1 / 3 : ℝ) ^ k} =
      (4 / 7 : ℝ) * (1 / 3 : ℝ) ^ k := by
  have hsb : jacksonThirdNegSixthOne.s₀ < jacksonThirdNegSixthOne.b := by
    rw [jacksonThirdNegSixthOne, jackson_s₀, jackson_b]; norm_num
  have hset : ({(1 / 3 : ℝ) ^ k} : Set ℝ) = {jacksonThirdNegSixthOne.rightNode k} := by
    simp [jacksonThirdNegSixthOne]
  rw [hset, jacksonThirdNegSixthOne.betaProbMeasure_real_singleton_rightNode hsb,
    jacksonThirdNegSixthOne, jackson_rightWeight, jackson_b, jackson_a]
  ring

/-- Left-orbit atom probabilities $P_\beta(\{-\frac{1}{6} 3^{-k}\}) = \frac{2}{21} 3^{-k}$ for
$\beta(t) = t/3$ on $[-1/6, 1]$. -/
theorem jacksonThirdNegSixthOne_betaProbMeasure_leftSingleton (k : ℕ) :
    jacksonThirdNegSixthOne.betaProbMeasure.real {(-1 / 6 : ℝ) * (1 / 3 : ℝ) ^ k} =
      (2 / 21 : ℝ) * (1 / 3 : ℝ) ^ k := by
  have hnode : jacksonThirdNegSixthOne.leftNode k = (-1 / 6 : ℝ) * (1 / 3 : ℝ) ^ k := by
    simp [jacksonThirdNegSixthOne]
  have has : jacksonThirdNegSixthOne.a < jacksonThirdNegSixthOne.s₀ := by
    rw [jacksonThirdNegSixthOne, jackson_a, jackson_s₀]; norm_num
  rw [← hnode, jacksonThirdNegSixthOne.betaProbMeasure_real_singleton_leftNode has,
    jacksonThirdNegSixthOne, jackson_leftWeight, jackson_b, jackson_a]
  ring

/-- Exact grid constant $\kappa_\beta = 12/49$ for the interior Jackson grid
$\beta(t) = t/3$ on $[-1/6, 1]$. -/
theorem jacksonThirdNegSixthOne_betaKappa : jacksonThirdNegSixthOne.betaKappa = 12 / 49 := by
  have h1 : jacksonThirdNegSixthOne.betaProbMeasure.real ({1} : Set ℝ) = 4 / 7 := by
    simpa using jacksonThirdNegSixthOne_betaProbMeasure_rightSingleton 0
  refine le_antisymm ?_ ?_
  · rw [betaKappa_def, ProbabilityTheory.grussKappa_le_iff]
    intro A _
    by_cases hmem : (1 : ℝ) ∈ A
    · have hge : 4 / 7 ≤ jacksonThirdNegSixthOne.betaProbMeasure.real A := by
        rw [← h1]; exact measureReal_mono (singleton_subset_iff.mpr hmem)
      have hle : jacksonThirdNegSixthOne.betaProbMeasure.real A ≤ 1 := measureReal_le_one
      nlinarith
    · have hsum : jacksonThirdNegSixthOne.betaProbMeasure.real ({1} : Set ℝ) +
          jacksonThirdNegSixthOne.betaProbMeasure.real ({1} : Set ℝ)ᶜ = 1 := by
        have h := congrArg ENNReal.toReal
          (measure_add_measure_compl (measurableSet_singleton (1 : ℝ))
            (μ := jacksonThirdNegSixthOne.betaProbMeasure))
        simpa [Measure.real, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] using h
      have hcompl : jacksonThirdNegSixthOne.betaProbMeasure.real ({1} : Set ℝ)ᶜ = 3 / 7 := by
        linarith
      have hge : 0 ≤ jacksonThirdNegSixthOne.betaProbMeasure.real A := measureReal_nonneg
      have hle : jacksonThirdNegSixthOne.betaProbMeasure.real A ≤ 3 / 7 := by
        rw [← hcompl]; exact measureReal_mono (subset_compl_singleton_iff.mpr hmem)
      nlinarith
  · have hle := ProbabilityTheory.le_grussKappa_of_measurableSet
      (P := jacksonThirdNegSixthOne.betaProbMeasure) (measurableSet_singleton (1 : ℝ))
    rw [betaKappa_def]
    rw [h1] at hle
    linarith

/-- Strict separation $\kappa_\beta < 1/4$ on the interior Jackson grid $\beta(t) = t/3$ on
$[-1/6, 1]$. -/
theorem jacksonThirdNegSixthOne_betaKappa_lt_quarter :
    jacksonThirdNegSixthOne.betaKappa < 1 / 4 := by
  rw [jacksonThirdNegSixthOne_betaKappa]
  norm_num

/-! ### Section 4: Recovery of the $\beta$-Gr\"uss-type inequalities -/

/-- Standard symmetric Jackson grid $\beta(t) = t/2$ on $[-1, 1]$. -/
noncomputable def jacksonHalfUnit : BetaGrid :=
  BetaGrid.jackson (1 / 2) (-1) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Remark `rem:L1-domain` witness function $h(2^{-k}) = 2^{k/2} / \sqrt{k + 1}$ for
$k \in \mathbb{N}$ and $h(x) = 0$ elsewhere. -/
noncomputable def l1NotL2Witness (x : ℝ) : ℝ :=
  @dite ℝ (∃ k : ℕ, x = (2⁻¹ : ℝ) ^ k) (Classical.propDecidable _)
    (fun hk ↦ (2 : ℝ) ^ ((hk.choose : ℝ) / 2) / Real.sqrt ((hk.choose : ℝ) + 1))
    (fun _ ↦ 0)

theorem l1NotL2Witness_rightNode (k : ℕ) :
    l1NotL2Witness ((2⁻¹ : ℝ) ^ k) =
      (2 : ℝ) ^ ((k : ℝ) / 2) / Real.sqrt ((k : ℝ) + 1) := by
  rw [l1NotL2Witness]
  split_ifs with hk
  · have hinj : Function.Injective (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) :=
      pow_right_injective₀ (by norm_num) (by norm_num)
    rw [hinj hk.choose_spec.symm]
  · exact absurd ⟨k, rfl⟩ hk

theorem l1NotL2Witness_of_neg {x : ℝ} (hx : x < 0) : l1NotL2Witness x = 0 := by
  rw [l1NotL2Witness]
  split_ifs with hk
  · rcases hk with ⟨k, rfl⟩
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k]
  · rfl

private lemma jacksonHalfUnit_rightNode (k : ℕ) : jacksonHalfUnit.rightNode k = (2⁻¹ : ℝ) ^ k := by
  simp [jacksonHalfUnit, one_div]

private lemma jacksonHalfUnit_rightWeight (k : ℕ) :
    jacksonHalfUnit.rightWeight k = (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k := by
  simp only [jacksonHalfUnit, jackson_rightWeight, one_div]; ring

/-- Remark `rem:L1-domain` (first part): $h \in L^1(P_\beta)$ for $\beta(t) = t/2$ on $[-1, 1]$. -/
theorem integrable_l1NotL2Witness :
    Integrable l1NotL2Witness jacksonHalfUnit.betaProbMeasure := by
  rw [jacksonHalfUnit.integrable_betaProbMeasure_iff, jacksonHalfUnit.integrable_betaMeasure_iff]
  refine ⟨?_, ?_⟩
  · have hterm : ∀ k : ℕ,
        jacksonHalfUnit.rightWeight k * |l1NotL2Witness (jacksonHalfUnit.rightNode k)| ≤
          (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
      intro k
      rw [jacksonHalfUnit_rightNode, jacksonHalfUnit_rightWeight, l1NotL2Witness_rightNode]
      have hpos_num : 0 ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
      have hsq_ge : 1 ≤ Real.sqrt ((k : ℝ) + 1) :=
        Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [abs_of_nonneg (div_nonneg hpos_num (by linarith))]
      have hdiv : (2 : ℝ) ^ ((k : ℝ) / 2) / Real.sqrt ((k : ℝ) + 1) ≤
          (2 : ℝ) ^ ((k : ℝ) / 2) := div_le_self hpos_num hsq_ge
      calc (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k *
              ((2 : ℝ) ^ ((k : ℝ) / 2) / Real.sqrt ((k : ℝ) + 1))
          ≤ (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k * (2 : ℝ) ^ ((k : ℝ) / 2) := by gcongr
        _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
            rw [← Real.rpow_natCast (2⁻¹ : ℝ) k, show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) k,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc,
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 2; ring
    have hr_lt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    exact Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (jacksonHalfUnit.rightWeight_nonneg k) (abs_nonneg _)) hterm
      ((summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hr_lt).mul_left _)
  · have hzero : (fun k : ℕ ↦
        jacksonHalfUnit.leftWeight k * |l1NotL2Witness (jacksonHalfUnit.leftNode k)|) = 0 := by
      ext k
      have hneg : jacksonHalfUnit.leftNode k < 0 := by
        simp only [jacksonHalfUnit, jackson_leftNode]
        linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
      simp [l1NotL2Witness_of_neg hneg]
    rw [hzero]; exact summable_zero

/-- Remark `rem:L1-domain` (second part): $h \notin L^2(P_\beta)$ for $\beta(t) = t/2$ on
$[-1, 1]$, showing that $T_\beta(h, h)$ is not finite under $h \in L^1(P_\beta)$ alone. -/
theorem not_memLp_two_l1NotL2Witness :
    ¬ MemLp l1NotL2Witness 2 jacksonHalfUnit.betaProbMeasure := by
  intro hmem
  have hsq : Integrable (fun x ↦ l1NotL2Witness x ^ 2) jacksonHalfUnit.betaMeasure :=
    jacksonHalfUnit.integrable_betaProbMeasure_iff.mp hmem.integrable_sq
  have hsum := (jacksonHalfUnit.integrable_betaMeasure_iff.mp hsq).1
  have heq : (fun k : ℕ ↦
      jacksonHalfUnit.rightWeight k * |l1NotL2Witness (jacksonHalfUnit.rightNode k) ^ 2|) =
      fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1)) := by
    ext k
    rw [jacksonHalfUnit_rightNode, jacksonHalfUnit_rightWeight, l1NotL2Witness_rightNode,
      abs_of_nonneg (sq_nonneg _), div_pow,
      Real.sq_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k]),
      ← Real.rpow_two ((2 : ℝ) ^ ((k : ℝ) / 2)),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((k : ℝ) / 2) * 2 = (k : ℝ) by ring, Real.rpow_natCast]
    have hinv : (2⁻¹ : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    calc (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k * ((2 : ℝ) ^ k / ((k : ℝ) + 1))
        = (1 / 2 : ℝ) * ((2⁻¹ : ℝ) ^ k * (2 : ℝ) ^ k) * (1 / ((k : ℝ) + 1)) := by ring
      _ = (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1)) := by rw [hinv, mul_one]
  rw [heq] at hsum
  have hharm : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
    simpa [one_div] using hsum.mul_left (2 : ℝ)
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by
    simpa [Nat.cast_add, Nat.cast_one] using hharm))

/-- Corollary `cor:beta-variance-identity` (uncentred form):
$T_\beta(f, f) = \frac{1}{b - a}\int_a^b f^2(x)\,d_\beta x -
\bigl(\frac{1}{b - a}\int_a^b f(x)\,d_\beta x\bigr)^2$. -/
theorem beta_variance_identity (f : ℝ → ℝ) :
    G.betaChebyshev f f =
      (1 / (G.b - G.a)) * G.betaIntegral (fun x ↦ f x ^ 2) -
        ((1 / (G.b - G.a)) * G.betaIntegral f) ^ 2 := by
  have hsq : (fun x ↦ f x ^ 2) = f * f := by ext x; simp [sq]
  rw [betaChebyshev_def, hsq, sq]

/-- Corollary `cor:beta-variance-identity` (centred form): for $f \in L^2(P_\beta)$,
$T_\beta(f, f) = \frac{1}{b - a}\int_a^b
\bigl(f(x) - \frac{1}{b - a}\int_a^b f(t)\,d_\beta t\bigr)^2\,d_\beta x$. -/
theorem beta_variance_centered_integral {f : ℝ → ℝ} (hf : MemLp f 2 G.betaProbMeasure) :
    G.betaChebyshev f f =
      (1 / (G.b - G.a)) *
        G.betaIntegral (fun x ↦ (f x - (1 / (G.b - G.a)) * G.betaIntegral f) ^ 2) := by
  rw [G.betaChebyshev_self_eq_variance hf,
    ProbabilityTheory.variance_eq_integral hf.aemeasurable,
    G.integral_betaProbMeasure_eq, G.integral_betaProbMeasure_eq]

/-- Corollary `cor:beta-variance-identity` (positivity): $T_\beta(f, f) \ge 0$ for
$f \in L^2(P_\beta)$. -/
theorem beta_variance_nonneg {f : ℝ → ℝ} (hf : MemLp f 2 G.betaProbMeasure) :
    0 ≤ G.betaChebyshev f f := by
  rw [G.betaChebyshev_self_eq_variance hf]
  exact ProbabilityTheory.variance_nonneg f G.betaProbMeasure

/-- Corollary `cor:beta-korkine-holder` (Korkine identity): for $f, g \in L^1(P_\beta)$ with
$fg \in L^1(P_\beta)$,
$T_\beta(f, g) = \frac{1}{2(b - a)^2}
\int_a^b\int_a^b (f(x) - f(y))(g(x) - g(y))\,d_\beta x\,d_\beta y$. -/
theorem beta_korkine_identity {f g : ℝ → ℝ}
    (hf : Integrable f G.betaProbMeasure) (hg : Integrable g G.betaProbMeasure)
    (hfg : Integrable (f * g) G.betaProbMeasure) :
    G.betaChebyshev f g =
      (1 / (2 * (G.b - G.a) ^ 2)) *
        G.betaIntegral (fun x ↦ G.betaIntegral (fun y ↦ (f x - f y) * (g x - g y))) := by
  have hne : G.b - G.a ≠ 0 := sub_ne_zero.mpr G.a_lt_b.ne'
  rw [G.betaChebyshev_eq_covariance hf hg hfg,
    ProbabilityTheory.covariance_eq_half_iterated_integral_of_integrable_mul hf hg hfg]
  simp_rw [G.integral_betaProbMeasure_eq]
  rw [G.betaIntegral_const_mul]
  field_simp [hne]

/-- Corollary `cor:beta-korkine-holder` ($L^p$--$L^q$ H\"older estimate): for conjugate exponents
$p, q > 1$ with $1/p + 1/q = 1$ and $f \in L^p(P_\beta)$, $g \in L^q(P_\beta)$,
$|T_\beta(f, g)| \le \frac{1}{2}
\bigl(\frac{1}{(b - a)^2}\int_a^b\int_a^b |f(x) - f(y)|^p\,d_\beta x\,d_\beta y\bigr)^{1/p}
\bigl(\frac{1}{(b - a)^2}\int_a^b\int_a^b |g(x) - g(y)|^q\,d_\beta x\,d_\beta y\bigr)^{1/q}$. -/
theorem beta_korkine_holder_bound {p q : ℝ} (hpq : p.HolderConjugate q) {f g : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) G.betaProbMeasure)
    (hg : MemLp g (ENNReal.ofReal q) G.betaProbMeasure) :
    |G.betaChebyshev f g| ≤
      (1 / 2 : ℝ) *
        ((1 / (G.b - G.a) ^ 2) *
          G.betaIntegral (fun x ↦ G.betaIntegral (fun y ↦ |f x - f y| ^ p))) ^ (1 / p) *
        ((1 / (G.b - G.a) ^ 2) *
          G.betaIntegral (fun x ↦ G.betaIntegral (fun y ↦ |g x - g y| ^ q))) ^ (1 / q) := by
  have hne : G.b - G.a ≠ 0 := sub_ne_zero.mpr G.a_lt_b.ne'
  have hp1 : 1 ≤ p := (Real.holderConjugate_iff.mp hpq).1.le
  have hq1 : 1 ≤ q := (Real.holderConjugate_iff.mp hpq.symm).1.le
  have hconj : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    ⟨by simpa using hpq.inv_add_inv_ennreal⟩
  rw [G.betaChebyshev_eq_covariance
    (hf.integrable (ENNReal.one_le_ofReal.mpr hp1))
    (hg.integrable (ENNReal.one_le_ofReal.mpr hq1))
    (hf.integrable_mul hg)]
  have hbound := ProbabilityTheory.abs_covariance_le_half_iterated_rpow_of_memLp_conjExponent
    hpq hf hg
  have hrewrite : ∀ (u : ℝ → ℝ) (r : ℝ),
      (∫ x, (∫ y, |u x - u y| ^ r ∂G.betaProbMeasure) ∂G.betaProbMeasure) =
        (1 / (G.b - G.a) ^ 2) *
          G.betaIntegral (fun x ↦ G.betaIntegral (fun y ↦ |u x - u y| ^ r)) := by
    intro u r
    simp_rw [G.integral_betaProbMeasure_eq]
    rw [G.betaIntegral_const_mul]
    field_simp [hne]
  rwa [hrewrite f p, hrewrite g q] at hbound

/-- Corollary `cor:beta-gruss` (the $\beta$-Gr\"uss inequality): for $f, g \in L^2(P_\beta)$ with
$m \le f \le M$ and $n \le g \le N$ $P_\beta$-almost everywhere,
$|T_\beta(f, g)| \le \kappa_\beta(M - m)(N - n) \le \frac{1}{4}(M - m)(N - n)$. -/
theorem beta_gruss_inequality {m M n N : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 G.betaProbMeasure) (hg : MemLp g 2 G.betaProbMeasure)
    (hfbdd : ∀ᵐ x ∂G.betaProbMeasure, f x ∈ Icc m M)
    (hgbdd : ∀ᵐ x ∂G.betaProbMeasure, g x ∈ Icc n N) :
    |G.betaChebyshev f g| ≤ G.betaKappa * (M - m) * (N - n) ∧
      G.betaKappa * (M - m) * (N - n) ≤ (1 / 4 : ℝ) * (M - m) * (N - n) := by
  obtain ⟨_, hfm, hfM⟩ := hfbdd.exists
  obtain ⟨_, hgn, hgN⟩ := hgbdd.exists
  have hfg : Integrable (f * g) G.betaProbMeasure := hf.integrable_mul hg
  rw [G.betaChebyshev_eq_covariance (hf.integrable one_le_two) (hg.integrable one_le_two) hfg,
    betaKappa_def]
  exact ⟨ProbabilityTheory.abs_covariance_le_grussKappa_mul
      hf.aemeasurable hfbdd hg.aemeasurable hgbdd,
    ProbabilityTheory.grussKappa_mul_le_quarter_mul G.betaProbMeasure
      (sub_nonneg.mpr (hfm.trans hfM)) (sub_nonneg.mpr (hgn.trans hgN))⟩

/-- Corollary `cor:CHM-415` ($P_\beta$-almost-everywhere form): when $m \le f \le M$ and
$0 \le g \le U$ $P_\beta$-almost everywhere,
$\bigl|\int_a^b f(x)g(x)\,d_\beta x -
\frac{1}{b-a}\int_a^b f(x)\,d_\beta x \int_a^b g(x)\,d_\beta x\bigr|
\le \kappa_\beta(M - m)U(b - a) \le \frac{1}{4}(M - m)U(b - a)$. -/
theorem beta_gruss_nonneg_factor_ae {m M U : ℝ} {f g : ℝ → ℝ}
    (hfbdd : ∀ᵐ x ∂G.betaProbMeasure, f x ∈ Icc m M)
    (hgbdd : ∀ᵐ x ∂G.betaProbMeasure, g x ∈ Icc 0 U) :
    |G.betaIntegral (f * g) -
        (1 / (G.b - G.a)) * G.betaIntegral f * G.betaIntegral g| ≤
        G.betaKappa * (M - m) * U * (G.b - G.a) ∧
      G.betaKappa * (M - m) * U * (G.b - G.a) ≤
        (1 / 4 : ℝ) * (M - m) * U * (G.b - G.a) := by
  have hpos : 0 < G.b - G.a := sub_pos.mpr G.a_lt_b
  have hf2 : MemLp f 2 G.betaProbMeasure :=
    memLp_of_bounded hfbdd (G.aestronglyMeasurable_betaProbMeasure f) 2
  have hg2 : MemLp g 2 G.betaProbMeasure :=
    memLp_of_bounded hgbdd (G.aestronglyMeasurable_betaProbMeasure g) 2
  obtain ⟨h1, h2⟩ := G.beta_gruss_inequality hf2 hg2 hfbdd hgbdd
  rw [sub_zero] at h1 h2
  have hscale :
      |G.betaIntegral (f * g) -
          (1 / (G.b - G.a)) * G.betaIntegral f * G.betaIntegral g| =
        |G.betaChebyshev f g| * (G.b - G.a) := by
    have hid : G.betaIntegral (f * g) -
        (1 / (G.b - G.a)) * G.betaIntegral f * G.betaIntegral g =
        G.betaChebyshev f g * (G.b - G.a) := by
      rw [betaChebyshev_def]
      field_simp [hpos.ne']
    rw [hid, abs_mul, abs_of_pos hpos]
  rw [hscale]
  exact ⟨mul_le_mul_of_nonneg_right h1 hpos.le, mul_le_mul_of_nonneg_right h2 hpos.le⟩

/-- Corollary `cor:CHM-415` (grid-pointwise form): when $m \le f(x) \le M$ and $0 \le g(x) \le U$
for every $x \in [a, b]_\beta$,
$\bigl|\int_a^b f(x)g(x)\,d_\beta x -
\frac{1}{b-a}\int_a^b f(x)\,d_\beta x \int_a^b g(x)\,d_\beta x\bigr|
\le \kappa_\beta(M - m)U(b - a) \le \frac{1}{4}(M - m)U(b - a)$. -/
theorem beta_gruss_nonneg_factor {m M U : ℝ} {f g : ℝ → ℝ}
    (hfbdd : ∀ x ∈ G.gridSet, f x ∈ Icc m M)
    (hgbdd : ∀ x ∈ G.gridSet, g x ∈ Icc 0 U) :
    |G.betaIntegral (f * g) -
        (1 / (G.b - G.a)) * G.betaIntegral f * G.betaIntegral g| ≤
        G.betaKappa * (M - m) * U * (G.b - G.a) ∧
      G.betaKappa * (M - m) * U * (G.b - G.a) ≤
        (1 / 4 : ℝ) * (M - m) * U * (G.b - G.a) :=
  G.beta_gruss_nonneg_factor_ae (G.ae_Icc_of_forall_gridSet hfbdd)
    (G.ae_Icc_of_forall_gridSet hgbdd)

private lemma jacksonHalfUnit_ba : jacksonHalfUnit.b - jacksonHalfUnit.a = 2 := by
  rw [jacksonHalfUnit, jackson_b, jackson_a]
  norm_num

private lemma jacksonHalfUnit_pair_prob :
    jacksonHalfUnit.betaProbMeasure.real ({-1, 1} : Set ℝ) = 1 / 2 := by
  have h1 : jacksonHalfUnit.betaProbMeasure.real ({1} : Set ℝ) = 1 / 4 := by
    have hsb : jacksonHalfUnit.s₀ < jacksonHalfUnit.b := by change (0 : ℝ) < 1; norm_num
    change jacksonHalfUnit.betaProbMeasure.real {jacksonHalfUnit.rightNode 0} = 1 / 4
    rw [jacksonHalfUnit.betaProbMeasure_real_singleton_rightNode hsb, jacksonHalfUnit_ba,
      jacksonHalfUnit, jackson_rightWeight]
    norm_num
  have hm1 : jacksonHalfUnit.betaProbMeasure.real ({-1} : Set ℝ) = 1 / 4 := by
    have has : jacksonHalfUnit.a < jacksonHalfUnit.s₀ := by change (-1 : ℝ) < 0; norm_num
    change jacksonHalfUnit.betaProbMeasure.real {jacksonHalfUnit.leftNode 0} = 1 / 4
    rw [jacksonHalfUnit.betaProbMeasure_real_singleton_leftNode has, jacksonHalfUnit_ba,
      jacksonHalfUnit, jackson_leftWeight]
    norm_num
  have hunion : ({-1, 1} : Set ℝ) = ({-1} : Set ℝ) ∪ ({1} : Set ℝ) := by
    ext x; simp [or_comm]
  rw [hunion, measureReal_union (disjoint_singleton.mpr (by norm_num))
    (measurableSet_singleton _), hm1, h1]
  norm_num

/-- On the symmetric Jackson grid $\beta(t) = t/2$ on $[-1, 1]$, $\kappa_\beta = 1/4$. -/
theorem jacksonHalfUnit_betaKappa : jacksonHalfUnit.betaKappa = 1 / 4 := by
  refine le_antisymm jacksonHalfUnit.betaKappa_le_quarter ?_
  have hm : MeasurableSet ({-1, 1} : Set ℝ) := (measurableSet_singleton _).insert _
  have hle := ProbabilityTheory.le_grussKappa_of_measurableSet
    (P := jacksonHalfUnit.betaProbMeasure) hm
  rw [betaKappa_def]
  rw [jacksonHalfUnit_pair_prob] at hle
  linarith

/-- Sharpness witness for Corollary `cor:CHM-415`: on $[-1, 1]$ with $\beta(t) = t/2$ and
$f = g = \mathbf{1}_{\{-1, 1\}}$, equality holds in the universal bound with coefficient $1/4$. -/
theorem beta_gruss_nonneg_factor_sharp_witness :
    let G := jacksonHalfUnit
    let f : ℝ → ℝ := ({-1, 1} : Set ℝ).indicator 1
    (∀ x ∈ G.gridSet, f x ∈ Icc (0 : ℝ) 1) ∧
      |G.betaIntegral (f * f) - (1 / (G.b - G.a)) * G.betaIntegral f * G.betaIntegral f| =
        (1 / 4 : ℝ) * (1 - 0) * 1 * (G.b - G.a) := by
  dsimp only
  set G := jacksonHalfUnit
  set f : ℝ → ℝ := ({-1, 1} : Set ℝ).indicator 1
  have hm : MeasurableSet ({-1, 1} : Set ℝ) := (measurableSet_singleton _).insert _
  have hff : f * f = f := by
    ext x
    by_cases hx : x ∈ ({-1, 1} : Set ℝ) <;> simp [f, hx]
  have hba : G.b - G.a = 2 := jacksonHalfUnit_ba
  have hint : G.betaIntegral f = 1 := by
    have hprob : ∫ x, f x ∂G.betaProbMeasure = (1 / (G.b - G.a)) * G.betaIntegral f :=
      G.integral_betaProbMeasure_eq f
    rw [MeasureTheory.integral_indicator_one hm, jacksonHalfUnit_pair_prob, hba] at hprob
    linarith
  refine ⟨fun x _ ↦ by by_cases hx : x ∈ ({-1, 1} : Set ℝ) <;> simp [f, hx], ?_⟩
  rw [hff, hint, hba]
  norm_num

/-- Family of Jackson grids $\beta(t) = t/2$ on $[-1, b]$ for $b > 0$. -/
noncomputable def jacksonHalfNegOne (b : ℝ) (hb : 0 < b) : BetaGrid :=
  BetaGrid.jackson (1 / 2) (-1) b (by norm_num) (by norm_num) (by linarith)
    (by norm_num) hb.le

/-- Counterexample in Section 4 (`L1156-1207`): for $\beta(t) = t/2$ on $[-1, 2]$ and
$g = \mathbf{1}_{\{1\}} \ge 0$, the upper-limit function $x \mapsto \int_{-1}^x g(t)\,d_\beta t$
takes value $1/2$ at $x = 1$ and $0$ at $x = 3/2$, refuting monotonicity on $[-1, 2]$. -/
theorem betaIntegral_nonmonotone_counterexample :
    let g : ℝ → ℝ := ({1} : Set ℝ).indicator 1
    (∀ t : ℝ, 0 ≤ g t) ∧
      (jacksonHalfNegOne 1 (by norm_num)).betaIntegral g = 1 / 2 ∧
      (jacksonHalfNegOne (3 / 2) (by norm_num)).betaIntegral g = 0 ∧
      (jacksonHalfNegOne (3 / 2) (by norm_num)).betaIntegral g <
        (jacksonHalfNegOne 1 (by norm_num)).betaIntegral g := by
  dsimp only
  set g : ℝ → ℝ := ({1} : Set ℝ).indicator 1
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t ↦ by by_cases ht : t = 1 <;> simp [g, ht]
  have hint_bdd : ∀ (b : ℝ) (hb : 0 < b), Integrable g (jacksonHalfNegOne b hb).betaMeasure := by
    intro b hb
    rw [(jacksonHalfNegOne b hb).integrable_betaMeasure_iff]
    refine ⟨Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg ((jacksonHalfNegOne b hb).rightWeight_nonneg k) (abs_nonneg _))
        (fun k ↦ mul_le_of_le_one_right ((jacksonHalfNegOne b hb).rightWeight_nonneg k)
          (by by_cases h : (jacksonHalfNegOne b hb).rightNode k = 1 <;> simp [g, h]))
        (jacksonHalfNegOne b hb).summable_rightWeight,
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg ((jacksonHalfNegOne b hb).leftWeight_nonneg k) (abs_nonneg _))
        (fun k ↦ mul_le_of_le_one_right ((jacksonHalfNegOne b hb).leftWeight_nonneg k)
          (by by_cases h : (jacksonHalfNegOne b hb).leftNode k = 1 <;> simp [g, h]))
        (jacksonHalfNegOne b hb).summable_leftWeight⟩
  have hl_zero : ∀ (b : ℝ) (hb : 0 < b),
      (∑' k : ℕ, (jacksonHalfNegOne b hb).leftWeight k *
        g ((jacksonHalfNegOne b hb).leftNode k)) = 0 := by
    intro b hb
    have hl : ∀ k : ℕ, (jacksonHalfNegOne b hb).leftWeight k *
        g ((jacksonHalfNegOne b hb).leftNode k) = 0 := by
      intro k
      have hne : (jacksonHalfNegOne b hb).leftNode k ≠ 1 := by
        simp only [jacksonHalfNegOne, jackson_leftNode]
        linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
      simp [g, hne]
    rw [tsum_congr hl]; simp
  have hG1 : (jacksonHalfNegOne 1 (by norm_num)).betaIntegral g = 1 / 2 := by
    rw [(jacksonHalfNegOne 1 (by norm_num)).betaIntegral_eq_tsum (hint_bdd 1 (by norm_num)),
      hl_zero, add_zero]
    have hr : ∀ k : ℕ, (jacksonHalfNegOne 1 (by norm_num)).rightWeight k *
        g ((jacksonHalfNegOne 1 (by norm_num)).rightNode k) =
        if k = 0 then (1 / 2 : ℝ) else 0 := by
      intro k
      by_cases hk : k = 0
      · subst hk
        simp only [jacksonHalfNegOne, jackson_rightWeight, jackson_rightNode, ↓reduceIte,
          pow_zero, mul_one, g, Set.indicator_of_mem (Set.mem_singleton (1 : ℝ)), Pi.one_apply]
        norm_num
      · have hne : (jacksonHalfNegOne 1 (by norm_num)).rightNode k ≠ 1 := by
          simp only [jacksonHalfNegOne, jackson_rightNode, one_mul]
          linarith [pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hk]
        simp [hk, g, hne]
    rw [tsum_congr hr, tsum_ite_eq]
  have hG32 : (jacksonHalfNegOne (3 / 2) (by norm_num)).betaIntegral g = 0 := by
    rw [(jacksonHalfNegOne (3 / 2) (by norm_num)).betaIntegral_eq_tsum
      (hint_bdd (3 / 2) (by norm_num)), hl_zero, add_zero]
    have hr : ∀ k : ℕ, (jacksonHalfNegOne (3 / 2) (by norm_num)).rightWeight k *
        g ((jacksonHalfNegOne (3 / 2) (by norm_num)).rightNode k) = 0 := by
      intro k
      have hne : (jacksonHalfNegOne (3 / 2) (by norm_num)).rightNode k ≠ 1 := by
        simp only [jacksonHalfNegOne, jackson_rightNode]
        intro heq
        have h12 : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        have hpow : (2 : ℝ) ^ (k + 1) = 3 := by
          rw [pow_succ]
          calc (2 : ℝ) ^ k * 2 = ((3 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) * ((2 : ℝ) ^ k * 2) := by
                rw [heq]; ring
            _ = (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k * 3 := by ring
            _ = 3 := by rw [h12, one_mul]
        have hnat : 2 ^ (k + 1) = 3 := by exact_mod_cast hpow
        have hdvd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (Nat.succ_ne_zero k)
        omega
      simp [g, hne]
    rw [tsum_congr hr]; simp
  exact ⟨hg_nonneg, hG1, hG32, by linarith⟩

/-- Corollary `cor:beta-one-sided` (grid-sensitive one-sided Gr\"uss bound): for
$f, g \in L^2(P_\beta)$ with $m \le f \le M$ $P_\beta$-almost everywhere,
$|T_\beta(f, g)| \le \sqrt{\kappa_\beta}(M - m)\sqrt{T_\beta(g, g)} \le
\frac{M - m}{2}\sqrt{T_\beta(g, g)}$. -/
theorem beta_one_sided_gruss {m M : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 G.betaProbMeasure) (hg : MemLp g 2 G.betaProbMeasure)
    (hfbdd : ∀ᵐ x ∂G.betaProbMeasure, f x ∈ Icc m M) :
    |G.betaChebyshev f g| ≤ √G.betaKappa * (M - m) * √(G.betaChebyshev g g) ∧
      √G.betaKappa * (M - m) * √(G.betaChebyshev g g) ≤
        ((M - m) / 2) * √(G.betaChebyshev g g) := by
  obtain ⟨_, hfm, hfM⟩ := hfbdd.exists
  have hMm : 0 ≤ M - m := sub_nonneg.mpr (hfm.trans hfM)
  rw [G.betaChebyshev_eq_covariance (hf.integrable one_le_two) (hg.integrable one_le_two)
    (hf.integrable_mul hg), G.betaChebyshev_self_eq_variance hg, betaKappa_def]
  have hsqrt_f : √Var[f; G.betaProbMeasure] ≤
      √(ProbabilityTheory.grussKappa G.betaProbMeasure) * (M - m) := by
    rw [← Real.sqrt_sq hMm, ← Real.sqrt_mul (ProbabilityTheory.grussKappa_nonneg _)]
    exact Real.sqrt_le_sqrt (ProbabilityTheory.variance_le_grussKappa_mul_sq hf.aemeasurable hfbdd)
  have hsqrt_k : √(ProbabilityTheory.grussKappa G.betaProbMeasure) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = √(1 / 4 : ℝ) by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (ProbabilityTheory.grussKappa_le_quarter _)
  refine ⟨(ProbabilityTheory.abs_covariance_le_sqrt_variance_mul hf hg).trans
    (mul_le_mul_of_nonneg_right hsqrt_f (Real.sqrt_nonneg _)), ?_⟩
  calc √(ProbabilityTheory.grussKappa G.betaProbMeasure) * (M - m) * √Var[g; G.betaProbMeasure]
      ≤ (1 / 2 : ℝ) * (M - m) * √Var[g; G.betaProbMeasure] := by gcongr
    _ = ((M - m) / 2) * √Var[g; G.betaProbMeasure] := by ring

/-- Corollary `cor:beta-pre-gruss` ($L^\infty$--$L^1$ bound): for $f \in L^\infty(P_\beta)$ with
$m \le f \le M$ $P_\beta$-almost everywhere and $g \in L^1(P_\beta)$,
$|T_\beta(f, g)| \le \frac{M - m}{2}\frac{1}{b - a}
\int_a^b \bigl|g(x) - \frac{1}{b - a}\int_a^b g(t)\,d_\beta t\bigr|\,d_\beta x$. -/
theorem beta_pre_gruss_L1 {m M : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f ∞ G.betaProbMeasure) (hg : Integrable g G.betaProbMeasure)
    (hfbdd : ∀ᵐ x ∂G.betaProbMeasure, f x ∈ Icc m M) :
    |G.betaChebyshev f g| ≤
      ((M - m) / 2) *
        ((1 / (G.b - G.a)) *
          G.betaIntegral (fun x ↦ |g x - (1 / (G.b - G.a)) * G.betaIntegral g|)) := by
  have hf1 : Integrable f G.betaProbMeasure := (hf.mono_exponent le_top).integrable le_rfl
  have hfg : Integrable (f * g) G.betaProbMeasure := hg.mul_of_top_right hf
  rw [G.betaChebyshev_eq_covariance hf1 hg hfg]
  refine (ProbabilityTheory.abs_covariance_le_half_mul_integral_abs_sub
    hf.aemeasurable hfbdd hg).trans_eq ?_
  simp_rw [G.integral_betaProbMeasure_eq]

/-- Corollary `cor:beta-pre-gruss` ($L^\infty$--$L^2$ bound): when additionally
$g \in L^2(P_\beta)$,
$|T_\beta(f, g)| \le \sqrt{\kappa_\beta}(M - m)\sqrt{T_\beta(g, g)} \le
\frac{M - m}{2}\sqrt{T_\beta(g, g)}$. -/
theorem beta_pre_gruss_L2 {m M : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f ∞ G.betaProbMeasure) (hg : MemLp g 2 G.betaProbMeasure)
    (hfbdd : ∀ᵐ x ∂G.betaProbMeasure, f x ∈ Icc m M) :
    |G.betaChebyshev f g| ≤ √G.betaKappa * (M - m) * √(G.betaChebyshev g g) ∧
      √G.betaKappa * (M - m) * √(G.betaChebyshev g g) ≤
        ((M - m) / 2) * √(G.betaChebyshev g g) :=
  G.beta_one_sided_gruss (hf.mono_exponent le_top) hg hfbdd

/-- Counterexample in Section 4 (`L1367-1443`) to multiplying separate Hermite--Hadamard bounds
without a sign hypothesis: on $[-1, 1]$ with $\beta(t) = t/2$, $f(x) = -1 + x^2/10$, and
$g(x) = x^2$, both functions are convex and continuous, $\mathbb{E}_{P_\beta} X = 0$,
$\mathbb{E}_{P_\beta} X^2 = 4/7$, $\mathbb{E}_{P_\beta} X^4 = 16/31$, and
$\mathbb{E}_{P_\beta}(f(X)g(X)) = -564/1085$, violating
$-1/40 \le \mathbb{E}_{P_\beta}(fg) \le -7/8$ at both endpoints. -/
theorem chm_convex_product_counterexample :
    let G := jacksonHalfUnit
    let f : ℝ → ℝ := fun x ↦ -1 + x ^ 2 / 10
    let g : ℝ → ℝ := fun x ↦ x ^ 2
    ConvexOn ℝ (Icc (-1) 1) f ∧
      ConvexOn ℝ (Icc (-1) 1) g ∧
      Continuous f ∧
      Continuous g ∧
      (∫ x, x ∂G.betaProbMeasure = 0) ∧
      (∫ x, x ^ 2 ∂G.betaProbMeasure = 4 / 7) ∧
      (∫ x, x ^ 4 ∂G.betaProbMeasure = 16 / 31) ∧
      (∫ x, f x * g x ∂G.betaProbMeasure = -564 / 1085) ∧
      ¬ (-(1 / 40 : ℝ) ≤ ∫ x, f x * g x ∂G.betaProbMeasure ∧
        ∫ x, f x * g x ∂G.betaProbMeasure ≤ -(7 / 8 : ℝ)) := by
  dsimp only
  set G := jacksonHalfUnit
  set f : ℝ → ℝ := fun x ↦ -1 + x ^ 2 / 10
  set g : ℝ → ℝ := fun x ↦ x ^ 2
  have hg_conv : ConvexOn ℝ (Icc (-1) 1) g :=
    (Even.convexOn_pow (by decide : Even 2)).subset (subset_univ _) (convex_Icc (-1) 1)
  have hf_conv : ConvexOn ℝ (Icc (-1) 1) f := by
    have hsmul : ConvexOn ℝ (Icc (-1) 1) (fun x : ℝ ↦ (1 / 10 : ℝ) * x ^ 2) :=
      hg_conv.smul (by norm_num)
    have hsum := (convexOn_const (-1 : ℝ) (convex_Icc (-1) 1)).add hsmul
    have hfun : ((fun _ : ℝ ↦ (-1 : ℝ)) + fun x : ℝ ↦ (1 / 10 : ℝ) * x ^ 2) = f := by
      ext x; dsimp [f]; ring
    rwa [hfun] at hsum
  have hba : G.b - G.a = 2 := jacksonHalfUnit_ba
  have hint_pow : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) G.betaMeasure := by
    intro n
    rw [G.integrable_betaMeasure_iff]
    refine ⟨Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (G.rightWeight_nonneg k) (abs_nonneg _))
        (fun k ↦ mul_le_of_le_one_right (G.rightWeight_nonneg k) (by
          simp only [G, jacksonHalfUnit, jackson_rightNode, one_mul, abs_pow,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact pow_le_one₀ (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))))
        G.summable_rightWeight,
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (G.leftWeight_nonneg k) (abs_nonneg _))
        (fun k ↦ mul_le_of_le_one_right (G.leftWeight_nonneg k) (by
          simp only [G, jacksonHalfUnit, jackson_leftNode, neg_one_mul, abs_pow, abs_neg,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact pow_le_one₀ (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))))
        G.summable_leftWeight⟩
  have hEx1 : ∫ x, x ∂G.betaProbMeasure = 0 := by
    rw [G.integral_betaProbMeasure_eq, G.betaIntegral_eq_tsum (by simpa using hint_pow 1)]
    have hsum_r : Summable (fun k : ℕ ↦ G.rightWeight k * G.rightNode k) := by
      have heq : (fun k : ℕ ↦ G.rightWeight k * G.rightNode k) =
          fun k : ℕ ↦ (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ k) := by
        ext k; simp only [G, jacksonHalfUnit, jackson_rightWeight, jackson_rightNode]
        ring_nf; rw [mul_comm k 2, pow_mul]; norm_num
      rw [heq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum_l : Summable (fun k : ℕ ↦ G.leftWeight k * G.leftNode k) := by
      have heq : (fun k : ℕ ↦ G.leftWeight k * G.leftNode k) =
          fun k : ℕ ↦ -(1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ k) := by
        ext k; simp only [G, jacksonHalfUnit, jackson_leftWeight, jackson_leftNode]
        ring_nf; rw [mul_comm k 2, pow_mul]; norm_num
      rw [heq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← hsum_r.tsum_add hsum_l]
    have hzero : (fun k : ℕ ↦ G.rightWeight k * G.rightNode k +
        G.leftWeight k * G.leftNode k) = 0 := by
      ext k; simp only [G, jacksonHalfUnit, jackson_rightWeight, jackson_rightNode,
        jackson_leftWeight, jackson_leftNode, Pi.zero_apply]; ring
    rw [hzero]
    change 1 / (G.b - G.a) * (∑' _ : ℕ, (0 : ℝ)) = 0
    rw [tsum_zero, mul_zero]
  have hEx_even : ∀ (n : ℕ) (r : ℝ), Even n → 0 ≤ r → r < 1 →
      (∀ k : ℕ, (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ (n + 1) = (1 / 2 : ℝ) * r ^ k) →
      ∫ x, x ^ n ∂G.betaProbMeasure = (1 - r)⁻¹ / 2 := by
    intro n r hn hr0 hr1 hterm
    rw [G.integral_betaProbMeasure_eq, G.betaIntegral_eq_tsum (hint_pow n), hba]
    have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).tsum_eq
    have hr : (∑' k : ℕ, G.rightWeight k * (G.rightNode k) ^ n) = (1 - r)⁻¹ / 2 := by
      have heq : (fun k : ℕ ↦ G.rightWeight k * (G.rightNode k) ^ n) =
          fun k : ℕ ↦ (1 / 2 : ℝ) * r ^ k := by
        ext k
        have hw : G.rightWeight k * (G.rightNode k) ^ n =
            (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ (n + 1) := by
          simp only [G, jacksonHalfUnit, jackson_rightWeight, jackson_rightNode, pow_succ]
          ring
        rw [hw, hterm k]
      rw [heq, tsum_mul_left, hgeom]; ring
    have hl : (∑' k : ℕ, G.leftWeight k * (G.leftNode k) ^ n) = (1 - r)⁻¹ / 2 := by
      have heq : (fun k : ℕ ↦ G.leftWeight k * (G.leftNode k) ^ n) =
          fun k : ℕ ↦ (1 / 2 : ℝ) * r ^ k := by
        ext k
        have hw : G.leftWeight k * (G.leftNode k) ^ n =
            (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ (n + 1) := by
          simp only [G, jacksonHalfUnit, jackson_leftWeight, jackson_leftNode, neg_one_mul,
            hn.neg_pow, pow_succ]
          ring
        rw [hw, hterm k]
      rw [heq, tsum_mul_left, hgeom]; ring
    rw [hr, hl]; ring
  have hEx2 : ∫ x, x ^ 2 ∂G.betaProbMeasure = 4 / 7 := by
    rw [hEx_even 2 (1 / 8) (by decide) (by norm_num) (by norm_num) (fun k ↦ by
      rw [← pow_mul, mul_comm k 3, pow_mul]; norm_num)]
    norm_num
  have hEx4 : ∫ x, x ^ 4 ∂G.betaProbMeasure = 16 / 31 := by
    rw [hEx_even 4 (1 / 32) (by decide) (by norm_num) (by norm_num) (fun k ↦ by
      rw [← pow_mul, mul_comm k 5, pow_mul]; norm_num)]
    norm_num
  have hEfg : ∫ x, f x * g x ∂G.betaProbMeasure = -564 / 1085 := by
    have hsplit : (fun x : ℝ ↦ f x * g x) = fun x : ℝ ↦ -(x ^ 2) + (1 / 10 : ℝ) * x ^ 4 := by
      ext x; dsimp [f, g]; ring
    have hi2 : Integrable (fun x : ℝ ↦ -(x ^ 2)) G.betaProbMeasure :=
      (G.integrable_betaProbMeasure_iff.mpr (hint_pow 2)).neg
    have hi4 : Integrable (fun x : ℝ ↦ (1 / 10 : ℝ) * x ^ 4) G.betaProbMeasure :=
      (G.integrable_betaProbMeasure_iff.mpr (hint_pow 4)).const_mul _
    rw [hsplit, integral_add hi2 hi4, integral_neg, integral_const_mul, hEx2, hEx4]
    norm_num
  refine ⟨hf_conv, hg_conv, by fun_prop, by fun_prop, hEx1, hEx2, hEx4, hEfg, ?_⟩
  rw [hEfg]
  norm_num

end BetaGrid

end Papers.arxiv_2607_06439
