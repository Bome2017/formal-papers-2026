module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.CoxPartialLikelihood
public import Papers.arxiv_2603_27718.CoxExponentialMartingale
public import Papers.arxiv_2603_27718.CoxScoreMartingale
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Deterministic Cox Partial-Likelihood Coercivity, Lipschitz Bounds, and MLE Localization

This module establishes the deterministic analytic bounds for the Cox partial log-likelihood,
score vector, and observed information quadratic form supporting Section 7 (`secSynthetic`,
`examplePH`, `eqPartialLik`, `inducedRepl20261115.tex`, lines 682–716; note line 711 prints
product index `l` with `\mathscr{R}_j`) of H. S. Battey and N. Reid, *Induced replication and
the assessment of models* (`arXiv:2603.27718v3`), under standard Lean axioms:

* `coxInfoQuadForm_ge_of_mem_closedBall`: local exponential coercivity of `coxInfoQuadForm` on
  `Metric.closedBall β_star r` under bounded covariates `‖z k‖ ≤ C`.
* `abs_coxInfoQuadForm_sub_le`: directional Lipschitz bound for `N⁻¹ coxInfoQuadForm` on the
  closed unit ball `‖u₁‖ ≤ 1`, `‖u₂‖ ≤ 1`.
* `norm_coxScore_sub_le`: parameter Lipschitz bound for `N⁻¹ • coxScore`.
* `abs_coxInfoQuadForm_beta_sub_le`: parameter Lipschitz bound for `N⁻¹ coxInfoQuadForm`.
* `norm_sub_lt_of_isMaxOn_coxPartialLogLikelihood` and `exists_isMaxOn_coxPartialLogLikelihood`:
  global concavity localization and existence of a global partial-likelihood maximizer inside
  `Metric.ball β_star r` when `N⁻¹ coxInfoQuadForm` is positive definite at `β_star` and the
  normalized score norm at `β_star` is small.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_coxRiskMean_le {N : ℕ} {t : Fin N → ℝ} {z : Fin N → E} {C : ℝ}
    (hz : ∀ k, ‖z k‖ ≤ C) (β : E) (i : Fin N) :
    ‖coxRiskMean t z β i‖ ≤ C := by
  rw [coxRiskMean_def]
  have h1 : ‖∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j • z j‖ ≤
      ∑ j ∈ coxRiskSet t i, ‖coxRiskWeight t z β i j • z j‖ := norm_sum_le _ _
  have h2 : ∑ j ∈ coxRiskSet t i, ‖coxRiskWeight t z β i j • z j‖ ≤
      ∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j * C := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (coxRiskWeight_nonneg t z β i j)]
    exact mul_le_mul_of_nonneg_left (hz j) (coxRiskWeight_nonneg t z β i j)
  refine h1.trans (h2.trans_eq ?_)
  rw [← Finset.sum_mul, sum_coxRiskWeight_eq_one t z β i, one_mul]

private lemma sum_coxRiskWeight_inner_sub_mean {N : ℕ} (t : Fin N → ℝ) (z : Fin N → E)
    (β u : E) (i : Fin N) :
    ∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j *
      inner ℝ u (z j - coxRiskMean t z β i) = 0 := by
  have heq : ∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j *
      inner ℝ u (z j - coxRiskMean t z β i) =
      inner ℝ u (∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j • z j) -
        (∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j) * inner ℝ u (coxRiskMean t z β i) := by
    rw [inner_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sub_right, inner_smul_right, mul_sub]
  rw [heq, ← coxRiskMean_def, sum_coxRiskWeight_eq_one, one_mul, sub_self]

/-- Local coercivity of the Cox observed information quadratic form on `Metric.closedBall β_star r`:
for `‖β - β_star‖ ≤ r` and `∀ k, ‖z k‖ ≤ C`,
`Real.exp (-(2 * r * C)) * coxInfoQuadForm t δ z β_star u ≤ coxInfoQuadForm t δ z β u`. -/
theorem coxInfoQuadForm_ge_of_mem_closedBall {N : ℕ} (t : Fin N → ℝ) (δ : Fin N → Bool)
    (z : Fin N → E) {C : ℝ} (hz : ∀ k, ‖z k‖ ≤ C) {β β_star : E} {r : ℝ}
    (hr : 0 ≤ r) (hβ : ‖β - β_star‖ ≤ r) (u : E) :
    Real.exp (-(2 * r * C)) * coxInfoQuadForm t δ z β_star u ≤ coxInfoQuadForm t δ z β u := by
  rw [coxInfoQuadForm_def, coxInfoQuadForm_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hC : 0 ≤ C := (norm_nonneg (z i)).trans (hz i)
  have hratio : ∀ j : Fin N,
      Real.exp (-(r * C)) * Real.exp (inner ℝ β_star (z j)) ≤ Real.exp (inner ℝ β (z j)) ∧
      Real.exp (inner ℝ β (z j)) ≤ Real.exp (r * C) * Real.exp (inner ℝ β_star (z j)) := by
    intro j
    have hdiff : inner ℝ β (z j) = inner ℝ β_star (z j) + inner ℝ (β - β_star) (z j) := by
      rw [inner_sub_left]; ring
    have hin : |inner ℝ (β - β_star) (z j)| ≤ r * C :=
      (abs_real_inner_le_norm (β - β_star) (z j)).trans (mul_le_mul hβ (hz j) (norm_nonneg _) hr)
    have hl : Real.exp (-(r * C)) * Real.exp (inner ℝ β_star (z j)) =
        Real.exp (-(r * C) + inner ℝ β_star (z j)) := (Real.exp_add _ _).symm
    have hr_eq : Real.exp (r * C) * Real.exp (inner ℝ β_star (z j)) =
        Real.exp (r * C + inner ℝ β_star (z j)) := (Real.exp_add _ _).symm
    rw [hl, hr_eq]
    exact ⟨Real.exp_le_exp.mpr (by linarith [(abs_le.mp hin).1]),
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp hin).2])⟩
  have hsum_le : coxRiskSum t z β i ≤ Real.exp (r * C) * coxRiskSum t z β_star i := by
    rw [coxRiskSum_def, coxRiskSum_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ (hratio j).2
  have hw_ge : ∀ j ∈ coxRiskSet t i,
      Real.exp (-(2 * r * C)) * coxRiskWeight t z β_star i j ≤ coxRiskWeight t z β i j := by
    intro j hj
    rw [coxRiskWeight_of_mem hj, coxRiskWeight_of_mem hj]
    have hpos_b := coxRiskSum_pos t z β i
    have hpos_s := coxRiskSum_pos t z β_star i
    have hexp_eq : Real.exp (-(2 * r * C)) = Real.exp (-(r * C)) / Real.exp (r * C) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [hexp_eq, div_mul_div_comm]
    exact div_le_div₀ (by positivity) (hratio j).1 hpos_b hsum_le
  have hmin : ∑ j ∈ coxRiskSet t i,
      coxRiskWeight t z β_star i j * (inner ℝ u (z j - coxRiskMean t z β_star i)) ^ 2 ≤
      ∑ j ∈ coxRiskSet t i,
        coxRiskWeight t z β_star i j * (inner ℝ u (z j - coxRiskMean t z β i)) ^ 2 := by
    let c := inner ℝ u (coxRiskMean t z β_star i - coxRiskMean t z β i)
    have hexp : ∀ j : Fin N,
        (inner ℝ u (z j - coxRiskMean t z β i)) ^ 2 =
          (inner ℝ u (z j - coxRiskMean t z β_star i)) ^ 2 +
            2 * c * inner ℝ u (z j - coxRiskMean t z β_star i) + c ^ 2 := fun j ↦ by
      have hd : inner ℝ u (z j - coxRiskMean t z β i) =
          inner ℝ u (z j - coxRiskMean t z β_star i) + c := by
        dsimp only [c]; rw [← inner_add_right, sub_add_sub_cancel]
      rw [hd]; ring
    have hsplit : ∑ j ∈ coxRiskSet t i,
        coxRiskWeight t z β_star i j * (inner ℝ u (z j - coxRiskMean t z β i)) ^ 2 =
        (∑ j ∈ coxRiskSet t i,
          coxRiskWeight t z β_star i j * (inner ℝ u (z j - coxRiskMean t z β_star i)) ^ 2) +
          2 * c * (∑ j ∈ coxRiskSet t i,
            coxRiskWeight t z β_star i j * inner ℝ u (z j - coxRiskMean t z β_star i)) +
          c ^ 2 * ∑ j ∈ coxRiskSet t i, coxRiskWeight t z β_star i j := by
      simp_rw [hexp, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, sum_coxRiskWeight_inner_sub_mean, mul_zero, add_zero, sum_coxRiskWeight_eq_one,
      mul_one]
    linarith [sq_nonneg c]
  calc Real.exp (-(2 * r * C)) * ∑ j ∈ coxRiskSet t i,
        coxRiskWeight t z β_star i j * (inner ℝ u (z j - coxRiskMean t z β_star i)) ^ 2
      ≤ Real.exp (-(2 * r * C)) * ∑ j ∈ coxRiskSet t i,
          coxRiskWeight t z β_star i j * (inner ℝ u (z j - coxRiskMean t z β i)) ^ 2 :=
        mul_le_mul_of_nonneg_left hmin (Real.exp_pos _).le
    _ = ∑ j ∈ coxRiskSet t i, (Real.exp (-(2 * r * C)) * coxRiskWeight t z β_star i j) *
          (inner ℝ u (z j - coxRiskMean t z β i)) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j *
          (inner ℝ u (z j - coxRiskMean t z β i)) ^ 2 :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hw_ge j hj) (sq_nonneg _)

/-- Directional Lipschitz bound for the normalized Cox observed information quadratic form on the
closed unit ball `‖u₁‖ ≤ 1`, `‖u₂‖ ≤ 1`. -/
theorem abs_coxInfoQuadForm_sub_le {N : ℕ} (t : Fin N → ℝ) (δ : Fin N → Bool) (z : Fin N → E)
    {C : ℝ} (hz : ∀ k, ‖z k‖ ≤ C) (β u₁ u₂ : E) (hu₁ : ‖u₁‖ ≤ 1) (hu₂ : ‖u₂‖ ≤ 1) :
    |(N : ℝ)⁻¹ * coxInfoQuadForm t δ z β u₁ - (N : ℝ)⁻¹ * coxInfoQuadForm t δ z β u₂| ≤
      8 * C ^ 2 * ‖u₁ - u₂‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [CharP.cast_eq_zero, inv_zero, zero_mul, zero_mul, sub_self, abs_zero]
    positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hC : 0 ≤ C := (norm_nonneg (z ⟨0, hN⟩)).trans (hz ⟨0, hN⟩)
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hN_pos), coxInfoQuadForm_def, coxInfoQuadForm_def,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin N,
      |∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j *
          (inner ℝ u₁ (z j - coxRiskMean t z β i)) ^ 2 -
        ∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j *
          (inner ℝ u₂ (z j - coxRiskMean t z β i)) ^ 2| ≤ 8 * C ^ 2 * ‖u₁ - u₂‖ := fun i ↦ by
    rw [← Finset.sum_sub_distrib]
    have hsum_bdd : ∑ j ∈ coxRiskSet t i,
        |coxRiskWeight t z β i j * (inner ℝ u₁ (z j - coxRiskMean t z β i)) ^ 2 -
          coxRiskWeight t z β i j * (inner ℝ u₂ (z j - coxRiskMean t z β i)) ^ 2| ≤
        ∑ j ∈ coxRiskSet t i, coxRiskWeight t z β i j * (8 * C ^ 2 * ‖u₁ - u₂‖) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      let d := z j - coxRiskMean t z β i
      have hd : ‖d‖ ≤ 2 * C := by
        calc ‖z j - coxRiskMean t z β i‖ ≤ ‖z j‖ + ‖coxRiskMean t z β i‖ := norm_sub_le _ _
          _ ≤ C + C := add_le_add (hz j) (norm_coxRiskMean_le hz β i)
          _ = 2 * C := by ring
      have hfac : coxRiskWeight t z β i j * (inner ℝ u₁ d) ^ 2 -
          coxRiskWeight t z β i j * (inner ℝ u₂ d) ^ 2 =
          coxRiskWeight t z β i j * (inner ℝ (u₁ - u₂) d * inner ℝ (u₁ + u₂) d) := by
        rw [inner_sub_left, inner_add_left]; ring
      rw [hfac, abs_mul, abs_of_nonneg (coxRiskWeight_nonneg t z β i j), abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (coxRiskWeight_nonneg t z β i j)
      have h1 : |inner ℝ (u₁ - u₂) d| ≤ ‖u₁ - u₂‖ * (2 * C) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
      have h2 : |inner ℝ (u₁ + u₂) d| ≤ 2 * (2 * C) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul ((norm_add_le u₁ u₂).trans (by linarith)) hd (norm_nonneg _) zero_le_two)
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum_bdd.trans_eq ?_)
    rw [← Finset.sum_mul, sum_coxRiskWeight_eq_one, one_mul]
  calc (N : ℝ)⁻¹ * |∑ i ∈ Finset.univ.filter fun i ↦ δ i = true, _|
      ≤ (N : ℝ)⁻¹ * ∑ _i ∈ Finset.univ.filter fun i ↦ δ i = true, (8 * C ^ 2 * ‖u₁ - u₂‖) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ hterm i)) (inv_nonneg.mpr hN_pos.le)
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (8 * C ^ 2 * ‖u₁ - u₂‖)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
          (by positivity)) (inv_nonneg.mpr hN_pos.le)
    _ = 8 * C ^ 2 * ‖u₁ - u₂‖ := by field_simp [hN_pos.ne']

private lemma hasDerivAt_coxRiskAvg {N : ℕ} (t : Fin N → ℝ) (z : Fin N → E) (β h : E)
    (g : Fin N → ℝ) (i : Fin N) (s : ℝ) :
    let avg : (Fin N → ℝ) → ℝ → ℝ := fun f u ↦
      (∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ (β + u • h) (z j)) * f j) /
        coxRiskSum t z (β + u • h) i
    HasDerivAt (avg g)
      (∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β + s • h) i j *
        (inner ℝ h (z j) - avg (fun k ↦ inner ℝ h (z k)) s) * (g j - avg g s)) s := by
  intro avg
  have hexp_d : ∀ j : Fin N, HasDerivAt (fun u : ℝ ↦ Real.exp (inner ℝ (β + u • h) (z j)))
      (Real.exp (inner ℝ (β + s • h) (z j)) * inner ℝ h (z j)) s := fun j ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ inner ℝ (β + u • h) (z j)) (inner ℝ h (z j)) s := by
      have heq : (fun u : ℝ ↦ inner ℝ (β + u • h) (z j)) =
          fun u ↦ inner ℝ β (z j) + u * inner ℝ h (z j) := by
        ext u; rw [inner_add_left, real_inner_smul_left]
      rw [heq]
      exact ((hasDerivAt_const s (inner ℝ β (z j))).add
        ((hasDerivAt_id s).mul_const (inner ℝ h (z j)))).congr_deriv (by simp)
    exact hlin.exp
  have hnum : HasDerivAt
      (fun u : ℝ ↦ ∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ (β + u • h) (z j)) * g j)
      (∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ (β + s • h) (z j)) * inner ℝ h (z j) * g j) s :=
    HasDerivAt.fun_sum fun j _ ↦ (hexp_d j).mul_const (g j)
  have hden : HasDerivAt (fun u : ℝ ↦ coxRiskSum t z (β + u • h) i)
      (∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ (β + s • h) (z j)) * inner ℝ h (z j)) s := by
    have heq : (fun u : ℝ ↦ coxRiskSum t z (β + u • h) i) =
        fun u ↦ ∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ (β + u • h) (z j)) := by
      ext u; exact coxRiskSum_def t z (β + u • h) i
    rw [heq]; exact HasDerivAt.fun_sum fun j _ ↦ hexp_d j
  have hS_pos : 0 < coxRiskSum t z (β + s • h) i := coxRiskSum_pos t z (β + s • h) i
  refine (hnum.div hden hS_pos.ne').congr_deriv ?_
  set S := coxRiskSum t z (β + s • h) i
  set N1 := ∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ (β + s • h) (z j)) * g j
  set N2 := ∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ (β + s • h) (z j)) * inner ℝ h (z j)
  have hsum_eq : ∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β + s • h) i j *
      (inner ℝ h (z j) - N2 / S) * (g j - N1 / S) =
      (∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ (β + s • h) (z j)) * inner ℝ h (z j) * g j) / S -
        (N1 / S) * (N2 / S) := by
    have hw : ∀ j ∈ coxRiskSet t i,
        coxRiskWeight t z (β + s • h) i j = Real.exp (inner ℝ (β + s • h) (z j)) / S :=
      fun j hj ↦ coxRiskWeight_of_mem hj
    have hterm_eq : ∀ j ∈ coxRiskSet t i, coxRiskWeight t z (β + s • h) i j *
        (inner ℝ h (z j) - N2 / S) * (g j - N1 / S) =
        (Real.exp (inner ℝ (β + s • h) (z j)) * inner ℝ h (z j) * g j) / S -
        (N1 / S) * (Real.exp (inner ℝ (β + s • h) (z j)) * inner ℝ h (z j)) / S -
        (N2 / S) * (Real.exp (inner ℝ (β + s • h) (z j)) * g j) / S +
        (N2 / S) * (N1 / S) * coxRiskWeight t z (β + s • h) i j := fun j hj ↦ by
      rw [hw j hj]; field_simp [hS_pos.ne']; ring
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_div, ← Finset.mul_sum]
    rw [sum_coxRiskWeight_eq_one]; dsimp only [N1, N2]; ring
  change ((∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ (β + s • h) (z j)) * inner ℝ h (z j) * g j) * S -
      N1 * N2) / S ^ 2 = _
  rw [hsum_eq]; field_simp [hS_pos.ne']

/-- Parameter Lipschitz bound for the normalized Cox partial-likelihood score vector:
`‖N⁻¹ • (coxScore t δ z β₂ - coxScore t δ z β₁)‖ ≤ 4 * C ^ 2 * ‖β₂ - β₁‖`. -/
theorem norm_coxScore_sub_le {N : ℕ} (t : Fin N → ℝ) (δ : Fin N → Bool) (z : Fin N → E)
    {C : ℝ} (hz : ∀ k, ‖z k‖ ≤ C) (β₁ β₂ : E) :
    ‖(N : ℝ)⁻¹ • (coxScore t δ z β₂ - coxScore t δ z β₁)‖ ≤ 4 * C ^ 2 * ‖β₂ - β₁‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [CharP.cast_eq_zero, inv_zero, zero_smul, norm_zero]
    positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hC : 0 ≤ C := (norm_nonneg (z ⟨0, hN⟩)).trans (hz ⟨0, hN⟩)
  let d := coxScore t δ z β₂ - coxScore t δ z β₁
  let h := β₂ - β₁
  have hinner_le : ∀ v : E, |inner ℝ d v| ≤ (N : ℝ) * (4 * C ^ 2 * ‖h‖ * ‖v‖) := by
    intro v
    have hd_eq : inner ℝ d v = -∑ i ∈ Finset.univ.filter fun i ↦ δ i = true,
        (inner ℝ (coxRiskMean t z β₂ i) v - inner ℝ (coxRiskMean t z β₁ i) v) := by
      dsimp only [d]; rw [coxScore_def, coxScore_def, ← Finset.sum_sub_distrib, sum_inner,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (z i - coxRiskMean t z β₂ i) - (z i - coxRiskMean t z β₁ i) =
          -(coxRiskMean t z β₂ i - coxRiskMean t z β₁ i) by abel,
        inner_neg_left, inner_sub_left]
    rw [hd_eq, abs_neg]
    have hterm : ∀ i : Fin N,
        |inner ℝ (coxRiskMean t z β₂ i) v - inner ℝ (coxRiskMean t z β₁ i) v| ≤
          4 * C ^ 2 * ‖h‖ * ‖v‖ := fun i ↦ by
      let f : ℝ → ℝ := fun u ↦ (∑ j ∈ coxRiskSet t i,
          Real.exp (inner ℝ (β₁ + u • h) (z j)) * inner ℝ v (z j)) /
        coxRiskSum t z (β₁ + u • h) i
      have hf_eq : ∀ u : ℝ, f u = inner ℝ (coxRiskMean t z (β₁ + u • h) i) v := fun u ↦ by
        dsimp only [f]; rw [coxRiskMean_def, sum_inner, Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [coxRiskWeight_of_mem hj, real_inner_smul_left, real_inner_comm (z j) v]; ring
      have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f
          (∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β₁ + u • h) i j *
            (inner ℝ h (z j) - inner ℝ h (coxRiskMean t z (β₁ + u • h) i)) *
            (inner ℝ v (z j) - inner ℝ v (coxRiskMean t z (β₁ + u • h) i))) (Icc 0 1) u := by
        intro u _
        have hda := hasDerivAt_coxRiskAvg t z β₁ h (fun k ↦ inner ℝ v (z k)) i u
        refine (hda.congr_deriv ?_).hasDerivWithinAt
        dsimp only
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have havg_eq : ∀ w : E, (∑ k ∈ coxRiskSet t i,
            Real.exp (inner ℝ (β₁ + u • h) (z k)) * inner ℝ w (z k)) /
            coxRiskSum t z (β₁ + u • h) i = inner ℝ w (coxRiskMean t z (β₁ + u • h) i) := fun w ↦ by
          rw [coxRiskMean_def, inner_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [coxRiskWeight_of_mem hk, inner_smul_right]; ring
        rw [havg_eq h, havg_eq v]
      have hbound : ∀ u ∈ Icc (0 : ℝ) 1,
          ‖∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β₁ + u • h) i j *
            (inner ℝ h (z j) - inner ℝ h (coxRiskMean t z (β₁ + u • h) i)) *
            (inner ℝ v (z j) - inner ℝ v (coxRiskMean t z (β₁ + u • h) i))‖ ≤
            4 * C ^ 2 * ‖h‖ * ‖v‖ := fun u _ ↦ by
        rw [Real.norm_eq_abs]
        have hsum_bdd : ∑ j ∈ coxRiskSet t i, |coxRiskWeight t z (β₁ + u • h) i j *
            (inner ℝ h (z j) - inner ℝ h (coxRiskMean t z (β₁ + u • h) i)) *
            (inner ℝ v (z j) - inner ℝ v (coxRiskMean t z (β₁ + u • h) i))| ≤
            ∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β₁ + u • h) i j *
              (4 * C ^ 2 * ‖h‖ * ‖v‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (coxRiskWeight_nonneg _ _ _ _ _)]
          have hdz : ‖z j - coxRiskMean t z (β₁ + u • h) i‖ ≤ 2 * C := by
            calc ‖z j - coxRiskMean t z (β₁ + u • h) i‖
                ≤ ‖z j‖ + ‖coxRiskMean t z (β₁ + u • h) i‖ := norm_sub_le _ _
              _ ≤ C + C := add_le_add (hz j) (norm_coxRiskMean_le hz _ i)
              _ = 2 * C := by ring
          have h1 : |inner ℝ h (z j) - inner ℝ h (coxRiskMean t z (β₁ + u • h) i)| ≤
              2 * C * ‖h‖ := by
            rw [← inner_sub_right]
            exact ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hdz (norm_nonneg _))).trans_eq (by ring)
          have h2 : |inner ℝ v (z j) - inner ℝ v (coxRiskMean t z (β₁ + u • h) i)| ≤
              2 * C * ‖v‖ := by
            rw [← inner_sub_right]
            exact ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hdz (norm_nonneg _))).trans_eq (by ring)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((mul_le_mul h1 h2 (abs_nonneg _)
            (by positivity)).trans_eq (by ring)) (coxRiskWeight_nonneg _ _ _ _ _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum_bdd.trans_eq ?_)
        rw [← Finset.sum_mul, sum_coxRiskWeight_eq_one, one_mul]
      have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have h10 : β₁ + (1 : ℝ) • h = β₂ := by dsimp only [h]; simp
      have h00 : β₁ + (0 : ℝ) • h = β₁ := by simp
      rw [Real.norm_eq_abs, hf_eq 1, hf_eq 0, h10, h00, Real.norm_of_nonneg (by norm_num),
        sub_zero, mul_one] at hmvt
      exact hmvt
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)) (by positivity)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
  rcases eq_or_lt_of_le (norm_nonneg d) with hd0 | hd_pos
  · rw [← hd0, mul_zero]; positivity
  · have hsq : ‖d‖ ^ 2 ≤ (N : ℝ) * (4 * C ^ 2 * ‖h‖ * ‖d‖) := by
      have h1 := hinner_le d
      rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖d‖)] at h1; exact h1
    have hle : ‖d‖ ≤ (N : ℝ) * (4 * C ^ 2 * ‖h‖) := by nlinarith
    have hmul : (N : ℝ)⁻¹ * ‖d‖ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (4 * C ^ 2 * ‖h‖)) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hN_pos.le)
    rw [inv_mul_cancel_left₀ hN_pos.ne'] at hmul
    exact hmul

/-- Parameter Lipschitz bound for the normalized Cox observed information quadratic form:
`|(N : ℝ)⁻¹ * coxInfoQuadForm t δ z β₂ v - (N : ℝ)⁻¹ * coxInfoQuadForm t δ z β₁ v| ≤
  8 * C ^ 3 * ‖v‖ ^ 2 * ‖β₂ - β₁‖`. -/
theorem abs_coxInfoQuadForm_beta_sub_le {N : ℕ} (t : Fin N → ℝ) (δ : Fin N → Bool) (z : Fin N → E)
    {C : ℝ} (hC : 0 ≤ C) (hz : ∀ k, ‖z k‖ ≤ C) (β₁ β₂ v : E) :
    |(N : ℝ)⁻¹ * coxInfoQuadForm t δ z β₂ v - (N : ℝ)⁻¹ * coxInfoQuadForm t δ z β₁ v| ≤
      8 * C ^ 3 * ‖v‖ ^ 2 * ‖β₂ - β₁‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [CharP.cast_eq_zero, inv_zero, zero_mul, zero_mul, sub_self, abs_zero]
    positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let h := β₂ - β₁
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hN_pos), coxInfoQuadForm_def, coxInfoQuadForm_def,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin N,
      |∑ j ∈ coxRiskSet t i, coxRiskWeight t z β₂ i j * (inner ℝ v (z j -
        coxRiskMean t z β₂ i)) ^ 2 -
        ∑ j ∈ coxRiskSet t i, coxRiskWeight t z β₁ i j *
          (inner ℝ v (z j - coxRiskMean t z β₁ i)) ^ 2| ≤ 8 * C ^ 3 * ‖v‖ ^ 2 * ‖h‖ := fun i ↦ by
    let avg : (Fin N → ℝ) → ℝ → ℝ := fun f u ↦
      (∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ (β₁ + u • h) (z j)) * f j) /
        coxRiskSum t z (β₁ + u • h) i
    let a : Fin N → ℝ := fun j ↦ inner ℝ v (z j)
    let V : ℝ → ℝ := fun u ↦ avg (fun j ↦ (a j) ^ 2) u - (avg a u) ^ 2
    have hV_eq : ∀ u : ℝ, V u = ∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β₁ + u • h) i j *
        (inner ℝ v (z j - coxRiskMean t z (β₁ + u • h) i)) ^ 2 := fun u ↦ by
      have hm_eq : avg a u = inner ℝ v (coxRiskMean t z (β₁ + u • h) i) := by
        dsimp only [avg, a]; rw [coxRiskMean_def, inner_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [coxRiskWeight_of_mem hj, inner_smul_right]; ring
      have h2_eq : avg (fun j ↦ (a j) ^ 2) u =
          ∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β₁ + u • h) i j * (a j) ^ 2 := by
        dsimp only [avg]; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [coxRiskWeight_of_mem hj]; ring
      have hsq_congr : ∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β₁ + u • h) i j *
          (inner ℝ v (z j - coxRiskMean t z (β₁ + u • h) i)) ^ 2 =
          ∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β₁ + u • h) i j *
            (a j - inner ℝ v (coxRiskMean t z (β₁ + u • h) i)) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp only [a]; rw [inner_sub_right]
      dsimp only [V]; rw [h2_eq, hm_eq, hsq_congr]
      symm
      calc ∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β₁ + u • h) i j *
            (a j - inner ℝ v (coxRiskMean t z (β₁ + u • h) i)) ^ 2
          = (∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β₁ + u • h) i j * (a j) ^ 2) -
            2 * inner ℝ v (coxRiskMean t z (β₁ + u • h) i) *
              (∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β₁ + u • h) i j * a j) +
            (inner ℝ v (coxRiskMean t z (β₁ + u • h) i)) ^ 2 *
              ∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β₁ + u • h) i j := by
            simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β₁ + u • h) i j * (a j) ^ 2) -
              (inner ℝ v (coxRiskMean t z (β₁ + u • h) i)) ^ 2 := by
            have h1 : ∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β₁ + u • h) i j * a j =
                inner ℝ v (coxRiskMean t z (β₁ + u • h) i) := by
              rw [coxRiskMean_def, inner_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right]
            rw [h1, sum_coxRiskWeight_eq_one, mul_one]; ring
    have hV_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt V
        (∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β₁ + u • h) i j *
          (inner ℝ h (z j) - avg (fun k ↦ inner ℝ h (z k)) u) *
          ((a j - avg a u) ^ 2 - V u)) (Icc 0 1) u := by
      intro u _
      have hd2 := hasDerivAt_coxRiskAvg t z β₁ h (fun j ↦ (a j) ^ 2) i u
      have hd1 := (hasDerivAt_coxRiskAvg t z β₁ h a i u).pow 2
      refine ((hd2.sub hd1).congr_deriv ?_).hasDerivWithinAt
      dsimp only [V]
      set W : Fin N → ℝ := fun j ↦ coxRiskWeight t z (β₁ + u • h) i j *
        (inner ℝ h (z j) - avg (fun k ↦ inner ℝ h (z k)) u)
      change (∑ j ∈ coxRiskSet t i, W j * (a j ^ 2 - avg (fun j ↦ a j ^ 2) u)) -
          ↑2 * avg a u ^ (2 - 1) * ∑ j ∈ coxRiskSet t i, W j * (a j - avg a u) =
          ∑ j ∈ coxRiskSet t i, W j * ((a j - avg a u) ^ 2 - (avg (fun j ↦ a j ^ 2) u -
            avg a u ^ 2))
      have h1 : ↑2 * avg a u ^ (2 - 1) * ∑ j ∈ coxRiskSet t i, W j * (a j - avg a u) =
          ∑ j ∈ coxRiskSet t i, W j * (2 * avg a u * (a j - avg a u)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hV_bound : ∀ u ∈ Icc (0 : ℝ) 1,
        ‖∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β₁ + u • h) i j *
          (inner ℝ h (z j) - avg (fun k ↦ inner ℝ h (z k)) u) *
          ((a j - avg a u) ^ 2 - V u)‖ ≤ 8 * C ^ 3 * ‖v‖ ^ 2 * ‖h‖ := fun u _ ↦ by
      rw [Real.norm_eq_abs]
      have havg_eq : ∀ w : E, avg (fun k ↦ inner ℝ w (z k)) u =
          inner ℝ w (coxRiskMean t z (β₁ + u • h) i) := fun w ↦ by
        dsimp only [avg]; rw [coxRiskMean_def, inner_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [coxRiskWeight_of_mem hk, inner_smul_right]; ring
      have hsq_le : ∀ j : Fin N, (a j - avg a u) ^ 2 ≤ 4 * C ^ 2 * ‖v‖ ^ 2 := fun j ↦ by
        rw [havg_eq v]; dsimp only [a]; rw [← inner_sub_right]
        have hdz : ‖z j - coxRiskMean t z (β₁ + u • h) i‖ ≤ 2 * C :=
          (norm_sub_le _ _).trans
            ((add_le_add (hz j) (norm_coxRiskMean_le hz _ i)).trans_eq (by ring))
        have habs : |inner ℝ v (z j - coxRiskMean t z (β₁ + u • h) i)| ≤ 2 * C * ‖v‖ :=
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left hdz (norm_nonneg _))).trans_eq (by ring)
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
      have hV_nn : 0 ≤ V u := by
        rw [hV_eq]; exact Finset.sum_nonneg fun j _ ↦
          mul_nonneg (coxRiskWeight_nonneg _ _ _ _ _) (sq_nonneg _)
      have hV_le : V u ≤ 4 * C ^ 2 * ‖v‖ ^ 2 := by
        rw [hV_eq]
        have hsum_le : ∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β₁ + u • h) i j *
            (inner ℝ v (z j - coxRiskMean t z (β₁ + u • h) i)) ^ 2 ≤
            ∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β₁ + u • h) i j *
              (4 * C ^ 2 * ‖v‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by
            rw [inner_sub_right, ← havg_eq v]; exact hsq_le j) (coxRiskWeight_nonneg _ _ _ _ _)
        refine hsum_le.trans_eq ?_
        rw [← Finset.sum_mul, sum_coxRiskWeight_eq_one, one_mul]
      have hsum_bdd : ∑ j ∈ coxRiskSet t i,
          |coxRiskWeight t z (β₁ + u • h) i j *
            (inner ℝ h (z j) - avg (fun k ↦ inner ℝ h (z k)) u) *
            ((a j - avg a u) ^ 2 - V u)| ≤
          ∑ j ∈ coxRiskSet t i, coxRiskWeight t z (β₁ + u • h) i j *
            (8 * C ^ 3 * ‖v‖ ^ 2 * ‖h‖) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (coxRiskWeight_nonneg _ _ _ _ _), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (coxRiskWeight_nonneg _ _ _ _ _)
        have h1 : |inner ℝ h (z j) - avg (fun k ↦ inner ℝ h (z k)) u| ≤ 2 * C * ‖h‖ := by
          rw [havg_eq h, ← inner_sub_right]
          have hdz : ‖z j - coxRiskMean t z (β₁ + u • h) i‖ ≤ 2 * C :=
            (norm_sub_le _ _).trans ((add_le_add (hz j) (norm_coxRiskMean_le hz _ i)).trans_eq
              (by ring))
          exact ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left hdz (norm_nonneg _))).trans_eq (by ring)
        have h2 : |(a j - avg a u) ^ 2 - V u| ≤ 4 * C ^ 2 * ‖v‖ ^ 2 := by
          rw [abs_le]; constructor <;> linarith [sq_nonneg (a j - avg a u), hsq_le j, hV_nn, hV_le]
        exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum_bdd.trans_eq ?_)
      rw [← Finset.sum_mul, sum_coxRiskWeight_eq_one, one_mul]
    have hmvt :=
      (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hV_deriv hV_bound
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have h10 : β₁ + (1 : ℝ) • h = β₂ := by dsimp only [h]; simp
    have h00 : β₁ + (0 : ℝ) • h = β₁ := by simp
    rw [Real.norm_eq_abs, hV_eq 1, hV_eq 0, h10, h00, Real.norm_of_nonneg (by norm_num),
      sub_zero, mul_one] at hmvt
    exact hmvt
  calc (N : ℝ)⁻¹ * |∑ i ∈ Finset.univ.filter fun i ↦ δ i = true, _|
      ≤ (N : ℝ)⁻¹ * ∑ _i ∈ Finset.univ.filter fun i ↦ δ i = true, (8 * C ^ 3 * ‖v‖ ^ 2 * ‖h‖) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ hterm i)) (inv_nonneg.mpr hN_pos.le)
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (8 * C ^ 3 * ‖v‖ ^ 2 * ‖h‖)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
          (by positivity)) (inv_nonneg.mpr hN_pos.le)
    _ = 8 * C ^ 3 * ‖v‖ ^ 2 * ‖h‖ := by
        have hmul := inv_mul_cancel_left₀ hN_pos.ne' (8 * C ^ 3 * ‖v‖ ^ 2 * ‖h‖)
        exact hmul

/-- Deterministic global concavity localization for the Cox partial log-likelihood: if the
normalized observed information at `β_star` is bounded below by `λ₀ > 0` on the unit sphere and the
normalized score norm at `β_star` is strictly less than `(exp (-2 C) * λ₀ / 4) * r` (`0 < r ≤ 1`),
then any `β_hat` with `ℓ(β_star) ≤ ℓ(β_hat)` satisfies `‖β_hat - β_star‖ < r`. -/
theorem norm_sub_lt_of_isMaxOn_coxPartialLogLikelihood {N : ℕ} (hN : 1 ≤ N)
    (t : Fin N → ℝ) (δ : Fin N → Bool) (z : Fin N → E) {C : ℝ} (hz : ∀ k, ‖z k‖ ≤ C)
    {β_star β_hat : E} {lam₀ r : ℝ} (hlam : 0 < lam₀) (hr : 0 < r) (hr1 : r ≤ 1)
    (hinfo : ∀ u : E, ‖u‖ = 1 → lam₀ ≤ (N : ℝ)⁻¹ * coxInfoQuadForm t δ z β_star u)
    (hscore : ‖(N : ℝ)⁻¹ • coxScore t δ z β_star‖ < (Real.exp (-(2 * C)) * lam₀ / 4) * r)
    (hmax : coxPartialLogLikelihood t δ z β_star ≤ coxPartialLogLikelihood t δ z β_hat) :
    ‖β_hat - β_star‖ < r := by
  by_contra hge; push Not at hge
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < ‖β_hat - β_star‖ := hr.trans_le hge
  let u : E := ‖β_hat - β_star‖⁻¹ • (β_hat - β_star)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_cancel₀ ht_pos.ne']
  let g : ℝ → ℝ := fun s ↦ (N : ℝ)⁻¹ * coxPartialLogLikelihood t δ z (β_star + s • u)
  let g' : ℝ → ℝ := fun s ↦ (N : ℝ)⁻¹ * inner ℝ (coxScore t δ z (β_star + s • u)) u
  have hg_ge : g 0 ≤ g r := by
    let lam : ℝ := r / ‖β_hat - β_star‖
    have hlam_mem : lam ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hr.le ht_pos.le, (div_le_one ht_pos).mpr hge⟩
    have hcomb_eq : (1 - lam) • β_star + lam • β_hat = β_star + r • u := by
      have hbeta : β_hat = β_star + ‖β_hat - β_star‖ • u := by
        dsimp only [u]; rw [smul_inv_smul₀ ht_pos.ne']; abel
      rw [hbeta, smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
      congr 2; dsimp only [lam]; field_simp [ht_pos.ne']
    have hconc := coxPartialLogLikelihood_combo_ge t δ z β_star β_hat hlam_mem
    rw [hcomb_eq] at hconc
    have h0 : coxPartialLogLikelihood t δ z β_star ≤
        (1 - lam) * coxPartialLogLikelihood t δ z β_star +
          lam * coxPartialLogLikelihood t δ z β_hat := by nlinarith [hlam_mem.1]
    have hle : coxPartialLogLikelihood t δ z β_star ≤
        coxPartialLogLikelihood t δ z (β_star + r • u) := h0.trans hconc
    simpa [g] using mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hN_pos.le)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have h0 : HasDerivAt (fun y : ℝ ↦ coxPartialLogLikelihood t δ z ((β_star + s • u) + y • u))
        (inner ℝ (coxScore t δ z (β_star + s • u)) u) (s - s) := by
      simpa using hasDerivAt_coxPartialLogLikelihood_line_zero t δ z (β_star + s • u) u
    have h1 := h0.comp_sub_const s s
    have h2 : (fun x : ℝ ↦ coxPartialLogLikelihood t δ z (β_star + s • u + (x - s) • u)) =
        fun x : ℝ ↦ coxPartialLogLikelihood t δ z (β_star + x • u) := by
      ext x; congr 1; module
    rw [h2] at h1
    exact h1.const_mul (N : ℝ)⁻¹
  have hg'_deriv : ∀ y : ℝ, HasDerivAt g'
      (-((N : ℝ)⁻¹ * coxInfoQuadForm t δ z (β_star + y • u) u)) y := fun y ↦ by
    simpa [g', mul_neg] using (hasDerivAt_inner_coxScore_line t δ z β_star u y).const_mul (N : ℝ)⁻¹
  set m₀ : ℝ := Real.exp (-(2 * C)) * lam₀
  have hphi1_anti : AntitoneOn (fun y ↦ g' y + m₀ * y) (Icc (0 : ℝ) r) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 r)
      (fun y _ ↦
        ((hg'_deriv y).add ((hasDerivAt_id y).const_mul m₀)).continuousAt.continuousWithinAt)
      (fun y _ ↦ ((hg'_deriv y).add
        (by simpa using (hasDerivAt_id y).const_mul m₀)).hasDerivWithinAt)
      fun y hy ↦ ?_
    have hy_mem : y ∈ Icc (0 : ℝ) r := interior_subset hy
    have hdist : ‖(β_star + y • u) - β_star‖ ≤ 1 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hy_mem.1, hu, mul_one]
      exact hy_mem.2.trans hr1
    have hcoer := coxInfoQuadForm_ge_of_mem_closedBall t δ z hz zero_le_one hdist u
    have hcoer' : m₀ ≤ (N : ℝ)⁻¹ * coxInfoQuadForm t δ z (β_star + y • u) u := by
      have h1 := mul_le_mul_of_nonneg_left hcoer (inv_nonneg.mpr hN_pos.le)
      have h2 := mul_le_mul_of_nonneg_left (hinfo u hu) (Real.exp_pos (-(2 * C))).le
      dsimp only [m₀]; linarith [show Real.exp (-(2 * 1 * C)) = Real.exp (-(2 * C)) by ring_nf]
    linarith
  have hg'_le : ∀ s ∈ Icc (0 : ℝ) r, g' s ≤ g' 0 - m₀ * s := fun s hs ↦ by
    have h := hphi1_anti (left_mem_Icc.mpr hr.le) hs hs.1; dsimp only at h; linarith
  have hphi2_deriv : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ ↦ g x - g' 0 * x + (m₀ / 2) * x ^ 2) (g' s - g' 0 + m₀ * s) s :=
    fun s ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ g' 0 * x) (g' 0) s := by
        simpa using (hasDerivAt_id s).const_mul (g' 0)
      have hsq : HasDerivAt (fun x : ℝ ↦ (m₀ / 2) * x ^ 2) (m₀ * s) s := by
        refine (((hasDerivAt_id s).pow 2).const_mul (m₀ / 2)).congr_deriv ?_
        dsimp only [id]; ring
      exact ((hg_deriv s).sub hlin).add hsq
  have hphi2_anti : AntitoneOn (fun s ↦ g s - g' 0 * s + (m₀ / 2) * s ^ 2) (Icc (0 : ℝ) r) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 r)
      (fun s _ ↦ (hphi2_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hphi2_deriv s).hasDerivWithinAt)
      fun s hs ↦ by linarith [hg'_le s (interior_subset hs)]
  have h2 := hphi2_anti (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  dsimp only at h2
  have hg'0_le : g' 0 ≤ ‖(N : ℝ)⁻¹ • coxScore t δ z β_star‖ := by
    have heq : g' 0 = inner ℝ ((N : ℝ)⁻¹ • coxScore t δ z β_star) u := by
      dsimp only [g']; rw [zero_smul, add_zero, real_inner_smul_left]
    rw [heq]
    exact (real_inner_le_norm _ _).trans_eq (by rw [hu, mul_one])
  have hstrict : g' 0 * r - (m₀ / 2) * r ^ 2 < 0 := by
    have h1 : g' 0 * r < (m₀ / 4) * r ^ 2 := by nlinarith
    have hm_pos : 0 < m₀ := mul_pos (Real.exp_pos _) hlam
    nlinarith [sq_pos_of_pos hr]
  linarith

/-- Existence of a global maximizer of `coxPartialLogLikelihood` inside `Metric.ball β_star r`
under finite-dimensionality and local coercivity + small score norm at `β_star`. -/
theorem exists_isMaxOn_coxPartialLogLikelihood [FiniteDimensional ℝ E] {N : ℕ} (hN : 1 ≤ N)
    (t : Fin N → ℝ) (δ : Fin N → Bool) (z : Fin N → E) {C : ℝ} (hz : ∀ k, ‖z k‖ ≤ C)
    {β_star : E} {lam₀ r : ℝ} (hlam : 0 < lam₀) (hr : 0 < r) (hr1 : r ≤ 1)
    (hinfo : ∀ u : E, ‖u‖ = 1 → lam₀ ≤ (N : ℝ)⁻¹ * coxInfoQuadForm t δ z β_star u)
    (hscore : ‖(N : ℝ)⁻¹ • coxScore t δ z β_star‖ < (Real.exp (-(2 * C)) * lam₀ / 4) * r) :
    ∃ β_hat : E, IsMaxOn (coxPartialLogLikelihood t δ z) Set.univ β_hat ∧
      ‖β_hat - β_star‖ < r := by
  have hcont_sum : ∀ (S : Finset (Fin N)) (f : Fin N → E → ℝ),
      (∀ j ∈ S, Continuous (f j)) → Continuous (fun β ↦ ∑ j ∈ S, f j β) := fun S f hf ↦ by
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  have hcont : Continuous (coxPartialLogLikelihood t δ z) := by
    have heq : coxPartialLogLikelihood t δ z = fun β ↦
        ∑ i ∈ Finset.univ.filter fun i ↦ δ i = true,
          (inner ℝ β (z i) - Real.log (∑ j ∈ coxRiskSet t i, Real.exp (inner ℝ β (z j)))) := by
      ext β; rw [coxPartialLogLikelihood_def]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [coxRiskSum_def]
    rw [heq]
    refine hcont_sum _ _ fun i _ ↦ (continuous_id.inner continuous_const).sub ?_
    refine Continuous.log (hcont_sum _ _ fun j _ ↦
      Real.continuous_exp.comp (continuous_id.inner continuous_const)) fun β ↦ ?_
    exact (coxRiskSum_def t z β i ▸ coxRiskSum_pos t z β i).ne'
  obtain ⟨β_hat, hmem, hmax_ball⟩ := (isCompact_closedBall β_star r).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hr.le) hcont.continuousOn
  have hge_star : coxPartialLogLikelihood t δ z β_star ≤ coxPartialLogLikelihood t δ z β_hat :=
    hmax_ball (Metric.mem_closedBall_self hr.le)
  have hlt_r : ‖β_hat - β_star‖ < r :=
    norm_sub_lt_of_isMaxOn_coxPartialLogLikelihood hN t δ z hz hlam hr hr1 hinfo hscore hge_star
  refine ⟨β_hat, fun β _ ↦ ?_, hlt_r⟩
  by_contra hgt; push Not at hgt
  have hgt' : coxPartialLogLikelihood t δ z β_hat < coxPartialLogLikelihood t δ z β :=
    not_le.mp hgt
  have hne : β ≠ β_hat := fun h ↦ (lt_irrefl _) (h ▸ hgt')
  have hpos : 0 < ‖β - β_hat‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let lam : ℝ := min (1 / 2) ((r - ‖β_hat - β_star‖) / (2 * ‖β - β_hat‖))
  have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hlam_le1 : lam ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let β_mid : E := (1 - lam) • β_hat + lam • β
  have hmid_mem : β_mid ∈ Metric.closedBall β_star r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : β_mid - β_star = (β_hat - β_star) + lam • (β - β_hat) := by
      dsimp only [β_mid]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hdiff]
    have hstep : lam * ‖β - β_hat‖ ≤ (r - ‖β_hat - β_star‖) / 2 := by
      have hle : lam ≤ (r - ‖β_hat - β_star‖) / (2 * ‖β - β_hat‖) := min_le_right _ _
      calc lam * ‖β - β_hat‖
          ≤ ((r - ‖β_hat - β_star‖) / (2 * ‖β - β_hat‖)) * ‖β - β_hat‖ :=
            mul_le_mul_of_nonneg_right hle hpos.le
        _ = (r - ‖β_hat - β_star‖) / 2 := by field_simp [hpos.ne']
    calc ‖(β_hat - β_star) + lam • (β - β_hat)‖
        ≤ ‖β_hat - β_star‖ + ‖lam • (β - β_hat)‖ := norm_add_le _ _
      _ = ‖β_hat - β_star‖ + lam * ‖β - β_hat‖ := by
          rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
      _ ≤ r := by linarith
  have hconc := coxPartialLogLikelihood_combo_ge t δ z β_hat β ⟨hlam_pos.le, hlam_le1⟩
  have hle_mid : coxPartialLogLikelihood t δ z β_mid ≤ coxPartialLogLikelihood t δ z β_hat :=
    hmax_ball hmid_mem
  nlinarith

end Papers.arxiv_2603_27718
