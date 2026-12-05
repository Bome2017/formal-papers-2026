module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyotishka Ray Choudhury, Kabir Aladin
   Verchand, Richard J. Samworth, Ashwin Pananjady, "Assumption-lean logistic regression with
   missing covariates", arXiv:2610.07292 (v1), https://arxiv.org/abs/2610.07292. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2610_07292.TwoPoint

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Two-Point Second Moments, Observed Likelihood Ratio, and Observed $\chi^2$-Divergence

Null and alternative second-moment matrices (including the $r = 0$ patch covariance), exact
observed-data likelihood ratio, conditional-expectation representation (`MeasureTheory.condExp`),
and observed Pearson $\chi^2$-divergence bounds (`arXiv:2610.07292v1`, Section 4.2.1, Appendix B.2,
Appendix B.4, and Appendix D.2).

## Main declarations

- `Papers.arxiv_2610_07292.secondMomentMatrix_twoPointCovariateLaw1_eq_of_two_le`,
  `Papers.arxiv_2610_07292.isCovariateLaw_twoPointCovariateLaw0`,
  `Papers.arxiv_2610_07292.isCovariateLaw_twoPointCovariateLaw1`,
  `Papers.arxiv_2610_07292.secondMomentMatrix_twoPointCovariateLaw1_zero_one`
- `Papers.arxiv_2610_07292.twoPointObservedLaw0`,
  `Papers.arxiv_2610_07292.twoPointObservedLaw1`,
  `Papers.arxiv_2610_07292.twoPointObsLikelihoodRatio`,
  `Papers.arxiv_2610_07292.twoPointObservedLaw1_eq_withDensity`,
  `Papers.arxiv_2610_07292.condExp_twoPointCompleteLikelihoodRatio_ae`,
  `Papers.arxiv_2610_07292.ae_twoPointObsLikelihoodRatio_eq_one_of_card_le`
- `Papers.arxiv_2610_07292.chiSqDiv_twoPointObservedLaw1_eq`,
  `Papers.arxiv_2610_07292.chiSqDiv_twoPointObservedLaw1_le`,
  `Papers.arxiv_2610_07292.exists_twoPointObserved_chiSqDiv_le`

## Source correspondence & errata

`main.tex` (`arXiv:2610.07292v1`): ,
, ,
, ,
. Errata: None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07292

open MeasureTheory ProbabilityTheory InformationTheory Set
open BooleanFunction (walshChar fourierCoeff DependsOnlyOn)
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_sq)
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix

/-- Single-sample observed-data space $(Y, M, Z)$ in ambient dimension $(2r + 1) + 1$. -/
abbrev TwoPointObs (r : ℕ) : Type :=
  Bool × (Fin ((2 * r + 1) + 1) → Bool) × EuclideanSpace ℝ (Fin ((2 * r + 1) + 1))
private abbrev LatentTriple (r : ℕ) : Type := Bool × Bool × (Fin (2 * r + 1) → Bool)
private abbrev ESpace (r : ℕ) : Type := EuclideanSpace ℝ (Fin ((2 * r + 1) + 1))

/-! ### Null and alternative second-moment matrices and $r = 0$ patch covariance -/

private lemma integral_boolSign_mul_biasedCubeMeasure {m : ℕ} (lam : ℝ) (j k : Fin m) :
    (∫ t, boolSign (t j) * boolSign (t k) ∂(biasedCubeMeasure m lam)) =
      if j = k then 1 else Real.tanh lam ^ 2 := by
  split_ifs with hjk
  · subst hjk; simp [← sq, boolSign_sq]
  · rw [show (fun t : Fin m → Bool ↦ boolSign (t j) * boolSign (t k)) = walshChar {j, k} by
      funext t; rw [BooleanFunction.walshChar_def, Finset.prod_pair hjk],
      integral_walshChar_biasedCubeMeasure, Finset.card_pair hjk]

/-- Auxiliary-block entries of `secondMomentMatrix (twoPointCovariateLaw0 r lam) id`. -/
theorem secondMomentMatrix_twoPointCovariateLaw0_castSucc (r : ℕ) (lam : ℝ)
    (j k : Fin (2 * r + 1)) :
    secondMomentMatrix (twoPointCovariateLaw0 r lam) id j.castSucc k.castSucc =
      (1 / (2 * (2 * r + 1 : ℝ))) * (if j = k then 1 else Real.tanh lam ^ 2) := by
  have hm_nn : (0 : ℝ) ≤ 2 * (2 * r + 1 : ℝ) := by positivity
  rw [secondMomentMatrix_apply]; dsimp only [id_eq]
  rw [twoPointCovariateLaw0_def,
    integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
  simp_rw [twoPointVec_castSucc, boolSign_twoPointLatentA, show ∀ p : LatentTriple r,
      (respSign p.1 * boolSign (p.2.2 j) / Real.sqrt (2 * (2 * r + 1 : ℝ))) *
        (respSign p.1 * boolSign (p.2.2 k) / Real.sqrt (2 * (2 * r + 1 : ℝ))) =
      (1 / (2 * (2 * r + 1 : ℝ))) * (1 : ℝ) * (boolSign (p.2.2 j) * boolSign (p.2.2 k)) from
    fun p ↦ by
      rw [div_mul_div_comm, ← sq (Real.sqrt _), Real.sq_sqrt hm_nn]
      linear_combination (boolSign (p.2.2 j) * boolSign (p.2.2 k) / (2 * (2 * r + 1 : ℝ))) *
        respSign_mul_self p.1]
  rw [integral_twoPointNullLatentLaw_prod r lam (fun _ ↦ 1 / (2 * (2 * r + 1 : ℝ)))
    (fun _ ↦ 1) (fun t ↦ boolSign (t j) * boolSign (t k)), integral_boolSign_mul_biasedCubeMeasure]
  simp only [integral_const, probReal_univ, one_smul, mul_one]
/-- Cross-block entries `(j.castSucc, Fin.last _)` of
`secondMomentMatrix (twoPointCovariateLaw0 r lam) id`. -/
theorem secondMomentMatrix_twoPointCovariateLaw0_castSucc_last (r : ℕ) (lam : ℝ)
    (j : Fin (2 * r + 1)) :
    secondMomentMatrix (twoPointCovariateLaw0 r lam) id j.castSucc (Fin.last (2 * r + 1)) = 0 := by
  let c : ℝ := 1 / (Real.sqrt (2 * (2 * r + 1 : ℝ)) * Real.sqrt 2)
  rw [secondMomentMatrix_apply]; dsimp only [id_eq]
  rw [twoPointCovariateLaw0_def,
    integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
    integral_twoPointNullLatentLaw_swapV]
  simp_rw [twoPointVec_castSucc, twoPointVec_last, boolSign_twoPointLatentA,
    respSign_twoPointLatentV, show ∀ q : LatentTriple r,
      (respSign q.2.1 * boolSign (q.2.2 j) / Real.sqrt (2 * (2 * r + 1 : ℝ))) *
        (respSign q.2.1 * respSign q.1 / Real.sqrt 2) =
      (c * respSign q.1) * (1 : ℝ) * boolSign (q.2.2 j) from fun q ↦ by
      rw [div_mul_div_comm]
      linear_combination c * respSign q.1 * boolSign (q.2.2 j) * respSign_mul_self q.2.1]
  rw [integral_twoPointNullLatentLaw_prod r lam (fun v ↦ c * respSign v) (fun _ ↦ 1)
    (fun t ↦ boolSign (t j)), integral_const_mul, integral_respSign_twoPointUnifBool]; ring
theorem secondMomentMatrix_twoPointCovariateLaw0_last_castSucc (r : ℕ) (lam : ℝ)
    (j : Fin (2 * r + 1)) :
    secondMomentMatrix (twoPointCovariateLaw0 r lam) id (Fin.last (2 * r + 1)) j.castSucc = 0 := by
  rw [← secondMomentMatrix_transpose, Matrix.transpose_apply,
    secondMomentMatrix_twoPointCovariateLaw0_castSucc_last]
/-- Last diagonal entry of `secondMomentMatrix (twoPointCovariateLaw0 r lam) id` equals `1 / 2`. -/
theorem secondMomentMatrix_twoPointCovariateLaw0_last (r : ℕ) (lam : ℝ) :
    secondMomentMatrix (twoPointCovariateLaw0 r lam) id
        (Fin.last (2 * r + 1)) (Fin.last (2 * r + 1)) = 1 / 2 := by
  rw [secondMomentMatrix_apply]; dsimp only [id_eq]
  rw [twoPointCovariateLaw0_def,
    integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
  simp_rw [twoPointVec_last, ← sq, div_pow, respSign_sq, Real.sq_sqrt zero_le_two]; simp

/-- Curvature lower bound $\mathbb{E}_0[X X^\top] \succeq \frac{1}{2 m \cosh^2 \lambda} I_{m+1}$. -/
theorem posSemidef_secondMomentMatrix_twoPointCovariateLaw0_sub (r : ℕ) (lam : ℝ) :
    (secondMomentMatrix (twoPointCovariateLaw0 r lam) id -
      (1 / (2 * (2 * r + 1 : ℝ) * Real.cosh lam ^ 2)) •
        (1 : Matrix (Fin ((2 * r + 1) + 1)) (Fin ((2 * r + 1) + 1)) ℝ)).PosSemidef := by
  let μ₀ : ℝ := 1 / (2 * (2 * r + 1 : ℝ) * Real.cosh lam ^ 2)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by
    ext i k; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, secondMomentMatrix_apply, id_eq, mul_comm,
      eq_comm], fun w ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
  rw [dotProduct, Fin.sum_univ_castSucc (n := 2 * r + 1),
    dotProduct, Fin.sum_univ_castSucc (n := 2 * r + 1)]
  have hcs (j : Fin (2 * r + 1)) : (secondMomentMatrix (twoPointCovariateLaw0 r lam) id *ᵥ w)
      j.castSucc = (1 / (2 * (2 * r + 1 : ℝ))) * ((1 - Real.tanh lam ^ 2) * w j.castSucc +
        Real.tanh lam ^ 2 * ∑ k : Fin (2 * r + 1), w k.castSucc) := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc (n := 2 * r + 1),
      secondMomentMatrix_twoPointCovariateLaw0_castSucc_last, zero_mul, add_zero]
    simp_rw [secondMomentMatrix_twoPointCovariateLaw0_castSucc, show ∀ k : Fin (2 * r + 1),
      1 / (2 * (2 * r + 1 : ℝ)) * (if j = k then 1 else Real.tanh lam ^ 2) * w k.castSucc =
        (1 / (2 * (2 * r + 1 : ℝ))) * ((1 - Real.tanh lam ^ 2) *
          (if j = k then w k.castSucc else 0) + Real.tanh lam ^ 2 * w k.castSucc) from
      fun _ ↦ by split_ifs <;> ring, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq Finset.univ j (fun k : Fin (2 * r + 1) ↦ w k.castSucc)]; simp
  have hlast : (secondMomentMatrix (twoPointCovariateLaw0 r lam) id *ᵥ w) (Fin.last (2 * r + 1)) =
      (1 / 2) * w (Fin.last (2 * r + 1)) := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc (n := 2 * r + 1),
      secondMomentMatrix_twoPointCovariateLaw0_last]
    simp_rw [secondMomentMatrix_twoPointCovariateLaw0_last_castSucc, zero_mul,
      Finset.sum_const_zero, zero_add]
  simp_rw [hcs, hlast, Real.one_sub_tanh_sq, show ∀ j : Fin (2 * r + 1), w j.castSucc *
      ((1 / (2 * (2 * r + 1 : ℝ))) * ((1 / Real.cosh lam ^ 2) * w j.castSucc +
        Real.tanh lam ^ 2 * ∑ k : Fin (2 * r + 1), w k.castSucc)) =
      μ₀ * (w j.castSucc * w j.castSucc) + ((1 / (2 * (2 * r + 1 : ℝ))) * Real.tanh lam ^ 2 *
        (∑ k : Fin (2 * r + 1), w k.castSucc)) * w j.castSucc from fun _ ↦ by
    dsimp [μ₀]; field_simp [(Real.cosh_pos lam).ne']]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
  have hμ : μ₀ ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one zero_lt_two
    (by nlinarith [Real.one_le_cosh lam, show (1 : ℝ) ≤ 2 * r + 1 by linarith])
  have hnn : 0 ≤ (1 / (2 * (2 * r + 1 : ℝ))) * Real.tanh lam ^ 2 *
      (∑ j : Fin (2 * r + 1), w j.castSucc) ^ 2 := by positivity
  nlinarith [sq_nonneg (w (Fin.last (2 * r + 1)))]
/-- Whenever $\mu \le \frac{1}{2 m \cosh^2 \lambda}$, `twoPointCovariateLaw0` lies in
$\mathcal{P}_\mu$. -/
theorem isCovariateLaw_twoPointCovariateLaw0 (r : ℕ) (lam : ℝ) {μ : ℝ}
    (hμ : μ ≤ 1 / (2 * (2 * r + 1 : ℝ) * Real.cosh lam ^ 2)) :
    IsCovariateLaw μ (twoPointCovariateLaw0 r lam) := by
  have hnorm : ∀ᵐ x ∂(twoPointCovariateLaw0 r lam), ‖x‖ ≤ 1 := by
    filter_upwards [ae_norm_twoPointCovariateLaw0_eq_one r lam] with _ hx; exact hx.le
  refine isCovariateLaw_of_forall_dotProduct_secondMomentMatrix hnorm fun v ↦ ?_
  have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (posSemidef_secondMomentMatrix_twoPointCovariateLaw0_sub r lam)).2 (WithLp.ofLp v)
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, EuclideanSpace.dotProduct_ofLp_self] at h0
  nlinarith [sq_nonneg ‖v‖]

private lemma integral_twoPointCovariateLaw1_eq_latent (r : ℕ) {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    {h : ESpace r → ℝ} (hh : Measurable h) : (∫ x, h x ∂(twoPointCovariateLaw1 r lam α)) =
      ∫ q, Real.exp (α * respSign q.1) *
        (Real.cosh α - respSign q.1 * Real.sinh α * dualWitnessJ r lam q.2.2) *
        h (twoPointVec r (twoPointLatentA q.2.1 q.2.2) (twoPointLatentV q.2.1 q.1))
        ∂(twoPointNullLatentLaw r lam) := by
  let _ := isProbabilityMeasure_twoPointCovariateLaw1 r hlam hα hJ
  have hfst : (twoPointCompleteLaw1 r lam α).map Prod.fst = twoPointCovariateLaw1 r lam α := by
    rw [twoPointCompleteLaw1_def, completeLaw_def]; exact Measure.fst_compProd _ _
  rw [← hfst, integral_map measurable_fst.aemeasurable hh.aestronglyMeasurable,
    integral_twoPointCompleteLaw1_eq r hlam hα hJ, twoPointCompleteLaw0_def,
    integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
    integral_twoPointNullLatentLaw_swapV]; simp_rw [twoPointCompleteLikelihoodRatio_latent]

private lemma integral_latent_likelihood_mul (r : ℕ) (lam α c : ℝ) (fv : Bool → ℝ)
    (ft : (Fin (2 * r + 1) → Bool) → ℝ) :
    (∫ q, Real.exp (α * respSign q.1) *
        (Real.cosh α - respSign q.1 * Real.sinh α * dualWitnessJ r lam q.2.2) *
        (c * fv q.1 * ft q.2.2) ∂(twoPointNullLatentLaw r lam)) =
      c * (Real.cosh α * (∫ v, Real.exp (α * respSign v) * fv v ∂twoPointUnifBool) *
          (∫ t, ft t ∂(biasedCubeMeasure (2 * r + 1) lam)) -
        Real.sinh α * (∫ v, respSign v * Real.exp (α * respSign v) * fv v ∂twoPointUnifBool) *
          (∫ t, ft t * dualWitnessJ r lam t ∂(biasedCubeMeasure (2 * r + 1) lam))) := by
  simp_rw [show ∀ q : LatentTriple r, Real.exp (α * respSign q.1) *
      (Real.cosh α - respSign q.1 * Real.sinh α * dualWitnessJ r lam q.2.2) *
      (c * fv q.1 * ft q.2.2) =
    (c * Real.cosh α * (Real.exp (α * respSign q.1) * fv q.1)) * (1 : ℝ) * ft q.2.2 -
      (c * Real.sinh α * (respSign q.1 * Real.exp (α * respSign q.1) * fv q.1)) * (1 : ℝ) *
        (ft q.2.2 * dualWitnessJ r lam q.2.2) from fun _ ↦ by ring]
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_twoPointNullLatentLaw_prod r lam
      (fun v ↦ c * Real.cosh α * (Real.exp (α * respSign v) * fv v)) (fun _ ↦ 1) ft,
    integral_twoPointNullLatentLaw_prod r lam
      (fun v ↦ c * Real.sinh α * (respSign v * Real.exp (α * respSign v) * fv v)) (fun _ ↦ 1)
      (fun t ↦ ft t * dualWitnessJ r lam t), integral_const_mul, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul, mul_one]; ring

/-- Last diagonal entry of `secondMomentMatrix (twoPointCovariateLaw1 r lam α) id` equals
`1 / 2`. -/
theorem secondMomentMatrix_twoPointCovariateLaw1_last (r : ℕ) {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) :
    secondMomentMatrix (twoPointCovariateLaw1 r lam α) id
        (Fin.last (2 * r + 1)) (Fin.last (2 * r + 1)) = 1 / 2 := by
  rw [secondMomentMatrix_apply]; dsimp only [id_eq]
  rw [integral_twoPointCovariateLaw1_eq_latent r hlam hα hJ (by fun_prop)]
  simp_rw [twoPointVec_last, ← sq, div_pow, respSign_sq, Real.sq_sqrt zero_le_two,
    integral_mul_const, integral_latent_likelihood_eq_one r hlam α, one_mul]
/-- Auxiliary diagonal entries of `secondMomentMatrix (twoPointCovariateLaw1 r lam α) id`. -/
theorem secondMomentMatrix_twoPointCovariateLaw1_castSucc_diag (r : ℕ) {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (j : Fin (2 * r + 1)) :
    secondMomentMatrix (twoPointCovariateLaw1 r lam α) id j.castSucc j.castSucc =
      1 / (2 * (2 * r + 1 : ℝ)) := by
  have hm_nn : (0 : ℝ) ≤ 2 * (2 * r + 1 : ℝ) := by positivity
  rw [secondMomentMatrix_apply]; dsimp only [id_eq]
  rw [integral_twoPointCovariateLaw1_eq_latent r hlam hα hJ (by fun_prop)]
  simp_rw [twoPointVec_castSucc, ← sq, div_pow, boolSign_sq, Real.sq_sqrt hm_nn,
    integral_mul_const, integral_latent_likelihood_eq_one r hlam α, one_mul]
/-- General cross-entry formula for `secondMomentMatrix (twoPointCovariateLaw1 r lam α) id`. -/
theorem secondMomentMatrix_twoPointCovariateLaw1_castSucc_last_eq (r : ℕ) {lam α : ℝ}
    (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (j : Fin (2 * r + 1)) :
    secondMomentMatrix (twoPointCovariateLaw1 r lam α) id j.castSucc (Fin.last (2 * r + 1)) =
      (1 / (Real.sqrt (2 * (2 * r + 1 : ℝ)) * Real.sqrt 2)) * Real.cosh α * Real.sinh α *
        ((∫ t, boolSign (t j) ∂(biasedCubeMeasure (2 * r + 1) lam)) -
          ∫ t, boolSign (t j) * dualWitnessJ r lam t ∂(biasedCubeMeasure (2 * r + 1) lam)) := by
  let c : ℝ := 1 / (Real.sqrt (2 * (2 * r + 1 : ℝ)) * Real.sqrt 2)
  rw [secondMomentMatrix_apply]; dsimp only [id_eq]
  rw [integral_twoPointCovariateLaw1_eq_latent r hlam hα hJ (by fun_prop)]
  simp_rw [show ∀ q : LatentTriple r,
      twoPointVec r (twoPointLatentA q.2.1 q.2.2) (twoPointLatentV q.2.1 q.1) j.castSucc *
        twoPointVec r (twoPointLatentA q.2.1 q.2.2) (twoPointLatentV q.2.1 q.1)
          (Fin.last (2 * r + 1)) = c * respSign q.1 * boolSign (q.2.2 j) from fun q ↦ by
    simp only [c, twoPointVec_castSucc, twoPointVec_last, boolSign_twoPointLatentA,
      respSign_twoPointLatentV, div_mul_div_comm]
    linear_combination c * respSign q.1 * boolSign (q.2.2 j) * respSign_mul_self q.2.1]
  rw [integral_latent_likelihood_mul r lam α c respSign (fun t ↦ boolSign (t j))]
  simp_rw [show ∀ v : Bool, Real.exp (α * respSign v) * respSign v =
      respSign v * Real.exp (α * respSign v) from fun _ ↦ mul_comm _ _,
    show ∀ v : Bool, respSign v * Real.exp (α * respSign v) * respSign v =
      Real.exp (α * respSign v) from fun v ↦ by
        linear_combination Real.exp (α * respSign v) * respSign_mul_self v,
    integral_respSign_mul_exp_twoPointUnifBool, integral_exp_mul_respSign_twoPointUnifBool]; ring

/-- For $2 \le r$ ($m \ge 5$), $P_{1, X}$ and $P_{0, X}$ have identical second-moment matrices. -/
theorem secondMomentMatrix_twoPointCovariateLaw1_eq_of_two_le {r : ℕ} (hr : 2 ≤ r) {lam α : ℝ}
    (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) :
    secondMomentMatrix (twoPointCovariateLaw1 r lam α) id =
      secondMomentMatrix (twoPointCovariateLaw0 r lam) id := by
  have hcs (j k : Fin (2 * r + 1)) :
      secondMomentMatrix (twoPointCovariateLaw1 r lam α) id j.castSucc k.castSucc =
        secondMomentMatrix (twoPointCovariateLaw0 r lam) id j.castSucc k.castSucc := by
    have hm_nn : (0 : ℝ) ≤ 2 * (2 * r + 1 : ℝ) := by positivity
    let c : ℝ := 1 / (2 * (2 * r + 1 : ℝ))
    rw [secondMomentMatrix_apply]; dsimp only [id_eq]
    rw [integral_twoPointCovariateLaw1_eq_latent r hlam hα hJ (by fun_prop),
      secondMomentMatrix_twoPointCovariateLaw0_castSucc]
    simp_rw [show ∀ q : LatentTriple r,
        twoPointVec r (twoPointLatentA q.2.1 q.2.2) (twoPointLatentV q.2.1 q.1) j.castSucc *
          twoPointVec r (twoPointLatentA q.2.1 q.2.2) (twoPointLatentV q.2.1 q.1) k.castSucc =
        c * (1 : ℝ) * (boolSign (q.2.2 j) * boolSign (q.2.2 k)) from fun q ↦ by
      rw [twoPointVec_castSucc, twoPointVec_castSucc, boolSign_twoPointLatentA,
        boolSign_twoPointLatentA, div_mul_div_comm, ← sq (Real.sqrt _), Real.sq_sqrt hm_nn]
      linear_combination c * boolSign (q.2.2 j) * boolSign (q.2.2 k) * respSign_mul_self q.2.1]
    rw [integral_latent_likelihood_mul r lam α c (fun _ ↦ 1)
      (fun t ↦ boolSign (t j) * boolSign (t k))]
    simp_rw [mul_one]
    rw [integral_exp_mul_respSign_twoPointUnifBool, integral_respSign_mul_exp_twoPointUnifBool,
      integral_mul_dualWitnessJ_of_dependsOnlyOn r hlam.ne' (S := {j, k})
        (g := fun t ↦ boolSign (t j) * boolSign (t k))
        ((Finset.card_insert_le j {k}).trans (by simpa using hr))
        (fun _ _ h ↦ by dsimp only; rw [h j (by simp), h k (by simp)]),
      integral_boolSign_mul_biasedCubeMeasure]
    linear_combination c * (if j = k then 1 else Real.tanh lam ^ 2) * Real.cosh_sq_sub_sinh_sq α
  have hcsl (j : Fin (2 * r + 1)) :
      secondMomentMatrix (twoPointCovariateLaw1 r lam α) id j.castSucc (Fin.last (2 * r + 1)) =
        0 := by
    rw [secondMomentMatrix_twoPointCovariateLaw1_castSucc_last_eq r hlam hα hJ j,
      integral_mul_dualWitnessJ_of_dependsOnlyOn r hlam.ne'
        (S := {j}) (by simp; omega) (fun _ _ h ↦ by rw [h j (by simp)]), sub_self, mul_zero]
  refine Matrix.ext fun i k ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> refine Fin.lastCases ?_ (fun l ↦ ?_) k
  · rw [secondMomentMatrix_twoPointCovariateLaw1_last r hlam hα hJ,
      secondMomentMatrix_twoPointCovariateLaw0_last]
  · rw [← secondMomentMatrix_transpose, Matrix.transpose_apply, hcsl l,
      secondMomentMatrix_twoPointCovariateLaw0_last_castSucc]
  · rw [hcsl j, secondMomentMatrix_twoPointCovariateLaw0_castSucc_last]
  · exact hcs j l
/-- For $2 \le r$ and $\mu \le \frac{1}{2 m \cosh^2 \lambda}$, `twoPointCovariateLaw1` lies in
$\mathcal{P}_\mu$. -/
theorem isCovariateLaw_twoPointCovariateLaw1 {r : ℕ} (hr : 2 ≤ r) {lam α μ : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (hμ : μ ≤ 1 / (2 * (2 * r + 1 : ℝ) * Real.cosh lam ^ 2)) :
    IsCovariateLaw μ (twoPointCovariateLaw1 r lam α) := by
  let _ := isProbabilityMeasure_twoPointCovariateLaw1 r hlam hα hJ
  refine ⟨inferInstance, by
    filter_upwards [ae_norm_twoPointCovariateLaw1_eq_one r lam α] with _ hx; exact hx.le, ?_⟩
  rw [secondMomentMatrix_twoPointCovariateLaw1_eq_of_two_le hr hlam hα hJ]
  exact (isCovariateLaw_twoPointCovariateLaw0 r lam hμ).secondMoment_ge

/-- At $r = 0$ ($m = 1$), $J_{0, \lambda}(t) = \sigma(t_0) / \tanh(\lambda)$. -/
theorem dualWitnessJ_zero (lam : ℝ) (t : Fin 1 → Bool) :
    dualWitnessJ 0 lam t = boolSign (t 0) / Real.tanh lam := by
  have hmaj : majorityCube 0 = walshChar ({0} : Finset (Fin 1)) := by
    funext u; rw [majorityCube_def, BooleanFunction.walshChar_def, Finset.prod_singleton,
      show (Finset.univ : Finset (Fin 1)) = {0} by ext i; simp [Fin.eq_zero i]]
    cases h : u 0 <;> simp [h]
  rw [dualWitnessJ_def, Finset.sum_eq_single ({0} : Finset (Fin 1)) (fun U hU hne ↦ absurd (by
      obtain ⟨_, hk⟩ := (Finset.mem_filter.mp hU).2
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
      ext j; simp [Fin.eq_zero j, Fin.eq_zero i ▸ hi]) hne)
    (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) hnot),
    hmaj, BooleanFunction.fourierCoeff_walshChar]
  simp [BooleanFunction.walshChar_def, div_eq_mul_inv, mul_comm]
/-- Entry `(0, 0)` of `secondMomentMatrix (twoPointCovariateLaw1 0 lam α) id` equals `1 / 2`. -/
theorem secondMomentMatrix_twoPointCovariateLaw1_zero_zero {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin 1 → Bool, α * |dualWitnessJ 0 lam t| ≤ 1 / 2) :
    secondMomentMatrix (twoPointCovariateLaw1 0 lam α) id 0 0 = 1 / 2 :=
  (secondMomentMatrix_twoPointCovariateLaw1_castSucc_diag 0 hlam hα hJ 0).trans (by norm_num)
/-- Entry `(1, 1)` of `secondMomentMatrix (twoPointCovariateLaw1 0 lam α) id` equals `1 / 2`. -/
theorem secondMomentMatrix_twoPointCovariateLaw1_one_one {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin 1 → Bool, α * |dualWitnessJ 0 lam t| ≤ 1 / 2) :
    secondMomentMatrix (twoPointCovariateLaw1 0 lam α) id 1 1 = 1 / 2 :=
  secondMomentMatrix_twoPointCovariateLaw1_last 0 hlam hα hJ
/-- Off-diagonal entry `(0, 1)` of `secondMomentMatrix (twoPointCovariateLaw1 0 lam α) id`. -/
theorem secondMomentMatrix_twoPointCovariateLaw1_zero_one {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin 1 → Bool, α * |dualWitnessJ 0 lam t| ≤ 1 / 2) :
    secondMomentMatrix (twoPointCovariateLaw1 0 lam α) id 0 1 =
      -(Real.sinh (2 * α) / (2 * Real.sinh (2 * lam))) := by
  change secondMomentMatrix (twoPointCovariateLaw1 0 lam α) id (0 : Fin 1).castSucc (Fin.last 1) = _
  rw [secondMomentMatrix_twoPointCovariateLaw1_castSucc_last_eq 0 hlam hα hJ 0,
    show (2 * (2 * (0 : ℕ) + 1 : ℝ)) = 2 by norm_num, Real.mul_self_sqrt zero_le_two,
    show (fun t : Fin 1 → Bool ↦ boolSign (t 0)) = walshChar {0} by
      funext t; rw [BooleanFunction.walshChar_def, Finset.prod_singleton],
    integral_walshChar_biasedCubeMeasure, Finset.card_singleton, pow_one]
  simp_rw [show ∀ t : Fin 1 → Bool, boolSign (t 0) * dualWitnessJ 0 lam t = 1 / Real.tanh lam from
    fun t ↦ by rw [dualWitnessJ_zero, mul_div_assoc', ← sq, boolSign_sq]]
  rw [integral_const, probReal_univ, one_smul, Real.sinh_two_mul α, Real.sinh_two_mul lam,
    Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.sinh_pos_iff.mpr hlam).ne', (Real.cosh_pos lam).ne']
  rw [show Real.sinh lam ^ 2 = Real.cosh lam ^ 2 - 1 by linarith [Real.cosh_sq_sub_sinh_sq lam]]
  ring
theorem secondMomentMatrix_twoPointCovariateLaw1_one_zero {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin 1 → Bool, α * |dualWitnessJ 0 lam t| ≤ 1 / 2) :
    secondMomentMatrix (twoPointCovariateLaw1 0 lam α) id 1 0 =
      -(Real.sinh (2 * α) / (2 * Real.sinh (2 * lam))) := by
  rw [← secondMomentMatrix_transpose, Matrix.transpose_apply,
    secondMomentMatrix_twoPointCovariateLaw1_zero_one hlam hα hJ]
/-- At $r = 0$ ($m = 1$), $\mathcal{W}_{1, \lambda, q} = q / \sinh^2(\lambda)$. -/
theorem missingMomentW_zero {lam q : ℝ} (hlam : lam ≠ 0) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    missingMomentW 0 lam q = q / Real.sinh lam ^ 2 := by
  rw [missingMomentW_eq_closed_form 0 hlam hq]
  simp only [zero_add, mul_zero, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self,
    Nat.cast_one, one_pow, mul_one, pow_one]; ring

/-! ### Observed-data laws and exact observed-data likelihood ratio -/

/-- Null single-sample observed-data distribution $Q_0$ under MCAR rate $q$. -/
noncomputable def twoPointObservedLaw0 (r : ℕ) (lam q : ℝ) : Measure (TwoPointObs r) :=
  observedLaw (twoPointCovariateLaw0 r lam) (twoPointTheta0 r lam) (fun _ ↦ q)
lemma twoPointObservedLaw0_def (r : ℕ) (lam q : ℝ) : twoPointObservedLaw0 r lam q =
    observedLaw (twoPointCovariateLaw0 r lam) (twoPointTheta0 r lam) (fun _ ↦ q) := rfl
instance instIsProbabilityMeasureTwoPointObservedLaw0 (r : ℕ) (lam q : ℝ) :
    IsProbabilityMeasure (twoPointObservedLaw0 r lam q) := by
  rw [twoPointObservedLaw0_def]; infer_instance
/-- Alternative single-sample observed-data distribution $Q_1$ under MCAR rate $q$. -/
noncomputable def twoPointObservedLaw1 (r : ℕ) (lam α q : ℝ) : Measure (TwoPointObs r) :=
  observedLaw (twoPointCovariateLaw1 r lam α) (twoPointTheta1 r lam α) (fun _ ↦ q)
lemma twoPointObservedLaw1_def (r : ℕ) (lam α q : ℝ) : twoPointObservedLaw1 r lam α q =
    observedLaw (twoPointCovariateLaw1 r lam α) (twoPointTheta1 r lam α) (fun _ ↦ q) := rfl
theorem isProbabilityMeasure_twoPointObservedLaw1 (r : ℕ) {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) (q : ℝ) :
    IsProbabilityMeasure (twoPointObservedLaw1 r lam α q) := by
  let _ := isProbabilityMeasure_twoPointCovariateLaw1 r hlam hα hJ
  rw [twoPointObservedLaw1_def]; infer_instance

private lemma prod_mcar_twoPointCompleteLaw0 (r : ℕ) (lam q : ℝ) :
    (twoPointCompleteLaw0 r lam).prod (mcarMaskMeasure (fun _ : Fin ((2 * r + 1) + 1) ↦ q)) =
      ((twoPointNullLatentLaw r lam).prod
        (mcarMaskMeasure (fun _ : Fin ((2 * r + 1) + 1) ↦ q))).map
        (Prod.map (fun p ↦ (twoPointVec r (twoPointLatentA p.1 p.2.2) p.2.1, p.1)) id) := by
  conv_lhs => rw [twoPointCompleteLaw0_def,
    ← Measure.map_id (μ := mcarMaskMeasure (fun _ : Fin ((2 * r + 1) + 1) ↦ q))]
  exact Measure.map_prod_map _ _ Measurable.of_discrete measurable_id
private lemma twoPointObservedLaw0_eq_map_latent (r : ℕ) (lam q : ℝ) :
    twoPointObservedLaw0 r lam q =
      ((twoPointNullLatentLaw r lam).prod
        (mcarMaskMeasure (fun _ : Fin ((2 * r + 1) + 1) ↦ q))).map (toObservation ∘
          Prod.map (fun p ↦ (twoPointVec r (twoPointLatentA p.1 p.2.2) p.2.1, p.1)) id) := by
  rw [twoPointObservedLaw0_def, observedLaw_def, ← twoPointCompleteLaw0_eq_completeLaw,
    observedLawOfComplete_def, prod_mcar_twoPointCompleteLaw0,
    Measure.map_map measurable_toObservation Measurable.of_discrete]
private lemma integrable_twoPointObservedLaw0 {r : ℕ} {lam q : ℝ} {f : TwoPointObs r → ℝ}
    (hf : Measurable f) : Integrable f (twoPointObservedLaw0 r lam q) := by
  rw [twoPointObservedLaw0_eq_map_latent]
  exact (integrable_map_measure hf.aestronglyMeasurable
    Measurable.of_discrete.aemeasurable).mpr Integrable.of_finite

/-- Coordinate-wise recovery of latent signs $T_j = Y A_j$ on observed coordinates from
$(Y, M, Z)$. -/
noncomputable def twoPointRecoverT (r : ℕ) (obs : TwoPointObs r) : Fin (2 * r + 1) → Bool :=
  fun j ↦ decide (respSign obs.1 * obs.2.2 j.castSucc < 0)
@[fun_prop] lemma measurable_twoPointRecoverT (r : ℕ) : Measurable (twoPointRecoverT r) := by
  rw [measurable_pi_iff]; intro j
  have hz : Measurable fun obs : TwoPointObs r ↦ respSign obs.1 * obs.2.2 j.castSucc :=
    ((Measurable.of_discrete : Measurable respSign).comp measurable_fst).mul
      (((measurable_pi_apply j.castSucc).comp
        (EuclideanSpace.equiv (Fin ((2 * r + 1) + 1)) ℝ).continuous.measurable).comp
        (measurable_snd.comp measurable_snd))
  rw [show (fun obs ↦ twoPointRecoverT r obs j) =
      fun obs ↦ if respSign obs.1 * obs.2.2 j.castSucc < 0 then true else false by
    funext obs; unfold twoPointRecoverT
    by_cases h : respSign obs.1 * obs.2.2 j.castSucc < 0 <;> simp [h]]
  exact Measurable.ite (measurableSet_lt hz measurable_const) measurable_const measurable_const

/-- Exact single-sample observed-data likelihood ratio $\widetilde{L}_\alpha(Y, M, Z)$. -/
noncomputable def twoPointObsLikelihoodRatio (r : ℕ) (lam α : ℝ) (obs : TwoPointObs r) : ℝ :=
  let E := biasedCondExpect lam (Finset.univ.filter fun j ↦ obs.2.1 j.castSucc)
    (dualWitnessJ r lam) (twoPointRecoverT r obs)
  let vSign := respSign obs.1 * Real.sqrt 2 * obs.2.2 (Fin.last (2 * r + 1))
  if obs.2.1 (Fin.last (2 * r + 1)) then
    Real.exp (α * vSign) * (Real.cosh α - vSign * Real.sinh α * E)
  else Real.cosh α ^ 2 - Real.sinh α ^ 2 * E
lemma twoPointObsLikelihoodRatio_def (r : ℕ) (lam α : ℝ) (obs : TwoPointObs r) :
    twoPointObsLikelihoodRatio r lam α obs =
      (let E := biasedCondExpect lam (Finset.univ.filter fun j ↦ obs.2.1 j.castSucc)
         (dualWitnessJ r lam) (twoPointRecoverT r obs)
       let vSign := respSign obs.1 * Real.sqrt 2 * obs.2.2 (Fin.last (2 * r + 1))
       if obs.2.1 (Fin.last (2 * r + 1)) then
         Real.exp (α * vSign) * (Real.cosh α - vSign * Real.sinh α * E)
       else Real.cosh α ^ 2 - Real.sinh α ^ 2 * E) := rfl

private lemma measurable_of_finite_dom {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Finite β] [MeasurableSingletonClass β] {g : α → β} (hg : Measurable g) (F : β → ℝ) :
    Measurable (fun a ↦ F (g a)) := by
  cases nonempty_fintype β
  rw [show (fun a ↦ F (g a)) = fun a ↦ ∑ b : β, Set.indicator {b} (fun _ ↦ F b) (g a) by
    funext a; rw [Finset.sum_eq_single (g a) (fun b _ hb ↦ by simp [hb.symm]) (by simp)]; simp]
  exact Finset.measurable_sum _ fun b _ ↦
    (measurable_const.indicator (measurableSet_singleton b)).comp hg
@[fun_prop] lemma measurable_twoPointObsLikelihoodRatio (r : ℕ) (lam α : ℝ) :
    Measurable (twoPointObsLikelihoodRatio r lam α) := by
  unfold twoPointObsLikelihoodRatio
  have hm : Measurable fun obs : TwoPointObs r ↦ obs.2.1 := measurable_fst.comp measurable_snd
  have hv : Measurable fun obs : TwoPointObs r ↦
      respSign obs.1 * Real.sqrt 2 * obs.2.2 (Fin.last (2 * r + 1)) :=
    (((Measurable.of_discrete : Measurable respSign).comp measurable_fst).mul_const _).mul
      (((measurable_pi_apply (Fin.last (2 * r + 1))).comp
        (EuclideanSpace.equiv (Fin ((2 * r + 1) + 1)) ℝ).continuous.measurable).comp
        (measurable_snd.comp measurable_snd))
  have hcond := measurable_of_finite_dom (hm.prodMk (measurable_twoPointRecoverT r))
    (fun p ↦ biasedCondExpect lam (Finset.univ.filter fun j ↦ p.1 j.castSucc)
      (dualWitnessJ r lam) p.2)
  exact Measurable.ite ((measurableSet_singleton true).preimage ((measurable_pi_apply _).comp hm))
    ((Real.continuous_exp.measurable.comp (measurable_const.mul hv)).mul
      (measurable_const.sub ((hv.mul_const _).mul hcond)))
    (measurable_const.sub (measurable_const.mul hcond))

private lemma twoPointObsLikelihoodRatio_toObservation (r : ℕ) (lam α : ℝ)
    (y b : Bool) (t : Fin (2 * r + 1) → Bool) (m : Fin ((2 * r + 1) + 1) → Bool) :
    twoPointObsLikelihoodRatio r lam α
        (toObservation ((twoPointVec r (twoPointLatentA y t) b, y), m)) =
      if m (Fin.last (2 * r + 1)) then Real.exp (α * respSign (twoPointLatentV y b)) *
        (Real.cosh α - respSign (twoPointLatentV y b) * Real.sinh α *
          biasedCondExpect lam (Finset.univ.filter fun j ↦ m j.castSucc) (dualWitnessJ r lam) t)
      else Real.cosh α ^ 2 - Real.sinh α ^ 2 *
        biasedCondExpect lam (Finset.univ.filter fun j ↦ m j.castSucc) (dualWitnessJ r lam) t := by
  rw [toObservation_def, twoPointObsLikelihoodRatio_def]; dsimp only
  have hrec : ∀ j ∈ (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ m j.castSucc),
      twoPointRecoverT r (y, m, maskVec m (twoPointVec r (twoPointLatentA y t) b)) j = t j := by
    intro j hj; unfold twoPointRecoverT
    simp only [maskVec_apply, (Finset.mem_filter.mp hj).2, ↓reduceIte, twoPointVec_castSucc,
      boolSign_twoPointLatentA]
    have hs : (0 : ℝ) < Real.sqrt (2 * (2 * r + 1 : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    rw [show respSign y * (respSign y * boolSign (t j) / Real.sqrt (2 * (2 * r + 1 : ℝ))) =
        boolSign (t j) / Real.sqrt (2 * (2 * r + 1 : ℝ)) by
      linear_combination (boolSign (t j) / Real.sqrt (2 * (2 * r + 1 : ℝ))) * respSign_mul_self y]
    cases t j
    · rw [boolSign_false, decide_eq_false_iff_not, not_lt]; exact div_nonneg zero_le_one hs.le
    · rw [boolSign_true, decide_eq_true_eq]; exact div_neg_of_neg_of_pos (by norm_num) hs
  rw [biasedCondExpect_congr_on lam _ (dualWitnessJ r lam) hrec]; split_ifs with hm_last
  · simp only [maskVec_apply, hm_last, ↓reduceIte, twoPointVec_last, respSign_twoPointLatentV]
    rw [show respSign y * Real.sqrt 2 * (respSign b / Real.sqrt 2) = respSign y * respSign b by
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']]
  · rfl

private lemma twoPointObsLikelihoodRatio_toObservation_nonneg (r : ℕ) {lam α : ℝ} (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (y b : Bool) (t : Fin (2 * r + 1) → Bool) (m : Fin ((2 * r + 1) + 1) → Bool) :
    0 ≤ twoPointObsLikelihoodRatio r lam α
        (toObservation ((twoPointVec r (twoPointLatentA y t) b, y), m)) := by
  rw [twoPointObsLikelihoodRatio_toObservation]
  have hpos_F (v : Bool) : 0 ≤ Real.cosh α - respSign v * Real.sinh α *
      biasedCondExpect lam (Finset.univ.filter fun j ↦ m j.castSucc) (dualWitnessJ r lam) t := by
    rw [biasedCondExpect_def, show Real.cosh α - respSign v * Real.sinh α *
        (∫ u, dualWitnessJ r lam (fun j ↦
          if j ∈ Finset.univ.filter (fun j ↦ m j.castSucc) then t j else u j)
          ∂(biasedCubeMeasure (2 * r + 1) lam)) =
        ∫ u, twoPointFactorF r lam α (fun j ↦
          if j ∈ Finset.univ.filter (fun j ↦ m j.castSucc) then t j else u j) v
          ∂(biasedCubeMeasure (2 * r + 1) lam) by
      simp_rw [twoPointFactorF_def]
      rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul]
      simp [integral_const, probReal_univ]]
    exact integral_nonneg fun _ ↦ (twoPointFactorF_pos r hα hJ _ v).le
  split_ifs
  · exact mul_nonneg (Real.exp_pos _).le (hpos_F (twoPointLatentV y b))
  · have ht := hpos_F true; rw [respSign_true, one_mul] at ht
    have hcs : 0 ≤ Real.cosh α - Real.sinh α := (Real.cosh_sub_sinh α).symm ▸ (Real.exp_pos _).le
    nlinarith [Real.sinh_nonneg_iff.mpr hα, Real.cosh_pos α]

private lemma integral_latent_likelihood_mul_obs_eq (r : ℕ) (lam α : ℝ)
    (m : Fin ((2 * r + 1) + 1) → Bool) (g : TwoPointObs r → ℝ) :
    (∫ q, Real.exp (α * respSign q.1) *
        (Real.cosh α - respSign q.1 * Real.sinh α * dualWitnessJ r lam q.2.2) *
        g (toObservation ((twoPointVec r (twoPointLatentA q.2.1 q.2.2)
          (twoPointLatentV q.2.1 q.1), q.2.1), m)) ∂(twoPointNullLatentLaw r lam)) =
      ∫ q, twoPointObsLikelihoodRatio r lam α
          (toObservation ((twoPointVec r (twoPointLatentA q.2.1 q.2.2)
            (twoPointLatentV q.2.1 q.1), q.2.1), m)) *
        g (toObservation ((twoPointVec r (twoPointLatentA q.2.1 q.2.2)
          (twoPointLatentV q.2.1 q.1), q.2.1), m)) ∂(twoPointNullLatentLaw r lam) := by
  let obsOf (v y : Bool) (t : Fin (2 * r + 1) → Bool) :=
    toObservation ((twoPointVec r (twoPointLatentA y t) (twoPointLatentV y v), y), m)
  have hdep (v y : Bool) :
      DependsOnlyOn (Finset.univ.filter fun j ↦ m j.castSucc) (fun t ↦ g (obsOf v y t)) :=
    fun t₁ t₂ ht ↦ by
      dsimp only; congr 1; simp only [obsOf, toObservation_def, Prod.mk.injEq, true_and]
      ext i; refine Fin.lastCases (by simp [twoPointVec_last]) (fun j ↦ ?_) i
      by_cases hmj : m j.castSucc <;>
        [simp [maskVec_apply, hmj, twoPointVec_castSucc, twoPointLatentA_apply,
          ht j (by simp [hmj])]; simp [maskVec_apply, hmj]]
  have hiter (F : LatentTriple r → ℝ) : (∫ q, F q ∂(twoPointNullLatentLaw r lam)) =
      ∫ v, (∫ y, (∫ t, F (v, y, t) ∂(biasedCubeMeasure (2 * r + 1) lam))
        ∂twoPointUnifBool) ∂twoPointUnifBool := by
    rw [twoPointNullLatentLaw_def, integral_prod _ Integrable.of_finite]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ integral_prod _ Integrable.of_finite)
  have ht_int (v y : Bool) :
      (∫ t, Real.exp (α * respSign v) *
          (Real.cosh α - respSign v * Real.sinh α * dualWitnessJ r lam t) * g (obsOf v y t)
        ∂(biasedCubeMeasure (2 * r + 1) lam)) =
      ∫ t, Real.exp (α * respSign v) * (Real.cosh α - respSign v * Real.sinh α *
          biasedCondExpect lam (Finset.univ.filter fun j ↦ m j.castSucc) (dualWitnessJ r lam) t) *
        g (obsOf v y t) ∂(biasedCubeMeasure (2 * r + 1) lam) := by
    simp_rw [show ∀ (w : ℝ) (t : Fin (2 * r + 1) → Bool), Real.exp (α * respSign v) *
        (Real.cosh α - respSign v * Real.sinh α * w) * g (obsOf v y t) =
        (Real.exp (α * respSign v) * Real.cosh α) * g (obsOf v y t) -
          (Real.exp (α * respSign v) * respSign v * Real.sinh α) * (g (obsOf v y t) * w)
        from fun _ _ ↦ by ring,
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_mul_biasedCondExpect_of_dependsOnlyOn lam _ (hdep v y)]
  rw [hiter, hiter]; dsimp only
  simp_rw [twoPointObsLikelihoodRatio_toObservation, twoPointLatentV_involutive,
    show ∀ v y t, toObservation ((twoPointVec r (twoPointLatentA y t)
      (twoPointLatentV y v), y), m) = obsOf v y t from fun _ _ _ ↦ rfl, ht_int]
  cases hd : m (Fin.last (2 * r + 1))
  · have hindep_v (v y : Bool) (t : Fin (2 * r + 1) → Bool) : obsOf v y t = obsOf false y t := by
      simp only [obsOf, toObservation_def, Prod.mk.injEq, true_and]
      ext i; refine Fin.lastCases (by simp [maskVec_apply, hd]) (fun _ ↦ ?_) i
      simp [maskVec_apply, twoPointVec_castSucc]
    simp_rw [Bool.false_eq_true, ite_false, hindep_v,
      show ∀ v y t, Real.exp (α * respSign v) * (Real.cosh α - respSign v * Real.sinh α *
          biasedCondExpect lam (Finset.univ.filter fun j ↦ m j.castSucc) (dualWitnessJ r lam) t) *
        g (obsOf false y t) = (Real.cosh α * Real.exp (α * respSign v)) * g (obsOf false y t) -
          (Real.sinh α * (respSign v * Real.exp (α * respSign v))) * (g (obsOf false y t) *
            biasedCondExpect lam (Finset.univ.filter fun j ↦ m j.castSucc) (dualWitnessJ r lam) t)
        from fun _ _ _ ↦ by ring,
      show ∀ y t, (Real.cosh α ^ 2 - Real.sinh α ^ 2 *
          biasedCondExpect lam (Finset.univ.filter fun j ↦ m j.castSucc) (dualWitnessJ r lam) t) *
        g (obsOf false y t) = Real.cosh α ^ 2 * g (obsOf false y t) - Real.sinh α ^ 2 *
          (g (obsOf false y t) *
            biasedCondExpect lam (Finset.univ.filter fun j ↦ m j.castSucc) (dualWitnessJ r lam) t)
        from fun _ _ ↦ by ring,
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul]
    rw [integral_mul_const, integral_mul_const, integral_const_mul, integral_const_mul,
      integral_exp_mul_respSign_twoPointUnifBool, integral_respSign_mul_exp_twoPointUnifBool,
      integral_const, integral_const, probReal_univ, one_smul, one_smul]; ring
  · simp_rw [ite_true]

/-- Tower and Radon–Nikodym integral characterization for `twoPointObservedLaw1`. -/
theorem integral_twoPointObservedLaw1_eq (r : ℕ) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) (q : ℝ)
    {g : TwoPointObs r → ℝ} (hg : Measurable g) (hbdd : ∃ C, ∀ obs, ‖g obs‖ ≤ C) :
    (∫ obs, g obs ∂(twoPointObservedLaw1 r lam α q)) =
        (∫ w, twoPointCompleteLikelihoodRatio r lam α w.1 * g (toObservation w)
          ∂((twoPointCompleteLaw0 r lam).prod (mcarMaskMeasure (fun _ ↦ q)))) ∧
      (∫ w, twoPointCompleteLikelihoodRatio r lam α w.1 * g (toObservation w)
          ∂((twoPointCompleteLaw0 r lam).prod (mcarMaskMeasure (fun _ ↦ q)))) =
        ∫ obs, twoPointObsLikelihoodRatio r lam α obs * g obs ∂(twoPointObservedLaw0 r lam q) := by
  let _ := isProbabilityMeasure_twoPointCovariateLaw1 r hlam hα hJ
  let _ : IsProbabilityMeasure (twoPointCompleteLaw1 r lam α) := by
    rw [twoPointCompleteLaw1_def]; infer_instance
  let P_M := mcarMaskMeasure (fun _ : Fin ((2 * r + 1) + 1) ↦ q); obtain ⟨C, hC⟩ := hbdd
  have hint1 : Integrable (fun w ↦ g (toObservation w)) ((twoPointCompleteLaw1 r lam α).prod P_M) :=
    Integrable.of_bound (hg.comp measurable_toObservation).aestronglyMeasurable C
      (ae_of_all _ fun w ↦ hC (toObservation w))
  have hint0 : Integrable (fun w : (ESpace r × Bool) × (Fin ((2 * r + 1) + 1) → Bool) ↦
      twoPointCompleteLikelihoodRatio r lam α w.1 * g (toObservation w))
      ((twoPointCompleteLaw0 r lam).prod P_M) := by
    rw [prod_mcar_twoPointCompleteLaw0]
    exact (integrable_map_measure (by fun_prop) Measurable.of_discrete.aemeasurable).mpr
      Integrable.of_finite
  refine ⟨?_, ?_⟩
  · rw [twoPointObservedLaw1_def, observedLaw_def, ← twoPointCompleteLaw1_def,
      observedLawOfComplete_def,
      integral_map measurable_toObservation.aemeasurable hg.aestronglyMeasurable,
      integral_prod _ hint1, integral_twoPointCompleteLaw1_eq r hlam hα hJ, integral_prod _ hint0]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ (integral_const_mul _ _).symm)
  · rw [twoPointObservedLaw0_eq_map_latent, prod_mcar_twoPointCompleteLaw0,
      integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
      integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
      integral_prod_symm _ Integrable.of_finite, integral_prod_symm _ Integrable.of_finite]
    refine integral_congr_ae (ae_of_all _ fun m ↦ ?_)
    dsimp only [Prod.map_apply, Function.comp_apply, id_eq]
    rw [integral_twoPointNullLatentLaw_swapV,
      integral_twoPointNullLatentLaw_swapV r lam (fun p ↦ twoPointObsLikelihoodRatio r lam α _ * _)]
    simp_rw [twoPointCompleteLikelihoodRatio_latent]
    exact integral_latent_likelihood_mul_obs_eq r lam α m g

/-- Almost-everywhere nonnegativity of `twoPointObsLikelihoodRatio` on `twoPointObservedLaw0`. -/
lemma ae_nonneg_twoPointObsLikelihoodRatio (r : ℕ) {lam α : ℝ} (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) (q : ℝ) :
    ∀ᵐ obs ∂(twoPointObservedLaw0 r lam q), 0 ≤ twoPointObsLikelihoodRatio r lam α obs := by
  rw [twoPointObservedLaw0_eq_map_latent, ae_map_iff Measurable.of_discrete.aemeasurable
    (measurableSet_le measurable_const (measurable_twoPointObsLikelihoodRatio r lam α))]
  exact ae_of_all _ fun ⟨⟨y, b, t⟩, m⟩ ↦
    twoPointObsLikelihoodRatio_toObservation_nonneg r hα hJ y b t m
/-- Exact `withDensity` representation $Q_1 = Q_0.\mathrm{withDensity}(\widetilde{L}_\alpha)$. -/
theorem twoPointObservedLaw1_eq_withDensity (r : ℕ) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) (q : ℝ) :
    twoPointObservedLaw1 r lam α q = (twoPointObservedLaw0 r lam q).withDensity
      (fun obs ↦ ENNReal.ofReal (twoPointObsLikelihoodRatio r lam α obs)) := by
  let _ := isProbabilityMeasure_twoPointObservedLaw1 r hlam hα hJ q
  refine Measure.ext fun s hs ↦ ?_
  have htower := integral_twoPointObservedLaw1_eq (g := s.indicator (1 : TwoPointObs r → ℝ))
    r hlam hα hJ q ((measurable_const : Measurable (1 : TwoPointObs r → ℝ)).indicator hs)
    ⟨1, fun obs ↦ by by_cases h : obs ∈ s <;> simp [h]⟩
  have heq_int := htower.1.trans htower.2; rw [integral_indicator_one hs] at heq_int
  have hnn : ∀ᵐ obs ∂(twoPointObservedLaw0 r lam q),
      0 ≤ twoPointObsLikelihoodRatio r lam α obs * s.indicator (1 : TwoPointObs r → ℝ) obs := by
    filter_upwards [ae_nonneg_twoPointObsLikelihoodRatio r hα hJ q] with obs hobs
    exact mul_nonneg hobs (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) obs)
  have hint_ind : Integrable
      (fun obs ↦ twoPointObsLikelihoodRatio r lam α obs * s.indicator (1 : TwoPointObs r → ℝ) obs)
      (twoPointObservedLaw0 r lam q) :=
    ((integrable_twoPointObservedLaw0 (measurable_twoPointObsLikelihoodRatio r lam α)).indicator
      hs).congr (ae_of_all _ fun obs ↦ by by_cases h : obs ∈ s <;> simp [h])
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_congr (fun obs ↦ by
      by_cases hobs : obs ∈ s <;> simp [hobs] :
      ∀ obs, s.indicator (fun obs ↦ ENNReal.ofReal (twoPointObsLikelihoodRatio r lam α obs)) obs =
        ENNReal.ofReal (twoPointObsLikelihoodRatio r lam α obs *
          s.indicator (1 : TwoPointObs r → ℝ) obs)),
    ← ofReal_integral_eq_lintegral_ofReal hint_ind hnn, ← heq_int,
    ofReal_measureReal (measure_ne_top _ _)]
/-- Absolute continuity $Q_1 \ll Q_0$ of the observed-data laws. -/
theorem twoPointObservedLaw1_absolutelyContinuous (r : ℕ) {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) (q : ℝ) :
    twoPointObservedLaw1 r lam α q ≪ twoPointObservedLaw0 r lam q := by
  rw [twoPointObservedLaw1_eq_withDensity r hlam hα hJ q]
  exact withDensity_absolutelyContinuous _ _
/-- Almost-everywhere evaluation of $\mathrm{d}Q_1 / \mathrm{d}Q_0 = \widetilde{L}_\alpha$. -/
theorem rnDeriv_twoPointObservedLaw1_ae (r : ℕ) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) (q : ℝ) :
    (twoPointObservedLaw1 r lam α q).rnDeriv (twoPointObservedLaw0 r lam q) =ᵐ[
      twoPointObservedLaw0 r lam q]
      fun obs ↦ ENNReal.ofReal (twoPointObsLikelihoodRatio r lam α obs) := by
  rw [twoPointObservedLaw1_eq_withDensity r hlam hα hJ q]
  exact Measure.rnDeriv_withDensity (twoPointObservedLaw0 r lam q)
    (measurable_twoPointObsLikelihoodRatio r lam α).ennreal_ofReal
/-- Claim 5: on the latent complete-plus-mask
product space $(\mathbb{P}_0 \otimes \mathbb{P}_M)$, the conditional expectation of the
complete-data likelihood ratio $L_\alpha(X, Y)$ with respect to the observed $\sigma$-algebra
$\mathcal{O} = \sigma(\mathrm{toObservation})$ agrees almost surely with
$\widetilde{L}_\alpha \circ \mathrm{toObservation}$ and with
$(\mathrm{d}Q_1 / \mathrm{d}Q_0).\mathrm{toReal} \circ \mathrm{toObservation}$. -/
theorem condExp_twoPointCompleteLikelihoodRatio_ae (r : ℕ) {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (q : ℝ) :
    let μ₀ := (twoPointCompleteLaw0 r lam).prod
      (mcarMaskMeasure (fun _ : Fin ((2 * r + 1) + 1) ↦ q))
    let mObs := MeasurableSpace.comap (toObservation (d := (2 * r + 1) + 1)) inferInstance
    μ₀[fun w ↦ twoPointCompleteLikelihoodRatio r lam α w.1 | mObs] =ᵐ[μ₀]
        (fun w ↦ twoPointObsLikelihoodRatio r lam α (toObservation w)) ∧
      ∀ᵐ w ∂μ₀,
        ((twoPointObservedLaw1 r lam α q).rnDeriv
          (twoPointObservedLaw0 r lam q) (toObservation w)).toReal =
          μ₀[fun w' ↦ twoPointCompleteLikelihoodRatio r lam α w'.1 | mObs] w := by
  dsimp only
  set μ₀ := (twoPointCompleteLaw0 r lam).prod
    (mcarMaskMeasure (fun _ : Fin ((2 * r + 1) + 1) ↦ q))
  have hm : MeasurableSpace.comap (toObservation (d := (2 * r + 1) + 1)) inferInstance ≤ _ :=
    measurable_toObservation.comap_le
  have hmap_μ₀ : twoPointObservedLaw0 r lam q = μ₀.map toObservation := by
    rw [twoPointObservedLaw0_def, observedLaw_def, ← twoPointCompleteLaw0_eq_completeLaw,
      observedLawOfComplete_def]
  have hf_int : Integrable (fun w ↦ twoPointCompleteLikelihoodRatio r lam α w.1) μ₀ := by
    dsimp only [μ₀]; rw [prod_mcar_twoPointCompleteLaw0]
    exact (integrable_map_measure
      (((measurable_twoPointCompleteLikelihoodRatio r lam α).comp
        measurable_fst).aestronglyMeasurable)
      Measurable.of_discrete.aemeasurable).mpr Integrable.of_finite
  have hg_int : Integrable (fun w ↦ twoPointObsLikelihoodRatio r lam α (toObservation w)) μ₀ := by
    dsimp only [μ₀]; rw [prod_mcar_twoPointCompleteLaw0]
    exact (integrable_map_measure
      (((measurable_twoPointObsLikelihoodRatio r lam α).comp
        measurable_toObservation).aestronglyMeasurable)
      Measurable.of_discrete.aemeasurable).mpr Integrable.of_finite
  have hg_meas : AEStronglyMeasurable[MeasurableSpace.comap
      (toObservation (d := (2 * r + 1) + 1)) inferInstance]
      (fun w ↦ twoPointObsLikelihoodRatio r lam α (toObservation w)) μ₀ :=
    ((measurable_twoPointObsLikelihoodRatio r lam α).comp
      (comap_measurable toObservation)).stronglyMeasurable.aestronglyMeasurable
  have hce : (fun w ↦ twoPointObsLikelihoodRatio r lam α (toObservation w)) =ᵐ[μ₀]
      μ₀[fun w ↦ twoPointCompleteLikelihoodRatio r lam α w.1 |
        MeasurableSpace.comap (toObservation (d := (2 * r + 1) + 1)) inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
      (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_meas
    obtain ⟨t, ht, rfl⟩ := hs
    have hs_meas : MeasurableSet (toObservation ⁻¹' t) := ht.preimage measurable_toObservation
    have htower := (integral_twoPointObservedLaw1_eq (g := t.indicator (1 : TwoPointObs r → ℝ))
      r hlam hα hJ q ((measurable_const : Measurable (1 : TwoPointObs r → ℝ)).indicator ht)
      ⟨1, fun obs ↦ by by_cases h : obs ∈ t <;> simp [h]⟩).2
    have h_ind_f : (∫ w in toObservation ⁻¹' t,
          twoPointCompleteLikelihoodRatio r lam α w.1 ∂μ₀) =
        ∫ w, twoPointCompleteLikelihoodRatio r lam α w.1 *
          t.indicator (1 : TwoPointObs r → ℝ) (toObservation w) ∂μ₀ := by
      rw [← integral_indicator hs_meas]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      by_cases hw : toObservation w ∈ t <;> simp [hw]
    have h_ind_g : (∫ w in toObservation ⁻¹' t,
          twoPointObsLikelihoodRatio r lam α (toObservation w) ∂μ₀) =
        ∫ obs, twoPointObsLikelihoodRatio r lam α obs *
          t.indicator (1 : TwoPointObs r → ℝ) obs ∂(twoPointObservedLaw0 r lam q) := by
      have hmeas_ind : Measurable fun obs : TwoPointObs r ↦
          twoPointObsLikelihoodRatio r lam α obs * t.indicator (1 : TwoPointObs r → ℝ) obs :=
        (measurable_twoPointObsLikelihoodRatio r lam α).mul
          ((measurable_const : Measurable (1 : TwoPointObs r → ℝ)).indicator ht)
      rw [hmap_μ₀, integral_map measurable_toObservation.aemeasurable
        hmeas_ind.aestronglyMeasurable, ← integral_indicator hs_meas]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      by_cases hw : toObservation w ∈ t <;> simp [hw]
    rw [h_ind_g, h_ind_f, htower]
  have hrn_obs : ∀ᵐ obs ∂(twoPointObservedLaw0 r lam q),
      ((twoPointObservedLaw1 r lam α q).rnDeriv (twoPointObservedLaw0 r lam q) obs).toReal =
        twoPointObsLikelihoodRatio r lam α obs := by
    filter_upwards [rnDeriv_twoPointObservedLaw1_ae r hlam hα hJ q,
      ae_nonneg_twoPointObsLikelihoodRatio r hα hJ q] with obs hrn hnn
    rw [hrn, ENNReal.toReal_ofReal hnn]
  have hrn_m : MeasurableSet {obs : TwoPointObs r |
      ((twoPointObservedLaw1 r lam α q).rnDeriv (twoPointObservedLaw0 r lam q) obs).toReal =
        twoPointObsLikelihoodRatio r lam α obs} :=
    measurableSet_eq_fun
      (Measure.measurable_rnDeriv _ _).ennreal_toReal
      (measurable_twoPointObsLikelihoodRatio r lam α)
  have hrn_w : ∀ᵐ w ∂μ₀,
      ((twoPointObservedLaw1 r lam α q).rnDeriv
        (twoPointObservedLaw0 r lam q) (toObservation w)).toReal =
        twoPointObsLikelihoodRatio r lam α (toObservation w) :=
    (ae_map_iff (p := fun obs ↦
      ((twoPointObservedLaw1 r lam α q).rnDeriv (twoPointObservedLaw0 r lam q) obs).toReal =
        twoPointObsLikelihoodRatio r lam α obs)
      measurable_toObservation.aemeasurable hrn_m).mp (by rwa [← hmap_μ₀])
  refine ⟨hce.symm, ?_⟩
  filter_upwards [hrn_w, hce] with w hw₁ hw₂
  exact hw₁.trans hw₂

private theorem twoPointObsLikelihoodRatio_eq_one_of_card_le (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    (α : ℝ) {obs : TwoPointObs r}
    (hSr : (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ obs.2.1 j.castSucc).card ≤ r)
    (hv : obs.2.1 (Fin.last (2 * r + 1)) = true →
      respSign obs.1 * Real.sqrt 2 * obs.2.2 (Fin.last (2 * r + 1)) = -1 ∨
        respSign obs.1 * Real.sqrt 2 * obs.2.2 (Fin.last (2 * r + 1)) = 1) :
    twoPointObsLikelihoodRatio r lam α obs = 1 := by
  rw [twoPointObsLikelihoodRatio_def]; dsimp only
  rw [biasedCondExpect_dualWitnessJ_eq_one r hlam hSr]; split_ifs with hd
  · rcases hv hd with hv_neg | hv_pos
    · rw [hv_neg, mul_one, mul_neg_one, neg_one_mul, sub_neg_eq_add, Real.cosh_add_sinh,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    · rw [hv_pos, mul_one, mul_one, one_mul, Real.cosh_sub_sinh, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero]
  · rw [mul_one]; exact Real.cosh_sq_sub_sinh_sq α

/-- Lemma 11 low-degree cancellation: almost surely
under $Q_0$, on the event $\{|S| \le r\}$ both $\widetilde{L}_\alpha(Y, M, Z) = 1$ and
$\frac{\mathrm{d}Q_1}{\mathrm{d}Q_0}(Y, M, Z) = 1$. -/
theorem ae_twoPointObsLikelihoodRatio_eq_one_of_card_le (r : ℕ) {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (q : ℝ) :
    ∀ᵐ obs ∂(twoPointObservedLaw0 r lam q),
      (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ obs.2.1 j.castSucc).card ≤ r →
        twoPointObsLikelihoodRatio r lam α obs = 1 ∧
          (twoPointObservedLaw1 r lam α q).rnDeriv (twoPointObservedLaw0 r lam q) obs = 1 := by
  have hm_ev : MeasurableSet {obs : TwoPointObs r |
      (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ obs.2.1 j.castSucc).card ≤ r →
        twoPointObsLikelihoodRatio r lam α obs = 1} := by
    have hm1 : MeasurableSet {obs : TwoPointObs r |
        (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ obs.2.1 j.castSucc).card ≤ r} :=
      (MeasurableSet.of_discrete : MeasurableSet
        {m : Fin ((2 * r + 1) + 1) → Bool |
          (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ m j.castSucc).card ≤ r}).preimage
        (measurable_fst.comp measurable_snd)
    have hm2 : MeasurableSet {obs : TwoPointObs r |
        twoPointObsLikelihoodRatio r lam α obs = 1} :=
      measurableSet_eq_fun (measurable_twoPointObsLikelihoodRatio r lam α) measurable_const
    rw [show {obs : TwoPointObs r |
          (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ obs.2.1 j.castSucc).card ≤ r →
            twoPointObsLikelihoodRatio r lam α obs = 1} =
        {obs : TwoPointObs r |
          (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ obs.2.1 j.castSucc).card ≤ r}ᶜ ∪
        {obs : TwoPointObs r | twoPointObsLikelihoodRatio r lam α obs = 1} by
      ext obs; simp [imp_iff_not_or]]
    exact hm1.compl.union hm2
  have hae_one : ∀ᵐ obs ∂(twoPointObservedLaw0 r lam q),
      (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ obs.2.1 j.castSucc).card ≤ r →
        twoPointObsLikelihoodRatio r lam α obs = 1 := by
    rw [twoPointObservedLaw0_eq_map_latent, ae_map_iff Measurable.of_discrete.aemeasurable hm_ev]
    refine ae_of_all _ fun ⟨⟨y, b, t⟩, m⟩ hSr ↦ ?_
    refine twoPointObsLikelihoodRatio_eq_one_of_card_le r hlam.ne' α hSr (fun hm_last ↦ ?_)
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq] at hm_last ⊢
    rw [toObservation_def] at hm_last ⊢
    dsimp only at hm_last ⊢
    simp only [maskVec_apply, hm_last, ↓reduceIte, twoPointVec_last]
    rw [show respSign y * Real.sqrt 2 * (respSign b / Real.sqrt 2) = respSign y * respSign b by
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']]
    cases y <;> cases b <;> simp
  filter_upwards [hae_one, rnDeriv_twoPointObservedLaw1_ae r hlam hα hJ q] with obs h1 hrn hSr
  refine ⟨h1 hSr, ?_⟩
  rw [hrn, h1 hSr, ENNReal.ofReal_one]

/-! ### Exact observed $\chi^2$-divergence and universal upper bound -/

/-- Exact observed-data $\chi^2$-divergence identity. -/
theorem chiSqDiv_twoPointObservedLaw1_eq (r : ℕ) {lam α q : ℝ} (hlam : 0 < lam)
    (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) :
    chiSqDiv (twoPointObservedLaw1 r lam α q) (twoPointObservedLaw0 r lam q) =
      ENNReal.ofReal ((q * Real.sinh α ^ 2 * Real.cosh (2 * α) + (1 - q) * Real.sinh α ^ 4) *
        missingMomentW r lam q) := by
  rw [chiSqDiv_of_ac (twoPointObservedLaw1_absolutelyContinuous r hlam hα hJ q)]
  have hae_sq : (fun obs ↦ ENNReal.ofReal
        ((((twoPointObservedLaw1 r lam α q).rnDeriv (twoPointObservedLaw0 r lam q) obs).toReal -
          1) ^ 2)) =ᵐ[twoPointObservedLaw0 r lam q]
      fun obs ↦ ENNReal.ofReal ((twoPointObsLikelihoodRatio r lam α obs - 1) ^ 2) := by
    filter_upwards [rnDeriv_twoPointObservedLaw1_ae r hlam hα hJ q,
      ae_nonneg_twoPointObsLikelihoodRatio r hα hJ q] with obs hrn hnn
    rw [hrn, ENNReal.toReal_ofReal hnn]
  rw [lintegral_congr_ae hae_sq, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_twoPointObservedLaw0 (by fun_prop)) (ae_of_all _ fun _ ↦ sq_nonneg _),
    twoPointObservedLaw0_eq_map_latent,
    integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
    integral_prod_symm _ Integrable.of_finite]
  congr 1; dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
  have hm_int (m : Fin ((2 * r + 1) + 1) → Bool) :
      (∫ p, (twoPointObsLikelihoodRatio r lam α
          (toObservation ((twoPointVec r (twoPointLatentA p.1 p.2.2) p.2.1, p.1), m)) - 1) ^ 2
        ∂(twoPointNullLatentLaw r lam)) =
      (if m (Fin.last (2 * r + 1)) then Real.sinh α ^ 2 * Real.cosh (2 * α) else Real.sinh α ^ 4) *
        ∫ t, (biasedCondExpect lam (Finset.univ.filter fun j ↦ m j.castSucc)
          (dualWitnessJ r lam) t - 1) ^ 2 ∂(biasedCubeMeasure (2 * r + 1) lam) := by
    let fv (d v : Bool) : ℝ :=
      if d then Real.sinh α ^ 2 * Real.exp (2 * α * respSign v) else Real.sinh α ^ 4
    rw [integral_twoPointNullLatentLaw_swapV]
    simp_rw [twoPointObsLikelihoodRatio_toObservation, twoPointLatentV_involutive,
      show ∀ q' : LatentTriple r, ((if m (Fin.last (2 * r + 1)) then
          Real.exp (α * respSign q'.1) * (Real.cosh α - respSign q'.1 * Real.sinh α *
            biasedCondExpect lam (Finset.univ.filter fun j ↦ m j.castSucc) (dualWitnessJ r lam)
              q'.2.2)
          else Real.cosh α ^ 2 - Real.sinh α ^ 2 *
            biasedCondExpect lam (Finset.univ.filter fun j ↦ m j.castSucc) (dualWitnessJ r lam)
              q'.2.2) - 1) ^ 2 =
        fv (m (Fin.last (2 * r + 1))) q'.1 * (1 : ℝ) *
          (biasedCondExpect lam (Finset.univ.filter fun j ↦ m j.castSucc) (dualWitnessJ r lam)
            q'.2.2 - 1) ^ 2 from fun q' ↦ by
      cases m (Fin.last (2 * r + 1))
      · simp only [fv, Bool.false_eq_true, ↓reduceIte]
        rw [show Real.cosh α ^ 2 = 1 + Real.sinh α ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq α]]
        ring
      · simp only [fv, ↓reduceIte]
        have hv1 : Real.exp (α * respSign q'.1) *
            (Real.cosh α - respSign q'.1 * Real.sinh α) = 1 := by
          cases q'.1 <;> simp [Real.cosh_add_sinh, Real.cosh_sub_sinh, ← Real.exp_add]
        rw [show Real.exp (α * respSign q'.1) * (Real.cosh α - respSign q'.1 * Real.sinh α *
              biasedCondExpect lam (Finset.univ.filter fun j ↦ m j.castSucc) (dualWitnessJ r lam)
                q'.2.2) - 1 =
            -(respSign q'.1 * Real.exp (α * respSign q'.1) * Real.sinh α *
              (biasedCondExpect lam (Finset.univ.filter fun j ↦ m j.castSucc) (dualWitnessJ r lam)
                q'.2.2 - 1)) by linarith,
          neg_sq, mul_pow, mul_pow, mul_pow, respSign_sq, sq (Real.exp _), ← Real.exp_add]
        ring_nf]
    rw [integral_twoPointNullLatentLaw_prod r lam (fv (m (Fin.last (2 * r + 1)))) (fun _ ↦ 1)
      (fun t ↦ (biasedCondExpect lam _ (dualWitnessJ r lam) t - 1) ^ 2)]
    cases m (Fin.last (2 * r + 1)) <;>
      simp only [fv, ↓reduceIte, Bool.false_eq_true, integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_exp_mul_respSign_twoPointUnifBool, mul_one]
  simp_rw [hm_int]
  let μ_q := bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one q)
  let e := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin ((2 * r + 1) + 1) ↦ Bool) (Fin.last (2 * r + 1))
  have hmp : (mcarMaskMeasure (fun _ : Fin ((2 * r + 1) + 1) ↦ q)).map e =
      μ_q.prod (mcarMaskMeasure (fun _ : Fin (2 * r + 1) ↦ q)) := by
    rw [mcarMaskMeasure_def, mcarMaskMeasure_def]
    exact (measurePreserving_piFinSuccAbove
      (fun _ : Fin ((2 * r + 1) + 1) ↦ μ_q) (Fin.last (2 * r + 1))).map_eq
  let K : Bool × (Fin (2 * r + 1) → Bool) → ℝ := fun dm ↦
    (if dm.1 then Real.sinh α ^ 2 * Real.cosh (2 * α) else Real.sinh α ^ 4) *
      ∫ t, (biasedCondExpect lam (Finset.univ.filter fun j ↦ dm.2 j)
        (dualWitnessJ r lam) t - 1) ^ 2 ∂(biasedCubeMeasure (2 * r + 1) lam)
  rw [show (fun m : Fin ((2 * r + 1) + 1) → Bool ↦
      (if m (Fin.last (2 * r + 1)) then Real.sinh α ^ 2 * Real.cosh (2 * α) else Real.sinh α ^ 4) *
        ∫ t, (biasedCondExpect lam (Finset.univ.filter fun j ↦ m j.castSucc)
          (dualWitnessJ r lam) t - 1) ^ 2 ∂(biasedCubeMeasure (2 * r + 1) lam)) =
      fun m ↦ K (e m) by
    funext m; simp [K, e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.init_def],
    ← integral_map (φ := e) Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, hmp, integral_prod _ Integrable.of_finite]
  simp_rw [show ∀ d mask, K (d, mask) =
      (if d then Real.sinh α ^ 2 * Real.cosh (2 * α) else Real.sinh α ^ 4) *
        ∫ t, (biasedCondExpect lam (Finset.univ.filter fun j ↦ mask j)
          (dualWitnessJ r lam) t - 1) ^ 2 ∂(biasedCubeMeasure (2 * r + 1) lam) from fun _ _ ↦ rfl,
    integral_const_mul, ← missingMomentW_def]
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl,
    show (Set.projIcc 0 1 zero_le_one q : ℝ) = q by
      rw [Set.coe_projIcc, min_eq_right hq.2, max_eq_right hq.1.le]]
  simp only [smul_eq_mul, ↓reduceIte, Bool.false_eq_true]; ring

/-- Explicit universal constant $C = 52$ for the two-point observed $\chi^2$-divergence bound. -/
def twoPointChiSqConst : ℝ := 52
lemma twoPointChiSqConst_pos : 0 < twoPointChiSqConst := by unfold twoPointChiSqConst; norm_num
/-- Single-sample observed $\chi^2$-divergence bound:
$\chi^2(Q_1, Q_0) \le C q \alpha^2 \mathcal{B}_{2r+1, \lambda, q}$. -/
theorem chiSqDiv_twoPointObservedLaw1_le (r : ℕ) {lam α q : ℝ} (hlam : 0 < lam)
    (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hα : 0 < α) (hαq : α ^ 2 ≤ q)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) :
    chiSqDiv (twoPointObservedLaw1 r lam α q) (twoPointObservedLaw0 r lam q) ≤
      ENNReal.ofReal (twoPointChiSqConst * q * α ^ 2 * missingMomentBoundB r lam q) := by
  rw [chiSqDiv_twoPointObservedLaw1_eq r hlam hq hα.le hJ]; refine ENNReal.ofReal_le_ofReal ?_
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  have hexp : Real.exp (α ^ 2 / 6) ≤ 2 := by
    have h1 : 1 / 2 ≤ Real.exp (-(α ^ 2 / 6)) :=
      by linarith [Real.add_one_le_exp (-(α ^ 2 / 6)), hαq.trans hq.2]
    have hp : Real.exp (-(α ^ 2 / 6)) * Real.exp (α ^ 2 / 6) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (α ^ 2 / 6)]
  have hsinh_nn : 0 ≤ Real.sinh α := Real.sinh_nonneg_iff.mpr hα.le
  have hsinh_le : Real.sinh α ≤ 2 * α :=
    (Real.sinh_le_mul_exp_sq_div_six hα.le).trans (by nlinarith)
  have hsinh_sq : Real.sinh α ^ 2 ≤ 4 * α ^ 2 := by nlinarith
  have hcosh2 : Real.cosh (2 * α) ≤ 9 := by
    rw [show 2 * α = α + α by ring, Real.cosh_add]; nlinarith [Real.cosh_sq_sub_sinh_sq α]
  have ht1 : Real.sinh α ^ 2 * Real.cosh (2 * α) ≤ 36 * α ^ 2 := by
    nlinarith [Real.cosh_pos (2 * α), sq_nonneg (Real.sinh α)]
  have hsinh4 : Real.sinh α ^ 4 ≤ 16 * q * α ^ 2 := by
    rw [show Real.sinh α ^ 4 = (Real.sinh α ^ 2) ^ 2 by ring]; nlinarith [sq_nonneg (Real.sinh α)]
  have hcoef : q * Real.sinh α ^ 2 * Real.cosh (2 * α) + (1 - q) * Real.sinh α ^ 4 ≤
      twoPointChiSqConst * q * α ^ 2 := by
    unfold twoPointChiSqConst; nlinarith [hq.1, sq_nonneg (Real.sinh α ^ 2)]
  have hW_nn : 0 ≤ missingMomentW r lam q := by
    rw [missingMomentW_def]; exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  exact mul_le_mul hcoef (missingMomentW_le_missingMomentBoundB r hlam hq) hW_nn
    (by have := hq.1; unfold twoPointChiSqConst; positivity)
/-- $n$-sample tensorized observed $\chi^2$-divergence bound on `Measure.pi`. -/
theorem chiSqDiv_pi_twoPointObservedLaw1_le (n r : ℕ) {lam α q : ℝ} (hlam : 0 < lam)
    (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hα : 0 < α) (hαq : α ^ 2 ≤ q)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) :
    chiSqDiv (Measure.pi fun _ : Fin n ↦ twoPointObservedLaw1 r lam α q)
        (Measure.pi fun _ : Fin n ↦ twoPointObservedLaw0 r lam q) ≤
      ENNReal.ofReal (Real.exp
        (twoPointChiSqConst * (n : ℝ) * q * α ^ 2 * missingMomentBoundB r lam q) - 1) := by
  let _ := isProbabilityMeasure_twoPointObservedLaw1 r hlam hα.le hJ q
  have hq_pos : 0 < q := hq.1; have hB := missingMomentBoundB_pos r hlam hq_pos
  simpa [mul_assoc, mul_left_comm (n : ℝ)] using
    chiSqDiv_pi_const_le_exp_sub_one n (twoPointObservedLaw1 r lam α q)
      (twoPointObservedLaw0 r lam q) (by unfold twoPointChiSqConst; positivity)
      (chiSqDiv_twoPointObservedLaw1_le r hlam hq hα hαq hJ)
/-- $n$-sample observed $\chi^2$-divergence bound stated directly on `iidObservedLaw`. -/
theorem chiSqDiv_iidObservedLaw_twoPoint_le (n r : ℕ) {lam α q : ℝ} (hlam : 0 < lam)
    (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hα : 0 < α) (hαq : α ^ 2 ≤ q)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) :
    chiSqDiv
        (iidObservedLaw n (twoPointCovariateLaw1 r lam α) (twoPointTheta1 r lam α) (fun _ ↦ q))
        (iidObservedLaw n (twoPointCovariateLaw0 r lam) (twoPointTheta0 r lam) (fun _ ↦ q)) ≤
      ENNReal.ofReal (Real.exp
        (twoPointChiSqConst * (n : ℝ) * q * α ^ 2 * missingMomentBoundB r lam q) - 1) := by
  rw [iidObservedLaw_def, iidObservedLaw_def, ← twoPointObservedLaw1_def,
    ← twoPointObservedLaw0_def]
  exact chiSqDiv_pi_twoPointObservedLaw1_le n r hlam hq hα hαq hJ
/-- Universal existential observed-data $\chi^2$-divergence bound across all $m = 2r + 1$. -/
theorem exists_twoPointObserved_chiSqDiv_le :
    ∃ C > 0, ∀ (r : ℕ) {lam α q : ℝ}, 0 < lam → q ∈ Set.Ioc (0 : ℝ) 1 → 0 < α → α ^ 2 ≤ q →
      (∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) →
      chiSqDiv (twoPointObservedLaw1 r lam α q) (twoPointObservedLaw0 r lam q) ≤
          ENNReal.ofReal (C * q * α ^ 2 * missingMomentBoundB r lam q) ∧
        ∀ n : ℕ,
          chiSqDiv (Measure.pi fun _ : Fin n ↦ twoPointObservedLaw1 r lam α q)
              (Measure.pi fun _ : Fin n ↦ twoPointObservedLaw0 r lam q) ≤
            ENNReal.ofReal (Real.exp (C * (n : ℝ) * q * α ^ 2 * missingMomentBoundB r lam q) - 1) :=
  ⟨twoPointChiSqConst, twoPointChiSqConst_pos, fun r _ _ _ hlam hq hα hαq hJ ↦
    ⟨chiSqDiv_twoPointObservedLaw1_le r hlam hq hα hαq hJ,
     fun n ↦ chiSqDiv_pi_twoPointObservedLaw1_le n r hlam hq hα hαq hJ⟩⟩

end Papers.arxiv_2610_07292
