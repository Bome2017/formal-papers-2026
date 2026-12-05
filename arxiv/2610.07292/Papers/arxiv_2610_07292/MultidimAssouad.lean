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

public import Papers.arxiv_2610_07292.TwoPointDivergence

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Multidimensional Assouad Hypercube Extension and Generic Reduction

Multidimensional Assouad hypercube embedding of the two-point missing-covariate construction onto
`EuclideanSpace ℝ (Fin ((2 * r + 1) + p))`, establishing complete-data logistic model validity,
block second-moment bounds, neighboring-vertex observed-data Pearson $\chi^2$-divergence
attenuation, and the generic Assouad minimax risk reduction (`arXiv:2610.07292v1`, §4.2.2,
App. B.5–B.6).

## Main declarations

- `Papers.arxiv_2610_07292.assouadEmbed`, `Papers.arxiv_2610_07292.assouadVec`,
  `Papers.arxiv_2610_07292.assouadTheta`, `Papers.arxiv_2610_07292.assouadCovariateLaw`,
  `Papers.arxiv_2610_07292.assouadCompleteLaw`, `Papers.arxiv_2610_07292.assouadObservedLaw`
- `Papers.arxiv_2610_07292.posSemidef_secondMomentMatrix_assouadCovariateLaw_sub`,
  `Papers.arxiv_2610_07292.isCovariateLaw_assouadCovariateLaw`,
  `Papers.arxiv_2610_07292.chiSqDiv_assouadObservedLaw_flip_le_div_twoPoint`,
  `Papers.arxiv_2610_07292.chiSqDiv_iidObservedLaw_assouad_flip_le`
- `Papers.arxiv_2610_07292.witnessFactorG`, `Papers.arxiv_2610_07292.genericAssouadSampleConst`,
  `Papers.arxiv_2610_07292.genericAssouadRiskConst`,
  `Papers.arxiv_2610_07292.genericAssouad_minimaxRiskHomog_ge`,
  `Papers.arxiv_2610_07292.exists_generic_assouad_reduction`

## Source correspondence & errata

`main.tex` (`arXiv:2610.07292v1`), §4.2.2 & App. B.5–B.6:
, ,
, ,
, ,
, ,
, ,
, , .
Errata: None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07292

open MeasureTheory ProbabilityTheory InformationTheory Set
open CommunicationComplexity (boolSign)
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix

private abbrev TwoPointSpace (r : ℕ) : Type := EuclideanSpace ℝ (Fin ((2 * r + 1) + 1))
private abbrev AssouadSpace (r p : ℕ) : Type := EuclideanSpace ℝ (Fin ((2 * r + 1) + p))
private abbrev AssouadObs (r p : ℕ) : Type :=
  Bool × (Fin ((2 * r + 1) + p) → Bool) × EuclideanSpace ℝ (Fin ((2 * r + 1) + p))

/-! ### Multidimensional Assouad coordinate embedding, covariates, and parameters -/

/-- Isometric coordinate embedding placing the first $2r + 1$ coordinates in the shared auxiliary
block and the last coordinate along the $k$-th Assouad direction $e_{(2r+1)+k}$. -/
noncomputable def assouadEmbed (r p : ℕ) (k : Fin p)
    (x : EuclideanSpace ℝ (Fin ((2 * r + 1) + 1))) : EuclideanSpace ℝ (Fin ((2 * r + 1) + p)) :=
  WithLp.toLp 2 (Fin.addCases (fun j : Fin (2 * r + 1) ↦ x j.castSucc)
    (fun ℓ : Fin p ↦ if ℓ = k then x (Fin.last (2 * r + 1)) else 0))
lemma assouadEmbed_def (r p : ℕ) (k : Fin p) (x : EuclideanSpace ℝ (Fin ((2 * r + 1) + 1))) :
    assouadEmbed r p k x = WithLp.toLp 2 (Fin.addCases (fun j : Fin (2 * r + 1) ↦ x j.castSucc)
      (fun ℓ : Fin p ↦ if ℓ = k then x (Fin.last (2 * r + 1)) else 0)) := rfl
@[simp, grind =] lemma assouadEmbed_castAdd (r p : ℕ) (k : Fin p)
    (x : EuclideanSpace ℝ (Fin ((2 * r + 1) + 1))) (j : Fin (2 * r + 1)) :
    assouadEmbed r p k x (Fin.castAdd p j) = x j.castSucc := by simp [assouadEmbed_def]
@[simp, grind =] lemma assouadEmbed_natAdd (r p : ℕ) (k : Fin p)
    (x : EuclideanSpace ℝ (Fin ((2 * r + 1) + 1))) (ℓ : Fin p) :
    assouadEmbed r p k x (Fin.natAdd (2 * r + 1) ℓ) =
      if ℓ = k then x (Fin.last (2 * r + 1)) else 0 := by simp [assouadEmbed_def]
/-- `assouadEmbed r p k` preserves the Euclidean norm identically. -/
theorem norm_assouadEmbed (r p : ℕ) (k : Fin p) (x : EuclideanSpace ℝ (Fin ((2 * r + 1) + 1))) :
    ‖assouadEmbed r p k x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add,
    Fin.sum_univ_castSucc (n := 2 * r + 1)]; simp_rw [assouadEmbed_castAdd, assouadEmbed_natAdd]
  congr 1
  rw [Finset.sum_eq_single k (fun ℓ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ k) h)]; simp
@[fun_prop] lemma continuous_assouadEmbed (r p : ℕ) (k : Fin p) :
    Continuous (assouadEmbed r p k) := by
  unfold assouadEmbed; have hc := (EuclideanSpace.equiv (Fin ((2 * r + 1) + 1)) ℝ).continuous
  refine (EuclideanSpace.equiv (Fin ((2 * r + 1) + p)) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ Fin.addCases (fun j ↦ ?_) (fun ℓ ↦ ?_) i)
  · simp only [Fin.addCases_left]; exact (continuous_apply j.castSucc).comp hc
  · simp only [Fin.addCases_right]
    split_ifs <;> [exact (continuous_apply _).comp hc; exact continuous_const]
@[fun_prop] lemma measurable_assouadEmbed (r p : ℕ) (k : Fin p) : Measurable (assouadEmbed r p k) :=
  (continuous_assouadEmbed r p k).measurable

/-- Embedded Assouad covariate vector
$X = \frac{1}{\sqrt{2m}} \sum_{j=1}^m A_j e_j + \frac{B}{\sqrt{2}} e_{m+k}$ ($m = 2r + 1$). -/
noncomputable def assouadVec (r p : ℕ) (k : Fin p) (a : Fin (2 * r + 1) → Bool) (b : Bool) :
    EuclideanSpace ℝ (Fin ((2 * r + 1) + p)) := assouadEmbed r p k (twoPointVec r a b)
lemma assouadVec_def (r p : ℕ) (k : Fin p) (a : Fin (2 * r + 1) → Bool) (b : Bool) :
    assouadVec r p k a b = assouadEmbed r p k (twoPointVec r a b) := rfl
@[simp, grind =] lemma assouadVec_castAdd (r p : ℕ) (k : Fin p) (a : Fin (2 * r + 1) → Bool)
    (b : Bool) (j : Fin (2 * r + 1)) : assouadVec r p k a b (Fin.castAdd p j) =
      boolSign (a j) / Real.sqrt (2 * (2 * r + 1 : ℝ)) := by simp [assouadVec_def]
@[simp, grind =] lemma assouadVec_natAdd (r p : ℕ) (k : Fin p) (a : Fin (2 * r + 1) → Bool)
    (b : Bool) (ℓ : Fin p) : assouadVec r p k a b (Fin.natAdd (2 * r + 1) ℓ) =
      if ℓ = k then respSign b / Real.sqrt 2 else 0 := by simp [assouadVec_def]
/-- Every realization of `assouadVec` has unit Euclidean norm. -/
theorem norm_assouadVec (r p : ℕ) (k : Fin p) (a : Fin (2 * r + 1) → Bool) (b : Bool) :
    ‖assouadVec r p k a b‖ = 1 := by rw [assouadVec_def, norm_assouadEmbed, norm_twoPointVec]

/-- Multidimensional Assouad parameter $\theta_\omega = 2\sqrt{2m}\,\lambda \sum_{j=1}^m e_j +
2\sqrt{2}\,\alpha \sum_{k=1}^p \omega_k e_{m+k}$ ($m = 2r + 1$). -/
noncomputable def assouadTheta (r p : ℕ) (lam α : ℝ) (ω : Fin p → Bool) :
    EuclideanSpace ℝ (Fin ((2 * r + 1) + p)) :=
  WithLp.toLp 2 (Fin.addCases (fun _ : Fin (2 * r + 1) ↦ 2 * Real.sqrt (2 * (2 * r + 1 : ℝ)) * lam)
    (fun k : Fin p ↦ if ω k then 2 * Real.sqrt 2 * α else 0))
lemma assouadTheta_def (r p : ℕ) (lam α : ℝ) (ω : Fin p → Bool) :
    assouadTheta r p lam α ω = WithLp.toLp 2 (Fin.addCases
      (fun _ : Fin (2 * r + 1) ↦ 2 * Real.sqrt (2 * (2 * r + 1 : ℝ)) * lam)
      (fun k : Fin p ↦ if ω k then 2 * Real.sqrt 2 * α else 0)) := rfl
@[simp, grind =] lemma assouadTheta_castAdd (r p : ℕ) (lam α : ℝ) (ω : Fin p → Bool)
    (j : Fin (2 * r + 1)) : assouadTheta r p lam α ω (Fin.castAdd p j) =
      2 * Real.sqrt (2 * (2 * r + 1 : ℝ)) * lam := by simp [assouadTheta_def]
@[simp, grind =] lemma assouadTheta_natAdd (r p : ℕ) (lam α : ℝ) (ω : Fin p → Bool) (k : Fin p) :
    assouadTheta r p lam α ω (Fin.natAdd (2 * r + 1) k) =
      if ω k then 2 * Real.sqrt 2 * α else 0 := by simp [assouadTheta_def]
/-- Adjoint inner-product identity reducing $\langle \iota_k(x), \theta_\omega \rangle$ to the
two-point inner product against $\theta_1$ or $\theta_0$ according to $\omega_k$. -/
theorem inner_assouadEmbed_assouadTheta (r p : ℕ) (lam α : ℝ) (ω : Fin p → Bool) (k : Fin p)
    (x : EuclideanSpace ℝ (Fin ((2 * r + 1) + 1))) :
    ⟪assouadEmbed r p k x, assouadTheta r p lam α ω⟫_ℝ =
      ⟪x, if ω k then twoPointTheta1 r lam α else twoPointTheta0 r lam⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add, Fin.sum_univ_castSucc (n := 2 * r + 1)]
  simp_rw [assouadEmbed_castAdd, assouadEmbed_natAdd, assouadTheta_castAdd, assouadTheta_natAdd]
  rw [Finset.sum_eq_single k (fun ℓ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ k) h)]
  cases ω k <;> simp
/-- Half linear predictor $\frac{1}{2} \langle X, \theta_\omega \rangle = s(A) + \alpha \omega_k B$
conditional on direction $k$. -/
theorem half_inner_assouadVec_assouadTheta (r p : ℕ) (lam α : ℝ) (ω : Fin p → Bool) (k : Fin p)
    (a : Fin (2 * r + 1) → Bool) (b : Bool) :
    ⟪assouadVec r p k a b, assouadTheta r p lam α ω⟫_ℝ / 2 =
      twoPointScaleSum lam a + (if ω k then α * respSign b else 0) := by
  rw [assouadVec_def, inner_assouadEmbed_assouadTheta]
  cases ω k <;> simp [half_inner_twoPointVec_twoPointTheta0, half_inner_twoPointVec_twoPointTheta1]
/-- Squared norm $\|\theta_\omega\|_2^2 = 8 m^2 \lambda^2 + 8 \alpha^2 \sum_k \omega_k$. -/
theorem norm_assouadTheta_sq (r p : ℕ) (lam α : ℝ) (ω : Fin p → Bool) :
    ‖assouadTheta r p lam α ω‖ ^ 2 = 8 * (2 * r + 1 : ℝ) ^ 2 * lam ^ 2 +
      8 * α ^ 2 * ((Finset.univ.filter fun k : Fin p ↦ ω k = true).card : ℝ) := by
  have hm_nn : (0 : ℝ) ≤ 2 * (2 * r + 1 : ℝ) := by positivity
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  simp_rw [assouadTheta_castAdd, assouadTheta_natAdd, show ∀ k : Fin p,
      (if ω k then 2 * Real.sqrt 2 * α else 0) ^ 2 = if ω k = true then 8 * α ^ 2 else 0 from
    fun k ↦ by
      cases ω k <;> [simp; (simp only [↓reduceIte, mul_pow, Real.sq_sqrt zero_le_two]; ring)]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_pow, Real.sq_sqrt hm_nn, Finset.sum_ite]; ring
/-- Ball-membership guarantee $\theta_\omega \in \Theta_R$ under $0 \le R$, $0 \le \lambda$,
$(2r + 1)\lambda \le R / (4\sqrt{2})$, and $p \alpha^2 \le 3 R^2 / 32$. -/
theorem assouadTheta_mem_closedBall {r p : ℕ} {R lam α : ℝ} (hR : 0 ≤ R) (hlam : 0 ≤ lam)
    (hm_lam : (2 * r + 1 : ℝ) * lam ≤ R / (4 * Real.sqrt 2))
    (hp_α : (p : ℝ) * α ^ 2 ≤ 3 * R ^ 2 / 32) (ω : Fin p → Bool) :
    assouadTheta r p lam α ω ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin ((2 * r + 1) + p))) R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hm_sq : 8 * (2 * r + 1 : ℝ) ^ 2 * lam ^ 2 ≤ R ^ 2 / 4 := by
    have hsq := pow_le_pow_left₀ (by positivity) hm_lam 2
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt zero_le_two] at hsq; linarith
  have hcard : ((Finset.univ.filter fun k : Fin p ↦ ω k = true).card : ℝ) ≤ p := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
  have hnorm_sq : ‖assouadTheta r p lam α ω‖ ^ 2 ≤ R ^ 2 := by
    rw [norm_assouadTheta_sq]; nlinarith [sq_nonneg α]
  nlinarith [norm_nonneg (assouadTheta r p lam α ω)]
/-- Squared Euclidean separation $\|\theta_\omega - \theta_{\omega'}\|_2^2 =
8 \alpha^2 d_{\mathrm{H}}(\omega, \omega')$ across hypercube vertices. -/
theorem norm_assouadTheta_sub_sq (r p : ℕ) (lam α : ℝ) (ω ω' : Fin p → Bool) :
    ‖assouadTheta r p lam α ω - assouadTheta r p lam α ω'‖ ^ 2 =
      8 * α ^ 2 * ((Finset.univ.filter fun k : Fin p ↦ ω k ≠ ω' k).card : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  simp only [PiLp.sub_apply, assouadTheta_castAdd, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add, assouadTheta_natAdd]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  simp_rw [show ∀ k : Fin p, ((if ω k then 2 * Real.sqrt 2 * α else 0) -
      (if ω' k then 2 * Real.sqrt 2 * α else 0)) ^ 2 = if ω k ≠ ω' k then 8 * α ^ 2 else 0 from
    fun k ↦ by cases ω k <;> cases ω' k <;> simp <;> linear_combination 4 * α ^ 2 * h2,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
/-- Neighboring-edge separation $\|\theta_{\omega^{(k)}} - \theta_\omega\|_2^2 = 8 \alpha^2$. -/
theorem norm_assouadTheta_flip_sub_sq (r p : ℕ) (lam α : ℝ) (ω : Fin p → Bool) (k : Fin p) :
    ‖assouadTheta r p lam α (hypercubeFlip ω k) - assouadTheta r p lam α ω‖ ^ 2 = 8 * α ^ 2 := by
  rw [norm_assouadTheta_sub_sq, show (Finset.univ.filter fun j : Fin p ↦
      hypercubeFlip ω k j ≠ ω j) = {k} by
    ext j; by_cases hjk : j = k <;> [subst hjk; skip] <;> simp [hypercubeFlip_of_ne, *]]; simp

/-! ### Mixture covariate and complete-data laws, well-specification, and block second moments -/

private noncomputable abbrev twoPointCovariateBit (r : ℕ) (lam α : ℝ) (b : Bool) :
    Measure (TwoPointSpace r) :=
  if b then twoPointCovariateLaw1 r lam α else twoPointCovariateLaw0 r lam
private noncomputable abbrev twoPointCompleteBit (r : ℕ) (lam α : ℝ) (b : Bool) :
    Measure (TwoPointSpace r × Bool) :=
  if b then twoPointCompleteLaw1 r lam α else twoPointCompleteLaw0 r lam

/-- Mixture covariate distribution $P_{\omega, X}$ on $\mathbb{R}^{(2r+1)+p}$. -/
noncomputable def assouadCovariateLaw (r p : ℕ) (lam α : ℝ) (ω : Fin p → Bool) :
    Measure (EuclideanSpace ℝ (Fin ((2 * r + 1) + p))) :=
  Measure.sum fun k : Fin p ↦ ((p : ℝ≥0∞)⁻¹) •
    (if ω k then twoPointCovariateLaw1 r lam α else twoPointCovariateLaw0 r lam).map
      (assouadEmbed r p k)
lemma assouadCovariateLaw_def (r p : ℕ) (lam α : ℝ) (ω : Fin p → Bool) :
    assouadCovariateLaw r p lam α ω = Measure.sum fun k : Fin p ↦ ((p : ℝ≥0∞)⁻¹) •
      (if ω k then twoPointCovariateLaw1 r lam α else twoPointCovariateLaw0 r lam).map
        (assouadEmbed r p k) := rfl
/-- Mixture complete-data law $P_\omega$ on $\mathbb{R}^{(2r+1)+p} \times \mathrm{Bool}$. -/
noncomputable def assouadCompleteLaw (r p : ℕ) (lam α : ℝ) (ω : Fin p → Bool) :
    Measure (EuclideanSpace ℝ (Fin ((2 * r + 1) + p)) × Bool) :=
  Measure.sum fun k : Fin p ↦ ((p : ℝ≥0∞)⁻¹) •
    (if ω k then twoPointCompleteLaw1 r lam α else twoPointCompleteLaw0 r lam).map
      (Prod.map (assouadEmbed r p k) id)
lemma assouadCompleteLaw_def (r p : ℕ) (lam α : ℝ) (ω : Fin p → Bool) :
    assouadCompleteLaw r p lam α ω = Measure.sum fun k : Fin p ↦ ((p : ℝ≥0∞)⁻¹) •
      (if ω k then twoPointCompleteLaw1 r lam α else twoPointCompleteLaw0 r lam).map
        (Prod.map (assouadEmbed r p k) id) := rfl
/-- Under $1 \le p$, $0 < \lambda$, $0 \le \alpha$, and $\alpha \|J_{r,\lambda}\|_\infty \le 1/2$,
`assouadCovariateLaw r p lam α ω` is a probability measure. -/
theorem isProbabilityMeasure_assouadCovariateLaw {r p : ℕ} (hp : 1 ≤ p) {lam α : ℝ}
    (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (ω : Fin p → Bool) : IsProbabilityMeasure (assouadCovariateLaw r p lam α ω) := by
  refine ⟨?_⟩; rw [assouadCovariateLaw_def, Measure.sum_apply_of_countable]
  have hfib (k : Fin p) :
      ((twoPointCovariateBit r lam α (ω k)).map (assouadEmbed r p k)) Set.univ = 1 := by
    have _ : IsProbabilityMeasure (twoPointCovariateBit r lam α (ω k)) := by
      cases ω k <;> [dsimp [twoPointCovariateBit]; exact isProbabilityMeasure_twoPointCovariateLaw1
        r hlam hα hJ]; infer_instance
    have _ : IsProbabilityMeasure ((twoPointCovariateBit r lam α (ω k)).map (assouadEmbed r p k)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_assouadEmbed r p k).aemeasurable).mpr
        inferInstance
    exact measure_univ
  simp only [tsum_fintype, smul_apply, smul_eq_mul, hfib, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top p)
/-- Exact identity `assouadCompleteLaw r p lam α ω = completeLaw (assouadCovariateLaw r p lam α ω)
(assouadTheta r p lam α ω)`. -/
theorem assouadCompleteLaw_eq_completeLaw (r p : ℕ) (lam α : ℝ) (ω : Fin p → Bool) :
    assouadCompleteLaw r p lam α ω =
      completeLaw (assouadCovariateLaw r p lam α ω) (assouadTheta r p lam α ω) := by
  have hsf (b : Bool) : SFinite (twoPointCovariateBit r lam α b) := by
    cases b <;> dsimp [twoPointCovariateBit] <;> [skip; rw [twoPointCovariateLaw1_def]] <;>
      infer_instance
  have hfib (k : Fin p) :
      (twoPointCompleteBit r lam α (ω k)).map (Prod.map (assouadEmbed r p k) id) =
        ((twoPointCovariateBit r lam α (ω k)).map (assouadEmbed r p k)) ⊗ₘ
          logisticKernel (assouadTheta r p lam α ω) := by
    let _ := hsf (ω k)
    rw [show twoPointCompleteBit r lam α (ω k) = twoPointCovariateBit r lam α (ω k) ⊗ₘ
        (logisticKernel (assouadTheta r p lam α ω)).comap (assouadEmbed r p k)
          (measurable_assouadEmbed r p k) by
      rw [show (logisticKernel (assouadTheta r p lam α ω)).comap (assouadEmbed r p k)
          (measurable_assouadEmbed r p k) =
          logisticKernel (if ω k then twoPointTheta1 r lam α else twoPointTheta0 r lam) by
        ext x : 1; simp [logisticKernel_apply, inner_assouadEmbed_assouadTheta]]
      cases ω k
      · simp only [twoPointCompleteBit, twoPointCovariateBit, Bool.false_eq_true, ↓reduceIte,
          twoPointCompleteLaw0_eq_completeLaw, completeLaw_def]
      · simp only [twoPointCompleteBit, twoPointCovariateBit, ↓reduceIte,
          twoPointCompleteLaw1_def, completeLaw_def]]
    exact Measure.map_prodMap_compProd_comap _ _ (measurable_assouadEmbed r p k)
  let fn (k : Fin p) : Measure (AssouadSpace r p) :=
    ((p : ℝ≥0∞)⁻¹) • (twoPointCovariateBit r lam α (ω k)).map (assouadEmbed r p k)
  have _ (k : Fin p) : SFinite ((twoPointCovariateBit r lam α (ω k)).map (assouadEmbed r p k)) := by
    let _ := hsf (ω k); infer_instance
  have _ (k : Fin p) : SFinite (fn k) := inferInstance
  have _ : SFinite (assouadCovariateLaw r p lam α ω) :=
    show SFinite (Measure.sum fn) from inferInstance
  refine Measure.ext fun s hs ↦ ?_
  rw [completeLaw_def, Measure.compProd_apply hs, assouadCovariateLaw_def, lintegral_sum_measure,
    assouadCompleteLaw_def, Measure.sum_apply _ hs]
  exact tsum_congr fun k ↦ by
    rw [smul_apply, smul_eq_mul, lintegral_smul_measure, smul_eq_mul, hfib k,
      Measure.compProd_apply hs]
/-- `assouadCompleteLaw r p lam α ω` is a well-specified logistic model under `assouadTheta`. -/
theorem isWellSpecifiedLogistic_assouadCompleteLaw {r p : ℕ} (hp : 1 ≤ p) {lam α : ℝ}
    (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) (ω : Fin p → Bool) :
    IsWellSpecifiedLogistic (assouadTheta r p lam α ω) (assouadCompleteLaw r p lam α ω) := by
  let _ := isProbabilityMeasure_assouadCovariateLaw hp hlam hα hJ ω
  rw [assouadCompleteLaw_eq_completeLaw]; exact isWellSpecifiedLogistic_completeLaw _ _
/-- Under `assouadCovariateLaw r p lam α ω`, covariates have unit Euclidean norm almost surely. -/
theorem ae_norm_assouadCovariateLaw_eq_one (r p : ℕ) (lam α : ℝ) (ω : Fin p → Bool) :
    ∀ᵐ x ∂(assouadCovariateLaw r p lam α ω), ‖x‖ = 1 := by
  have hmeas : MeasurableSet {x : AssouadSpace r p | ‖x‖ = 1}ᶜ :=
    (measurableSet_eq_fun continuous_norm.measurable measurable_const).compl
  rw [ae_iff, show {x : AssouadSpace r p | ¬‖x‖ = 1} = {x | ‖x‖ = 1}ᶜ from rfl,
    assouadCovariateLaw_def, Measure.sum_apply _ hmeas, tsum_fintype, Finset.sum_eq_zero_iff]
  intro k _; rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_assouadEmbed r p k) hmeas,
    show (assouadEmbed r p k) ⁻¹' {x : AssouadSpace r p | ‖x‖ = 1}ᶜ =
      {y : TwoPointSpace r | ¬‖y‖ = 1} by ext y; simp [norm_assouadEmbed]]
  have hae : ∀ᵐ y ∂(twoPointCovariateBit r lam α (ω k)), ‖y‖ = 1 := by
    cases ω k <;> [exact ae_norm_twoPointCovariateLaw0_eq_one r lam;
      exact ae_norm_twoPointCovariateLaw1_eq_one r lam α]
  rw [ae_iff.mp hae, mul_zero]

private lemma secondMomentMatrix_assouadCovariateLaw_eq_sum {r p : ℕ} (hp : 1 ≤ p)
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (ω : Fin p → Bool) (i₁ i₂ : Fin ((2 * r + 1) + p)) :
    secondMomentMatrix (assouadCovariateLaw r p lam α ω) id i₁ i₂ = (p : ℝ)⁻¹ * ∑ k : Fin p,
      ∫ y, assouadEmbed r p k y i₁ * assouadEmbed r p k y i₂
        ∂(twoPointCovariateBit r lam α (ω k)) := by
  let _ := isProbabilityMeasure_assouadCovariateLaw hp hlam hα hJ ω
  have hsum : assouadCovariateLaw r p lam α ω = ∑ k : Fin p, ((p : ℝ≥0∞)⁻¹) •
      (twoPointCovariateBit r lam α (ω k)).map (assouadEmbed r p k) := by
    ext s hs; simp [assouadCovariateLaw_def]
  have hint : Integrable
      (fun x : EuclideanSpace ℝ (Fin ((2 * r + 1) + p)) ↦ x i₁ * x i₂)
      (assouadCovariateLaw r p lam α ω) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [ae_norm_assouadCovariateLaw_eq_one r p lam α ω] with x hx
    have h₁ : |x i₁| ≤ 1 := (Real.norm_eq_abs (x i₁) ▸ PiLp.norm_apply_le x i₁).trans hx.le
    have h₂ : |x i₂| ≤ 1 := (Real.norm_eq_abs (x i₂) ▸ PiLp.norm_apply_le x i₂).trans hx.le
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (x i₁), abs_nonneg (x i₂)]
  rw [secondMomentMatrix_apply]; dsimp only [id_eq]
  rw [hsum,
    integral_finsetSum_measure (integrable_finsetSum_measure.mp (hsum ▸ hint))]
  simp_rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    ← Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦
    integral_map (measurable_assouadEmbed r p k).aemeasurable (by fun_prop)
private lemma secondMomentMatrix_twoPointCovariateBit_eq {r : ℕ} (hr : 2 ≤ r) {lam α : ℝ}
    (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) (b : Bool) :
    secondMomentMatrix (twoPointCovariateBit r lam α b) id =
      secondMomentMatrix (twoPointCovariateLaw0 r lam) id := by
  cases b <;> [rfl; exact secondMomentMatrix_twoPointCovariateLaw1_eq_of_two_le hr hlam hα hJ]
/-- Upper-left auxiliary block of `secondMomentMatrix (assouadCovariateLaw r p lam α ω) id`. -/
theorem secondMomentMatrix_assouadCovariateLaw_castAdd {r p : ℕ} (hr : 2 ≤ r) (hp : 1 ≤ p)
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (ω : Fin p → Bool) (j₁ j₂ : Fin (2 * r + 1)) :
    secondMomentMatrix (assouadCovariateLaw r p lam α ω) id
        (Fin.castAdd p j₁) (Fin.castAdd p j₂) =
      (1 / (2 * (2 * r + 1 : ℝ))) * (if j₁ = j₂ then 1 else Real.tanh lam ^ 2) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [secondMomentMatrix_assouadCovariateLaw_eq_sum hp hlam hα hJ ω]
  simp_rw [assouadEmbed_castAdd,
    show ∀ k : Fin p, (∫ y, y j₁.castSucc * y j₂.castSucc ∂twoPointCovariateBit r lam α (ω k)) =
      secondMomentMatrix (twoPointCovariateBit r lam α (ω k)) id j₁.castSucc j₂.castSucc from
      fun _ ↦ (secondMomentMatrix_apply _ id _ _).symm,
    secondMomentMatrix_twoPointCovariateBit_eq hr hlam hα hJ,
    secondMomentMatrix_twoPointCovariateLaw0_castSucc, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; field_simp [hp_pos.ne']
/-- Off-diagonal cross-block entries of `secondMomentMatrix (assouadCovariateLaw r p lam α ω) id`.
-/
theorem secondMomentMatrix_assouadCovariateLaw_castAdd_natAdd {r p : ℕ} (hr : 2 ≤ r)
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (ω : Fin p → Bool) (j : Fin (2 * r + 1)) (ℓ : Fin p) :
    secondMomentMatrix (assouadCovariateLaw r p lam α ω) id
        (Fin.castAdd p j) (Fin.natAdd (2 * r + 1) ℓ) = 0 := by
  rw [secondMomentMatrix_assouadCovariateLaw_eq_sum ℓ.pos hlam hα hJ ω]
  simp_rw [assouadEmbed_castAdd, assouadEmbed_natAdd]
  rw [Finset.sum_eq_zero (fun k _ ↦ ?_), mul_zero]
  by_cases hℓk : ℓ = k
  · simp only [hℓk, ↓reduceIte]
    rw [show (∫ y, y j.castSucc * y (Fin.last (2 * r + 1)) ∂twoPointCovariateBit r lam α (ω k)) =
        secondMomentMatrix (twoPointCovariateBit r lam α (ω k)) id j.castSucc (Fin.last (2 * r + 1))
      from (secondMomentMatrix_apply _ id _ _).symm,
      secondMomentMatrix_twoPointCovariateBit_eq hr hlam hα hJ,
      secondMomentMatrix_twoPointCovariateLaw0_castSucc_last]
  · simp [hℓk]
theorem secondMomentMatrix_assouadCovariateLaw_natAdd_castAdd {r p : ℕ} (hr : 2 ≤ r)
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (ω : Fin p → Bool) (ℓ : Fin p) (j : Fin (2 * r + 1)) :
    secondMomentMatrix (assouadCovariateLaw r p lam α ω) id
        (Fin.natAdd (2 * r + 1) ℓ) (Fin.castAdd p j) = 0 := by
  rw [← secondMomentMatrix_transpose, Matrix.transpose_apply,
    secondMomentMatrix_assouadCovariateLaw_castAdd_natAdd hr hlam hα hJ ω j ℓ]
/-- Lower-right Assouad block of `secondMomentMatrix (assouadCovariateLaw r p lam α ω) id`. -/
theorem secondMomentMatrix_assouadCovariateLaw_natAdd {r p : ℕ} (hr : 2 ≤ r)
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (ω : Fin p → Bool) (ℓ₁ ℓ₂ : Fin p) :
    secondMomentMatrix (assouadCovariateLaw r p lam α ω) id
        (Fin.natAdd (2 * r + 1) ℓ₁) (Fin.natAdd (2 * r + 1) ℓ₂) =
      if ℓ₁ = ℓ₂ then 1 / (2 * (p : ℝ)) else 0 := by
  rw [secondMomentMatrix_assouadCovariateLaw_eq_sum ℓ₁.pos hlam hα hJ ω]
  simp_rw [assouadEmbed_natAdd]
  by_cases h12 : ℓ₁ = ℓ₂
  · subst h12; simp only [↓reduceIte]
    rw [Finset.sum_eq_single ℓ₁ (fun k _ hk ↦ by simp [Ne.symm hk])
      (fun hnot ↦ absurd (Finset.mem_univ ℓ₁) hnot)]
    simp only [↓reduceIte]
    rw [show (∫ y, y (Fin.last (2 * r + 1)) * y (Fin.last (2 * r + 1))
          ∂twoPointCovariateBit r lam α (ω ℓ₁)) =
        secondMomentMatrix (twoPointCovariateBit r lam α (ω ℓ₁)) id
          (Fin.last (2 * r + 1)) (Fin.last (2 * r + 1))
      from (secondMomentMatrix_apply _ id _ _).symm,
      secondMomentMatrix_twoPointCovariateBit_eq hr hlam hα hJ,
      secondMomentMatrix_twoPointCovariateLaw0_last]; ring
  · simp only [h12, ↓reduceIte]; rw [Finset.sum_eq_zero (fun k _ ↦ ?_), mul_zero]
    by_cases hk : ℓ₁ = k <;> [subst hk; skip] <;> simp [Ne.symm h12, *]
/-- Loewner eigenvalue lower bound
$\mathbb{E}_\omega[X X^\top] \succeq \frac{1}{2} \min\bigl\{\frac{\mathrm{sech}^2(\lambda)}{2r+1},
\frac{1}{p}\bigr\} I_{(2r+1)+p}$ for $2 \le r$ and $1 \le p$. -/
theorem posSemidef_secondMomentMatrix_assouadCovariateLaw_sub {r p : ℕ} (hr : 2 ≤ r) (hp : 1 ≤ p)
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) (ω : Fin p → Bool) :
    (secondMomentMatrix (assouadCovariateLaw r p lam α ω) id -
      ((1 / 2 : ℝ) * min (1 / ((2 * r + 1 : ℝ) * Real.cosh lam ^ 2)) (1 / (p : ℝ))) •
        (1 : Matrix (Fin ((2 * r + 1) + p)) (Fin ((2 * r + 1) + p)) ℝ)).PosSemidef := by
  let m : ℝ := 2 * r + 1; have hm_pos : 0 < m := by dsimp [m]; positivity
  let μ₀ : ℝ := (1 / 2 : ℝ) * min (1 / (m * Real.cosh lam ^ 2)) (1 / (p : ℝ))
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by
    ext i k; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, secondMomentMatrix_apply, id_eq, mul_comm,
      eq_comm], fun w ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
  rw [dotProduct, dotProduct, Fin.sum_univ_add (a := 2 * r + 1) (b := p),
    Fin.sum_univ_add (a := 2 * r + 1) (b := p), mul_add]
  have hleft (j : Fin (2 * r + 1)) :
      (secondMomentMatrix (assouadCovariateLaw r p lam α ω) id *ᵥ w) (Fin.castAdd p j) =
        (1 / (2 * m)) * ((1 / Real.cosh lam ^ 2) * w (Fin.castAdd p j) +
          Real.tanh lam ^ 2 * ∑ j' : Fin (2 * r + 1), w (Fin.castAdd p j')) := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    simp_rw [secondMomentMatrix_assouadCovariateLaw_castAdd hr hp hlam hα hJ ω,
      secondMomentMatrix_assouadCovariateLaw_castAdd_natAdd hr hlam hα hJ ω, zero_mul,
      Finset.sum_const_zero, add_zero, show ∀ j' : Fin (2 * r + 1),
        1 / (2 * (2 * r + 1 : ℝ)) * (if j = j' then 1 else Real.tanh lam ^ 2) *
          w (Fin.castAdd p j') = (1 / (2 * m)) * ((1 - Real.tanh lam ^ 2) *
            (if j = j' then w (Fin.castAdd p j') else 0) + Real.tanh lam ^ 2 * w (Fin.castAdd p j'))
        from fun _ ↦ by dsimp [m]; split_ifs <;> ring,
      ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq Finset.univ j (fun j' : Fin (2 * r + 1) ↦ w (Fin.castAdd p j')),
      Real.one_sub_tanh_sq]; simp
  have hright (ℓ : Fin p) :
      (secondMomentMatrix (assouadCovariateLaw r p lam α ω) id *ᵥ w) (Fin.natAdd (2 * r + 1) ℓ) =
        (1 / (2 * (p : ℝ))) * w (Fin.natAdd (2 * r + 1) ℓ) := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    simp_rw [secondMomentMatrix_assouadCovariateLaw_natAdd_castAdd hr hlam hα hJ ω, zero_mul,
      Finset.sum_const_zero, zero_add,
      secondMomentMatrix_assouadCovariateLaw_natAdd hr hlam hα hJ ω]
    rw [Finset.sum_eq_single ℓ (fun _ _ hne ↦ by simp [Ne.symm hne])
      (fun hnot ↦ absurd (Finset.mem_univ ℓ) hnot)]; simp
  simp_rw [hleft, hright]
  have hμ₁ : μ₀ ≤ 1 / (2 * m * Real.cosh lam ^ 2) := (mul_le_mul_of_nonneg_left (min_le_left _ _)
    (by norm_num)).trans_eq (by field_simp [hm_pos.ne', (Real.cosh_pos lam).ne'])
  have hμ₂ : μ₀ ≤ 1 / (2 * (p : ℝ)) :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq (by ring)
  refine add_le_add ?_ (by
    simp_rw [mul_left_comm _ (1 / (2 * (p : ℝ)))]; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right hμ₂ (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
  simp_rw [show ∀ j : Fin (2 * r + 1), w (Fin.castAdd p j) * ((1 / (2 * m)) *
      ((1 / Real.cosh lam ^ 2) * w (Fin.castAdd p j) +
        Real.tanh lam ^ 2 * ∑ j' : Fin (2 * r + 1), w (Fin.castAdd p j'))) =
    (1 / (2 * m * Real.cosh lam ^ 2)) * (w (Fin.castAdd p j) * w (Fin.castAdd p j)) +
    ((1 / (2 * m)) * Real.tanh lam ^ 2 * ∑ j' : Fin (2 * r + 1), w (Fin.castAdd p j')) *
      w (Fin.castAdd p j) from fun _ ↦ by field_simp [hm_pos.ne', (Real.cosh_pos lam).ne']]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right hμ₁ (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
    (by rw [mul_assoc _ (∑ _, _), ← sq]; positivity)
/-- Under the curvature bound, `assouadCovariateLaw r p lam α ω` lies in $\mathcal{P}_\mu$. -/
theorem isCovariateLaw_assouadCovariateLaw {r p : ℕ} (hr : 2 ≤ r) (hp : 1 ≤ p)
    {lam α μ : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (hμ : μ ≤ (1 / 2) * min (1 / ((2 * r + 1 : ℝ) * Real.cosh lam ^ 2)) (1 / (p : ℝ)))
    (ω : Fin p → Bool) : IsCovariateLaw μ (assouadCovariateLaw r p lam α ω) := by
  let _ := isProbabilityMeasure_assouadCovariateLaw hp hlam hα hJ ω
  have hnorm : ∀ᵐ x ∂(assouadCovariateLaw r p lam α ω), ‖x‖ ≤ 1 :=
    (ae_norm_assouadCovariateLaw_eq_one r p lam α ω).mono fun _ h ↦ h.le
  refine isCovariateLaw_of_forall_dotProduct_secondMomentMatrix hnorm fun v ↦ ?_
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (posSemidef_secondMomentMatrix_assouadCovariateLaw_sub hr hp hlam hα hJ ω)).2 (WithLp.ofLp v)
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, EuclideanSpace.dotProduct_ofLp_self] at hpsd
  nlinarith [sq_nonneg ‖v‖]

/-! ### Neighboring-vertex observed-data $\chi^2$-divergence bounds -/

/-- Single-sample observed-data distribution $Q_\omega$ of `(Y, M, Z)` under MCAR rate `q`. -/
noncomputable def assouadObservedLaw (r p : ℕ) (lam α q : ℝ) (ω : Fin p → Bool) :
    Measure (Bool × (Fin ((2 * r + 1) + p) → Bool) × EuclideanSpace ℝ (Fin ((2 * r + 1) + p))) :=
  observedLaw (assouadCovariateLaw r p lam α ω) (assouadTheta r p lam α ω) (fun _ ↦ q)
lemma assouadObservedLaw_def (r p : ℕ) (lam α q : ℝ) (ω : Fin p → Bool) :
    assouadObservedLaw r p lam α q ω =
      observedLaw (assouadCovariateLaw r p lam α ω) (assouadTheta r p lam α ω) (fun _ ↦ q) := rfl
/-- Under the validity conditions, `assouadObservedLaw r p lam α q ω` is a probability measure. -/
theorem isProbabilityMeasure_assouadObservedLaw {r p : ℕ} (hp : 1 ≤ p) {lam α : ℝ}
    (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (q : ℝ) (ω : Fin p → Bool) : IsProbabilityMeasure (assouadObservedLaw r p lam α q ω) := by
  let _ := isProbabilityMeasure_assouadCovariateLaw hp hlam hα hJ ω
  rw [assouadObservedLaw_def]; infer_instance

private abbrev AugSpace (r p : ℕ) : Type := Fin p × TwoPointObs r × (Fin p → Bool)
private def spliceMask (r p : ℕ) (ℓ : Fin p)
    (mm : (Fin ((2 * r + 1) + 1) → Bool) × (Fin p → Bool)) : Fin ((2 * r + 1) + p) → Bool :=
  Fin.addCases (fun j : Fin (2 * r + 1) ↦ mm.1 j.castSucc)
    (fun j : Fin p ↦ if j = ℓ then mm.1 (Fin.last (2 * r + 1)) else mm.2 j)
private noncomputable def assouadObsLift (r p : ℕ) (z : AugSpace r p) : AssouadObs r p :=
  (z.2.1.1, spliceMask r p z.1 (z.2.1.2.1, z.2.2), assouadEmbed r p z.1 z.2.1.2.2)
private lemma measurable_assouadObsLift (r p : ℕ) : Measurable (assouadObsLift r p) := by
  let sm (t : Fin p × (Fin ((2 * r + 1) + 1) → Bool) × (Fin p → Bool)) :=
    spliceMask r p t.1 (t.2.1, t.2.2)
  have hm : Measurable fun z : AugSpace r p ↦ spliceMask r p z.1 (z.2.1.2.1, z.2.2) :=
    (Measurable.of_discrete (f := sm)).comp (measurable_fst.prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd)))
  have hz_tp : Measurable fun z : AugSpace r p ↦ WithLp.ofLp z.2.1.2.2 :=
    (EuclideanSpace.equiv (Fin ((2 * r + 1) + 1)) ℝ).continuous.measurable.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  have hz : Measurable fun z : AugSpace r p ↦ assouadEmbed r p z.1 z.2.1.2.2 := by
    unfold assouadEmbed
    refine (EuclideanSpace.equiv (Fin ((2 * r + 1) + p)) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i)
    · simp only [Fin.addCases_left]; exact (measurable_pi_apply j.castSucc).comp hz_tp
    · simp only [Fin.addCases_right]
      exact Measurable.ite (measurableSet_eq_fun measurable_const measurable_fst)
        ((measurable_pi_apply (Fin.last (2 * r + 1))).comp hz_tp) measurable_const
  exact (measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk (hm.prodMk hz)
private lemma assouadEmbed_maskVec_eq (r p : ℕ) (ℓ : Fin p)
    (m_tp : Fin ((2 * r + 1) + 1) → Bool) (m_aux : Fin p → Bool) (x : TwoPointSpace r) :
    assouadEmbed r p ℓ (maskVec m_tp x) =
      maskVec (spliceMask r p ℓ (m_tp, m_aux)) (assouadEmbed r p ℓ x) := by
  ext i; refine Fin.addCases (fun j ↦ by simp [spliceMask, maskVec_apply]) (fun j ↦ ?_) i
  simp only [assouadEmbed_natAdd, maskVec_apply, spliceMask, Fin.addCases_right]
  by_cases hj : j = ℓ <;> simp [hj]
private lemma map_spliceMask_mcarMaskMeasure (r p : ℕ) (ℓ : Fin p) (q : ℝ) :
    ((mcarMaskMeasure (fun _ : Fin ((2 * r + 1) + 1) ↦ q)).prod
        (mcarMaskMeasure (fun _ : Fin p ↦ q))).map (spliceMask r p ℓ) =
      mcarMaskMeasure (fun _ : Fin ((2 * r + 1) + p) ↦ q) := by
  let μb : Measure Bool := bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one q)
  refine Measure.ext_of_singleton fun M ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton M)]
  let m₀ : Fin ((2 * r + 1) + 1) → Bool :=
    Fin.lastCases (M (Fin.natAdd (2 * r + 1) ℓ)) (fun j ↦ M (Fin.castAdd p j))
  let u₀ (b : Bool) : Fin p → Bool := Function.update (fun j ↦ M (Fin.natAdd (2 * r + 1) j)) ℓ b
  have hpre : spliceMask r p ℓ ⁻¹' {M} = ({m₀} : Set _) ×ˢ ({u₀ false} ∪ {u₀ true}) := by
    ext ⟨m_tp, m_aux⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_union]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
    · ext i; refine Fin.lastCases
        (by simpa [spliceMask, m₀] using congrFun h (Fin.natAdd (2 * r + 1) ℓ))
        (fun j ↦ by simpa [spliceMask, m₀] using congrFun h (Fin.castAdd p j)) i
    · have h3 (j : Fin p) (hne : j ≠ ℓ) : m_aux j = M (Fin.natAdd (2 * r + 1) j) := by
        simpa [spliceMask, hne] using congrFun h (Fin.natAdd (2 * r + 1) j)
      cases hb : m_aux ℓ <;> [left; right] <;>
        (ext j; by_cases hj : j = ℓ <;> [subst hj; skip] <;> simp [u₀, *])
    · rintro ⟨rfl, rfl | rfl⟩ <;>
      · ext i; refine Fin.addCases (fun j ↦ by simp [spliceMask, m₀]) (fun j ↦ ?_) i
        by_cases hj : j = ℓ <;> [subst hj; skip] <;> simp [spliceMask, m₀, u₀, *]
  have hne_u : u₀ false ≠ u₀ true := fun h ↦ by have := congrFun h ℓ; simp [u₀] at this
  rw [hpre, Measure.prod_prod,
    measure_union (Set.disjoint_singleton.mpr hne_u) (measurableSet_singleton _)]
  simp only [mcarMaskMeasure_def, Measure.pi_singleton]
  change (∏ i : Fin ((2 * r + 1) + 1), μb {m₀ i}) *
      ((∏ j : Fin p, μb {u₀ false j}) + ∏ j : Fin p, μb {u₀ true j}) =
    ∏ i : Fin ((2 * r + 1) + p), μb {M i}
  rw [Fin.prod_univ_castSucc (n := 2 * r + 1),
    Fin.prod_univ_add (fun i : Fin ((2 * r + 1) + p) ↦ μb {M i})]
  have hu (b : Bool) : (∏ j : Fin p, μb {u₀ b j}) =
      μb {b} * ∏ j ∈ Finset.univ.erase ℓ, μb {M (Fin.natAdd (2 * r + 1) j)} := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ μb {u₀ b j}) (Finset.mem_univ ℓ)]
    simp only [u₀, Function.update_self]; congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hb_sum : μb {false} + μb {true} = 1 := by
    rw [← measure_union (Set.disjoint_singleton.mpr Bool.false_ne_true)
      (measurableSet_singleton true),
      show ({false} : Set Bool) ∪ ({true} : Set Bool) = Set.univ by ext b; cases b <;> simp]
    exact measure_univ
  rw [hu false, hu true, ← add_mul, hb_sum, one_mul]
  simp only [m₀, Fin.lastCases_castSucc, Fin.lastCases_last, mul_assoc]; congr 1
  exact Finset.mul_prod_erase Finset.univ (fun j ↦ μb {M (Fin.natAdd (2 * r + 1) j)})
    (Finset.mem_univ ℓ)

private noncomputable abbrev twoPointObservedBit (r : ℕ) (lam α q : ℝ) (b : Bool) :
    Measure (TwoPointObs r) :=
  if b then twoPointObservedLaw1 r lam α q else twoPointObservedLaw0 r lam q
private noncomputable def assouadAugLaw (r p : ℕ) (lam α q : ℝ) (ω : Fin p → Bool) :
    Measure (AugSpace r p) := Measure.sum fun ℓ : Fin p ↦ ((p : ℝ≥0∞)⁻¹) •
      (((twoPointObservedBit r lam α q (ω ℓ)).prod
        (mcarMaskMeasure (fun _ : Fin p ↦ q))).map (fun bm ↦ (ℓ, bm)))
private lemma isProbabilityMeasure_twoPointObservedBit (r : ℕ) {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (q : ℝ) (b : Bool) : IsProbabilityMeasure (twoPointObservedBit r lam α q b) := by
  cases b <;> [dsimp [twoPointObservedBit]; exact isProbabilityMeasure_twoPointObservedLaw1
    r hlam hα hJ q]; infer_instance
private lemma lintegral_assouadAugLaw (r p : ℕ) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (q : ℝ) (ω : Fin p → Bool) {g : AugSpace r p → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g z ∂(assouadAugLaw r p lam α q ω)) = ∑ ℓ : Fin p, ((p : ℝ≥0∞)⁻¹) *
      ∫⁻ obs, (∫⁻ m_aux, g (ℓ, obs, m_aux) ∂(mcarMaskMeasure (fun _ : Fin p ↦ q)))
        ∂(twoPointObservedBit r lam α q (ω ℓ)) := by
  rw [assouadAugLaw, lintegral_sum_measure, tsum_fintype]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  let _ := isProbabilityMeasure_twoPointObservedBit r hlam hα hJ q (ω ℓ)
  have hsec : Measurable fun bm : TwoPointObs r × (Fin p → Bool) ↦ (ℓ, bm) :=
    measurable_const.prodMk measurable_id
  change (∫⁻ z, g z ∂(((p : ℝ≥0∞)⁻¹) • (((twoPointObservedBit r lam α q (ω ℓ)).prod
    (mcarMaskMeasure (fun _ : Fin p ↦ q))).map (fun bm ↦ (ℓ, bm))))) = _
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hg hsec,
    lintegral_prod _ (show Measurable fun a : TwoPointObs r × (Fin p → Bool) ↦ g (ℓ, a) from
      hg.comp hsec).aemeasurable]
private lemma isProbabilityMeasure_assouadAugLaw {r p : ℕ} (hp : 1 ≤ p) {lam α : ℝ}
    (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (q : ℝ) (ω : Fin p → Bool) : IsProbabilityMeasure (assouadAugLaw r p lam α q ω) := by
  refine ⟨?_⟩; rw [← lintegral_one, lintegral_assouadAugLaw r p hlam hα hJ q ω measurable_const]
  have hfib (ℓ : Fin p) : (∫⁻ _, (∫⁻ _, (1 : ℝ≥0∞) ∂(mcarMaskMeasure (fun _ : Fin p ↦ q)))
      ∂(twoPointObservedBit r lam α q (ω ℓ))) = 1 := by
    let _ := isProbabilityMeasure_twoPointObservedBit r hlam hα hJ q (ω ℓ); simp
  simp_rw [hfib, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top p)
private lemma map_prod_prod_eq {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ : Measure α) (ν : Measure β) (τ : Measure γ)
    [SFinite ν] [SFinite τ] {f : (α × β) × γ → δ} (hf : Measurable f) :
    ((μ.prod ν).prod τ).map f = (μ.prod (ν.prod τ)).map (fun p ↦ f ((p.1, p.2.1), p.2.2)) := by
  have hf' : Measurable fun p : α × β × γ ↦ f ((p.1, p.2.1), p.2.2) :=
    hf.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  ext s hs; have h1 : Measurable fun ab : α × β ↦ τ (Prod.mk ab ⁻¹' (f ⁻¹' s)) :=
    show Measurable fun ab : α × β ↦ (Kernel.const (α × β) τ) ab (Prod.mk ab ⁻¹' (f ⁻¹' s)) from
      Kernel.measurable_kernel_prodMk_left (hf hs)
  rw [Measure.map_apply hf hs, Measure.map_apply hf' hs, Measure.prod_apply (hf hs),
    lintegral_prod _ h1.aemeasurable, Measure.prod_apply (hf' hs)]
  exact lintegral_congr fun a ↦
    (Measure.prod_apply ((hf' hs).preimage (measurable_const.prodMk measurable_id))).symm
private lemma assouadObservedLaw_eq_map_aug (r p : ℕ) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (q : ℝ) (ω : Fin p → Bool) :
    (assouadAugLaw r p lam α q ω).map (assouadObsLift r p) = assouadObservedLaw r p lam α q ω := by
  let M_tp := mcarMaskMeasure (fun _ : Fin ((2 * r + 1) + 1) ↦ q)
  let M_aux := mcarMaskMeasure (fun _ : Fin p ↦ q)
  let M_full := mcarMaskMeasure (fun _ : Fin ((2 * r + 1) + p) ↦ q)
  let P_map (ℓ : Fin p) :=
    (twoPointCompleteBit r lam α (ω ℓ)).map (Prod.map (assouadEmbed r p ℓ) id)
  have hlift_meas := measurable_assouadObsLift r p
  have hP_prob (ℓ : Fin p) : IsProbabilityMeasure (twoPointCompleteBit r lam α (ω ℓ)) := by
    cases ω ℓ <;> dsimp [twoPointCompleteBit] <;> [infer_instance; (
      let _ := isProbabilityMeasure_twoPointCovariateLaw1 r hlam hα hJ
      rw [twoPointCompleteLaw1_def]; infer_instance)]
  have hfib (ℓ : Fin p) :
      ((((twoPointObservedBit r lam α q (ω ℓ)).prod M_aux).map (fun bm ↦ (ℓ, bm))).map
        (assouadObsLift r p)) = observedLawOfComplete (P_map ℓ) (fun _ ↦ q) := by
    let P := twoPointCompleteBit r lam α (ω ℓ); let _ := hP_prob ℓ
    let _ := isProbabilityMeasure_twoPointObservedBit r hlam hα hJ q (ω ℓ)
    have hobs_bit : twoPointObservedBit r lam α q (ω ℓ) = (P.prod M_tp).map toObservation := by
      dsimp only [P]; cases ω ℓ <;> simp [twoPointObservedBit, twoPointCompleteBit, M_tp,
        twoPointObservedLaw0_def, twoPointObservedLaw1_def, observedLaw_def,
        ← twoPointCompleteLaw0_eq_completeLaw, ← twoPointCompleteLaw1_def,
        observedLawOfComplete_def]
    let liftAt : TwoPointObs r × (Fin p → Bool) → AssouadObs r p :=
      fun b ↦ assouadObsLift r p (ℓ, b)
    have hsec : Measurable fun bm : TwoPointObs r × (Fin p → Bool) ↦ (ℓ, bm) :=
      measurable_const.prodMk measurable_id
    have hliftAt : Measurable liftAt := hlift_meas.comp hsec
    have hprod1 : ((P.prod M_tp).map toObservation).prod M_aux =
        ((P.prod M_tp).prod M_aux).map (Prod.map toObservation id) := by
      conv_lhs => rw [← Measure.map_id (μ := M_aux)]
      exact Measure.map_prod_map _ _ measurable_toObservation measurable_id
    have hemb_m : Measurable (Prod.map (assouadEmbed r p ℓ) (id : Bool → Bool)) :=
      (measurable_assouadEmbed r p ℓ).prodMap measurable_id
    have hprod2 : (P_map ℓ).prod M_full = (P.prod (M_tp.prod M_aux)).map
        (Prod.map (Prod.map (assouadEmbed r p ℓ) id) (spliceMask r p ℓ)) := by
      rw [show M_full = (M_tp.prod M_aux).map (spliceMask r p ℓ) from
        (map_spliceMask_mcarMaskMeasure r p ℓ q).symm]
      exact Measure.map_prod_map P (M_tp.prod M_aux) hemb_m Measurable.of_discrete
    rw [Measure.map_map hlift_meas hsec, show (assouadObsLift r p ∘ fun bm ↦ (ℓ, bm)) = liftAt
        from rfl, hobs_bit, hprod1,
      Measure.map_map hliftAt (measurable_toObservation.prodMap measurable_id),
      map_prod_prod_eq P M_tp M_aux (hliftAt.comp (measurable_toObservation.prodMap measurable_id)),
      observedLawOfComplete_def, show mcarMaskMeasure (fun _ ↦ q) = M_full from rfl, hprod2,
      Measure.map_map measurable_toObservation (hemb_m.prodMap Measurable.of_discrete)]
    refine congrArg (fun f ↦ Measure.map f (P.prod (M_tp.prod M_aux)))
      (funext fun ⟨⟨x, y⟩, m_tp, m_aux⟩ ↦ ?_)
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq, liftAt, assouadObsLift]
    rw [toObservation_def, toObservation_def, assouadEmbed_maskVec_eq]
  have _ (ℓ : Fin p) : SFinite (P_map ℓ) := by
    let _ := hP_prob ℓ
    have _ : IsProbabilityMeasure (P_map ℓ) := (Measure.isProbabilityMeasure_map_iff
      ((measurable_assouadEmbed r p ℓ).prodMap measurable_id).aemeasurable).mpr inferInstance
    infer_instance
  have hsum_prod : (Measure.sum fun ℓ : Fin p ↦ ((p : ℝ≥0∞)⁻¹) • P_map ℓ).prod M_full =
      Measure.sum fun ℓ : Fin p ↦ ((p : ℝ≥0∞)⁻¹) • ((P_map ℓ).prod M_full) := by
    have _ (ℓ : Fin p) : SFinite (((p : ℝ≥0∞)⁻¹) • P_map ℓ) := inferInstance
    ext s hs; rw [Measure.prod_apply hs, lintegral_sum_measure, Measure.sum_apply _ hs]
    exact tsum_congr fun ℓ ↦ by rw [lintegral_smul_measure, smul_apply, Measure.prod_apply hs]
  rw [assouadObservedLaw_def, observedLaw_def, ← assouadCompleteLaw_eq_completeLaw,
    observedLawOfComplete_def, show mcarMaskMeasure (fun _ ↦ q) = M_full from rfl,
    assouadCompleteLaw_def]
  change (assouadAugLaw r p lam α q ω).map (assouadObsLift r p) =
    ((Measure.sum fun ℓ : Fin p ↦ ((p : ℝ≥0∞)⁻¹) • P_map ℓ).prod M_full).map toObservation
  rw [hsum_prod, Measure.map_sum measurable_toObservation.aemeasurable,
    assouadAugLaw, Measure.map_sum hlift_meas.aemeasurable]
  congr 1; funext ℓ
  rw [Measure.map_smul (hf := hlift_meas.aemeasurable),
    Measure.map_smul (hf := measurable_toObservation.aemeasurable), hfib ℓ]; rfl

private noncomputable def assouadAugDensity (r p : ℕ) (lam α : ℝ) (k : Fin p) (z : AugSpace r p) :
    ℝ≥0∞ := if z.1 = k then ENNReal.ofReal (twoPointObsLikelihoodRatio r lam α z.2.1) else 1
private lemma measurable_assouadAugDensity (r p : ℕ) (lam α : ℝ) (k : Fin p) :
    Measurable (assouadAugDensity r p lam α k) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    ((measurable_twoPointObsLikelihoodRatio r lam α).ennreal_ofReal.comp
      (measurable_fst.comp measurable_snd)) measurable_const
private lemma assouadAugLaw_flip_eq_withDensity (r p : ℕ) {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 ≤ α) (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (q : ℝ) {ω : Fin p → Bool} {k : Fin p} (hωk : ω k = false) :
    assouadAugLaw r p lam α q (hypercubeFlip ω k) =
      (assouadAugLaw r p lam α q ω).withDensity (assouadAugDensity r p lam α k) := by
  have hf_meas := measurable_assouadAugDensity r p lam α k; refine Measure.ext fun s hs ↦ ?_
  have h1_meas : Measurable (s.indicator (fun _ : AugSpace r p ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, ← lintegral_indicator_one hs,
    show s.indicator (1 : AugSpace r p → ℝ≥0∞) = s.indicator (fun _ ↦ 1) from rfl,
    lintegral_assouadAugLaw r p hlam hα hJ q (hypercubeFlip ω k) h1_meas,
    lintegral_assouadAugLaw r p hlam hα hJ q ω (hf_meas.indicator hs)]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; congr 1
  by_cases hℓk : ℓ = k
  · subst hℓk
    have hsec_m : Measurable fun x : TwoPointObs r × (Fin p → Bool) ↦ (ℓ, x) :=
      measurable_const.prodMk measurable_id
    simp only [hypercubeFlip_self, hωk, Bool.not_false, twoPointObservedBit, ↓reduceIte,
      Bool.false_eq_true, twoPointObservedLaw1_eq_withDensity r hlam hα hJ q]
    rw [lintegral_withDensity_eq_lintegral_mul _
      (measurable_twoPointObsLikelihoodRatio r lam α).ennreal_ofReal
      (show Measurable fun obs ↦ ∫⁻ m_aux, s.indicator (fun _ ↦ 1) (ℓ, obs, m_aux)
        ∂(mcarMaskMeasure fun _ ↦ q) from (h1_meas.comp hsec_m).lintegral_prod_right')]
    refine lintegral_congr fun obs ↦ ?_
    simp_rw [show ∀ m_aux : Fin p → Bool, (s.indicator (assouadAugDensity r p lam α ℓ))
        (ℓ, obs, m_aux) = ENNReal.ofReal (twoPointObsLikelihoodRatio r lam α obs) *
          s.indicator (fun _ ↦ 1) (ℓ, obs, m_aux) from fun m_aux ↦ by
      by_cases hmem : (ℓ, obs, m_aux) ∈ s <;> simp [assouadAugDensity, hmem]]
    have hobs_m : Measurable fun m_aux : Fin p → Bool ↦ (obs, m_aux) :=
      measurable_const.prodMk measurable_id
    exact (lintegral_const_mul _ ((h1_meas.comp hsec_m).comp hobs_m)).symm
  · rw [hypercubeFlip_of_ne ω hℓk]
    refine lintegral_congr fun obs ↦ lintegral_congr fun m_aux ↦ ?_
    by_cases hmem : (ℓ, obs, m_aux) ∈ s <;> simp [assouadAugDensity, hℓk, hmem]
/-- Data-processing and uniform-mixture attenuation bound
$\chi^2(Q_{\omega^{(k)}}, Q_\omega) \le \frac{1}{p} \chi^2(Q_1, Q_0)$ when $\omega_k =
\mathrm{false}$. -/
theorem chiSqDiv_assouadObservedLaw_flip_le_div_twoPoint (r : ℕ) {p : ℕ} (hp : 1 ≤ p)
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (q : ℝ) {ω : Fin p → Bool} {k : Fin p} (hωk : ω k = false) :
    chiSqDiv (assouadObservedLaw r p lam α q (hypercubeFlip ω k))
        (assouadObservedLaw r p lam α q ω) ≤
      ((p : ℝ≥0∞)⁻¹) *
        chiSqDiv (twoPointObservedLaw1 r lam α q) (twoPointObservedLaw0 r lam q) := by
  let _ := isProbabilityMeasure_assouadAugLaw hp hlam hα hJ q ω
  let _ := isProbabilityMeasure_assouadAugLaw hp hlam hα hJ q (hypercubeFlip ω k)
  let _ := isProbabilityMeasure_twoPointObservedLaw1 r hlam hα hJ q
  rw [← assouadObservedLaw_eq_map_aug r p hlam hα hJ q (hypercubeFlip ω k),
    ← assouadObservedLaw_eq_map_aug r p hlam hα hJ q ω]
  refine (chiSqDiv_map_le _ _ (measurable_assouadObsLift r p)).trans (le_of_eq ?_)
  have hac : assouadAugLaw r p lam α q (hypercubeFlip ω k) ≪ assouadAugLaw r p lam α q ω := by
    rw [assouadAugLaw_flip_eq_withDensity r p hlam hα hJ q hωk]
    exact withDensity_absolutelyContinuous _ _
  have hrn : (assouadAugLaw r p lam α q (hypercubeFlip ω k)).rnDeriv
      (assouadAugLaw r p lam α q ω) =ᵐ[assouadAugLaw r p lam α q ω]
      assouadAugDensity r p lam α k := by
    rw [assouadAugLaw_flip_eq_withDensity r p hlam hα hJ q hωk]
    exact Measure.rnDeriv_withDensity _ (measurable_assouadAugDensity r p lam α k)
  have hg_meas : Measurable fun z : AugSpace r p ↦
      ENNReal.ofReal (((assouadAugDensity r p lam α k z).toReal - 1) ^ 2) := by
    have := measurable_assouadAugDensity r p lam α k; fun_prop
  rw [chiSqDiv_of_ac hac, lintegral_congr_ae (hrn.mono fun z hz ↦ by rw [hz]),
    lintegral_assouadAugLaw r p hlam hα hJ q ω hg_meas,
    Finset.sum_eq_single k (fun ℓ _ hℓk ↦ by simp [assouadAugDensity, hℓk])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp only [twoPointObservedBit, hωk, Bool.false_eq_true, ↓reduceIte, assouadAugDensity,
    lintegral_const, measure_univ, mul_one]
  congr 1; rw [chiSqDiv_of_ac (twoPointObservedLaw1_absolutelyContinuous r hlam hα hJ q)]
  exact lintegral_congr_ae ((rnDeriv_twoPointObservedLaw1_ae r hlam hα hJ q).mono fun _ h ↦ by
    dsimp only at h ⊢; rw [h])
/-- Single-sample neighboring-vertex $\chi^2$-divergence bound
$\chi^2(Q_{\omega^{(k)}}, Q_\omega) \le \frac{C q \alpha^2}{p} \mathcal{B}_{2r+1, \lambda, q}$. -/
theorem chiSqDiv_assouadObservedLaw_flip_le (r : ℕ) {p : ℕ} (hp : 1 ≤ p)
    {lam α q : ℝ} (hlam : 0 < lam) (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hα : 0 < α) (hαq : α ^ 2 ≤ q)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    {ω : Fin p → Bool} {k : Fin p} (hωk : ω k = false) :
    chiSqDiv (assouadObservedLaw r p lam α q (hypercubeFlip ω k))
        (assouadObservedLaw r p lam α q ω) ≤
      ENNReal.ofReal (twoPointChiSqConst * q * α ^ 2 / (p : ℝ) * missingMomentBoundB r lam q) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  refine (chiSqDiv_assouadObservedLaw_flip_le_div_twoPoint r hp hlam hα.le hJ q hωk).trans
    ((mul_le_mul_of_nonneg_left (chiSqDiv_twoPointObservedLaw1_le r hlam hq hα hαq hJ)
      zero_le).trans_eq ?_)
  rw [show ((p : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / (p : ℝ)) by
      rw [one_div, ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
/-- $n$-sample neighboring-vertex observed-data $\chi^2$-divergence bound
$\chi^2(Q_{\omega^{(k)}}^{\otimes n}, Q_\omega^{\otimes n}) \le
\exp\bigl(\frac{C n q \alpha^2}{p} \mathcal{B}_{2r+1, \lambda, q}\bigr) - 1$. -/
theorem chiSqDiv_iidObservedLaw_assouad_flip_le (n r : ℕ) {p : ℕ} (hp : 1 ≤ p)
    {lam α q : ℝ} (hlam : 0 < lam) (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hα : 0 < α) (hαq : α ^ 2 ≤ q)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    {ω : Fin p → Bool} {k : Fin p} (hωk : ω k = false) :
    chiSqDiv
        (iidObservedLaw n (assouadCovariateLaw r p lam α (hypercubeFlip ω k))
          (assouadTheta r p lam α (hypercubeFlip ω k)) (fun _ ↦ q))
        (iidObservedLaw n (assouadCovariateLaw r p lam α ω)
          (assouadTheta r p lam α ω) (fun _ ↦ q)) ≤
      ENNReal.ofReal (Real.exp (twoPointChiSqConst * (n : ℝ) * q * α ^ 2 / (p : ℝ) *
        missingMomentBoundB r lam q) - 1) := by
  let _ := isProbabilityMeasure_assouadObservedLaw hp hlam hα.le hJ q (hypercubeFlip ω k)
  let _ := isProbabilityMeasure_assouadObservedLaw hp hlam hα.le hJ q ω
  have hq_pos : 0 < q := hq.1; have hB_pos := missingMomentBoundB_pos r hlam hq_pos
  have hc : 0 ≤ twoPointChiSqConst * q * α ^ 2 / (p : ℝ) * missingMomentBoundB r lam q := by
    have := twoPointChiSqConst_pos; positivity
  rw [iidObservedLaw_def, iidObservedLaw_def, ← assouadObservedLaw_def, ← assouadObservedLaw_def]
  refine (chiSqDiv_pi_const_le_exp_sub_one n _ _ hc
    (chiSqDiv_assouadObservedLaw_flip_le r hp hlam hq hα hαq hJ hωk)).trans_eq ?_
  congr 2; congr 1; ring
/-- Existential single-sample and $n$-sample observed-data $\chi^2$-divergence bounds along
neighboring Assouad hypercube edges. -/
theorem exists_assouadObserved_chiSqDiv_le :
    ∃ C > 0, ∀ (r : ℕ) {p : ℕ} {lam α q : ℝ} {ω : Fin p → Bool} {k : Fin p},
      1 ≤ p → 0 < lam → q ∈ Set.Ioc (0 : ℝ) 1 → 0 < α → α ^ 2 ≤ q →
      (∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2) → ω k = false →
      chiSqDiv (assouadObservedLaw r p lam α q (hypercubeFlip ω k))
          (assouadObservedLaw r p lam α q ω) ≤
        ENNReal.ofReal (C * q * α ^ 2 / (p : ℝ) * missingMomentBoundB r lam q) ∧
      ∀ n : ℕ, chiSqDiv
          (iidObservedLaw n (assouadCovariateLaw r p lam α (hypercubeFlip ω k))
            (assouadTheta r p lam α (hypercubeFlip ω k)) (fun _ ↦ q))
          (iidObservedLaw n (assouadCovariateLaw r p lam α ω)
            (assouadTheta r p lam α ω) (fun _ ↦ q)) ≤
        ENNReal.ofReal
          (Real.exp (C * (n : ℝ) * q * α ^ 2 / (p : ℝ) * missingMomentBoundB r lam q) - 1) :=
  ⟨twoPointChiSqConst, twoPointChiSqConst_pos, fun r _ _ _ _ _ _ hp hlam hq hα hαq hJ hωk ↦
    ⟨chiSqDiv_assouadObservedLaw_flip_le r hp hlam hq hα hαq hJ hωk,
     fun n ↦ chiSqDiv_iidObservedLaw_assouad_flip_le n r hp hlam hq hα hαq hJ hωk⟩⟩

/-! ### Shifted hyperbolic factor $G_\lambda$ and generic Assouad minimax reduction -/

/-- Shifted hyperbolic growth factor $G_\lambda := 2 + \sinh^{-2}(\lambda)$. -/
noncomputable def witnessFactorG (lam : ℝ) : ℝ := 2 + 1 / Real.sinh lam ^ 2
lemma witnessFactorG_def (lam : ℝ) : witnessFactorG lam = 2 + 1 / Real.sinh lam ^ 2 := rfl
/-- Uniform lower bound $2 \le G_\lambda$. -/
lemma two_le_witnessFactorG (lam : ℝ) : 2 ≤ witnessFactorG lam := by
  rw [witnessFactorG_def]; linarith [show (0 : ℝ) ≤ 1 / Real.sinh lam ^ 2 by positivity]
/-- Strict positivity $0 < G_\lambda$. -/
lemma witnessFactorG_pos (lam : ℝ) : 0 < witnessFactorG lam :=
  lt_of_lt_of_le zero_lt_two (two_le_witnessFactorG lam)
/-- Squared $L^\infty$ bound $J_{r, \lambda}(t)^2 \le (G_\lambda)^{2r+1}$ via `witnessFactorG`. -/
theorem dualWitnessJ_sq_le_witnessFactorG_pow (r : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    (t : Fin (2 * r + 1) → Bool) :
    (dualWitnessJ r lam t) ^ 2 ≤ (witnessFactorG lam) ^ (2 * r + 1) := by
  rw [witnessFactorG_def]; exact dualWitnessJ_sq_le r hlam t
/-- Sufficient condition $\alpha^2 (G_\lambda)^{2r+1} \le 1 / 4$ ensuring
$\alpha |J_{r, \lambda}(t)| \le 1 / 2$ across all Boolean sign vectors $t$. -/
theorem mul_abs_dualWitnessJ_le_half_of_witnessFactorG (r : ℕ) {lam α : ℝ} (hlam : lam ≠ 0)
    (hbound : α ^ 2 * (witnessFactorG lam) ^ (2 * r + 1) ≤ 1 / 4) (t : Fin (2 * r + 1) → Bool) :
    α * |dualWitnessJ r lam t| ≤ 1 / 2 := by
  have hsq : (α * |dualWitnessJ r lam t|) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    calc (α * |dualWitnessJ r lam t|) ^ 2 = α ^ 2 * (dualWitnessJ r lam t) ^ 2 := by
          rw [mul_pow, sq_abs]
      _ ≤ α ^ 2 * (witnessFactorG lam) ^ (2 * r + 1) :=
          mul_le_mul_of_nonneg_left (dualWitnessJ_sq_le_witnessFactorG_pow r hlam t) (sq_nonneg α)
      _ ≤ (1 / 2 : ℝ) ^ 2 := by linarith
  nlinarith
/-- Total-variation attenuation $\mathrm{TV}(Q_{\omega^{(k)}}^{\otimes n}, Q_\omega^{\otimes n})
\le 1 / 2$ along neighboring Assouad hypercube edges. -/
theorem probTvDist_iidObservedLaw_assouad_flip_le_half (n r : ℕ) {p : ℕ} (hp : 1 ≤ p)
    {lam α q : ℝ} (hlam : 0 < lam) (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hα : 0 < α) (hαq : α ^ 2 ≤ q)
    (hJ : ∀ t : Fin (2 * r + 1) → Bool, α * |dualWitnessJ r lam t| ≤ 1 / 2)
    (hn_chi : twoPointChiSqConst * (n : ℝ) * q * α ^ 2 / (p : ℝ) *
      missingMomentBoundB r lam q ≤ Real.log 2) {ω : Fin p → Bool} {k : Fin p}
    (hωk : ω k = false) :
    probTvDist
        (iidObservedLaw n (assouadCovariateLaw r p lam α (hypercubeFlip ω k))
          (assouadTheta r p lam α (hypercubeFlip ω k)) (fun _ ↦ q))
        (iidObservedLaw n (assouadCovariateLaw r p lam α ω)
          (assouadTheta r p lam α ω) (fun _ ↦ q)) ≤ 1 / 2 := by
  let _ := isProbabilityMeasure_assouadObservedLaw hp hlam hα.le hJ q (hypercubeFlip ω k)
  let _ := isProbabilityMeasure_assouadObservedLaw hp hlam hα.le hJ q ω
  have hq_pos : 0 < q := hq.1; have hB_pos := missingMomentBoundB_pos r hlam hq_pos
  have hc : 0 ≤ twoPointChiSqConst * q * α ^ 2 / (p : ℝ) * missingMomentBoundB r lam q := by
    have := twoPointChiSqConst_pos; positivity
  rw [iidObservedLaw_def, iidObservedLaw_def, ← assouadObservedLaw_def, ← assouadObservedLaw_def]
  exact (one_sub_probTvDist_pi_const_ge_half n _ _ hc
    (chiSqDiv_assouadObservedLaw_flip_le r hp hlam hq hα hαq hJ hωk)
    (by convert hn_chi using 1; ring)).1

/-- Explicit universal sample-size constant $C = 52 > 0$ in the generic Assouad reduction. -/
def genericAssouadSampleConst : ℝ := 52
/-- Strict positivity of `genericAssouadSampleConst`. -/
theorem genericAssouadSampleConst_pos : 0 < genericAssouadSampleConst := by
  norm_num [genericAssouadSampleConst]
/-- Explicit universal minimax risk constant $c = 1 / 416 > 0$ in the generic Assouad reduction. -/
noncomputable def genericAssouadRiskConst : ℝ := 1 / 416
/-- Strict positivity of `genericAssouadRiskConst`. -/
theorem genericAssouadRiskConst_pos : 0 < genericAssouadRiskConst := by
  norm_num [genericAssouadRiskConst]

private lemma exp_quarter_sub_one_le_half : Real.exp (1 / 4 : ℝ) - 1 ≤ 1 / 2 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hmul : (3 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ 1 := by
    calc (3 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) * Real.exp (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

/-- Generic multidimensional Assouad minimax risk reduction with explicit universal constants. -/
theorem genericAssouad_minimaxRiskHomog_ge {n r p : ℕ} {R μ q lam : ℝ}
    (hr : 2 ≤ r) (hlam : 0 < lam) (hp : 1 ≤ p) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (hm_lam : (2 * r + 1 : ℝ) * lam ≤ R / (4 * Real.sqrt 2))
    (hμ : μ ≤ (1 / 2) * min (1 / ((2 * r + 1 : ℝ) * Real.cosh lam ^ 2)) (1 / (p : ℝ)))
    (hn : (genericAssouadSampleConst / missingMomentBoundB r lam q) *
        max ((p : ℝ) / q ^ 2)
          (max ((p : ℝ) / q * (witnessFactorG lam) ^ (2 * r + 1))
            ((p : ℝ) ^ 2 / (q * R ^ 2))) ≤ (n : ℝ)) :
    genericAssouadRiskConst * ((p : ℝ) ^ 2 / ((n : ℝ) * q * missingMomentBoundB r lam q)) ≤
      minimaxRiskHomog n R μ q := by
  let B := missingMomentBoundB r lam q; let C₀ := genericAssouadSampleConst
  have hq_pos : 0 < q := hq.1; have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hB_pos : 0 < B := missingMomentBoundB_pos r hlam hq_pos
  have hR_pos : 0 < R := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 4 * Real.sqrt 2)).mp
    ((show 0 < (2 * r + 1 : ℝ) * lam by positivity).trans_le hm_lam)
  have hC_pos : 0 < C₀ := genericAssouadSampleConst_pos
  have hn1 : (C₀ / B) * ((p : ℝ) / q ^ 2) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hn
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  let cTilde : ℝ := 1 / 208; let αSq : ℝ := cTilde * (p : ℝ) / ((n : ℝ) * q * B)
  have hαSq_pos : 0 < αSq := by dsimp [αSq, cTilde]; positivity
  let α : ℝ := Real.sqrt αSq
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hαSq_pos
  have hα_sq : α ^ 2 = αSq := Real.sq_sqrt hαSq_pos.le
  have hscale {X : ℝ} (hle : (C₀ / B) * X ≤ (n : ℝ)) : α ^ 2 * (q * X / (p : ℝ)) ≤ cTilde / C₀ := by
    rw [hα_sq]; dsimp only [αSq]
    calc (cTilde * (p : ℝ) / ((n : ℝ) * q * B)) * (q * X / (p : ℝ))
        = (cTilde / C₀) * (((C₀ / B) * X) / (n : ℝ)) := by
          field_simp [hp_pos.ne', hq_pos.ne', hB_pos.ne', hn_pos.ne', hC_pos.ne']
      _ ≤ (cTilde / C₀) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hn_pos).mpr hle)
          (div_nonneg (by norm_num [cTilde]) hC_pos.le)
      _ = cTilde / C₀ := mul_one _
  have hαq : α ^ 2 ≤ q := by
    have h1 := (hscale hn1).trans
      (show cTilde / C₀ ≤ 1 by norm_num [cTilde, C₀, genericAssouadSampleConst])
    rwa [show q * ((p : ℝ) / q ^ 2) / (p : ℝ) = 1 / q by field_simp [hp_pos.ne', hq_pos.ne'],
      mul_one_div, div_le_one hq_pos] at h1
  have hαG : α ^ 2 * (witnessFactorG lam) ^ (2 * r + 1) ≤ 1 / 4 := by
    have h2 := (hscale ((mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _))
      (by positivity)).trans hn)).trans
      (show cTilde / C₀ ≤ 1 / 4 by norm_num [cTilde, C₀, genericAssouadSampleConst])
    rwa [show q * ((p : ℝ) / q * (witnessFactorG lam) ^ (2 * r + 1)) / (p : ℝ) =
      (witnessFactorG lam) ^ (2 * r + 1) by field_simp [hp_pos.ne', hq_pos.ne']] at h2
  have hJ := mul_abs_dualWitnessJ_le_half_of_witnessFactorG r hlam.ne' hαG
  have hp_α : (p : ℝ) * α ^ 2 ≤ 3 * R ^ 2 / 32 := by
    have h3 := (hscale ((mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _))
      (by positivity)).trans hn)).trans
      (show cTilde / C₀ ≤ 3 / 32 by norm_num [cTilde, C₀, genericAssouadSampleConst])
    rw [show q * ((p : ℝ) ^ 2 / (q * R ^ 2)) / (p : ℝ) = (p : ℝ) / R ^ 2 by
      field_simp [hp_pos.ne', hq_pos.ne', hR_pos.ne'], mul_div_assoc',
      div_le_iff₀ (sq_pos_of_pos hR_pos)] at h3; linarith
  let inst : (Fin p → Bool) → ModelIndex ((2 * r + 1) + p) R μ := fun ω ↦
    ⟨(assouadCovariateLaw r p lam α ω, assouadTheta r p lam α ω),
      isCovariateLaw_assouadCovariateLaw hr hp hlam hα_pos.le hJ hμ ω,
      assouadTheta_mem_closedBall hR_pos.le hlam.le hm_lam hp_α ω⟩
  have hchi : ∀ (k : Fin p) (ω : Fin p → Bool), ω k = false →
      chiSqDiv (iidObservedLaw n (inst (hypercubeFlip ω k)).1.1
          (inst (hypercubeFlip ω k)).1.2 (fun _ ↦ q))
        (iidObservedLaw n (inst ω).1.1 (inst ω).1.2 (fun _ ↦ q)) ≤ ENNReal.ofReal (1 / 2) :=
    fun k ω hωk ↦ (chiSqDiv_iidObservedLaw_assouad_flip_le n r hp hlam hq hα_pos hαq hJ hωk).trans
      (ENNReal.ofReal_le_ofReal (by
        rw [show twoPointChiSqConst * (n : ℝ) * q * α ^ 2 / (p : ℝ) * B = 1 / 4 by
          rw [hα_sq, show twoPointChiSqConst = 52 from rfl]; dsimp only [αSq, cTilde]
          field_simp [hp_pos.ne', hn_pos.ne', hq_pos.ne', hB_pos.ne']; norm_num]
        exact exp_quarter_sub_one_le_half))
  have hdim_lb := dimMinimaxRisk_ge_of_hypercube_chiSqDiv (n := n) (q := q)
    (a₀ := 0) (a₁ := 2 * Real.sqrt 2 * α) (b := 1 / 2) hR_pos.le (by norm_num)
    (Fin.natAdd_injective p (2 * r + 1)) inst (fun ω k ↦ assouadTheta_natAdd r p lam α ω k) hchi
  rw [show max (1 - Real.sqrt ((1 / 2 : ℝ) / 2)) 0 = 1 / 2 by
      rw [show (1 / 2 : ℝ) / 2 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num,
    show (2 * Real.sqrt 2 * α - 0) ^ 2 = 8 * α ^ 2 by
      rw [sub_zero, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring] at hdim_lb
  have hmatch : genericAssouadRiskConst * ((p : ℝ) ^ 2 / ((n : ℝ) * q * B)) =
      ((p : ℝ) * (8 * α ^ 2) / 8) * (1 / 2) := by
    rw [hα_sq]; dsimp only [αSq, cTilde, genericAssouadRiskConst]; ring
  exact (hmatch ▸ hdim_lb).trans (dimMinimaxRisk_le_minimaxRiskHomog n (by omega) hR_pos.le μ q)
/-- Existential formulation of the generic Assouad minimax risk reduction. -/
theorem exists_generic_assouad_reduction :
    ∃ C > 0, ∃ c > 0, ∀ {n r p : ℕ} {R μ q lam : ℝ},
      2 ≤ r → 0 < lam → 1 ≤ p → q ∈ Set.Ioc (0 : ℝ) 1 →
      (2 * r + 1 : ℝ) * lam ≤ R / (4 * Real.sqrt 2) →
      μ ≤ (1 / 2) * min (1 / ((2 * r + 1 : ℝ) * Real.cosh lam ^ 2)) (1 / (p : ℝ)) →
      (C / missingMomentBoundB r lam q) *
          max ((p : ℝ) / q ^ 2)
            (max ((p : ℝ) / q * (witnessFactorG lam) ^ (2 * r + 1))
              ((p : ℝ) ^ 2 / (q * R ^ 2))) ≤ (n : ℝ) →
      c * ((p : ℝ) ^ 2 / ((n : ℝ) * q * missingMomentBoundB r lam q)) ≤
        minimaxRiskHomog n R μ q :=
  ⟨genericAssouadSampleConst, genericAssouadSampleConst_pos,
   genericAssouadRiskConst, genericAssouadRiskConst_pos,
   fun hr hlam hp hq hm_lam hμ hn ↦ genericAssouad_minimaxRiskHomog_ge hr hlam hp hq hm_lam hμ hn⟩

end Papers.arxiv_2610_07292
