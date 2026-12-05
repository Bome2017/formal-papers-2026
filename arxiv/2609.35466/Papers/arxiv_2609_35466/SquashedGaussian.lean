module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, Michal Valko, "An analysis of
   Mirror-Descent Soft Actor-Critic", arXiv:2609.35466 (v1), https://arxiv.org/abs/2609.35466.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35466.DynamicProgramming
public import Papers.arxiv_2609_35466.PotentialAndSquash

import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Squashed Gaussian Pushforward Density and Uniform Entropy Lower Bound

Formalization of the squashed Gaussian policy density and
Lemma 4 for
*An analysis of Mirror-Descent Soft Actor-Critic* (`arXiv:2609.35466v1`):

* `sqrt_det_diagCov`, `actorPolicy_eq_withDensity`, `actorPolicyLogDensity`,
  `actorPolicy_eq_withDensity_exp`, `actorPolicy_absolutelyContinuous_actionLebesgue`,
  `actionLebesgue_absolutelyContinuous_actorPolicy`, `llr_actorPolicy_ae_eq`,
  `llr_actorPolicy_ae_eq_actorPolicy`: exact Radon–Nikodym derivative of $\pi_w(\cdot \mid s)$
  with respect to $\Lambda$ and mutual absolute continuity.
* `entropyLowerBound`, `integrable_llr_actorPolicy`, `klDiv_actorPolicy_actionLebesgue_ne_top`,
  `actionEntropy_actorPolicy_eq`, `entropyLowerBound_le_actionEntropy_actorPolicy`,
  `abs_actionEntropy_actorPolicy_le`, `hasBoundedActionEntropy_actorPolicy`: closed-form entropy
  identity and uniform lower bound $-K_{\Sigma, \mathrm{R}}$ for $w \in \mathfrak{B}(\mathrm{R})$
  (Lemma 4).

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Appendix C.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

/-! ### Part 1: Squashed Gaussian pushforward density (`eq:uniform_actor_density`) -/

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hf j (Finset.mem_insert_self j s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      rw [integral_add (hf j (Finset.mem_insert_self j s))
        (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
      rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Closed-form square root of the diagonal covariance determinant
$\sqrt{\det \Sigma} = \prod_{i=1}^M \sigma_i$ when $\sigma_i > 0$. -/
theorem sqrt_det_diagCov {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) :
    √(diagCov σ).det = ∏ i : Fin M, σ i := by
  rw [diagCov_def, Matrix.det_diagonal]
  have heq : (∏ i : Fin M, (σ i) ^ 2) = (∏ i : Fin M, σ i) ^ 2 := by
    rw [Finset.prod_pow]
  rw [heq, Real.sqrt_sq (Finset.prod_nonneg fun i _ ↦ (hσ i).le)]

private lemma hasFDerivAt_vecTanhVal {M : ℕ} (u : EuclideanSpace ℝ (Fin M)) :
    HasFDerivAt (vecTanhVal : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
      (Matrix.toEuclideanLin (actionDiagMatrix (vecTanh u))).toContinuousLinearMap u := by
  have heq : (vecTanhVal : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M ↦ ℝ)).symm ∘
        (fun v : EuclideanSpace ℝ (Fin M) ↦ fun i : Fin M ↦ Real.tanh (v.ofLp i)) := by
    ext v i
    simp [vecTanhVal_ofLp]
  rw [heq]
  have hpi : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin M) ↦ fun i : Fin M ↦ Real.tanh (v.ofLp i))
      (ContinuousLinearMap.pi fun i : Fin M ↦
        (1 - Real.tanh (u.ofLp i) ^ 2) •
          (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)) u := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have ht : HasDerivAt Real.tanh (1 - Real.tanh (u.ofLp i) ^ 2) (u.ofLp i) := by
      rw [Real.one_sub_tanh_sq]; exact Real.hasDerivAt_tanh (u.ofLp i)
    exact ht.comp_hasFDerivAt u
      (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).hasFDerivAt
  have hcomp :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M ↦ ℝ)).symm.hasFDerivAt.comp u hpi
  refine hcomp.congr_fderiv ?_
  ext v i
  simp [actionDiagMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    smul_eq_mul]

private lemma det_toEuclideanLin_clm {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    ((Matrix.toEuclideanLin A).toContinuousLinearMap :
      EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M)).det = A.det := by
  simp [ContinuousLinearMap.det]

private lemma inner_inv_diagCov {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i)
    (v : EuclideanSpace ℝ (Fin M)) :
    ⟪v, (diagCov σ)⁻¹.toEuclideanLin v⟫ = ∑ i : Fin M, (v.ofLp i) ^ 2 / (σ i) ^ 2 := by
  have hinv : (diagCov σ)⁻¹ = Matrix.diagonal fun i : Fin M ↦ ((σ i) ^ 2)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagCov_def, Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i : Fin M ↦ (σ i) ^ 2 * ((σ i) ^ 2)⁻¹) = fun _ ↦ (1 : ℝ) := by
      ext i; exact mul_inv_cancel₀ (pow_ne_zero 2 (hσ i).ne')
    rw [hdiag, Matrix.diagonal_one]
  rw [hinv, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma multivariateGaussianPDFReal_diagCov {M : ℕ} {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i)
    (m u : EuclideanSpace ℝ (Fin M)) :
    multivariateGaussianPDFReal m (diagCov σ) u =
      ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin M, (u.ofLp i - m.ofLp i) ^ 2 / (σ i) ^ 2) := by
  have hdet_pos : 0 < (diagCov σ).det := (posDef_diagCov hσ).det_pos
  rw [multivariateGaussianPDFReal_def, Fintype.card_fin]
  dsimp only
  have hpow1 : (2 * Real.pi) ^ (-(M : ℝ) / 2) = ((2 * Real.pi) ^ ((M : ℝ) / 2))⁻¹ := by
    rw [show -(M : ℝ) / 2 = -((M : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]
  have hpow2 : (diagCov σ).det ^ (-(1 : ℝ) / 2) = (√(diagCov σ).det)⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hdet_pos.le,
      ← Real.sqrt_eq_rpow]
  rw [hpow1, hpow2, ← mul_inv, inner_inv_diagCov hσ]
  congr 2
  have hsum : ∑ i : Fin M, ((u - m).ofLp i) ^ 2 / (σ i) ^ 2 =
      ∑ i : Fin M, (u.ofLp i - m.ofLp i) ^ 2 / (σ i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hsum]
  ring

private lemma map_vecTanh_withDensity_eq {M : ℕ} {p : EuclideanSpace ℝ (Fin M) → ℝ}
    (hp_nn : ∀ u, 0 ≤ p u) :
    ((volume : Measure (EuclideanSpace ℝ (Fin M))).withDensity
        fun u ↦ ENNReal.ofReal (p u)).map vecTanh =
      (actionLebesgue M).withDensity fun a ↦
        ENNReal.ofReal ((2 : ℝ) ^ M * (actionDiagMatrix a).det⁻¹ * p (vecArtanh a)) := by
  let q : ActionSpace M → ℝ :=
    fun a ↦ (2 : ℝ) ^ M * (actionDiagMatrix a).det⁻¹ * p (vecArtanh a)
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply (measurable_vecTanh M) hB,
    withDensity_apply _ (hB.preimage (measurable_vecTanh M)), withDensity_apply _ hB,
    actionLebesgue_def, Measure.restrict_smul, lintegral_smul_measure]
  let h : EuclideanSpace ℝ (Fin M) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (extendActionFn q x)
  have h_eq : ∀ a : ActionSpace M, ENNReal.ofReal (q a) = h a.1 := fun a ↦ by simp [h]
  have hcomap : (∫⁻ a in B, ENNReal.ofReal (q a) ∂Measure.comap Subtype.val volume) =
      ∫⁻ x in Subtype.val '' B, h x ∂volume := by
    have he := MeasurableEmbedding.subtype_coe (measurableSet_actionBox M)
    have hind : ∀ a : ActionSpace M,
        B.indicator (fun a ↦ h a.1) a = (Subtype.val '' B).indicator h a.1 := fun a ↦ by
      by_cases ha : a ∈ B
      · simp [Set.indicator_of_mem ha, Set.indicator_of_mem (Set.mem_image_of_mem _ ha)]
      · have hna : a.1 ∉ Subtype.val '' B := by
          rintro ⟨b, hb, hba⟩
          exact ha (Subtype.ext hba.symm ▸ hb)
        simp [Set.indicator_of_notMem ha, Set.indicator_of_notMem hna]
    rw [← lintegral_indicator hB]
    simp_rw [h_eq, hind]
    rw [← he.lintegral_map, map_comap_subtype_coe (measurableSet_actionBox M),
      lintegral_indicator (he.measurableSet_image.mpr hB),
      Measure.restrict_restrict (he.measurableSet_image.mpr hB),
      inter_eq_left.mpr (Subtype.coe_image_subset _ _)]
  have himg : Subtype.val '' B = vecTanhVal '' (vecTanh ⁻¹' B) := by
    ext x; constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨vecArtanh a, ?_, ?_⟩
      · simpa [vecTanh_vecArtanh] using ha
      · rw [← coe_vecTanh, vecTanh_vecArtanh]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨vecTanh u, hu, coe_vecTanh u⟩
  have hinj : InjOn vecTanhVal (vecTanh ⁻¹' B) := by
    intro u₁ _ u₂ _ h12
    have hvt : vecTanh u₁ = vecTanh u₂ := Subtype.ext (by
      rw [coe_vecTanh, coe_vecTanh]; exact h12)
    simpa [vecArtanh_vecTanh] using congrArg vecArtanh hvt
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin M))))
    (hB.preimage (measurable_vecTanh M))
    (fun u _ ↦ (hasFDerivAt_vecTanhVal u).hasFDerivWithinAt) hinj h
  rw [hcomap, himg, hcov, smul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_congr_fun (hB.preimage (measurable_vecTanh M)) fun u _ ↦ ?_
  rw [det_toEuclideanLin_clm, abs_of_pos (det_actionDiagMatrix_pos (vecTanh u))]
  have hdet_ne : (actionDiagMatrix (vecTanh u)).det ≠ 0 :=
    (det_actionDiagMatrix_pos (vecTanh u)).ne'
  have hcoe : h (vecTanhVal u) = ENNReal.ofReal (q (vecTanh u)) := by
    simp [h]
  rw [hcoe, show ((2 : ℝ≥0∞)⁻¹ ^ M) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ M) by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num]
  have hq_nn : 0 ≤ q (vecTanh u) :=
    mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (det_actionDiagMatrix_pos _).le))
      (hp_nn _)
  rw [← ENNReal.ofReal_mul (det_actionDiagMatrix_pos _).le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [q, vecArtanh_vecTanh]
  field_simp [hdet_ne]
  rw [mul_assoc, ← mul_pow]
  norm_num

/-- **Squashed Gaussian pushforward density**:
for strictly positive $\sigma$, $\pi_w(\cdot \mid s) = (\tanh)_\# \mathcal{N}(m_w(s), \Sigma)$ has
closed-form density with respect to normalized Lebesgue measure $\Lambda$. -/
theorem actorPolicy_eq_withDensity {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (w : EuclideanSpace ℝ (Fin d)) (s : S) :
    actorPolicy x hx σ w s =
      (actionLebesgue M).withDensity fun a ↦
        ENNReal.ofReal
          ((2 : ℝ) ^ M / ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det) *
            (∏ i : Fin M, (1 - (a.1.ofLp i) ^ 2)⁻¹) *
            Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin M,
              (Real.artanh (a.1.ofLp i) - (actorMean x w s).ofLp i) ^ 2 / (σ i) ^ 2)) := by
  rw [actorPolicy_apply, multivariateGaussian_eq_withDensity (posDef_diagCov hσ) (actorMean x w s)]
  have heq_dens :
      (volume.withDensity (multivariateGaussianPDF (actorMean x w s) (diagCov σ))) =
        (volume : Measure (EuclideanSpace ℝ (Fin M))).withDensity fun u ↦
          ENNReal.ofReal (multivariateGaussianPDFReal (actorMean x w s) (diagCov σ) u) := by
    rw [multivariateGaussianPDF_def]
  rw [heq_dens, map_vecTanh_withDensity_eq
    (fun u ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
  congr 1; ext a
  have ha_det : (actionDiagMatrix a).det⁻¹ = ∏ i : Fin M, (1 - (a.1.ofLp i) ^ 2)⁻¹ := by
    rw [actionDiagMatrix_def, Matrix.det_diagonal, Finset.prod_inv_distrib]
  rw [ha_det, multivariateGaussianPDFReal_diagCov hσ]
  congr 1
  simp only [vecArtanh_ofLp]
  ring

/-- Log-density $\log \frac{d\pi_w}{d\Lambda}(s, a)$ of the squashed Gaussian policy
(`eq:uniform_actor_density`). -/
def actorPolicyLogDensity {S : Type*} {M d : ℕ} (x : S → Matrix (Fin d) (Fin M) ℝ)
    (σ : Fin M → ℝ) (w : EuclideanSpace ℝ (Fin d)) (s : S) (a : ActionSpace M) : ℝ :=
  Real.log ((2 : ℝ) ^ M / ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)) -
    ∑ i : Fin M, Real.log (1 - (a.1.ofLp i) ^ 2) -
    (1 / 2 : ℝ) * ∑ i : Fin M,
      (Real.artanh (a.1.ofLp i) - (actorMean x w s).ofLp i) ^ 2 / (σ i) ^ 2

theorem actorPolicyLogDensity_def {S : Type*} {M d : ℕ} (x : S → Matrix (Fin d) (Fin M) ℝ)
    (σ : Fin M → ℝ) (w : EuclideanSpace ℝ (Fin d)) (s : S) (a : ActionSpace M) :
    actorPolicyLogDensity x σ w s a =
      Real.log ((2 : ℝ) ^ M / ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)) -
        ∑ i : Fin M, Real.log (1 - (a.1.ofLp i) ^ 2) -
        (1 / 2 : ℝ) * ∑ i : Fin M,
          (Real.artanh (a.1.ofLp i) - (actorMean x w s).ofLp i) ^ 2 / (σ i) ^ 2 := by rfl

@[fun_prop]
theorem measurable_actorPolicyLogDensity {S : Type*} {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (σ : Fin M → ℝ) (w : EuclideanSpace ℝ (Fin d)) (s : S) :
    Measurable (actorPolicyLogDensity x σ w s) := by
  have hcoord : ∀ i : Fin M, Measurable fun a : ActionSpace M ↦ a.1.ofLp i := fun i ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).comp continuous_subtype_val).measurable
  have hart : ∀ i : Fin M, Measurable fun a : ActionSpace M ↦ Real.artanh (a.1.ofLp i) := by
    intro i
    have heq : (fun a : ActionSpace M ↦ Real.artanh (a.1.ofLp i)) =
        fun a ↦ (vecArtanh a).ofLp i := by ext a; exact (vecArtanh_ofLp a i).symm
    rw [heq]
    exact (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).measurable.comp (measurable_vecArtanh M)
  refine Measurable.sub (Measurable.sub measurable_const ?_) ?_
  · refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact Real.measurable_log.comp (measurable_const.sub ((hcoord i).pow_const 2))
  · refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_mul _
    exact (((hart i).sub measurable_const).pow_const 2).div_const _

private lemma exp_actorPolicyLogDensity {S : Type*} {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i)
    (w : EuclideanSpace ℝ (Fin d)) (s : S) (a : ActionSpace M) :
    Real.exp (actorPolicyLogDensity x σ w s a) =
      (2 : ℝ) ^ M / ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det) *
        (∏ i : Fin M, (1 - (a.1.ofLp i) ^ 2)⁻¹) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin M,
          (Real.artanh (a.1.ofLp i) - (actorMean x w s).ofLp i) ^ 2 / (σ i) ^ 2) := by
  have hdet_pos : 0 < √(diagCov σ).det := Real.sqrt_pos.mpr (posDef_diagCov hσ).det_pos
  have hc_pos : 0 < (2 : ℝ) ^ M / ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det) := by
    positivity
  rw [actorPolicyLogDensity_def, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add,
    Real.exp_log hc_pos, Real.exp_neg, Real.exp_sum]
  have hprod : (∏ i : Fin M, Real.exp (Real.log (1 - (a.1.ofLp i) ^ 2)))⁻¹ =
      ∏ i : Fin M, (1 - (a.1.ofLp i) ^ 2)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.exp_log (one_sub_coord_sq_pos a i)]
  rw [hprod, mul_assoc, mul_assoc]
  congr 1; congr 1
  simp only [neg_mul]

theorem actorPolicy_eq_withDensity_exp {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (w : EuclideanSpace ℝ (Fin d)) (s : S) :
    actorPolicy x hx σ w s =
      (actionLebesgue M).withDensity fun a ↦
        ENNReal.ofReal (Real.exp (actorPolicyLogDensity x σ w s a)) := by
  rw [actorPolicy_eq_withDensity x hx hσ w s]
  congr 1; ext a
  rw [exp_actorPolicyLogDensity x hσ]

theorem actorPolicy_absolutelyContinuous_actionLebesgue {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (w : EuclideanSpace ℝ (Fin d)) (s : S) :
    actorPolicy x hx σ w s ≪ actionLebesgue M := by
  rw [actorPolicy_eq_withDensity_exp x hx hσ w s]
  exact withDensity_absolutelyContinuous _ _

theorem actionLebesgue_absolutelyContinuous_actorPolicy {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (w : EuclideanSpace ℝ (Fin d)) (s : S) :
    actionLebesgue M ≪ actorPolicy x hx σ w s := by
  rw [actorPolicy_eq_withDensity_exp x hx hσ w s]
  exact absolutelyContinuous_withDensity_ofReal
    ((Real.continuous_exp.measurable.comp (measurable_actorPolicyLogDensity x σ w s)).aemeasurable)
    (Eventually.of_forall fun a ↦ Real.exp_pos _)

/-- $\Lambda$-a.e. log-likelihood ratio of $\pi_w(\cdot \mid s)$ with respect to $\Lambda$. -/
theorem llr_actorPolicy_ae_eq {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (w : EuclideanSpace ℝ (Fin d)) (s : S) :
    llr (actorPolicy x hx σ w s) (actionLebesgue M) =ᵐ[actionLebesgue M]
      actorPolicyLogDensity x σ w s := by
  rw [actorPolicy_eq_withDensity_exp x hx hσ w s]
  exact TauCeti.llr_withDensity_exp (measurable_actorPolicyLogDensity x σ w s).aemeasurable

/-- $\pi_w(\cdot \mid s)$-a.e. log-likelihood ratio of $\pi_w(\cdot \mid s)$ wrt $\Lambda$. -/
theorem llr_actorPolicy_ae_eq_actorPolicy {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (w : EuclideanSpace ℝ (Fin d)) (s : S) :
    llr (actorPolicy x hx σ w s) (actionLebesgue M) =ᵐ[actorPolicy x hx σ w s]
      actorPolicyLogDensity x σ w s :=
  (actorPolicy_absolutelyContinuous_actionLebesgue x hx hσ w s).ae_le
    (llr_actorPolicy_ae_eq x hx hσ w s)

/-! ### Part 2: Lemma 4 — Entropy identity and uniform lower bound (`lem:uniform_entropy_bound`) -/

/-- Explicit uniform entropy lower bound constant $K_{\Sigma, \mathrm{R}} \ge 0$ from Lemma 4
(`main_arxiv.tex` Eq. (2076)–(2078)). -/
def entropyLowerBound (M : ℕ) (σ : Fin M → ℝ) (R : ℝ) : ℝ :=
  2 * √(M : ℝ) * R + 2 * √(2 / Real.pi) * ∑ i : Fin M, σ i +
    |Real.log ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det / (2 : ℝ) ^ M) + (M : ℝ) / 2|

theorem entropyLowerBound_def (M : ℕ) (σ : Fin M → ℝ) (R : ℝ) :
    entropyLowerBound M σ R =
      2 * √(M : ℝ) * R + 2 * √(2 / Real.pi) * ∑ i : Fin M, σ i +
        |Real.log ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det / (2 : ℝ) ^ M) +
          (M : ℝ) / 2| := by rfl

theorem entropyLowerBound_nonneg {M : ℕ} {σ : Fin M → ℝ} {R : ℝ}
    (hσ : ∀ i, 0 < σ i) (hR : 0 ≤ R) : 0 ≤ entropyLowerBound M σ R := by
  have h1 : 0 ≤ 2 * √(M : ℝ) * R := by positivity
  have h2 : 0 ≤ 2 * √(2 / Real.pi) * ∑ i : Fin M, σ i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ (hσ i).le)
  have h3 : 0 ≤ |Real.log ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det / (2 : ℝ) ^ M) +
      (M : ℝ) / 2| := abs_nonneg _
  rw [entropyLowerBound_def]
  linarith

private lemma actorPolicyLogDensity_vecTanh {S : Type*} {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (σ : Fin M → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (s : S) (u : EuclideanSpace ℝ (Fin M)) :
    actorPolicyLogDensity x σ w s (vecTanh u) =
      Real.log ((2 : ℝ) ^ M / ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)) +
        2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) -
        (1 / 2 : ℝ) * ∑ i : Fin M, (u.ofLp i - (actorMean x w s).ofLp i) ^ 2 / (σ i) ^ 2 := by
  rw [actorPolicyLogDensity_def]
  have hsum1 : ∑ i : Fin M, Real.log (1 - ((vecTanh u).1.ofLp i) ^ 2) =
      -(2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [vecTanh_coord, Real.one_sub_tanh_sq, one_div, Real.log_inv, Real.log_pow]
    ring
  have hsum2 : ∑ i : Fin M,
      (Real.artanh ((vecTanh u).1.ofLp i) - (actorMean x w s).ofLp i) ^ 2 / (σ i) ^ 2 =
      ∑ i : Fin M, (u.ofLp i - (actorMean x w s).ofLp i) ^ 2 / (σ i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [vecTanh_coord, Real.artanh_tanh]
  rw [hsum1, hsum2]
  ring

private lemma log_cosh_nonneg_and_le_abs (r : ℝ) :
    0 ≤ Real.log (Real.cosh r) ∧ Real.log (Real.cosh r) ≤ |r| := by
  refine ⟨Real.log_nonneg (Real.one_le_cosh r), ?_⟩
  have hcosh : Real.cosh r ≤ Real.exp |r| := by
    rw [Real.cosh_eq]
    have h1 : Real.exp r ≤ Real.exp |r| := Real.exp_le_exp.mpr (le_abs_self r)
    have h2 : Real.exp (-r) ≤ Real.exp |r| := Real.exp_le_exp.mpr (neg_le_abs r)
    linarith
  simpa [Real.log_exp] using Real.log_le_log (Real.cosh_pos r) hcosh

private lemma integrable_log_cosh_coord {M : ℕ} (m : EuclideanSpace ℝ (Fin M)) (σ : Fin M → ℝ)
    (i : Fin M) :
    Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦ Real.log (Real.cosh (u.ofLp i)))
      (multivariateGaussian m (diagCov σ)) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin M)) :=
    PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i
  have hid : Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦ |u.ofLp i|)
      (multivariateGaussian m (diagCov σ)) :=
    (IsGaussian.integrable_dual (multivariateGaussian m (diagCov σ)) L).norm
  refine hid.mono' ?_ (Eventually.of_forall fun u ↦ ?_)
  · exact (Real.measurable_log.comp (Real.continuous_cosh.comp
      (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i)).measurable).aestronglyMeasurable
  · obtain ⟨h0, hle⟩ := log_cosh_nonneg_and_le_abs (u.ofLp i)
    simp only [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hle

private lemma integrable_sq_sub_coord {M : ℕ} (m : EuclideanSpace ℝ (Fin M)) (σ : Fin M → ℝ)
    (i : Fin M) :
    Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦ (u.ofLp i - m.ofLp i) ^ 2 / (σ i) ^ 2)
      (multivariateGaussian m (diagCov σ)) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin M)) :=
    PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i
  have hmem : MemLp (fun u : EuclideanSpace ℝ (Fin M) ↦ u.ofLp i - m.ofLp i) 2
      (multivariateGaussian m (diagCov σ)) :=
    (IsGaussian.memLp_dual (multivariateGaussian m (diagCov σ)) L 2 (by norm_num)).sub
      (memLp_const (m.ofLp i))
  have hsq : Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦ (u.ofLp i - m.ofLp i) ^ 2)
      (multivariateGaussian m (diagCov σ)) :=
    (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  exact hsq.div_const ((σ i) ^ 2)

private lemma integral_quad_multivariateGaussian {M : ℕ} (m : EuclideanSpace ℝ (Fin M))
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) :
    (∫ u, ∑ i : Fin M, (u.ofLp i - m.ofLp i) ^ 2 / (σ i) ^ 2
        ∂multivariateGaussian m (diagCov σ)) = (M : ℝ) := by
  rw [integral_finset_sum_fun Finset.univ fun i _ ↦ integrable_sq_sub_coord m σ i]
  have hterm : ∀ i : Fin M,
      (∫ u, (u.ofLp i - m.ofLp i) ^ 2 / (σ i) ^ 2 ∂multivariateGaussian m (diagCov σ)) = 1 := by
    intro i
    have hmp : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin M) ↦ u.ofLp i)
        (multivariateGaussian m (diagCov σ))
        (gaussianReal (m.ofLp i) ((σ i) ^ 2).toNNReal) := by
      simpa [diagCov_apply_same] using
        measurePreserving_eval_multivariateGaussian (μ := m) (posSemidef_diagCov σ) (i := i)
    rw [integral_div]
    have h1d : (∫ u, (u.ofLp i - m.ofLp i) ^ 2 ∂multivariateGaussian m (diagCov σ)) =
        ∫ y, (y - m.ofLp i) ^ 2 ∂gaussianReal (m.ofLp i) ((σ i) ^ 2).toNNReal := by
      have hae : AEStronglyMeasurable (fun y : ℝ ↦ (y - m.ofLp i) ^ 2)
          (Measure.map (fun u : EuclideanSpace ℝ (Fin M) ↦ u.ofLp i)
            (multivariateGaussian m (diagCov σ))) :=
        ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
      have him := integral_map hmp.measurable.aemeasurable hae
      rw [hmp.map_eq] at him
      exact him.symm
    rw [h1d]
    have hmom := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal
      (m.ofLp i) ((σ i) ^ 2).toNNReal 1
    have hdf : Nat.doubleFactorial 1 = 1 := rfl
    simp only [mul_one, pow_one, Nat.reduceSub, hdf, Nat.cast_one,
      Real.coe_toNNReal _ (sq_nonneg (σ i))] at hmom
    rw [hmom, div_self (pow_ne_zero 2 (hσ i).ne')]
  simp [hterm]

theorem integrable_llr_actorPolicy {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (w : EuclideanSpace ℝ (Fin d)) (s : S) :
    Integrable (llr (actorPolicy x hx σ w s) (actionLebesgue M)) (actorPolicy x hx σ w s) := by
  refine (integrable_congr (llr_actorPolicy_ae_eq_actorPolicy x hx hσ w s)).mpr ?_
  rw [actorPolicy_apply, integrable_map_measure
    (measurable_actorPolicyLogDensity x σ w s).aestronglyMeasurable
    (measurable_vecTanh M).aemeasurable]
  change Integrable (fun u ↦ actorPolicyLogDensity x σ w s (vecTanh u))
    (multivariateGaussian (actorMean x w s) (diagCov σ))
  have heq : (fun u ↦ actorPolicyLogDensity x σ w s (vecTanh u)) =
      fun u ↦
        Real.log ((2 : ℝ) ^ M / ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)) +
          2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)) -
          (1 / 2 : ℝ) * ∑ i : Fin M, (u.ofLp i - (actorMean x w s).ofLp i) ^ 2 / (σ i) ^ 2 :=
    funext (actorPolicyLogDensity_vecTanh x σ w s)
  rw [heq]
  refine ((integrable_const _).add
    ((integrable_finset_sum_fun Finset.univ fun i _ ↦
      integrable_log_cosh_coord (actorMean x w s) σ i).const_mul 2)).sub
    ((integrable_finset_sum_fun Finset.univ fun i _ ↦
      integrable_sq_sub_coord (actorMean x w s) σ i).const_mul (1 / 2 : ℝ))

theorem klDiv_actorPolicy_actionLebesgue_ne_top {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (w : EuclideanSpace ℝ (Fin d)) (s : S) :
    klDiv (actorPolicy x hx σ w s) (actionLebesgue M) ≠ ∞ :=
  klDiv_ne_top_iff.mpr ⟨actorPolicy_absolutelyContinuous_actionLebesgue x hx hσ w s,
    integrable_llr_actorPolicy x hx hσ w s⟩

/-- **Entropy identity for squashed Gaussian policies**:
$\mathrm{H}(\pi_w(\cdot \mid s)) = \log\frac{(2\pi)^{M/2}\sqrt{\det\Sigma}}{2^M} + \frac{M}{2} -
2 \int_{\mathbb{R}^M} \sum_{i=1}^M \log \cosh(u_i) \, q_w(du \mid s)$. -/
theorem actionEntropy_actorPolicy_eq {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (w : EuclideanSpace ℝ (Fin d)) (s : S) :
    actionEntropy (actorPolicy x hx σ w s) =
      Real.log ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det / (2 : ℝ) ^ M) +
        (M : ℝ) / 2 -
        2 * ∫ u, ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i))
          ∂(actorGaussianKernel x hx σ w s) := by
  rw [actionEntropy_eq_neg_integral_llr _
    (actorPolicy_absolutelyContinuous_actionLebesgue x hx hσ w s),
    integral_congr_ae (llr_actorPolicy_ae_eq_actorPolicy x hx hσ w s),
    actorPolicy_apply, ← actorGaussianKernel_apply,
    integral_map (measurable_vecTanh M).aemeasurable
      (measurable_actorPolicyLogDensity x σ w s).aestronglyMeasurable]
  change -(∫ u, actorPolicyLogDensity x σ w s (vecTanh u)
      ∂(actorGaussianKernel x hx σ w s)) = _
  simp_rw [actorPolicyLogDensity_vecTanh x σ w s, actorGaussianKernel_apply]
  have hi_c : Integrable (fun _ : EuclideanSpace ℝ (Fin M) ↦
      Real.log ((2 : ℝ) ^ M / ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)))
      (multivariateGaussian (actorMean x w s) (diagCov σ)) := integrable_const _
  have hi_cosh : Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦
      2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)))
      (multivariateGaussian (actorMean x w s) (diagCov σ)) :=
    (integrable_finset_sum_fun Finset.univ fun i _ ↦
      integrable_log_cosh_coord (actorMean x w s) σ i).const_mul 2
  have hi_c_cosh : Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦
      Real.log ((2 : ℝ) ^ M / ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)) +
        2 * ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i)))
      (multivariateGaussian (actorMean x w s) (diagCov σ)) :=
    hi_c.add hi_cosh
  have hi_quad : Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦
      (1 / 2 : ℝ) * ∑ i : Fin M, (u.ofLp i - (actorMean x w s).ofLp i) ^ 2 / (σ i) ^ 2)
      (multivariateGaussian (actorMean x w s) (diagCov σ)) :=
    (integrable_finset_sum_fun Finset.univ fun i _ ↦
      integrable_sq_sub_coord (actorMean x w s) σ i).const_mul (1 / 2 : ℝ)
  rw [integral_sub hi_c_cosh hi_quad, integral_add hi_c hi_cosh, integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul, integral_const_mul,
    integral_quad_multivariateGaussian _ hσ]
  have hdet_pos : 0 < √(diagCov σ).det := Real.sqrt_pos.mpr (posDef_diagCov hσ).det_pos
  have hlog : Real.log ((2 : ℝ) ^ M / ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det)) =
      -Real.log ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det / (2 : ℝ) ^ M) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
    ring
  rw [hlog]
  ring

/-- **Lemma 4**:
for every $s \in S$ and $w \in \mathfrak{B}(\mathrm{R})$,
$\mathrm{H}(\pi_w(\cdot \mid s)) \ge -K_{\Sigma, \mathrm{R}}$. -/
theorem entropyLowerBound_le_actionEntropy_actorPolicy {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R : ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ paramBall d R) (s : S) :
    -entropyLowerBound M σ R ≤
      actionEntropy (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w s) := by
  have hx_meas : Measurable x := (isBoundedFeatureMap_iff.mp hx).1
  rw [actionEntropy_actorPolicy_eq x hx_meas hσ w s, entropyLowerBound_def]
  have hw_norm : ‖w‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hw
  have hm_norm : ‖actorMean x w s‖ ≤ R := (norm_actorMean_le hx w s).trans hw_norm
  have hl1 : ∑ i : Fin M, |(actorMean x w s).ofLp i| ≤ √(M : ℝ) * R := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |(actorMean x w s).ofLp i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hcs
    rw [← EuclideanSpace.real_norm_sq_eq] at hcs
    have hsqrt : ∑ i : Fin M, |(actorMean x w s).ofLp i| ≤ √(M : ℝ) * ‖actorMean x w s‖ := by
      have hsq := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
        Real.sqrt_mul (Nat.cast_nonneg M), Real.sqrt_sq (norm_nonneg _)] at hsq
      exact hsq
    exact hsqrt.trans (mul_le_mul_of_nonneg_left hm_norm (Real.sqrt_nonneg _))
  have hdev : ∀ i : Fin M,
      (∫ u, |u.ofLp i - (actorMean x w s).ofLp i|
        ∂multivariateGaussian (actorMean x w s) (diagCov σ)) = √(2 / Real.pi) * σ i := by
    intro i
    have hmp : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin M) ↦ u.ofLp i)
        (multivariateGaussian (actorMean x w s) (diagCov σ))
        (gaussianReal ((actorMean x w s).ofLp i) ((σ i) ^ 2).toNNReal) := by
      simpa [diagCov_apply_same] using
        measurePreserving_eval_multivariateGaussian (μ := actorMean x w s)
          (posSemidef_diagCov σ) (i := i)
    have h1d : (∫ u, |u.ofLp i - (actorMean x w s).ofLp i|
          ∂multivariateGaussian (actorMean x w s) (diagCov σ)) =
        ∫ y, |y - (actorMean x w s).ofLp i|
          ∂gaussianReal ((actorMean x w s).ofLp i) ((σ i) ^ 2).toNNReal := by
      have hae : AEStronglyMeasurable (fun y : ℝ ↦ |y - (actorMean x w s).ofLp i|)
          (Measure.map (fun u : EuclideanSpace ℝ (Fin M) ↦ u.ofLp i)
            (multivariateGaussian (actorMean x w s) (diagCov σ))) :=
        ((continuous_id.sub continuous_const).abs).aestronglyMeasurable
      have him := integral_map hmp.measurable.aemeasurable hae
      rw [hmp.map_eq] at him
      exact him.symm
    rw [h1d]
    have hmap : (gaussianReal 0 ((σ i) ^ 2).toNNReal).map
        (fun z : ℝ ↦ (actorMean x w s).ofLp i + z) =
        gaussianReal ((actorMean x w s).ofLp i) ((σ i) ^ 2).toNNReal := by
      rw [gaussianReal_map_const_add]; simp
    have him2 := integral_map
      (μ := gaussianReal 0 ((σ i) ^ 2).toNNReal)
      (φ := fun z : ℝ ↦ (actorMean x w s).ofLp i + z)
      (f := fun y : ℝ ↦ |y - (actorMean x w s).ofLp i|)
      (measurable_const.add measurable_id).aemeasurable
      ((continuous_id.sub continuous_const).abs).aestronglyMeasurable
    rw [hmap] at him2
    rw [him2]
    simp_rw [add_sub_cancel_left]
    rw [TauCeti.Probability.integral_abs_gaussianReal,
      Real.coe_toNNReal _ (sq_nonneg (σ i)),
      show 2 * (σ i) ^ 2 / Real.pi = (2 / Real.pi) * (σ i) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (hσ i).le]
  have hint_abs : ∀ i : Fin M,
      Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦ |u.ofLp i - (actorMean x w s).ofLp i|)
        (multivariateGaussian (actorMean x w s) (diagCov σ)) := by
    intro i
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin M)) :=
      PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i
    have hid := (IsGaussian.integrable_dual
      (multivariateGaussian (actorMean x w s) (diagCov σ)) L).sub
      (integrable_const ((actorMean x w s).ofLp i))
    exact hid.norm
  have hcosh_bound :
      (∫ u, ∑ i : Fin M, Real.log (Real.cosh (u.ofLp i))
          ∂(actorGaussianKernel x hx_meas σ w s)) ≤
        √(M : ℝ) * R + √(2 / Real.pi) * ∑ i : Fin M, σ i := by
    rw [actorGaussianKernel_apply,
      integral_finset_sum_fun Finset.univ fun i _ ↦
        integrable_log_cosh_coord (actorMean x w s) σ i]
    calc ∑ i : Fin M, ∫ u, Real.log (Real.cosh (u.ofLp i))
            ∂multivariateGaussian (actorMean x w s) (diagCov σ)
        ≤ ∑ i : Fin M, ∫ u,
            (|(actorMean x w s).ofLp i| + |u.ofLp i - (actorMean x w s).ofLp i|)
            ∂multivariateGaussian (actorMean x w s) (diagCov σ) := by
          refine Finset.sum_le_sum fun i _ ↦ integral_mono
            (integrable_log_cosh_coord (actorMean x w s) σ i)
            ((integrable_const _).add (hint_abs i)) fun u ↦ ?_
          exact (log_cosh_nonneg_and_le_abs (u.ofLp i)).2.trans (by
            simpa [add_sub_cancel] using
              abs_add_le ((actorMean x w s).ofLp i) (u.ofLp i - (actorMean x w s).ofLp i))
      _ = ∑ i : Fin M, (|(actorMean x w s).ofLp i| + √(2 / Real.pi) * σ i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_add (integrable_const _) (hint_abs i), integral_const, probReal_univ,
            smul_eq_mul, one_mul, hdev i]
      _ = (∑ i : Fin M, |(actorMean x w s).ofLp i|) + √(2 / Real.pi) * ∑ i : Fin M, σ i := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ √(M : ℝ) * R + √(2 / Real.pi) * ∑ i : Fin M, σ i := by linarith
  have habs_c : -(Real.log ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det / (2 : ℝ) ^ M) +
      (M : ℝ) / 2) ≤
      |Real.log ((2 * Real.pi) ^ ((M : ℝ) / 2) * √(diagCov σ).det / (2 : ℝ) ^ M) +
        (M : ℝ) / 2| := neg_le_abs _
  linarith

/-- Uniform absolute bound $|\mathrm{H}(\pi_w(\cdot \mid s))| \le K_{\Sigma, \mathrm{R}}$ for
$w \in \mathfrak{B}(\mathrm{R})$. -/
theorem abs_actionEntropy_actorPolicy_le {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R : ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ paramBall d R) (s : S) :
    |actionEntropy (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w s)| ≤
      entropyLowerBound M σ R := by
  have hlo := entropyLowerBound_le_actionEntropy_actorPolicy hx hσ hw s
  have hhi : actionEntropy (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w s) ≤
      entropyLowerBound M σ R := by
    have hR : 0 ≤ R :=
      (norm_nonneg w).trans (by simpa only [Metric.mem_closedBall, dist_zero_right] using hw)
    exact (actionEntropy_nonpos _).trans (entropyLowerBound_nonneg hσ hR)
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Every squashed Gaussian policy $\pi_w$ with $w \in \mathfrak{B}(\mathrm{R})$ has bounded
action entropy (`HasBoundedActionEntropy`). -/
theorem hasBoundedActionEntropy_actorPolicy {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R : ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ paramBall d R) :
    HasBoundedActionEntropy (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w) := by
  have hR : 0 ≤ R :=
    (norm_nonneg w).trans (by simpa only [Metric.mem_closedBall, dist_zero_right] using hw)
  exact hasBoundedActionEntropy_iff.mpr
    ⟨fun s ↦ klDiv_actorPolicy_actionLebesgue_ne_top x (isBoundedFeatureMap_iff.mp hx).1 hσ w s,
      entropyLowerBound M σ R, entropyLowerBound_nonneg hσ hR,
      fun s ↦ abs_actionEntropy_actorPolicy_le hx hσ hw s⟩

end Papers.arxiv_2609_35466
