module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann McLatchie, Louis Sharrock, David T.
   Frazier, Jeremias Knoblauch, "Markov chain Monte Carlo for predictively oriented posteriors",
   arXiv:2610.01818 (v1), https://arxiv.org/abs/2610.01818v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01818.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.LogSobolev.Herbst
import PaperLib.Probability.LogSobolev.HolleyStroock
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Papers.arxiv_2610_01818.FiniteParticleBias
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.LpSeminorm.EDist
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Reference Propagation-of-Chaos Rate via Uniform Log-Sobolev Regularity

Reference propagation-of-chaos comparison bound showing $\beta_{n,m}(Q_n) \le L_n \overline{C} d
/ m$ and
$d_{\mathrm{KL}}(\overline{Q}_{n,m}; Q_n) \le L_n \overline{C} d \lambda_n / m$ under
Wasserstein smoothness of the first-variation parameter gradient and a uniform log-Sobolev
inequality, together with the Holley--Stroock bounded-oscillation sufficient criterion and a
non-trivial measure-dependent mean-field witness on $\mathbb{R}^d$.

## Main declarations

* `wassersteinEDist_empiricalMeasure_update_le`: single-coordinate swap Wasserstein-$1$ bound
  $W_1(\widehat{Q}_m(\theta), \widehat{Q}_m(\theta^{(j \leftarrow z)})) \le
  d(\theta_j, z) / m$.
* `finiteParticleBias_le_of_poc`: propagation-of-chaos bias bound
  $\beta_{n,m}(Q_n) \le L_n \overline{C} d / m$ via particle-exchange symmetrization and
  Herbst/LSI variance control.
* `klDiv_particleProPosterior_poc_bound`: reference propagation-of-chaos KL bound
  $d_{\mathrm{KL}}(\overline{Q}_{n,m}; Q_n) \le L_n \overline{C} d \lambda_n / m$.
* `hasPoCRegularity_of_bounded_oscillation`: Holley--Stroock perturbation criterion certifying
  `HasPoCRegularity` from bounded oscillation of $\delta S(\mu)$.
* `exists_poc_stdGaussian_witness`: non-vacuity witness on $\mathbb{R}^d$ ($d \ge 1$) with a
  genuinely measure-dependent mean-field first variation.

## Source correspondence

* `mcmc-pro-v3.tex` (`arXiv:2610.01818v1`): Appendix D.1 and Appendix D.2.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_01818

section PropagationOfChaosRoute

private lemma empiricalScore_smul_add_smul_le {Θ 𝓧 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝓧] (P : Kernel Θ 𝓧) [IsMarkovKernel P] {S : Measure 𝓧 → 𝓧 → ℝ}
    (hconv : IsConvexScoringRule S) {n : ℕ} (x : Fin n → 𝓧) (Q₁ Q₂ : Measure Θ)
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    empiricalScore S x (inducedPredictive P (ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂)) ≤
      a * empiricalScore S x (inducedPredictive P Q₁) +
        b * empiricalScore S x (inducedPredictive P Q₂) := by
  have hlin : inducedPredictive P (ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂) =
      ENNReal.ofReal a • inducedPredictive P Q₁ + ENNReal.ofReal b • inducedPredictive P Q₂ := by
    simpa [Finset.sum_pair Bool.false_ne_true] using
      inducedPredictive_finset_sum P ({false, true} : Finset Bool)
        (fun i ↦ cond i (ENNReal.ofReal b) (ENNReal.ofReal a)) (fun i ↦ cond i Q₂ Q₁)
  rw [hlin, empiricalScore_def, empiricalScore_def, empiricalScore_def]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    hconv.score_convex (x i) (inducedPredictive P Q₁) (inducedPredictive P Q₂) ha hb hab
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

private lemma empiricalScore_bddBelow_of_score_bddBelow {𝓧 : Type*} [MeasurableSpace 𝓧]
    {S : Measure 𝓧 → 𝓧 → ℝ} {M_S : ℝ} (hM : ∀ P' y, M_S ≤ S P' y)
    {n : ℕ} (x : Fin n → 𝓧) (P' : Measure 𝓧) : min M_S 0 ≤ empiricalScore S x P' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empiricalScore_def]
  · rw [empiricalScore_def]; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum : (n : ℝ) * M_S ≤ ∑ i : Fin n, S P' (x i) :=
      (by simp [Finset.sum_const, nsmul_eq_mul] : (n : ℝ) * M_S = ∑ _i : Fin n, M_S).trans_le
        (Finset.sum_le_sum fun i _ ↦ hM P' (x i))
    exact (min_le_left M_S 0).trans ((by field_simp [hn_pos.ne'] : M_S =
      (n : ℝ)⁻¹ * ((n : ℝ) * M_S)).trans_le (mul_le_mul_of_nonneg_left hsum (by positivity)))

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧
      (∫ a, (∑ i ∈ s, f i a) ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hfi := hf i (Finset.mem_insert_self i t)
    obtain ⟨ht_int, ht_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]; exact ⟨hfi.add ht_int, by rw [integral_add hfi ht_int, ht_eq]⟩

private lemma memLp_finset_sum_fn {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measure_finset_sum_apply {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (μ : ι → Measure Ω) (A : Set Ω) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma integrable_and_integral_empiricalMeasure {α : Type*} [MeasurableSpace α]
    {m : ℕ} (hm : 0 < m) (θ : Fin m → α) {f : α → ℝ} (hf : Measurable f) :
    Integrable f (empiricalMeasure θ) ∧
      (∫ x, f x ∂empiricalMeasure θ) = (m : ℝ)⁻¹ * ∑ j : Fin m, f (θ j) := by
  have hsum : ∀ s : Finset (Fin m), Integrable f (∑ j ∈ s, Measure.dirac (θ j)) ∧
      (∫ x, f x ∂(∑ j ∈ s, Measure.dirac (θ j))) = ∑ j ∈ s, f (θ j) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [integrable_zero_measure]
    | @insert k t hk ih =>
      have hk_int : Integrable f (Measure.dirac (θ k)) :=
        ⟨hf.aestronglyMeasurable, by simp [hasFiniteIntegral_def, lintegral_dirac' _ hf.eNorm]⟩
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact ⟨hk_int.add_measure ih.1, by
        rw [integral_add_measure hk_int ih.1, integral_dirac' f (θ k) hf.stronglyMeasurable, ih.2]⟩
  obtain ⟨hint, heq⟩ := hsum Finset.univ; rw [empiricalMeasure_def]
  refine ⟨hint.smul_measure (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hm.ne')), ?_⟩
  rw [integral_smul_measure, heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

/-- Single-particle swap Wasserstein-$1$ bound for `empiricalMeasure`. -/
theorem wassersteinEDist_empiricalMeasure_update_le {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {m : ℕ} (θ : Fin m → X) (j : Fin m) (z : X) :
    TauCeti.wassersteinEDist 1 (empiricalMeasure θ)
      (empiricalMeasure (Function.update θ j z)) ≤ (m : ℝ≥0∞)⁻¹ * edist (θ j) z := by
  let c : ℝ≥0∞ := (m : ℝ≥0∞)⁻¹
  let σ : Measure X := c • ∑ k ∈ Finset.univ.erase j, Measure.dirac (θ k)
  let τ : Measure X := c • Measure.dirac (θ j)
  have hθ_eq : empiricalMeasure θ = σ + τ := by
    rw [empiricalMeasure_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), smul_add, add_comm]
  have hupd_eq : empiricalMeasure (Function.update θ j z) = σ + τ univ • Measure.dirac z := by
    rw [empiricalMeasure_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), smul_add,
      Function.update_self, add_comm]; congr 1
    · exact congrArg (c • ·) (Finset.sum_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
    · simp [τ, c]
  rw [hθ_eq, hupd_eq]
  refine (TauCeti.wassersteinEDist_add_smul_dirac_le continuous_edist.measurable 1 σ τ z).trans_eq
    ?_
  have hd : Measurable (fun x : X ↦ edist x z) :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable
  rw [eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable]
  simp only [τ, c, lintegral_smul_measure, eNorm_eq_self, lintegral_dirac' _ hd, smul_eq_mul]

private lemma toReal_wassersteinEDist_empiricalMeasure_update_le {E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (hm : 0 < m) (θ : Fin m → E) (j : Fin m) (z : E) :
    (TauCeti.wassersteinEDist 1 (empiricalMeasure θ)
      (empiricalMeasure (Function.update θ j z))).toReal ≤ (m : ℝ)⁻¹ * ‖θ j - z‖ := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
    (Nat.cast_ne_zero.mpr hm.ne')) (edist_ne_top _ _))
    (wassersteinEDist_empiricalMeasure_update_le θ j z)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, edist_dist, dist_eq_norm,
    ENNReal.toReal_ofReal (norm_nonneg _)] at h

private lemma toReal_wassersteinEDist_empiricalMeasure_le_sum {E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (hm : 0 < m) (θ' θ : Fin m → E) :
    (TauCeti.wassersteinEDist 1 (empiricalMeasure θ') (empiricalMeasure θ)).toReal ≤
      (m : ℝ)⁻¹ * ∑ k : Fin m, ‖θ' k - θ k‖ := by
  let π_coup : Measure (E × E) := (m : ℝ≥0∞)⁻¹ • ∑ k : Fin m, Measure.dirac (θ' k, θ k)
  have hcoup : TauCeti.IsCoupling π_coup (empiricalMeasure θ') (empiricalMeasure θ) := by
    refine ⟨Measure.ext fun s hs ↦ ?_, Measure.ext fun s hs ↦ ?_⟩
    · rw [Measure.fst_apply hs, smul_apply, measure_finset_sum_apply, empiricalMeasure_apply _ hs,
        smul_eq_mul]
      exact congrArg (_ * ·) (Finset.sum_congr rfl fun k _ ↦ by
        rw [Measure.dirac_apply' _ (hs.preimage measurable_fst)]; rfl)
    · rw [Measure.snd_apply hs, smul_apply, measure_finset_sum_apply, empiricalMeasure_apply _ hs,
        smul_eq_mul]
      exact congrArg (_ * ·) (Finset.sum_congr rfl fun k _ ↦ by
        rw [Measure.dirac_apply' _ (hs.preimage measurable_snd)]; rfl)
  have hd : Measurable (fun p : E × E ↦ edist p.1 p.2) := continuous_edist.measurable
  have hle := TauCeti.wassersteinEDist_le hcoup 1
  rw [eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable, lintegral_smul_measure] at hle
  simp_rw [eNorm_eq_self] at hle
  have hsum_d : ∫⁻ p : E × E, edist p.1 p.2 ∂(∑ k : Fin m, Measure.dirac (θ' k, θ k)) =
      ∑ k : Fin m, ENNReal.ofReal ‖θ' k - θ k‖ := by
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, lintegral_add_measure,
        lintegral_dirac' _ hd, edist_dist, dist_eq_norm, ih]
  rw [hsum_d, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)] at hle
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
    (Nat.cast_ne_zero.mpr hm.ne')) ENNReal.ofReal_ne_top) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at htr

private lemma memLp_two_of_lsi_of_lipschitzWith {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {C : ℝ} (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C)
    {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith K f) : MemLp f 2 μ := by
  have hLSI' : μ.LogSobolevInequality (⟨C, hC⟩ : ℝ≥0) := hLSI
  have hexp := (hLSI'.integrable_exp_mul_of_lipschitzWith hf 1).add
    (hLSI'.integrable_exp_mul_of_lipschitzWith hf (-1))
  refine (memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).mpr
    ((hexp.const_mul 2).mono' (hf.continuous.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := Real.sum_le_exp_of_nonneg (abs_nonneg (f x)) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h; norm_num [sq_abs] at h
  have hexp_abs : Real.exp |f x| ≤ Real.exp (1 * f x) + Real.exp ((-1) * f x) := by
    rcases abs_choice (f x) with hx | hx <;> rw [hx]
    · simp only [one_mul]; linarith [Real.exp_pos ((-1) * f x)]
    · simp only [neg_one_mul]; linarith [Real.exp_pos (1 * f x)]
  change f x ^ 2 ≤ 2 * (Real.exp (1 * f x) + Real.exp (-1 * f x)); linarith [abs_nonneg (f x)]

private lemma lipschitzWith_one_coord {d : ℕ} (i : Fin d) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]; exact PiLp.norm_apply_le (x - y) i

private lemma lipschitzWith_one_norm {E : Type*} [SeminormedAddCommGroup E] :
    LipschitzWith 1 (fun x : E ↦ ‖x‖) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]; exact abs_norm_sub_norm_le x y

private lemma hasFiniteMoment_empiricalMeasure {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (p : ℝ≥0∞) {m : ℕ} (hm : 0 < m)
    (θ : Fin m → X) : TauCeti.HasFiniteMoment p (empiricalMeasure θ) := by
  classical
  let _ := isProbabilityMeasure_empiricalMeasure hm θ
  let s : Finset X := Finset.univ.image θ
  have hs_meas : MeasurableSet (s : Set X)ᶜ := s.finite_toSet.isClosed.measurableSet.compl
  have hae : ∀ᵐ y ∂empiricalMeasure θ, y ∈ s := by
    rw [ae_iff, show {y : X | y ∉ s} = (s : Set X)ᶜ from rfl,
      empiricalMeasure_apply θ hs_meas]
    simp only [mul_eq_zero, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
    exact Or.inr fun j ↦ indicator_of_notMem (by simp [s]) 1
  exact TauCeti.hasFiniteMoment_of_ae_mem_finset (θ ⟨0, hm⟩) hae

private lemma hasFiniteMoment_two_of_lsi {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {C : ℝ} (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) :
    TauCeti.HasFiniteMoment 2 μ := by
  have hnorm := memLp_two_of_lsi_of_lipschitzWith hLSI hC lipschitzWith_one_norm
  rw [TauCeti.hasFiniteMoment_def]
  refine ⟨0, memLp_dist_iff_memLp_edist.mp ?_⟩
  simpa [dist_zero_right] using hnorm

private lemma abs_deltaS_sub_le_of_poc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {π₀ Qₙ : Measure E} {δS : Measure E → E → ℝ} {L_n C_bar lam_n : ℝ}
    (hPoC : HasPoCRegularity π₀ Qₙ δS L_n C_bar lam_n)
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) (u v : E) :
    |δS μ u - δS μ v| ≤ (‖fderiv ℝ (δS μ) v‖ + L_n * ‖u - v‖) * ‖u - v‖ := by
  have hdiff := hPoC.diff_δS μ hμ
  have hself : (TauCeti.wassersteinEDist 1 μ μ).toReal = 0 := by
    rw [TauCeti.wassersteinEDist_self_of_measurable_edist continuous_edist.measurable,
      ENNReal.toReal_zero]
  have hfd_bdd : ∀ w ∈ segment ℝ v u, ‖fderiv ℝ (δS μ) w‖ ≤ ‖fderiv ℝ (δS μ) v‖ + L_n * ‖u - v‖ :=
    fun w hw ↦ by
      rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
      have hwv : ‖(a • v + b • u) - v‖ ≤ ‖u - v‖ := by
        have ha_eq : a = 1 - b := by linarith
        rw [show (a • v + b • u) - v = b • (u - v) by rw [ha_eq]; module,
          norm_smul, Real.norm_of_nonneg hb]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have hlip := hPoC.fderiv_lip μ μ hμ hμ (a • v + b • u) v
      rw [hself, add_zero] at hlip
      linarith [norm_sub_norm_le (fderiv ℝ (δS μ) (a • v + b • u)) (fderiv ℝ (δS μ) v),
        mul_le_mul_of_nonneg_left hwv hPoC.L_nonneg]
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hdiff w) hfd_bdd
    (convex_segment v u) (left_mem_segment ℝ v u) (right_mem_segment ℝ v u)
  rwa [Real.norm_eq_abs] at hmvt

private lemma integrable_deltaS_of_poc {d : ℕ}
    {π₀ Qₙ : Measure (EuclideanSpace ℝ (Fin d))}
    {δS : Measure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {L_n C_bar lam_n C : ℝ} (hPoC : HasPoCRegularity π₀ Qₙ δS L_n C_bar lam_n)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hLSI : ν.LogSobolevInequality C) (hC : 0 ≤ C) :
    Integrable (δS μ) ν := by
  have hnorm_memLp := memLp_two_of_lsi_of_lipschitzWith hLSI hC lipschitzWith_one_norm
  have hmaj := ((integrable_const |δS μ 0|).add
    ((hnorm_memLp.integrable one_le_two).const_mul ‖fderiv ℝ (δS μ) 0‖)).add
    (hnorm_memLp.integrable_sq.const_mul L_n)
  refine hmaj.mono' (hPoC.diff_δS μ hμ).continuous.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs]
  have hquad := abs_deltaS_sub_le_of_poc hPoC hμ w 0
  rw [sub_zero] at hquad
  simp only [Pi.add_apply]
  linarith [abs_sub_abs_le_abs_sub (δS μ w) (δS μ 0), show (‖fderiv ℝ (δS μ) 0‖ + L_n * ‖w‖) * ‖w‖ =
    ‖fderiv ℝ (δS μ) 0‖ * ‖w‖ + L_n * ‖w‖ ^ 2 by ring]

private lemma continuous_empirical_deltaS_diff {d : ℕ}
    {π₀ Qₙ : Measure (EuclideanSpace ℝ (Fin d))}
    {δS : Measure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {L_n C_bar lam_n : ℝ} (hPoC : HasPoCRegularity π₀ Qₙ δS L_n C_bar lam_n)
    {m : ℕ} (hm : 0 < m) (j : Fin m) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      δS (empiricalMeasure p.2) (p.2 j) - δS (empiricalMeasure p.2) p.1) := by
  let E := EuclideanSpace ℝ (Fin d); have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [Metric.continuous_iff]
  rintro ⟨z₁, θ₁⟩ ε hε
  let μ₁ := empiricalMeasure θ₁
  let _ := isProbabilityMeasure_empiricalMeasure hm θ₁
  have hμ₁ : TauCeti.HasFiniteMoment 2 μ₁ := hasFiniteMoment_empiricalMeasure 2 hm θ₁
  let M : ℝ := L_n * ‖θ₁ j - z₁‖ + ‖fderiv ℝ (δS μ₁) (θ₁ j)‖ + ‖fderiv ℝ (δS μ₁) z₁‖ + 4 * L_n
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity [hPoC.L_nonneg]
  refine ⟨min 1 (ε / (M + 1)), lt_min zero_lt_one (div_pos hε (by linarith)), ?_⟩
  rintro ⟨z₂, θ₂⟩ hdist
  have hdist_le_one : dist (z₂, θ₂) (z₁, θ₁) ≤ 1 := hdist.le.trans (min_le_left _ _)
  have hdist_lt : dist (z₂, θ₂) (z₁, θ₁) < ε / (M + 1) := hdist.trans_le (min_le_right _ _)
  let μ₂ := empiricalMeasure θ₂
  let _ := isProbabilityMeasure_empiricalMeasure hm θ₂
  have hμ₂ : TauCeti.HasFiniteMoment 2 μ₂ := hasFiniteMoment_empiricalMeasure 2 hm θ₂
  have hz_le : ‖z₁ - z₂‖ ≤ dist (z₂, θ₂) (z₁, θ₁) := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact le_max_left _ _
  have hθk_le : ∀ k : Fin m, ‖θ₁ k - θ₂ k‖ ≤ dist (z₂, θ₂) (z₁, θ₁) := fun k ↦ by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact (dist_le_pi_dist θ₂ θ₁ k).trans (le_max_right _ _)
  have hsum : ∑ k : Fin m, ‖θ₁ k - θ₂ k‖ ≤ (m : ℝ) * dist (z₂, θ₂) (z₁, θ₁) :=
    (Finset.sum_le_sum fun k _ ↦ hθk_le k).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  have hw1 : (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal ≤ dist (z₂, θ₂) (z₁, θ₁) :=
    (toReal_wassersteinEDist_empiricalMeasure_le_sum hm θ₁ θ₂).trans
      ((mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)).trans_eq
        (inv_mul_cancel_left₀ hm_pos.ne' _))
  have ht1 : |(δS μ₁ (θ₁ j) - δS μ₂ (θ₁ j)) - (δS μ₁ z₁ - δS μ₂ z₁)| ≤
      L_n * dist (z₂, θ₂) (z₁, θ₁) * ‖θ₁ j - z₁‖ := by
    let h : E → ℝ := δS μ₁ - δS μ₂
    have hh_fd : ∀ w ∈ (univ : Set E),
        ‖fderiv ℝ h w‖ ≤ L_n * (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal :=
      fun w _ ↦ by
        rw [fderiv_sub (hPoC.diff_δS μ₁ hμ₁ w) (hPoC.diff_δS μ₂ hμ₂ w)]
        simpa using hPoC.fderiv_lip μ₁ μ₂ hμ₁ hμ₂ w w
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hPoC.diff_δS μ₁ hμ₁ w).sub (hPoC.diff_δS μ₂ hμ₂ w))
      hh_fd convex_univ (mem_univ z₁) (mem_univ (θ₁ j))
    rw [Real.norm_eq_abs] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw1 hPoC.L_nonneg) (norm_nonneg _))
  have hfd_θ : ‖fderiv ℝ (δS μ₂) (θ₁ j)‖ ≤ ‖fderiv ℝ (δS μ₁) (θ₁ j)‖ + L_n := by
    have hlip := hPoC.fderiv_lip μ₂ μ₁ hμ₂ hμ₁ (θ₁ j) (θ₁ j)
    rw [sub_self, norm_zero, zero_add,
      TauCeti.wassersteinEDist_comm continuous_edist.measurable] at hlip
    linarith [norm_sub_norm_le (fderiv ℝ (δS μ₂) (θ₁ j)) (fderiv ℝ (δS μ₁) (θ₁ j)),
      mul_le_mul_of_nonneg_left (hw1.trans hdist_le_one) hPoC.L_nonneg]
  have hfd_z : ‖fderiv ℝ (δS μ₂) z₁‖ ≤ ‖fderiv ℝ (δS μ₁) z₁‖ + L_n := by
    have hlip := hPoC.fderiv_lip μ₂ μ₁ hμ₂ hμ₁ z₁ z₁
    rw [sub_self, norm_zero, zero_add,
      TauCeti.wassersteinEDist_comm continuous_edist.measurable] at hlip
    linarith [norm_sub_norm_le (fderiv ℝ (δS μ₂) z₁) (fderiv ℝ (δS μ₁) z₁),
      mul_le_mul_of_nonneg_left (hw1.trans hdist_le_one) hPoC.L_nonneg]
  have ht2 : |δS μ₂ (θ₂ j) - δS μ₂ (θ₁ j)| ≤
      (‖fderiv ℝ (δS μ₁) (θ₁ j)‖ + 2 * L_n) * dist (z₂, θ₂) (z₁, θ₁) := by
    have hq := abs_deltaS_sub_le_of_poc hPoC hμ₂ (θ₂ j) (θ₁ j)
    rw [norm_sub_rev] at hq
    have h1 : ‖fderiv ℝ (δS μ₂) (θ₁ j)‖ + L_n * ‖θ₁ j - θ₂ j‖ ≤
        ‖fderiv ℝ (δS μ₁) (θ₁ j)‖ + 2 * L_n := by
      linarith [hfd_θ, mul_le_mul_of_nonneg_left ((hθk_le j).trans hdist_le_one) hPoC.L_nonneg]
    exact hq.trans ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hθk_le j) (by positivity [hPoC.L_nonneg])))
  have ht3 : |δS μ₂ z₂ - δS μ₂ z₁| ≤
      (‖fderiv ℝ (δS μ₁) z₁‖ + 2 * L_n) * dist (z₂, θ₂) (z₁, θ₁) := by
    have hq := abs_deltaS_sub_le_of_poc hPoC hμ₂ z₂ z₁
    rw [norm_sub_rev] at hq
    have h1 : ‖fderiv ℝ (δS μ₂) z₁‖ + L_n * ‖z₁ - z₂‖ ≤
        ‖fderiv ℝ (δS μ₁) z₁‖ + 2 * L_n := by
      linarith [hfd_z, mul_le_mul_of_nonneg_left (hz_le.trans hdist_le_one) hPoC.L_nonneg]
    exact hq.trans ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hz_le (by positivity [hPoC.L_nonneg])))
  rw [Real.dist_eq]
  have hsplit : |(δS μ₂ (θ₂ j) - δS μ₂ z₂) - (δS μ₁ (θ₁ j) - δS μ₁ z₁)| ≤
      |(δS μ₁ (θ₁ j) - δS μ₂ (θ₁ j)) - (δS μ₁ z₁ - δS μ₂ z₁)| +
        |δS μ₂ (θ₂ j) - δS μ₂ (θ₁ j)| + |δS μ₂ z₂ - δS μ₂ z₁| := by
    have heq : (δS μ₂ (θ₂ j) - δS μ₂ z₂) - (δS μ₁ (θ₁ j) - δS μ₁ z₁) =
        -((δS μ₁ (θ₁ j) - δS μ₂ (θ₁ j)) - (δS μ₁ z₁ - δS μ₂ z₁)) +
          (δS μ₂ (θ₂ j) - δS μ₂ (θ₁ j)) - (δS μ₂ z₂ - δS μ₂ z₁) := by ring
    have hneg : |-((δS μ₁ (θ₁ j) - δS μ₂ (θ₁ j)) - (δS μ₁ z₁ - δS μ₂ z₁))| =
        |(δS μ₁ (θ₁ j) - δS μ₂ (θ₁ j)) - (δS μ₁ z₁ - δS μ₂ z₁)| := abs_neg _
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (by rw [hneg])) le_rfl)
  have htot : |(δS μ₂ (θ₂ j) - δS μ₂ z₂) - (δS μ₁ (θ₁ j) - δS μ₁ z₁)| ≤
      M * dist (z₂, θ₂) (z₁, θ₁) := by
    refine hsplit.trans ?_; dsimp [M]
    nlinarith [ht1, ht2, ht3, dist_nonneg (x := (z₂, θ₂)) (y := (z₁, θ₁))]
  have hlt : (M + 1) * dist (z₂, θ₂) (z₁, θ₁) < ε := (lt_div_iff₀' (by linarith)).mp hdist_lt
  linarith [dist_nonneg (x := (z₂, θ₂)) (y := (z₁, θ₁))]

private lemma integral_prod_norm_sub_sq_le_of_lsi {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖q.2 - q.1‖ ^ 2) (μ.prod μ) ∧
    (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖q.2 - q.1‖ ^ 2 ∂(μ.prod μ)) ≤
      2 * (d : ℝ) * C := by
  let E := EuclideanSpace ℝ (Fin d)
  have hnorm_memLp := memLp_two_of_lsi_of_lipschitzWith hLSI hC lipschitzWith_one_norm
  have hsq_int : Integrable (fun q : E × E ↦ ‖q.2 - q.1‖ ^ 2) (μ.prod μ) :=
    (((hnorm_memLp.comp_measurePreserving measurePreserving_snd).add
      (hnorm_memLp.comp_measurePreserving measurePreserving_fst)).integrable_sq).mono'
      ((continuous_snd.sub continuous_fst).norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun q ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le q.2 q.1) 2))
  refine ⟨hsq_int, ?_⟩; rw [integral_prod _ hsq_int]
  have hcoord_memLp : ∀ i : Fin d, MemLp (fun x : E ↦ x i) 2 μ :=
    fun i ↦ memLp_two_of_lsi_of_lipschitzWith hLSI hC (lipschitzWith_one_coord i)
  have hcoord_var : ∀ i : Fin d, variance (fun x : E ↦ x i) μ ≤ C := fun i ↦ by
    simpa using hLSI.variance_le_of_lipschitzWith hC (lipschitzWith_one_coord i)
  have hnorm_eq : ∀ x z : E, ‖z - x‖ ^ 2 = ∑ i : Fin d, (x i - z i) ^ 2 := fun x z ↦ by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]; ring
  have hinner : ∀ x : E, (∫ z : E, ‖z - x‖ ^ 2 ∂μ) =
      ∑ i : Fin d, ((x i - ∫ w, w i ∂μ) ^ 2 + variance (fun z ↦ z i) μ) := fun x ↦ by
    simp_rw [hnorm_eq x]
    have hint_i : ∀ i : Fin d, Integrable (fun z : E ↦ (x i - z i) ^ 2) μ :=
      fun i ↦ ((memLp_const (x i)).sub (hcoord_memLp i)).integrable_sq
    rw [(integrable_and_integral_finset_sum Finset.univ (fun i _ ↦ hint_i i)).2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let m_i : ℝ := ∫ w : E, w i ∂μ
    have hsub_int : Integrable (fun z : E ↦ z i - m_i) μ :=
      ((hcoord_memLp i).integrable one_le_two).sub (integrable_const m_i)
    have hsq_z : Integrable (fun z : E ↦ (z i - m_i) ^ 2) μ :=
      ((hcoord_memLp i).sub (memLp_const m_i)).integrable_sq
    let f₁ : E → ℝ := fun z ↦ (x i - m_i) ^ 2 + (z i - m_i) ^ 2
    let f₂ : E → ℝ := fun z ↦ (2 * (x i - m_i)) * (z i - m_i)
    have hf₁_int : Integrable f₁ μ := (integrable_const _).add hsq_z
    have hf₂_int : Integrable f₂ μ := hsub_int.const_mul _
    have halg : (fun z : E ↦ (x i - z i) ^ 2) = fun z ↦ f₁ z - f₂ z := by
      ext z; dsimp [f₁, f₂]; ring
    have hmean : ∫ z : E, (z i - m_i) ∂μ = 0 := by
      rw [integral_sub ((hcoord_memLp i).integrable one_le_two) (integrable_const m_i),
        integral_const, probReal_univ, one_smul, sub_self]
    rw [halg, integral_sub hf₁_int hf₂_int, integral_add (integrable_const _) hsq_z,
      integral_const_mul, hmean, mul_zero, sub_zero, integral_const, probReal_univ, one_smul,
      ← variance_eq_integral (hcoord_memLp i).aemeasurable]
  have hout_int : ∀ i : Fin d, Integrable (fun x : E ↦
      (x i - ∫ w, w i ∂μ) ^ 2 + variance (fun z ↦ z i) μ) μ := fun i ↦
    (((hcoord_memLp i).sub (memLp_const _)).integrable_sq).add (integrable_const _)
  rw [funext hinner, (integrable_and_integral_finset_sum Finset.univ (fun i _ ↦ hout_int i)).2]
  refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ 2 * C) fun i _ ↦ ?_).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  have hsq_x : Integrable (fun x : E ↦ (x i - ∫ w, w i ∂μ) ^ 2) μ :=
    ((hcoord_memLp i).sub (memLp_const _)).integrable_sq
  rw [integral_add hsq_x (integrable_const _),
    ← variance_eq_integral (hcoord_memLp i).aemeasurable, integral_const, probReal_univ, one_smul]
  linarith [hcoord_var i]

private lemma measurePreserving_swap_update {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {m : ℕ} (j : Fin m) :
    MeasurePreserving (fun p : E × (Fin m → E) ↦ (p.2 j, Function.update p.2 j p.1))
      (μ.prod (Measure.pi fun _ : Fin m ↦ μ)) (μ.prod (Measure.pi fun _ : Fin m ↦ μ)) := by
  let T : E × (Fin m → E) → E × (Fin m → E) := fun p ↦ (p.2 j, Function.update p.2 j p.1)
  have hT_meas : Measurable T := ((measurable_pi_apply j).comp measurable_snd).prodMk
    (measurable_update'.comp (measurable_snd.prodMk measurable_fst))
  refine ⟨hT_meas, Measure.ext_prod_pi fun S hS s hs ↦ ?_⟩
  rw [Measure.map_apply hT_meas (hS.prod (MeasurableSet.univ_pi hs))]
  have hpre : T ⁻¹' (S ×ˢ univ.pi s) = s j ×ˢ univ.pi (Function.update s j S) := by
    ext ⟨z, θ⟩; simp only [T, mem_preimage, mem_prod, Set.mem_pi, mem_univ, true_implies]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by simpa using h2 j, fun k ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by simpa using h2 j, fun k ↦ ?_⟩⟩ <;>
      (by_cases hk : k = j
       · subst hk; simpa using h1
       · simpa [Function.update_of_ne hk] using h2 k)
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ μ (Function.update s j S k)) (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ μ (s k)) (Finset.mem_univ j), Function.update_self]
  rw [Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
  ring

private lemma productPrior_gibbsPosterior_eq {α : Type*} [MeasurableSpace α]
    (π₀ : Measure α) [IsProbabilityMeasure π₀] {c : α → ℝ} (hc : Measurable c)
    (hbdd : ∃ M : ℝ, ∀ x, M ≤ c x) (m : ℕ) :
    productPrior m (gibbsPosterior π₀ c) =
      gibbsPosterior (productPrior m π₀) (fun θ : Fin m → α ↦ ∑ j : Fin m, c (θ j)) := by
  obtain ⟨M, hM⟩ := hbdd
  have hZ_pos : 0 < gibbsPartition π₀ c :=
    gibbsPartition_pos_of_bddBelow hc.aemeasurable ⟨M, ae_of_all _ hM⟩
  let _ : IsProbabilityMeasure (gibbsPosterior π₀ c) :=
    isProbabilityMeasure_gibbsPosterior_of_bddBelow hc.aemeasurable ⟨M, ae_of_all _ hM⟩
  let C₁ : (Fin m → α) → ℝ := fun θ ↦ ∑ j : Fin m, c (θ j)
  have hpart : gibbsPartition (productPrior m π₀) C₁ = (gibbsPartition π₀ c) ^ m := by
    rw [gibbsPartition_eq_integral, productPrior_def]
    have hexp : (fun θ : Fin m → α ↦ Real.exp (-C₁ θ)) =
        fun θ ↦ ∏ j : Fin m, Real.exp (-c (θ j)) := by
      ext θ; simp [C₁, ← Finset.sum_neg_distrib, Real.exp_sum]
    rw [hexp, integral_fintype_prod_eq_prod (f := fun (_ : Fin m) (x : α) ↦ Real.exp (-c x))]
    simp [gibbsPartition_eq_integral, Finset.prod_const]
  rw [productPrior_def]; refine Measure.pi_eq fun s hs ↦ ?_
  rw [gibbsPosterior_apply _ _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  let g : Fin m → α → ℝ≥0∞ := fun j x ↦
    (s j).indicator (fun y ↦ ENNReal.ofReal (gibbsDensity π₀ c y)) x
  have hind : (univ.pi s).indicator
      (fun θ : Fin m → α ↦ ENNReal.ofReal (gibbsDensity (productPrior m π₀) C₁ θ)) =
      fun θ ↦ ∏ j : Fin m, g j (θ j) := by
    classical
    ext θ; by_cases hmem : θ ∈ univ.pi s
    · rw [indicator_of_mem hmem, gibbsDensity_apply, hpart]
      have hprod_real : ((gibbsPartition π₀ c) ^ m)⁻¹ * Real.exp (-C₁ θ) =
          ∏ j : Fin m, gibbsDensity π₀ c (θ j) := by
        simp only [C₁, gibbsDensity_apply, ← Finset.sum_neg_distrib, Real.exp_sum,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
      have hd_nn : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ gibbsDensity π₀ c (θ j) :=
        fun j _ ↦ by rw [gibbsDensity_apply]; positivity
      rw [hprod_real, ENNReal.ofReal_prod_of_nonneg hd_nn]
      exact Finset.prod_congr rfl fun j _ ↦
        (indicator_of_mem (hmem j (mem_univ j)) (fun y ↦ ENNReal.ofReal (gibbsDensity π₀ c y))).symm
    · rw [indicator_of_notMem hmem]
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hmem; obtain ⟨j₀, hj₀⟩ := hmem
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (indicator_of_notMem hj₀ _)).symm
  rw [hind, productPrior_def, TauCeti.lintegral_fintype_prod_eq_prod (f := g) _ fun j ↦
    (ENNReal.measurable_ofReal.comp (measurable_gibbsDensity π₀ hc)).indicator (hs j)]
  exact Finset.prod_congr rfl fun j _ ↦ by
    dsimp [g]; rw [lintegral_indicator (hs j), ← gibbsPosterior_apply π₀ c (hs j)]

private lemma bregmanScoreDiv_nonneg_of_directional {Θ 𝓧 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝓧] (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    {S : Measure 𝓧 → 𝓧 → ℝ} (hconv : IsConvexScoringRule S) {n : ℕ} (x : Fin n → 𝓧)
    (μ Q : Measure Θ) [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] {g : Θ → ℝ}
    (hderiv : Tendsto (fun t : ℝ ↦ t⁻¹ * (empiricalScore S x
      (inducedPredictive P (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • Q)) -
      empiricalScore S x (inducedPredictive P μ)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((∫ w, g w ∂Q) - ∫ w, g w ∂μ))) :
    0 ≤ bregmanScoreDiv P S g x Q μ := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ * (empiricalScore S x
        (inducedPredictive P (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • Q)) -
        empiricalScore S x (inducedPredictive P μ)) ≤
      empiricalScore S x (inducedPredictive P Q) -
        empiricalScore S x (inducedPredictive P μ) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ⟨ht0, ht1⟩
    have hle := empiricalScore_smul_add_smul_le P hconv x μ Q (1 - t) t
      (by linarith) ht0.le (by ring)
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      empiricalScore S x (inducedPredictive P (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • Q)) -
        empiricalScore S x (inducedPredictive P μ) ≤
      t * (empiricalScore S x (inducedPredictive P Q) -
        empiricalScore S x (inducedPredictive P μ))) (inv_nonneg.mpr ht0.le)
    rwa [inv_mul_cancel_left₀ ht0.ne'] at hmul
  rw [bregmanScoreDiv_def]; linarith [le_of_tendsto hderiv hev]

section PoCBounds

variable {d : ℕ} {𝓧 : Type*} [MeasurableSpace 𝓧]
  (P : Kernel (EuclideanSpace ℝ (Fin d)) 𝓧) [IsMarkovKernel P]
  {S : Measure 𝓧 → 𝓧 → ℝ}
  {π₀ Qₙ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Qₙ]
  {δS : Measure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
  {L_n C_bar lam_n : ℝ}

/-- Under Assumption 1 (`IsConvexScoringRule`) and Assumption D.1 (`HasPoCRegularity`,
Appendix D.1), the finite-particle bias at $Q_n$ satisfies
$\beta_{n,m}(Q_n) \le L_n \overline{C} d / m$ for all $m \ge 1$. -/
theorem finiteParticleBias_le_of_poc (hconv : IsConvexScoringRule S)
    (hPoC : HasPoCRegularity π₀ Qₙ δS L_n C_bar lam_n) {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hloss_int : Integrable (finiteParticleLoss P S x) (productPrior m Qₙ))
    (hderiv : ∀ (μ Q : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure μ] [IsProbabilityMeasure Q],
      TauCeti.HasFiniteMoment 2 μ → TauCeti.HasFiniteMoment 2 Q →
      Tendsto (fun t : ℝ ↦ t⁻¹ * (empiricalScore S x
        (inducedPredictive P (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • Q)) -
        empiricalScore S x (inducedPredictive P μ)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((∫ w, δS μ w ∂Q) - ∫ w, δS μ w ∂μ))) :
    finiteParticleBias P S m x Qₙ ≤ L_n * C_bar * (d : ℝ) / (m : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d); have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hQn_mom2 : TauCeti.HasFiniteMoment 2 Qₙ :=
    hasFiniteMoment_two_of_lsi hPoC.lsi_Qn hPoC.C_pos.le
  have hnorm_memLp := memLp_two_of_lsi_of_lipschitzWith hPoC.lsi_Qn hPoC.C_pos.le
    lipschitzWith_one_norm
  let A : Fin m → (Fin m → E) → E → ℝ := fun j θ z ↦
    δS (empiricalMeasure θ) (θ j) - δS (empiricalMeasure θ) z
  have hpt_loss : ∀ θ : Fin m → E,
      finiteParticleLoss P S x θ - empiricalScore S x (inducedPredictive P Qₙ) ≤
        (m : ℝ)⁻¹ * ∑ j : Fin m, ∫ z : E, A j θ z ∂Qₙ := fun θ ↦ by
    let _ := isProbabilityMeasure_empiricalMeasure hm θ
    have hemp_mom2 : TauCeti.HasFiniteMoment 2 (empiricalMeasure θ) :=
      hasFiniteMoment_empiricalMeasure 2 hm θ
    have hbreg := bregmanScoreDiv_nonneg_of_directional P hconv x (empiricalMeasure θ) Qₙ
      (hderiv (empiricalMeasure θ) Qₙ hemp_mom2 hQn_mom2)
    rw [bregmanScoreDiv_def] at hbreg
    have hδS_cont := (hPoC.diff_δS (empiricalMeasure θ) hemp_mom2).continuous
    have hemp_int := (integrable_and_integral_empiricalMeasure hm θ hδS_cont.measurable).2
    have hδS_int_Qn := integrable_deltaS_of_poc hPoC hemp_mom2 hPoC.lsi_Qn hPoC.C_pos.le
    have hconst : ∀ j : Fin m, ∫ z : E, A j θ z ∂Qₙ =
        δS (empiricalMeasure θ) (θ j) - ∫ z : E, δS (empiricalMeasure θ) z ∂Qₙ := fun j ↦ by
      dsimp [A]
      rw [integral_sub (integrable_const _) hδS_int_Qn, integral_const, probReal_univ, one_smul]
    have hsum_A : (m : ℝ)⁻¹ * ∑ j : Fin m, ∫ z : E, A j θ z ∂Qₙ =
        (m : ℝ)⁻¹ * ∑ j : Fin m, δS (empiricalMeasure θ) (θ j) -
          ∫ z : E, δS (empiricalMeasure θ) z ∂Qₙ := by
      simp_rw [hconst, Finset.sum_sub_distrib, mul_sub, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hm_pos.ne']
    rw [finiteParticleLoss_def]; linarith
  let π_prod : Measure (E × (Fin m → E)) := Qₙ.prod (Measure.pi fun _ : Fin m ↦ Qₙ)
  have hA_int_prod : ∀ j : Fin m, Integrable (fun p : E × (Fin m → E) ↦ A j p.2 p.1) π_prod :=
    fun j ↦ by
      have hmp_snd : MeasurePreserving Prod.snd π_prod (Measure.pi fun _ : Fin m ↦ Qₙ) :=
        measurePreserving_snd
      have hmp_fst : MeasurePreserving Prod.fst π_prod Qₙ := measurePreserving_fst
      have hS_memLp : MemLp (fun p : E × (Fin m → E) ↦
          1 + ‖p.1‖ + ∑ k : Fin m, ‖p.2 k‖) 2 π_prod := by
        have hsum_lp : MemLp (fun p : E × (Fin m → E) ↦ ∑ k : Fin m, ‖p.2 k‖) 2 π_prod :=
          memLp_finset_sum_fn Finset.univ fun k _ ↦ hnorm_memLp.comp_measurePreserving
            ((measurePreserving_eval (fun _ : Fin m ↦ Qₙ) k).comp hmp_snd)
        exact ((memLp_const (1 : ℝ)).add (hnorm_memLp.comp_measurePreserving hmp_fst)).add hsum_lp
      let D₀ : ℝ := ‖fderiv ℝ (δS (Measure.dirac (0 : E))) 0‖
      refine (hS_memLp.integrable_sq.const_mul (D₀ + 3 * L_n)).mono'
        (continuous_empirical_deltaS_diff hPoC hm j).aestronglyMeasurable
        (ae_of_all _ fun ⟨z, θ⟩ ↦ ?_)
      let _ := isProbabilityMeasure_empiricalMeasure hm θ
      have hemp_mom2 : TauCeti.HasFiniteMoment 2 (empiricalMeasure θ) :=
        hasFiniteMoment_empiricalMeasure 2 hm θ
      have hdir0 : empiricalMeasure (fun _ : Fin m ↦ (0 : E)) = Measure.dirac 0 := by
        ext s hs; rw [empiricalMeasure_apply _ hs, Measure.dirac_apply' _ hs]
        simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm.ne') (ENNReal.natCast_ne_top m)]
      have hw0 : (TauCeti.wassersteinEDist 1 (empiricalMeasure θ) (Measure.dirac 0)).toReal ≤
          (m : ℝ)⁻¹ * ∑ k : Fin m, ‖θ k‖ := by
        rw [← hdir0]
        simpa [sub_zero] using
          toReal_wassersteinEDist_empiricalMeasure_le_sum hm θ (fun _ : Fin m ↦ (0 : E))
      have hfd_z : ‖fderiv ℝ (δS (empiricalMeasure θ)) z‖ ≤
          D₀ + L_n * (‖z‖ + (m : ℝ)⁻¹ * ∑ k : Fin m, ‖θ k‖) := by
        have hlip := hPoC.fderiv_lip (empiricalMeasure θ) (Measure.dirac 0)
          hemp_mom2 (TauCeti.hasFiniteMoment_dirac 2 0) z 0
        rw [sub_zero] at hlip
        linarith [norm_sub_norm_le (fderiv ℝ (δS (empiricalMeasure θ)) z)
            (fderiv ℝ (δS (Measure.dirac 0)) 0),
          mul_le_mul_of_nonneg_left (add_le_add_left hw0 ‖z‖) hPoC.L_nonneg]
      have hquad := abs_deltaS_sub_le_of_poc hPoC hemp_mom2 (θ j) z
      let S_val : ℝ := 1 + ‖z‖ + ∑ k : Fin m, ‖θ k‖
      have hsum_nn : 0 ≤ ∑ k : Fin m, ‖θ k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hS_pos : 1 ≤ S_val := by dsimp [S_val]; linarith [norm_nonneg z]
      have hθj_le : ‖θ j‖ ≤ ∑ k : Fin m, ‖θ k‖ :=
        Finset.single_le_sum (f := fun k : Fin m ↦ ‖θ k‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ j)
      have hdiff_le : ‖θ j - z‖ ≤ S_val := by
        dsimp [S_val]; linarith [norm_sub_le (θ j) z, hθj_le]
      have havg_le : (m : ℝ)⁻¹ * ∑ k : Fin m, ‖θ k‖ ≤ ∑ k : Fin m, ‖θ k‖ :=
        mul_le_of_le_one_left hsum_nn (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hm))
      have hcoef_le : ‖fderiv ℝ (δS (empiricalMeasure θ)) z‖ + L_n * ‖θ j - z‖ ≤
          (D₀ + 3 * L_n) * S_val := by
        have hsum_le : ‖z‖ + (m : ℝ)⁻¹ * ∑ k : Fin m, ‖θ k‖ ≤ S_val := by
          dsimp [S_val]; linarith [havg_le]
        have hD₀_nn : 0 ≤ D₀ := norm_nonneg _
        nlinarith [hPoC.L_nonneg, hS_pos]
      rw [Real.norm_eq_abs]
      have hpos : 0 ≤ D₀ + 3 * L_n :=
        by positivity [norm_nonneg (fderiv ℝ (δS (Measure.dirac (0 : E))) 0), hPoC.L_nonneg]
      exact hquad.trans ((mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg hpos (by linarith))).trans_eq (by ring)))
  obtain ⟨hsq_prod_int, hlsi_bound⟩ :=
    integral_prod_norm_sub_sq_le_of_lsi hPoC.lsi_Qn hPoC.C_pos.le
  have hcoord_bound : ∀ j : Fin m,
      (∫ θ : Fin m → E, (∫ z : E, A j θ z ∂Qₙ) ∂productPrior m Qₙ) ≤
        L_n * C_bar * (d : ℝ) / (m : ℝ) := fun j ↦ by
    have hfub : ∫ θ : Fin m → E, (∫ z : E, A j θ z ∂Qₙ) ∂productPrior m Qₙ =
        ∫ p : E × (Fin m → E), A j p.2 p.1 ∂π_prod := by
      rw [productPrior_def, ← integral_prod_symm _ (hA_int_prod j)]
    let T : E × (Fin m → E) → E × (Fin m → E) := fun p ↦ (p.2 j, Function.update p.2 j p.1)
    have hmp := measurePreserving_swap_update Qₙ j
    let eT : E × (Fin m → E) ≃ᵐ E × (Fin m → E) :=
      { toFun := T, invFun := T, left_inv := fun ⟨_, _⟩ ↦ by simp [T]
        right_inv := fun ⟨_, _⟩ ↦ by simp [T]
        measurable_toFun := hmp.measurable, measurable_invFun := hmp.measurable }
    have hswap_eq : ∫ p : E × (Fin m → E), A j p.2 p.1 ∂π_prod =
        ∫ p : E × (Fin m → E), A j (Function.update p.2 j p.1) (p.2 j) ∂π_prod :=
      (hmp.integral_comp eT.measurableEmbedding (fun q : E × (Fin m → E) ↦ A j q.2 q.1)).symm
    have hA_swap_int : Integrable (fun p : E × (Fin m → E) ↦
        A j (Function.update p.2 j p.1) (p.2 j)) π_prod :=
      (hmp.integrable_comp (continuous_empirical_deltaS_diff hPoC hm j).aestronglyMeasurable).mpr
        (hA_int_prod j)
    have hhalf : ∫ p : E × (Fin m → E), A j p.2 p.1 ∂π_prod = (1 / 2 : ℝ) *
        ∫ p : E × (Fin m → E), (A j p.2 p.1 + A j (Function.update p.2 j p.1) (p.2 j)) ∂π_prod := by
      rw [integral_add (hA_int_prod j) hA_swap_int, ← hswap_eq]; ring
    have hpt_quad : ∀ p : E × (Fin m → E),
        A j p.2 p.1 + A j (Function.update p.2 j p.1) (p.2 j) ≤
          (L_n / (m : ℝ)) * ‖p.2 j - p.1‖ ^ 2 := by
      rintro ⟨z, θ⟩
      let μ₁ := empiricalMeasure θ; let μ₂ := empiricalMeasure (Function.update θ j z)
      let _ := isProbabilityMeasure_empiricalMeasure hm θ
      let _ := isProbabilityMeasure_empiricalMeasure hm (Function.update θ j z)
      have hμ₁_mom2 : TauCeti.HasFiniteMoment 2 μ₁ := hasFiniteMoment_empiricalMeasure 2 hm θ
      have hμ₂_mom2 : TauCeti.HasFiniteMoment 2 μ₂ :=
        hasFiniteMoment_empiricalMeasure 2 hm (Function.update θ j z)
      let h : E → ℝ := δS μ₁ - δS μ₂
      let C_h : ℝ := L_n * (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal
      have hh_fd : ∀ w ∈ (univ : Set E), ‖fderiv ℝ h w‖ ≤ C_h := fun w _ ↦ by
        rw [fderiv_sub (hPoC.diff_δS μ₁ hμ₁_mom2 w) (hPoC.diff_δS μ₂ hμ₂_mom2 w)]
        simpa [C_h] using hPoC.fderiv_lip μ₁ μ₂ hμ₁_mom2 hμ₂_mom2 w w
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun w _ ↦ (hPoC.diff_δS μ₁ hμ₁_mom2 w).sub (hPoC.diff_δS μ₂ hμ₂_mom2 w))
        hh_fd convex_univ (mem_univ z) (mem_univ (θ j))
      rw [Real.norm_eq_abs] at hmvt
      have halg : A j θ z + A j (Function.update θ j z) (θ j) = h (θ j) - h z := by
        dsimp [A, h, μ₁, μ₂]; rw [Function.update_self]; ring
      have hw_ub : C_h ≤ (L_n / (m : ℝ)) * ‖θ j - z‖ :=
        (mul_le_mul_of_nonneg_left
          (toReal_wassersteinEDist_empiricalMeasure_update_le hm θ j z) hPoC.L_nonneg).trans_eq
          (by ring)
      exact halg.trans_le (((le_abs_self _).trans hmvt).trans
        ((mul_le_mul_of_nonneg_right hw_ub (norm_nonneg _)).trans_eq (by ring)))
    have hmp_pair : MeasurePreserving (Prod.map id (fun θ : Fin m → E ↦ θ j))
        π_prod (Qₙ.prod Qₙ) :=
      (MeasurePreserving.id Qₙ).prod (measurePreserving_eval (fun _ : Fin m ↦ Qₙ) j)
    have hsq_cont : Continuous (fun q : E × E ↦ ‖q.2 - q.1‖ ^ 2) :=
      (continuous_snd.sub continuous_fst).norm.pow 2
    have hsq_int : Integrable (fun p : E × (Fin m → E) ↦ ‖p.2 j - p.1‖ ^ 2) π_prod :=
      (hmp_pair.integrable_comp hsq_cont.aestronglyMeasurable).mpr hsq_prod_int
    have hsq_eval : ∫ p : E × (Fin m → E), ‖p.2 j - p.1‖ ^ 2 ∂π_prod =
        ∫ q : E × E, ‖q.2 - q.1‖ ^ 2 ∂(Qₙ.prod Qₙ) := by
      have hf_ae : AEStronglyMeasurable (fun q : E × E ↦ ‖q.2 - q.1‖ ^ 2)
          (π_prod.map (Prod.map id fun θ ↦ θ j)) := hsq_cont.aestronglyMeasurable
      rw [← hmp_pair.map_eq, integral_map hmp_pair.measurable.aemeasurable hf_ae]; rfl
    have hint_quad : (∫ p : E × (Fin m → E),
          (A j p.2 p.1 + A j (Function.update p.2 j p.1) (p.2 j)) ∂π_prod) ≤
        (L_n / (m : ℝ)) * (2 * (d : ℝ) * C_bar) := by
      refine (integral_mono ((hA_int_prod j).add hA_swap_int) (hsq_int.const_mul _)
        hpt_quad).trans ?_
      rw [integral_const_mul, hsq_eval]
      exact mul_le_mul_of_nonneg_left hlsi_bound (div_nonneg hPoC.L_nonneg hm_pos.le)
    rw [hfub, hhalf]
    exact (mul_le_mul_of_nonneg_left hint_quad (by positivity)).trans_eq (by ring)
  have hA_int_θ : ∀ j : Fin m, Integrable (fun θ : Fin m → E ↦ ∫ z : E, A j θ z ∂Qₙ)
      (productPrior m Qₙ) := fun j ↦ by
    rw [productPrior_def]; exact (hA_int_prod j).integral_prod_right
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_finset_sum Finset.univ
    (fun j _ ↦ hA_int_θ j)
  have hdiff_eq : (∫ θ, finiteParticleLoss P S x θ ∂productPrior m Qₙ) -
      empiricalScore S x (inducedPredictive P Qₙ) =
      ∫ θ, (finiteParticleLoss P S x θ - empiricalScore S x (inducedPredictive P Qₙ))
        ∂productPrior m Qₙ := by
    rw [integral_sub hloss_int (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [finiteParticleBias_def, hdiff_eq]
  refine (integral_mono (hloss_int.sub (integrable_const _))
    (hsum_int.const_mul (m : ℝ)⁻¹) hpt_loss).trans ?_
  rw [integral_const_mul, hsum_eq]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hcoord_bound j)
    (inv_nonneg.mpr hm_pos.le)).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hm_pos.ne'])

/-- Reference propagation-of-chaos posterior comparison (`\label{prop:poc-reference-route}`,
Appendix D.1): $d_{\mathrm{KL}}(\overline{Q}_{n,m}; Q_n) \le L_n \overline{C} d \lambda_n / m$ for
all $m \ge 1$. -/
theorem klDiv_particleProPosterior_poc_bound (hconv : IsConvexScoringRule S)
    [IsProbabilityMeasure π₀] (hPoC : HasPoCRegularity π₀ Qₙ δS L_n C_bar lam_n)
    (hQn_gibbs : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * δS Qₙ θ))
    (hbdd_g : ∃ M_g : ℝ, ∀ θ, M_g ≤ δS Qₙ θ) (hbdd_S : ∃ M_S : ℝ, ∀ P' y, M_S ≤ S P' y)
    {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hloss_meas : Measurable (finiteParticleLoss P S (m := m) x))
    (hloss_int : Integrable (finiteParticleLoss P S x) (productPrior m Qₙ))
    (hderiv : ∀ (μ Q : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure μ] [IsProbabilityMeasure Q],
      TauCeti.HasFiniteMoment 2 μ → TauCeti.HasFiniteMoment 2 Q →
      Tendsto (fun t : ℝ ↦ t⁻¹ * (empiricalScore S x
        (inducedPredictive P (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • Q)) -
        empiricalScore S x (inducedPredictive P μ)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((∫ w, δS μ w ∂Q) - ∫ w, δS μ w ∂μ))) :
    (klDiv (particleProPosterior P S π₀ lam_n m x) Qₙ).toReal ≤
      L_n * C_bar * (d : ℝ) * lam_n / (m : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hlam_pos : 0 < lam_n := hPoC.lam_pos
  have hQn_mom2 : TauCeti.HasFiniteMoment 2 Qₙ :=
    hasFiniteMoment_two_of_lsi hPoC.lsi_Qn hPoC.C_pos.le
  have hg_cont : Continuous (δS Qₙ) := (hPoC.diff_δS Qₙ hQn_mom2).continuous
  let c₁ : E → ℝ := fun w ↦ lam_n * δS Qₙ w
  have hc₁_meas : Measurable c₁ := (hg_cont.const_mul lam_n).measurable
  obtain ⟨M_g, hM_g⟩ := hbdd_g
  have hc₁_bdd_pt : ∀ w : E, lam_n * M_g ≤ c₁ w := fun w ↦
    mul_le_mul_of_nonneg_left (hM_g w) hlam_pos.le
  let C₁ : (Fin m → E) → ℝ := fun θ ↦ ∑ j : Fin m, c₁ (θ j)
  have hC₁_meas : Measurable C₁ := by fun_prop
  have hC₁_lo : ∀ θ : Fin m → E, (m : ℝ) * (lam_n * M_g) ≤ C₁ θ := fun θ ↦
    (by simp [Finset.sum_const, nsmul_eq_mul] : (m : ℝ) * (lam_n * M_g) =
      ∑ _j : Fin m, (lam_n * M_g)).trans_le (Finset.sum_le_sum fun j _ ↦ hc₁_bdd_pt (θ j))
  have hC₁_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ C₁ θ := ⟨_, ae_of_all _ hC₁_lo⟩
  have hprod_Qn : productPrior m Qₙ = gibbsPosterior (productPrior m π₀) C₁ :=
    hQn_gibbs ▸ productPrior_gibbsPosterior_eq π₀ hc₁_meas ⟨lam_n * M_g, hc₁_bdd_pt⟩ m
  let cm : (Fin m → E) → ℝ := fun θ ↦ (m : ℝ) * lam_n * finiteParticleLoss P S x θ
  have hcm_meas : Measurable cm := hloss_meas.const_mul ((m : ℝ) * lam_n)
  obtain ⟨M_S, hM_S⟩ := hbdd_S
  have hcm_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ cm θ :=
    ⟨(m : ℝ) * lam_n * min M_S 0, ae_of_all _ fun θ ↦ by
      dsimp [cm]; rw [finiteParticleLoss_def]
      exact mul_le_mul_of_nonneg_left
        (empiricalScore_bddBelow_of_score_bddBelow hM_S x _) (by positivity)⟩
  let Qnm : Measure (Fin m → E) := particleProGibbs (m := m) P S π₀ lam_n x
  have hQnm_eq : Qnm = gibbsPosterior (productPrior m π₀) cm := particleProGibbs_def _ _ _ _ _
  have hQnm_prob : IsProbabilityMeasure Qnm :=
    hQnm_eq ▸ isProbabilityMeasure_gibbsPosterior_of_bddBelow hcm_meas.aemeasurable hcm_bdd
  have hQnm_kl : klDiv Qnm (productPrior m π₀) ≠ ∞ :=
    hQnm_eq ▸ klDiv_gibbsPosterior_self_ne_top hcm_meas.aemeasurable hcm_bdd
  have hcm_int_Qnm : Integrable cm Qnm :=
    hQnm_eq ▸ integrable_self_gibbsPosterior_of_bddBelow hcm_meas.aemeasurable hcm_bdd
  have hg_int_Qn := integrable_deltaS_of_poc hPoC hQn_mom2 hPoC.lsi_Qn hPoC.C_pos.le
  have hC₁_upper : ∀ θ : Fin m → E, C₁ θ - (m : ℝ) * lam_n * ∫ w, δS Qₙ w ∂Qₙ ≤
      cm θ - (m : ℝ) * lam_n * empiricalScore S x (inducedPredictive P Qₙ) := fun θ ↦ by
    let _ := isProbabilityMeasure_empiricalMeasure hm θ
    have hemp_mom2 : TauCeti.HasFiniteMoment 2 (empiricalMeasure θ) :=
      hasFiniteMoment_empiricalMeasure 2 hm θ
    have hbreg := bregmanScoreDiv_nonneg_of_directional P hconv x Qₙ (empiricalMeasure θ)
      (hderiv Qₙ (empiricalMeasure θ) hQn_mom2 hemp_mom2)
    rw [bregmanScoreDiv_def,
      (integrable_and_integral_empiricalMeasure hm θ hg_cont.measurable).2,
      ← finiteParticleLoss_def] at hbreg
    have hmul := mul_le_mul_of_nonneg_left hbreg (mul_pos hm_pos hlam_pos).le
    have hC₁_eq : (m : ℝ) * lam_n * ((m : ℝ)⁻¹ * ∑ j : Fin m, δS Qₙ (θ j)) = C₁ θ := by
      dsimp [C₁, c₁]; rw [← Finset.mul_sum]; field_simp [hm_pos.ne']
    rw [mul_zero, mul_sub, mul_sub, mul_sub, hC₁_eq] at hmul; dsimp [cm]; linarith
  have hC₁_int_Qnm : Integrable C₁ Qnm := by
    let B₀ : ℝ := -((m : ℝ) * lam_n * empiricalScore S x (inducedPredictive P Qₙ)) +
      (m : ℝ) * lam_n * ∫ w, δS Qₙ w ∂Qₙ
    let M₀ : ℝ := |(m : ℝ) * (lam_n * M_g)|
    refine ((((hcm_int_Qnm.add (integrable_const B₀)).norm).add (integrable_const M₀))).mono'
      hC₁_meas.aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by dsimp [M₀]; linarith [hC₁_lo θ, neg_abs_le ((m : ℝ) * (lam_n * M_g)),
        abs_nonneg (cm θ + B₀)],
      by dsimp [B₀, M₀] at *; linarith [hC₁_upper θ, le_abs_self (cm θ + B₀),
        abs_nonneg ((m : ℝ) * (lam_n * M_g))]⟩
  have hprod_kl : klDiv (productPrior m Qₙ) (productPrior m π₀) ≠ ∞ :=
    hprod_Qn ▸ klDiv_gibbsPosterior_self_ne_top hC₁_meas.aemeasurable hC₁_bdd
  have hC₁_prod_eval : ∫ θ, C₁ θ ∂productPrior m Qₙ = (m : ℝ) * lam_n * ∫ w, δS Qₙ w ∂Qₙ := by
    have hcoord : ∀ j : Fin m, Integrable (fun θ : Fin m → E ↦ c₁ (θ j)) (productPrior m Qₙ) :=
      fun j ↦ productPrior_def m Qₙ ▸ integrable_comp_eval (μ := fun _ : Fin m ↦ Qₙ) (i := j)
        (hg_int_Qn.const_mul lam_n)
    rw [(integrable_and_integral_finset_sum Finset.univ (fun j _ ↦ hcoord j)).2]
    have heval : ∀ j : Fin m, ∫ θ : Fin m → E, c₁ (θ j) ∂productPrior m Qₙ =
        lam_n * ∫ w, δS Qₙ w ∂Qₙ := fun j ↦ by
      have hmap : (productPrior m Qₙ).map (fun θ : Fin m → E ↦ θ j) = Qₙ :=
        particleMarginal_def (productPrior m Qₙ) j ▸ particleMarginal_productPrior Qₙ j
      have hcomp : ∫ w : E, c₁ w ∂((productPrior m Qₙ).map fun θ ↦ θ j) =
          ∫ θ : Fin m → E, c₁ (θ j) ∂productPrior m Qₙ :=
        integral_map (measurable_pi_apply j).aemeasurable
          (hg_cont.const_mul lam_n).aestronglyMeasurable
      rw [← hcomp, hmap]; exact integral_const_mul lam_n _
    simp [heval, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hid_Qnm := toReal_klDiv_add_integral_eq_klDiv_gibbsPosterior_sub_log
    (γ := productPrior m π₀) (μ := Qnm) hC₁_meas.aemeasurable hC₁_bdd hC₁_int_Qnm hQnm_kl
  have hid_prod := toReal_klDiv_gibbsPosterior_add_integral
    (γ := productPrior m π₀) hC₁_meas.aemeasurable hC₁_bdd
  rw [← hprod_Qn] at hid_Qnm hid_prod
  have hQnm_opt : (klDiv Qnm (productPrior m π₀)).toReal + ∫ θ, cm θ ∂Qnm ≤
      (klDiv (productPrior m Qₙ) (productPrior m π₀)).toReal + ∫ θ, cm θ ∂productPrior m Qₙ := by
    have h1 := toReal_klDiv_gibbsPosterior_add_integral
      (γ := productPrior m π₀) hcm_meas.aemeasurable hcm_bdd
    rw [← hQnm_eq] at h1
    linarith [neg_log_gibbsPartition_le_toReal_klDiv_add_integral
      (γ := productPrior m π₀) (μ := productPrior m Qₙ) hcm_meas.aemeasurable hcm_bdd
      (hloss_int.const_mul ((m : ℝ) * lam_n)) hprod_kl]
  have hC₁_diff_le : ∫ θ, C₁ θ ∂Qnm - ∫ θ, C₁ θ ∂productPrior m Qₙ ≤
      ∫ θ, cm θ ∂Qnm - (m : ℝ) * lam_n * empiricalScore S x (inducedPredictive P Qₙ) := by
    rw [hC₁_prod_eval]
    have hmono := integral_mono (f := fun θ ↦ C₁ θ - (m : ℝ) * lam_n * ∫ w, δS Qₙ w ∂Qₙ)
      (g := fun θ ↦ cm θ - (m : ℝ) * lam_n * empiricalScore S x (inducedPredictive P Qₙ))
      (hC₁_int_Qnm.sub (integrable_const _)) (hcm_int_Qnm.sub (integrable_const _)) hC₁_upper
    rwa [integral_sub hC₁_int_Qnm (integrable_const _),
      integral_sub hcm_int_Qnm (integrable_const _),
      integral_const, integral_const, probReal_univ, one_smul, one_smul] at hmono
  have hjoint_kl_le : (klDiv Qnm (productPrior m Qₙ)).toReal ≤
      (m : ℝ) * lam_n * finiteParticleBias P S m x Qₙ := by
    have hcm_prod : ∫ θ, cm θ ∂productPrior m Qₙ =
        (m : ℝ) * lam_n * ∫ θ, finiteParticleLoss P S x θ ∂productPrior m Qₙ :=
      integral_const_mul ((m : ℝ) * lam_n) _
    rw [finiteParticleBias_def]; linarith
  have hmarg_toReal : (m : ℝ) * (klDiv (particleProPosterior P S π₀ lam_n m x) Qₙ).toReal ≤
      (klDiv Qnm (productPrior m Qₙ)).toReal := by
    have h := ENNReal.toReal_mono (hprod_Qn ▸ klDiv_gibbsPosterior_ne_top_of_integrable
      hC₁_meas.aemeasurable hC₁_bdd hC₁_int_Qnm hQnm_kl)
      (particleProPosterior_def P S π₀ lam_n m x ▸ mul_klDiv_meanParticleMarginal_le hm Qnm Qₙ)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  have hbias_le := finiteParticleBias_le_of_poc P hconv hPoC hm x hloss_int hderiv
  exact ((le_of_mul_le_mul_left (by linarith) hm_pos).trans
    (mul_le_mul_of_nonneg_left hbias_le hlam_pos.le)).trans_eq (by ring)

end PoCBounds

/-- Holley–Stroock bounded-oscillation sufficient condition for `HasPoCRegularity`
(Appendix D.1–D.2). -/
theorem hasPoCRegularity_of_bounded_oscillation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (π₀ Qₙ : Measure E) [IsProbabilityMeasure π₀] [IsProbabilityMeasure Qₙ]
    (δS : Measure E → E → ℝ) {L_n C_π lam_n a b : ℝ}
    (hL : 0 ≤ L_n) (hC_π : 0 < C_π) (hlam : 0 < lam_n) (hπ_lsi : π₀.LogSobolevInequality C_π)
    (hQn_mom2 : TauCeti.HasFiniteMoment 2 Qₙ)
    (hdiff : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      TauCeti.HasFiniteMoment 2 μ → Differentiable ℝ (δS μ))
    (hfderiv_lip : ∀ (μ μ' : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'],
      TauCeti.HasFiniteMoment 2 μ → TauCeti.HasFiniteMoment 2 μ' → ∀ (θ θ' : E),
        ‖fderiv ℝ (δS μ) θ - fderiv ℝ (δS μ') θ'‖ ≤
          L_n * (‖θ - θ'‖ + (TauCeti.wassersteinEDist 1 μ μ').toReal))
    (hosc : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      TauCeti.HasFiniteMoment 2 μ → ∀ θ : E, δS μ θ ∈ Icc a b)
    (hQn_eq : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * δS Qₙ θ)) :
    HasPoCRegularity π₀ Qₙ δS L_n (Real.exp (lam_n * (b - a)) * C_π) lam_n := by
  have hprox_lsi : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      TauCeti.HasFiniteMoment 2 μ →
      (gibbsPosterior π₀ fun θ ↦ lam_n * δS μ θ).LogSobolevInequality
        (Real.exp (lam_n * (b - a)) * C_π) := fun μ _ hμ ↦ by
    rw [gibbsPosterior_eq_tilted]
    have hhs := hπ_lsi.tilted hC_π.le
      (((hdiff μ hμ).continuous.const_mul lam_n).neg.aestronglyMeasurable)
      (ae_of_all _ fun θ ↦ ⟨neg_le_neg (mul_le_mul_of_nonneg_left (hosc μ hμ θ).2 hlam.le),
        neg_le_neg (mul_le_mul_of_nonneg_left (hosc μ hμ θ).1 hlam.le)⟩)
    rwa [show -(lam_n * a) - -(lam_n * b) = lam_n * (b - a) by ring] at hhs
  exact { L_nonneg := hL
          C_pos := mul_pos (Real.exp_pos _) hC_π
          lam_pos := hlam
          diff_δS := hdiff
          fderiv_lip := hfderiv_lip
          lsi_Qn := hQn_eq ▸ hprox_lsi Qₙ hQn_mom2
          lsi_proximal := hprox_lsi }

/-- Non-vacuity witness on $\mathbb{R}^d$ ($d \ge 1$) for `HasPoCRegularity` with a genuinely
measure-dependent mean-field first variation $\delta S(\mu)(\theta) = \frac{1}{2}\sin(\theta_{i_0})
\int \sin(w_{i_0})\,\mathrm{d}\mu(w)$ (Appendix D.1–D.2). -/
theorem exists_poc_stdGaussian_witness {d : ℕ} (hd : 0 < d) :
    ∃ (π₀ Qₙ : Measure (EuclideanSpace ℝ (Fin d)))
      (δS : Measure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsProbabilityMeasure π₀ ∧ IsProbabilityMeasure Qₙ ∧
        Qₙ = gibbsPosterior π₀ (fun θ ↦ 1 * δS Qₙ θ) ∧
        HasPoCRegularity π₀ Qₙ δS 1 (Real.exp 1) 1 ∧
        ∃ (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))) (θ : EuclideanSpace ℝ (Fin d)),
          IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
            TauCeti.HasFiniteMoment 2 μ₁ ∧ TauCeti.HasFiniteMoment 2 μ₂ ∧
            δS μ₁ θ ≠ δS μ₂ θ := by
  let E := EuclideanSpace ℝ (Fin d); let i₀ : Fin d := ⟨0, hd⟩
  let L₀ : E →L[ℝ] ℝ := EuclideanSpace.proj i₀
  have hL₀_norm : ‖L₀‖ ≤ 1 := L₀.opNorm_le_bound zero_le_one fun v ↦ by
    rw [one_mul, show L₀ v = v i₀ from rfl]
    exact PiLp.norm_apply_le v i₀
  let m_sin : Measure E → ℝ := fun μ ↦ ∫ w : E, Real.sin (w i₀) ∂μ
  let δS : Measure E → E → ℝ := fun μ θ ↦ (1 / 2 : ℝ) * m_sin μ * Real.sin (θ i₀)
  let π₀ : Measure E := stdGaussian E
  let Qₙ : Measure E := stdGaussian E
  have hsin_cont : Continuous (fun w : E ↦ Real.sin (w i₀)) :=
    Real.continuous_sin.comp (lipschitzWith_one_coord i₀).continuous
  have hsin_int : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      Integrable (fun w : E ↦ Real.sin (w i₀)) μ := fun μ _ ↦
    Integrable.of_bound hsin_cont.aestronglyMeasurable 1
      (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (w i₀))
  have hm_abs : ∀ (μ : Measure E) [IsProbabilityMeasure μ], |m_sin μ| ≤ 1 := fun μ _ ↦ by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa [probReal_univ] using integral_mono_ae (hsin_int μ).norm (integrable_const (1 : ℝ))
      (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (w i₀))
  have hm_std : m_sin (stdGaussian E) = 0 := by
    have hmap : (stdGaussian E).map (LinearIsometryEquiv.neg ℝ (E := E)) = stdGaussian E :=
      stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := E))
    have hneg : m_sin (stdGaussian E) = -m_sin (stdGaussian E) := by
      dsimp [m_sin]
      conv_lhs => rw [← hmap, integral_map
        (LinearIsometryEquiv.neg ℝ (E := E)).continuous.measurable.aemeasurable
        hsin_cont.aestronglyMeasurable]
      have hneg_coord : ∀ x : E, ((-x : E) i₀) = -(x i₀) := fun _ ↦ rfl
      simp_rw [LinearIsometryEquiv.coe_neg, hneg_coord, Real.sin_neg, integral_neg]
    linarith
  have hQn_eq : Qₙ = gibbsPosterior π₀ (fun θ ↦ 1 * δS Qₙ θ) := by
    have hzero : (fun θ : E ↦ 1 * δS Qₙ θ) = fun _ ↦ 0 := by
      ext θ; simp [δS, Qₙ, hm_std]
    rw [hzero, gibbsPosterior_eq_tilted]
    ext s hs; rw [tilted_apply' _ _ hs]
    simp [Qₙ, π₀, probReal_univ]
  have hhas_fderiv : ∀ (μ : Measure E) (θ : E),
      HasFDerivAt (δS μ) (((1 / 2 : ℝ) * m_sin μ * Real.cos (θ i₀)) • L₀) θ := fun μ θ ↦ by
    have h1 := (L₀.hasFDerivAt (x := θ)).sin.const_smul ((1 / 2 : ℝ) * m_sin μ)
    refine h1.congr_fderiv ?_
    ext v
    have hLθ : L₀ θ = θ i₀ := rfl
    simp [L₀, hLθ, mul_assoc]
  have hdiff : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      TauCeti.HasFiniteMoment 2 μ → Differentiable ℝ (δS μ) :=
    fun μ _ _ θ ↦ (hhas_fderiv μ θ).differentiableAt
  have hfderiv_lip : ∀ (μ μ' : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'],
      TauCeti.HasFiniteMoment 2 μ → TauCeti.HasFiniteMoment 2 μ' → ∀ (θ θ' : E),
        ‖fderiv ℝ (δS μ) θ - fderiv ℝ (δS μ') θ'‖ ≤
          1 * (‖θ - θ'‖ + (TauCeti.wassersteinEDist 1 μ μ').toReal) := by
    intro μ μ' _ _ hμ hμ' θ θ'
    rw [(hhas_fderiv μ θ).fderiv, (hhas_fderiv μ' θ').fderiv, ← sub_smul, norm_smul,
      Real.norm_eq_abs]
    have hμ1 : TauCeti.HasFiniteMoment 1 μ := by
      rw [TauCeti.hasFiniteMoment_def] at hμ ⊢
      obtain ⟨x₀, hx₀⟩ := hμ
      exact ⟨x₀, hx₀.mono_exponent one_le_two⟩
    have hμ'1 : TauCeti.HasFiniteMoment 1 μ' := by
      rw [TauCeti.hasFiniteMoment_def] at hμ' ⊢
      obtain ⟨x₁, hx₁⟩ := hμ'
      exact ⟨x₁, hx₁.mono_exponent one_le_two⟩
    have hw_ne_top : TauCeti.wassersteinEDist 1 μ μ' ≠ ∞ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        continuous_edist.measurable hμ1).mp hμ'1
    let _ := TopologicalSpace.upgradeIsCompletelyMetrizable E
    obtain ⟨π_coup, hπ, hπ_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
      one_ne_zero ENNReal.one_ne_top μ μ' ⟨μ.prod μ', TauCeti.isCoupling_prod μ μ'⟩
    have hdist_int : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖) π_coup := by
      have hm_sub : MemLp (fun z : E × E ↦ z.1 - z.2) 1 π_coup := by
        rw [memLp_iff, eLpNorm_sub_eq_eLpNorm_edist, hπ_eq]
        exact hw_ne_top.lt_top
      exact (memLp_one_iff_integrable.mp hm_sub).norm
    have hw_eval : ∫ z : E × E, ‖z.1 - z.2‖ ∂π_coup =
        (TauCeti.wassersteinEDist 1 μ μ').toReal := by
      rw [← hπ_eq, eLpNorm_one_eq_lintegral_eNorm continuous_edist.measurable.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
          hdist_int.aestronglyMeasurable]
      congr 2; ext z; simp [edist_dist, dist_eq_norm]
    have hm_diff : |m_sin μ - m_sin μ'| ≤ (TauCeti.wassersteinEDist 1 μ μ').toReal := by
      have h1 : m_sin μ = ∫ z : E × E, Real.sin (z.1 i₀) ∂π_coup := by
        dsimp [m_sin]; rw [← hπ.fst_eq, Measure.fst,
          integral_map measurable_fst.aemeasurable hsin_cont.aestronglyMeasurable]
      have h2 : m_sin μ' = ∫ z : E × E, Real.sin (z.2 i₀) ∂π_coup := by
        dsimp [m_sin]; rw [← hπ.snd_eq, Measure.snd,
          integral_map measurable_snd.aemeasurable hsin_cont.aestronglyMeasurable]
      have h1_int : Integrable (fun z : E × E ↦ Real.sin (z.1 i₀)) π_coup :=
        (hπ.measurePreserving_fst.integrable_comp hsin_cont.aestronglyMeasurable).mpr (hsin_int μ)
      have h2_int : Integrable (fun z : E × E ↦ Real.sin (z.2 i₀)) π_coup :=
        (hπ.measurePreserving_snd.integrable_comp hsin_cont.aestronglyMeasurable).mpr
          (hsin_int μ')
      have hsub_int : Integrable (fun z : E × E ↦ Real.sin (z.1 i₀) - Real.sin (z.2 i₀)) π_coup :=
        h1_int.sub h2_int
      rw [h1, h2, ← integral_sub h1_int h2_int, ← Real.norm_eq_abs, ← hw_eval]
      exact (norm_integral_le_integral_norm _).trans (integral_mono hsub_int.norm hdist_int
        fun z ↦ by
          rw [Real.norm_eq_abs]
          exact (Real.abs_sin_sub_sin_le (z.1 i₀) (z.2 i₀)).trans
            ((by rw [PiLp.sub_apply, Real.norm_eq_abs] :
              |z.1 i₀ - z.2 i₀| = ‖(z.1 - z.2) i₀‖).trans_le
              (PiLp.norm_apply_le (z.1 - z.2) i₀)))
    have hcos_diff : |Real.cos (θ i₀) - Real.cos (θ' i₀)| ≤ ‖θ - θ'‖ :=
      (Real.abs_cos_sub_cos_le (θ i₀) (θ' i₀)).trans
        ((by rw [PiLp.sub_apply, Real.norm_eq_abs] : |θ i₀ - θ' i₀| = ‖(θ - θ') i₀‖).trans_le
          (PiLp.norm_apply_le (θ - θ') i₀))
    have hprod_diff : |(1 / 2 : ℝ) * m_sin μ * Real.cos (θ i₀) -
        (1 / 2 : ℝ) * m_sin μ' * Real.cos (θ' i₀)| ≤
        (1 / 2 : ℝ) * (‖θ - θ'‖ + (TauCeti.wassersteinEDist 1 μ μ').toReal) := by
      have halg : (1 / 2 : ℝ) * m_sin μ * Real.cos (θ i₀) -
          (1 / 2 : ℝ) * m_sin μ' * Real.cos (θ' i₀) =
          (1 / 2 : ℝ) * (m_sin μ * (Real.cos (θ i₀) - Real.cos (θ' i₀)) +
            (m_sin μ - m_sin μ') * Real.cos (θ' i₀)) := by ring
      rw [halg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 : |m_sin μ| * |Real.cos (θ i₀) - Real.cos (θ' i₀)| ≤ ‖θ - θ'‖ :=
        (mul_le_of_le_one_left (abs_nonneg _) (hm_abs μ)).trans hcos_diff
      have h2 : |m_sin μ - m_sin μ'| * |Real.cos (θ' i₀)| ≤
          (TauCeti.wassersteinEDist 1 μ μ').toReal :=
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one (θ' i₀))).trans hm_diff
      linarith
    have hle1 : |(1 / 2 : ℝ) * m_sin μ * Real.cos (θ i₀) -
        (1 / 2 : ℝ) * m_sin μ' * Real.cos (θ' i₀)| * ‖L₀‖ ≤
        (1 / 2 : ℝ) * (‖θ - θ'‖ + (TauCeti.wassersteinEDist 1 μ μ').toReal) :=
      (mul_le_of_le_one_right (abs_nonneg _) hL₀_norm).trans hprod_diff
    linarith [norm_nonneg (θ - θ'),
      ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1 μ μ')]
  have hosc : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      TauCeti.HasFiniteMoment 2 μ → ∀ θ : E, δS μ θ ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
    fun μ _ _ θ ↦ abs_le.mp <| by
      dsimp [δS]; rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1 := mul_le_mul (hm_abs μ) (Real.abs_sin_le_one (θ i₀)) (abs_nonneg _) zero_le_one
      linarith
  have hQn_lsi : Qₙ.LogSobolevInequality 1 := logSobolevInequality_stdGaussian E
  have hQn_mom2 : TauCeti.HasFiniteMoment 2 Qₙ := hasFiniteMoment_two_of_lsi hQn_lsi zero_le_one
  have hpoc := hasPoCRegularity_of_bounded_oscillation π₀ Qₙ δS zero_le_one zero_lt_one
    zero_lt_one hQn_lsi hQn_mom2 hdiff hfderiv_lip hosc hQn_eq
  rw [show Real.exp (1 * (1 / 2 - -(1 / 2 : ℝ))) * 1 = Real.exp 1 by ring_nf] at hpoc
  let e₀ : E := EuclideanSpace.single i₀ (Real.pi / 2)
  have he₀_coord : e₀ i₀ = Real.pi / 2 := by simp [e₀]
  have hμ_dep : δS (Measure.dirac 0) e₀ ≠ δS (Measure.dirac e₀) e₀ := by
    have hd0 : δS (Measure.dirac 0) e₀ = 0 := by
      simp [δS, m_sin, integral_dirac' _ _ hsin_cont.stronglyMeasurable]
    have hde : δS (Measure.dirac e₀) e₀ = 1 / 2 := by
      simp [δS, m_sin, integral_dirac' _ _ hsin_cont.stronglyMeasurable, he₀_coord,
        Real.sin_pi_div_two]
    rw [hd0, hde]; norm_num
  exact ⟨π₀, Qₙ, δS, inferInstance, inferInstance, hQn_eq, hpoc,
    Measure.dirac 0, Measure.dirac e₀, e₀, inferInstance, inferInstance,
    TauCeti.hasFiniteMoment_dirac 2 0, TauCeti.hasFiniteMoment_dirac 2 e₀, hμ_dep⟩

end PropagationOfChaosRoute

end Papers.arxiv_2610_01818
