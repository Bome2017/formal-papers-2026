module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Bell, Timothy Johnston, Antoine
   Luciano, Christian P Robert, "Bayesian Adversarial Privacy", arXiv:2603.04199 (v2),
   https://arxiv.org/abs/2603.04199. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04199.CoinToss

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Posterior

/-!
# Bayesian Adversarial Privacy: Direct-Revelation LP and Global Optimum for Coin Toss

This module formalizes Sections 4.3–4.4 of `arXiv:2603.04199v2`
(`sections/coin_toss_v6.tex:84-141`) under standard Lean axioms: the posterior-averaged inference
loss $\tilde{L}_B(x, i)$, the direct-revelation linear program over joint release-data tables
$\rho_{ij}^k$, the revelation principle across arbitrary measurable release spaces $\mathcal{H}$
and Markov mechanisms $q : \mathrm{Kernel}\ \mathrm{Bool}\ \mathcal{H}$, the explicit global LP
optimum $\rho^\star$ and mechanism $q^{(\rho^\star)}$, and the exact Table 1 comparison at the
calibrated multiplier $\lambda = 1/3$.

## Main declarations

- `Papers.arxiv_2603_04199.coinTildeLB`, `Papers.arxiv_2603_04199.coinTildeLB_false_false`,
  `Papers.arxiv_2603_04199.coinTildeLB_false_true`,
  `Papers.arxiv_2603_04199.coinTildeLB_true_false`,
  `Papers.arxiv_2603_04199.coinTildeLB_true_true`: posterior-averaged loss
  $\tilde{L}_B(x, i) = \int L_B(\theta, i)\,\pi(\mathrm{d}\theta \mid x)$ and exact values.
- `Papers.arxiv_2603_04199.IsFeasibleCoinLP`, `Papers.arxiv_2603_04199.coinLPBobRisk`,
  `Papers.arxiv_2603_04199.coinLPEveRisk`, `Papers.arxiv_2603_04199.coinLPObjective`,
  `Papers.arxiv_2603_04199.coinLPObjective_eq_sub`: direct-revelation LP constraints and linear
  risk functionals.
- `Papers.arxiv_2603_04199.coinDirectMechanism`,
  `Papers.arxiv_2603_04199.isArgminEstimator_coinDirectMechanism_bob`,
  `Papers.arxiv_2603_04199.isArgminEstimator_coinDirectMechanism_eve`,
  `Papers.arxiv_2603_04199.aliceBayesRiskReal_coinDirectMechanism`: canonical direct-revelation
  Markov kernel $q^{(\rho)}$ and exact Bayes-risk identity.
- `Papers.arxiv_2603_04199.coinInducedLPTable`,
  `Papers.arxiv_2603_04199.isFeasibleCoinLP_coinInducedLPTable`,
  `Papers.arxiv_2603_04199.aliceBayesRiskReal_eq_coinLPObjective_induced`,
  `Papers.arxiv_2603_04199.coinGeneralBobRule`, `Papers.arxiv_2603_04199.coinGeneralEveRule`,
  `Papers.arxiv_2603_04199.coin_revelation_principle`: revelation principle for arbitrary
  measurable release spaces $\mathcal{H}$ and Markov kernels $q$.
- `Papers.arxiv_2603_04199.coinOptLPTable`, `Papers.arxiv_2603_04199.coinOptMechanism`,
  `Papers.arxiv_2603_04199.coinLPMinRisk`,
  `Papers.arxiv_2603_04199.coinLPMinRisk_le_coinLPObjective`,
  `Papers.arxiv_2603_04199.coinLPMinRisk_le_aliceBayesRiskReal`,
  `Papers.arxiv_2603_04199.coinLPMinRisk_lt_coinRandMinRisk`: explicit LP optimum $\rho^\star$,
  duality lower bound, global optimality over all Markov mechanisms, and strict improvement over
  randomised response for all $\lambda > 1/10$.
- `Papers.arxiv_2603_04199.coin_table1_full`, `Papers.arxiv_2603_04199.coin_table1_null`,
  `Papers.arxiv_2603_04199.coin_table1_rand_opt`, `Papers.arxiv_2603_04199.coin_table1_lp_opt`,
  `Papers.arxiv_2603_04199.coin_table1_strict_dominance`: exact rational Table 1 comparison and
  strict ordering $3/40 < 3/26 < 1/4$ at $\lambda = 1/3$.

## Source correspondence

- `sections/coin_toss_v6.tex:84-98` (`\eqref{eq:RA_linear_rho}`): `coinTildeLB`,
  `IsFeasibleCoinLP`, `coinLPBobRisk`, `coinLPEveRisk`, `coinLPObjective`,
  `coinDirectMechanism`, `coinInducedLPTable`, `coin_revelation_principle`.
- `sections/coin_toss_v6.tex:100-114`: `coinOptLPTable`, `coinOptMechanism`, `coinLPMinRisk`,
  `coinLPMinRisk_le_coinLPObjective`, `coinLPMinRisk_le_aliceBayesRiskReal`,
  `aliceBayesRiskReal_coin_full_eq_coinLPMinRisk`,
  `aliceBayesRiskReal_coinOptMechanism_eq_coinLPMinRisk`, `coinLPMinRisk_lt_coinRandMinRisk`.
- `sections/coin_toss_v6.tex:116-141` (`Table 1`): `coin_table1_full`,
  `coin_table1_null`, `coin_table1_rand_opt`, `coin_table1_lp_opt`,
  `coin_table1_strict_dominance`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2603_04199

/-! ### Private Measure, Disintegration, and Optimality Helpers -/

section PrivateHelpers

private lemma ofReal_integral_bool (μ : Measure Bool) [IsProbabilityMeasure μ]
    {f : Bool → ℝ} (hf : ∀ θ, 0 ≤ f θ) :
    ∫⁻ θ, ENNReal.ofReal (f θ) ∂μ = ENNReal.ofReal (∫ θ, f θ ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ hf)).symm

private lemma bobBayesRiskReal_eq_of_isArgmin
    {H : Type*} [MeasurableSpace H]
    (L_B : Bool → Bool → ℝ) (p : Kernel Bool Bool) (q : Kernel Bool H)
    (π : Measure Bool) [IsProbabilityMeasure π] [IsMarkovKernel p] [IsMarkovKernel q]
    {δ_B : H → Bool} (hnn : ∀ θ d, 0 ≤ L_B θ d) {C : ℝ} (hbd : ∀ θ d, L_B θ d ≤ C)
    (hopt : IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p) π δ_B) :
    bobBayesRiskReal L_B p q π = bobIntegratedRisk L_B p q δ_B π := by
  rw [bobIntegratedRisk_eq_toReal_avgRisk L_B p q π hopt.measurable Measurable.of_discrete hnn hbd,
    hopt.isBayesEstimator Measurable.of_discrete.ennreal_ofReal, bobBayesRiskReal_def]

private lemma eveBayesRiskReal_eq_of_isArgmin
    {H : Type*} [MeasurableSpace H]
    (L_E : Bool → Bool → ℝ) (p : Kernel Bool Bool) (q : Kernel Bool H)
    (π : Measure Bool) [IsProbabilityMeasure π] [IsMarkovKernel p] [IsMarkovKernel q]
    {δ_E : H → Bool} (hnn : ∀ x d, 0 ≤ L_E x d) {C : ℝ} (hbd : ∀ x d, L_E x d ≤ C)
    (hopt : IsArgminEstimator (fun x d ↦ ENNReal.ofReal (L_E x d)) q (p ∘ₘ π) δ_E) :
    eveBayesRiskReal L_E p q π = eveIntegratedRisk L_E p q δ_E π := by
  rw [eveIntegratedRisk_eq_toReal_avgRisk L_E p q π hopt.measurable Measurable.of_discrete hnn hbd,
    hopt.isBayesEstimator Measurable.of_discrete.ennreal_ofReal, eveBayesRiskReal_def]

private lemma measurable_decide_lt_const (c : ℝ) : Measurable (fun p : ℝ ↦ decide (c < p)) := by
  classical
  intro s _
  have hs : s = (if false ∈ s then ({false} : Set Bool) else ∅) ∪
      (if true ∈ s then ({true} : Set Bool) else ∅) := by
    ext b; cases b <;> simp
  rw [hs, Set.preimage_union]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · have hf : (fun p : ℝ ↦ decide (c < p)) ⁻¹' {false} = Set.Iic c := by
        ext p; simp [not_lt]
      rw [hf]; exact measurableSet_Iic
    · simp
  · split_ifs
    · have ht : (fun p : ℝ ↦ decide (c < p)) ⁻¹' {true} = Set.Ioi c := by
        ext p; simp
      rw [ht]; exact measurableSet_Ioi
    · simp

private lemma isArgminEstimator_bob_of_ae_postRisk_le
    {H : Type*} [MeasurableSpace H]
    (L : Bool → Bool → ℝ) (p : Kernel Bool Bool) (q : Kernel Bool H)
    (π : Measure Bool) [IsProbabilityMeasure π] [IsMarkovKernel p] [IsMarkovKernel q]
    {f : H → Bool} (hf : Measurable f) (hL_nn : ∀ θ d, 0 ≤ L θ d)
    (hmin : ∀ d, ∀ᵐ η ∂(q ∘ₘ p ∘ₘ π),
      bobPostRisk L p q π η (f η) ≤ bobPostRisk L p q π η d) :
    IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (L θ d)) (q ∘ₖ p) π f := by
  refine ⟨hf, ?_⟩
  have h_all : ∀ᵐ η ∂((q ∘ₖ p) ∘ₘ π),
      ∀ d : Bool, bobPostRisk L p q π η (f η) ≤ bobPostRisk L p q π η d := by
    rw [Measure.comp_assoc.symm]
    exact ae_all_iff.mpr hmin
  filter_upwards [h_all] with η hη
  refine le_antisymm (le_iInf fun d ↦ ?_) (iInf_le _ (f η))
  have h := hη d
  rw [bobPostRisk_def] at h; dsimp only at h
  rw [paramPosterior_apply] at h
  rw [ofReal_integral_bool _ (fun θ ↦ hL_nn θ (f η)), ofReal_integral_bool _ (fun θ ↦ hL_nn θ d)]
  exact ENNReal.ofReal_le_ofReal h

private lemma isArgminEstimator_eve_of_ae_postRisk_le
    {H : Type*} [MeasurableSpace H]
    (L : Bool → Bool → ℝ) (p : Kernel Bool Bool) (q : Kernel Bool H)
    (π : Measure Bool) [IsProbabilityMeasure π] [IsMarkovKernel p] [IsMarkovKernel q]
    {f : H → Bool} (hf : Measurable f) (hL_nn : ∀ x d, 0 ≤ L x d)
    (hmin : ∀ d, ∀ᵐ η ∂(q ∘ₘ p ∘ₘ π),
      evePostRisk L p q π η (f η) ≤ evePostRisk L p q π η d) :
    IsArgminEstimator (fun x d ↦ ENNReal.ofReal (L x d)) q (p ∘ₘ π) f := by
  refine ⟨hf, ?_⟩
  have h_all : ∀ᵐ η ∂(q ∘ₘ p ∘ₘ π),
      ∀ d : Bool, evePostRisk L p q π η (f η) ≤ evePostRisk L p q π η d :=
    ae_all_iff.mpr hmin
  filter_upwards [h_all] with η hη
  refine le_antisymm (le_iInf fun d ↦ ?_) (iInf_le _ (f η))
  have h := hη d
  rw [evePostRisk_def] at h; dsimp only at h
  rw [dataPosterior_apply] at h
  rw [ofReal_integral_bool _ (fun x ↦ hL_nn x (f η)), ofReal_integral_bool _ (fun x ↦ hL_nn x d)]
  exact ENNReal.ofReal_le_ofReal h

private lemma ae_bobPostRisk_le_of_isArgmin
    {H : Type*} [MeasurableSpace H]
    (L : Bool → Bool → ℝ) (p : Kernel Bool Bool) (q : Kernel Bool H)
    (π : Measure Bool) [IsProbabilityMeasure π] [IsMarkovKernel p] [IsMarkovKernel q]
    {f : H → Bool} (hL_nn : ∀ θ d, 0 ≤ L θ d)
    (hopt : IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (L θ d)) (q ∘ₖ p) π f) (d : Bool) :
    ∀ᵐ η ∂(q ∘ₘ p ∘ₘ π), bobPostRisk L p q π η (f η) ≤ bobPostRisk L p q π η d := by
  have hprop : ∀ᵐ η ∂(q ∘ₘ p ∘ₘ π),
      ∫⁻ θ, ENNReal.ofReal (L θ (f η)) ∂(((q ∘ₖ p)†π) η) =
        ⨅ d', ∫⁻ θ, ENNReal.ofReal (L θ d') ∂(((q ∘ₖ p)†π) η) := by
    rw [Measure.comp_assoc]
    exact hopt.property
  filter_upwards [hprop] with η hη
  have hle : ∫⁻ θ, ENNReal.ofReal (L θ (f η)) ∂(((q ∘ₖ p)†π) η) ≤
      ∫⁻ θ, ENNReal.ofReal (L θ d) ∂(((q ∘ₖ p)†π) η) := by
    rw [hη]; exact iInf_le _ d
  rw [ofReal_integral_bool _ (fun θ ↦ hL_nn θ (f η)),
    ofReal_integral_bool _ (fun θ ↦ hL_nn θ d),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun θ ↦ hL_nn θ d)] at hle
  simpa [bobPostRisk_def, paramPosterior_apply] using hle

private lemma ae_evePostRisk_le_of_isArgmin
    {H : Type*} [MeasurableSpace H]
    (L : Bool → Bool → ℝ) (p : Kernel Bool Bool) (q : Kernel Bool H)
    (π : Measure Bool) [IsProbabilityMeasure π] [IsMarkovKernel p] [IsMarkovKernel q]
    {f : H → Bool} (hL_nn : ∀ x d, 0 ≤ L x d)
    (hopt : IsArgminEstimator (fun x d ↦ ENNReal.ofReal (L x d)) q (p ∘ₘ π) f) (d : Bool) :
    ∀ᵐ η ∂(q ∘ₘ p ∘ₘ π), evePostRisk L p q π η (f η) ≤ evePostRisk L p q π η d := by
  filter_upwards [hopt.property] with η hη
  have hle : ∫⁻ x, ENNReal.ofReal (L x (f η)) ∂((q†(p ∘ₘ π)) η) ≤
      ∫⁻ x, ENNReal.ofReal (L x d) ∂((q†(p ∘ₘ π)) η) := by
    rw [hη]; exact iInf_le _ d
  rw [ofReal_integral_bool _ (fun x ↦ hL_nn x (f η)),
    ofReal_integral_bool _ (fun x ↦ hL_nn x d),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x ↦ hL_nn x d)] at hle
  simpa [evePostRisk_def, dataPosterior_apply] using hle

private lemma measurable_posterior_real_singleton {H : Type*} [MeasurableSpace H]
    (κ : Kernel H Bool) (k : Bool) :
    Measurable (fun η : H ↦ (κ η).real {k}) :=
  ENNReal.measurable_toReal.comp (Kernel.measurable_coe κ (measurableSet_singleton k))

private lemma integrableOn_posterior_real_singleton {H : Type*} [MeasurableSpace H]
    (ν : Measure H) [IsFiniteMeasure ν] (κ : Kernel H Bool) [IsMarkovKernel κ]
    (S : Set H) (k : Bool) :
    IntegrableOn (fun η : H ↦ (κ η).real {k}) S ν := by
  refine Integrable.of_bound (measurable_posterior_real_singleton κ k).aestronglyMeasurable 1
    (ae_of_all _ fun η ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private lemma setIntegral_posterior_real_singleton {H : Type*} [MeasurableSpace H]
    (q : Kernel Bool H) [IsMarkovKernel q] (μ : Measure Bool) [IsProbabilityMeasure μ]
    {S : Set H} (hS : MeasurableSet S) (k : Bool) :
    ∫ η in S, ((q†μ) η).real {k} ∂(q ∘ₘ μ) = μ.real {k} * (q k).real S := by
  have hint : IntegrableOn (fun η : H ↦ ((q†μ) η).real {k}) S (q ∘ₘ μ) :=
    integrableOn_posterior_real_singleton (q ∘ₘ μ) (q†μ) S k
  have hof : ENNReal.ofReal (∫ η in S, ((q†μ) η).real {k} ∂(q ∘ₘ μ)) =
      ∫⁻ η in S, (q†μ) η {k} ∂(q ∘ₘ μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ measureReal_nonneg)]
    refine lintegral_congr fun η ↦ ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hdisint : ∫⁻ η in S, (q†μ) η {k} ∂(q ∘ₘ μ) = μ {k} * q k S := by
    calc ∫⁻ η in S, (q†μ) η {k} ∂(q ∘ₘ μ)
        = ((q ∘ₘ μ) ⊗ₘ q†μ) (S ×ˢ {k}) :=
          (Measure.compProd_apply_prod hS (measurableSet_singleton k)).symm
      _ = ((μ ⊗ₘ q).map Prod.swap) (S ×ˢ {k}) := by rw [compProd_posterior_eq_map_swap]
      _ = (μ ⊗ₘ q) ({k} ×ˢ S) := by
          rw [Measure.map_apply measurable_swap (hS.prod (measurableSet_singleton k)),
            Set.preimage_swap_prod]
      _ = ∫⁻ x in {k}, q x S ∂μ := Measure.compProd_apply_prod (measurableSet_singleton k) hS
      _ = μ {k} * q k S := by
          rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
            mul_comm]
  have hrhs : ENNReal.ofReal (μ.real {k} * (q k).real S) = μ {k} * q k S := by
    rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have heq : ENNReal.ofReal (∫ η in S, ((q†μ) η).real {k} ∂(q ∘ₘ μ)) =
      ENNReal.ofReal (μ.real {k} * (q k).real S) := by
    rw [hof, hdisint, hrhs]
  have hnn_lhs : 0 ≤ ∫ η in S, ((q†μ) η).real {k} ∂(q ∘ₘ μ) :=
    setIntegral_nonneg hS fun _ _ ↦ measureReal_nonneg
  have hnn_rhs : 0 ≤ μ.real {k} * (q k).real S := mul_nonneg measureReal_nonneg measureReal_nonneg
  exact (ENNReal.ofReal_eq_ofReal_iff hnn_lhs hnn_rhs).mp heq

private lemma sum_mul_induced_eq_setIntegral {H : Type*} [MeasurableSpace H]
    (q : Kernel Bool H) [IsMarkovKernel q] (μ : Measure Bool) [IsProbabilityMeasure μ]
    {S : Set H} (hS : MeasurableSet S) (g : Bool → ℝ) :
    ∑ k : Bool, g k * (μ.real {k} * (q k).real S) =
      ∫ η in S, (∫ k, g k ∂((q†μ) η)) ∂(q ∘ₘ μ) := by
  have hint : ∀ k : Bool, IntegrableOn (fun η : H ↦ ((q†μ) η).real {k} * g k) S (q ∘ₘ μ) :=
    fun k ↦ (integrableOn_posterior_real_singleton (q ∘ₘ μ) (q†μ) S k).mul_const (g k)
  have hinner : ∀ η : H, ∫ k, g k ∂((q†μ) η) =
      ((q†μ) η).real {true} * g true + ((q†μ) η).real {false} * g false := fun η ↦ by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [smul_eq_mul]
  simp_rw [hinner]
  rw [integral_add (hint true) (hint false), integral_mul_const, integral_mul_const,
    setIntegral_posterior_real_singleton q μ hS true,
    setIntegral_posterior_real_singleton q μ hS false, Fintype.sum_bool]
  ring

private lemma countable_ae_of_singleton_ne_zero {α : Type*} [Countable α] [MeasurableSpace α]
    {μ : Measure α} {P : α → Prop}
    (h : ∀ a, μ {a} ≠ 0 → P a) : ∀ᵐ a ∂μ, P a := by
  rw [ae_iff]
  have hsub : {a | ¬ P a} ⊆ ⋃ a ∈ ({a | ¬ P a} : Set α), {a} := by
    intro a ha; exact Set.mem_biUnion ha rfl
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_null_iff (Set.to_countable _)]
  intro a ha
  by_contra hne
  exact ha (h a hne)

private lemma ae_eval_of_singleton_ne_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {P : α → Prop}
    (hae : ∀ᵐ a ∂μ, P a) {a : α} (ha : μ {a} ≠ 0) : P a := by
  by_contra hnot
  exact ha (measure_mono_null (fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy; subst hy; exact hnot) hae)

private lemma setIntegral_singleton_real {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) (f : α → ℝ) (a : α) :
    ∫ x in ({a} : Set α), f x ∂μ = μ.real {a} * f a := by
  rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
    measureReal_def]

private lemma sum_partition_boolProd_setIntegral {H : Type*} [MeasurableSpace H]
    (ν : Measure H) {δ_B δ_E : H → Bool} (hB : Measurable δ_B) (hE : Measurable δ_E)
    {f : H → ℝ} (hf : Integrable f ν) :
    ∑ i : Bool, ∑ j : Bool,
        ∫ η in {η | (δ_B η, δ_E η) = (i, j)}, f η ∂ν = ∫ η, f η ∂ν := by
  let A : Bool × Bool → Set H := fun ij ↦ {η | (δ_B η, δ_E η) = ij}
  have hA_meas : ∀ ij, MeasurableSet (A ij) := fun ij ↦
    (hB.prodMk hE) (measurableSet_singleton ij)
  have hA_disj : ∀ ij₁ ij₂, ij₁ ≠ ij₂ → Disjoint (A ij₁) (A ij₂) := fun ij₁ ij₂ hne ↦
    Set.disjoint_left.mpr fun η h1 h2 ↦ hne (h1.symm.trans h2)
  have hunion : (A (false, false) ∪ A (false, true)) ∪ (A (true, false) ∪ A (true, true)) =
      Set.univ := by
    ext η; simp only [A, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    cases δ_B η <;> cases δ_E η <;> simp
  have hdisj_f : Disjoint (A (false, false)) (A (false, true)) := hA_disj _ _ (by decide)
  have hdisj_t : Disjoint (A (true, false)) (A (true, true)) := hA_disj _ _ (by decide)
  have hdisj_ft : Disjoint (A (false, false) ∪ A (false, true))
      (A (true, false) ∪ A (true, true)) := by
    refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩ <;> refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
    · exact hA_disj _ _ (by decide)
    · exact hA_disj _ _ (by decide)
    · exact hA_disj _ _ (by decide)
    · exact hA_disj _ _ (by decide)
  simp only [Fintype.sum_bool]
  change ((∫ η in A (true, true), f η ∂ν) + ∫ η in A (true, false), f η ∂ν) +
      ((∫ η in A (false, true), f η ∂ν) + ∫ η in A (false, false), f η ∂ν) = ∫ η, f η ∂ν
  have h1 : (∫ η in A (false, false), f η ∂ν) + ∫ η in A (false, true), f η ∂ν =
      ∫ η in A (false, false) ∪ A (false, true), f η ∂ν :=
    (setIntegral_union hdisj_f (hA_meas _) hf.integrableOn hf.integrableOn).symm
  have h2 : (∫ η in A (true, false), f η ∂ν) + ∫ η in A (true, true), f η ∂ν =
      ∫ η in A (true, false) ∪ A (true, true), f η ∂ν :=
    (setIntegral_union hdisj_t (hA_meas _) hf.integrableOn hf.integrableOn).symm
  have h3 : (∫ η in A (false, false) ∪ A (false, true), f η ∂ν) +
      ∫ η in A (true, false) ∪ A (true, true), f η ∂ν = ∫ η, f η ∂ν := by
    rw [← setIntegral_union hdisj_ft ((hA_meas _).union (hA_meas _))
      hf.integrableOn hf.integrableOn, hunion, setIntegral_univ]
  linarith

private lemma sum_partition_boolProd_measureReal {H : Type*} [MeasurableSpace H]
    (μ : Measure H) [IsProbabilityMeasure μ] {δ_B δ_E : H → Bool}
    (hB : Measurable δ_B) (hE : Measurable δ_E) :
    ∑ i : Bool, ∑ j : Bool, μ.real {η | (δ_B η, δ_E η) = (i, j)} = 1 := by
  have h := sum_partition_boolProd_setIntegral μ hB hE (integrable_const (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ,
    measure_univ, ENNReal.toReal_one] at h
  exact h

end PrivateHelpers

/-! ### Section 4.3: Posterior-Averaged Inference Loss $\tilde{L}_B$ -/

section PosteriorAveragedLoss

/-- Posterior-averaged inference loss (`sections/coin_toss_v6.tex:87`):
$\tilde{L}_B(x, i) = \int L_B(\theta, i)\,\pi(\mathrm{d}\theta \mid x)$. -/
def coinTildeLB (x i : Bool) : ℝ :=
  ∫ θ, coinBobLoss θ i ∂((coinLikelihood†coinPrior) x)

lemma coinTildeLB_def :
    coinTildeLB = fun x i ↦ ∫ θ, coinBobLoss θ i ∂((coinLikelihood†coinPrior) x) := by rfl

/-- Identification of $\tilde{L}_B(x, i)$ with Bob's full-release posterior expected loss. -/
theorem coinTildeLB_eq_bobPostRisk_full (x i : Bool) :
    coinTildeLB x i =
      bobPostRisk coinBobLoss coinLikelihood (fullRelease Bool) coinPrior x i := by
  rw [coinTildeLB_def, bobPostRisk_def]
  dsimp only
  simp only [paramPosterior_apply, fullRelease_def, Kernel.id_comp]

@[simp]
theorem coinTildeLB_false_false : coinTildeLB false false = 1 / 3 := by
  rw [coinTildeLB_eq_bobPostRisk_full, bobPostRisk_coin_full_false]; rfl

@[simp]
theorem coinTildeLB_false_true : coinTildeLB false true = 2 / 3 := by
  rw [coinTildeLB_eq_bobPostRisk_full, bobPostRisk_coin_full_false]; rfl

@[simp]
theorem coinTildeLB_true_false : coinTildeLB true false = 1 := by
  rw [coinTildeLB_eq_bobPostRisk_full, bobPostRisk_coin_full_true]; rfl

@[simp]
theorem coinTildeLB_true_true : coinTildeLB true true = 0 := by
  rw [coinTildeLB_eq_bobPostRisk_full, bobPostRisk_coin_full_true]; rfl

end PosteriorAveragedLoss

/-! ### Section 4.3: Direct-Revelation LP and Canonical Mechanism $q^{(\rho)}$ -/

section DirectRevelationLP

/-- Feasibility of a joint release-data table $\rho_{ij}^k = \mathbb{P}(\eta = (i, j), X = k)$
for the coin-toss direct-revelation linear program (`sections/coin_toss_v6.tex:87, 98`):
nonnegativity, marginal simplex constraints $\sum_{i,j} \rho_{ij}^k = \mathbb{P}(X = k)$ for
$X \in \{0, 1\}$, and linearized Bayes-optimality constraints for Bob and Eve. -/
def IsFeasibleCoinLP (ρ : Bool × Bool → Bool → ℝ) : Prop :=
  (∀ ij k, 0 ≤ ρ ij k) ∧
  (∑ i : Bool, ∑ j : Bool, ρ (i, j) false = 3 / 4) ∧
  (∑ i : Bool, ∑ j : Bool, ρ (i, j) true = 1 / 4) ∧
  (∀ i j i' : Bool,
    ∑ k : Bool, coinTildeLB k i * ρ (i, j) k ≤ ∑ k : Bool, coinTildeLB k i' * ρ (i, j) k) ∧
  (∀ i j j' : Bool,
    ∑ k : Bool, coinEveLoss k j * ρ (i, j) k ≤ ∑ k : Bool, coinEveLoss k j' * ρ (i, j) k)

lemma isFeasibleCoinLP_iff (ρ : Bool × Bool → Bool → ℝ) :
    IsFeasibleCoinLP ρ ↔
      (∀ ij k, 0 ≤ ρ ij k) ∧
      (∑ i : Bool, ∑ j : Bool, ρ (i, j) false = 3 / 4) ∧
      (∑ i : Bool, ∑ j : Bool, ρ (i, j) true = 1 / 4) ∧
      (∀ i j i' : Bool,
        ∑ k : Bool, coinTildeLB k i * ρ (i, j) k ≤ ∑ k : Bool, coinTildeLB k i' * ρ (i, j) k) ∧
      (∀ i j j' : Bool,
        ∑ k : Bool, coinEveLoss k j * ρ (i, j) k ≤ ∑ k : Bool, coinEveLoss k j' * ρ (i, j) k) := by
  rfl

/-- Bob's ex-ante LP risk $\sum_{k, i, j} \tilde{L}_B(k, i)\,\rho_{ij}^k$. -/
def coinLPBobRisk (ρ : Bool × Bool → Bool → ℝ) : ℝ :=
  ∑ k : Bool, ∑ i : Bool, ∑ j : Bool, coinTildeLB k i * ρ (i, j) k

lemma coinLPBobRisk_def (ρ : Bool × Bool → Bool → ℝ) :
    coinLPBobRisk ρ = ∑ k : Bool, ∑ i : Bool, ∑ j : Bool, coinTildeLB k i * ρ (i, j) k := by rfl

/-- Eve's ex-ante LP risk $\sum_{k, i, j} L_E(k, j)\,\rho_{ij}^k$. -/
def coinLPEveRisk (ρ : Bool × Bool → Bool → ℝ) : ℝ :=
  ∑ k : Bool, ∑ i : Bool, ∑ j : Bool, coinEveLoss k j * ρ (i, j) k

lemma coinLPEveRisk_def (ρ : Bool × Bool → Bool → ℝ) :
    coinLPEveRisk ρ = ∑ k : Bool, ∑ i : Bool, ∑ j : Bool, coinEveLoss k j * ρ (i, j) k := by rfl

/-- Alice's ex-ante LP objective (`sections/coin_toss_v6.tex:88-97`, `\eqref{eq:RA_linear_rho}`):
$\sum_{k, i, j} (\tilde{L}_B(k, i) - \lambda L_E(k, j))\,\rho_{ij}^k$. -/
def coinLPObjective (lam : ℝ) (ρ : Bool × Bool → Bool → ℝ) : ℝ :=
  ∑ k : Bool, ∑ i : Bool, ∑ j : Bool, (coinTildeLB k i - lam * coinEveLoss k j) * ρ (i, j) k

lemma coinLPObjective_def (lam : ℝ) (ρ : Bool × Bool → Bool → ℝ) :
    coinLPObjective lam ρ =
      ∑ k : Bool, ∑ i : Bool, ∑ j : Bool,
        (coinTildeLB k i - lam * coinEveLoss k j) * ρ (i, j) k := by rfl

/-- Decomposition of Alice's LP objective: $R_A^{\mathrm{LP}}(\lambda, \rho)
= R_B^{\mathrm{LP}}(\rho) - \lambda R_E^{\mathrm{LP}}(\rho)$. -/
theorem coinLPObjective_eq_sub (lam : ℝ) (ρ : Bool × Bool → Bool → ℝ) :
    coinLPObjective lam ρ = coinLPBobRisk ρ - lam * coinLPEveRisk ρ := by
  simp only [coinLPObjective_def, coinLPBobRisk_def, coinLPEveRisk_def, Fintype.sum_bool]
  ring

private def coinDirectMeasure (ρ : Bool × Bool → Bool → ℝ) (k : Bool) : Measure (Bool × Bool) :=
  let c : ℝ := if k then 4 else 4 / 3
  (ENNReal.ofReal (c * ρ (false, false) k) • Measure.dirac (false, false) +
    ENNReal.ofReal (c * ρ (false, true) k) • Measure.dirac (false, true)) +
  (ENNReal.ofReal (c * ρ (true, false) k) • Measure.dirac (true, false) +
    ENNReal.ofReal (c * ρ (true, true) k) • Measure.dirac (true, true))

private lemma coinDirectMeasure_apply_singleton (ρ : Bool × Bool → Bool → ℝ) (k : Bool)
    (ij : Bool × Bool) :
    coinDirectMeasure ρ k {ij} =
      ENNReal.ofReal ((if k then (4 : ℝ) else 4 / 3) * ρ ij k) := by
  rcases ij with ⟨i, j⟩
  cases i <;> cases j <;> simp [coinDirectMeasure]

private lemma isProbabilityMeasure_coinDirectMeasure {ρ : Bool × Bool → Bool → ℝ}
    (hρ : IsFeasibleCoinLP ρ) (k : Bool) :
    IsProbabilityMeasure (coinDirectMeasure ρ k) := by
  refine ⟨?_⟩
  have h00 : 0 ≤ ρ (false, false) k := hρ.1 (false, false) k
  have h01 : 0 ≤ ρ (false, true) k := hρ.1 (false, true) k
  have h10 : 0 ≤ ρ (true, false) k := hρ.1 (true, false) k
  have h11 : 0 ≤ ρ (true, true) k := hρ.1 (true, true) k
  have hc : (0 : ℝ) ≤ if k then 4 else 4 / 3 := by cases k <;> norm_num
  simp only [coinDirectMeasure, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (mul_nonneg hc h00) (mul_nonneg hc h01),
    ← ENNReal.ofReal_add (mul_nonneg hc h10) (mul_nonneg hc h11),
    ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
  cases k
  · have hsum := hρ.2.1
    simp only [Fintype.sum_bool] at hsum
    have heq : (if false = true then (4 : ℝ) else 4 / 3) * ρ (false, false) false +
        (if false = true then (4 : ℝ) else 4 / 3) * ρ (false, true) false +
        ((if false = true then (4 : ℝ) else 4 / 3) * ρ (true, false) false +
          (if false = true then (4 : ℝ) else 4 / 3) * ρ (true, true) false) = 1 := by
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    rw [heq, ENNReal.ofReal_one]
  · have hsum := hρ.2.2.1
    simp only [Fintype.sum_bool] at hsum
    have heq : (if true = true then (4 : ℝ) else 4 / 3) * ρ (false, false) true +
        (if true = true then (4 : ℝ) else 4 / 3) * ρ (false, true) true +
        ((if true = true then (4 : ℝ) else 4 / 3) * ρ (true, false) true +
          (if true = true then (4 : ℝ) else 4 / 3) * ρ (true, true) true) = 1 := by
      simp only [↓reduceIte]; linarith
    rw [heq, ENNReal.ofReal_one]

/-- Direct-revelation mechanism $q^{(\rho)}(\eta = (i, j) \mid X = k) =
\rho_{ij}^k / \mathbb{P}(X = k)$ associated to a feasible LP table $\rho$
(`sections/coin_toss_v6.tex:87-89`). -/
def coinDirectMechanism (ρ : Bool × Bool → Bool → ℝ) (_hρ : IsFeasibleCoinLP ρ) :
    Kernel Bool (Bool × Bool) :=
  Kernel.boolKernel (coinDirectMeasure ρ false) (coinDirectMeasure ρ true)

instance instIsMarkovKernelCoinDirectMechanism (ρ : Bool × Bool → Bool → ℝ)
    (hρ : IsFeasibleCoinLP ρ) :
    IsMarkovKernel (coinDirectMechanism ρ hρ) := by
  have : IsProbabilityMeasure (coinDirectMeasure ρ false) :=
    isProbabilityMeasure_coinDirectMeasure hρ false
  have : IsProbabilityMeasure (coinDirectMeasure ρ true) :=
    isProbabilityMeasure_coinDirectMeasure hρ true
  change IsMarkovKernel (Kernel.boolKernel (coinDirectMeasure ρ false) (coinDirectMeasure ρ true))
  infer_instance

lemma coinDirectMechanism_singleton_false {ρ : Bool × Bool → Bool → ℝ} (hρ : IsFeasibleCoinLP ρ)
    (ij : Bool × Bool) :
    coinDirectMechanism ρ hρ false {ij} = ENNReal.ofReal (4 / 3 * ρ ij false) := by
  simpa [coinDirectMechanism] using coinDirectMeasure_apply_singleton ρ false ij

lemma coinDirectMechanism_singleton_true {ρ : Bool × Bool → Bool → ℝ} (hρ : IsFeasibleCoinLP ρ)
    (ij : Bool × Bool) :
    coinDirectMechanism ρ hρ true {ij} = ENNReal.ofReal (4 * ρ ij true) := by
  simpa [coinDirectMechanism] using coinDirectMeasure_apply_singleton ρ true ij

lemma coinDirectMechanism_real_false {ρ : Bool × Bool → Bool → ℝ} (hρ : IsFeasibleCoinLP ρ)
    (ij : Bool × Bool) :
    (coinDirectMechanism ρ hρ false).real {ij} = 4 / 3 * ρ ij false := by
  rw [measureReal_def, coinDirectMechanism_singleton_false hρ ij,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (hρ.1 ij false))]

lemma coinDirectMechanism_real_true {ρ : Bool × Bool → Bool → ℝ} (hρ : IsFeasibleCoinLP ρ)
    (ij : Bool × Bool) :
    (coinDirectMechanism ρ hρ true).real {ij} = 4 * ρ ij true := by
  rw [measureReal_def, coinDirectMechanism_singleton_true hρ ij,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (hρ.1 ij true))]

/-- Induced joint table
$\rho_{ij}^k = \mathbb{P}(X = k)\,q(\{\eta : (\delta_B(\eta), \delta_E(\eta)) = (i, j)\} \mid
X = k)$ for any mechanism $q$ on an arbitrary measurable space $\mathcal{H}$ and deterministic
rules $(\delta_B, \delta_E)$ (`sections/coin_toss_v6.tex:87`). -/
def coinInducedLPTable {H : Type*} [MeasurableSpace H] (q : Kernel Bool H)
    (δ_B δ_E : H → Bool) (ij : Bool × Bool) (k : Bool) : ℝ :=
  (coinLikelihood ∘ₘ coinPrior).real {k} * (q k).real {η | (δ_B η, δ_E η) = ij}

lemma coinInducedLPTable_def {H : Type*} [MeasurableSpace H] (q : Kernel Bool H)
    (δ_B δ_E : H → Bool) :
    coinInducedLPTable q δ_B δ_E =
      fun ij k ↦ (coinLikelihood ∘ₘ coinPrior).real {k} *
        (q k).real {η | (δ_B η, δ_E η) = ij} := by rfl

@[simp]
lemma coinInducedLPTable_apply {H : Type*} [MeasurableSpace H] (q : Kernel Bool H)
    (δ_B δ_E : H → Bool) (ij : Bool × Bool) (k : Bool) :
    coinInducedLPTable q δ_B δ_E ij k =
      (coinLikelihood ∘ₘ coinPrior).real {k} * (q k).real {η | (δ_B η, δ_E η) = ij} := by rfl

/-- Applying the revelation map `(Prod.fst, Prod.snd)` to `coinDirectMechanism ρ hρ` recovers
the exact LP table `ρ`. -/
theorem coinInducedLPTable_coinDirectMechanism {ρ : Bool × Bool → Bool → ℝ}
    (hρ : IsFeasibleCoinLP ρ) :
    coinInducedLPTable (coinDirectMechanism ρ hρ) Prod.fst Prod.snd = ρ := by
  ext ij k
  have hset : {η : Bool × Bool | (η.1, η.2) = ij} = {ij} := by
    ext η; simp
  rw [coinInducedLPTable_apply, hset]
  cases k
  · rw [coinMarginal_real_false, coinDirectMechanism_real_false hρ ij]; ring
  · rw [coinMarginal_real_true, coinDirectMechanism_real_true hρ ij]; ring

/-- Under the direct-revelation mechanism $q^{(\rho)}$, the coordinate projection `Prod.snd` is
a Bayes-optimal estimator for Eve (`sections/coin_toss_v6.tex:87, 98`). -/
theorem isArgminEstimator_coinDirectMechanism_eve {ρ : Bool × Bool → Bool → ℝ}
    (hρ : IsFeasibleCoinLP ρ) :
    IsArgminEstimator (fun x d ↦ ENNReal.ofReal (coinEveLoss x d))
      (coinDirectMechanism ρ hρ) (coinLikelihood ∘ₘ coinPrior) Prod.snd := by
  refine isArgminEstimator_eve_of_ae_postRisk_le coinEveLoss coinLikelihood
    (coinDirectMechanism ρ hρ) coinPrior measurable_snd coinEveLoss_nonneg fun j' ↦ ?_
  refine countable_ae_of_singleton_ne_zero fun ⟨i, j⟩ hpos_enn ↦ ?_
  set q := coinDirectMechanism ρ hρ
  set ν := q ∘ₘ (coinLikelihood ∘ₘ coinPrior)
  have hpos : 0 < ν.real {(i, j)} := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hpos_enn (measure_ne_top _ _)
  have hsum : ∀ d : Bool, ∑ k : Bool, coinEveLoss k d * ρ (i, j) k =
      ν.real {(i, j)} * evePostRisk coinEveLoss coinLikelihood q coinPrior (i, j) d := fun d ↦ by
    have hmul : ∀ k : Bool, ρ (i, j) k =
        (coinLikelihood ∘ₘ coinPrior).real {k} * (q k).real {(i, j)} := fun k ↦ by
      cases k
      · rw [coinMarginal_real_false, coinDirectMechanism_real_false hρ (i, j)]; ring
      · rw [coinMarginal_real_true, coinDirectMechanism_real_true hρ (i, j)]; ring
    simp_rw [hmul]
    rw [sum_mul_induced_eq_setIntegral q (coinLikelihood ∘ₘ coinPrior)
      (measurableSet_singleton (i, j)) (fun k ↦ coinEveLoss k d),
      setIntegral_singleton_real ν _ (i, j), evePostRisk_def]
    simp only [dataPosterior_apply]
  have hic := hρ.2.2.2.2 i j j'
  rw [hsum j, hsum j'] at hic
  exact le_of_mul_le_mul_left hic hpos

/-- Under the direct-revelation mechanism $q^{(\rho)}$, the coordinate projection `Prod.fst` is
a Bayes-optimal estimator for Bob (`sections/coin_toss_v6.tex:87, 98`). -/
theorem isArgminEstimator_coinDirectMechanism_bob {ρ : Bool × Bool → Bool → ℝ}
    (hρ : IsFeasibleCoinLP ρ) :
    IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (coinBobLoss θ d))
      (coinDirectMechanism ρ hρ ∘ₖ coinLikelihood) coinPrior Prod.fst := by
  refine isArgminEstimator_bob_of_ae_postRisk_le coinBobLoss coinLikelihood
    (coinDirectMechanism ρ hρ) coinPrior measurable_fst coinBobLoss_nonneg fun i' ↦ ?_
  set q := coinDirectMechanism ρ hρ
  set ν := q ∘ₘ (coinLikelihood ∘ₘ coinPrior)
  have hdis_all : ∀ d : Bool, ∀ᵐ η ∂ν,
      bobPostRisk coinBobLoss coinLikelihood q coinPrior η d =
        ∫ x, coinTildeLB x d ∂(dataPosterior coinLikelihood q coinPrior η) := fun d ↦
    bobPostRisk_ae_eq_integral_dataPosterior coinBobLoss coinLikelihood q coinPrior d
      Integrable.of_finite
  refine countable_ae_of_singleton_ne_zero fun ⟨i, j⟩ hpos_enn ↦ ?_
  have hpos : 0 < ν.real {(i, j)} := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hpos_enn (measure_ne_top _ _)
  have hsum : ∀ d : Bool, ∑ k : Bool, coinTildeLB k d * ρ (i, j) k =
      ν.real {(i, j)} * bobPostRisk coinBobLoss coinLikelihood q coinPrior (i, j) d := fun d ↦ by
    have hmul : ∀ k : Bool, ρ (i, j) k =
        (coinLikelihood ∘ₘ coinPrior).real {k} * (q k).real {(i, j)} := fun k ↦ by
      cases k
      · rw [coinMarginal_real_false, coinDirectMechanism_real_false hρ (i, j)]; ring
      · rw [coinMarginal_real_true, coinDirectMechanism_real_true hρ (i, j)]; ring
    simp_rw [hmul]
    rw [sum_mul_induced_eq_setIntegral q (coinLikelihood ∘ₘ coinPrior)
      (measurableSet_singleton (i, j)) (fun k ↦ coinTildeLB k d),
      setIntegral_singleton_real ν _ (i, j)]
    congr 1
    have hpt := ae_eval_of_singleton_ne_zero (hdis_all d) hpos_enn
    rw [dataPosterior_apply] at hpt
    exact hpt.symm
  have hic := hρ.2.2.2.1 i j i'
  rw [hsum i, hsum i'] at hic
  exact le_of_mul_le_mul_left hic hpos

end DirectRevelationLP

/-! ### Section 4.3: Revelation Principle for Arbitrary Measurable Spaces -/

section RevelationPrinciple

private lemma integrable_bobPostRisk {H : Type*} [MeasurableSpace H]
    (q : Kernel Bool H) [IsMarkovKernel q] (d : Bool) :
    Integrable (fun η : H ↦ bobPostRisk coinBobLoss coinLikelihood q coinPrior η d)
      (q ∘ₘ coinLikelihood ∘ₘ coinPrior) := by
  have h_ae : (fun η : H ↦ ∫ x, coinTildeLB x d ∂(dataPosterior coinLikelihood q coinPrior η))
      =ᵐ[q ∘ₘ coinLikelihood ∘ₘ coinPrior]
      fun η : H ↦ bobPostRisk coinBobLoss coinLikelihood q coinPrior η d := by
    filter_upwards [bobPostRisk_ae_eq_integral_dataPosterior coinBobLoss coinLikelihood q coinPrior
      d Integrable.of_finite] with η hη
    simpa [coinTildeLB_def] using hη.symm
  have h_rhs : Integrable
      (fun η : H ↦ ∫ x, coinTildeLB x d ∂(dataPosterior coinLikelihood q coinPrior η))
      (q ∘ₘ coinLikelihood ∘ₘ coinPrior) := by
    have hsum : (fun η : H ↦ ∫ x, coinTildeLB x d ∂(dataPosterior coinLikelihood q coinPrior η)) =
        fun η ↦ (dataPosterior coinLikelihood q coinPrior η).real {true} * coinTildeLB true d +
          (dataPosterior coinLikelihood q coinPrior η).real {false} * coinTildeLB false d := by
      ext η; rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]; simp [smul_eq_mul]
    rw [hsum]
    have hterm : ∀ x : Bool, Integrable
        (fun η : H ↦ (dataPosterior coinLikelihood q coinPrior η).real {x} * coinTildeLB x d)
        (q ∘ₘ coinLikelihood ∘ₘ coinPrior) := fun x ↦ by
      have h1 := integrableOn_posterior_real_singleton (q ∘ₘ coinLikelihood ∘ₘ coinPrior)
        (dataPosterior coinLikelihood q coinPrior) Set.univ x
      rw [integrableOn_univ] at h1
      exact h1.mul_const _
    exact (hterm true).add (hterm false)
  exact h_rhs.congr h_ae

private lemma integrable_evePostRisk {H : Type*} [MeasurableSpace H]
    (q : Kernel Bool H) [IsMarkovKernel q] (d : Bool) :
    Integrable (fun η : H ↦ evePostRisk coinEveLoss coinLikelihood q coinPrior η d)
      (q ∘ₘ coinLikelihood ∘ₘ coinPrior) := by
  have hsum : (fun η : H ↦ evePostRisk coinEveLoss coinLikelihood q coinPrior η d) =
      fun η ↦ (dataPosterior coinLikelihood q coinPrior η).real {true} * coinEveLoss true d +
        (dataPosterior coinLikelihood q coinPrior η).real {false} * coinEveLoss false d := by
    ext η; rw [evePostRisk_def]; dsimp only
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]; simp [smul_eq_mul]
  rw [hsum]
  have hterm : ∀ x : Bool, Integrable
      (fun η : H ↦ (dataPosterior coinLikelihood q coinPrior η).real {x} * coinEveLoss x d)
      (q ∘ₘ coinLikelihood ∘ₘ coinPrior) := fun x ↦ by
    have h1 := integrableOn_posterior_real_singleton (q ∘ₘ coinLikelihood ∘ₘ coinPrior)
      (dataPosterior coinLikelihood q coinPrior) Set.univ x
    rw [integrableOn_univ] at h1
    exact h1.mul_const _
  exact (hterm true).add (hterm false)

/-- Any Markov mechanism $q : \mathrm{Kernel}\ \mathrm{Bool}\ \mathcal{H}$ on an arbitrary
measurable space $\mathcal{H}$ equipped with measurable Bayes-optimal rules $(\delta_B, \delta_E)$
induces a feasible LP table `coinInducedLPTable q δ_B δ_E` (`sections/coin_toss_v6.tex:87, 98`).
-/
theorem isFeasibleCoinLP_coinInducedLPTable {H : Type*} [MeasurableSpace H]
    (q : Kernel Bool H) [IsMarkovKernel q] {δ_B δ_E : H → Bool}
    (hδ_B : IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (coinBobLoss θ d))
      (q ∘ₖ coinLikelihood) coinPrior δ_B)
    (hδ_E : IsArgminEstimator (fun x d ↦ ENNReal.ofReal (coinEveLoss x d))
      q (coinLikelihood ∘ₘ coinPrior) δ_E) :
    IsFeasibleCoinLP (coinInducedLPTable q δ_B δ_E) := by
  have hA_meas : ∀ i j : Bool, MeasurableSet {η : H | (δ_B η, δ_E η) = (i, j)} := fun i j ↦
    (hδ_B.measurable.prodMk hδ_E.measurable) (measurableSet_singleton (i, j))
  refine ⟨fun ij k ↦ mul_nonneg measureReal_nonneg measureReal_nonneg, ?_, ?_, ?_, ?_⟩
  · simp only [coinInducedLPTable_apply, coinMarginal_real_false, ← Finset.mul_sum]
    rw [sum_partition_boolProd_measureReal (q false) hδ_B.measurable hδ_E.measurable, mul_one]
  · simp only [coinInducedLPTable_apply, coinMarginal_real_true, ← Finset.mul_sum]
    rw [sum_partition_boolProd_measureReal (q true) hδ_B.measurable hδ_E.measurable, mul_one]
  · intro i j i'
    set A : Set H := {η | (δ_B η, δ_E η) = (i, j)}
    have hS : MeasurableSet A := hA_meas i j
    have heq : ∀ d : Bool,
        ∑ k : Bool, coinTildeLB k d * coinInducedLPTable q δ_B δ_E (i, j) k =
          ∫ η in A, bobPostRisk coinBobLoss coinLikelihood q coinPrior η d
            ∂(q ∘ₘ coinLikelihood ∘ₘ coinPrior) := fun d ↦ by
      simp_rw [coinInducedLPTable_apply]
      rw [sum_mul_induced_eq_setIntegral q (coinLikelihood ∘ₘ coinPrior) hS
        (fun k ↦ coinTildeLB k d)]
      refine setIntegral_congr_ae hS ?_
      filter_upwards [bobPostRisk_ae_eq_integral_dataPosterior coinBobLoss coinLikelihood q
        coinPrior d Integrable.of_finite] with η hη _
      simpa [coinTildeLB_def, dataPosterior_apply] using hη.symm
    rw [heq i, heq i']
    refine setIntegral_mono_ae_restrict (integrable_bobPostRisk q i).integrableOn
      (integrable_bobPostRisk q i').integrableOn ?_
    have hopt := ae_bobPostRisk_le_of_isArgmin coinBobLoss coinLikelihood q coinPrior
      coinBobLoss_nonneg hδ_B i'
    filter_upwards [ae_restrict_of_ae hopt, ae_restrict_mem hS] with η hη hmem
    have hBi : δ_B η = i := congrArg Prod.fst hmem
    rwa [hBi] at hη
  · intro i j j'
    set A : Set H := {η | (δ_B η, δ_E η) = (i, j)}
    have hS : MeasurableSet A := hA_meas i j
    have heq : ∀ d : Bool,
        ∑ k : Bool, coinEveLoss k d * coinInducedLPTable q δ_B δ_E (i, j) k =
          ∫ η in A, evePostRisk coinEveLoss coinLikelihood q coinPrior η d
            ∂(q ∘ₘ coinLikelihood ∘ₘ coinPrior) := fun d ↦ by
      simp_rw [coinInducedLPTable_apply]
      rw [sum_mul_induced_eq_setIntegral q (coinLikelihood ∘ₘ coinPrior) hS
        (fun k ↦ coinEveLoss k d)]
      refine setIntegral_congr_fun hS fun η _ ↦ ?_
      rw [evePostRisk_def]; simp only [dataPosterior_apply]
    rw [heq j, heq j']
    refine setIntegral_mono_ae_restrict (integrable_evePostRisk q j).integrableOn
      (integrable_evePostRisk q j').integrableOn ?_
    have hopt := ae_evePostRisk_le_of_isArgmin coinEveLoss coinLikelihood q coinPrior
      coinEveLoss_nonneg hδ_E j'
    filter_upwards [ae_restrict_of_ae hopt, ae_restrict_mem hS] with η hη hmem
    have hEj : δ_E η = j := congrArg Prod.snd hmem
    rwa [hEj] at hη

/-- Bob's exact Bayes risk under any Markov mechanism $q$ equals the LP Bob risk of the induced
table `coinInducedLPTable q δ_B δ_E`. -/
theorem bobBayesRiskReal_eq_coinLPBobRisk_induced {H : Type*} [MeasurableSpace H]
    (q : Kernel Bool H) [IsMarkovKernel q] {δ_B δ_E : H → Bool}
    (hδ_B : IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (coinBobLoss θ d))
      (q ∘ₖ coinLikelihood) coinPrior δ_B)
    (hδ_E : Measurable δ_E) :
    bobBayesRiskReal coinBobLoss coinLikelihood q coinPrior =
      coinLPBobRisk (coinInducedLPTable q δ_B δ_E) := by
  have hJoint : Integrable (fun z : Bool × H ↦ coinBobLoss z.1 (δ_B z.2))
      (coinPrior ⊗ₘ (q ∘ₖ coinLikelihood)) := by
    have hmeas : Measurable (fun z : Bool × H ↦ coinBobLoss z.1 (δ_B z.2)) :=
      (Measurable.of_discrete (f := uncurry coinBobLoss)).comp
        (measurable_fst.prodMk (hδ_B.measurable.comp measurable_snd))
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (coinBobLoss_nonneg _ _)]
    exact coinBobLoss_le_one _ _
  have hpost_int : Integrable (fun η : H ↦ bobPostRisk coinBobLoss coinLikelihood q coinPrior η
      (δ_B η)) (q ∘ₘ coinLikelihood ∘ₘ coinPrior) := by
    have hmeas : Measurable (fun η : H ↦ bobPostRisk coinBobLoss coinLikelihood q coinPrior η
        (δ_B η)) := by
      have h1 : ∀ d : Bool, Measurable (fun η : H ↦
          bobPostRisk coinBobLoss coinLikelihood q coinPrior η d) := fun d ↦ by
        have hsum : (fun η : H ↦ bobPostRisk coinBobLoss coinLikelihood q coinPrior η d) =
            fun η ↦ (paramPosterior coinLikelihood q coinPrior η).real {true} *
                coinBobLoss true d +
              (paramPosterior coinLikelihood q coinPrior η).real {false} *
                coinBobLoss false d := by
          ext η; rw [bobPostRisk_def]; dsimp only
          rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]; simp [smul_eq_mul]
        rw [hsum]
        have hmt := measurable_posterior_real_singleton
          (paramPosterior coinLikelihood q coinPrior) true
        have hmf := measurable_posterior_real_singleton
          (paramPosterior coinLikelihood q coinPrior) false
        exact (hmt.mul_const _).add (hmf.mul_const _)
      have hsplit : (fun η : H ↦ bobPostRisk coinBobLoss coinLikelihood q coinPrior η (δ_B η)) =
          fun η ↦ if δ_B η then bobPostRisk coinBobLoss coinLikelihood q coinPrior η true
            else bobPostRisk coinBobLoss coinLikelihood q coinPrior η false := by
        ext η; cases δ_B η <;> rfl
      rw [hsplit]
      exact Measurable.ite (hδ_B.measurable (measurableSet_singleton true)) (h1 true) (h1 false)
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun η ↦ ?_)
    rw [bobPostRisk_def]; dsimp only
    rw [Real.norm_of_nonneg (integral_nonneg fun θ ↦ coinBobLoss_nonneg θ _)]
    calc ∫ θ, coinBobLoss θ (δ_B η) ∂(paramPosterior coinLikelihood q coinPrior η)
        ≤ ∫ _ : Bool, (1 : ℝ) ∂(paramPosterior coinLikelihood q coinPrior η) :=
          integral_mono Integrable.of_finite (integrable_const 1) fun θ ↦ coinBobLoss_le_one θ _
      _ = 1 := by
          rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
            mul_one]
  rw [bobBayesRiskReal_eq_of_isArgmin coinBobLoss coinLikelihood q coinPrior coinBobLoss_nonneg
      coinBobLoss_le_one hδ_B,
    bobIntegratedRisk_eq_postRisk coinBobLoss coinLikelihood q coinPrior δ_B hJoint,
    ← sum_partition_boolProd_setIntegral (q ∘ₘ coinLikelihood ∘ₘ coinPrior)
      hδ_B.measurable hδ_E hpost_int,
    coinLPBobRisk_def]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set A : Set H := {η | (δ_B η, δ_E η) = (i, j)}
  have hS : MeasurableSet A := (hδ_B.measurable.prodMk hδ_E) (measurableSet_singleton (i, j))
  have hcongr : ∫ η in A, bobPostRisk coinBobLoss coinLikelihood q coinPrior η (δ_B η)
      ∂(q ∘ₘ coinLikelihood ∘ₘ coinPrior) =
      ∫ η in A, bobPostRisk coinBobLoss coinLikelihood q coinPrior η i
        ∂(q ∘ₘ coinLikelihood ∘ₘ coinPrior) := by
    refine setIntegral_congr_fun hS fun η hη ↦ ?_
    have hBi : δ_B η = i := congrArg Prod.fst hη
    rw [hBi]
  rw [hcongr]
  have hdis : ∫ η in A, bobPostRisk coinBobLoss coinLikelihood q coinPrior η i
      ∂(q ∘ₘ coinLikelihood ∘ₘ coinPrior) =
      ∫ η in A, (∫ k, coinTildeLB k i ∂((q†(coinLikelihood ∘ₘ coinPrior)) η))
        ∂(q ∘ₘ coinLikelihood ∘ₘ coinPrior) := by
    refine setIntegral_congr_ae hS ?_
    filter_upwards [bobPostRisk_ae_eq_integral_dataPosterior coinBobLoss coinLikelihood q coinPrior
      i Integrable.of_finite] with η hη _
    simpa [coinTildeLB_def, dataPosterior_apply] using hη
  rw [hdis, ← sum_mul_induced_eq_setIntegral q (coinLikelihood ∘ₘ coinPrior) hS
    (fun k ↦ coinTildeLB k i)]
  rfl

/-- Eve's exact Bayes risk under any Markov mechanism $q$ equals the LP Eve risk of the induced
table `coinInducedLPTable q δ_B δ_E`. -/
theorem eveBayesRiskReal_eq_coinLPEveRisk_induced {H : Type*} [MeasurableSpace H]
    (q : Kernel Bool H) [IsMarkovKernel q] {δ_B δ_E : H → Bool}
    (hδ_B : Measurable δ_B)
    (hδ_E : IsArgminEstimator (fun x d ↦ ENNReal.ofReal (coinEveLoss x d))
      q (coinLikelihood ∘ₘ coinPrior) δ_E) :
    eveBayesRiskReal coinEveLoss coinLikelihood q coinPrior =
      coinLPEveRisk (coinInducedLPTable q δ_B δ_E) := by
  have hJoint : Integrable (fun z : Bool × H ↦ coinEveLoss z.1 (δ_E z.2))
      ((coinLikelihood ∘ₘ coinPrior) ⊗ₘ q) := by
    have hmeas : Measurable (fun z : Bool × H ↦ coinEveLoss z.1 (δ_E z.2)) :=
      (Measurable.of_discrete (f := uncurry coinEveLoss)).comp
        (measurable_fst.prodMk (hδ_E.measurable.comp measurable_snd))
    refine Integrable.of_bound hmeas.aestronglyMeasurable 10 (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (coinEveLoss_nonneg _ _)]
    exact coinEveLoss_le_ten _ _
  have hpost_int : Integrable (fun η : H ↦ evePostRisk coinEveLoss coinLikelihood q coinPrior η
      (δ_E η)) (q ∘ₘ coinLikelihood ∘ₘ coinPrior) := by
    have hmeas : Measurable (fun η : H ↦ evePostRisk coinEveLoss coinLikelihood q coinPrior η
        (δ_E η)) := by
      have h1 : ∀ d : Bool, Measurable (fun η : H ↦
          evePostRisk coinEveLoss coinLikelihood q coinPrior η d) := fun d ↦ by
        have hsum : (fun η : H ↦ evePostRisk coinEveLoss coinLikelihood q coinPrior η d) =
            fun η ↦ (dataPosterior coinLikelihood q coinPrior η).real {true} *
                coinEveLoss true d +
              (dataPosterior coinLikelihood q coinPrior η).real {false} *
                coinEveLoss false d := by
          ext η; rw [evePostRisk_def]; dsimp only
          rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]; simp [smul_eq_mul]
        rw [hsum]
        exact ((measurable_posterior_real_singleton (dataPosterior coinLikelihood q coinPrior) true)
            |>.mul_const _).add
          ((measurable_posterior_real_singleton (dataPosterior coinLikelihood q coinPrior) false)
            |>.mul_const _)
      have hsplit : (fun η : H ↦ evePostRisk coinEveLoss coinLikelihood q coinPrior η (δ_E η)) =
          fun η ↦ if δ_E η then evePostRisk coinEveLoss coinLikelihood q coinPrior η true
            else evePostRisk coinEveLoss coinLikelihood q coinPrior η false := by
        ext η; cases δ_E η <;> rfl
      rw [hsplit]
      exact Measurable.ite (hδ_E.measurable (measurableSet_singleton true)) (h1 true) (h1 false)
    refine Integrable.of_bound hmeas.aestronglyMeasurable 10 (ae_of_all _ fun η ↦ ?_)
    rw [evePostRisk_def]; dsimp only
    rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ coinEveLoss_nonneg x _)]
    calc ∫ x, coinEveLoss x (δ_E η) ∂(dataPosterior coinLikelihood q coinPrior η)
        ≤ ∫ _ : Bool, (10 : ℝ) ∂(dataPosterior coinLikelihood q coinPrior η) :=
          integral_mono Integrable.of_finite (integrable_const 10) fun x ↦ coinEveLoss_le_ten x _
      _ = 10 := by
          rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
            one_mul]
  rw [eveBayesRiskReal_eq_of_isArgmin coinEveLoss coinLikelihood q coinPrior coinEveLoss_nonneg
      coinEveLoss_le_ten hδ_E,
    eveIntegratedRisk_eq_postRisk coinEveLoss coinLikelihood q coinPrior δ_E hJoint,
    ← sum_partition_boolProd_setIntegral (q ∘ₘ coinLikelihood ∘ₘ coinPrior)
      hδ_B hδ_E.measurable hpost_int,
    coinLPEveRisk_def]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set A : Set H := {η | (δ_B η, δ_E η) = (i, j)}
  have hS : MeasurableSet A := (hδ_B.prodMk hδ_E.measurable) (measurableSet_singleton (i, j))
  have hcongr : ∫ η in A, evePostRisk coinEveLoss coinLikelihood q coinPrior η (δ_E η)
      ∂(q ∘ₘ coinLikelihood ∘ₘ coinPrior) =
      ∫ η in A, (∫ k, coinEveLoss k j ∂((q†(coinLikelihood ∘ₘ coinPrior)) η))
        ∂(q ∘ₘ coinLikelihood ∘ₘ coinPrior) := by
    refine setIntegral_congr_fun hS fun η hη ↦ ?_
    have hEj : δ_E η = j := congrArg Prod.snd hη
    rw [hEj, evePostRisk_def]; simp only [dataPosterior_apply]
  rw [hcongr, ← sum_mul_induced_eq_setIntegral q (coinLikelihood ∘ₘ coinPrior) hS
    (fun k ↦ coinEveLoss k j)]
  rfl

/-- Alice's exact ex-ante Bayes risk under any Markov mechanism $q$ equals the LP objective of the
induced table `coinInducedLPTable q δ_B δ_E`
(`sections/coin_toss_v6.tex:88-97`, `\eqref{eq:RA_linear_rho}`). -/
theorem aliceBayesRiskReal_eq_coinLPObjective_induced {H : Type*} [MeasurableSpace H]
    (q : Kernel Bool H) [IsMarkovKernel q] {δ_B δ_E : H → Bool}
    (hδ_B : IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (coinBobLoss θ d))
      (q ∘ₖ coinLikelihood) coinPrior δ_B)
    (hδ_E : IsArgminEstimator (fun x d ↦ ENNReal.ofReal (coinEveLoss x d))
      q (coinLikelihood ∘ₘ coinPrior) δ_E)
    (lam : ℝ) :
    aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood q lam coinPrior =
      coinLPObjective lam (coinInducedLPTable q δ_B δ_E) := by
  rw [aliceBayesRiskReal_def, coinLPObjective_eq_sub,
    bobBayesRiskReal_eq_coinLPBobRisk_induced q hδ_B hδ_E.measurable,
    eveBayesRiskReal_eq_coinLPEveRisk_induced q hδ_B.measurable hδ_E]

/-- Bob's Bayes risk under the direct-revelation mechanism $q^{(\rho)}$ equals `coinLPBobRisk ρ`.
-/
theorem bobBayesRiskReal_coinDirectMechanism {ρ : Bool × Bool → Bool → ℝ}
    (hρ : IsFeasibleCoinLP ρ) :
    bobBayesRiskReal coinBobLoss coinLikelihood (coinDirectMechanism ρ hρ) coinPrior =
      coinLPBobRisk ρ := by
  rw [bobBayesRiskReal_eq_coinLPBobRisk_induced (coinDirectMechanism ρ hρ)
      (isArgminEstimator_coinDirectMechanism_bob hρ) measurable_snd,
    coinInducedLPTable_coinDirectMechanism hρ]

/-- Eve's Bayes risk under the direct-revelation mechanism $q^{(\rho)}$ equals `coinLPEveRisk ρ`.
-/
theorem eveBayesRiskReal_coinDirectMechanism {ρ : Bool × Bool → Bool → ℝ}
    (hρ : IsFeasibleCoinLP ρ) :
    eveBayesRiskReal coinEveLoss coinLikelihood (coinDirectMechanism ρ hρ) coinPrior =
      coinLPEveRisk ρ := by
  rw [eveBayesRiskReal_eq_coinLPEveRisk_induced (coinDirectMechanism ρ hρ)
      measurable_fst (isArgminEstimator_coinDirectMechanism_eve hρ),
    coinInducedLPTable_coinDirectMechanism hρ]

/-- Alice's Bayes risk under the direct-revelation mechanism $q^{(\rho)}$ equals
`coinLPObjective lam ρ` (`sections/coin_toss_v6.tex:88-97`, `\eqref{eq:RA_linear_rho}`). -/
theorem aliceBayesRiskReal_coinDirectMechanism {ρ : Bool × Bool → Bool → ℝ}
    (hρ : IsFeasibleCoinLP ρ) (lam : ℝ) :
    aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood
        (coinDirectMechanism ρ hρ) lam coinPrior =
      coinLPObjective lam ρ := by
  rw [aliceBayesRiskReal_def, coinLPObjective_eq_sub,
    bobBayesRiskReal_coinDirectMechanism hρ, eveBayesRiskReal_coinDirectMechanism hρ]

/-- Explicit measurable Bayes-optimal decision rule for Bob on any measurable release space
$\mathcal{H}$ and any Markov kernel $q$: the posterior majority rule
$\mathbbm{1}\{\mathbb{P}(\theta = 1/2 \mid \eta, q) > 1/2\}$. -/
def coinGeneralBobRule {H : Type*} [MeasurableSpace H] (q : Kernel Bool H) [IsMarkovKernel q]
    (η : H) : Bool :=
  binaryMajorityRule ((paramPosterior coinLikelihood q coinPrior η).real {true})

lemma coinGeneralBobRule_def {H : Type*} [MeasurableSpace H] (q : Kernel Bool H)
    [IsMarkovKernel q] :
    coinGeneralBobRule q =
      fun η ↦ binaryMajorityRule ((paramPosterior coinLikelihood q coinPrior η).real {true}) := by
  rfl

@[simp]
lemma coinGeneralBobRule_apply {H : Type*} [MeasurableSpace H] (q : Kernel Bool H)
    [IsMarkovKernel q] (η : H) :
    coinGeneralBobRule q η =
      binaryMajorityRule ((paramPosterior coinLikelihood q coinPrior η).real {true}) := by rfl

lemma measurable_coinGeneralBobRule {H : Type*} [MeasurableSpace H]
    (q : Kernel Bool H) [IsMarkovKernel q] :
    Measurable (coinGeneralBobRule q) := by
  rw [coinGeneralBobRule_def]
  simp_rw [binaryMajorityRule_def]
  exact (measurable_decide_lt_const (1 / 2)).comp
    (measurable_posterior_real_singleton (paramPosterior coinLikelihood q coinPrior) true)

/-- `coinGeneralBobRule q` is a Bayes argmin estimator for Bob for every measurable space
$\mathcal{H}$ and every Markov kernel $q : \mathrm{Kernel}\ \mathrm{Bool}\ \mathcal{H}$. -/
theorem isArgminEstimator_coinGeneralBobRule {H : Type*} [MeasurableSpace H]
    (q : Kernel Bool H) [IsMarkovKernel q] :
    IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (coinBobLoss θ d))
      (q ∘ₖ coinLikelihood) coinPrior (coinGeneralBobRule q) := by
  refine isArgminEstimator_bob_of_ae_postRisk_le coinBobLoss coinLikelihood q coinPrior
    (measurable_coinGeneralBobRule q) coinBobLoss_nonneg fun d ↦ ae_of_all _ fun η ↦ ?_
  rw [bobPostRisk_def]; dsimp only
  rw [coinGeneralBobRule_apply, coinBobLoss_def, integral_binaryZeroOneLoss_majority]
  exact binaryBayesRiskFun_le_integral_binaryZeroOneLoss _ d

/-- Explicit measurable Bayes-optimal decision rule for Eve on any measurable release space
$\mathcal{H}$ and any Markov kernel $q$: $\mathbbm{1}\{\mathbb{P}(X = 1 \mid \eta, q) > 1/11\}$. -/
def coinGeneralEveRule {H : Type*} [MeasurableSpace H] (q : Kernel Bool H) [IsMarkovKernel q]
    (η : H) : Bool :=
  decide (1 / 11 < (dataPosterior coinLikelihood q coinPrior η).real {true})

lemma coinGeneralEveRule_def {H : Type*} [MeasurableSpace H] (q : Kernel Bool H)
    [IsMarkovKernel q] :
    coinGeneralEveRule q =
      fun η ↦ decide (1 / 11 < (dataPosterior coinLikelihood q coinPrior η).real {true}) := by rfl

@[simp]
lemma coinGeneralEveRule_apply {H : Type*} [MeasurableSpace H] (q : Kernel Bool H)
    [IsMarkovKernel q] (η : H) :
    coinGeneralEveRule q η =
      decide (1 / 11 < (dataPosterior coinLikelihood q coinPrior η).real {true}) := by rfl

lemma measurable_coinGeneralEveRule {H : Type*} [MeasurableSpace H]
    (q : Kernel Bool H) [IsMarkovKernel q] :
    Measurable (coinGeneralEveRule q) :=
  (measurable_decide_lt_const (1 / 11)).comp
    (measurable_posterior_real_singleton (dataPosterior coinLikelihood q coinPrior) true)

private lemma integral_coinEveLoss_eq (μ : Measure Bool) [IsProbabilityMeasure μ] (d : Bool) :
    ∫ x, coinEveLoss x d ∂μ =
      if d then 1 - μ.real {true} else 10 * μ.real {true} := by
  rw [integral_fintype Integrable.of_finite]
  have htot : μ.real {false} + μ.real {true} = 1 := by
    have hdisj : Disjoint ({false} : Set Bool) {true} := by simp
    have hunion : ({false} : Set Bool) ∪ {true} = Set.univ := by
      ext b; cases b <;> simp
    rw [← measureReal_union hdisj (measurableSet_singleton true), hunion, measureReal_def,
      measure_univ, ENNReal.toReal_one]
  cases d
  · simp only [Fintype.sum_bool, coinEveLoss_apply, Bool.true_eq_false, Bool.false_eq_true,
      ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
    ring
  · simp only [Fintype.sum_bool, coinEveLoss_apply, ↓reduceIte, Bool.false_eq_true,
      smul_eq_mul, mul_zero, zero_add, mul_one]
    linarith

/-- `coinGeneralEveRule q` is a Bayes argmin estimator for Eve for every measurable space
$\mathcal{H}$ and every Markov kernel $q : \mathrm{Kernel}\ \mathrm{Bool}\ \mathcal{H}$. -/
theorem isArgminEstimator_coinGeneralEveRule {H : Type*} [MeasurableSpace H]
    (q : Kernel Bool H) [IsMarkovKernel q] :
    IsArgminEstimator (fun x d ↦ ENNReal.ofReal (coinEveLoss x d))
      q (coinLikelihood ∘ₘ coinPrior) (coinGeneralEveRule q) := by
  refine isArgminEstimator_eve_of_ae_postRisk_le coinEveLoss coinLikelihood q coinPrior
    (measurable_coinGeneralEveRule q) coinEveLoss_nonneg fun d ↦ ae_of_all _ fun η ↦ ?_
  rw [evePostRisk_def]; dsimp only
  rw [integral_coinEveLoss_eq, integral_coinEveLoss_eq, coinGeneralEveRule_apply]
  by_cases h : (1 / 11 : ℝ) < (dataPosterior coinLikelihood q coinPrior η).real {true}
  · cases d
    · simp only [h, decide_true, ↓reduceIte, Bool.false_eq_true]; linarith
    · simp only [h, decide_true, ↓reduceIte, le_rfl]
  · cases d
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, le_rfl]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith

/-- **Revelation Principle** (`sections/coin_toss_v6.tex:87-98`): for every measurable
release space $\mathcal{H}$ and every Markov mechanism $q : \mathrm{Kernel}\ \mathrm{Bool}\
\mathcal{H}$, there exists a feasible LP table $\rho$ (realized by `coinDirectMechanism ρ hρ` on
$\mathrm{Bool} \times \mathrm{Bool}$) attaining identical Bob, Eve, and Alice Bayes risks for
every $\lambda \in \mathbb{R}$. -/
theorem coin_revelation_principle {H : Type*} [MeasurableSpace H]
    (q : Kernel Bool H) [IsMarkovKernel q] :
    ∃ ρ : Bool × Bool → Bool → ℝ, IsFeasibleCoinLP ρ ∧
      bobBayesRiskReal coinBobLoss coinLikelihood q coinPrior = coinLPBobRisk ρ ∧
      eveBayesRiskReal coinEveLoss coinLikelihood q coinPrior = coinLPEveRisk ρ ∧
      ∀ lam : ℝ,
        aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood q lam coinPrior =
          coinLPObjective lam ρ := by
  let δ_B := coinGeneralBobRule q
  let δ_E := coinGeneralEveRule q
  have hB := isArgminEstimator_coinGeneralBobRule q
  have hE := isArgminEstimator_coinGeneralEveRule q
  refine ⟨coinInducedLPTable q δ_B δ_E, isFeasibleCoinLP_coinInducedLPTable q hB hE,
    bobBayesRiskReal_eq_coinLPBobRisk_induced q hB hE.measurable,
    eveBayesRiskReal_eq_coinLPEveRisk_induced q hB.measurable hE,
    fun lam ↦ aliceBayesRiskReal_eq_coinLPObjective_induced q hB hE lam⟩

end RevelationPrinciple

/-! ### Section 4.3: Explicit LP Optimum $\rho^\star$ and Global Optimality -/

section GlobalOptimality

/-- Explicit optimal LP table $\rho^\star$ (`sections/coin_toss_v6.tex:100-108`):
$\rho_{0, 1}^0 = 3/4$, $\rho_{0, 1}^1 = 3/40$, $\rho_{1/2, 1}^1 = 7/40$, and $0$ elsewhere. -/
def coinOptLPTable (ij : Bool × Bool) (k : Bool) : ℝ :=
  match ij, k with
  | (false, true), false => 3 / 4
  | (false, true), true  => 3 / 40
  | (true,  true), true  => 7 / 40
  | _,             _     => 0

lemma coinOptLPTable_def :
    coinOptLPTable = fun ij k ↦
      match ij, k with
      | (false, true), false => 3 / 4
      | (false, true), true  => 3 / 40
      | (true,  true), true  => 7 / 40
      | _,             _     => 0 := by rfl

@[simp] lemma coinOptLPTable_ff_f : coinOptLPTable (false, false) false = 0 := by rfl
@[simp] lemma coinOptLPTable_ff_t : coinOptLPTable (false, false) true = 0 := by rfl
@[simp] lemma coinOptLPTable_ft_f : coinOptLPTable (false, true) false = 3 / 4 := by rfl
@[simp] lemma coinOptLPTable_ft_t : coinOptLPTable (false, true) true = 3 / 40 := by rfl
@[simp] lemma coinOptLPTable_tf_f : coinOptLPTable (true, false) false = 0 := by rfl
@[simp] lemma coinOptLPTable_tf_t : coinOptLPTable (true, false) true = 0 := by rfl
@[simp] lemma coinOptLPTable_tt_f : coinOptLPTable (true, true) false = 0 := by rfl
@[simp] lemma coinOptLPTable_tt_t : coinOptLPTable (true, true) true = 7 / 40 := by rfl

/-- Feasibility of the explicit LP solution `coinOptLPTable`. -/
theorem isFeasibleCoinLP_coinOptLPTable : IsFeasibleCoinLP coinOptLPTable := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, j⟩ k
    cases i <;> cases j <;> cases k <;> norm_num
  · simp
  · simp; norm_num
  · intro i j i'
    cases i <;> cases j <;> cases i' <;> simp <;> norm_num
  · intro i j j'
    cases i <;> cases j <;> cases j' <;> simp <;> norm_num

/-- Bob's LP risk at $\rho^\star$: $R_B(\rho^\star) = 13/40$. -/
theorem coinLPBobRisk_coinOptLPTable : coinLPBobRisk coinOptLPTable = 13 / 40 := by
  simp only [coinLPBobRisk_def, Fintype.sum_bool, coinTildeLB_false_false, coinTildeLB_false_true,
    coinTildeLB_true_false, coinTildeLB_true_true, coinOptLPTable_ff_f, coinOptLPTable_ff_t,
    coinOptLPTable_ft_f, coinOptLPTable_ft_t, coinOptLPTable_tf_f, coinOptLPTable_tf_t,
    coinOptLPTable_tt_f, coinOptLPTable_tt_t]
  norm_num

/-- Eve's LP risk at $\rho^\star$: $R_E(\rho^\star) = 3/4$. -/
theorem coinLPEveRisk_coinOptLPTable : coinLPEveRisk coinOptLPTable = 3 / 4 := by
  simp only [coinLPEveRisk_def, Fintype.sum_bool, coinEveLoss_apply, coinOptLPTable_ff_f,
    coinOptLPTable_ff_t, coinOptLPTable_ft_f, coinOptLPTable_ft_t, coinOptLPTable_tf_f,
    coinOptLPTable_tf_t, coinOptLPTable_tt_f, coinOptLPTable_tt_t]
  norm_num

/-- Alice's LP objective at $\rho^\star$: $R_A(\lambda, \rho^\star) = 13/40 - 3\lambda/4$. -/
theorem coinLPObjective_coinOptLPTable (lam : ℝ) :
    coinLPObjective lam coinOptLPTable = 13 / 40 - 3 / 4 * lam := by
  rw [coinLPObjective_eq_sub, coinLPBobRisk_coinOptLPTable, coinLPEveRisk_coinOptLPTable]; ring

/-- Globally optimal direct-revelation mechanism $q^{(\rho^\star)}$ for $\lambda > 1/10$
(`sections/coin_toss_v6.tex:100-113`). -/
def coinOptMechanism : Kernel Bool (Bool × Bool) :=
  coinDirectMechanism coinOptLPTable isFeasibleCoinLP_coinOptLPTable

lemma coinOptMechanism_def :
    coinOptMechanism = coinDirectMechanism coinOptLPTable isFeasibleCoinLP_coinOptLPTable := by rfl

instance instIsMarkovKernelCoinOptMechanism : IsMarkovKernel coinOptMechanism := by
  rw [coinOptMechanism_def]; infer_instance

/-- When $X = 0$, the LP-optimal mechanism deterministically outputs $(0, 1)$
(`sections/coin_toss_v6.tex:100`). -/
theorem coinOptMechanism_false_real (ij : Bool × Bool) :
    (coinOptMechanism false).real {ij} = if ij = (false, true) then 1 else 0 := by
  rw [coinOptMechanism_def, coinDirectMechanism_real_false isFeasibleCoinLP_coinOptLPTable ij]
  rcases ij with ⟨i, j⟩
  cases i <;> cases j <;> norm_num

/-- When $X = 1$, the LP-optimal mechanism outputs $(0, 1)$ with probability $3/10$ and
$(1/2, 1)$ with probability $7/10$ (`sections/coin_toss_v6.tex:100-105`). -/
theorem coinOptMechanism_true_real (ij : Bool × Bool) :
    (coinOptMechanism true).real {ij} =
      if ij = (false, true) then 3 / 10 else if ij = (true, true) then 7 / 10 else 0 := by
  rw [coinOptMechanism_def, coinDirectMechanism_real_true isFeasibleCoinLP_coinOptLPTable ij]
  rcases ij with ⟨i, j⟩
  cases i <;> cases j <;> norm_num

theorem bobBayesRiskReal_coinOptMechanism :
    bobBayesRiskReal coinBobLoss coinLikelihood coinOptMechanism coinPrior = 13 / 40 := by
  rw [coinOptMechanism_def, bobBayesRiskReal_coinDirectMechanism isFeasibleCoinLP_coinOptLPTable,
    coinLPBobRisk_coinOptLPTable]

theorem eveBayesRiskReal_coinOptMechanism :
    eveBayesRiskReal coinEveLoss coinLikelihood coinOptMechanism coinPrior = 3 / 4 := by
  rw [coinOptMechanism_def, eveBayesRiskReal_coinDirectMechanism isFeasibleCoinLP_coinOptLPTable,
    coinLPEveRisk_coinOptLPTable]

theorem aliceBayesRiskReal_coinOptMechanism (lam : ℝ) :
    aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood coinOptMechanism lam coinPrior =
      13 / 40 - 3 / 4 * lam := by
  rw [coinOptMechanism_def, aliceBayesRiskReal_coinDirectMechanism isFeasibleCoinLP_coinOptLPTable,
    coinLPObjective_coinOptLPTable]

/-- Globally minimal Alice risk across all measurable mechanisms
(`sections/coin_toss_v6.tex:107-113`): $1/4$ for $\lambda \le 1/10$ and
$13/40 - 3\lambda/4$ for $\lambda > 1/10$. -/
def coinLPMinRisk (lam : ℝ) : ℝ :=
  if lam ≤ 1 / 10 then 1 / 4 else 13 / 40 - 3 / 4 * lam

lemma coinLPMinRisk_def :
    coinLPMinRisk = fun lam ↦ if lam ≤ 1 / 10 then 1 / 4 else 13 / 40 - 3 / 4 * lam := by rfl

@[simp]
lemma coinLPMinRisk_apply (lam : ℝ) :
    coinLPMinRisk lam = if lam ≤ 1 / 10 then 1 / 4 else 13 / 40 - 3 / 4 * lam := by rfl

/-- Joint Bob and Eve incentive compatibility forces the contradictory output $(1/2, 0)$ to have
zero probability under every feasible LP table. -/
theorem isFeasibleCoinLP_true_false_eq_zero {ρ : Bool × Bool → Bool → ℝ}
    (hρ : IsFeasibleCoinLP ρ) :
    ρ (true, false) false = 0 ∧ ρ (true, false) true = 0 := by
  have hnn0 : 0 ≤ ρ (true, false) false := hρ.1 (true, false) false
  have hnn1 : 0 ≤ ρ (true, false) true := hρ.1 (true, false) true
  have hbob := hρ.2.2.2.1 true false false
  have heve := hρ.2.2.2.2 true false true
  simp only [Fintype.sum_bool, coinTildeLB_false_false, coinTildeLB_false_true,
    coinTildeLB_true_false, coinTildeLB_true_true] at hbob
  simp only [Fintype.sum_bool, coinEveLoss_apply, Bool.true_eq_false, Bool.false_eq_true,
    ↓reduceIte] at heve
  constructor <;> linarith

/-- Under every feasible LP table, Eve's risk is bounded above by the null-release risk $3/4$. -/
theorem coinLPEveRisk_le_three_fourths {ρ : Bool × Bool → Bool → ℝ}
    (hρ : IsFeasibleCoinLP ρ) :
    coinLPEveRisk ρ ≤ 3 / 4 := by
  have hzero := isFeasibleCoinLP_true_false_eq_zero hρ
  have hsum0 := hρ.2.1
  have heve_ff := hρ.2.2.2.2 false false true
  simp only [Fintype.sum_bool] at hsum0
  simp only [Fintype.sum_bool, coinEveLoss_apply, Bool.true_eq_false, Bool.false_eq_true,
    ↓reduceIte] at heve_ff
  rw [coinLPEveRisk_def]
  simp only [Fintype.sum_bool, coinEveLoss_apply, Bool.true_eq_false, Bool.false_eq_true,
    ↓reduceIte]
  linarith [hzero.1, hzero.2]

/-- Sharp LP duality inequality valid for every feasible table $\rho$:
$\frac{1}{4} \le R_B^{\mathrm{LP}}(\rho) - \frac{1}{10} R_E^{\mathrm{LP}}(\rho)$. -/
theorem one_fourth_le_coinLPBobRisk_sub_tenth_eve {ρ : Bool × Bool → Bool → ℝ}
    (hρ : IsFeasibleCoinLP ρ) :
    1 / 4 ≤ coinLPBobRisk ρ - (1 / 10) * coinLPEveRisk ρ := by
  have hzero := isFeasibleCoinLP_true_false_eq_zero hρ
  have hsum0 := hρ.2.1
  have heve_ft := hρ.2.2.2.2 false true false
  have hnn_tt0 : 0 ≤ ρ (true, true) false := hρ.1 (true, true) false
  simp only [Fintype.sum_bool] at hsum0
  simp only [Fintype.sum_bool, coinEveLoss_apply, Bool.true_eq_false, Bool.false_eq_true,
    ↓reduceIte] at heve_ft
  rw [coinLPBobRisk_def, coinLPEveRisk_def]
  simp only [Fintype.sum_bool, coinTildeLB_false_false, coinTildeLB_false_true,
    coinTildeLB_true_false, coinTildeLB_true_true, coinEveLoss_apply, Bool.true_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  linarith [hzero.1, hzero.2]

/-- **LP Lower Bound**: for every feasible table $\rho$ and every $\lambda \in \mathbb{R}$,
`coinLPMinRisk lam ≤ coinLPObjective lam ρ` (`sections/coin_toss_v6.tex:98, 107-113`). -/
theorem coinLPMinRisk_le_coinLPObjective {ρ : Bool × Bool → Bool → ℝ}
    (hρ : IsFeasibleCoinLP ρ) (lam : ℝ) :
    coinLPMinRisk lam ≤ coinLPObjective lam ρ := by
  have hE_nn : 0 ≤ coinLPEveRisk ρ := by
    rw [coinLPEveRisk_def]
    refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    exact mul_nonneg (coinEveLoss_nonneg k j) (hρ.1 (i, j) k)
  have hE_le : coinLPEveRisk ρ ≤ 3 / 4 := coinLPEveRisk_le_three_fourths hρ
  have hdual : 1 / 4 ≤ coinLPBobRisk ρ - (1 / 10) * coinLPEveRisk ρ :=
    one_fourth_le_coinLPBobRisk_sub_tenth_eve hρ
  rw [coinLPObjective_eq_sub, coinLPMinRisk_apply]
  split_ifs with h
  · nlinarith
  · have hgt : (1 / 10 : ℝ) < lam := not_le.mp h
    nlinarith

/-- **Global Mechanism Optimality Lower Bound** (`sections/coin_toss_v6.tex:87-113`):
across every measurable release space $\mathcal{H}$ and every Markov kernel
$q : \mathrm{Kernel}\ \mathrm{Bool}\ \mathcal{H}$, Alice's ex-ante Bayes risk is bounded below by
`coinLPMinRisk lam` for all $\lambda \in \mathbb{R}$. -/
theorem coinLPMinRisk_le_aliceBayesRiskReal {H : Type*} [MeasurableSpace H]
    (q : Kernel Bool H) [IsMarkovKernel q] (lam : ℝ) :
    coinLPMinRisk lam ≤
      aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood q lam coinPrior := by
  rcases coin_revelation_principle q with ⟨ρ, hρ, _, _, hA⟩
  rw [hA lam]
  exact coinLPMinRisk_le_coinLPObjective hρ lam

/-- For $\lambda \le 1/10$, the full release achieves the globally minimal risk $1/4$. -/
theorem aliceBayesRiskReal_coin_full_eq_coinLPMinRisk {lam : ℝ} (hlam : lam ≤ 1 / 10) :
    aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood (fullRelease Bool) lam coinPrior =
      coinLPMinRisk lam := by
  rw [aliceBayesRiskReal_coin_full, coinLPMinRisk_apply]
  simp only [hlam, ↓reduceIte]

/-- For $\lambda \ge 1/10$, `coinOptMechanism` achieves the globally minimal risk
`coinLPMinRisk lam`. -/
theorem aliceBayesRiskReal_coinOptMechanism_eq_coinLPMinRisk {lam : ℝ} (hlam : 1 / 10 ≤ lam) :
    aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood coinOptMechanism lam coinPrior =
      coinLPMinRisk lam := by
  rw [aliceBayesRiskReal_coinOptMechanism, coinLPMinRisk_apply]
  split_ifs with h
  · linarith
  · rfl

/-- Strict improvement over randomised response (`sections/coin_toss_v6.tex:107-114`): for every
$\lambda > 1/10$, the globally optimal LP risk is strictly smaller than the best randomised
response risk `coinRandMinRisk lam`. -/
theorem coinLPMinRisk_lt_coinRandMinRisk {lam : ℝ} (hlam : 1 / 10 < lam) :
    coinLPMinRisk lam < coinRandMinRisk lam := by
  rw [coinLPMinRisk_apply, coinRandMinRisk_apply]
  have hnot : ¬ lam ≤ (1 / 10 : ℝ) := not_le.mpr hlam
  simp only [hnot, ↓reduceIte]
  split_ifs with h
  · linarith
  · linarith

end GlobalOptimality

/-! ### Section 4.4: Summary of the Coin-Toss Example and Table 1 at $\lambda = 1/3$ -/

section SummaryTable1

/-- Table 1, Row 1 (`sections/coin_toss_v6.tex:125`): full release at $\lambda = 1/3$ yields exact
risks $(R_B, R_E, R_A) = (1/4, 0, 1/4)$. -/
theorem coin_table1_full :
    bobBayesRiskReal coinBobLoss coinLikelihood (fullRelease Bool) coinPrior = 1 / 4 ∧
      eveBayesRiskReal coinEveLoss coinLikelihood (fullRelease Bool) coinPrior = 0 ∧
      aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood (fullRelease Bool)
        (1 / 3) coinPrior = 1 / 4 :=
  ⟨bobBayesRiskReal_coin_full, eveBayesRiskReal_coin_full, aliceBayesRiskReal_coin_full (1 / 3)⟩

/-- Table 1, Row 2 (`sections/coin_toss_v6.tex:126`): null release at $\lambda = 1/3$ yields exact
risks $(R_B, R_E, R_A) = (1/2, 3/4, 1/4)$. -/
theorem coin_table1_null :
    bobBayesRiskReal coinBobLoss coinLikelihood (nullRelease Bool) coinPrior = 1 / 2 ∧
      eveBayesRiskReal coinEveLoss coinLikelihood (nullRelease Bool) coinPrior = 3 / 4 ∧
      aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood (nullRelease Bool)
        (1 / 3) coinPrior = 1 / 4 := by
  refine ⟨bobBayesRiskReal_coin_null, eveBayesRiskReal_coin_null, ?_⟩
  rw [aliceBayesRiskReal_coin_null]; norm_num

/-- Table 1, Row 3 (`sections/coin_toss_v6.tex:127`): optimal randomised response at
$\omega^\star = 3/13$ and $\lambda = 1/3$ yields exact risks
$(R_B, R_E, R_A) = (19/52, 3/4, 3/26)$. -/
theorem coin_table1_rand_opt :
    bobBayesRiskReal coinBobLoss coinLikelihood
        (coinRandKernel (by norm_num : (0 : ℝ) ≤ 3 / 13) (by norm_num : (3 / 13 : ℝ) ≤ 1))
        coinPrior = 19 / 52 ∧
      eveBayesRiskReal coinEveLoss coinLikelihood
        (coinRandKernel (by norm_num : (0 : ℝ) ≤ 3 / 13) (by norm_num : (3 / 13 : ℝ) ≤ 1))
        coinPrior = 3 / 4 ∧
      aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood
        (coinRandKernel (by norm_num : (0 : ℝ) ≤ 3 / 13) (by norm_num : (3 / 13 : ℝ) ≤ 1))
        (1 / 3) coinPrior = 3 / 26 := by
  refine ⟨?_, ?_, aliceBayesRiskReal_coinRand_calibrated_opt⟩
  · rw [bobBayesRiskReal_coinRand]; norm_num
  · rw [eveBayesRiskReal_coinRand]; norm_num

/-- Symmetric optimal randomised response at $\omega^\star = 10/13$ and $\lambda = 1/3$ achieves
the same exact risks $(19/52, 3/4, 3/26)$. -/
theorem coin_table1_rand_opt_symm :
    bobBayesRiskReal coinBobLoss coinLikelihood
        (coinRandKernel (by norm_num : (0 : ℝ) ≤ 10 / 13) (by norm_num : (10 / 13 : ℝ) ≤ 1))
        coinPrior = 19 / 52 ∧
      eveBayesRiskReal coinEveLoss coinLikelihood
        (coinRandKernel (by norm_num : (0 : ℝ) ≤ 10 / 13) (by norm_num : (10 / 13 : ℝ) ≤ 1))
        coinPrior = 3 / 4 ∧
      aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood
        (coinRandKernel (by norm_num : (0 : ℝ) ≤ 10 / 13) (by norm_num : (10 / 13 : ℝ) ≤ 1))
        (1 / 3) coinPrior = 3 / 26 := by
  refine ⟨?_, ?_, aliceBayesRiskReal_coinRand_calibrated_opt_symm⟩
  · rw [bobBayesRiskReal_coinRand]; norm_num
  · rw [eveBayesRiskReal_coinRand]; norm_num

/-- Table 1, Row 4 (`sections/coin_toss_v6.tex:128`): linear-program optimal mechanism at
$\lambda = 1/3$ yields exact risks $(R_B, R_E, R_A) = (13/40, 3/4, 3/40)$. -/
theorem coin_table1_lp_opt :
    bobBayesRiskReal coinBobLoss coinLikelihood coinOptMechanism coinPrior = 13 / 40 ∧
      eveBayesRiskReal coinEveLoss coinLikelihood coinOptMechanism coinPrior = 3 / 4 ∧
      aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood coinOptMechanism
        (1 / 3) coinPrior = 3 / 40 := by
  refine ⟨bobBayesRiskReal_coinOptMechanism, eveBayesRiskReal_coinOptMechanism, ?_⟩
  rw [aliceBayesRiskReal_coinOptMechanism]; norm_num

/-- Strict dominance hierarchy at the calibrated multiplier $\lambda = 1/3$
(`sections/coin_toss_v6.tex:118-141`): the LP optimum ($3/40$) strictly dominates the optimal
randomised response ($3/26$), which strictly dominates both full release and null release ($1/4$).
-/
theorem coin_table1_strict_dominance :
    (3 / 40 : ℝ) < 3 / 26 ∧ (3 / 26 : ℝ) < 1 / 4 ∧
      aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood coinOptMechanism
          (1 / 3) coinPrior <
        aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood
          (coinRandKernel (by norm_num : (0 : ℝ) ≤ 3 / 13) (by norm_num : (3 / 13 : ℝ) ≤ 1))
          (1 / 3) coinPrior ∧
      aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood
          (coinRandKernel (by norm_num : (0 : ℝ) ≤ 3 / 13) (by norm_num : (3 / 13 : ℝ) ≤ 1))
          (1 / 3) coinPrior <
        aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood (fullRelease Bool)
          (1 / 3) coinPrior ∧
      aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood (fullRelease Bool)
          (1 / 3) coinPrior =
        aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood (nullRelease Bool)
          (1 / 3) coinPrior := by
  rw [coin_table1_lp_opt.2.2, coin_table1_rand_opt.2.2, coin_table1_full.2.2, coin_table1_null.2.2]
  norm_num

end SummaryTable1

end Papers.arxiv_2603_04199
