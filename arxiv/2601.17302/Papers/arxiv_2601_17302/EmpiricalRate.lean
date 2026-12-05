module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John H. J. Einmahl, Yi He, "Tighter
   confidence intervals for quantiles of heterogeneous data", arXiv:2601.17302,
   https://arxiv.org/abs/2601.17302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein
public import Papers.arxiv_2601_17302.VarianceEstimator

import PaperLib.Probability.EmpiricalProcess.NonIIDVC
import PaperLib.Probability.EmpiricalProcess.ThresholdChaining

/-!
# Uniform Empirical Quantile Rate (Lemma 1) and Oracle Tightness (Lemma 2)

Formalizes the Bretagnolle (1981) heterogeneous Kolmogorov--Smirnov $O_P(n^{-1/2})$ rate, the
almost-sure no-ties empirical quantile jump bound, Lemma 1, deterministic
Lipschitz bounds for the within-group discordant-pair functional, and Lemma 2 (,
both the weak $\le 2\delta$ and strict $< 2\delta$ bounds) from Section 4 of Einmahl and He
(`arXiv:2601.17302v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_17302.integral_sSup_abs_sampleEmpiricalCdf_sub_averageCdf_le`,
  `Papers.arxiv_2601_17302.isBigOInProbability_sSup_abs_sampleEmpiricalCdf_sub_averageCdf`:
  heterogeneous Kolmogorov--Smirnov expectation bound $\le 48 / \sqrt{n}$ and $O_P(n^{-1/2})$ rate.
- `Papers.arxiv_2601_17302.ae_injective_of_continuous_averageCdf`,
  `abs_sampleEmpiricalCdf_sampleEmpiricalQuantile_sub_le_inv_of_injective`,
  `Papers.arxiv_2601_17302.ae_sSup_abs_sampleEmpiricalCdf_sampleEmpiricalQuantile_sub_le_inv`:
  almost-sure absence of ties and uniform $1/n$ jump bound for $\widehat{F}(\widehat{Q}(\tau))$.
- `Papers.arxiv_2601_17302.isBigOInProbability_sSup_abs_sub_averageCdf_sampleEmpiricalQuantile`:
  **Lemma 1**,
  $\sup_{\tau \in (0, 1)} |\tau - \bar{F}_n(\widehat{Q}(\tau))| = O_P(n^{-1/2})$.
- `Papers.arxiv_2601_17302.abs_groupPairStat_sub_le_sum_abs_indicator`,
  `Papers.arxiv_2601_17302.abs_groupPairStat_sub_le_abs_sampleEmpiricalCdf_sub`,
  `Papers.arxiv_2601_17302.abs_estimatedQuantileVar_sub_oracleQuantileVar_le`,
  `Papers.arxiv_2601_17302.sSup_abs_oracleQuantileVar_sub_le`:
  deterministic Lipschitz bounds for the discordant-pair functional and oracle estimator.
- `Papers.arxiv_2601_17302.aemeasurable_sSup_abs_oracleQuantileVar_sub`,
  `Papers.arxiv_2601_17302.integrable_sSup_abs_oracleQuantileVar_sub`,
  `Papers.arxiv_2601_17302.integral_sSup_abs_oracleQuantileVar_sub_le`,
  `Papers.arxiv_2601_17302.integral_sSup_abs_oracleQuantileVar_sub_lt`:
  measurability, integrability, and **Lemma 2**,
  $E[\sup_{|\tau' - \tau| < \delta} |\widetilde{V}(\tau') - \widetilde{V}(\tau)|] < 2\delta$.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_17302

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Bretagnolle (1981) Heterogeneous Kolmogorov--Smirnov $O_P(n^{-1/2})$ Bound -/

section HeterogeneousKSBound

private def ratHalfRayClass : Set (ℝ → ℝ) :=
  Set.range fun q : ℚ ↦ (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ)

private lemma countable_ratHalfRayClass : ratHalfRayClass.Countable :=
  Set.countable_range _

private lemma measurable_of_mem_ratHalfRayClass {f : ℝ → ℝ} (hf : f ∈ ratHalfRayClass) :
    Measurable f := by
  rcases hf with ⟨q, rfl⟩
  exact measurable_const.indicator measurableSet_Iic

private lemma isBinaryChain_ratHalfRayClass : IsBinaryChain ratHalfRayClass := by
  have hsub : ratHalfRayClass ⊆ Set.range fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) := by
    rintro _ ⟨q, rfl⟩
    exact ⟨(q : ℝ), rfl⟩
  exact ⟨fun f hf a ↦ isBinaryChain_range_indicator_Iic.1 f (hsub hf) a,
    fun f hf g hg ↦ isBinaryChain_range_indicator_Iic.2 f (hsub hf) g (hsub hg)⟩

private lemma abs_le_one_of_mem_ratHalfRayClass {f : ℝ → ℝ} (hf : f ∈ ratHalfRayClass) (a : ℝ) :
    |f a| ≤ 1 := by
  rcases hf with ⟨q, rfl⟩
  by_cases h : a ≤ (q : ℝ) <;> simp [h]

private lemma averageCdf_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (x : ℝ) : 0 ≤ averageCdf P X x := by
  rw [averageCdf_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ marginalCdf_nonneg P X i x)

private lemma averageCdf_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (x : ℝ) : averageCdf P X x ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [averageCdf_apply]; simp
  · rw [averageCdf_apply]
    have hsum : ∑ i : Fin n, marginalCdf P X i x ≤ n := by
      calc ∑ i : Fin n, marginalCdf P X i x
          ≤ ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ marginalCdf_le_one P X i x
        _ = n := by simp
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, marginalCdf P X i x
        ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'

private lemma sSup_abs_sampleEmpiricalCdf_sub_averageCdf_eq_nonIIDSupDiscrepancy
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (ω : Ω) :
    sSup (Set.range fun x : ℝ ↦ |sampleEmpiricalCdf X ω x - averageCdf P X x|) =
      nonIIDSupDiscrepancy ratHalfRayClass (fun i ↦ P.map (X i)) (fun i ↦ X i ω) := by
  have hXae : ∀ i, AEMeasurable (X i) P := fun i ↦ (hX i).aemeasurable
  have : ∀ i, IsProbabilityMeasure (P.map (X i)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hXae i)).mpr inferInstance
  have hks :
      sSup (Set.range fun x : ℝ ↦ |sampleEmpiricalCdf X ω x - averageCdf P X x|) =
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalFiniteMeasure (fun i ↦ X i ω) : Measure ℝ)
          (averageMeasure P X) := by
    rw [kolmogorovSmirnovDist_def]
    congr 1
    ext r
    simp only [Set.mem_range]
    constructor <;> rintro ⟨x, rfl⟩ <;> refine ⟨x, ?_⟩
    · rw [sampleEmpiricalCdf_eq_cdf_empiricalFiniteMeasure X hn ω x,
        cdf_averageMeasure P X hn hXae x]
    · rw [sampleEmpiricalCdf_eq_cdf_empiricalFiniteMeasure X hn ω x,
        cdf_averageMeasure P X hn hXae x]
  rw [hks, kolmogorovSmirnovDist_eq_sSup_rat, nonIIDSupDiscrepancy_def]
  have hrat_eq : ∀ q : ℚ,
      |empiricalExpectation (fun i ↦ X i ω) ((Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ)) -
        marginalMeanExpectation (fun i ↦ P.map (X i))
          ((Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ))| =
      |cdf (TauCeti.Probability.empiricalFiniteMeasure (fun i ↦ X i ω) : Measure ℝ) q -
        cdf (averageMeasure P X) q| := fun q ↦ by
    have hemp : empiricalExpectation (fun i ↦ X i ω)
        ((Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ)) =
        cdf (TauCeti.Probability.empiricalFiniteMeasure (fun i ↦ X i ω) : Measure ℝ) q := by
      rw [← sampleEmpiricalCdf_eq_cdf_empiricalFiniteMeasure X hn ω q, sampleEmpiricalCdf_def,
        empiricalExpectation_def, Fintype.card_fin]
    have hmean : marginalMeanExpectation (fun i ↦ P.map (X i))
        ((Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ)) =
        cdf (averageMeasure P X) q := by
      rw [cdf_averageMeasure P X hn hXae q, averageCdf_apply, marginalMeanExpectation_def,
        Fintype.card_fin]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_indicator_one measurableSet_Iic, marginalCdf_def, cdf_eq_real]
    rw [hemp, hmean]
  congr 1
  ext r
  simp only [Set.mem_range, Set.mem_image, ratHalfRayClass]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨(Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ), ⟨q, rfl⟩, hrat_eq q⟩
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨q, (hrat_eq q).symm⟩

private lemma measurable_sSup_abs_sampleEmpiricalCdf_sub_averageCdf
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    Measurable fun ω ↦
      sSup (Set.range fun x : ℝ ↦ |sampleEmpiricalCdf X ω x - averageCdf P X x|) := by
  have hfun :
      (fun ω ↦ sSup (Set.range fun x : ℝ ↦ |sampleEmpiricalCdf X ω x - averageCdf P X x|)) =
        fun ω ↦ nonIIDSupDiscrepancy ratHalfRayClass (fun i ↦ P.map (X i)) (fun i ↦ X i ω) :=
    funext fun ω ↦ sSup_abs_sampleEmpiricalCdf_sub_averageCdf_eq_nonIIDSupDiscrepancy P hn X hX ω
  rw [hfun]
  exact (measurable_nonIIDSupDiscrepancy (fun i ↦ P.map (X i))
    countable_ratHalfRayClass (fun _ hf ↦ measurable_of_mem_ratHalfRayClass hf)).comp
    (measurable_pi_iff.mpr hX)

/-- **Heterogeneous Kolmogorov--Smirnov expectation bound** (Bretagnolle 1981; Section 4,
lines 281--284): for mutually independent observations $X_1, \dots, X_n$ with $n \ge 1$,
$$E\Bigl[\sup_{x \in \mathbb{R}} |\widehat{F}(x) - \bar{F}_n(x)|\Bigr] \le \frac{48}{\sqrt{n}}.$$ -/
theorem integral_sSup_abs_sampleEmpiricalCdf_sub_averageCdf_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) :
    ∫ ω, sSup (Set.range fun x : ℝ ↦ |sampleEmpiricalCdf X ω x - averageCdf P X x|) ∂P ≤
      48 / √(n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hXae : ∀ i, AEMeasurable (X i) P := fun i ↦ (hX i).aemeasurable
  have : ∀ i, IsProbabilityMeasure (P.map (X i)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hXae i)).mpr inferInstance
  have hrew :
      (fun ω ↦ sSup (Set.range fun x : ℝ ↦ |sampleEmpiricalCdf X ω x - averageCdf P X x|)) =
        fun ω ↦ nonIIDSupDiscrepancy ratHalfRayClass (fun i ↦ P.map (X i)) (fun i ↦ X i ω) :=
    funext fun ω ↦ sSup_abs_sampleEmpiricalCdf_sub_averageCdf_eq_nonIIDSupDiscrepancy P hn X hX ω
  rw [hrew]
  have hmap : P.map (fun ω i ↦ X i ω) = Measure.pi (fun i ↦ P.map (X i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map hXae).mp hindep
  have hmeas_disc : Measurable (nonIIDSupDiscrepancy ratHalfRayClass (fun i ↦ P.map (X i))) :=
    measurable_nonIIDSupDiscrepancy (fun i ↦ P.map (X i))
      countable_ratHalfRayClass (fun _ hf ↦ measurable_of_mem_ratHalfRayClass hf)
  have hint_eq :
      ∫ ω, nonIIDSupDiscrepancy ratHalfRayClass (fun i ↦ P.map (X i)) (fun i ↦ X i ω) ∂P =
        ∫ x : Fin n → ℝ, nonIIDSupDiscrepancy ratHalfRayClass (fun i ↦ P.map (X i)) x
          ∂Measure.pi (fun i ↦ P.map (X i)) := by
    rw [← hmap, integral_map (measurable_pi_iff.mpr hX).aemeasurable
      hmeas_disc.aestronglyMeasurable]
  rw [hint_eq]
  refine (integral_nonIIDSupDiscrepancy_le_two_mul_of_bdd (fun i ↦ P.map (X i))
    countable_ratHalfRayClass (fun _ hf ↦ measurable_of_mem_ratHalfRayClass hf)
    zero_le_one (fun _ hf a ↦ abs_le_one_of_mem_ratHalfRayClass hf a)).trans ?_
  have hrad_meas : Measurable (absEmpiricalRademacherComplexity ratHalfRayClass :
      (Fin n → ℝ) → ℝ) :=
    measurable_absEmpiricalRademacherComplexity countable_ratHalfRayClass
      (fun _ hf ↦ measurable_of_mem_ratHalfRayClass hf)
  have hrad_le : ∀ x : Fin n → ℝ,
      absEmpiricalRademacherComplexity ratHalfRayClass x ≤ 24 / √(n : ℝ) := fun x ↦ by
    simpa only [Fintype.card_fin] using
      isBinaryChain_ratHalfRayClass.absEmpiricalRademacherComplexity_le x
  have hrad_nonneg : ∀ x : Fin n → ℝ,
      0 ≤ absEmpiricalRademacherComplexity ratHalfRayClass x := fun x ↦
    absEmpiricalRademacherComplexity_nonneg ratHalfRayClass x
  have hrad_int : Integrable (absEmpiricalRademacherComplexity ratHalfRayClass :
      (Fin n → ℝ) → ℝ) (Measure.pi (fun i ↦ P.map (X i))) := by
    refine Integrable.of_bound hrad_meas.aestronglyMeasurable (24 / √(n : ℝ))
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hrad_nonneg x)]
    exact hrad_le x
  have hrad_exp :
      ∫ x : Fin n → ℝ, absEmpiricalRademacherComplexity ratHalfRayClass x
          ∂Measure.pi (fun i ↦ P.map (X i)) ≤ 24 / √(n : ℝ) := by
    refine (integral_mono hrad_int (integrable_const _) hrad_le).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  exact (mul_le_mul_of_nonneg_left hrad_exp zero_le_two).trans_eq (by ring)

/-- **Bretagnolle (1981) heterogeneous Kolmogorov--Smirnov $O_P(n^{-1/2})$ bound** (Section 4,
lines 281--284): for mutually independent triangular arrays $X_1^{(n)}, \dots, X_n^{(n)}$,
$$\sup_{x \in \mathbb{R}} |\widehat{F}(x) - \bar{F}_n(x)| = O_P(n^{-1/2}).$$ -/
theorem isBigOInProbability_sSup_abs_sampleEmpiricalCdf_sub_averageCdf
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Fin n → Ω n → ℝ) (hX : ∀ n i, Measurable (X n i))
    (hindep : ∀ n, iIndepFun (X n) (P n)) :
    IsBigOInProbability P
      (fun n ω ↦ sSup (Set.range fun x : ℝ ↦
        |sampleEmpiricalCdf (X n) ω x - averageCdf (P n) (X n) x|))
      (fun n ↦ (√(n : ℝ))⁻¹) := by
  rw [isBigOInProbability_def]
  intro ε hε
  refine ⟨48 / ε + 1, by positivity, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : ∀ ω : Ω 0,
        sSup (Set.range fun x : ℝ ↦
          |sampleEmpiricalCdf (X 0) ω x - averageCdf (P 0) (X 0) x|) = 0 := fun ω ↦ by
      have hr : (Set.range fun x : ℝ ↦
          |sampleEmpiricalCdf (X 0) ω x - averageCdf (P 0) (X 0) x|) = {0} := by
        ext r
        simp only [Set.mem_range, Set.mem_singleton_iff, sampleEmpiricalCdf_def,
          averageCdf_apply, Nat.cast_zero, inv_zero, zero_mul, sub_self, abs_zero, exists_const]
        exact eq_comm
      rw [hr, csSup_singleton]
    have hemp : {ω : Ω 0 | (48 / ε + 1) * |(√((0 : ℕ) : ℝ))⁻¹| <
        |sSup (Set.range fun x : ℝ ↦
          |sampleEmpiricalCdf (X 0) ω x - averageCdf (P 0) (X 0) x|)|} = ∅ := by
      ext ω
      simp [hzero ω]
    rw [hemp, measureReal_empty]
    exact hε.le
  · let Z : Ω n → ℝ := fun ω ↦
      sSup (Set.range fun x : ℝ ↦ |sampleEmpiricalCdf (X n) ω x - averageCdf (P n) (X n) x|)
    have hZ_nonneg : ∀ ω, 0 ≤ Z ω := fun ω ↦ by
      dsimp only [Z]
      rw [sSup_abs_sampleEmpiricalCdf_sub_averageCdf_eq_nonIIDSupDiscrepancy
        (P n) hn (X n) (hX n) ω]
      exact nonIIDSupDiscrepancy_nonneg _ _ _
    have hZ_le_one : ∀ ω, Z ω ≤ 1 := fun ω ↦ by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      rw [abs_le]
      constructor <;>
        linarith [sampleEmpiricalCdf_nonneg (X n) ω x, sampleEmpiricalCdf_le_one (X n) ω x,
          averageCdf_nonneg (P n) (X n) x, averageCdf_le_one (P n) (X n) x]
    have hZ_int : Integrable Z (P n) := by
      refine Integrable.of_bound
        (measurable_sSup_abs_sampleEmpiricalCdf_sub_averageCdf (P n) hn (X n)
          (hX n)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nonneg ω)]
      exact hZ_le_one ω
    set M : ℝ := 48 / ε + 1
    have hM_pos : 0 < M := by positivity
    have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    set t : ℝ := M * (√(n : ℝ))⁻¹
    have ht_pos : 0 < t := mul_pos hM_pos (inv_pos.mpr hsq_pos)
    have hsub : {ω : Ω n | M * |(√(n : ℝ))⁻¹| < |Z ω|} ⊆ {ω : Ω n | t ≤ Z ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [abs_of_nonneg (inv_nonneg.mpr hsq_pos.le), abs_of_nonneg (hZ_nonneg ω)] at hω
      exact hω.le
    have hmarkov : t * (P n).real {ω : Ω n | t ≤ Z ω} ≤ ∫ ω, Z ω ∂(P n) :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hZ_nonneg) hZ_int t
    have hint := integral_sSup_abs_sampleEmpiricalCdf_sub_averageCdf_le
      (P n) hn (X n) (hX n) (hindep n)
    have hmeas_le : (P n).real {ω : Ω n | t ≤ Z ω} ≤ 48 / M := by
      have h1 : t * (P n).real {ω : Ω n | t ≤ Z ω} ≤ 48 / √(n : ℝ) := hmarkov.trans hint
      have h2 : (P n).real {ω : Ω n | t ≤ Z ω} ≤ (48 / √(n : ℝ)) / t :=
        (le_div_iff₀' ht_pos).mpr h1
      refine h2.trans_eq ?_
      dsimp only [t]
      field_simp [hsq_pos.ne', hM_pos.ne']
    have h48_le : 48 / M ≤ ε := by
      rw [div_le_iff₀ hM_pos]
      have h48 : 48 / ε * ε = 48 := div_mul_cancel₀ 48 hε.ne'
      dsimp only [M]
      nlinarith
    exact ((measureReal_mono hsub).trans hmeas_le).trans h48_le

end HeterogeneousKSBound

/-! ### 2. Almost-Sure No-Ties and Uniform Empirical Quantile Jump Bound -/

section NoTiesAndQuantileJump

/-- Under continuity of the average distribution $\bar{F}_n$ and mutual independence of
$X_1, \dots, X_n$ ($n \ge 1$), the observations take pairwise distinct values $P$-almost surely. -/
theorem ae_injective_of_continuous_averageCdf
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hcont : Continuous (averageCdf P X)) :
    ∀ᵐ ω ∂P, Function.Injective (fun i : Fin n ↦ X i ω) := by
  have hpair_zero : ∀ i j : Fin n, i ≠ j → P {ω | X i ω = X j ω} = 0 := fun i j hij ↦ by
    have hmap : P.map (fun ω ↦ (X i ω, X j ω)) = (P.map (X i)).prod (P.map (X j)) :=
      (indepFun_iff_map_prod_eq_prod_map_map (hX i).aemeasurable (hX j).aemeasurable).mp
        (hindep.indepFun hij)
    have hdiag_meas : MeasurableSet (Set.diagonal ℝ) := isClosed_diagonal.measurableSet
    have hpre : {ω | X i ω = X j ω} = (fun ω ↦ (X i ω, X j ω)) ⁻¹' Set.diagonal ℝ := rfl
    have : IsProbabilityMeasure (P.map (X j)) :=
      (Measure.isProbabilityMeasure_map_iff (hX j).aemeasurable).mpr inferInstance
    rw [hpre, ← Measure.map_apply ((hX i).prodMk (hX j)) hdiag_meas, hmap,
      Measure.prod_apply hdiag_meas]
    have hsec : ∀ x : ℝ, (P.map (X j)) (Prod.mk x ⁻¹' Set.diagonal ℝ) = 0 := fun x ↦ by
      have heq : Prod.mk x ⁻¹' Set.diagonal ℝ = {x} := by
        ext y; simp [Set.mem_diagonal_iff, eq_comm]
      rw [heq, Measure.map_apply (hX j) (measurableSet_singleton x)]
      exact measure_eq_const_eq_zero_of_continuous_averageCdf P X hn hX hcont j x
    simp_rw [hsec]
    simp
  have hpair_ae : ∀ i j : Fin n, ∀ᵐ ω ∂P, i ≠ j → X i ω ≠ X j ω := fun i j ↦ by
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h ↦ (h hij).elim
    · rw [ae_iff]
      have hset : {ω | ¬ (i ≠ j → X i ω ≠ X j ω)} = {ω | X i ω = X j ω} := by
        ext ω; simp [hij]
      rw [hset]
      exact hpair_zero i j hij
  have hall : ∀ᵐ ω ∂P, ∀ i j : Fin n, i ≠ j → X i ω ≠ X j ω :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hpair_ae i j
  filter_upwards [hall] with ω hω i j hij
  by_contra hne
  exact hω i j hne hij

private lemma card_filter_le_orderStatistic_of_injective
    {n : ℕ} {x : Fin n → ℝ} (hinj : Function.Injective x) (k : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ x i ≤ TauCeti.orderStatistic k x).card = (k : ℕ) + 1 := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort x
  have hstrict : StrictMono (x ∘ σ) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp σ.injective)
  have hbij :
      (Finset.univ.filter fun i : Fin n ↦ x i ≤ TauCeti.orderStatistic k x).card =
        (Finset.univ.filter fun j : Fin n ↦ j ≤ k).card := by
    refine Finset.card_bij (fun i _ ↦ σ.symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [TauCeti.orderStatistic_def] at hi
      have hi' : (x ∘ σ) (σ.symm i) ≤ (x ∘ σ) k := by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi
      exact hstrict.le_iff_le.mp hi'
    · intro i₁ _ i₂ _ h
      exact σ.symm.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨σ j, ?_, σ.symm_apply_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.orderStatistic_def]
      exact hstrict.monotone hj
  rw [hbij]
  have hIic : (Finset.univ.filter fun j : Fin n ↦ j ≤ k) = Finset.Iic k := by
    ext j; simp
  rw [hIic, Fin.card_Iic]

/-- Deterministic uniform $1/n$ empirical quantile jump bound when observations have no ties
(Section 4, line 289): if $i \mapsto X_i(\omega)$ is injective and $n \ge 1$, then for every
$\tau \in (0, 1)$, $|\widehat{F}(\widehat{Q}(\tau)) - \tau| \le n^{-1}$. -/
theorem abs_sampleEmpiricalCdf_sampleEmpiricalQuantile_sub_le_inv_of_injective
    {Ω : Type*} {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ) {ω : Ω}
    (hinj : Function.Injective (fun i : Fin n ↦ X i ω))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    |sampleEmpiricalCdf X ω (sampleEmpiricalQuantile X τ ω) - τ| ≤ (n : ℝ)⁻¹ := by
  let x : Fin n → ℝ := fun i ↦ X i ω
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hceil_pos : 1 ≤ ⌈(n : ℝ) * τ⌉₊ := Nat.ceil_pos.mpr (mul_pos hn_pos hτ0)
  have hceil_le : ⌈(n : ℝ) * τ⌉₊ ≤ n := Nat.ceil_le.mpr (by nlinarith)
  let k : Fin n := ⟨⌈(n : ℝ) * τ⌉₊ - 1, by omega⟩
  have hq : sampleEmpiricalQuantile X τ ω = TauCeti.orderStatistic k x := by
    rw [sampleEmpiricalQuantile_def,
      ProbabilityTheory.empiricalQuantile_eq_orderStatistic hn hτ0 hτ1.le]
  have hcdf_eq : sampleEmpiricalCdf X ω (TauCeti.orderStatistic k x) =
      (n : ℝ)⁻¹ * (⌈(n : ℝ) * τ⌉₊ : ℝ) := by
    rw [sampleEmpiricalCdf_def]
    congr 1
    have hsum :
        (∑ i : Fin n, (Set.Iic (TauCeti.orderStatistic k x)).indicator (1 : ℝ → ℝ) (x i)) =
          ((Finset.univ.filter fun i : Fin n ↦ x i ≤ TauCeti.orderStatistic k x).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : x i ≤ TauCeti.orderStatistic k x <;> simp [h]
    rw [hsum, card_filter_le_orderStatistic_of_injective hinj k]
    have hnat : (k : ℕ) + 1 = ⌈(n : ℝ) * τ⌉₊ := Nat.sub_add_cancel hceil_pos
    exact_mod_cast hnat
  rw [hq, hcdf_eq]
  have hlo : (n : ℝ) * τ ≤ (⌈(n : ℝ) * τ⌉₊ : ℝ) := Nat.le_ceil _
  have hhi : (⌈(n : ℝ) * τ⌉₊ : ℝ) < (n : ℝ) * τ + 1 :=
    Nat.ceil_lt_add_one (mul_pos hn_pos hτ0).le
  have hge : τ ≤ (n : ℝ)⁻¹ * (⌈(n : ℝ) * τ⌉₊ : ℝ) := by
    calc τ = (n : ℝ)⁻¹ * ((n : ℝ) * τ) := by rw [inv_mul_cancel_left₀ hn_pos.ne']
      _ ≤ (n : ℝ)⁻¹ * (⌈(n : ℝ) * τ⌉₊ : ℝ) :=
        mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hn_pos.le)
  have hle : (n : ℝ)⁻¹ * (⌈(n : ℝ) * τ⌉₊ : ℝ) ≤ τ + (n : ℝ)⁻¹ := by
    calc (n : ℝ)⁻¹ * (⌈(n : ℝ) * τ⌉₊ : ℝ)
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * τ + 1) :=
          mul_le_mul_of_nonneg_left hhi.le (inv_nonneg.mpr hn_pos.le)
      _ = τ + (n : ℝ)⁻¹ := by
          rw [mul_add, inv_mul_cancel_left₀ hn_pos.ne', mul_one]
  rw [abs_le]
  constructor <;> linarith

/-- Almost-sure uniform $1/n$ empirical quantile jump bound (Section 4, line 289):
$\sup_{\tau \in (0, 1)} |\widehat{F}(\widehat{Q}(\tau)) - \tau| \le n^{-1}$ holds $P$-a.s. -/
theorem ae_sSup_abs_sampleEmpiricalCdf_sampleEmpiricalQuantile_sub_le_inv
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hcont : Continuous (averageCdf P X)) :
    ∀ᵐ ω ∂P,
      sSup ((fun τ : ℝ ↦
        |sampleEmpiricalCdf X ω (sampleEmpiricalQuantile X τ ω) - τ|) '' Set.Ioo 0 1) ≤
        (n : ℝ)⁻¹ := by
  filter_upwards [ae_injective_of_continuous_averageCdf P hn X hX hindep hcont] with ω hinj
  refine csSup_le (Set.Nonempty.image _ ⟨(1 : ℝ) / 2, by norm_num⟩) ?_
  rintro _ ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩
  exact abs_sampleEmpiricalCdf_sampleEmpiricalQuantile_sub_le_inv_of_injective hn X hinj hτ0 hτ1

end NoTiesAndQuantileJump

/-! ### 3. Lemma 1: Uniform Empirical Quantile Convergence Rate -/

section Lemma1Rate

/-- **Lemma 1 (, Section 4, lines 277--290)**: for mutually independent
triangular arrays $X_1^{(n)}, \dots, X_n^{(n)}$ ($n \ge 1$) with continuous average distribution
function $\bar{F}_n$,
$$\sup_{\tau \in (0, 1)} |\tau - \bar{F}_n(\widehat{Q}(\tau))| = O_P(n^{-1/2}).$$ -/
theorem isBigOInProbability_sSup_abs_sub_averageCdf_sampleEmpiricalQuantile
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Fin n → Ω n → ℝ) (hX : ∀ n i, Measurable (X n i))
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hcont : ∀ n, 0 < n → Continuous (averageCdf (P n) (X n))) :
    IsBigOInProbability (fun n ↦ P (n + 1))
      (fun n ω ↦ sSup ((fun τ : ℝ ↦
        |τ - averageCdf (P (n + 1)) (X (n + 1))
          (sampleEmpiricalQuantile (X (n + 1)) τ ω)|) '' Set.Ioo 0 1))
      (fun n ↦ (√((n + 1 : ℕ) : ℝ))⁻¹) := by
  have hks := (isBigOInProbability_def P _ _).mp
    (isBigOInProbability_sSup_abs_sampleEmpiricalCdf_sub_averageCdf P X hX hindep)
  rw [isBigOInProbability_def]
  intro ε hε
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := hks ε hε
  refine ⟨M₀ + 1, by linarith, fun n ↦ ?_⟩
  set m : ℕ := n + 1
  have hm : 0 < m := Nat.succ_pos n
  have hsq_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hinv_le : (m : ℝ)⁻¹ ≤ (√(m : ℝ))⁻¹ := by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hsq_le : √(m : ℝ) ≤ m := by
      have : √(m : ℝ) ≤ √((m : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (Nat.cast_nonneg m)] at this
    exact inv_anti₀ hsq_pos hsq_le
  have hks_bdd : ∀ ω : Ω m,
      BddAbove (Set.range fun x : ℝ ↦
        |sampleEmpiricalCdf (X m) ω x - averageCdf (P m) (X m) x|) := fun ω ↦ by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [abs_le]
    constructor <;>
      linarith [sampleEmpiricalCdf_nonneg (X m) ω x, sampleEmpiricalCdf_le_one (X m) ω x,
        averageCdf_nonneg (P m) (X m) x, averageCdf_le_one (P m) (X m) x]
  have hae_sub :
      {ω : Ω m | (M₀ + 1) * |(√(m : ℝ))⁻¹| <
        |sSup ((fun τ : ℝ ↦
          |τ - averageCdf (P m) (X m) (sampleEmpiricalQuantile (X m) τ ω)|) ''
            Set.Ioo 0 1)|} ≤ᵐ[P m]
      {ω : Ω m | M₀ * |(√(m : ℝ))⁻¹| <
        |sSup (Set.range fun x : ℝ ↦
          |sampleEmpiricalCdf (X m) ω x - averageCdf (P m) (X m) x|)|} := by
    filter_upwards [ae_injective_of_continuous_averageCdf (P m) hm (X m) (hX m)
      (hindep m) (hcont m hm)] with ω hinj hω
    change (M₀ + 1) * |(√(m : ℝ))⁻¹| <
      |sSup ((fun τ : ℝ ↦
        |τ - averageCdf (P m) (X m) (sampleEmpiricalQuantile (X m) τ ω)|) '' Set.Ioo 0 1)| at hω
    let KS : ℝ := sSup (Set.range fun x : ℝ ↦
      |sampleEmpiricalCdf (X m) ω x - averageCdf (P m) (X m) x|)
    have hKS_nonneg : 0 ≤ KS := le_trans (abs_nonneg _) (le_csSup (hks_bdd ω) ⟨0, rfl⟩)
    have hpt_bound : ∀ r ∈ (fun τ : ℝ ↦
        |τ - averageCdf (P m) (X m) (sampleEmpiricalQuantile (X m) τ ω)|) '' Set.Ioo 0 1,
        r ≤ (√(m : ℝ))⁻¹ + KS := by
      rintro _ ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩
      have hjump : |τ - sampleEmpiricalCdf (X m) ω (sampleEmpiricalQuantile (X m) τ ω)| ≤
          (m : ℝ)⁻¹ := by
        rw [abs_sub_comm]
        exact abs_sampleEmpiricalCdf_sampleEmpiricalQuantile_sub_le_inv_of_injective
          hm (X m) hinj hτ0 hτ1
      have hks_pt :
          |sampleEmpiricalCdf (X m) ω (sampleEmpiricalQuantile (X m) τ ω) -
            averageCdf (P m) (X m) (sampleEmpiricalQuantile (X m) τ ω)| ≤ KS :=
        le_csSup (hks_bdd ω) ⟨sampleEmpiricalQuantile (X m) τ ω, rfl⟩
      have htri := abs_sub_le τ (sampleEmpiricalCdf (X m) ω (sampleEmpiricalQuantile (X m) τ ω))
        (averageCdf (P m) (X m) (sampleEmpiricalQuantile (X m) τ ω))
      linarith
    have hsup_le :
        sSup ((fun τ : ℝ ↦
          |τ - averageCdf (P m) (X m) (sampleEmpiricalQuantile (X m) τ ω)|) '' Set.Ioo 0 1) ≤
          (√(m : ℝ))⁻¹ + KS :=
      csSup_le (Set.Nonempty.image _ ⟨(1 : ℝ) / 2, by norm_num⟩) hpt_bound
    have hsup_nonneg :
        0 ≤ sSup ((fun τ : ℝ ↦
          |τ - averageCdf (P m) (X m) (sampleEmpiricalQuantile (X m) τ ω)|) '' Set.Ioo 0 1) :=
      le_trans (abs_nonneg _) (le_csSup ⟨(√(m : ℝ))⁻¹ + KS, hpt_bound⟩
        ⟨(1 : ℝ) / 2, by norm_num, rfl⟩)
    rw [abs_of_nonneg hsup_nonneg, abs_of_nonneg (inv_nonneg.mpr hsq_pos.le)] at hω
    rw [abs_of_nonneg hKS_nonneg, abs_of_nonneg (inv_nonneg.mpr hsq_pos.le)]
    linarith
  have hmeas_mono :
      (P m).real {ω : Ω m | (M₀ + 1) * |(√(m : ℝ))⁻¹| <
        |sSup ((fun τ : ℝ ↦
          |τ - averageCdf (P m) (X m) (sampleEmpiricalQuantile (X m) τ ω)|) ''
            Set.Ioo 0 1)|} ≤
      (P m).real {ω : Ω m | M₀ * |(√(m : ℝ))⁻¹| <
        |sSup (Set.range fun x : ℝ ↦
          |sampleEmpiricalCdf (X m) ω x - averageCdf (P m) (X m) x|)|} := by
    simp only [measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
  exact hmeas_mono.trans (hM₀ m)

end Lemma1Rate

/-! ### 4. Deterministic Lipschitz Bound for `groupPairStat` and Lemma 2 -/

section OracleTightness

private def groupPairTerm {Ω : Type*} {n : ℕ} (I : Finset (Fin n)) (X : Fin n → Ω → ℝ)
    (q : ℝ) (ω : Ω) : ℝ :=
  ((I.card : ℝ) - 1)⁻¹ *
    ∑ l₁ ∈ I, ∑ l₂ ∈ I,
      (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₁ ω) *
        (Set.Ioi q).indicator (1 : ℝ → ℝ) (X l₂ ω)

private lemma groupPairStat_eq_sum_groupPairTerm {Ω : Type*} {n : ℕ}
    (ℐ : Finpartition (Finset.univ : Finset (Fin n))) (X : Fin n → Ω → ℝ) (q : ℝ) (ω : Ω) :
    groupPairStat ℐ X q ω = (n : ℝ)⁻¹ * ∑ I ∈ ℐ.parts, groupPairTerm I X q ω := by
  rw [groupPairStat_def]
  rfl

private lemma abs_groupPairTerm_sub_le {Ω : Type*} {n : ℕ}
    {I : Finset (Fin n)} (hI : 2 ≤ I.card) (X : Fin n → Ω → ℝ) (q₁ q₂ : ℝ) (ω : Ω) :
    |groupPairTerm I X q₁ ω - groupPairTerm I X q₂ ω| ≤
      ∑ i ∈ I,
        |(Set.Iic q₁).indicator (1 : ℝ → ℝ) (X i ω) -
          (Set.Iic q₂).indicator (1 : ℝ → ℝ) (X i ω)| := by
  classical
  let a₁ : Fin n → ℝ := fun l ↦ (Set.Iic q₁).indicator (1 : ℝ → ℝ) (X l ω)
  let a₂ : Fin n → ℝ := fun l ↦ (Set.Iic q₂).indicator (1 : ℝ → ℝ) (X l ω)
  have hm_pos : (0 : ℝ) < (I.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ I.card := by exact_mod_cast hI
    linarith
  have h2m_pos : (0 : ℝ) < 2 * ((I.card : ℝ) - 1) := by positivity
  have hterm : ∀ q : ℝ,
      groupPairTerm I X q ω =
        (2 * ((I.card : ℝ) - 1))⁻¹ * ∑ l₁ ∈ I, ∑ l₂ ∈ I.erase l₁,
          |(Set.Iic q).indicator (1 : ℝ → ℝ) (X l₁ ω) -
            (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₂ ω)| := fun q ↦ by
    dsimp only [groupPairTerm]
    rw [sum_pairs_indicator_eq_half_sum_abs_sub, mul_inv]
    have hdrop :
        (∑ l₁ ∈ I, ∑ l₂ ∈ I,
          |(Set.Iic q).indicator (1 : ℝ → ℝ) (X l₁ ω) -
            (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₂ ω)|) =
          ∑ l₁ ∈ I, ∑ l₂ ∈ I.erase l₁,
            |(Set.Iic q).indicator (1 : ℝ → ℝ) (X l₁ ω) -
              (Set.Iic q).indicator (1 : ℝ → ℝ) (X l₂ ω)| := by
      refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
      rw [← Finset.add_sum_erase I _ hl₁, sub_self, abs_zero, zero_add]
    rw [hdrop]
    ring
  rw [hterm q₁, hterm q₂, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr h2m_pos),
    ← Finset.sum_sub_distrib]
  have hsum_le :
      |∑ l₁ ∈ I, ((∑ l₂ ∈ I.erase l₁, |a₁ l₁ - a₁ l₂|) -
          ∑ l₂ ∈ I.erase l₁, |a₂ l₁ - a₂ l₂|)| ≤
        ∑ l₁ ∈ I, ∑ l₂ ∈ I.erase l₁, (|a₁ l₁ - a₂ l₁| + |a₁ l₂ - a₂ l₂|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l₁ _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l₂ _ ↦ ?_)
    have h1 : |(|a₁ l₁ - a₁ l₂| - |a₂ l₁ - a₂ l₂|)| ≤
        |(a₁ l₁ - a₁ l₂) - (a₂ l₁ - a₂ l₂)| := abs_abs_sub_abs_le _ _
    have h2 : (a₁ l₁ - a₁ l₂) - (a₂ l₁ - a₂ l₂) = (a₁ l₁ - a₂ l₁) - (a₁ l₂ - a₂ l₂) := by ring
    exact h1.trans (h2 ▸ abs_sub _ _)
  have hsum_eval :
      (∑ l₁ ∈ I, ∑ l₂ ∈ I.erase l₁, (|a₁ l₁ - a₂ l₁| + |a₁ l₂ - a₂ l₂|)) =
        2 * ((I.card : ℝ) - 1) * ∑ i ∈ I, |a₁ i - a₂ i| := by
    have hfst :
        (∑ l₁ ∈ I, ∑ _l₂ ∈ I.erase l₁, |a₁ l₁ - a₂ l₁|) =
          ((I.card : ℝ) - 1) * ∑ i ∈ I, |a₁ i - a₂ i| := by
      have hterm1 : ∀ l₁ ∈ I,
          ∑ _l₂ ∈ I.erase l₁, |a₁ l₁ - a₂ l₁| = ((I.card : ℝ) - 1) * |a₁ l₁ - a₂ l₁| :=
        fun l₁ hl₁ ↦ by
          rw [Finset.sum_const, Finset.card_erase_of_mem hl₁, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ I.card), Nat.cast_one]
      rw [Finset.sum_congr rfl hterm1, ← Finset.mul_sum]
    have hsnd :
        (∑ l₁ ∈ I, ∑ l₂ ∈ I.erase l₁, |a₁ l₂ - a₂ l₂|) =
          ((I.card : ℝ) - 1) * ∑ i ∈ I, |a₁ i - a₂ i| := by
      have hterm2 : ∀ l₁ ∈ I,
          ∑ l₂ ∈ I.erase l₁, |a₁ l₂ - a₂ l₂| =
            (∑ l₂ ∈ I, |a₁ l₂ - a₂ l₂|) - |a₁ l₁ - a₂ l₁| := fun l₁ hl₁ ↦ by
        linarith [Finset.add_sum_erase I (fun l₂ ↦ |a₁ l₂ - a₂ l₂|) hl₁]
      rw [Finset.sum_congr rfl hterm2, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    simp_rw [Finset.sum_add_distrib]
    rw [hfst, hsnd]
    ring
  calc (2 * ((I.card : ℝ) - 1))⁻¹ *
        |∑ l₁ ∈ I, ((∑ l₂ ∈ I.erase l₁, |a₁ l₁ - a₁ l₂|) -
          ∑ l₂ ∈ I.erase l₁, |a₂ l₁ - a₂ l₂|)|
      ≤ (2 * ((I.card : ℝ) - 1))⁻¹ *
          ∑ l₁ ∈ I, ∑ l₂ ∈ I.erase l₁, (|a₁ l₁ - a₂ l₁| + |a₁ l₂ - a₂ l₂|) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h2m_pos.le)
    _ = ∑ i ∈ I, |a₁ i - a₂ i| := by
        rw [hsum_eval, inv_mul_cancel_left₀ h2m_pos.ne']

/-- **Deterministic Lipschitz bound for `groupPairStat`** (Section 4, Proof of Lemma 2,
lines 310--322): for any partition $\mathcal{I}$ with group sizes $|I| \ge 2$ and any
thresholds $q_1, q_2 \in \mathbb{R}$,
$$|\mathrm{groupPairStat}(\mathcal{I}, X, q_1) - \mathrm{groupPairStat}(\mathcal{I}, X, q_2)|
\le n^{-1}\sum_{i=1}^n |\mathbf{1}\{X_i \le q_1\} - \mathbf{1}\{X_i \le q_2\}|.$$ -/
theorem abs_groupPairStat_sub_le_sum_abs_indicator {Ω : Type*} {n : ℕ}
    {ℐ : Finpartition (Finset.univ : Finset (Fin n))}
    (hcard : ∀ I ∈ ℐ.parts, 2 ≤ I.card)
    (X : Fin n → Ω → ℝ) (q₁ q₂ : ℝ) (ω : Ω) :
    |groupPairStat ℐ X q₁ ω - groupPairStat ℐ X q₂ ω| ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        |(Set.Iic q₁).indicator (1 : ℝ → ℝ) (X i ω) -
          (Set.Iic q₂).indicator (1 : ℝ → ℝ) (X i ω)| := by
  rw [groupPairStat_eq_sum_groupPairTerm, groupPairStat_eq_sum_groupPairTerm, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum :
      (∑ I ∈ ℐ.parts, |groupPairTerm I X q₁ ω - groupPairTerm I X q₂ ω|) ≤
        ∑ I ∈ ℐ.parts, ∑ i ∈ I,
          |(Set.Iic q₁).indicator (1 : ℝ → ℝ) (X i ω) -
            (Set.Iic q₂).indicator (1 : ℝ → ℝ) (X i ω)| :=
    Finset.sum_le_sum fun I hI ↦ abs_groupPairTerm_sub_le (hcard I hI) X q₁ q₂ ω
  refine hsum.trans_eq ?_
  have huniv : ℐ.parts.biUnion id = (Finset.univ : Finset (Fin n)) := by
    rw [← Finset.sup_eq_biUnion, ℐ.sup_parts]
  conv_rhs => rw [← huniv]
  exact (Finset.sum_biUnion ℐ.supIndep.pairwiseDisjoint).symm

/-- **Deterministic empirical-CDF Lipschitz bound for `groupPairStat`**:
$|\mathrm{groupPairStat}(\mathcal{I}, X, q_1) - \mathrm{groupPairStat}(\mathcal{I}, X, q_2)|
\le |\widehat{F}(q_1) - \widehat{F}(q_2)|$. -/
theorem abs_groupPairStat_sub_le_abs_sampleEmpiricalCdf_sub {Ω : Type*} {n : ℕ}
    {ℐ : Finpartition (Finset.univ : Finset (Fin n))}
    (hcard : ∀ I ∈ ℐ.parts, 2 ≤ I.card)
    (X : Fin n → Ω → ℝ) (q₁ q₂ : ℝ) (ω : Ω) :
    |groupPairStat ℐ X q₁ ω - groupPairStat ℐ X q₂ ω| ≤
      |sampleEmpiricalCdf X ω q₁ - sampleEmpiricalCdf X ω q₂| := by
  refine (abs_groupPairStat_sub_le_sum_abs_indicator hcard X q₁ q₂ ω).trans ?_
  rcases le_total q₁ q₂ with hle | hle
  · have hpt : ∀ i : Fin n,
        |(Set.Iic q₁).indicator (1 : ℝ → ℝ) (X i ω) -
          (Set.Iic q₂).indicator (1 : ℝ → ℝ) (X i ω)| =
        (Set.Iic q₂).indicator (1 : ℝ → ℝ) (X i ω) -
          (Set.Iic q₁).indicator (1 : ℝ → ℝ) (X i ω) := fun i ↦ by
      have hind : (Set.Iic q₁).indicator (1 : ℝ → ℝ) (X i ω) ≤
          (Set.Iic q₂).indicator (1 : ℝ → ℝ) (X i ω) :=
        Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr hle)
          (fun _ ↦ zero_le_one) _
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hind)]
    simp_rw [hpt, Finset.sum_sub_distrib, mul_sub]
    rw [← sampleEmpiricalCdf_def, ← sampleEmpiricalCdf_def, abs_sub_comm]
    exact le_abs_self _
  · have hpt : ∀ i : Fin n,
        |(Set.Iic q₁).indicator (1 : ℝ → ℝ) (X i ω) -
          (Set.Iic q₂).indicator (1 : ℝ → ℝ) (X i ω)| =
        (Set.Iic q₁).indicator (1 : ℝ → ℝ) (X i ω) -
          (Set.Iic q₂).indicator (1 : ℝ → ℝ) (X i ω) := fun i ↦ by
      have hind : (Set.Iic q₂).indicator (1 : ℝ → ℝ) (X i ω) ≤
          (Set.Iic q₁).indicator (1 : ℝ → ℝ) (X i ω) :=
        Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr hle)
          (fun _ ↦ zero_le_one) _
      rw [abs_of_nonneg (sub_nonneg.mpr hind)]
    simp_rw [hpt, Finset.sum_sub_distrib, mul_sub]
    rw [← sampleEmpiricalCdf_def, ← sampleEmpiricalCdf_def]
    exact le_abs_self _

/-- Deterministic comparison between the variance estimator $\widehat{V}(\tau)$ and the oracle
estimator $\widetilde{V}(\tau)$:
$|\widehat{V}(\tau) - \widetilde{V}(\tau)| \le |\widehat{F}(\widehat{Q}(\tau)) -
\widehat{F}(\bar{Q}_n(\tau))|$. -/
theorem abs_estimatedQuantileVar_sub_oracleQuantileVar_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} {ℐ : Finpartition (Finset.univ : Finset (Fin n))}
    (hcard : ∀ I ∈ ℐ.parts, 2 ≤ I.card) (X : Fin n → Ω → ℝ) (τ : ℝ) (ω : Ω) :
    |estimatedQuantileVar ℐ X τ ω - oracleQuantileVar P ℐ X τ ω| ≤
      |sampleEmpiricalCdf X ω (sampleEmpiricalQuantile X τ ω) -
        sampleEmpiricalCdf X ω (averageQuantile P X τ)| := by
  rw [estimatedQuantileVar_def, oracleQuantileVar_def]
  exact abs_groupPairStat_sub_le_abs_sampleEmpiricalCdf_sub hcard X _ _ ω

private lemma abs_oracleQuantileVar_sub_le_diff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} {ℐ : Finpartition (Finset.univ : Finset (Fin n))}
    (hcard : ∀ I ∈ ℐ.parts, 2 ≤ I.card) (X : Fin n → Ω → ℝ)
    {τ δ τ' : ℝ} (hlo : 0 < τ - δ) (hhi : τ + δ < 1) (hτ' : |τ' - τ| < δ) (ω : Ω) :
    |oracleQuantileVar P ℐ X τ' ω - oracleQuantileVar P ℐ X τ ω| ≤
      sampleEmpiricalCdf X ω (averageQuantile P X (τ + δ)) -
        sampleEmpiricalCdf X ω (averageQuantile P X (τ - δ)) := by
  rw [abs_lt] at hτ'
  have hmem_lo : τ - δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hlo, by linarith⟩
  have hmem_hi : τ + δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hhi⟩
  have hmem_τ : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmem_τ' : τ' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmono_q := monotoneOn_averageQuantile P X
  have hmono_F := monotone_sampleEmpiricalCdf X ω
  have h1 := hmono_F (hmono_q hmem_lo hmem_τ' (by linarith))
  have h2 := hmono_F (hmono_q hmem_τ' hmem_hi (by linarith))
  have h3 := hmono_F (hmono_q hmem_lo hmem_τ (by linarith))
  have h4 := hmono_F (hmono_q hmem_τ hmem_hi (by linarith))
  rw [oracleQuantileVar_def, oracleQuantileVar_def]
  refine (abs_groupPairStat_sub_le_abs_sampleEmpiricalCdf_sub hcard X _ _ ω).trans ?_
  rw [abs_le]
  constructor <;> linarith

/-- **Deterministic supremum bound for Lemma 2** (Section 4, lines 324--331):
for every $\tau \in (0, 1)$ and $\delta > 0$ with $[\tau - \delta, \tau + \delta] \subset (0, 1)$,
$$\sup_{|\tau' - \tau| < \delta} |\widetilde{V}(\tau') - \widetilde{V}(\tau)| \le
\widehat{F}(\bar{Q}_n(\tau + \delta)) - \widehat{F}(\bar{Q}_n(\tau - \delta)).$$ -/
theorem sSup_abs_oracleQuantileVar_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} {ℐ : Finpartition (Finset.univ : Finset (Fin n))}
    (hcard : ∀ I ∈ ℐ.parts, 2 ≤ I.card) (X : Fin n → Ω → ℝ)
    {τ δ : ℝ} (hδ : 0 < δ) (hlo : 0 < τ - δ) (hhi : τ + δ < 1) (ω : Ω) :
    sSup ((fun τ' : ℝ ↦
      |oracleQuantileVar P ℐ X τ' ω - oracleQuantileVar P ℐ X τ ω|) ''
        {τ' : ℝ | |τ' - τ| < δ}) ≤
      sampleEmpiricalCdf X ω (averageQuantile P X (τ + δ)) -
        sampleEmpiricalCdf X ω (averageQuantile P X (τ - δ)) := by
  refine csSup_le (Set.Nonempty.image _ ⟨τ, by simpa using hδ⟩) ?_
  rintro _ ⟨τ', hτ', rfl⟩
  exact abs_oracleQuantileVar_sub_le_diff P hcard X hlo hhi hτ' ω

private lemma le_averageQuantile_iff_of_quantile_cdf_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ) (hX : ∀ i, AEMeasurable (X i) P)
    (hcont : Continuous (averageCdf P X)) {x τ' : ℝ}
    (hself : averageQuantile P X (averageCdf P X x) = x) (hτ'0 : 0 < τ') (hτ'1 : τ' < 1) :
    x ≤ averageQuantile P X τ' ↔ averageCdf P X x ≤ τ' := by
  constructor
  · intro hx
    calc averageCdf P X x
        ≤ averageCdf P X (averageQuantile P X τ') := monotone_averageCdf P X hx
      _ = τ' := averageCdf_averageQuantile P X hn hX hcont hτ'0 hτ'1
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact ((lt_averageQuantile_iff P X hn hX hτ'0 hτ'1 x).mpr hlt).le
    · rw [← heq, hself]

/-- The local oscillation supremum
$\omega \mapsto \sup_{|\tau' - \tau| < \delta} |\widetilde{V}(\tau') - \widetilde{V}(\tau)|$
is $P$-a.e. measurable when $\bar{F}_n$ is continuous. -/
theorem aemeasurable_sSup_abs_oracleQuantileVar_sub
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {ℐ : Finpartition (Finset.univ : Finset (Fin n))}
    (hcard : ∀ I ∈ ℐ.parts, 2 ≤ I.card) (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hcont : Continuous (averageCdf P X))
    {τ δ : ℝ} (hδ : 0 < δ) (hlo : 0 < τ - δ) (hhi : τ + δ < 1) :
    AEMeasurable (fun ω ↦
      sSup ((fun τ' : ℝ ↦
        |oracleQuantileVar P ℐ X τ' ω - oracleQuantileVar P ℐ X τ ω|) ''
          {τ' : ℝ | |τ' - τ| < δ})) P := by
  have hXae : ∀ i, AEMeasurable (X i) P := fun i ↦ (hX i).aemeasurable
  let Qδ := {q : ℚ // |(q : ℝ) - τ| < δ}
  have hQδ_nonempty : Nonempty Qδ := by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show τ - δ < τ + δ by linarith)
    exact ⟨⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩⟩
  let g : Ω → ℝ := fun ω ↦
    (⨆ q : Qδ, ENNReal.ofReal
      |oracleQuantileVar P ℐ X (q.1 : ℝ) ω - oracleQuantileVar P ℐ X τ ω|).toReal
  have hg_meas : Measurable g := by
    refine Measurable.ennreal_toReal (Measurable.iSup fun q ↦ ?_)
    exact (continuous_abs.measurable.comp
      ((measurable_oracleQuantileVar P ℐ X hX (q.1 : ℝ)).sub
        (measurable_oracleQuantileVar P ℐ X hX τ))).ennreal_ofReal
  have hae_self : ∀ᵐ ω ∂P, ∀ i : Fin n,
      averageQuantile P X (averageCdf P X (X i ω)) = X i ω :=
    ae_all_iff.mpr fun i ↦ ae_averageQuantile_averageCdf_eq_self P X hn hX i
  refine ⟨g, hg_meas, ?_⟩
  filter_upwards [hae_self] with ω hω
  have hbdd_real :
      BddAbove ((fun τ' : ℝ ↦
        |oracleQuantileVar P ℐ X τ' ω - oracleQuantileVar P ℐ X τ ω|) ''
          {τ' : ℝ | |τ' - τ| < δ}) := by
    refine ⟨sampleEmpiricalCdf X ω (averageQuantile P X (τ + δ)) -
      sampleEmpiricalCdf X ω (averageQuantile P X (τ - δ)), ?_⟩
    rintro _ ⟨τ', hτ', rfl⟩
    exact abs_oracleQuantileVar_sub_le_diff P hcard X hlo hhi hτ' ω
  have himg_eq :
      ((fun τ' : ℝ ↦
        |oracleQuantileVar P ℐ X τ' ω - oracleQuantileVar P ℐ X τ ω|) ''
          {τ' : ℝ | |τ' - τ| < δ}) =
      Set.range (fun q : Qδ ↦
        |oracleQuantileVar P ℐ X (q.1 : ℝ) ω - oracleQuantileVar P ℐ X τ ω|) := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨τ', hτ', rfl⟩
      rw [abs_lt] at hτ'
      let η : Fin n → ℝ := fun i ↦
        if averageCdf P X (X i ω) ≤ τ' then 1 else averageCdf P X (X i ω) - τ'
      have hη_pos : ∀ i : Fin n, 0 < η i := fun i ↦ by
        dsimp only [η]
        split_ifs with h
        · norm_num
        · linarith
      have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
      let ε₀ : ℝ := min (τ + δ - τ') (Finset.univ.inf' huniv_ne η)
      have hε₀_pos : 0 < ε₀ := by
        refine lt_min (by linarith) ?_
        exact (Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ hη_pos i
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show τ' < τ' + ε₀ by linarith)
      have hq_mem : |(q : ℝ) - τ| < δ := by
        rw [abs_lt]
        have hε₀_le : ε₀ ≤ τ + δ - τ' := min_le_left _ _
        constructor <;> linarith
      refine ⟨⟨q, hq_mem⟩, ?_⟩
      have hq_Ioo : 0 < (q : ℝ) ∧ (q : ℝ) < 1 := by
        rw [abs_lt] at hq_mem
        constructor <;> linarith
      have hτ'_Ioo : 0 < τ' ∧ τ' < 1 := ⟨by linarith, by linarith⟩
      have hind_eq : ∀ i : Fin n,
          (X i ω ≤ averageQuantile P X (q : ℝ)) ↔ (X i ω ≤ averageQuantile P X τ') := fun i ↦ by
        rw [le_averageQuantile_iff_of_quantile_cdf_eq P hn X hXae hcont (hω i) hq_Ioo.1 hq_Ioo.2,
          le_averageQuantile_iff_of_quantile_cdf_eq P hn X hXae hcont (hω i) hτ'_Ioo.1 hτ'_Ioo.2]
        by_cases hle : averageCdf P X (X i ω) ≤ τ'
        · exact ⟨fun _ ↦ hle, fun _ ↦ hle.trans hq1.le⟩
        · have hlt : τ' < averageCdf P X (X i ω) := lt_of_not_ge hle
          have hε₀_i : ε₀ ≤ averageCdf P X (X i ω) - τ' := by
            calc ε₀ ≤ Finset.univ.inf' huniv_ne η := min_le_right _ _
              _ ≤ η i := Finset.inf'_le _ (Finset.mem_univ i)
              _ = averageCdf P X (X i ω) - τ' := by
                dsimp only [η]
                exact ite_eq_right_iff.mpr fun h' ↦ (hle h').elim
          have hq_lt : (q : ℝ) < averageCdf P X (X i ω) := by linarith
          exact ⟨fun h ↦ (not_le.mpr hq_lt h).elim, fun h ↦ (hle h).elim⟩
      have hvar_eq : oracleQuantileVar P ℐ X (q : ℝ) ω = oracleQuantileVar P ℐ X τ' ω := by
        rw [oracleQuantileVar_def, oracleQuantileVar_def, groupPairStat_def, groupPairStat_def]
        congr 1
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
        congr 1
        · by_cases h : X l₁ ω ≤ averageQuantile P X τ'
          · rw [Set.indicator_of_mem ((hind_eq l₁).mpr h), Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem (mt (hind_eq l₁).mp h), Set.indicator_of_notMem h]
        · by_cases h : averageQuantile P X τ' < X l₂ ω
          · have h' : averageQuantile P X (q : ℝ) < X l₂ ω :=
              lt_of_not_ge (mt (hind_eq l₂).mp (not_le.mpr h))
            rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
          · have h' : ¬ averageQuantile P X (q : ℝ) < X l₂ ω :=
              not_lt.mpr ((hind_eq l₂).mpr (not_lt.mp h))
            rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
      rw [hvar_eq]
    · rintro ⟨q, rfl⟩
      exact ⟨(q.1 : ℝ), q.2, rfl⟩
  rw [himg_eq]
  have hbdd_range : BddAbove (Set.range fun q : Qδ ↦
      |oracleQuantileVar P ℐ X (q.1 : ℝ) ω - oracleQuantileVar P ℐ X τ ω|) := by
    rwa [← himg_eq]
  have htop : (⨆ q : Qδ, ENNReal.ofReal
      |oracleQuantileVar P ℐ X (q.1 : ℝ) ω - oracleQuantileVar P ℐ X τ ω|) ≠ ⊤ := by
    obtain ⟨B, hB⟩ := hbdd_range
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) (iSup_le fun q ↦ ?_)
    exact ENNReal.ofReal_le_ofReal (hB ⟨q, rfl⟩)
  dsimp only [g]
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    dsimp only
    rw [← ENNReal.toReal_ofReal (abs_nonneg _)]
    exact ENNReal.toReal_mono htop (le_iSup (fun q : Qδ ↦ ENNReal.ofReal
      |oracleQuantileVar P ℐ X (q.1 : ℝ) ω - oracleQuantileVar P ℐ X τ ω|) q)
  · have hsup_nonneg : 0 ≤ sSup (Set.range fun q : Qδ ↦
        |oracleQuantileVar P ℐ X (q.1 : ℝ) ω - oracleQuantileVar P ℐ X τ ω|) := by
      obtain ⟨q₀⟩ := hQδ_nonempty
      exact le_trans (abs_nonneg _) (le_csSup hbdd_range ⟨q₀, rfl⟩)
    rw [← ENNReal.toReal_ofReal hsup_nonneg]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_le fun q ↦ ?_)
    exact ENNReal.ofReal_le_ofReal (le_csSup hbdd_range ⟨q, rfl⟩)

/-- The local oscillation supremum
$\omega \mapsto \sup_{|\tau' - \tau| < \delta} |\widetilde{V}(\tau') - \widetilde{V}(\tau)|$
is $P$-integrable when $\bar{F}_n$ is continuous and every group has size at least $2$. -/
theorem integrable_sSup_abs_oracleQuantileVar_sub
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {ℐ : Finpartition (Finset.univ : Finset (Fin n))}
    (hcard : ∀ I ∈ ℐ.parts, 2 ≤ I.card) (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hcont : Continuous (averageCdf P X))
    {τ δ : ℝ} (hδ : 0 < δ) (hlo : 0 < τ - δ) (hhi : τ + δ < 1) :
    Integrable (fun ω ↦
      sSup ((fun τ' : ℝ ↦
        |oracleQuantileVar P ℐ X τ' ω - oracleQuantileVar P ℐ X τ ω|) ''
          {τ' : ℝ | |τ' - τ| < δ})) P := by
  refine Integrable.of_bound
    (aemeasurable_sSup_abs_oracleQuantileVar_sub P hn hcard X hX hcont hδ hlo
      hhi).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  have hle :
      sSup ((fun τ' : ℝ ↦
        |oracleQuantileVar P ℐ X τ' ω - oracleQuantileVar P ℐ X τ ω|) ''
          {τ' : ℝ | |τ' - τ| < δ}) ≤ 1 := by
    refine (sSup_abs_oracleQuantileVar_sub_le P hcard X hδ hlo hhi ω).trans ?_
    linarith [sampleEmpiricalCdf_le_one X ω (averageQuantile P X (τ + δ)),
      sampleEmpiricalCdf_nonneg X ω (averageQuantile P X (τ - δ))]
  have hge :
      0 ≤ sSup ((fun τ' : ℝ ↦
        |oracleQuantileVar P ℐ X τ' ω - oracleQuantileVar P ℐ X τ ω|) ''
          {τ' : ℝ | |τ' - τ| < δ}) := by
    have hbdd : BddAbove ((fun τ' : ℝ ↦
        |oracleQuantileVar P ℐ X τ' ω - oracleQuantileVar P ℐ X τ ω|) ''
          {τ' : ℝ | |τ' - τ| < δ}) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨τ', hτ', rfl⟩
      refine (abs_oracleQuantileVar_sub_le_diff P hcard X hlo hhi hτ' ω).trans ?_
      linarith [sampleEmpiricalCdf_le_one X ω (averageQuantile P X (τ + δ)),
        sampleEmpiricalCdf_nonneg X ω (averageQuantile P X (τ - δ))]
    have h0 : (0 : ℝ) = |oracleQuantileVar P ℐ X τ ω - oracleQuantileVar P ℐ X τ ω| := by simp
    exact h0 ▸ le_csSup hbdd ⟨τ, by simpa using hδ, rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg hge]
  exact hle

/-- **Lemma 2 (weak bound, , Section 4, lines 293--339)**:
for every $\tau \in (0, 1)$ and $\delta > 0$ with $[\tau - \delta, \tau + \delta] \subset (0, 1)$,
$$E\Bigl[\sup_{|\tau' - \tau| < \delta} |\widetilde{V}(\tau') - \widetilde{V}(\tau)|\Bigr]
\le 2\delta.$$ -/
theorem integral_sSup_abs_oracleQuantileVar_sub_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {ℐ : Finpartition (Finset.univ : Finset (Fin n))}
    (hcard : ∀ I ∈ ℐ.parts, 2 ≤ I.card) (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hcont : Continuous (averageCdf P X))
    {τ δ : ℝ} (hδ : 0 < δ) (hlo : 0 < τ - δ) (hhi : τ + δ < 1) :
    ∫ ω, sSup ((fun τ' : ℝ ↦
      |oracleQuantileVar P ℐ X τ' ω - oracleQuantileVar P ℐ X τ ω|) ''
        {τ' : ℝ | |τ' - τ| < δ}) ∂P ≤ 2 * δ := by
  have hXae : ∀ i, AEMeasurable (X i) P := fun i ↦ (hX i).aemeasurable
  have hint_lhs := integrable_sSup_abs_oracleQuantileVar_sub P hn hcard X hX hcont hδ hlo hhi
  have hint_cdf : ∀ q : ℝ, Integrable (fun ω ↦ sampleEmpiricalCdf X ω q) P := fun q ↦
    Integrable.of_bound (measurable_sampleEmpiricalCdf X hX q).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sampleEmpiricalCdf_nonneg X ω q)]
        exact sampleEmpiricalCdf_le_one X ω q)
  have hint_rhs : Integrable (fun ω ↦
      sampleEmpiricalCdf X ω (averageQuantile P X (τ + δ)) -
        sampleEmpiricalCdf X ω (averageQuantile P X (τ - δ))) P :=
    (hint_cdf _).sub (hint_cdf _)
  calc ∫ ω, sSup ((fun τ' : ℝ ↦
          |oracleQuantileVar P ℐ X τ' ω - oracleQuantileVar P ℐ X τ ω|) ''
            {τ' : ℝ | |τ' - τ| < δ}) ∂P
      ≤ ∫ ω, (sampleEmpiricalCdf X ω (averageQuantile P X (τ + δ)) -
          sampleEmpiricalCdf X ω (averageQuantile P X (τ - δ))) ∂P :=
        integral_mono hint_lhs hint_rhs
          (fun ω ↦ sSup_abs_oracleQuantileVar_sub_le P hcard X hδ hlo hhi ω)
    _ = averageCdf P X (averageQuantile P X (τ + δ)) -
          averageCdf P X (averageQuantile P X (τ - δ)) := by
        rw [integral_sub (hint_cdf _) (hint_cdf _),
          integral_sampleEmpiricalCdf X P hX, integral_sampleEmpiricalCdf X P hX]
    _ = 2 * δ := by
        rw [averageCdf_averageQuantile P X hn hXae hcont (by linarith) hhi,
          averageCdf_averageQuantile P X hn hXae hcont hlo (by linarith)]
        ring

private lemma measureReal_preimage_Ioc_eq_sub_marginalCdf
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (l : Fin n)
    {a b : ℝ} (hab : a ≤ b) :
    P.real (X l ⁻¹' Set.Ioc a b) = marginalCdf P X l b - marginalCdf P X l a := by
  rw [marginalCdf_eq_measureReal P X (hX l).aemeasurable b,
    marginalCdf_eq_measureReal P X (hX l).aemeasurable a]
  have hunion : {ω | X l ω ≤ b} = {ω | X l ω ≤ a} ∪ (X l ⁻¹' Set.Ioc a b) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Set.mem_Ioc]
    constructor
    · intro hb
      rcases le_or_gt (X l ω) a with ha | ha
      · exact Or.inl ha
      · exact Or.inr ⟨ha, hb⟩
    · rintro (ha | ⟨_, hb⟩)
      · exact ha.trans hab
      · exact hb
  have hdisj : Disjoint {ω | X l ω ≤ a} (X l ⁻¹' Set.Ioc a b) := by
    rw [Set.disjoint_left]
    intro ω ha hIoc
    exact not_lt_of_ge ha hIoc.1
  rw [hunion, measureReal_union hdisj (hX l measurableSet_Ioc)]
  ring

/-- **Lemma 2 (strict bound, , Section 4, lines 293--339)**:
under Assumption 1, mutual independence of $X_1, \dots, X_n$ ($n \ge 2$),
and continuity of $\bar{F}_n$, for every $\tau \in (0, 1)$ and $\delta > 0$ with
$[\tau - \delta, \tau + \delta] \subset (0, 1)$,
$$E\Bigl[\sup_{|\tau' - \tau| < \delta} |\widetilde{V}(\tau') - \widetilde{V}(\tau)|\Bigr]
< 2\delta.$$ -/
theorem integral_sSup_abs_oracleQuantileVar_sub_lt
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) (X : Fin n → Ω → ℝ)
    {ℐ : Finpartition (Finset.univ : Finset (Fin n))}
    (hpair : IsPairedHeterogeneousPartition P X ℐ)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hcont : Continuous (averageCdf P X))
    {τ δ : ℝ} (hδ : 0 < δ) (hlo : 0 < τ - δ) (hhi : τ + δ < 1) :
    ∫ ω, sSup ((fun τ' : ℝ ↦
      |oracleQuantileVar P ℐ X τ' ω - oracleQuantileVar P ℐ X τ ω|) ''
        {τ' : ℝ | |τ' - τ| < δ}) ∂P < 2 * δ := by
  classical
  have hn_pos : 0 < n := by omega
  have hXae : ∀ i, AEMeasurable (X i) P := fun i ↦ (hX i).aemeasurable
  let qLo : ℝ := averageQuantile P X (τ - δ)
  let qMid : ℝ := averageQuantile P X τ
  let qHi : ℝ := averageQuantile P X (τ + δ)
  have hmem_lo : τ - δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hlo, by linarith⟩
  have hmem_hi : τ + δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hhi⟩
  have hmem_τ : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hq_lo0 : qLo ≤ qMid := monotoneOn_averageQuantile P X hmem_lo hmem_τ (by linarith)
  have hq_0hi : qMid ≤ qHi := monotoneOn_averageQuantile P X hmem_τ hmem_hi (by linarith)
  have havg_diff : averageCdf P X qHi - averageCdf P X qLo = 2 * δ := by
    dsimp only [qHi, qLo]
    rw [averageCdf_averageQuantile P X hn_pos hXae hcont (by linarith) hhi,
      averageCdf_averageQuantile P X hn_pos hXae hcont hlo (by linarith)]
    ring
  have hex_i₀ : ∃ i₀ : Fin n, 0 < marginalCdf P X i₀ qHi - marginalCdf P X i₀ qLo := by
    by_contra h
    push Not at h
    have hsum_nonpos : ∑ i : Fin n, (marginalCdf P X i qHi - marginalCdf P X i qLo) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ h i
    have hdiff_nonpos : averageCdf P X qHi - averageCdf P X qLo ≤ 0 := by
      rw [averageCdf_apply, averageCdf_apply, ← mul_sub, ← Finset.sum_sub_distrib]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg n)) hsum_nonpos
    linarith
  obtain ⟨i₀, hi₀_pos⟩ := hex_i₀
  have huniv : ℐ.parts.biUnion id = (Finset.univ : Finset (Fin n)) := by
    rw [← Finset.sup_eq_biUnion, ℐ.sup_parts]
  have hi₀_mem : i₀ ∈ ℐ.parts.biUnion id := by rw [huniv]; exact Finset.mem_univ i₀
  obtain ⟨I₀, hI₀, hi₀_in⟩ := Finset.mem_biUnion.mp hi₀_mem
  have hA : ∃ A : Set ℝ, MeasurableSet A ∧
      0 < P.real (X i₀ ⁻¹' A) ∧
      (∀ l ∈ I₀, P.real (X l ⁻¹' A) = P.real (X i₀ ⁻¹' A)) ∧
      (∀ x ∈ A, qLo < x ∧ x ≤ qHi) ∧
      ((∀ x ∈ A, x ≤ qMid) ∨ (∀ x ∈ A, qMid < x)) := by
    have hsplit :
        marginalCdf P X i₀ qHi - marginalCdf P X i₀ qLo =
          (marginalCdf P X i₀ qMid - marginalCdf P X i₀ qLo) +
            (marginalCdf P X i₀ qHi - marginalCdf P X i₀ qMid) := by ring
    have hpos_or : 0 < marginalCdf P X i₀ qMid - marginalCdf P X i₀ qLo ∨
        0 < marginalCdf P X i₀ qHi - marginalCdf P X i₀ qMid := by
      by_contra h
      push Not at h
      linarith
    rcases hpos_or with h1 | h2
    · refine ⟨Set.Ioc qLo qMid, measurableSet_Ioc, ?_, ?_, ?_, Or.inl fun _ hx ↦ hx.2⟩
      · rwa [measureReal_preimage_Ioc_eq_sub_marginalCdf P X hX i₀ hq_lo0]
      · intro l hl
        rw [measureReal_preimage_Ioc_eq_sub_marginalCdf P X hX l hq_lo0,
          measureReal_preimage_Ioc_eq_sub_marginalCdf P X hX i₀ hq_lo0,
          hpair.ident_cdf I₀ hI₀ l hl i₀ hi₀_in]
      · intro x hx
        exact ⟨hx.1, hx.2.trans hq_0hi⟩
    · refine ⟨Set.Ioc qMid qHi, measurableSet_Ioc, ?_, ?_, ?_, Or.inr fun _ hx ↦ hx.1⟩
      · rwa [measureReal_preimage_Ioc_eq_sub_marginalCdf P X hX i₀ hq_0hi]
      · intro l hl
        rw [measureReal_preimage_Ioc_eq_sub_marginalCdf P X hX l hq_0hi,
          measureReal_preimage_Ioc_eq_sub_marginalCdf P X hX i₀ hq_0hi,
          hpair.ident_cdf I₀ hI₀ l hl i₀ hi₀_in]
      · intro x hx
        exact ⟨lt_of_le_of_lt hq_lo0 hx.1, hx.2⟩
  obtain ⟨A, hA_meas, hA_pos, hA_ident, hA_bounds, hA_side⟩ := hA
  let E : Set Ω := ⋂ l ∈ I₀, X l ⁻¹' A
  have hE_meas : MeasurableSet E :=
    MeasurableSet.biInter I₀.countable_toSet fun l _ ↦ hX l hA_meas
  have hE_pos : 0 < P.real E := by
    have hprod : P E = ∏ l ∈ I₀, P (X l ⁻¹' A) :=
      hindep.meas_biInter (S := I₀) (s := fun l ↦ X l ⁻¹' A)
        (fun l _ ↦ ⟨A, hA_meas, rfl⟩)
    rw [measureReal_def, hprod, ENNReal.toReal_prod]
    refine Finset.prod_pos fun l hl ↦ ?_
    change 0 < P.real (X l ⁻¹' A)
    rw [hA_ident l hl]
    exact hA_pos
  have hI₀_card : 2 ≤ I₀.card := hpair.two_le_card I₀ hI₀
  let c : ℝ := (I₀.card : ℝ) / (2 * (n : ℝ))
  have hc_pos : 0 < c := by
    have : (0 : ℝ) < I₀.card := by exact_mod_cast (by omega : 0 < I₀.card)
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    positivity
  have hpt_E : ∀ ω ∈ E,
      sSup ((fun τ' : ℝ ↦
        |oracleQuantileVar P ℐ X τ' ω - oracleQuantileVar P ℐ X τ ω|) ''
          {τ' : ℝ | |τ' - τ| < δ}) ≤
        (sampleEmpiricalCdf X ω qHi - sampleEmpiricalCdf X ω qLo) - c := by
    intro ω hω
    have hω_in : ∀ l ∈ I₀, X l ω ∈ A := fun l hl ↦ by
      have := Set.mem_iInter.mp hω l
      exact Set.mem_iInter.mp this hl
    have hI₀_qMid : groupPairTerm I₀ X qMid ω = 0 := by
      dsimp only [groupPairTerm]
      have hsum0 :
          (∑ l₁ ∈ I₀, ∑ l₂ ∈ I₀,
            (Set.Iic qMid).indicator (1 : ℝ → ℝ) (X l₁ ω) *
              (Set.Ioi qMid).indicator (1 : ℝ → ℝ) (X l₂ ω)) = 0 := by
        refine Finset.sum_eq_zero fun l₁ hl₁ ↦ Finset.sum_eq_zero fun l₂ hl₂ ↦ ?_
        rcases hA_side with hle | hgt
        · have hnot : ¬ qMid < X l₂ ω := not_lt.mpr (hle _ (hω_in l₂ hl₂))
          simp [hnot]
        · have hnot : ¬ X l₁ ω ≤ qMid := not_le.mpr (hgt _ (hω_in l₁ hl₁))
          simp [hnot]
      rw [hsum0, mul_zero]
    have hI₀_bound : ∀ q : ℝ, |groupPairTerm I₀ X q ω - groupPairTerm I₀ X qMid ω| ≤
        (I₀.card : ℝ) / 2 := fun q ↦ by
      rw [hI₀_qMid, sub_zero]
      dsimp only [groupPairTerm]
      rw [sum_pairs_indicator_eq_groupSublevelCount_mul]
      set M : ℝ := groupSublevelCount I₀ X q ω
      have hM_nonneg : 0 ≤ M := by
        dsimp only [M]; rw [groupSublevelCount_def]
        exact Finset.sum_nonneg fun l _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have hM_le : M ≤ I₀.card := by
        dsimp only [M]; rw [groupSublevelCount_def]
        calc ∑ l ∈ I₀, (Set.Iic q).indicator (1 : ℝ → ℝ) (X l ω)
            ≤ ∑ _l ∈ I₀, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦ by
              by_cases h : X l ω ≤ q <;> simp [h]
          _ = I₀.card := by simp
      have hm2 : (2 : ℝ) ≤ I₀.card := by exact_mod_cast hI₀_card
      have hm1_pos : (0 : ℝ) < (I₀.card : ℝ) - 1 := by linarith
      have hnonneg : 0 ≤ ((I₀.card : ℝ) - 1)⁻¹ * (M * ((I₀.card : ℝ) - M)) :=
        mul_nonneg (inv_nonneg.mpr hm1_pos.le) (mul_nonneg hM_nonneg (sub_nonneg.mpr hM_le))
      rw [abs_of_nonneg hnonneg, inv_mul_le_iff₀ hm1_pos]
      nlinarith [sq_nonneg (M - (I₀.card : ℝ) / 2)]
    have hI₀_diff :
        (∑ l ∈ I₀, ((Set.Iic qHi).indicator (1 : ℝ → ℝ) (X l ω) -
          (Set.Iic qLo).indicator (1 : ℝ → ℝ) (X l ω))) = (I₀.card : ℝ) := by
      have hterm : ∀ l ∈ I₀,
          (Set.Iic qHi).indicator (1 : ℝ → ℝ) (X l ω) -
            (Set.Iic qLo).indicator (1 : ℝ → ℝ) (X l ω) = 1 := fun l hl ↦ by
        obtain ⟨h1, h2⟩ := hA_bounds _ (hω_in l hl)
        have hnot : ¬ X l ω ≤ qLo := not_le.mpr h1
        simp [h2, hnot]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine csSup_le (Set.Nonempty.image _ ⟨τ, by simpa using hδ⟩) ?_
    rintro _ ⟨τ', hτ', rfl⟩
    simp only [Set.mem_ofPred_eq, abs_lt] at hτ'
    have hmem_τ' : τ' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hq_lo_τ' : qLo ≤ averageQuantile P X τ' :=
      monotoneOn_averageQuantile P X hmem_lo hmem_τ' (by linarith)
    have hq_τ'_hi : averageQuantile P X τ' ≤ qHi :=
      monotoneOn_averageQuantile P X hmem_τ' hmem_hi (by linarith)
    dsimp only
    rw [oracleQuantileVar_def, oracleQuantileVar_def,
      groupPairStat_eq_sum_groupPairTerm, groupPairStat_eq_sum_groupPairTerm,
      ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
      ← Finset.sum_sub_distrib]
    have hsum_split :
        |∑ I ∈ ℐ.parts, (groupPairTerm I X (averageQuantile P X τ') ω -
            groupPairTerm I X qMid ω)| ≤
          (∑ I ∈ ℐ.parts, ∑ l ∈ I,
            ((Set.Iic qHi).indicator (1 : ℝ → ℝ) (X l ω) -
              (Set.Iic qLo).indicator (1 : ℝ → ℝ) (X l ω))) - (I₀.card : ℝ) / 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← Finset.add_sum_erase _ _ hI₀]
      conv_rhs => rw [← Finset.add_sum_erase _ _ hI₀]
      have hrest :
          (∑ I ∈ ℐ.parts.erase I₀,
            |groupPairTerm I X (averageQuantile P X τ') ω - groupPairTerm I X qMid ω|) ≤
          ∑ I ∈ ℐ.parts.erase I₀, ∑ l ∈ I,
            ((Set.Iic qHi).indicator (1 : ℝ → ℝ) (X l ω) -
              (Set.Iic qLo).indicator (1 : ℝ → ℝ) (X l ω)) := by
        refine Finset.sum_le_sum fun I hI ↦ ?_
        refine (abs_groupPairTerm_sub_le (hpair.two_le_card I (Finset.mem_of_mem_erase hI))
          X _ _ ω).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        have ha1 : (Set.Iic qLo).indicator (1 : ℝ → ℝ) (X l ω) ≤
            (Set.Iic (averageQuantile P X τ')).indicator (1 : ℝ → ℝ) (X l ω) :=
          Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr hq_lo_τ')
            (fun _ ↦ zero_le_one) (X l ω)
        have ha2 : (Set.Iic (averageQuantile P X τ')).indicator (1 : ℝ → ℝ) (X l ω) ≤
            (Set.Iic qHi).indicator (1 : ℝ → ℝ) (X l ω) :=
          Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr hq_τ'_hi)
            (fun _ ↦ zero_le_one) (X l ω)
        have hb1 : (Set.Iic qLo).indicator (1 : ℝ → ℝ) (X l ω) ≤
            (Set.Iic qMid).indicator (1 : ℝ → ℝ) (X l ω) :=
          Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr hq_lo0)
            (fun _ ↦ zero_le_one) (X l ω)
        have hb2 : (Set.Iic qMid).indicator (1 : ℝ → ℝ) (X l ω) ≤
            (Set.Iic qHi).indicator (1 : ℝ → ℝ) (X l ω) :=
          Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr hq_0hi)
            (fun _ ↦ zero_le_one) (X l ω)
        rw [abs_le]
        constructor <;> linarith
      have hfirst := hI₀_bound (averageQuantile P X τ')
      linarith [hI₀_diff]
    have htotal :
        (n : ℝ)⁻¹ * ∑ I ∈ ℐ.parts, ∑ l ∈ I,
          ((Set.Iic qHi).indicator (1 : ℝ → ℝ) (X l ω) -
            (Set.Iic qLo).indicator (1 : ℝ → ℝ) (X l ω)) =
        sampleEmpiricalCdf X ω qHi - sampleEmpiricalCdf X ω qLo := by
      have hpart_sum :
          (∑ I ∈ ℐ.parts, ∑ l ∈ I,
            ((Set.Iic qHi).indicator (1 : ℝ → ℝ) (X l ω) -
              (Set.Iic qLo).indicator (1 : ℝ → ℝ) (X l ω))) =
          ∑ l : Fin n,
            ((Set.Iic qHi).indicator (1 : ℝ → ℝ) (X l ω) -
              (Set.Iic qLo).indicator (1 : ℝ → ℝ) (X l ω)) := by
        conv_rhs => rw [← huniv]
        exact (Finset.sum_biUnion ℐ.supIndep.pairwiseDisjoint).symm
      rw [hpart_sum, Finset.sum_sub_distrib, mul_sub, ← sampleEmpiricalCdf_def,
        ← sampleEmpiricalCdf_def]
    calc (n : ℝ)⁻¹ * |∑ I ∈ ℐ.parts, (groupPairTerm I X (averageQuantile P X τ') ω -
            groupPairTerm I X qMid ω)|
        ≤ (n : ℝ)⁻¹ * ((∑ I ∈ ℐ.parts, ∑ l ∈ I,
            ((Set.Iic qHi).indicator (1 : ℝ → ℝ) (X l ω) -
              (Set.Iic qLo).indicator (1 : ℝ → ℝ) (X l ω))) - (I₀.card : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hsum_split (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = (sampleEmpiricalCdf X ω qHi - sampleEmpiricalCdf X ω qLo) - c := by
          rw [mul_sub, htotal]
          dsimp only [c]
          ring
  have hpt_all : ∀ ω : Ω,
      sSup ((fun τ' : ℝ ↦
        |oracleQuantileVar P ℐ X τ' ω - oracleQuantileVar P ℐ X τ ω|) ''
          {τ' : ℝ | |τ' - τ| < δ}) ≤
        (sampleEmpiricalCdf X ω qHi - sampleEmpiricalCdf X ω qLo) -
          E.indicator (fun _ ↦ c) ω := fun ω ↦ by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      exact hpt_E ω hω
    · rw [Set.indicator_of_notMem hω, sub_zero]
      exact sSup_abs_oracleQuantileVar_sub_le P hpair.two_le_card X hδ hlo hhi ω
  have hint_lhs := integrable_sSup_abs_oracleQuantileVar_sub P hn_pos hpair.two_le_card X
    hX hcont hδ hlo hhi
  have hint_cdf : ∀ q : ℝ, Integrable (fun ω ↦ sampleEmpiricalCdf X ω q) P := fun q ↦
    Integrable.of_bound (measurable_sampleEmpiricalCdf X hX q).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sampleEmpiricalCdf_nonneg X ω q)]
        exact sampleEmpiricalCdf_le_one X ω q)
  have hint_diff : Integrable (fun ω ↦
      sampleEmpiricalCdf X ω qHi - sampleEmpiricalCdf X ω qLo) P :=
    (hint_cdf qHi).sub (hint_cdf qLo)
  have hint_ind : Integrable (E.indicator (fun _ ↦ c)) P :=
    (integrable_const c).indicator hE_meas
  have hint_rhs : Integrable (fun ω ↦
      (sampleEmpiricalCdf X ω qHi - sampleEmpiricalCdf X ω qLo) -
        E.indicator (fun _ ↦ c) ω) P :=
    hint_diff.sub hint_ind
  have hle_int :
      ∫ ω, sSup ((fun τ' : ℝ ↦
        |oracleQuantileVar P ℐ X τ' ω - oracleQuantileVar P ℐ X τ ω|) ''
          {τ' : ℝ | |τ' - τ| < δ}) ∂P ≤ 2 * δ - P.real E * c := by
    calc ∫ ω, sSup ((fun τ' : ℝ ↦
            |oracleQuantileVar P ℐ X τ' ω - oracleQuantileVar P ℐ X τ ω|) ''
              {τ' : ℝ | |τ' - τ| < δ}) ∂P
        ≤ ∫ ω, ((sampleEmpiricalCdf X ω qHi - sampleEmpiricalCdf X ω qLo) -
            E.indicator (fun _ ↦ c) ω) ∂P :=
          integral_mono hint_lhs hint_rhs hpt_all
      _ = (averageCdf P X qHi - averageCdf P X qLo) - P.real E * c := by
          rw [integral_sub hint_diff hint_ind,
            integral_sub (hint_cdf qHi) (hint_cdf qLo),
            integral_sampleEmpiricalCdf X P hX, integral_sampleEmpiricalCdf X P hX,
            integral_indicator_const c hE_meas, smul_eq_mul]
      _ = 2 * δ - P.real E * c := by rw [havg_diff]
  linarith [mul_pos hE_pos hc_pos]

end OracleTightness

end Papers.arxiv_2601_17302
