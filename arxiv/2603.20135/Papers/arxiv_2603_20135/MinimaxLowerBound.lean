module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar,
   "Classifier-Based Nonparametric Sequential Hypothesis Testing", arXiv:2603.20135 (v1),
   https://arxiv.org/abs/2603.20135v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20135.MinimaxStepOne

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys

/-!
# Le Cam Two-Point Method and Minimax Tail-Error Lower Bound

Le Cam's two-point expectation inequalities, Bretagnolle–Huber total-variation contraction, joint
offline training dataset KL tensorization, and the minimax stopping tail-error lower bounds from
Section 3.2.2 (Theorem 3.12) and Step 2 of Appendix F of Chia-Yu Hsu and Shubhanshu Shekhar,
*Classifier-Based Nonparametric Sequential Hypothesis Testing* (`arXiv:2603.20135v1`), proved under
standard Lean axioms.

## Main declarations

* Le Cam two-point expectation inequalities and Bretagnolle–Huber bound:
  `Papers.arxiv_2603_20135.leCam_two_point_max_integral_ge_tv`,
  `Papers.arxiv_2603_20135.probTvDist_le_one_sub_half_exp_neg_toReal_klDiv`,
  `Papers.arxiv_2603_20135.leCam_two_point_max_integral_ge_kl`.
* Joint offline training dataset KL tensorization:
  `Papers.arxiv_2603_20135.klDiv_offlineMeasure_eq_mul_sum`,
  `Papers.arxiv_2603_20135.klDiv_offlineMeasure_ne_top`,
  `Papers.arxiv_2603_20135.toReal_klDiv_offlineMeasure_eq_mul_sum`.
* Two-point minimax suboptimality and tail-error lower bounds:
  `Papers.arxiv_2603_20135.twoPoint_max_expected_suboptimality_ge`,
  `Papers.arxiv_2603_20135.minimaxTailError_twoPoint_pos_and_log_ge`,
  `Papers.arxiv_2603_20135.minimaxTailError_log_ge`,
  `Papers.arxiv_2603_20135.minimaxTailError_distinguishableSet_log_ge`.

## Source correspondence

* Section 3.2.2, Theorem 3.12:
  `minimaxTailError_log_ge`, `minimaxTailError_distinguishableSet_log_ge`.
* Appendix F Step 2: `leCam_two_point_max_integral_ge_tv`,
  `probTvDist_le_one_sub_half_exp_neg_toReal_klDiv`, `leCam_two_point_max_integral_ge_kl`,
  `klDiv_offlineMeasure_eq_mul_sum`, `toReal_klDiv_offlineMeasure_eq_mul_sum`,
  `twoPoint_max_expected_suboptimality_ge`, `minimaxTailError_twoPoint_pos_and_log_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_20135

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal Topology BigOperators

/-! ### Le Cam's two-point expectation method and Bretagnolle–Huber contraction -/

section LeCamTwoPoint
variable {𝒯 : Type*} [MeasurableSpace 𝒯]

/-- **Le Cam's two-point expectation inequality (total-variation form)**: for probability measures
`Q₀, Q₁` and integrable nonnegative functions `f₀, f₁` satisfying `∀ T, R ≤ f₀ T + f₁ T` (`0 ≤ R`),
$\max(\mathbb{E}_{Q_0}[f_0], \mathbb{E}_{Q_1}[f_1]) \ge \frac{R}{2}(1 - \mathrm{TV}(Q_0, Q_1))$. -/
theorem leCam_two_point_max_integral_ge_tv (Q₀ Q₁ : Measure 𝒯)
    [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁] {f₀ f₁ : 𝒯 → ℝ}
    (hf₀_int : Integrable f₀ Q₀) (hf₁_int : Integrable f₁ Q₁)
    (hf₀_nn : ∀ T, 0 ≤ f₀ T) (hf₁_nn : ∀ T, 0 ≤ f₁ T)
    {R : ℝ} (hR : 0 ≤ R) (hsum : ∀ T, R ≤ f₀ T + f₁ T) :
    (R / 2) * (1 - probTvDist Q₀ Q₁) ≤ max (∫ T, f₀ T ∂Q₀) (∫ T, f₁ T ∂Q₁) := by
  let μ := Q₀ + Q₁
  have hQ₀ : Q₀ ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right Q₁
  have hQ₁ : Q₁ ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' Q₀
  let ρ₀ : 𝒯 → ℝ := fun T ↦ (Q₀.rnDeriv μ T).toReal
  let ρ₁ : 𝒯 → ℝ := fun T ↦ (Q₁.rnDeriv μ T).toReal
  have hmin_int : Integrable (fun T ↦ min (ρ₀ T) (ρ₁ T)) μ :=
    (Measure.integrable_toReal_rnDeriv (μ := Q₀)).inf (Measure.integrable_toReal_rnDeriv (μ := Q₁))
  let S : Set 𝒯 := {T | Q₀.rnDeriv μ T ≤ Q₁.rnDeriv μ T}
  have hS : MeasurableSet S := measurableSet_le (Q₀.measurable_rnDeriv μ) (Q₁.measurable_rnDeriv μ)
  have hS_int : ∫ T in S, min (ρ₀ T) (ρ₁ T) ∂μ = Q₀.real S := by
    rw [← Measure.setIntegral_toReal_rnDeriv hQ₀ S]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae (Q₁.rnDeriv_ne_top μ)] with _ hTS htop
    exact min_eq_left (ENNReal.toReal_mono htop hTS)
  have hSc_int : ∫ T in Sᶜ, min (ρ₀ T) (ρ₁ T) ∂μ = Q₁.real Sᶜ := by
    rw [← Measure.setIntegral_toReal_rnDeriv hQ₁ Sᶜ]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hS.compl, ae_restrict_of_ae (Q₀.rnDeriv_ne_top μ)]
      with _ hTSc htop
    exact min_eq_right (ENNReal.toReal_mono htop (le_of_not_ge hTSc))
  have hmin_ge : 1 - probTvDist Q₀ Q₁ ≤ ∫ T, min (ρ₀ T) (ρ₁ T) ∂μ := by
    rw [← integral_add_compl hS hmin_int, hS_int, hSc_int, probReal_compl_eq_one_sub hS]
    linarith [(abs_le.mp (abs_measureReal_sub_le_probTvDist Q₀ Q₁ hS)).1]
  have hρf₀_int := (integrable_toReal_rnDeriv_mul_iff hQ₀).mpr hf₀_int
  have hρf₁_int := (integrable_toReal_rnDeriv_mul_iff hQ₁).mpr hf₁_int
  have hpt (T : 𝒯) : R * min (ρ₀ T) (ρ₁ T) ≤ ρ₀ T * f₀ T + ρ₁ T * f₁ T := by
    have hm0 : 0 ≤ min (ρ₀ T) (ρ₁ T) := le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    linarith [mul_le_mul_of_nonneg_right (hsum T) hm0,
      mul_le_mul_of_nonneg_right (min_le_left (ρ₀ T) (ρ₁ T)) (hf₀_nn T),
      mul_le_mul_of_nonneg_right (min_le_right (ρ₀ T) (ρ₁ T)) (hf₁_nn T)]
  have hsum_int : R * ∫ T, min (ρ₀ T) (ρ₁ T) ∂μ ≤ (∫ T, f₀ T ∂Q₀) + ∫ T, f₁ T ∂Q₁ := by
    rw [← integral_const_mul, ← integral_toReal_rnDeriv_mul hQ₀,
      ← integral_toReal_rnDeriv_mul hQ₁, ← integral_add hρf₀_int hρf₁_int]
    exact integral_mono (hmin_int.const_mul R) (hρf₀_int.add hρf₁_int) hpt
  linarith [mul_le_mul_of_nonneg_left hmin_ge hR,
    le_max_left (∫ T, f₀ T ∂Q₀) (∫ T, f₁ T ∂Q₁), le_max_right (∫ T, f₀ T ∂Q₀) (∫ T, f₁ T ∂Q₁)]

/-- **Bretagnolle–Huber exponential total-variation bound**: for probability measures `Q₀, Q₁` with
`klDiv Q₀ Q₁ ≠ ⊤`, $\mathrm{TV}(Q_0, Q_1) \le 1 - \frac{1}{2} \exp(-D(Q_0 \Vert Q_1))$. -/
theorem probTvDist_le_one_sub_half_exp_neg_toReal_klDiv {Q₀ Q₁ : Measure 𝒯}
    [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁] (hkl : klDiv Q₀ Q₁ ≠ ⊤) :
    probTvDist Q₀ Q₁ ≤ 1 - (1 / 2 : ℝ) * Real.exp (-(klDiv Q₀ Q₁).toReal) := by
  set z := Real.exp (-(klDiv Q₀ Q₁).toReal)
  have hz_le1 : z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
  have hbh := tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv hkl
  exact le_of_sq_le_sq (by rw [probTvDist_def]; nlinarith [sq_nonneg z]) (by linarith)

/-- **Le Cam's two-point expectation inequality (Kullback–Leibler form)**: whenever
`klDiv Q₀ Q₁ ≠ ⊤`, $\max(\mathbb{E}_{Q_0}[f_0], \mathbb{E}_{Q_1}[f_1]) \ge
\frac{R}{4} \exp(-D(Q_0 \Vert Q_1))$. -/
theorem leCam_two_point_max_integral_ge_kl {Q₀ Q₁ : Measure 𝒯}
    [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁] (hkl : klDiv Q₀ Q₁ ≠ ⊤)
    {f₀ f₁ : 𝒯 → ℝ} (hf₀_int : Integrable f₀ Q₀) (hf₁_int : Integrable f₁ Q₁)
    (hf₀_nn : ∀ T, 0 ≤ f₀ T) (hf₁_nn : ∀ T, 0 ≤ f₁ T)
    {R : ℝ} (hR : 0 ≤ R) (hsum : ∀ T, R ≤ f₀ T + f₁ T) :
    (R / 4) * Real.exp (-(klDiv Q₀ Q₁).toReal) ≤ max (∫ T, f₀ T ∂Q₀) (∫ T, f₁ T ∂Q₁) := by
  have htv := leCam_two_point_max_integral_ge_tv Q₀ Q₁ hf₀_int hf₁_int hf₀_nn hf₁_nn hR hsum
  have hbh := probTvDist_le_one_sub_half_exp_neg_toReal_klDiv hkl
  linarith [mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) * Real.exp (-(klDiv Q₀ Q₁).toReal) ≤
    1 - probTvDist Q₀ Q₁ by linarith) (div_nonneg hR zero_le_two)]
end LeCamTwoPoint

/-! ### Offline training dataset KL tensorization and minimax tail-error lower bounds -/

section OfflineTensorization
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}

/-- Exact product tensorization of `klDiv` across the joint offline training dataset measure:
$D(\bigotimes_{i=0}^L P_{0, i}^{\otimes N} \Vert \bigotimes_{i=0}^L P_{1, i}^{\otimes N}) =
N \sum_{i=0}^L D(P_{0, i} \Vert P_{1, i})$. -/
theorem klDiv_offlineMeasure_eq_mul_sum (P₀ P₁ : Fin (L + 1) → Measure 𝒳) (N : ℕ)
    [∀ i, IsProbabilityMeasure (P₀ i)] [∀ i, IsProbabilityMeasure (P₁ i)] :
    klDiv (offlineMeasure P₀ N) (offlineMeasure P₁ N) =
      (N : ℝ≥0∞) * ∑ i : Fin (L + 1), klDiv (P₀ i) (P₁ i) := by
  rw [offlineMeasure_def, offlineMeasure_def, klDiv_pi_eq_sum]
  simp_rw [klDiv_pi_const, Fintype.card_fin]; rw [Finset.mul_sum]

/-- Finiteness of coordinatewise KL divergences implies finiteness of `klDiv` between
`offlineMeasure P₀ N` and `offlineMeasure P₁ N`. -/
theorem klDiv_offlineMeasure_ne_top {P₀ P₁ : Fin (L + 1) → Measure 𝒳} {N : ℕ}
    [∀ i, IsProbabilityMeasure (P₀ i)] [∀ i, IsProbabilityMeasure (P₁ i)]
    (hfin : ∀ i, klDiv (P₀ i) (P₁ i) ≠ ⊤) :
    klDiv (offlineMeasure P₀ N) (offlineMeasure P₁ N) ≠ ⊤ :=
  klDiv_offlineMeasure_eq_mul_sum P₀ P₁ N ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top N)
    (ENNReal.sum_ne_top.mpr fun i _ ↦ hfin i)

/-- Real-valued product tensorization of `klDiv` for `offlineMeasure`: when every coordinate
divergence is finite, `(klDiv (offlineMeasure P₀ N) (offlineMeasure P₁ N)).toReal =
N * ∑ i, (klDiv (P₀ i) (P₁ i)).toReal`. -/
theorem toReal_klDiv_offlineMeasure_eq_mul_sum {P₀ P₁ : Fin (L + 1) → Measure 𝒳} (N : ℕ)
    [∀ i, IsProbabilityMeasure (P₀ i)] [∀ i, IsProbabilityMeasure (P₁ i)]
    (hfin : ∀ i, klDiv (P₀ i) (P₁ i) ≠ ⊤) :
    (klDiv (offlineMeasure P₀ N) (offlineMeasure P₁ N)).toReal =
      (N : ℝ) * ∑ i : Fin (L + 1), (klDiv (P₀ i) (P₁ i)).toReal := by
  rw [klDiv_offlineMeasure_eq_mul_sum, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ ↦ hfin i]
end OfflineTensorization

section MinimaxTheorems
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L N : ℕ}

private lemma integrable_and_integral_suboptimality (𝒢 : Set (𝒳 → Fin (L + 1)))
    (P : Fin (L + 1) → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)]
    {φ : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)}
    (hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ φ p.1 p.2))
    {θ : Fin (L + 1)} (hkl : klDiv (P 0) (P θ) ≠ ⊤) :
    Integrable (fun T ↦ classifierKLSuboptimality 𝒢 P θ (φ T)) (offlineMeasure P N) ∧
      ∫ T, classifierKLSuboptimality 𝒢 P θ (φ T) ∂(offlineMeasure P N) = optimalClassifierKL 𝒢 P θ -
        ∫ T, (klDiv (confusionMeasure P (φ T) 0) (confusionMeasure P (φ T) θ)).toReal
          ∂(offlineMeasure P N) := by
  have hd_int := integrable_toReal_klDiv_confusionMeasure P hφ hkl
  rw [funext fun T ↦ classifierKLSuboptimality_def 𝒢 P θ (φ T)]
  refine ⟨(integrable_const _).sub hd_int, ?_⟩
  rw [integral_sub (integrable_const _) hd_int, integral_const, probReal_univ, one_smul]

/-- **Two-point minimax suboptimality lower bound**: for any jointly measurable learning policy
$\phi$ valued in a measurable class $\mathcal{G}$, the maximum expected KL suboptimality across
`P₀` and `P₁` satisfies both the total-variation Le Cam bound and the tensorized exponential KL
bound. -/
theorem twoPoint_max_expected_suboptimality_ge {𝒢 : Set (𝒳 → Fin (L + 1))}
    (h𝒢 : ∀ g ∈ 𝒢, Measurable g) (P₀ P₁ : Fin (L + 1) → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P₀ i)] [∀ i, IsProbabilityMeasure (P₁ i)]
    {φ : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)} (hφ𝒢 : ∀ T, φ T ∈ 𝒢)
    (hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ φ p.1 p.2))
    {θ : Fin (L + 1)} (hkl_env : ∀ i, klDiv (P₀ i) (P₁ i) ≠ ⊤)
    (hkl₀ : klDiv (P₀ 0) (P₀ θ) ≠ ⊤) (hkl₁ : klDiv (P₁ 0) (P₁ θ) ≠ ⊤) :
    (twoPointCapacityGap 𝒢 P₀ P₁ θ / 2) *
        (1 - probTvDist (offlineMeasure P₀ N) (offlineMeasure P₁ N)) ≤
      max (∫ T, classifierKLSuboptimality 𝒢 P₀ θ (φ T) ∂(offlineMeasure P₀ N))
        (∫ T, classifierKLSuboptimality 𝒢 P₁ θ (φ T) ∂(offlineMeasure P₁ N)) ∧
    (twoPointCapacityGap 𝒢 P₀ P₁ θ / 4) *
        Real.exp (-(N : ℝ) * ∑ i : Fin (L + 1), (klDiv (P₀ i) (P₁ i)).toReal) ≤
      max (∫ T, classifierKLSuboptimality 𝒢 P₀ θ (φ T) ∂(offlineMeasure P₀ N))
        (∫ T, classifierKLSuboptimality 𝒢 P₁ θ (φ T) ∂(offlineMeasure P₁ N)) := by
  have hf₀ := (integrable_and_integral_suboptimality 𝒢 P₀ hφ hkl₀).1
  have hf₁ := (integrable_and_integral_suboptimality 𝒢 P₁ hφ hkl₁).1
  have hnn₀ (T) := classifierKLSuboptimality_nonneg h𝒢 hkl₀ (hφ𝒢 T)
  have hnn₁ (T) := classifierKLSuboptimality_nonneg h𝒢 hkl₁ (hφ𝒢 T)
  have hR := twoPointCapacityGap_nonneg h𝒢 hkl₀ hkl₁
  have hsum (T) := twoPointCapacityGap_le_add_suboptimality h𝒢 hkl₀ hkl₁ (hφ𝒢 T)
  refine ⟨leCam_two_point_max_integral_ge_tv _ _ hf₀ hf₁ hnn₀ hnn₁ hR hsum, ?_⟩
  have hkl_le := leCam_two_point_max_integral_ge_kl
    (klDiv_offlineMeasure_ne_top (N := N) hkl_env) hf₀ hf₁ hnn₀ hnn₁ hR hsum
  rwa [toReal_klDiv_offlineMeasure_eq_mul_sum N hkl_env, ← neg_mul] at hkl_le

/-- **General two-point minimax tail-error lower bound** in terms of optimal pushforward KL
divergences $D^*(\mathbf{P}_0), D^*(\mathbf{P}_1)$ and `twoPointCapacityGap 𝒢 P₀ P₁ θ`. -/
theorem minimaxTailError_twoPoint_pos_and_log_ge
    {𝒢 : Set (𝒳 → Fin (L + 1))} {Pset : Set (Fin (L + 1) → Measure 𝒳)}
    {P₀ P₁ : Fin (L + 1) → Measure 𝒳} {α : ℝ} {θ : Fin (L + 1)} (n : ℕ)
    (h𝒢 : ∀ g ∈ 𝒢, Measurable g) (hP₀ : P₀ ∈ Pset) (hP₁ : P₁ ∈ Pset)
    (hprob : ∀ Q ∈ Pset, ∀ i, IsProbabilityMeasure (Q i))
    (hne : (uniformlyAchievableTests (N := N) 𝒢 Pset α).Nonempty)
    (hα : α ∈ Set.Ioo 0 1) (hkl_env : ∀ i, klDiv (P₀ i) (P₁ i) ≠ ⊤)
    (hkl₀ : klDiv (P₀ 0) (P₀ θ) ≠ ⊤) (hkl₁ : klDiv (P₁ 0) (P₁ θ) ≠ ⊤) :
    0 < minimaxTailError (N := N) 𝒢 Pset α θ n ∧ -(1 / (1 - α)) * ((n : ℝ) *
      (max (optimalClassifierKL 𝒢 P₀ θ) (optimalClassifierKL 𝒢 P₁ θ) -
        (twoPointCapacityGap 𝒢 P₀ P₁ θ / 4) *
          Real.exp (-(N : ℝ) * ∑ i : Fin (L + 1), (klDiv (P₀ i) (P₁ i)).toReal)) + Real.log 2) ≤
      Real.log (minimaxTailError (N := N) 𝒢 Pset α θ n) := by
  have := hprob P₀ hP₀; have := hprob P₁ hP₁
  set C := max (optimalClassifierKL 𝒢 P₀ θ) (optimalClassifierKL 𝒢 P₁ θ) -
    (twoPointCapacityGap 𝒢 P₀ P₁ θ / 4) *
      Real.exp (-(N : ℝ) * ∑ i : Fin (L + 1), (klDiv (P₀ i) (P₁ i)).toReal)
  set E := -(1 / (1 - α)) * ((n : ℝ) * C + Real.log 2)
  have h1mα : 0 ≤ 1 / (1 - α) := (one_div_pos.mpr (sub_pos.mpr hα.2)).le
  have hπ_bound : ∀ π ∈ uniformlyAchievableTests (N := N) 𝒢 Pset α, Real.exp E ≤
      sSup ((fun Q ↦ (offlineOnlineMeasure Q N θ).real {ω | (n : WithTop ℕ) < π.2 ω}) '' Pset) := by
    intro π hπ_mem
    obtain ⟨hπ, hπ_lev⟩ := mem_uniformlyAchievableTests_iff.mp hπ_mem
    obtain ⟨hπ𝒢, hφ, _⟩ := isClassifierSeqTest_iff.mp hπ
    let tail (Q : Fin (L + 1) → Measure 𝒳) :=
      (offlineOnlineMeasure Q N θ).real {ω | (n : WithTop ℕ) < π.2 ω}
    have hbdd : BddAbove (tail '' Pset) := ⟨1, by
      rintro _ ⟨Q, hQ, rfl⟩; have := hprob Q hQ
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    have hbranch (Q) (hQ : Q ∈ Pset) (hklQ : klDiv (Q 0) (Q θ) ≠ ⊤)
        (hd_le : ∫ T, (klDiv (confusionMeasure Q (π.1 T) 0)
          (confusionMeasure Q (π.1 T) θ)).toReal ∂(offlineMeasure Q N) ≤ C) :
        Real.exp E ≤ sSup (tail '' Pset) := by
      have := hprob Q hQ
      have hmul := mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg n)
      exact ((Real.exp_le_exp.mpr (by dsimp [E]; nlinarith)).trans
        (exp_neg_expected_kl_le_tailProb Q hα hπ (hπ_lev Q hQ) hklQ n)).trans
        (le_csSup hbdd ⟨Q, hQ, rfl⟩)
    rcases le_max_iff.mp
        (twoPoint_max_expected_suboptimality_ge h𝒢 P₀ P₁ hπ𝒢 hφ hkl_env hkl₀ hkl₁).2
      with hcase0 | hcase1
    · exact hbranch P₀ hP₀ hkl₀ (by
        dsimp only [C]; linarith [(integrable_and_integral_suboptimality 𝒢 P₀ hφ hkl₀).2,
          le_max_left (optimalClassifierKL 𝒢 P₀ θ) (optimalClassifierKL 𝒢 P₁ θ)])
    · exact hbranch P₁ hP₁ hkl₁ (by
        dsimp only [C]; linarith [(integrable_and_integral_suboptimality 𝒢 P₁ hφ hkl₁).2,
          le_max_right (optimalClassifierKL 𝒢 P₀ θ) (optimalClassifierKL 𝒢 P₁ θ)])
  obtain ⟨π₀, hπ₀⟩ := hne
  have hexp_le_psi : Real.exp E ≤ minimaxTailError (N := N) 𝒢 Pset α θ n := by
    rw [minimaxTailError_def]
    refine le_csInf ⟨_, π₀, hπ₀, rfl⟩ ?_; rintro _ ⟨π, hπ_mem, rfl⟩; exact hπ_bound π hπ_mem
  exact ⟨(Real.exp_pos E).trans_le hexp_le_psi,
    by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos E) hexp_le_psi⟩

/-- **Minimax tail-error lower bound over a general distribution family `Pset`**: given two
parameterized environments `P ν₀, P ν₁ ∈ Pset` with coordinatewise KL divergence bounded by
$M \delta^2$ and `HasClassifierCapacityLimit 𝒢 (P ν₀) (P ν₁) θ B`, `minimaxTailError` is strictly
positive and its logarithm satisfies $\log \Psi \ge -\frac{1}{1 - \alpha}\left(n\left(
\max_{\nu \in \{\nu_0, \nu_1\}} D(P_{0, \nu} \Vert P_{\theta, \nu}) - \frac{B}{4}
e^{-N M (L + 1) \delta^2}\right) + \log 2\right)$. -/
theorem minimaxTailError_log_ge {Pset : Set (Fin (L + 1) → Measure 𝒳)}
    {𝒢 : Set (𝒳 → Fin (L + 1))} (P : ℝ → Fin (L + 1) → Measure 𝒳)
    {ν₀ ν₁ δ M B α : ℝ} {θ : Fin (L + 1)} (n : ℕ)
    (h𝒢 : ∀ g ∈ 𝒢, Measurable g) (hP₀ : P ν₀ ∈ Pset) (hP₁ : P ν₁ ∈ Pset)
    (hprob : ∀ Q ∈ Pset, ∀ i, IsProbabilityMeasure (Q i))
    (hne : (uniformlyAchievableTests (N := N) 𝒢 Pset α).Nonempty) (hα : α ∈ Set.Ioo 0 1)
    (hkl_env : ∀ i, klDiv (P ν₀ i) (P ν₁ i) ≠ ⊤ ∧ (klDiv (P ν₀ i) (P ν₁ i)).toReal ≤ M * δ ^ 2)
    (hkl₀ : klDiv (P ν₀ 0) (P ν₀ θ) ≠ ⊤) (hkl₁ : klDiv (P ν₁ 0) (P ν₁ θ) ≠ ⊤)
    (hcap : HasClassifierCapacityLimit 𝒢 (P ν₀) (P ν₁) θ B) :
    0 < minimaxTailError (N := N) 𝒢 Pset α θ n ∧ -(1 / (1 - α)) * ((n : ℝ) *
      (max (klDiv (P ν₀ 0) (P ν₀ θ)).toReal (klDiv (P ν₁ 0) (P ν₁ θ)).toReal -
        (B / 4) * Real.exp (-(N : ℝ) * M * ((L : ℝ) + 1) * δ ^ 2)) + Real.log 2) ≤
      Real.log (minimaxTailError (N := N) 𝒢 Pset α θ n) := by
  have := hprob (P ν₀) hP₀; have := hprob (P ν₁) hP₁
  obtain ⟨hpos, htwo⟩ := minimaxTailError_twoPoint_pos_and_log_ge n h𝒢 hP₀ hP₁ hprob hne hα
    (fun i ↦ (hkl_env i).1) hkl₀ hkl₁
  refine ⟨hpos, le_trans ?_ htwo⟩
  obtain ⟨hB_pos, hB_lt⟩ := hasClassifierCapacityLimit_iff.mp hcap
  have hmax_dpi := max_le_max (optimalClassifierKL_le_toReal_klDiv h𝒢 hkl₀)
    (optimalClassifierKL_le_toReal_klDiv h𝒢 hkl₁)
  set s := ∑ i : Fin (L + 1), (klDiv (P ν₀ i) (P ν₁ i)).toReal
  have hsum_le : s ≤ M * ((L : ℝ) + 1) * δ ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ (hkl_env i).2).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]; ring)
  have hexp_le : Real.exp (-(N : ℝ) * M * ((L : ℝ) + 1) * δ ^ 2) ≤ Real.exp (-(N : ℝ) * s) :=
    Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg N)])
  have hpen_le : (B / 4) * Real.exp (-(N : ℝ) * M * ((L : ℝ) + 1) * δ ^ 2) ≤
      (twoPointCapacityGap 𝒢 (P ν₀) (P ν₁) θ / 4) * Real.exp (-(N : ℝ) * s) :=
    (mul_le_mul_of_nonneg_left hexp_le (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have hmul_n := mul_le_mul_of_nonneg_left (by linarith :
    max (optimalClassifierKL 𝒢 (P ν₀) θ) (optimalClassifierKL 𝒢 (P ν₁) θ) -
      (twoPointCapacityGap 𝒢 (P ν₀) (P ν₁) θ / 4) * Real.exp (-(N : ℝ) * s) ≤
    max (klDiv (P ν₀ 0) (P ν₀ θ)).toReal (klDiv (P ν₁ 0) (P ν₁ θ)).toReal -
      (B / 4) * Real.exp (-(N : ℝ) * M * ((L : ℝ) + 1) * δ ^ 2)) (Nat.cast_nonneg n)
  have h1mα : 0 ≤ 1 / (1 - α) := (one_div_pos.mpr (sub_pos.mpr hα.2)).le
  nlinarith

/-- **Minimax tail-error lower bound over `distinguishableSet 𝒢`**: specialization of
`minimaxTailError_log_ge` to the distinguishable distribution family
$\mathcal{P}_{\mathrm{sep}}(\mathcal{G})$. -/
theorem minimaxTailError_distinguishableSet_log_ge
    {𝒢 : Set (𝒳 → Fin (L + 1))} (P : ℝ → Fin (L + 1) → Measure 𝒳)
    {ν₀ ν₁ δ M B α : ℝ} {θ : Fin (L + 1)} (n : ℕ) (h𝒢 : ∀ g ∈ 𝒢, Measurable g)
    (hP₀ : P ν₀ ∈ distinguishableSet 𝒢) (hP₁ : P ν₁ ∈ distinguishableSet 𝒢)
    (hne : (uniformlyAchievableTests (N := N) 𝒢 (distinguishableSet 𝒢) α).Nonempty)
    (hα : α ∈ Set.Ioo 0 1)
    (hkl_env : ∀ i, klDiv (P ν₀ i) (P ν₁ i) ≠ ⊤ ∧ (klDiv (P ν₀ i) (P ν₁ i)).toReal ≤ M * δ ^ 2)
    (hkl₀ : klDiv (P ν₀ 0) (P ν₀ θ) ≠ ⊤) (hkl₁ : klDiv (P ν₁ 0) (P ν₁ θ) ≠ ⊤)
    (hcap : HasClassifierCapacityLimit 𝒢 (P ν₀) (P ν₁) θ B) :
    0 < minimaxTailError (N := N) 𝒢 (distinguishableSet 𝒢) α θ n ∧ -(1 / (1 - α)) * ((n : ℝ) *
      (max (klDiv (P ν₀ 0) (P ν₀ θ)).toReal (klDiv (P ν₁ 0) (P ν₁ θ)).toReal -
        (B / 4) * Real.exp (-(N : ℝ) * M * ((L : ℝ) + 1) * δ ^ 2)) + Real.log 2) ≤
      Real.log (minimaxTailError (N := N) 𝒢 (distinguishableSet 𝒢) α θ n) :=
  minimaxTailError_log_ge P n h𝒢 hP₀ hP₁ (fun _ hQ ↦ (mem_distinguishableSet_iff.mp hQ).1)
    hne hα hkl_env hkl₀ hkl₁ hcap
end MinimaxTheorems

end Papers.arxiv_2603_20135
