module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skórski, "Birthday Estimators Are
   Uniformly Optimal for Renyi Entropy", arXiv:2610.28581 (v1),
   https://arxiv.org/abs/2610.28581. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28581.HardFamilyGap
public import Papers.arxiv_2610_28581.PlateauTesting
public import Papers.arxiv_2610_28581.SampleComplexity

/-!
# Rényi Entropy Lower Bounds, Minimax Optimality, and Domain Non-Vacuity

Formalization of the testing reduction and lower bound of Section 4.3 (Corollary 9) and Theorem
1 of Maciej Skórski,
*Birthday Estimators Are Uniformly Optimal for Rényi Entropy* (`arXiv:2610.28581v1`), together with
joint intended-domain non-vacuity witnesses across the minimax and plateau-testing parameter
regimes.

## Main declarations (in `Papers.arxiv_2610_28581`)

- Section 4.3 (Estimation-to-testing reduction and Corollary 9):
  - `testing_of_accurate_renyiEntropy_estimator` and
    `testing_of_accurate_ereal_renyiEntropy_estimator`: reduction from
    $(\varepsilon, \delta)$-accurate Rényi entropy estimation (for both $\mathbb{R}$- and
    $\overline{\mathbb{R}}$-valued estimators) to spiked-plateau testing whenever
    $H_d(p_0) - H_d(p_j) > 2\varepsilon$.
  - `renyiLowerBoundConst`, `renyiEntropy_estimation_sample_lower_bound`,
    `renyiEntropy_estimation_sample_lower_bound_ereal`,
    `exists_const_renyiEntropy_estimation_sample_lower_bound`, and
    `exists_const_renyiEntropy_estimation_sample_lower_bound_ereal`: minimax sample-complexity
    lower bound $n \gtrsim \frac{K}{\varepsilon^2}(\min(d\varepsilon, \log K) + \log(1/\delta))$.
- Section 3 & Section 4.3 (Theorem 1):
  - `four_le_alphabetScale_of_sixteen_le`: alphabet-scale bound $K = k^{1 - 1/d} \ge 4$ for
    $k \ge 16$ and $d \ge 2$.
  - `rate_div_sq_eq_mul_min_div`: equivalence between the lower-bound and upper-bound rate forms.
  - `minimaxUpperBoundConst`, `minimaxSampleComplexity_bounds`,
    `exists_consts_minimaxSampleComplexity_bounds`, and
    `exists_consts_minimaxSampleComplexity_ebirthday_bounds`: two-sided minimax sample complexity
    rate $n^*(k, d, \varepsilon, \delta) \asymp
    K (\min(d, \varepsilon^{-1}\log K) / \varepsilon + \log(1 / \delta) / \varepsilon^2)$
    attained by the birthday estimator (and its $\overline{\mathbb{R}}$-valued extension) at capped
    order $d' = \min(d, \lceil 1 + 2\log k / \varepsilon \rceil)$.
- Non-vacuity checks:
  - `exists_intended_domain_minimax_regime` and `exists_intended_domain_plateau_regime`: concrete
    joint witnesses inhabiting all hypotheses of Theorem 1, Corollary 9, Theorem 5, and the
    capped-order birthday estimator (including an instance where $d' < d$).

## Source correspondence

In `main.tex`:
- Section 4.3 (`\label{sec:entropy_lower}`, lines 624–637 & 671–683) and Corollary 9:
  `testing_of_accurate_renyiEntropy_estimator`,
  `testing_of_accurate_ereal_renyiEntropy_estimator`, `renyiLowerBoundConst`,
  `renyiEntropy_estimation_sample_lower_bound`,
  `renyiEntropy_estimation_sample_lower_bound_ereal`,
  `exists_const_renyiEntropy_estimation_sample_lower_bound`,
  `exists_const_renyiEntropy_estimation_sample_lower_bound_ereal`.
- Section 3 & Section 4.3 Theorem 1 (`\label{thm:main}`, lines 221–229 & 684–687):
  `four_le_alphabetScale_of_sixteen_le`, `rate_div_sq_eq_mul_min_div`, `minimaxUpperBoundConst`,
  `minimaxSampleComplexity_bounds`, `exists_consts_minimaxSampleComplexity_bounds`,
  `exists_consts_minimaxSampleComplexity_ebirthday_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2610_28581

/-! ### Section 4.3: Estimation-to-testing reduction and Corollary 9 -/

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) exp_half_le_two
  rwa [Real.log_exp] at h

private lemma log_two_le_div_three_log_inv_of_le_one_eighth {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 8) :
    Real.log 2 ≤ (1 / 3 : ℝ) * Real.log (1 / δ) := by
  have h8 : (8 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hlog8 : Real.log 8 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h8
  have h8_eq : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

/-- **Reduction from Rényi entropy estimation to spiked-plateau testing**: if an estimator
$\widehat{H}$ achieves error at most $\varepsilon$ with probability at least $1 - \delta$ under
$p_0$ and each $p_j$ ($j \in S$), and $H_d(p_0) - H_d(p_j) > 2\varepsilon$ for all $j \in S$,
then the threshold event $T = \{X \mid \widehat{H}(X) \ge H_d(p_0) - \varepsilon\}$ satisfies
$P(T^c) \le \delta$ and $Q(T^c) \ge 1 - \delta$. -/
theorem testing_of_accurate_renyiEntropy_estimator {k n d : ℕ} {S : Finset (Fin k)}
    {K η ε δ : ℝ} (hK : 0 < K) (hS : 1 ≤ S.card) (hSk : S.card < k) (hη0 : 0 ≤ η)
    (hη : η ≤ K - (S.card : ℝ)) {H_hat : (Fin n → Fin k) → ℝ}
    (hacc0 : 1 - δ ≤ (plateauNullMeasure n S K hK (by linarith) hSk).real
      {X | |H_hat X - renyiEntropy d (plateauNullPMF S K hK (by linarith) hSk)| ≤ ε})
    (hacc_spike : ∀ j ∈ S, 1 - δ ≤
      (sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη j)).real
        {X | |H_hat X - renyiEntropy d (spikedPlateauPMF S K η hK hSk hη0 hη j)| ≤ ε})
    (hgap : ∀ j ∈ S, 2 * ε <
      renyiEntropy d (plateauNullPMF S K hK (by linarith) hSk) -
        renyiEntropy d (spikedPlateauPMF S K η hK hSk hη0 hη j)) :
    let T : Set (Fin n → Fin k) :=
      {X | renyiEntropy d (plateauNullPMF S K hK (by linarith) hSk) - ε ≤ H_hat X}
    (plateauNullMeasure n S K hK (by linarith) hSk).real Tᶜ ≤ δ ∧
      1 - δ ≤ (spikedMixtureMeasure n S K η hK hSk hη0 hη).real Tᶜ := by
  intro T
  refine ⟨?_, ?_⟩
  · have hsub0 :
        {X : Fin n → Fin k |
          |H_hat X - renyiEntropy d (plateauNullPMF S K hK (by linarith) hSk)| ≤ ε} ⊆ T := by
      intro X hX
      simp only [Set.mem_ofPred_eq, abs_le] at hX
      simp only [T, Set.mem_ofPred_eq]; linarith
    have hPT : 1 - δ ≤ (plateauNullMeasure n S K hK (by linarith) hSk).real T :=
      hacc0.trans (measureReal_mono hsub0)
    have hcompl := probReal_compl_eq_one_sub
      (μ := plateauNullMeasure n S K hK (by linarith) hSk) (s := T) (MeasurableSet.of_discrete)
    linarith
  · rw [spikedMixtureMeasure_real_apply]
    have hr0 : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ j ∈ S,
        1 - δ ≤ (sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη j)).real Tᶜ :=
      fun j hj ↦ by
        have hsubj :
            {X : Fin n → Fin k |
              |H_hat X - renyiEntropy d (spikedPlateauPMF S K η hK hSk hη0 hη j)| ≤ ε} ⊆ Tᶜ := by
          intro X hX
          simp only [Set.mem_ofPred_eq, abs_le] at hX
          simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
          linarith [hgap j hj]
        exact (hacc_spike j hj).trans (measureReal_mono hsubj)
    have hsum : (S.card : ℝ) * (1 - δ) ≤
        ∑ j ∈ S, (sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη j)).real Tᶜ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hterm
    calc
      1 - δ = (1 / (S.card : ℝ)) * ((S.card : ℝ) * (1 - δ)) := by field_simp [hr0.ne']
      _ ≤ (1 / (S.card : ℝ)) *
          ∑ j ∈ S, (sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη j)).real Tᶜ :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

/-- `EReal`-valued counterpart of `testing_of_accurate_renyiEntropy_estimator`, allowing estimators
that may return `⊥` or `⊤` on zero-collision events. -/
theorem testing_of_accurate_ereal_renyiEntropy_estimator {k n d : ℕ} {S : Finset (Fin k)}
    {K η ε δ : ℝ} (hK : 0 < K) (hS : 1 ≤ S.card) (hSk : S.card < k) (hη0 : 0 ≤ η)
    (hη : η ≤ K - (S.card : ℝ)) {H_hat : (Fin n → Fin k) → EReal}
    (hacc0 : 1 - δ ≤ (plateauNullMeasure n S K hK (by linarith) hSk).real
      {X | ∃ y : ℝ, H_hat X = (y : EReal) ∧
        |y - renyiEntropy d (plateauNullPMF S K hK (by linarith) hSk)| ≤ ε})
    (hacc_spike : ∀ j ∈ S, 1 - δ ≤
      (sampleMeasure n (spikedPlateauPMF S K η hK hSk hη0 hη j)).real
        {X | ∃ y : ℝ, H_hat X = (y : EReal) ∧
          |y - renyiEntropy d (spikedPlateauPMF S K η hK hSk hη0 hη j)| ≤ ε})
    (hgap : ∀ j ∈ S, 2 * ε <
      renyiEntropy d (plateauNullPMF S K hK (by linarith) hSk) -
        renyiEntropy d (spikedPlateauPMF S K η hK hSk hη0 hη j)) :
    let T : Set (Fin n → Fin k) :=
      {X | (renyiEntropy d (plateauNullPMF S K hK (by linarith) hSk) - ε : ℝ) ≤ (H_hat X).toReal}
    (plateauNullMeasure n S K hK (by linarith) hSk).real Tᶜ ≤ δ ∧
      1 - δ ≤ (spikedMixtureMeasure n S K η hK hSk hη0 hη).real Tᶜ := by
  refine testing_of_accurate_renyiEntropy_estimator hK hS hSk hη0 hη
    (H_hat := fun X ↦ (H_hat X).toReal) ?_ ?_ hgap
  · refine hacc0.trans (measureReal_mono fun X ⟨y, hy_eq, hy_le⟩ ↦ ?_)
    simp only [Set.mem_ofPred_eq]
    rwa [hy_eq, EReal.toReal_coe]
  · intro j hj
    refine (hacc_spike j hj).trans (measureReal_mono fun X ⟨y, hy_eq, hy_le⟩ ↦ ?_)
    simp only [Set.mem_ofPred_eq]
    rwa [hy_eq, EReal.toReal_coe]

/-- Explicit universal positive constant $c = 1 / 3200$ for the minimax Rényi entropy sample
complexity lower bound. -/
def renyiLowerBoundConst : ℝ :=
  1 / 3200

/-- Definitional unfolding of `renyiLowerBoundConst`. -/
lemma renyiLowerBoundConst_def : renyiLowerBoundConst = 1 / 3200 := by rfl

/-- `renyiLowerBoundConst` is strictly positive. -/
lemma renyiLowerBoundConst_pos : 0 < renyiLowerBoundConst := by
  rw [renyiLowerBoundConst_def]; norm_num

/-- **Minimax sample-complexity lower bound for Rényi entropy estimation**: for $2 \le d$,
$K = k^{1 - 1/d} \ge 4$, $0 < \varepsilon \le 1 / 64$, and $0 < \delta \le 1 / 8$, any estimator
$\widehat{H} : (\mathrm{Fin}\, n \to \mathrm{Fin}\, k) \to \mathbb{R}$ that achieves
$|\widehat{H}(X) - H_d(p)| \le \varepsilon$ with probability at least $1 - \delta$ for every
$p \in \mathrm{PMF}\,(\mathrm{Fin}\, k)$ requires
$n \ge c \frac{K}{\varepsilon^2} (\min(d\varepsilon, \log K) + \log(1 / \delta))$ with
$c = \mathrm{renyiLowerBoundConst} = 1 / 3200$. -/
theorem renyiEntropy_estimation_sample_lower_bound {k d n : ℕ} {ε δ : ℝ}
    (hd : 2 ≤ d) (hK : 4 ≤ alphabetScale k d) (hε0 : 0 < ε) (hε : ε ≤ 1 / 64)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) {H_hat : (Fin n → Fin k) → ℝ}
    (hacc : ∀ p : PMF (Fin k),
      1 - δ ≤ (sampleMeasure n p).real {X | |H_hat X - renyiEntropy d p| ≤ ε}) :
    renyiLowerBoundConst * (alphabetScale k d / ε ^ 2) *
      (min ((d : ℝ) * ε) (Real.log (alphabetScale k d)) + Real.log (1 / δ)) ≤ (n : ℝ) := by
  have hB := calibratedPlateauSize_bounds hd hK hε0 hε
  have hηB := calibratedSpike_bounds hε0 hε
  have hr_le_univ : calibratedPlateauSize k d ε ≤ (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hB.2.2.1.le
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hr_le_univ
  have hK0 : 0 < alphabetScale k d := by linarith
  have hS1 : 1 ≤ S.card := hScard ▸ hB.1
  have hSK2 : (S.card : ℝ) ≤ alphabetScale k d / 2 := hScard ▸ hB.2.1
  have hSk : S.card < k := hScard ▸ hB.2.2.1
  have hη0 : 0 < calibratedSpike ε := hηB.2.2.1
  have hη_le : calibratedSpike ε ≤ alphabetScale k d - (S.card : ℝ) := hScard ▸ hB.2.2.2.1
  have htest := testing_of_accurate_renyiEntropy_estimator hK0 hS1 hSk hη0.le hη_le
    (by
      rw [plateauNullMeasure_def]
      exact hacc (plateauNullPMF S (alphabetScale k d) hK0 (by linarith) hSk))
    (fun j _ ↦ hacc (spikedPlateauPMF S (alphabetScale k d) (calibratedSpike ε)
      hK0 hSk hη0.le hη_le j))
    (fun j hj ↦ renyiEntropy_plateauNull_sub_spikedPlateau_gt_two_mul hd hK hε0 hε hScard hj)
  have hsample := plateau_testing_sample_lower_bound_event hK hS1 hSK2 hSk hη0 hη_le hδ0 hδ
    htest.1 htest.2
  have hlog_r_ge_gamma : calibratedGamma k d ε ≤ Real.log (S.card : ℝ) := by
    have hceil : Real.exp (calibratedGamma k d ε) ≤ (S.card : ℝ) := by
      rw [hScard, calibratedPlateauSize_def]; exact Nat.le_ceil _
    rw [← Real.log_exp (calibratedGamma k d ε)]
    exact Real.log_le_log (Real.exp_pos _) hceil
  have hlog_r_nn : 0 ≤ Real.log (S.card : ℝ) := Real.log_nonneg (by exact_mod_cast hS1)
  have hgamma_ge : min ((d : ℝ) * ε) (Real.log (alphabetScale k d)) - Real.log 4 ≤
      calibratedGamma k d ε := by
    rw [calibratedGamma_def, Real.log_div hK0.ne' (by norm_num)]
    rcases le_total ((d : ℝ) * ε) (Real.log (alphabetScale k d) - Real.log 4) with hle | hle
    · rw [min_eq_left hle]
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hle' : (d : ℝ) * ε ≤ Real.log (alphabetScale k d) := by linarith
      rw [min_eq_left hle']; linarith
    · rw [min_eq_right hle]
      have hmin_le : min ((d : ℝ) * ε) (Real.log (alphabetScale k d)) ≤
          Real.log (alphabetScale k d) := min_le_right _ _
      linarith
  have hlog4_le : Real.log 4 ≤ (2 / 3 : ℝ) * Real.log (1 / δ) := by
    have hlog2 := log_two_le_div_three_log_inv_of_le_one_eighth hδ0 hδ
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hlog_inv_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hsum_logs_ge :
      (1 / 2 : ℝ) * (min ((d : ℝ) * ε) (Real.log (alphabetScale k d)) + Real.log (1 / δ)) ≤
        Real.log (S.card : ℝ) + Real.log (1 / δ) := by linarith
  have hη_sq_le : (calibratedSpike ε) ^ 2 ≤ ε ^ 2 * 100 := by
    calc
      (calibratedSpike ε) ^ 2 ≤ (10 * ε) ^ 2 := pow_le_pow_left₀ hη0.le hηB.2.1 2
      _ = ε ^ 2 * 100 := by ring
  have hK_div_ge : (1 / 100 : ℝ) * (alphabetScale k d / ε ^ 2) ≤
      alphabetScale k d / (calibratedSpike ε) ^ 2 := by
    rw [one_div_mul_eq_div, div_div]
    exact div_le_div_of_nonneg_left hK0.le (sq_pos_of_pos hη0) hη_sq_le
  have hmin_nn : 0 ≤ min ((d : ℝ) * ε) (Real.log (alphabetScale k d)) + Real.log (1 / δ) := by
    have : 0 ≤ min ((d : ℝ) * ε) (Real.log (alphabetScale k d)) :=
      le_min (by positivity) (Real.log_nonneg (by linarith))
    linarith
  rw [renyiLowerBoundConst_def]
  calc
    (1 / 3200 : ℝ) * (alphabetScale k d / ε ^ 2) *
        (min ((d : ℝ) * ε) (Real.log (alphabetScale k d)) + Real.log (1 / δ))
      = (1 / 16 : ℝ) * ((1 / 100 : ℝ) * (alphabetScale k d / ε ^ 2)) *
          ((1 / 2 : ℝ) *
            (min ((d : ℝ) * ε) (Real.log (alphabetScale k d)) + Real.log (1 / δ))) := by ring
    _ ≤ (1 / 16 : ℝ) * (alphabetScale k d / (calibratedSpike ε) ^ 2) *
          (Real.log (S.card : ℝ) + Real.log (1 / δ)) := by
        have h1 : (1 / 16 : ℝ) * ((1 / 100 : ℝ) * (alphabetScale k d / ε ^ 2)) ≤
            (1 / 16 : ℝ) * (alphabetScale k d / (calibratedSpike ε) ^ 2) :=
          mul_le_mul_of_nonneg_left hK_div_ge (by norm_num)
        exact mul_le_mul h1 hsum_logs_ge (by positivity) (by positivity)
    _ ≤ (n : ℝ) := hsample

/-- `EReal`-valued counterpart of `renyiEntropy_estimation_sample_lower_bound`. -/
theorem renyiEntropy_estimation_sample_lower_bound_ereal {k d n : ℕ} {ε δ : ℝ}
    (hd : 2 ≤ d) (hK : 4 ≤ alphabetScale k d) (hε0 : 0 < ε) (hε : ε ≤ 1 / 64)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) {H_hat : (Fin n → Fin k) → EReal}
    (hacc : ∀ p : PMF (Fin k), 1 - δ ≤ (sampleMeasure n p).real
      {X | ∃ y : ℝ, H_hat X = (y : EReal) ∧ |y - renyiEntropy d p| ≤ ε}) :
    renyiLowerBoundConst * (alphabetScale k d / ε ^ 2) *
      (min ((d : ℝ) * ε) (Real.log (alphabetScale k d)) + Real.log (1 / δ)) ≤ (n : ℝ) := by
  refine renyiEntropy_estimation_sample_lower_bound hd hK hε0 hε hδ0 hδ
    (H_hat := fun X ↦ (H_hat X).toReal) fun p ↦ ?_
  refine (hacc p).trans (measureReal_mono fun X ⟨y, hy_eq, hy_le⟩ ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  rwa [hy_eq, EReal.toReal_coe]

/-- **Existential-constant minimax sample-complexity lower bound for Rényi entropy estimation**:
there exists an absolute constant $c > 0$ such that for all $d \ge 2$, $K = k^{1 - 1/d} \ge 4$,
$0 < \varepsilon \le 1 / 64$, and $0 < \delta \le 1 / 8$, every minimax
$(\varepsilon, \delta)$-accurate sample size $n$ satisfies
$n \ge c \frac{K}{\varepsilon^2} (\min(d\varepsilon, \log K) + \log(1 / \delta))$. -/
theorem exists_const_renyiEntropy_estimation_sample_lower_bound :
    ∃ c > (0 : ℝ), ∀ {k d n : ℕ} {ε δ : ℝ},
      2 ≤ d → 4 ≤ alphabetScale k d → 0 < ε → ε ≤ 1 / 64 → 0 < δ → δ ≤ 1 / 8 →
      IsMinimaxAccurateSampleSize k d ε δ n →
      c * (alphabetScale k d / ε ^ 2) *
        (min ((d : ℝ) * ε) (Real.log (alphabetScale k d)) + Real.log (1 / δ)) ≤ (n : ℝ) := by
  refine ⟨renyiLowerBoundConst, renyiLowerBoundConst_pos, ?_⟩
  intro k d n ε δ hd hK hε0 hε hδ0 hδ hn
  rw [isMinimaxAccurateSampleSize_def] at hn
  rcases hn with ⟨H_hat, _, hacc⟩
  exact renyiEntropy_estimation_sample_lower_bound hd hK hε0 hε hδ0 hδ hacc

/-- `EReal`-valued existential-constant formulation of Corollary 9. -/
theorem exists_const_renyiEntropy_estimation_sample_lower_bound_ereal :
    ∃ c > (0 : ℝ), ∀ {k d n : ℕ} {ε δ : ℝ},
      2 ≤ d → 4 ≤ alphabetScale k d → 0 < ε → ε ≤ 1 / 64 → 0 < δ → δ ≤ 1 / 8 →
      IsMinimaxAccurateSampleSizeEReal k d ε δ n →
      c * (alphabetScale k d / ε ^ 2) *
        (min ((d : ℝ) * ε) (Real.log (alphabetScale k d)) + Real.log (1 / δ)) ≤ (n : ℝ) := by
  refine ⟨renyiLowerBoundConst, renyiLowerBoundConst_pos, ?_⟩
  intro k d n ε δ hd hK hε0 hε hδ0 hδ hn
  rw [isMinimaxAccurateSampleSizeEReal_def] at hn
  rcases hn with ⟨H_hat, _, hacc⟩
  exact renyiEntropy_estimation_sample_lower_bound_ereal hd hK hε0 hε hδ0 hδ hacc

/-! ### Section 3 & Section 4.3: Universal minimax sample complexity of Rényi entropy estimation -/

/-- For $k \ge 16$ and $d \ge 2$, the effective alphabet scale $K = k^{1 - 1/d}$ satisfies
$K \ge \sqrt{k} \ge 4$. -/
theorem four_le_alphabetScale_of_sixteen_le {k d : ℕ} (hk : 16 ≤ k) (hd : 2 ≤ d) :
    4 ≤ alphabetScale k d := by
  have h16_2 : (4 : ℝ) = alphabetScale 16 2 := by
    rw [alphabetScale_def]
    push_cast
    have h2 : (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h2, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h16_2]
  exact (alphabetScale_mono_left hk (by omega)).trans
    (alphabetScale_mono_right (by omega) (by omega) hd)

/-- Algebraic equivalence of the two rate forms: for $\varepsilon > 0$,
$\frac{K}{\varepsilon^2} (\min(d\varepsilon, \log K) + \log(1/\delta)) =
K (\frac{\min(d, \varepsilon^{-1}\log K)}{\varepsilon} + \frac{\log(1/\delta)}{\varepsilon^2})$. -/
lemma rate_div_sq_eq_mul_min_div {d : ℕ} {K ε δ : ℝ} (hε0 : 0 < ε) :
    (K / ε ^ 2) * (min ((d : ℝ) * ε) (Real.log K) + Real.log (1 / δ)) =
      K * (min (d : ℝ) (ε⁻¹ * Real.log K) / ε + Real.log (1 / δ) / ε ^ 2) := by
  have hmin : min ((d : ℝ) * ε) (Real.log K) = ε * min (d : ℝ) (ε⁻¹ * Real.log K) := by
    rw [mul_min_of_nonneg _ _ hε0.le, mul_comm ε (d : ℝ), mul_inv_cancel_left₀ hε0.ne']
  rw [hmin]
  field_simp [hε0.ne']

/-- Explicit universal positive upper-bound constant
$C = 2 \cdot \mathrm{cappedBirthdaySampleConst} = 393216$ for the minimax Rényi entropy sample
complexity. -/
def minimaxUpperBoundConst : ℝ :=
  2 * cappedBirthdaySampleConst

/-- Definitional unfolding of `minimaxUpperBoundConst`. -/
lemma minimaxUpperBoundConst_def :
    minimaxUpperBoundConst = 2 * cappedBirthdaySampleConst := by rfl

/-- `minimaxUpperBoundConst` is strictly positive. -/
lemma minimaxUpperBoundConst_pos : 0 < minimaxUpperBoundConst := by
  rw [minimaxUpperBoundConst_def]
  exact mul_pos zero_lt_two cappedBirthdaySampleConst_pos

/-- **Minimax sample complexity of Rényi entropy estimation**: for all $k \ge 16$, integers
$d \ge 2$, $0 < \varepsilon \le 1 / 64$, and $0 < \delta \le 1 / 8$, with $K = k^{1 - 1/d}$, the
minimax sample complexity $n^*(k, d, \varepsilon, \delta)$ satisfies
$c K (\min(d, \varepsilon^{-1}\log K) / \varepsilon + \log(1 / \delta) / \varepsilon^2) \le
n^*(k, d, \varepsilon, \delta) \le
C K (\min(d, \varepsilon^{-1}\log K) / \varepsilon + \log(1 / \delta) / \varepsilon^2)$
with $c = \mathrm{renyiLowerBoundConst}$ and $C = \mathrm{minimaxUpperBoundConst}$. -/
theorem minimaxSampleComplexity_bounds {k d : ℕ} {ε δ : ℝ}
    (hk : 16 ≤ k) (hd : 2 ≤ d) (hε0 : 0 < ε) (hε : ε ≤ 1 / 64)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) :
    renyiLowerBoundConst * alphabetScale k d *
      (min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) / ε +
        Real.log (1 / δ) / ε ^ 2) ≤ (minimaxSampleComplexity k d ε δ : ℝ) ∧
    (minimaxSampleComplexity k d ε δ : ℝ) ≤
      minimaxUpperBoundConst * alphabetScale k d *
        (min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) / ε +
          Real.log (1 / δ) / ε ^ 2) := by
  set K : ℝ := alphabetScale k d
  set R : ℝ := K * (min (d : ℝ) (ε⁻¹ * Real.log K) / ε + Real.log (1 / δ) / ε ^ 2)
  have hK4 : 4 ≤ K := four_le_alphabetScale_of_sixteen_le hk hd
  have hk2 : 2 ≤ k := by omega
  have hε1 : ε ≤ 1 := by linarith
  have hδ1 : δ ≤ 1 / 2 := by linarith
  have hlog2 := half_le_log_two
  have hlog_δ_ge : (3 / 2 : ℝ) ≤ Real.log (1 / δ) := by
    have := log_two_le_div_three_log_inv_of_le_one_eighth hδ0 hδ
    linarith
  have hmin_nn : 0 ≤ min (d : ℝ) (ε⁻¹ * Real.log K) / ε := by
    refine div_nonneg (le_min (by positivity) (mul_nonneg (by positivity) ?_)) hε0.le
    exact Real.log_nonneg (by linarith)
  have hR_ge_one : 1 ≤ cappedBirthdaySampleConst * R := by
    have hε_sq_le : ε ^ 2 ≤ 1 := by nlinarith
    have hdiv_ge : (3 / 2 : ℝ) ≤ Real.log (1 / δ) / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      nlinarith
    have hC_ge : 1 ≤ cappedBirthdaySampleConst := by
      norm_num [cappedBirthdaySampleConst_def, birthdaySampleConst_def]
    have hK_ge : 1 ≤ K := by linarith
    have hbr_ge : 1 ≤ min (d : ℝ) (ε⁻¹ * Real.log K) / ε + Real.log (1 / δ) / ε ^ 2 := by
      linarith
    have hR1 : 1 ≤ R := by
      dsimp [R]
      nlinarith
    nlinarith
  let n₀ : ℕ := ⌈cappedBirthdaySampleConst * R⌉₊
  have hn₀_ge : cappedBirthdaySampleConst * K *
      (min (d : ℝ) (ε⁻¹ * Real.log K) / ε + Real.log (1 / δ) / ε ^ 2) ≤ (n₀ : ℝ) := by
    have h := Nat.le_ceil (cappedBirthdaySampleConst * R)
    dsimp [R] at h
    linarith
  have hn₀_acc : IsMinimaxAccurateSampleSize k d ε δ n₀ :=
    isMinimaxAccurateSampleSize_of_sample_ge hk2 hd hε0 hε1 hδ0 hδ1 hn₀_ge
  have hne : ({n : ℕ | IsMinimaxAccurateSampleSize k d ε δ n}).Nonempty := ⟨n₀, hn₀_acc⟩
  refine ⟨?_, ?_⟩
  · have hmin_mem : IsMinimaxAccurateSampleSize k d ε δ (minimaxSampleComplexity k d ε δ) := by
      rw [minimaxSampleComplexity_def]
      exact Nat.sInf_mem hne
    rw [isMinimaxAccurateSampleSize_def] at hmin_mem
    rcases hmin_mem with ⟨H_hat, _, hacc⟩
    have hlow := renyiEntropy_estimation_sample_lower_bound hd hK4 hε0 hε hδ0 hδ hacc
    rw [mul_assoc renyiLowerBoundConst, rate_div_sq_eq_mul_min_div hε0, ← mul_assoc] at hlow
    exact hlow
  · have hmin_le : minimaxSampleComplexity k d ε δ ≤ n₀ :=
      minimaxSampleComplexity_le hn₀_acc
    have hceil_le : (n₀ : ℝ) ≤ cappedBirthdaySampleConst * R + 1 :=
      (Nat.ceil_lt_add_one (by linarith)).le
    have hmin_real : (minimaxSampleComplexity k d ε δ : ℝ) ≤
        cappedBirthdaySampleConst * R + 1 :=
      (by exact_mod_cast hmin_le : (_ : ℝ) ≤ (n₀ : ℝ)).trans hceil_le
    rw [minimaxUpperBoundConst_def]
    dsimp [R] at hmin_real hR_ge_one
    linarith

private lemma cappedSampleThreshold_le_minimax {k d n : ℕ} {ε δ : ℝ}
    (hk : 16 ≤ k) (hd : 2 ≤ d) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8)
    (hn : minimaxUpperBoundConst * alphabetScale k d *
      (min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) / ε +
        Real.log (1 / δ) / ε ^ 2) ≤ (n : ℝ)) :
    cappedBirthdaySampleConst * alphabetScale k d *
      (min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) / ε +
        Real.log (1 / δ) / ε ^ 2) ≤ (n : ℝ) := by
  refine le_trans ?_ hn
  rw [minimaxUpperBoundConst_def]
  have hK_pos : 0 ≤ alphabetScale k d := alphabetScale_nonneg k d
  have hC_pos : 0 ≤ cappedBirthdaySampleConst := cappedBirthdaySampleConst_pos.le
  have hbr_nn : 0 ≤ min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) / ε +
      Real.log (1 / δ) / ε ^ 2 := by
    have hK4 := four_le_alphabetScale_of_sixteen_le hk hd
    have hmin : 0 ≤ min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) :=
      le_min (by positivity) (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
    have hlogδ : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    positivity
  have hprod_nn : 0 ≤ cappedBirthdaySampleConst * alphabetScale k d *
      (min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) / ε +
        Real.log (1 / δ) / ε ^ 2) := by positivity
  linarith

/-- **Universal minimax optimality of the order-capped birthday estimator**: there exist absolute
constants $c, C > 0$ such that for all $k \ge 16$, integers $d \ge 2$, $0 < \varepsilon \le 1 / 64$,
and $0 < \delta \le 1 / 8$, with $K = k^{1 - 1/d}$, the minimax sample complexity
$n^*(k, d, \varepsilon, \delta)$ satisfies
$c K (\min(d, \varepsilon^{-1}\log K) / \varepsilon + \log(1 / \delta) / \varepsilon^2) \le
n^*(k, d, \varepsilon, \delta) \le
C K (\min(d, \varepsilon^{-1}\log K) / \varepsilon + \log(1 / \delta) / \varepsilon^2)$,
and the upper bound is attained by the birthday estimator at capped order
$d' = \min(d, \lceil 1 + 2\log k / \varepsilon \rceil)$. -/
theorem exists_consts_minimaxSampleComplexity_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {k d : ℕ} {ε δ : ℝ},
        16 ≤ k → 2 ≤ d → 0 < ε → ε ≤ 1 / 64 → 0 < δ → δ ≤ 1 / 8 →
        (c * alphabetScale k d *
          (min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) / ε +
            Real.log (1 / δ) / ε ^ 2) ≤ (minimaxSampleComplexity k d ε δ : ℝ) ∧
        (minimaxSampleComplexity k d ε δ : ℝ) ≤
          C * alphabetScale k d *
            (min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) / ε +
              Real.log (1 / δ) / ε ^ 2)) ∧
        ∀ (n : ℕ) (p : PMF (Fin k)),
          C * alphabetScale k d *
            (min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) / ε +
              Real.log (1 / δ) / ε ^ 2) ≤ (n : ℝ) →
          1 - δ ≤ (sampleMeasure n p).real
            {X : Fin n → Fin k | 0 < sampleCollisionCount (cappedOrder k d ε) X ∧
              |birthdayEstimator (cappedOrder k d ε) X - renyiEntropy d p| ≤ ε} := by
  refine ⟨renyiLowerBoundConst, minimaxUpperBoundConst,
    renyiLowerBoundConst_pos, minimaxUpperBoundConst_pos, ?_⟩
  intro k d ε δ hk hd hε0 hε hδ0 hδ
  refine ⟨minimaxSampleComplexity_bounds hk hd hε0 hε hδ0 hδ, fun n p hn ↦ ?_⟩
  exact cappedBirthdayEstimator_accuracy_of_sample_ge
    (by simp : Fintype.card (Fin k) ≤ k) (by omega) hd hε0 (by linarith) hδ0 (by linarith) p
    (cappedSampleThreshold_le_minimax hk hd hε0 hδ0 hδ hn)

/-- Extended-real (`ebirthdayEstimator`) attainment companion to
`exists_consts_minimaxSampleComplexity_bounds` for Theorem 1. -/
theorem exists_consts_minimaxSampleComplexity_ebirthday_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {k d : ℕ} {ε δ : ℝ},
        16 ≤ k → 2 ≤ d → 0 < ε → ε ≤ 1 / 64 → 0 < δ → δ ≤ 1 / 8 →
        (c * alphabetScale k d *
          (min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) / ε +
            Real.log (1 / δ) / ε ^ 2) ≤ (minimaxSampleComplexity k d ε δ : ℝ) ∧
        (minimaxSampleComplexity k d ε δ : ℝ) ≤
          C * alphabetScale k d *
            (min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) / ε +
              Real.log (1 / δ) / ε ^ 2)) ∧
        ∀ (n : ℕ) (p : PMF (Fin k)),
          C * alphabetScale k d *
            (min (d : ℝ) (ε⁻¹ * Real.log (alphabetScale k d)) / ε +
              Real.log (1 / δ) / ε ^ 2) ≤ (n : ℝ) →
          1 - δ ≤ (sampleMeasure n p).real
            {X : Fin n → Fin k | ∃ y : ℝ,
              ebirthdayEstimator (cappedOrder k d ε) X = (y : EReal) ∧
              |y - renyiEntropy d p| ≤ ε} := by
  refine ⟨renyiLowerBoundConst, minimaxUpperBoundConst,
    renyiLowerBoundConst_pos, minimaxUpperBoundConst_pos, ?_⟩
  intro k d ε δ hk hd hε0 hε hδ0 hδ
  refine ⟨minimaxSampleComplexity_bounds hk hd hε0 hε hδ0 hδ, fun n p hn ↦ ?_⟩
  exact cappedEbirthdayEstimator_accuracy_of_sample_ge
    (by simp : Fintype.card (Fin k) ≤ k) (by omega) hd hε0 (by linarith) hδ0 (by linarith) p
    (cappedSampleThreshold_le_minimax hk hd hε0 hδ0 hδ hn)

/-! ### Joint intended-domain non-vacuity checks -/

/-- Joint intended-domain non-vacuity witness for Theorem 1, Corollary 9, and Corollary 4,
exhibiting an explicit
parameter tuple in both the uncapped regime ($d = 2$) and the strictly capped regime
($d = 1000$, where $d' = \lceil 1 + 2 \log k / \varepsilon \rceil < d$) together with a
nonempty minimax accurate sample size. -/
theorem exists_intended_domain_minimax_regime :
    ∃ (k d_low d_high : ℕ) (ε δ : ℝ),
      16 ≤ k ∧ 2 ≤ d_low ∧ 2 ≤ d_high ∧ 0 < ε ∧ ε ≤ 1 / 64 ∧ 0 < δ ∧ δ ≤ 1 / 8 ∧
      4 ≤ alphabetScale k d_low ∧ 4 ≤ alphabetScale k d_high ∧
      cappedOrder k d_high ε < d_high ∧
      (∃ n : ℕ, 0 < n ∧
        IsMinimaxAccurateSampleSize k d_low ε δ n ∧
        IsMinimaxAccurateSampleSizeEReal k d_high ε δ n) ∧
      1 ≤ minimaxSampleComplexity k d_low ε δ := by
  refine ⟨16, 2, 1000, 1 / 64, 1 / 8, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · exact four_le_alphabetScale_of_sixteen_le le_rfl le_rfl
  · exact four_le_alphabetScale_of_sixteen_le le_rfl (by norm_num)
  · have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_log zero_lt_two h2_le_exp1
      rwa [Real.log_exp] at this
    have hlog16 : Real.log (16 : ℝ) ≤ 4 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      push_cast
      linarith
    have hceil_le : ⌈1 + 2 * Real.log (16 : ℝ) / (1 / 64 : ℝ)⌉₊ ≤ 999 :=
      Nat.ceil_le.mpr (by push_cast; linarith)
    exact (cappedOrder_le_right 16 1000 (1 / 64)).trans_lt (Nat.lt_succ_of_le hceil_le)
  · let B₁ := cappedBirthdaySampleConst * alphabetScale 16 2 *
      (min (2 : ℝ) ((1 / 64 : ℝ)⁻¹ * Real.log (alphabetScale 16 2)) / (1 / 64 : ℝ) +
        Real.log (1 / (1 / 8 : ℝ)) / (1 / 64 : ℝ) ^ 2)
    let B₂ := cappedBirthdaySampleConst * alphabetScale 16 1000 *
      (min (1000 : ℝ) ((1 / 64 : ℝ)⁻¹ * Real.log (alphabetScale 16 1000)) / (1 / 64 : ℝ) +
        Real.log (1 / (1 / 8 : ℝ)) / (1 / 64 : ℝ) ^ 2)
    let n : ℕ := max ⌈B₁⌉₊ ⌈B₂⌉₊
    have hlog_δ : (0 : ℝ) < Real.log (1 / (1 / 8 : ℝ)) := Real.log_pos (by norm_num)
    have hB₁_pos : 0 < B₁ := by
      have hK4 := four_le_alphabetScale_of_sixteen_le le_rfl le_rfl
      have hmin : 0 ≤ min (2 : ℝ) ((1 / 64 : ℝ)⁻¹ * Real.log (alphabetScale 16 2)) :=
        le_min (by positivity) (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
      have hC := cappedBirthdaySampleConst_pos
      dsimp [B₁]; positivity
    have hn_pos : 0 < n := lt_of_lt_of_le (Nat.ceil_pos.mpr hB₁_pos) (le_max_left _ _)
    refine ⟨n, hn_pos, ?_, ?_⟩
    · refine isMinimaxAccurateSampleSize_of_sample_ge (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      exact (Nat.le_ceil B₁).trans (by exact_mod_cast le_max_left ⌈B₁⌉₊ ⌈B₂⌉₊)
    · refine isMinimaxAccurateSampleSizeEReal_of_sample_ge (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      exact (Nat.le_ceil B₂).trans (by exact_mod_cast le_max_right ⌈B₁⌉₊ ⌈B₂⌉₊)
  · have hbound := minimaxSampleComplexity_bounds (k := 16) (d := 2) (ε := 1 / 64) (δ := 1 / 8)
      le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hK4 := four_le_alphabetScale_of_sixteen_le le_rfl le_rfl
    have hmin_nn : 0 ≤ min (2 : ℝ) ((1 / 64 : ℝ)⁻¹ * Real.log (alphabetScale 16 2)) :=
      le_min (by positivity) (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
    have hlogδ : (3 / 2 : ℝ) ≤ Real.log (1 / (1 / 8 : ℝ)) := by
      have := log_two_le_div_three_log_inv_of_le_one_eighth (by norm_num) le_rfl
      have h2 := half_le_log_two
      linarith
    have hpos : 0 < renyiLowerBoundConst * alphabetScale 16 2 *
        (min (2 : ℝ) ((1 / 64 : ℝ)⁻¹ * Real.log (alphabetScale 16 2)) / (1 / 64 : ℝ) +
          Real.log (1 / (1 / 8 : ℝ)) / (1 / 64 : ℝ) ^ 2) := by
      have hc := renyiLowerBoundConst_pos
      positivity
    have hreal : (0 : ℝ) < (minimaxSampleComplexity 16 2 (1 / 64) (1 / 8) : ℝ) :=
      hpos.trans_le hbound.1
    exact Nat.succ_le_of_lt (by exact_mod_cast hreal)

/-- Joint intended-domain non-vacuity witness for Theorem 5,
showing all hypotheses of `minPlateauTestingSampleSize_bounds` and
`plateau_testing_sample_upper_bound` hold jointly on a concrete alphabet, plateau subset, and
parameter tuple with positive sample complexity. -/
theorem exists_intended_domain_plateau_regime :
    ∃ (k : ℕ) (S : Finset (Fin k)) (K η δ : ℝ)
      (hK0 : 0 < K) (hSk : S.card < k) (hη0 : 0 ≤ η) (hη_le : η ≤ K - (S.card : ℝ)),
      4 ≤ K ∧ 1 ≤ S.card ∧ (S.card : ℝ) ≤ K / 2 ∧ S.card < k ∧
      0 < η ∧ η ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 / 8 ∧
      (∃ n : ℕ, 0 < n ∧ IsPlateauTestingSampleSize S K η δ hK0 hSk hη0 hη_le n) ∧
      1 ≤ minPlateauTestingSampleSize S K η δ hK0 hSk hη0 hη_le := by
  let S : Finset (Fin 16) := {0, 1}
  have hS_card : S.card = 2 := by decide
  refine ⟨16, S, 4, 1 / 2, 1 / 8, by norm_num, by omega, by norm_num, ?_,
    le_rfl, by omega, ?_, by omega, by norm_num, by norm_num, by norm_num, le_rfl, ?_, ?_⟩
  · rw [hS_card]; norm_num
  · rw [hS_card]; norm_num
  · have hSk : S.card < 16 := by omega
    have hη_le : (1 / 2 : ℝ) ≤ 4 - (S.card : ℝ) := by rw [hS_card]; norm_num
    let B : ℝ := 16 * ((4 : ℝ) / (1 / 2 : ℝ) ^ 2) *
      (Real.log (S.card : ℝ) + Real.log (1 / (1 / 8 : ℝ)))
    have hlogS : 0 ≤ Real.log (S.card : ℝ) := Real.log_nonneg (by rw [hS_card]; norm_num)
    have hlogδ : 0 < Real.log (1 / (1 / 8 : ℝ)) := Real.log_pos (by norm_num)
    have hB_pos : 0 < B := by dsimp [B]; positivity
    refine ⟨⌈B⌉₊, Nat.ceil_pos.mpr hB_pos, ?_⟩
    rw [isPlateauTestingSampleSize_def]
    refine ⟨plateauMaxCountTest S 4 (1 / 2), Measurable.of_discrete,
      plateauMaxCountTest_eq_zero_or_one S 4 (1 / 2), ?_⟩
    exact plateau_testing_sample_upper_bound (by norm_num) (by omega) hSk (by norm_num)
      (by norm_num) hη_le (by norm_num) (Nat.le_ceil B)
  · have hbound := minPlateauTestingSampleSize_bounds (k := 16) (S := S)
      (K := 4) (η := 1 / 2) (δ := 1 / 8)
      le_rfl (by omega) (by rw [hS_card]; norm_num) (by omega) (by norm_num) (by norm_num)
      (by norm_num) le_rfl
    have hlogS : 0 ≤ Real.log (S.card : ℝ) := Real.log_nonneg (by rw [hS_card]; norm_num)
    have hlogδ : 0 < Real.log (1 / (1 / 8 : ℝ)) := Real.log_pos (by norm_num)
    have hpos : (0 : ℝ) <
        (1 / 16 : ℝ) * (4 / (1 / 2 : ℝ) ^ 2) *
          (Real.log (S.card : ℝ) + Real.log (1 / (1 / 8 : ℝ))) := by positivity
    have hreal : (0 : ℝ) <
        (minPlateauTestingSampleSize S 4 (1 / 2) (1 / 8) (by norm_num) (by omega)
          (by norm_num) (by rw [hS_card]; norm_num) : ℝ) :=
      hpos.trans_le hbound.1
    exact Nat.succ_le_of_lt (by exact_mod_cast hreal)

end Papers.arxiv_2610_28581

end
