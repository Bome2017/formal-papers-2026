module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Harbuzova, Or Ordentlich, Yury
   Polyanskiy, "Price of metric universality in vector quantization is at most 0.11 bit",
   arXiv:2602.05790 (v2), https://arxiv.org/abs/2602.05790. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05790.UnionBound
public import Papers.arxiv_2602_05790.WorstCaseGapBound
public import Papers.arxiv_2602_05790.Waterfilling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.ConditionalProbability

/-!
# Main Theorems: Universal Quantization Guarantee, Codebook Existence, and 0.11-Bit Theorem

This module closes the main formalization of Alina Harbuzova, Or Ordentlich, and Yury Polyanskiy,
*"Price of metric universality in vector quantization is at most 0.11 bit"*, `arXiv:2602.05790v2`,
under standard Lean axioms:

* **Waterfilling rate converse & codebook comparison** (`wfRate_wfDistortionVec_eq`,
  `oracleQuantizer_rate_ge_wfRate`, `codebook_distortion_ge_wfDistortion`,
  `codebook_rate_ge_wfRate`, `wfRate_sub_le`): connects oracle/codebook rates to
  $\mathbf{R}_{\mathrm{wf}}(\Sigma_X, D)$ and establishes a Lipschitz bound on
  $\mathbf{R}_{\mathrm{wf}}(\lambda, \cdot)$.
* **Exact positive-scale invariance** (`finArgmin_const_mul`,
  `universalScheme_reconstruct_smul_pos`, `rcDistortion_symmSpectrum_smul`,
  `codebookDistortion_smul_matrix`).
* **Theorem 3** (`universal_gaussian_guarantee_event`, `universal_gaussian_guarantee`,
  `universal_gaussian_guarantee_sSup`): covering union bound over
  $\mathcal{O}_n \times \{s \in \mathbb{R}_+^n : \sum_j s_j = n\}$ yielding simultaneous
  achievability of $\mathbf{D}_{\mathrm{rc}}(\mathrm{spec}(\Sigma_X), R^\star) + \eta_\circ$
  with shared-seed probability at least $1 - \exp(-n^B)$.
* **Corollary 2.1** (`exists_universal_quantizer`): deterministic
  universal quantizer existence across all $\Sigma_X \succeq 0$ with additive slack
  $\eta \cdot \mathrm{tr}(\Sigma_X) / n$.
* **Theorem 1** (`exists_universal_codebook_rcDistortion_rateGap_le`,
  `exists_universal_codebook_rateGap_le`, `exists_universal_codebook_rateGap_nonvacuous`):
  simultaneous rate-overhead guarantee
  $R \le \mathbf{R}_{\mathrm{wf}}(\Sigma_X, D(\mathbf{C}, \Sigma_X)) + 0.11$ bits per coordinate,
  together with a non-degenerate high-rate identity-covariance witness.

## Main declarations

* `Papers.arxiv_2602_05790.wfRate_wfDistortionVec_eq`
* `Papers.arxiv_2602_05790.oracleQuantizer_rate_ge_wfRate`
* `Papers.arxiv_2602_05790.codebook_distortion_ge_wfDistortion`
* `Papers.arxiv_2602_05790.codebook_rate_ge_wfRate`
* `Papers.arxiv_2602_05790.wfRate_sub_le`
* `Papers.arxiv_2602_05790.universalScheme_reconstruct_smul_pos`
* `Papers.arxiv_2602_05790.universal_gaussian_guarantee_event`
* `Papers.arxiv_2602_05790.universal_gaussian_guarantee`
* `Papers.arxiv_2602_05790.universal_gaussian_guarantee_sSup`
* `Papers.arxiv_2602_05790.exists_universal_quantizer`
* `Papers.arxiv_2602_05790.exists_universal_codebook_rcDistortion_rateGap_le`
* `Papers.arxiv_2602_05790.exists_universal_codebook_rateGap_le`
* `Papers.arxiv_2602_05790.exists_universal_codebook_rateGap_nonvacuous`

## Source correspondence

* `intro.tex` (lines 64–67; `\label{thm:informal}`, lines 79–86;
  `\label{thm:union}`, lines 230–238; `\label{cor:existence}`, lines 245–253).
* `random_coding_gaussian.tex` (`\label{thm:union}`,
  lines 38–46 and 198–258).

## Formalization Notes

None (uses the repaired covering theorems from `Covering.lean`; see `Errata.lean` and
`Papers/arxiv_2602_05790/README.md`).
-/

public section

namespace Papers.arxiv_2602_05790

open MeasureTheory ProbabilityTheory Matrix Real BigOperators
open scoped RealInnerProductSpace NNReal ENNReal Matrix.Norms.L2Operator

/-! ### Private Asymptotic and Probability Helpers -/

private lemma exists_nat_mul_rpow_le_exp_rpow_mr {A p b q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * (n : ℝ) ^ p ≤ Real.exp (b * (n : ℝ) ^ q) := by
  have h0 : (fun x : ℝ ↦ A * x ^ p) =o[Filter.atTop] fun x ↦ Real.exp (b * x ^ q) := by
    refine (((isLittleO_rpow_exp_pos_mul_atTop (p / q) hb).comp_tendsto
      (tendsto_rpow_atTop hq)).const_mul_left A).congr' ?_ (.of_forall fun _ ↦ rfl)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul (by linarith), mul_div_cancel₀ _ hq.ne']
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((h0.bound zero_lt_one).mono fun x hx ↦ by
    have h1 := (le_abs_self _).trans hx
    rwa [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1)
  exact ⟨max 1 (Nat.ceil N), fun n hn ↦
    hN (n : ℝ) ((Nat.le_ceil N).trans (by exact_mod_cast le_trans (le_max_right _ _) hn))⟩

private lemma exists_nat_mul_rpow_le_two_rpow_mr {A p a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * (n : ℝ) ^ p ≤ (2 : ℝ) ^ (a * (n : ℝ) ^ q) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_mul_rpow_le_exp_rpow_mr (A := A) (p := p)
    (mul_pos ha (Real.log_pos (by norm_num : (1 : ℝ) < 2))) hq
  exact ⟨n₀, fun n hn ↦ (hn₀ n hn).trans_eq
    (by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring)⟩

private lemma exists_nat_rpow_ge_mr {A q : ℝ} (hq : 0 < q) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A ≤ (n : ℝ) ^ q := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_rpow_atTop hq).eventually_ge_atTop A)
  exact ⟨Nat.ceil N, fun n hn ↦ hN (n : ℝ) ((Nat.le_ceil N).trans (by exact_mod_cast hn))⟩

private lemma isProb_cond_of_half_mr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : (1 / 2 : ℝ) ≤ μ.real E) :
    IsProbabilityMeasure (μ[|E]) :=
  cond_isProbabilityMeasure fun h0 ↦ by
    have : μ.real E = 0 := by simp [measureReal_def, h0]
    linarith

private lemma log_two_le_one_mr : Real.log 2 ≤ 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [← Real.log_exp 1]
  exact (Real.log_lt_log (by norm_num) (by linarith)).le

private lemma continuous_finset_inf'_mr {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ s.inf' hs (fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · have hcont_s := ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun x ↦ (insert a s).inf' (Finset.insert_nonempty a s) (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (s.inf' hs' (fun i ↦ f i x)) := by
        ext x; rw [Finset.inf'_insert]
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).min hcont_s

private lemma wfDistortionParam_le_self {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) (t : ℝ) :
    wfDistortionParam lam t ≤ t := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [wfDistortionParam_apply]
  have hsum : ∑ i : Fin n, min (lam i) t ≤ (n : ℝ) * t :=
    (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hn_pos.ne'])

private lemma wfRateParam_sub_le_of_le {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) :
    wfRateParam lam t₁ - wfRateParam lam t₂ ≤
      (wfDistortionParam lam t₂ - wfDistortionParam lam t₁) / (2 * t₁ * Real.log 2) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ ht₁₂
  have hpt : ∀ i : Fin n,
      max 0 (Real.log (lam i / t₁)) - max 0 (Real.log (lam i / t₂)) ≤
        (min (lam i) t₂ - min (lam i) t₁) / t₁ := fun i ↦ by
    rcases le_or_gt (lam i) t₁ with h1 | h1
    · have h2 : lam i ≤ t₂ := h1.trans ht₁₂
      have hl1 : Real.log (lam i / t₁) ≤ 0 := by
        rcases eq_or_lt_of_le (hlam i) with h0 | hpos
        · simp [← h0]
        · exact Real.log_nonpos (div_nonneg hpos.le ht₁.le) ((div_le_one ht₁).mpr h1)
      have hl2 : Real.log (lam i / t₂) ≤ 0 := by
        rcases eq_or_lt_of_le (hlam i) with h0 | hpos
        · simp [← h0]
        · exact Real.log_nonpos (div_nonneg hpos.le ht₂.le) ((div_le_one ht₂).mpr h2)
      rw [max_eq_left hl1, max_eq_left hl2, min_eq_left h2, min_eq_left h1, sub_self, sub_self,
        zero_div]
    · have hli_pos : 0 < lam i := lt_trans ht₁ h1
      have hhl1 : 0 ≤ Real.log (lam i / t₁) := Real.log_nonneg ((one_le_div ht₁).mpr h1.le)
      rw [max_eq_right hhl1, min_eq_right h1.le]
      rcases le_or_gt (lam i) t₂ with h2 | h2
      · have hl2 : Real.log (lam i / t₂) ≤ 0 :=
          Real.log_nonpos (div_nonneg hli_pos.le ht₂.le) ((div_le_one ht₂).mpr h2)
        rw [max_eq_left hl2, sub_zero, min_eq_left h2]
        have hln := Real.log_le_sub_one_of_pos (div_pos hli_pos ht₁)
        exact hln.trans_eq (by field_simp [ht₁.ne'])
      · have hhl2 : 0 ≤ Real.log (lam i / t₂) := Real.log_nonneg ((one_le_div ht₂).mpr h2.le)
        rw [max_eq_right hhl2, min_eq_right h2.le,
          ← Real.log_div (div_pos hli_pos ht₁).ne' (div_pos hli_pos ht₂).ne',
          show (lam i / t₁) / (lam i / t₂) = t₂ / t₁ by field_simp [hli_pos.ne', ht₁.ne', ht₂.ne']]
        exact (Real.log_le_sub_one_of_pos (div_pos ht₂ ht₁)).trans_eq (by field_simp [ht₁.ne'])
  have hsum_le : ∑ i : Fin n, (max 0 (Real.log (lam i / t₁)) - max 0 (Real.log (lam i / t₂))) ≤
      (∑ i : Fin n, (min (lam i) t₂ - min (lam i) t₁)) / t₁ := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ ↦ hpt i
  have hconv : ∀ (t : ℝ), wfRateParam lam t =
      (1 / (2 * (n : ℝ) * Real.log 2)) * ∑ i : Fin n, max 0 (Real.log (lam i / t)) :=
    fun t ↦ by
      rw [wfRateParam_apply]
      have hterm : ∀ i : Fin n, max 0 (Real.logb 2 (lam i / t)) =
          max 0 (Real.log (lam i / t)) / Real.log 2 := fun i ↦ by
        rw [Real.logb]
        rcases le_total 0 (Real.log (lam i / t)) with h | h
        · rw [max_eq_right (div_nonneg h hlog2.le), max_eq_right h]
        · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg h hlog2.le), max_eq_left h, zero_div]
      simp_rw [hterm, ← Finset.sum_div]
      field_simp [hn_pos.ne', hlog2.ne']
  rw [hconv t₁, hconv t₂, ← mul_sub, ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
  rw [Finset.sum_sub_distrib, wfDistortionParam_apply, wfDistortionParam_apply]
  field_simp [hn_pos.ne', ht₁.ne', hlog2.ne']

/-! ### Waterfilling Rate Converse, Codebook Lower Bounds, and Rate Lipschitz Bound -/

/-- Inverse identity $\mathbf{R}_{\mathrm{wf}}(\lambda, \mathbf{D}_{\mathrm{wf}}(R, \lambda)) = R$
for $R > 0$ and nonzero $\lambda \in \mathbb{R}_+^n$. -/
theorem wfRate_wfDistortionVec_eq {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ i, lam i) {R : ℝ} (hR : 0 < R) :
    wfRate lam (wfDistortionVec lam R) = R := by
  set t := wfLevelOfRate lam R
  have ht_pos : 0 < t := wfLevelOfRate_pos hn hlam hpos hR
  have hrt : wfRateParam lam t = R := wfRateParam_wfLevelOfRate hn hlam hpos hR
  have hex_pos : ∃ i₀ : Fin n, 0 < lam i₀ := by
    by_contra! hle
    exact absurd (Finset.sum_nonpos fun i _ ↦ hle i) (not_le_of_gt hpos)
  have hD₀ : 0 < wfDistortionVec lam R := by
    rcases hex_pos with ⟨i₀, hi₀⟩
    rw [wfDistortionVec_def, wfDistortionParam_apply]
    refine mul_pos (by positivity) (lt_of_lt_of_le (lt_min hi₀ ht_pos) ?_)
    exact Finset.single_le_sum (fun i _ ↦ le_min (hlam i) ht_pos.le) (Finset.mem_univ i₀)
  have hD₁ : wfDistortionVec lam R < (1 / (n : ℝ)) * ∑ i : Fin n, lam i := by
    have hex_gt : ∃ i₁ : Fin n, t < lam i₁ := by
      by_contra! hle
      have hsum0 : ∑ i : Fin n, max 0 (Real.logb 2 (lam i / t)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ max_eq_left ?_
        rw [Real.logb]
        rcases eq_or_lt_of_le (hlam i) with h0 | hli
        · simp [← h0]
        · exact div_nonpos_of_nonpos_of_nonneg
            (Real.log_nonpos (div_pos hli ht_pos).le ((div_le_one ht_pos).mpr (hle i)))
            (Real.log_pos (by norm_num)).le
      have : wfRateParam lam t = 0 := by rw [wfRateParam_apply, hsum0, mul_zero]
      linarith
    rcases hex_gt with ⟨i₁, hi₁⟩
    rw [wfDistortionVec_def, wfDistortionParam_apply]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    exact Finset.sum_lt_sum (fun i _ ↦ min_le_left _ _)
      ⟨i₁, Finset.mem_univ i₁, by rw [min_eq_right hi₁.le]; exact hi₁⟩
  have hlev : wfLevelOfDistortion lam (wfDistortionVec lam R) = t :=
    wfLevelOfDistortion_eq_of_wfDistortionParam_eq hn hlam hD₀ hD₁ ht_pos
      (wfDistortionVec_def lam R).symm
  rw [wfRate_def, hlev, hrt]

/-- Oracle waterfilling rate converse (`intro.tex`, lines 64–67): any $(n, M)$ oracle quantizer
with $M \le 2^{n R}$ attaining expected distortion at most $D$ satisfies
$\mathbf{R}_{\mathrm{wf}}(\mathrm{spec}(\Sigma_X), D) \le R$. -/
theorem oracleQuantizer_rate_ge_wfRate {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {R D : ℝ}
    (hMR : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R)) {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef) (Q : OracleQuantizer n M)
    (hdist : (1 / (n : ℝ)) *
        ∫ w, quadDistortion SigmaX w (Q.reconstruct w)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤ D) :
    wfRate (symmSpectrum SigmaX) D ≤ R := by
  set lam := symmSpectrum SigmaX
  have hlam : ∀ i, 0 ≤ lam i := symmSpectrum_nonneg hSigma
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hR_nn : 0 ≤ R := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
      le_trans (by exact_mod_cast hM) hMR
    have hnR : 0 ≤ (n : ℝ) * R := by
      by_contra! hlt
      have h2 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hlt
      linarith
    exact nonneg_of_mul_nonneg_right hnR hn_pos
  by_cases hD₀ : 0 < D
  · by_cases hsum0 : ∑ i : Fin n, lam i = 0
    · have hall0 : ∀ i : Fin n, lam i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hlam j).mp hsum0 i (Finset.mem_univ i)
      have hwf0 : wfRate lam D = 0 := by rw [wfRate_def, wfRateParam_apply]; simp [hall0]
      linarith
    · have hpos : 0 < ∑ i : Fin n, lam i :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hlam i) (Ne.symm hsum0)
      have hconv := oracleQuantizer_distortion_ge_wfDistortion hn hM hMR hSigma Q
      have hwfD : wfDistortionVec lam R ≤ D := by
        have hconv_div : wfDistortion R SigmaX ≤
            (∫ w, quadDistortion SigmaX w (Q.reconstruct w)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) / (n : ℝ) :=
          (le_div_iff₀' hn_pos).mpr hconv
        have hdist_div : (∫ w, quadDistortion SigmaX w (Q.reconstruct w)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) / (n : ℝ) ≤ D := by
          linarith [show (1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX w (Q.reconstruct w)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
            (∫ w, quadDistortion SigmaX w (Q.reconstruct w)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) / (n : ℝ) by ring]
        rw [← wfDistortion_def]
        exact hconv_div.trans hdist_div
      rcases eq_or_lt_of_le hR_nn with rfl | hR_pos
      · have hmean : (1 / (n : ℝ)) * ∑ i : Fin n, lam i ≤ D :=
          (wfDistortionVec_of_rate_nonpos hlam le_rfl).symm ▸ hwfD
        rw [wfRate_eq_zero_of_not hlam hD₀ (fun h ↦ not_lt_of_ge hmean h.2)]
      · set D₀ := wfDistortionVec lam R
        have hD₀_pos : 0 < D₀ := by
          have hex : ∃ i₀ : Fin n, 0 < lam i₀ := by
            by_contra! hle
            exact absurd (Finset.sum_nonpos fun i _ ↦ hle i) (not_le_of_gt hpos)
          rcases hex with ⟨i₀, hi₀⟩
          rw [show D₀ = wfDistortionVec lam R from rfl, wfDistortionVec_def,
            wfDistortionParam_apply]
          exact mul_pos (by positivity) (lt_of_lt_of_le
            (lt_min hi₀ (wfLevelOfRate_pos hn hlam hpos hR_pos))
            (Finset.single_le_sum (fun i _ ↦
              le_min (hlam i) (wfLevelOfRate_pos hn hlam hpos hR_pos).le) (Finset.mem_univ i₀)))
        calc
          wfRate lam D ≤ wfRate lam D₀ := wfRate_antitoneOn hlam hD₀_pos hD₀ hwfD
          _ = R := wfRate_wfDistortionVec_eq hn hlam hpos hR_pos
  · push Not at hD₀
    rw [wfRate_of_nonpos lam hD₀]
    exact hR_nn

/-- Continuity of `codebookMinDistortion C SigmaX` in $w \in \mathbb{R}^n$ for any finite
codebook `C`. -/
theorem continuous_codebookMinDistortion {n : ℕ} (C : Finset (EuclideanSpace ℝ (Fin n)))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun w ↦ codebookMinDistortion C SigmaX w := by
  by_cases hC : C.Nonempty
  · rw [show (fun w ↦ codebookMinDistortion C SigmaX w) =
        fun w ↦ C.inf' hC (fun c ↦ quadDistortion SigmaX w c) from
      funext fun w ↦ codebookMinDistortion_of_nonempty hC SigmaX w]
    exact continuous_finset_inf'_mr C hC (fun c w ↦ quadDistortion SigmaX w c) fun c _ ↦
      (continuous_quadDistortion_pair SigmaX).comp (continuous_id.prodMk continuous_const)
  · rw [show (fun w ↦ codebookMinDistortion C SigmaX w) = fun _ ↦ 0 from
      funext fun w ↦ by simp [codebookMinDistortion_def, hC]]
    exact continuous_const

private noncomputable def codebookOracleQuantizer {n : ℕ}
    (C : Finset (EuclideanSpace ℝ (Fin n))) (hC : C.Nonempty)
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    OracleQuantizer n C.card := by
  classical
  let e : C ≃ Fin C.card := C.equivFin
  let dec : Fin C.card → EuclideanSpace ℝ (Fin n) := fun i ↦ (e.symm i).1
  refine
    { enc := fun w ↦ finArgmin hC.card_pos (fun i ↦ quadDistortion SigmaX w (dec i))
      dec := dec
      measurable_enc := measurable_finArgmin hC.card_pos fun i ↦
        ((continuous_quadDistortion_pair SigmaX).comp
          (continuous_id.prodMk continuous_const)).measurable }

private lemma codebookOracleQuantizer_quadDistortion_eq {n : ℕ}
    (C : Finset (EuclideanSpace ℝ (Fin n))) (hC : C.Nonempty)
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    quadDistortion SigmaX w ((codebookOracleQuantizer C hC SigmaX).reconstruct w) =
      codebookMinDistortion C SigmaX w := by
  classical
  rw [codebookMinDistortion_of_nonempty hC]
  set Q := codebookOracleQuantizer C hC SigmaX
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hC _ fun c hc ↦ ?_
    let e : C ≃ Fin C.card := C.equivFin
    let i₀ : Fin C.card := e ⟨c, hc⟩
    have hdec : Q.dec i₀ = c := by simp [Q, codebookOracleQuantizer, i₀, e]
    rw [OracleQuantizer.reconstruct_apply, ← hdec]
    exact finArgmin_le hC.card_pos (fun i ↦ quadDistortion SigmaX w (Q.dec i)) i₀
  · have hmem : Q.reconstruct w ∈ C := by
      simp only [Q, OracleQuantizer.reconstruct_apply, codebookOracleQuantizer]
      exact (C.equivFin.symm _).2
    exact Finset.inf'_le (fun c ↦ quadDistortion SigmaX w c) hmem

/-- Waterfilling distortion lower bound for a finite codebook (`intro.tex`, lines 64–67):
for any nonempty codebook $\mathbf{C}$ with $|\mathbf{C}| \le 2^{n R}$ and $\Sigma_X \succeq 0$,
$\mathbf{D}_{\mathrm{wf}}(R, \Sigma_X) \le D(\mathbf{C}, \Sigma_X)$. -/
theorem codebook_distortion_ge_wfDistortion {n : ℕ} (hn : 0 < n)
    {C : Finset (EuclideanSpace ℝ (Fin n))} (hC : C.Nonempty) {R : ℝ}
    (hCR : (C.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R)) {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef) :
    wfDistortion R SigmaX ≤ codebookDistortion C SigmaX := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hconv := oracleQuantizer_distortion_ge_wfDistortion hn hC.card_pos hCR hSigma
    (codebookOracleQuantizer C hC SigmaX)
  have hint_eq : ∫ w, quadDistortion SigmaX w ((codebookOracleQuantizer C hC SigmaX).reconstruct w)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ∫ w, codebookMinDistortion C SigmaX w ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    integral_congr_ae (.of_forall fun w ↦ codebookOracleQuantizer_quadDistortion_eq C hC SigmaX w)
  rw [hint_eq] at hconv
  rw [codebookDistortion_apply]
  have h1 := div_le_div_of_nonneg_right hconv hn_pos.le
  rw [mul_div_cancel_left₀ _ hn_pos.ne'] at h1
  exact h1.trans_eq (by ring)

/-- Waterfilling rate lower bound for a finite codebook (`intro.tex`, lines 64–67):
$\mathbf{R}_{\mathrm{wf}}(\mathrm{spec}(\Sigma_X), D(\mathbf{C}, \Sigma_X)) \le
\frac{1}{n}\log_2 |\mathbf{C}|$. -/
theorem codebook_rate_ge_wfRate {n : ℕ} (hn : 0 < n)
    {C : Finset (EuclideanSpace ℝ (Fin n))} (hC : C.Nonempty) {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef) :
    wfRate (symmSpectrum SigmaX) (codebookDistortion C SigmaX) ≤
      Real.logb 2 (C.card : ℝ) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hC_pos : 0 < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
  refine oracleQuantizer_rate_ge_wfRate hn hC.card_pos ?_ hSigma
    (codebookOracleQuantizer C hC SigmaX) ?_
  · rw [mul_div_cancel₀ _ hn_ne, Real.rpow_logb (by norm_num) (by norm_num) hC_pos]
  · rw [codebookDistortion_apply]
    exact le_of_eq (by
      congr 1; exact integral_congr_ae (.of_forall fun w ↦
        codebookOracleQuantizer_quadDistortion_eq C hC SigmaX w))

/-- Monotone distortion-threshold form of `codebook_rate_ge_wfRate`: if
$D(\mathbf{C}, \Sigma_X) \le D$, then $\mathbf{R}_{\mathrm{wf}}(\mathrm{spec}(\Sigma_X), D) \le
\frac{1}{n}\log_2 |\mathbf{C}|$. -/
theorem codebook_rate_ge_wfRate_of_le {n : ℕ} (hn : 0 < n)
    {C : Finset (EuclideanSpace ℝ (Fin n))} (hC : C.Nonempty) {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef) {D : ℝ} (hD : codebookDistortion C SigmaX ≤ D) :
    wfRate (symmSpectrum SigmaX) D ≤ Real.logb 2 (C.card : ℝ) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hC_pos : 0 < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
  refine oracleQuantizer_rate_ge_wfRate hn hC.card_pos ?_ hSigma
    (codebookOracleQuantizer C hC SigmaX) ?_
  · rw [mul_div_cancel₀ _ hn_ne, Real.rpow_logb (by norm_num) (by norm_num) hC_pos]
  · have hint_eq : ∫ w, quadDistortion SigmaX w
        ((codebookOracleQuantizer C hC SigmaX).reconstruct w)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
        ∫ w, codebookMinDistortion C SigmaX w ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      integral_congr_ae (.of_forall fun w ↦
        codebookOracleQuantizer_quadDistortion_eq C hC SigmaX w)
    calc
      (1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX w
          ((codebookOracleQuantizer C hC SigmaX).reconstruct w)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))
        = codebookDistortion C SigmaX := by rw [hint_eq, ← codebookDistortion_apply]
      _ ≤ D := hD

/-- One-sided Lipschitz continuity of $\mathbf{R}_{\mathrm{wf}}(\lambda, \cdot)$ on $(0, \infty)$:
for $0 < D_1 \le D_2$,
$\mathbf{R}_{\mathrm{wf}}(\lambda, D_1) - \mathbf{R}_{\mathrm{wf}}(\lambda, D_2) \le
\frac{D_2 - D_1}{2 D_1 \ln 2}$. -/
theorem wfRate_sub_le {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {D₁ D₂ : ℝ} (hD₁ : 0 < D₁) (hD₁₂ : D₁ ≤ D₂) :
    wfRate lam D₁ - wfRate lam D₂ ≤ (D₂ - D₁) / (2 * D₁ * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD₂ : 0 < D₂ := lt_of_lt_of_le hD₁ hD₁₂
  by_cases hact1 : D₁ < (1 / (n : ℝ)) * ∑ i : Fin n, lam i
  · set t₁ := wfLevelOfDistortion lam D₁
    have ht₁_pos : 0 < t₁ := wfLevelOfDistortion_pos hn hlam hD₁ hact1
    have hD₁_eq : wfDistortionParam lam t₁ = D₁ :=
      wfDistortionParam_wfLevelOfDistortion hn hlam hD₁ hact1
    have hD₁_le_t₁ : D₁ ≤ t₁ := hD₁_eq ▸ wfDistortionParam_le_self hn lam t₁
    have hinv_t₁ : 1 / (2 * t₁ * Real.log 2) ≤ 1 / (2 * D₁ * Real.log 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    by_cases hact2 : D₂ < (1 / (n : ℝ)) * ∑ i : Fin n, lam i
    · set t₂ := wfLevelOfDistortion lam D₂
      have ht₂_pos : 0 < t₂ := wfLevelOfDistortion_pos hn hlam hD₂ hact2
      have hD₂_eq : wfDistortionParam lam t₂ = D₂ :=
        wfDistortionParam_wfLevelOfDistortion hn hlam hD₂ hact2
      have ht₁₂ : t₁ ≤ t₂ := by
        by_contra! hgt
        have hd2_lt_mean : wfDistortionParam lam t₂ < (1 / (n : ℝ)) * ∑ i, lam i := by
          linarith
        have hex : ∃ i₀ : Fin n, t₂ < lam i₀ := by
          by_contra! hall
          have hsum_le : ∑ i : Fin n, min (lam i) t₂ = ∑ i : Fin n, lam i :=
            Finset.sum_congr rfl fun i _ ↦ min_eq_left (hall i)
          have hmean : wfDistortionParam lam t₂ = (1 / (n : ℝ)) * ∑ i, lam i := by
            rw [wfDistortionParam_apply, hsum_le]
          linarith
        rcases hex with ⟨i₀, hi₀⟩
        have hlt : wfDistortionParam lam t₂ < wfDistortionParam lam t₁ := by
          rw [wfDistortionParam_apply, wfDistortionParam_apply]
          refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun i _ ↦ min_le_min le_rfl hgt.le)
            ⟨i₀, Finset.mem_univ i₀, by rw [min_eq_right hi₀.le]; exact lt_min hi₀ hgt⟩)
            (by positivity)
        linarith
      have hstep := wfRateParam_sub_le_of_le hn hlam ht₁_pos ht₁₂
      rw [← wfRate_def, ← wfRate_def, hD₁_eq, hD₂_eq] at hstep
      have hmul := mul_le_mul_of_nonneg_left hinv_t₁ (sub_nonneg.mpr hD₁₂)
      linarith [show (D₂ - D₁) / (2 * t₁ * Real.log 2) =
          (D₂ - D₁) * (1 / (2 * t₁ * Real.log 2)) by ring,
        show (D₂ - D₁) / (2 * D₁ * Real.log 2) =
          (D₂ - D₁) * (1 / (2 * D₁ * Real.log 2)) by ring]
    · have hwf2 : wfRate lam D₂ = 0 := wfRate_eq_zero_of_not hlam hD₂ (fun h ↦ hact2 h.2)
      set t_hi : ℝ := ∑ i : Fin n, lam i
      have hsum_nn : 0 ≤ ∑ i : Fin n, lam i := Finset.sum_nonneg fun i _ ↦ hlam i
      have ht_hi_ge : t₁ ≤ t_hi := by
        by_contra! hgt
        have hD₁_eq_mean : D₁ = (1 / (n : ℝ)) * ∑ i, lam i := by
          rw [← hD₁_eq, wfDistortionParam_apply]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ min_eq_left
            ((Finset.single_le_sum (fun j _ ↦ hlam j) (Finset.mem_univ i)).trans hgt.le)
        linarith
      have hD_hi : wfDistortionParam lam t_hi = (1 / (n : ℝ)) * ∑ i : Fin n, lam i := by
        rw [wfDistortionParam_apply]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦
          min_eq_left (Finset.single_le_sum (fun j _ ↦ hlam j) (Finset.mem_univ i))
      have hR_hi : wfRateParam lam t_hi = 0 := by
        have ht_hi_pos : 0 < t_hi := lt_of_lt_of_le ht₁_pos ht_hi_ge
        rw [wfRateParam_apply]
        have h0 : ∑ i : Fin n, max 0 (Real.logb 2 (lam i / t_hi)) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ max_eq_left ?_
          rw [Real.logb]
          rcases eq_or_lt_of_le (hlam i) with h0' | hli
          · simp [← h0']
          · exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (div_pos hli ht_hi_pos).le
              ((div_le_one ht_hi_pos).mpr
                (Finset.single_le_sum (fun j _ ↦ hlam j) (Finset.mem_univ i)))) hlog2.le
        rw [h0, mul_zero]
      have hstep := wfRateParam_sub_le_of_le hn hlam ht₁_pos ht_hi_ge
      rw [← wfRate_def, hR_hi, sub_zero, hD₁_eq, hD_hi] at hstep
      have hmean_le_D₂ : (1 / (n : ℝ)) * ∑ i, lam i ≤ D₂ := not_lt.mp hact2
      have hnum_le : (1 / (n : ℝ)) * ∑ i, lam i - D₁ ≤ D₂ - D₁ := by linarith
      have hden_le : 2 * D₁ * Real.log 2 ≤ 2 * t₁ * Real.log 2 := by nlinarith
      have hfrac : ((1 / (n : ℝ)) * ∑ i, lam i - D₁) / (2 * t₁ * Real.log 2) ≤
          (D₂ - D₁) / (2 * D₁ * Real.log 2) :=
        div_le_div₀ (by linarith) hnum_le (by positivity) hden_le
      linarith
  · rw [wfRate_eq_zero_of_not hlam hD₁ (fun h ↦ hact1 h.2)]
    have h0 : 0 ≤ wfRate lam D₂ := wfRate_nonneg lam D₂
    have h1 : 0 ≤ (D₂ - D₁) / (2 * D₁ * Real.log 2) :=
      div_nonneg (sub_nonneg.mpr hD₁₂) (by positivity)
    linarith

/-! ### Exact Positive-Scale Invariance -/

/-- Multiplying an objective by a positive scalar preserves `finArgmin`. -/
theorem finArgmin_const_mul {M : ℕ} (hM : 0 < M) {a : ℝ} (ha : 0 < a) (f : Fin M → ℝ) :
    finArgmin hM (fun i ↦ a * f i) = finArgmin hM f := by
  refine (finArgmin_eq_iff hM (fun i ↦ a * f i) (finArgmin hM f)).mpr ?_
  have hbase := (finArgmin_eq_iff hM f (finArgmin hM f)).mp rfl
  exact ⟨fun j hjk ↦ mul_lt_mul_of_pos_left (hbase.1 j hjk) ha,
    fun j ↦ mul_le_mul_of_nonneg_left (hbase.2 j) ha.le⟩

/-- Exact positive-scale invariance of `universalScheme`: scaling $\Sigma_X \succeq 0$ by
$a > 0$ does not change the reconstructed vector $\widehat{W}(\Sigma_X, s)$. -/
theorem universalScheme_reconstruct_smul_pos (n M_code K : ℕ) (hM : 0 < M_code) (α : ℝ)
    {Rstar : ℝ} (hR : 0 < Rstar) (C : ℝ → Fin M_code → EuclideanSpace ℝ (Fin n))
    (hC : Measurable C) (w : EuclideanSpace ℝ (Fin n)) {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (universalScheme n M_code K hM α Rstar C hC).reconstruct w (a • SigmaX) s =
      (universalScheme n M_code K hM α Rstar C hC).reconstruct w SigmaX s := by
  have haSigma : (a • SigmaX).PosSemidef := hSigma.smul ha.le
  rw [universalScheme_reconstruct_eq_of_posSemidef n M_code K hM α Rstar C hC w haSigma s,
    universalScheme_reconstruct_eq_of_posSemidef n M_code K hM α Rstar C hC w hSigma s,
    tauClamped_smul_pos α w hSigma ha hR]
  congr 2
  simp_rw [quadDistortion_smul_matrix]
  exact finArgmin_const_mul hM ha _

/-- 1-homogeneity of $\mathbf{D}_{\mathrm{rc}}(\mathrm{spec}(\Sigma_X), R^\star)$ under positive
scalar multiplication of $\Sigma_X \succeq 0$. -/
theorem rcDistortion_symmSpectrum_smul {n : ℕ} (hn : 0 < n) {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef) {a Rstar : ℝ} (ha : 0 < a) (hR : 0 < Rstar) :
    rcDistortion (symmSpectrum (a • SigmaX)) Rstar =
      a * rcDistortion (symmSpectrum SigmaX) Rstar := by
  obtain ⟨U, hU, hSigma_eq⟩ := exists_orthogonal_diagonal_symmSpectrum hSigma.isHermitian
  set lam := symmSpectrum SigmaX
  have haSigma : a • SigmaX = U * Matrix.diagonal (a • lam) * Uᵀ := by
    rw [hSigma_eq, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 1; congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  obtain ⟨σ, hσ⟩ := exists_perm_symmSpectrum_orthogonal_diagonal hU (a • lam)
  have heq : symmSpectrum (a • SigmaX) = (a • lam) ∘ σ := by rw [haSigma]; ext i; exact hσ i
  rw [heq, rcDistortion_comp_equiv, rcDistortion_smul hn (symmSpectrum_nonneg hSigma) ha hR]

/-- 1-homogeneity of expected codebook distortion $D(\mathbf{C}, a \Sigma_X) =
a D(\mathbf{C}, \Sigma_X)$ for $a \ge 0$. -/
theorem codebookDistortion_smul_matrix {n : ℕ} (C : Finset (EuclideanSpace ℝ (Fin n)))
    {a : ℝ} (ha : 0 ≤ a) (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    codebookDistortion C (a • SigmaX) = a * codebookDistortion C SigmaX := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_smul, zero_mul, codebookDistortion_apply]
    have hpt : ∀ w, codebookMinDistortion C (0 : Matrix (Fin n) (Fin n) ℝ) w = 0 := fun w ↦ by
      by_cases hC : C.Nonempty
      · rw [codebookMinDistortion_of_nonempty hC]
        exact le_antisymm (Finset.inf'_le_of_le _ hC.choose_spec (by simp))
          (Finset.le_inf' hC _ fun c _ ↦ by simp)
      · simp [codebookMinDistortion_def, hC]
    simp [hpt]
  · have hmin : ∀ w, codebookMinDistortion C (a • SigmaX) w =
        a * codebookMinDistortion C SigmaX w := fun w ↦ by
      by_cases hC : C.Nonempty
      · rw [codebookMinDistortion_of_nonempty hC, codebookMinDistortion_of_nonempty hC]
        simp_rw [quadDistortion_smul_matrix]
        refine le_antisymm ?_ ?_
        · refine le_of_mul_le_mul_left ?_ (inv_pos.mpr ha_pos)
          rw [← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul]
          refine Finset.le_inf' hC _ fun c hc ↦ ?_
          have h1 := Finset.inf'_le (fun x ↦ a * quadDistortion SigmaX w x) hc
          exact (inv_mul_le_iff₀ ha_pos).mpr h1
        · refine Finset.le_inf' hC _ fun c hc ↦ ?_
          exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hc) ha_pos.le
      · simp [codebookMinDistortion_def, hC]
    rw [codebookDistortion_apply, codebookDistortion_apply]
    simp_rw [hmin, integral_const_mul]; ring

/-! ### Theorem 3: Simultaneous Gaussian Guarantee -/

private lemma cond_err_ub_mr {n cardU cardS : ℕ} {Rstar eps0 α B' c : ℝ}
    (hn_ge1 : (1 : ℝ) ≤ (n : ℝ)) (hR : 0 < Rstar) (hε : 0 < eps0) (hB' : 3 ≤ B')
    (hc_le_half : c * (n : ℝ) ^ (4 * α - 1) ≤ 1 / 2)
    (hcardU_ub : (cardU : ℝ) ≤ (3 / (2 : ℝ) ^ (-(5 : ℝ) * (n : ℝ) * Rstar)) ^ (n ^ 2))
    (hcardS_ub : (cardS : ℝ) ≤ (16 / (2 : ℝ) ^ (-(5 : ℝ) * (n : ℝ) * Rstar)) ^ n)
    (hn4 : (2 + (6 + 10 * Rstar) * Real.log 2) * (n : ℝ) ^ B' ≤
      (2 : ℝ) ^ (eps0 / 2 * (n : ℝ) ^ (1 : ℝ))) :
    ((cardU * cardS : ℕ) : ℝ) *
      Real.exp (-(2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * α - 1)))) ≤
      (1 / 2 : ℝ) * Real.exp (-((n : ℝ) ^ B')) := by
  set γ : ℝ := (2 : ℝ) ^ (-(5 : ℝ) * (n : ℝ) * Rstar)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ_eq : γ = (2 : ℝ) ^ (-(5 * (n : ℝ) * Rstar)) := by
    dsimp [γ]; congr 1; ring
  have h3g : 3 / γ ≤ (2 : ℝ) ^ (2 + 5 * (n : ℝ) * Rstar) := by
    have hdiv : 3 / γ = 3 * (2 : ℝ) ^ (5 * (n : ℝ) * Rstar) := by
      rw [hγ_eq, div_eq_mul_inv, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
    rw [hdiv, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h16g : 16 / γ ≤ (2 : ℝ) ^ (4 + 5 * (n : ℝ) * Rstar) := by
    have hdiv : 16 / γ = 16 * (2 : ℝ) ^ (5 * (n : ℝ) * Rstar) := by
      rw [hγ_eq, div_eq_mul_inv, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
    rw [hdiv, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hcardU : (cardU : ℝ) ≤ (2 : ℝ) ^ ((2 + 5 * (n : ℝ) * Rstar) * (n : ℝ) ^ 2) := by
    refine hcardU_ub.trans ((pow_le_pow_left₀ (by positivity) h3g (n ^ 2)).trans_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; rfl
  have hcardS : (cardS : ℝ) ≤ (2 : ℝ) ^ ((4 + 5 * (n : ℝ) * Rstar) * (n : ℝ)) := by
    refine hcardS_ub.trans ((pow_le_pow_left₀ (by positivity) h16g n).trans_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hpoly_exp : (2 + 5 * (n : ℝ) * Rstar) * (n : ℝ) ^ 2 + (4 + 5 * (n : ℝ) * Rstar) * (n : ℝ) ≤
      (6 + 10 * Rstar) * (n : ℝ) ^ 3 := by
    have hn2_le_n3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith only [hn_ge1]
    have hn_le_n3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith only [hn_ge1, hn2_le_n3]
    nlinarith only [hR.le, hn_ge1, hn2_le_n3, hn_le_n3]
  have hcard_prod : ((cardU * cardS : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((6 + 10 * Rstar) * (n : ℝ) ^ 3) := by
    rw [Nat.cast_mul]
    refine (mul_le_mul hcardU hcardS (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hpoly_exp
  have hn3_le_nB' : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ B' := by
    simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hn_ge1 hB'
  have h1_le_nB' : 1 ≤ (n : ℝ) ^ B' := Real.one_le_rpow hn_ge1 (by linarith only [hB'])
  have h4_bd := hn4
  rw [Real.rpow_one, mul_comm (eps0 / 2)] at h4_bd
  have hlog_bd : Real.log 2 + (6 + 10 * Rstar) * (n : ℝ) ^ 3 * Real.log 2 + (n : ℝ) ^ B' ≤
      (2 + (6 + 10 * Rstar) * Real.log 2) * (n : ℝ) ^ B' := by
    have h1 : Real.log 2 ≤ 1 * (n : ℝ) ^ B' := by
      calc Real.log 2 ≤ 1 := log_two_le_one_mr
        _ ≤ 1 * (n : ℝ) ^ B' := by simpa using h1_le_nB'
    have h2 : (6 + 10 * Rstar) * (n : ℝ) ^ 3 * Real.log 2 ≤
        (6 + 10 * Rstar) * Real.log 2 * (n : ℝ) ^ B' := by
      calc (6 + 10 * Rstar) * (n : ℝ) ^ 3 * Real.log 2
          = (6 + 10 * Rstar) * Real.log 2 * (n : ℝ) ^ 3 := by ring
        _ ≤ (6 + 10 * Rstar) * Real.log 2 * (n : ℝ) ^ B' :=
            mul_le_mul_of_nonneg_left hn3_le_nB' (by positivity)
    linarith only [h1, h2]
  have hexp_mon : (n : ℝ) * (eps0 / 2) ≤
      (n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * α - 1)) := by
    have hhalf : (1 / 2 : ℝ) ≤ 1 - c * (n : ℝ) ^ (4 * α - 1) := by linarith only [hc_le_half]
    have hnn : 0 ≤ (n : ℝ) * eps0 := by positivity
    calc (n : ℝ) * (eps0 / 2) = (n : ℝ) * eps0 * (1 / 2) := by ring
      _ ≤ (n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * α - 1)) :=
          mul_le_mul_of_nonneg_left hhalf hnn
  have h4' : Real.log 2 + (6 + 10 * Rstar) * (n : ℝ) ^ 3 * Real.log 2 + (n : ℝ) ^ B' ≤
      (2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * α - 1))) :=
    hlog_bd.trans (h4_bd.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_mon))
  have hstep_exp : (2 : ℝ) ^ ((6 + 10 * Rstar) * (n : ℝ) ^ 3) *
      Real.exp (-(2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * α - 1)))) ≤
      (1 / 2 : ℝ) * Real.exp (-((n : ℝ) ^ B')) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, show (1 / 2 : ℝ) =
      Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num,
      ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcomm : Real.log 2 * ((6 + 10 * Rstar) * (n : ℝ) ^ 3) =
        (6 + 10 * Rstar) * (n : ℝ) ^ 3 * Real.log 2 := mul_comm _ _
    linarith only [h4', hcomm]
  exact (mul_le_mul_of_nonneg_right hcard_prod (Real.exp_pos _).le).trans hstep_exp

/-- **Theorem 3 (Covering Event Form)**: explicit shared-randomness universal
quantizer with positive-scale invariance and a measurable good-seed event $G \subseteq \mathbb{R}$
of probability $\ge 1 - \exp(-n^B)$. -/
theorem universal_gaussian_guarantee_event {Rstar eps0 eta0 B : ℝ}
    (hR : 0 < Rstar) (hε : 0 < eps0) (hη : 0 < eta0) (hB : 0 < B) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (M : ℕ) (Q : SharedUniversalQuantizer n M) (G : Set ℝ),
        0 < M ∧ (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) ∧
        MeasurableSet G ∧
        1 - Real.exp (-((n : ℝ) ^ B)) ≤ (volume.restrict (Set.Icc (0 : ℝ) 1)).real G ∧
        (∀ (w : EuclideanSpace ℝ (Fin n)) (SigmaX : Matrix (Fin n) (Fin n) ℝ)
            (a : ℝ) (s : ℝ), SigmaX.PosSemidef → 0 < a →
          Q.reconstruct w (a • SigmaX) s = Q.reconstruct w SigmaX s) ∧
        ∀ s ∈ G, ∀ SigmaX : Matrix (Fin n) (Fin n) ℝ,
          SigmaX.PosSemidef → SigmaX.trace = (n : ℝ) →
            Integrable (fun w ↦ quadDistortion SigmaX w (Q.reconstruct w SigmaX s))
              (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
            (1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX w (Q.reconstruct w SigmaX s)
                ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
              rcDistortion (symmSpectrum SigmaX) Rstar + eta0 := by
  set α : ℝ := 1 / 8
  set B' : ℝ := B + 11
  set A : ℝ := 2
  set p : ℝ := 2 * α + 2 * B' + A + 3
  set eta1 : ℝ := eta0 / 3
  have hα₀ : 0 < α := by norm_num [α]
  have hα₁ : α < 1 / 4 := by norm_num [α]
  have hη₁ : 0 < eta1 := by positivity
  have hB' : 10 < B' := by linarith [hB]
  have hp₁ : 2 * α + 5 ≤ p := by dsimp [p, B', A]; linarith [hB]
  have hp₂ : 2 * α + 2 * B' + A + 3 ≤ p := le_rfl
  obtain ⟨n₁, c, hn₁, _, hcond⟩ := universalScheme_fixed_sigma_gaussian_cond_with_map
    hα₀ hα₁ hR hε hη₁ hB' hp₁
  obtain ⟨n₂, C_pert, hn₂, hC_pert, hpert⟩ := dist_perturb_union_abs hα₀ hα₁ hR hB' hp₂
  obtain ⟨n₃, hn₃⟩ := exists_nat_rpow_ge_mr (A := 2 * c) (q := (1 / 2 : ℝ)) (by norm_num)
  obtain ⟨n₄, hn₄⟩ := exists_nat_mul_rpow_le_two_rpow_mr
    (A := 2 + (6 + 10 * Rstar) * Real.log 2) (p := B') (a := eps0 / 2) (q := 1)
    (half_pos hε) one_pos
  obtain ⟨n₅, hn₅⟩ := exists_nat_mul_rpow_le_two_rpow_mr
    (A := 2 * C_pert / eta1) (p := 4 * B' + 7) (a := Rstar) (q := 1) hR one_pos
  obtain ⟨n₆, hn₆⟩ := exists_nat_mul_rpow_le_two_rpow_mr
    (A := 2 / eta1) (p := 0) (a := 5 * Rstar) (q := 1) (by positivity) one_pos
  set n₇ : ℕ := Nat.ceil (1 / eta1)
  refine ⟨max 1 (max n₁ (max n₂ (max n₃ (max n₄ (max n₅ (max n₆ n₇)))))), by omega, fun n hn ↦ ?_⟩
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  set K := Nat.ceil ((n : ℝ) ^ p) + 1
  set M_code := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0))) / (K + 1)
  obtain ⟨hM_pos, C_map, hC_meas, hprod_le, hC_map, hEC_half, hEC_compl, hSigma_all⟩ :=
    hcond n (by omega)
  set γ : ℝ := (2 : ℝ) ^ (-(5 : ℝ) * (n : ℝ) * Rstar)
  have hγ₀ : 0 < γ := Real.rpow_pos_of_pos (by norm_num) _
  have hγ₁ : γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
    have : 0 ≤ 5 * (n : ℝ) * Rstar := by positivity
    linarith)
  obtain ⟨netU, _, hnetU_orth, hnetU_card, hnetU_cov⟩ := exists_orthogonalGroup_net n hγ₀ hγ₁
  obtain ⟨netS, _, hnetS_sim, hnetS_card, hnetS_cov⟩ := exists_simplex_net n hγ₀ hγ₁
  set μC := Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))
  set E_C := codebookNormEvent n M_code B'
  have hEC_meas := measurableSet_codebookNormEvent n M_code B'
  set idxSet := netU ×ˢ netS
  set sigOf : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun q ↦ q.1 * Matrix.diagonal q.2 * q.1ᵀ
  set G_cb : Set (Fin M_code → EuclideanSpace ℝ (Fin n)) :=
    E_C ∩ ⋂ q ∈ idxSet, goodGaussianCodebooks n M_code K hM_pos α Rstar eta1 (sigOf q)
  have hG_cb_meas : MeasurableSet G_cb :=
    hEC_meas.inter (MeasurableSet.biInter idxSet.countable_toSet fun q _ ↦
      measurableSet_goodGaussianCodebooks n M_code K hM_pos α Rstar eta1 (sigOf q))
  have hc_le_half : c * (n : ℝ) ^ (4 * α - 1) ≤ 1 / 2 := by
    rw [show 4 * α - 1 = -(1 / 2 : ℝ) by simp [α]; norm_num, Real.rpow_neg hn_pos.le,
      ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
    linarith [hn₃ n (by omega)]
  have hcond_err_ub : (idxSet.card : ℝ) *
      Real.exp (-(2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * α - 1)))) ≤
      (1 / 2 : ℝ) * Real.exp (-((n : ℝ) ^ B')) := by
    rw [show idxSet.card = netU.card * netS.card from Finset.card_product netU netS]
    exact cond_err_ub_mr hn_ge1 hR hε (by linarith only [hB] : 3 ≤ B') hc_le_half
      hnetU_card hnetS_card (hn₄ n (by omega))
  have : IsProbabilityMeasure (μC[|E_C]) := isProb_cond_of_half_mr hEC_half
  have hcond_union : (μC[|E_C]).real
      (⋃ q ∈ idxSet, (goodGaussianCodebooks n M_code K hM_pos α Rstar eta1 (sigOf q))ᶜ) ≤
      (1 / 2 : ℝ) * Real.exp (-((n : ℝ) ^ B')) := by
    refine (measureReal_biUnion_finset_le (μ := μC[|E_C]) idxSet _).trans ?_
    have hsum_le : ∑ q ∈ idxSet, (μC[|E_C]).real
        (goodGaussianCodebooks n M_code K hM_pos α Rstar eta1 (sigOf q))ᶜ ≤
        ∑ _q ∈ idxSet,
          Real.exp (-(2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * α - 1)))) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rcases Finset.mem_product.mp hq with ⟨hqU, hqS⟩
      have hsig_psd : (sigOf q).PosSemidef :=
        posSemidef_orthogonal_diagonal q.1 (hnetS_sim q.2 hqS).1
      have hsig_tr : (sigOf q).trace = (n : ℝ) :=
        trace_orthogonal_diagonal (hnetU_orth q.1 hqU) (hnetS_sim q.2 hqS).2
      have hgood0 := (hSigma_all (sigOf q) hsig_psd hsig_tr).1
      change 1 - Real.exp (-((2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * α - 1))))) ≤
          (μC[|E_C]).real (goodGaussianCodebooks n M_code K hM_pos α Rstar eta1 (sigOf q)) at hgood0
      have hc := measureReal_compl (μ := μC[|E_C])
        (measurableSet_goodGaussianCodebooks n M_code K hM_pos α Rstar eta1 (sigOf q))
      rw [probReal_univ] at hc
      linarith only [hgood0, hc]
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    exact hsum_le.trans hcond_err_ub
  have hG_cb_lb : 1 - Real.exp (-((n : ℝ) ^ B)) ≤ μC.real G_cb := by
    have hsub : G_cbᶜ ⊆ E_Cᶜ ∪
        (E_C ∩ ⋃ q ∈ idxSet,
          (goodGaussianCodebooks n M_code K hM_pos α Rstar eta1 (sigOf q))ᶜ) := by
      intro cbook hc
      by_cases hcE : cbook ∈ E_C
      · refine Or.inr ⟨hcE, Set.mem_iUnion₂.mpr ?_⟩
        by_contra! hnot
        exact hc ⟨hcE, Set.mem_iInter₂.mpr fun q hq ↦ not_not.mp (hnot q hq)⟩
      · exact Or.inl hcE
    have hmul : μC.real (E_C ∩ ⋃ q ∈ idxSet,
        (goodGaussianCodebooks n M_code K hM_pos α Rstar eta1 (sigOf q))ᶜ) ≤
        (μC[|E_C]).real (⋃ q ∈ idxSet,
          (goodGaussianCodebooks n M_code K hM_pos α Rstar eta1 (sigOf q))ᶜ) := by
      have htoR := congrArg ENNReal.toReal (cond_mul_eq_inter hEC_meas
        (⋃ q ∈ idxSet, (goodGaussianCodebooks n M_code K hM_pos α Rstar eta1 (sigOf q))ᶜ) μC)
      rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def] at htoR
      rw [← htoR]
      exact mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
    have hcompl_ub : μC.real G_cbᶜ ≤ Real.exp (-((n : ℝ) ^ B')) := by
      have h1 := (measureReal_mono hsub (measure_ne_top μC _)).trans
        (measureReal_union_le (μ := μC) _ _)
      linarith only [h1, hmul, hcond_union, hEC_compl]
    have hexp_B : Real.exp (-((n : ℝ) ^ B')) ≤ Real.exp (-((n : ℝ) ^ B)) :=
      Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only)))
    have hcsum := measureReal_compl (μ := μC) hG_cb_meas
    rw [probReal_univ] at hcsum
    linarith only [hcompl_ub, hexp_B, hcsum]
  set Q := universalScheme n M_code K hM_pos α Rstar C_map hC_meas
  set G := C_map ⁻¹' G_cb
  have hG_meas : MeasurableSet G := hC_meas hG_cb_meas
  have hG_prob : 1 - Real.exp (-((n : ℝ) ^ B)) ≤ (volume.restrict (Set.Icc (0 : ℝ) 1)).real G := by
    rw [show (volume.restrict (Set.Icc (0 : ℝ) 1)).real G = μC.real G_cb by
      rw [← hC_map, map_measureReal_apply hC_meas hG_cb_meas]]
    exact hG_cb_lb
  refine ⟨M_code * (K + 1), Q, G, Nat.mul_pos hM_pos (Nat.succ_pos K),
    by exact_mod_cast hprod_le, hG_meas, hG_prob,
    fun w SigmaX a s hSigma ha ↦
      universalScheme_reconstruct_smul_pos n M_code K hM_pos α hR C_map hC_meas w hSigma ha s,
    fun s hs SigmaX hSigma htr ↦ ?_⟩
  have hcEC : C_map s ∈ E_C := hs.1
  have hint_S : Integrable (fun w ↦ quadDistortion SigmaX w (Q.reconstruct w SigmaX s))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    simpa only [Q, universalScheme_reconstruct_eq_codebook] using
      integrable_quadDistortion_universalCodebookReconstruct (K := K) hM_pos hn_pos_nat α Rstar B'
        hSigma htr hcEC
  refine ⟨hint_S, ?_⟩
  obtain ⟨U, hU, hSig_eq⟩ := exists_orthogonal_diagonal_symmSpectrum hSigma.isHermitian
  set lam := symmSpectrum SigmaX
  have hlam : ∀ j, 0 ≤ lam j := symmSpectrum_nonneg hSigma
  have hsum_lam : ∑ j, lam j = (n : ℝ) :=
    (sum_symmSpectrum_eq_trace hSigma.isHermitian).trans htr
  obtain ⟨Ut, hUt_mem, hdU⟩ := hnetU_cov U hU
  obtain ⟨st, hst_mem, hdst⟩ := hnetS_cov lam hlam hsum_lam
  have hUt := hnetU_orth Ut hUt_mem
  have hst_nn := (hnetS_sim st hst_mem).1
  have hst_sum := (hnetS_sim st hst_mem).2
  set Sigmat := Ut * Matrix.diagonal st * Utᵀ
  have hgood_t : C_map s ∈ goodGaussianCodebooks n M_code K hM_pos α Rstar eta1 Sigmat := by
    have hmem := Set.mem_iInter₂.mp hs.2 (Ut, st) (Finset.mem_product.mpr ⟨hUt_mem, hst_mem⟩)
    simpa [sigOf, Sigmat] using hmem
  have hdist_t : (1 / (n : ℝ)) * ∫ w, quadDistortion Sigmat w
      (universalCodebookReconstruct n M_code K hM_pos α Rstar (C_map s) w Sigmat)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      rcDistortion (symmSpectrum Sigmat) Rstar + eta1 :=
    ((goodGaussianCodebooks_apply _ _ _ _ _ _ _ _ _).mp hgood_t).2
  have hpert_abs := hpert n (by omega) hM_pos hγ₀.le hU hUt hlam hst_nn hsum_lam hst_sum
    (by rwa [norm_sub_rev]) (by simpa only [sub_sq_comm] using hdst) hcEC
  rw [← hSig_eq] at hpert_abs
  have hA_bd : (1 / (n : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-A)) ≤ eta1 / 2 := by
    have hn_negA : (n : ℝ) ^ (-A) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by norm_num [A])
    have hn_eta : 1 / (n : ℝ) ≤ eta1 := by
      have hceil : (1 / eta1 : ℝ) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : n₇ ≤ n))
      exact (div_le_iff₀ hn_pos).mpr (((div_le_iff₀ hη₁).mp hceil).trans_eq (mul_comm _ _))
    calc
      (1 / (n : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-A)) ≤ (1 / (n : ℝ)) * ((1 / 2 : ℝ) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn_negA (by norm_num)) (by positivity)
      _ = (1 / (n : ℝ)) * (1 / 2 : ℝ) := by ring
      _ ≤ eta1 * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hn_eta (by norm_num)
      _ = eta1 / 2 := by ring
  have hC_bd :
      (1 / (n : ℝ)) * (C_pert * γ * (n : ℝ) ^ (4 * B' + 7) * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar)) ≤
        eta1 / 2 := by
    have h5 := hn₅ n (by omega)
    rw [Real.rpow_one, mul_comm Rstar] at h5
    have hinv_2R : γ * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) = (2 : ℝ) ^ (-((n : ℝ) * Rstar)) := by
      simp only [γ, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hmul_le : C_pert * γ * (n : ℝ) ^ (4 * B' + 7) * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) ≤
        eta1 / 2 := by
      rw [show C_pert * γ * (n : ℝ) ^ (4 * B' + 7) * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) =
          C_pert * (n : ℝ) ^ (4 * B' + 7) * (γ * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar)) by ring,
        hinv_2R, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
        div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      have hdiv : 2 * C_pert * (n : ℝ) ^ (4 * B' + 7) / eta1 ≤
          (2 : ℝ) ^ ((n : ℝ) * Rstar) := by
        simpa only [div_mul_eq_mul_div] using h5
      have h5' := (div_le_iff₀ hη₁).mp hdiv
      linarith only [h5']
    have hmul_nn :
        0 ≤ C_pert * γ * (n : ℝ) ^ (4 * B' + 7) * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) := by
      positivity
    exact (mul_le_of_le_one_left hmul_nn ((div_le_one hn_pos).mpr hn_ge1)).trans hmul_le
  have hpert_scaled : (1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX w (Q.reconstruct w SigmaX s)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      (1 / (n : ℝ)) * ∫ w, quadDistortion Sigmat w
          (universalCodebookReconstruct n M_code K hM_pos α Rstar (C_map s) w Sigmat)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) + eta1 := by
    have hdiff0 :
        ∫ w, quadDistortion SigmaX w
            (universalCodebookReconstruct n M_code K hM_pos α Rstar (C_map s) w SigmaX)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
        ∫ w, quadDistortion Sigmat w
            (universalCodebookReconstruct n M_code K hM_pos α Rstar (C_map s) w Sigmat)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) +
          ((1 / 2 : ℝ) * (n : ℝ) ^ (-A) +
            C_pert * γ * (n : ℝ) ^ (4 * B' + 7) * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar)) := by
      linarith only [(abs_le.mp hpert_abs).1]
    have hdiff := mul_le_mul_of_nonneg_left hdiff0 (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rw [mul_add, mul_add] at hdiff
    have heq_rec : ∀ w, Q.reconstruct w SigmaX s =
        universalCodebookReconstruct n M_code K hM_pos α Rstar (C_map s) w SigmaX :=
      fun w ↦ universalScheme_reconstruct_eq_codebook n M_code K hM_pos α Rstar C_map hC_meas
        w SigmaX s
    simp_rw [heq_rec]
    linarith only [hdiff, hA_bd, hC_bd]
  have hrc_diff : rcDistortion (symmSpectrum Sigmat) Rstar ≤ rcDistortion lam Rstar + eta1 := by
    obtain ⟨σ, hσ⟩ := exists_perm_symmSpectrum_orthogonal_diagonal hUt st
    have heq_perm : symmSpectrum Sigmat = st ∘ σ := funext hσ
    rw [heq_perm, rcDistortion_comp_equiv]
    have hpos_st : 0 < ∑ j, st j := by rw [hst_sum]; exact hn_pos
    have hpos_lam : 0 < ∑ j, lam j := by rw [hsum_lam]; exact hn_pos
    have hsub := (abs_rcDistortion_sub_le hn_pos_nat hR hst_nn hlam hpos_st hpos_lam).trans
      (mul_le_mul_of_nonneg_left hdst (by positivity))
    have hsqrt_cancel : 2 / √(n : ℝ) * (γ * √(n : ℝ)) = 2 * γ := by
      have hsp : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [hsp]
    rw [hsqrt_cancel] at hsub
    have h6 := hn₆ n (by omega)
    rw [Real.rpow_zero, mul_one, Real.rpow_one, mul_comm (5 * Rstar)] at h6
    have h2γ_le : 2 * γ ≤ eta1 := by
      have hγ_eq : γ = (2 : ℝ) ^ (-(5 * (n : ℝ) * Rstar)) := by
        dsimp [γ]; congr 1; ring
      rw [hγ_eq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
        div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      have h6' := (div_le_iff₀ hη₁).mp h6
      have h5eq : (n : ℝ) * (5 * Rstar) = 5 * (n : ℝ) * Rstar := by ring
      rw [h5eq] at h6'
      exact h6'.trans_eq (mul_comm _ _)
    linarith only [hsub, h2γ_le, (abs_le.mp hsub).2]
  have h3eta1 : eta1 + eta1 + eta1 = eta0 := by dsimp [eta1]; ring
  linarith only [hdist_t, hpert_scaled, hrc_diff, h3eta1]

/-- **Theorem 3** (`\label{thm:union}`, `intro.tex`, lines 230–238): shared-randomness universal
quantizer achieving $\mathbf{D}_{\mathrm{rc}}(\mathrm{spec}(\Sigma_X), R^\star) + \eta_\circ$
simultaneously for all $\Sigma_X \in \mathbb{S}_+^n$ with $\mathrm{tr}(\Sigma_X) = n$, with
probability at least $1 - \exp(-n^B)$. -/
theorem universal_gaussian_guarantee {Rstar eps0 eta0 B : ℝ}
    (hR : 0 < Rstar) (hε : 0 < eps0) (hη : 0 < eta0) (hB : 0 < B) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (M : ℕ) (Q : SharedUniversalQuantizer n M),
        0 < M ∧ (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) ∧
        1 - Real.exp (-((n : ℝ) ^ B)) ≤
          (volume.restrict (Set.Icc (0 : ℝ) 1)).real
            {s | ∀ SigmaX : Matrix (Fin n) (Fin n) ℝ,
              SigmaX.PosSemidef → SigmaX.trace = (n : ℝ) →
                (1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX w (Q.reconstruct w SigmaX s)
                    ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
                  rcDistortion (symmSpectrum SigmaX) Rstar + eta0} := by
  obtain ⟨n₀, hn₀, hmain⟩ := universal_gaussian_guarantee_event hR hε hη hB
  refine ⟨n₀, hn₀, fun n hn ↦ ?_⟩
  obtain ⟨M, Q, G, hM, hM_ub, _, hG_prob, _, hG⟩ := hmain n hn
  refine ⟨M, Q, hM, hM_ub, hG_prob.trans (measureReal_mono ?_ (measure_ne_top _ _))⟩
  exact fun s hs SigmaX hSigma htr ↦ (hG s hs SigmaX hSigma htr).2

/-- **Theorem 3 (Supremum Form, `random_coding_gaussian.tex`, line 43)** -/
theorem universal_gaussian_guarantee_sSup {Rstar eps0 eta0 B : ℝ}
    (hR : 0 < Rstar) (hε : 0 < eps0) (hη : 0 < eta0) (hB : 0 < B) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (M : ℕ) (Q : SharedUniversalQuantizer n M),
        0 < M ∧ (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) ∧
        1 - Real.exp (-((n : ℝ) ^ B)) ≤
          (volume.restrict (Set.Icc (0 : ℝ) 1)).real
            {s | sSup {v : ℝ | ∃ SigmaX : Matrix (Fin n) (Fin n) ℝ,
              SigmaX.PosSemidef ∧ SigmaX.trace = (n : ℝ) ∧
              v = (1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX w (Q.reconstruct w SigmaX s)
                  ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) -
                rcDistortion (symmSpectrum SigmaX) Rstar} ≤ eta0} := by
  obtain ⟨n₀, hn₀, hmain⟩ := universal_gaussian_guarantee_event hR hε hη hB
  refine ⟨n₀, hn₀, fun n hn ↦ ?_⟩
  obtain ⟨M, Q, G, hM, hM_ub, _, hG_prob, _, hG⟩ := hmain n hn
  refine ⟨M, Q, hM, hM_ub, hG_prob.trans (measureReal_mono ?_ (measure_ne_top _ _))⟩
  intro s hs
  change sSup _ ≤ eta0
  refine csSup_le (α := ℝ) ?_ ?_
  · refine ⟨_, 1, Matrix.PosSemidef.one, by simp, rfl⟩
  · rintro v ⟨SigmaX, hSigma, htr, rfl⟩
    linarith only [(hG s hs SigmaX hSigma htr).2]

/-! ### Corollary 2.1: Deterministic Universal Quantizer Existence -/

/-- **Corollary 2.1** (`\label{cor:existence}`, `intro.tex`, lines 245–253): for all constants
$R^\star, \varepsilon, \eta > 0$ and sufficiently large $n \ge n_0$, there exists a deterministic
universal quantizer `Q : UniversalQuantizer n M` with codebook $\mathbf{C} = Q.\mathrm{codebook}$
satisfying $|\mathbf{C}| \le M \le 2^{n (R^\star + \varepsilon)}$ and simultaneously for all
$\Sigma_X \in \mathbb{S}_+^n$:
$$\begin{aligned}
D(\mathbf{C}, \Sigma_X) \le \frac{1}{n}\mathbb{E}_W[d_{\Sigma_X}(W, \widehat{W}(\Sigma_X))]
  &\le \mathbf{D}_{\mathrm{rc}}(\mathrm{spec}(\Sigma_X), R^\star)
     + \eta \frac{\mathrm{tr}\,\Sigma_X}{n}.
\end{aligned}$$
-/
theorem exists_universal_quantizer {Rstar eps0 eta0 : ℝ}
    (hR : 0 < Rstar) (hε : 0 < eps0) (hη : 0 < eta0) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (M : ℕ) (Q : UniversalQuantizer n M),
        0 < M ∧ Q.codebook.Nonempty ∧ (Q.codebook.card : ℝ) ≤ (M : ℝ) ∧
        (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) ∧
        Real.logb 2 (Q.codebook.card : ℝ) ≤ (n : ℝ) * (Rstar + eps0) ∧
        ∀ SigmaX : Matrix (Fin n) (Fin n) ℝ, SigmaX.PosSemidef →
          codebookDistortion Q.codebook SigmaX ≤
            (1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX w (Q.reconstruct w SigmaX)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
          (1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX w (Q.reconstruct w SigmaX)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
            rcDistortion (symmSpectrum SigmaX) Rstar + eta0 * (SigmaX.trace / (n : ℝ)) ∧
          codebookDistortion Q.codebook SigmaX ≤
            rcDistortion (symmSpectrum SigmaX) Rstar + eta0 * (SigmaX.trace / (n : ℝ)) := by
  obtain ⟨n₀, hn₀, hmain⟩ := universal_gaussian_guarantee_event hR hε hη (by norm_num : (0 : ℝ) < 1)
  refine ⟨n₀, hn₀, fun n hn ↦ ?_⟩
  have hn_pos_nat : 0 < n := lt_of_lt_of_le hn₀ hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  obtain ⟨M, Qs, G, hM, hM_ub, _, hG_prob, hscale, hG⟩ := hmain n hn
  have hG_pos : 0 < (volume.restrict (Set.Icc (0 : ℝ) 1)).real G := by
    have hlt1 : Real.exp (-((n : ℝ) ^ (1 : ℝ))) < 1 :=
      Real.exp_lt_one_iff.mpr (by rw [Real.rpow_one]; linarith)
    linarith
  have hG_ne : G.Nonempty := by
    by_contra! hemp
    rw [hemp, measureReal_empty] at hG_pos
    exact lt_irrefl _ hG_pos
  obtain ⟨s₀, hs₀⟩ := hG_ne
  set Q : UniversalQuantizer n M := Qs.fixSeed s₀
  have hQ_ne : Q.codebook.Nonempty := Q.codebook_nonempty_of_pos hM
  have hQ_card_le_M : (Q.codebook.card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Q.card_codebook_le
  have hQ_card_ub : (Q.codebook.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) :=
    hQ_card_le_M.trans hM_ub
  have hQ_log : Real.logb 2 (Q.codebook.card : ℝ) ≤ (n : ℝ) * (Rstar + eps0) := by
    have hC_pos : 0 < (Q.codebook.card : ℝ) := Nat.cast_pos.mpr hQ_ne.card_pos
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    calc
      Real.log (Q.codebook.card : ℝ) ≤ Real.log ((2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0))) :=
        Real.log_le_log hC_pos hQ_card_ub
      _ = (n : ℝ) * (Rstar + eps0) * Real.log 2 := Real.log_rpow (by norm_num) _
  refine ⟨M, Q, hM, hQ_ne, hQ_card_le_M, hM_ub, hQ_log, fun SigmaX hSigma ↦ ?_⟩
  have htr_nn : 0 ≤ SigmaX.trace := by
    rw [← sum_symmSpectrum_eq_trace hSigma.isHermitian]
    exact Finset.sum_nonneg fun i _ ↦ symmSpectrum_nonneg hSigma i
  have hcode_le_rec : ∀ (Sigma : Matrix (Fin n) (Fin n) ℝ), Sigma.PosSemidef →
      Integrable (fun w ↦ quadDistortion Sigma w (Q.reconstruct w Sigma))
        (stdGaussian (EuclideanSpace ℝ (Fin n))) →
      codebookDistortion Q.codebook Sigma ≤
        (1 / (n : ℝ)) * ∫ w, quadDistortion Sigma w (Q.reconstruct w Sigma)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    intro Sigma hSig hint_S
    have hpt_le : ∀ w, codebookMinDistortion Q.codebook Sigma w ≤
        quadDistortion Sigma w (Q.reconstruct w Sigma) := fun w ↦
      codebookMinDistortion_le_of_mem (Q.reconstruct_mem_codebook w Sigma) Sigma w
    have hint_min : Integrable (fun w ↦ codebookMinDistortion Q.codebook Sigma w)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      hint_S.mono'
        (continuous_codebookMinDistortion Q.codebook Sigma).measurable.aestronglyMeasurable
        (.of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (codebookMinDistortion_nonneg Q.codebook hSig w)]
          exact hpt_le w)
    rw [codebookDistortion_apply]
    exact mul_le_mul_of_nonneg_left (integral_mono hint_min hint_S hpt_le) (by positivity)
  rcases eq_or_lt_of_le htr_nn with htr0 | htr_pos
  · have hall0 : ∀ i : Fin n, symmSpectrum SigmaX i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ symmSpectrum_nonneg hSigma j).mp
        ((sum_symmSpectrum_eq_trace hSigma.isHermitian).trans htr0.symm) i (Finset.mem_univ i)
    obtain ⟨U, _, hSig_eq⟩ := exists_orthogonal_diagonal_symmSpectrum hSigma.isHermitian
    have hD0 : Matrix.diagonal (symmSpectrum SigmaX) = 0 := by
      ext i j; by_cases h : i = j <;> simp [h, hall0]
    have hSigma0 : SigmaX = 0 := by rw [hSig_eq, hD0, Matrix.mul_zero, Matrix.zero_mul]
    subst hSigma0
    have hrc0 : rcDistortion (symmSpectrum (0 : Matrix (Fin n) (Fin n) ℝ)) Rstar = 0 := by
      simp [rcDistortion_def, rcDistortionParam_apply]
    have hdist0 : (1 / (n : ℝ)) * ∫ w, quadDistortion (0 : Matrix (Fin n) (Fin n) ℝ) w
        (Q.reconstruct w 0) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = 0 := by
      simp
    have hcode0 := hcode_le_rec 0 Matrix.PosSemidef.zero (by simp)
    rw [hdist0] at hcode0
    rw [hrc0, Matrix.trace_zero, zero_div, mul_zero, add_zero, hdist0]
    exact ⟨hcode0, le_rfl, hcode0⟩
  · set a : ℝ := SigmaX.trace / (n : ℝ)
    have ha_pos : 0 < a := div_pos htr_pos hn_pos
    set SigmaX₀ := a⁻¹ • SigmaX
    have hSigma₀ : SigmaX₀.PosSemidef := hSigma.smul (inv_nonneg.mpr ha_pos.le)
    have htr₀ : SigmaX₀.trace = (n : ℝ) := by
      have ha_eq : a = SigmaX.trace / (n : ℝ) := rfl
      rw [Matrix.trace_smul, smul_eq_mul, ha_eq, inv_div, div_mul_eq_mul_div,
        mul_div_cancel_right₀ _ htr_pos.ne']
    have hSigma_a : SigmaX = a • SigmaX₀ := by
      simp only [SigmaX₀, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
    obtain ⟨hint₀, hdist₀⟩ := hG s₀ hs₀ SigmaX₀ hSigma₀ htr₀
    have hrec_eq : ∀ w, Q.reconstruct w SigmaX = Qs.reconstruct w SigmaX₀ s₀ := fun w ↦ by
      rw [Qs.reconstruct_fixSeed s₀ w SigmaX, hSigma_a, hscale w SigmaX₀ a s₀ hSigma₀ ha_pos]
    have hint_X : Integrable (fun w ↦ quadDistortion SigmaX w (Q.reconstruct w SigmaX))
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
      have heq : (fun w ↦ quadDistortion SigmaX w (Q.reconstruct w SigmaX)) =
          fun w ↦ a * quadDistortion SigmaX₀ w (Qs.reconstruct w SigmaX₀ s₀) := by
        ext w; rw [hrec_eq w, hSigma_a, quadDistortion_smul_matrix]
      rw [heq]
      exact hint₀.const_mul a
    have hdist_X : (1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX w (Q.reconstruct w SigmaX)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
        rcDistortion (symmSpectrum SigmaX) Rstar + eta0 * (SigmaX.trace / (n : ℝ)) := by
      have heq_int : (1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX w (Q.reconstruct w SigmaX)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
          a * ((1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX₀ w (Qs.reconstruct w SigmaX₀ s₀)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
        simp_rw [hrec_eq, hSigma_a, quadDistortion_smul_matrix, integral_const_mul]; ring
      rw [heq_int, hSigma_a, rcDistortion_symmSpectrum_smul hn_pos_nat hSigma₀ ha_pos hR,
        Matrix.trace_smul, smul_eq_mul,
        show a * SigmaX₀.trace / (n : ℝ) = a * (SigmaX₀.trace / (n : ℝ)) by ring, htr₀,
        div_self hn_pos.ne', mul_one, mul_comm eta0 a, ← mul_add]
      exact mul_le_mul_of_nonneg_left hdist₀ ha_pos.le
    have hcode := hcode_le_rec SigmaX hSigma hint_X
    exact ⟨hcode, hdist_X, hcode.trans hdist_X⟩

/-! ### Theorem 1: 0.11-Bit Universal Rate-Overhead Theorem -/

/-- **Theorem 1 (Random-Coding Benchmark Form)**: for any target rate
$R^\star > 0$, there exists $n_0 > 0$ such that for all $n \ge n_0$, there is a universal quantizer
whose codebook distortion is within $\eta \cdot \mathrm{tr}(\Sigma_X) / n$ of
$\mathbf{D}_{\mathrm{rc}}(\mathrm{spec}(\Sigma_X), R^\star)$ and whose rate satisfies
$$R \le \mathbf{R}_{\mathrm{wf}}(\mathrm{spec}(\Sigma_X),
  \mathbf{D}_{\mathrm{rc}}(\mathrm{spec}(\Sigma_X), R^\star)) + 0.11$$
simultaneously for every nonzero $\Sigma_X \in \mathbb{S}_+^n$. -/
theorem exists_universal_codebook_rcDistortion_rateGap_le {Rstar eta0 : ℝ}
    (hR : 0 < Rstar) (hη : 0 < eta0) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (M : ℕ) (Q : UniversalQuantizer n M),
        0 < M ∧ Q.codebook.Nonempty ∧ (Q.codebook.card : ℝ) ≤ (M : ℝ) ∧
        Real.logb 2 (Q.codebook.card : ℝ) / (n : ℝ) ≤
          Rstar + (11 / 100 - 19 / (250 * Real.log 2)) / 2 ∧
        ∀ SigmaX : Matrix (Fin n) (Fin n) ℝ, SigmaX.PosSemidef → 0 < SigmaX.trace →
          codebookDistortion Q.codebook SigmaX ≤
            rcDistortion (symmSpectrum SigmaX) Rstar + eta0 * (SigmaX.trace / (n : ℝ)) ∧
          Real.logb 2 (Q.codebook.card : ℝ) / (n : ℝ) ≤
            wfRate (symmSpectrum SigmaX) (rcDistortion (symmSpectrum SigmaX) Rstar) + 11 / 100 := by
  set margin : ℝ := 11 / 100 - 19 / (250 * Real.log 2)
  have hmargin : 0 < margin := sub_pos.mpr sharp_const_lt_eleven_hundredths
  set eps0 : ℝ := margin / 2
  obtain ⟨n₀, hn₀, hmain⟩ := exists_universal_quantizer hR (half_pos hmargin) hη
  refine ⟨n₀, hn₀, fun n hn ↦ ?_⟩
  have hn_pos_nat : 0 < n := lt_of_lt_of_le hn₀ hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  obtain ⟨M, Q, hM, hQ_ne, hQ_card_M, _, hQ_log, hSigma_all⟩ := hmain n hn
  have hrate_le : Real.logb 2 (Q.codebook.card : ℝ) / (n : ℝ) ≤ Rstar + eps0 :=
    (div_le_iff₀ hn_pos).mpr (by rw [mul_comm]; exact hQ_log)
  refine ⟨M, Q, hM, hQ_ne, hQ_card_M, hrate_le, fun SigmaX hSigma htr ↦ ?_⟩
  refine ⟨(hSigma_all SigmaX hSigma).2.2, ?_⟩
  set lam := symmSpectrum SigmaX
  have hlam : ∀ i, 0 ≤ lam i := symmSpectrum_nonneg hSigma
  have hsum_pos : 0 < ∑ i : Fin n, lam i := by
    rwa [sum_symmSpectrum_eq_trace hSigma.isHermitian]
  set D_rc := rcDistortion lam Rstar
  have hD_rc_pos : 0 < D_rc := rcDistortion_pos hn_pos_nat hlam hsum_pos Rstar
  have hD_rc_lt : D_rc < (1 / (n : ℝ)) * ∑ i : Fin n, lam i :=
    rcDistortion_lt_mean hn_pos_nat hlam hsum_pos hR
  have hgap := rateGap_le_sharp_const hlam hD_rc_pos hD_rc_lt
  rw [rateGap_apply, rcRate_rcDistortion hn_pos_nat hlam hsum_pos hR] at hgap
  have heps_lt : eps0 < margin := half_lt_self hmargin
  dsimp [margin] at heps_lt
  linarith

/-- **Theorem 1 (`\label{thm:informal}`, `intro.tex`, lines 79–86)**: for any target rate
$R^\star > 0$ and normalized distortion floor $d_{\min} > 0$, for sufficiently large $n$ there
exists a deterministic universal quantizer `Q : UniversalQuantizer n M` with codebook
$\mathbf{C} = Q.\mathrm{codebook}$ such that simultaneously for every nonzero $\Sigma_X \in
\mathbb{S}_+^n$ satisfying $D(\mathbf{C}, \Sigma_X) \ge d_{\min} \frac{\mathrm{tr}\,\Sigma_X}{n}$,
$$R = \frac{1}{n}\log_2 |\mathbf{C}| \le
\mathbf{R}_{\mathrm{wf}}(\mathrm{spec}(\Sigma_X), D(\mathbf{C}, \Sigma_X)) + 0.11\,.$$ -/
theorem exists_universal_codebook_rateGap_le {Rstar d_min : ℝ}
    (hR : 0 < Rstar) (hd : 0 < d_min) :
    ∃ (n₀ : ℕ) (eta0 : ℝ), 0 < n₀ ∧ 0 < eta0 ∧ eta0 ≤ d_min / 2 ∧
      ∀ n : ℕ, n₀ ≤ n →
        ∃ (M : ℕ) (Q : UniversalQuantizer n M),
          0 < M ∧ Q.codebook.Nonempty ∧ (Q.codebook.card : ℝ) ≤ (M : ℝ) ∧
          (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Rstar + (11 / 100 - 19 / (250 * Real.log 2)) / 3)) ∧
          (∀ SigmaX : Matrix (Fin n) (Fin n) ℝ, SigmaX.PosSemidef →
            codebookDistortion Q.codebook SigmaX ≤
              rcDistortion (symmSpectrum SigmaX) Rstar + eta0 * (SigmaX.trace / (n : ℝ))) ∧
          ∀ SigmaX : Matrix (Fin n) (Fin n) ℝ, SigmaX.PosSemidef → 0 < SigmaX.trace →
            d_min * (SigmaX.trace / (n : ℝ)) ≤ codebookDistortion Q.codebook SigmaX →
              Real.logb 2 (Q.codebook.card : ℝ) / (n : ℝ) ≤
                wfRate (symmSpectrum SigmaX) (codebookDistortion Q.codebook SigmaX) + 11 / 100 := by
  set margin : ℝ := 11 / 100 - 19 / (250 * Real.log 2)
  have hmargin : 0 < margin := sub_pos.mpr sharp_const_lt_eleven_hundredths
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set eps0 : ℝ := margin / 3
  set eta0 : ℝ := min (d_min / 2) (d_min * Real.log 2 * margin / 3)
  have hε₀ : 0 < eps0 := by positivity
  have hη₀ : 0 < eta0 := lt_min (half_pos hd) (by positivity)
  have hη_half : eta0 ≤ d_min / 2 := min_le_left _ _
  have hη_lip : eta0 ≤ d_min * Real.log 2 * margin / 3 := min_le_right _ _
  obtain ⟨n₀, hn₀, hmain⟩ := exists_universal_quantizer hR hε₀ hη₀
  refine ⟨n₀, eta0, hn₀, hη₀, hη_half, fun n hn ↦ ?_⟩
  have hn_pos_nat : 0 < n := lt_of_lt_of_le hn₀ hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  obtain ⟨M, Q, hM, hQ_ne, hQ_card_M, hM_ub, hQ_log, hSigma_all⟩ := hmain n hn
  refine ⟨M, Q, hM, hQ_ne, hQ_card_M, hM_ub, fun SigmaX hSigma ↦ (hSigma_all SigmaX hSigma).2.2,
    fun SigmaX hSigma htr hd_lb ↦ ?_⟩
  set lam := symmSpectrum SigmaX
  have hlam : ∀ i, 0 ≤ lam i := symmSpectrum_nonneg hSigma
  have hsum_pos : 0 < ∑ i : Fin n, lam i := by
    rwa [sum_symmSpectrum_eq_trace hSigma.isHermitian]
  set D_rc := rcDistortion lam Rstar
  set D_C := codebookDistortion Q.codebook SigmaX
  set a : ℝ := SigmaX.trace / (n : ℝ)
  have ha_pos : 0 < a := div_pos htr hn_pos
  have hD_rc_pos : 0 < D_rc := rcDistortion_pos hn_pos_nat hlam hsum_pos Rstar
  have hD_rc_lt : D_rc < (1 / (n : ℝ)) * ∑ i : Fin n, lam i :=
    rcDistortion_lt_mean hn_pos_nat hlam hsum_pos hR
  have hgap := rateGap_le_sharp_const hlam hD_rc_pos hD_rc_lt
  rw [rateGap_apply, rcRate_rcDistortion hn_pos_nat hlam hsum_pos hR] at hgap
  have hDC_ub : D_C ≤ D_rc + eta0 * a := (hSigma_all SigmaX hSigma).2.2
  have hrate_le : Real.logb 2 (Q.codebook.card : ℝ) / (n : ℝ) ≤ Rstar + eps0 :=
    (div_le_iff₀ hn_pos).mpr (by rw [mul_comm]; exact hQ_log)
  have hwf_diff : wfRate lam D_rc - wfRate lam D_C ≤ margin / 3 := by
    rcases le_total D_C D_rc with hle | hge
    · have hD_C_pos : 0 < D_C := lt_of_lt_of_le (mul_pos hd ha_pos) hd_lb
      have hanti := wfRate_antitoneOn hlam hD_C_pos hD_rc_pos hle
      linarith
    · have hD_rc_lb : (d_min / 2) * a ≤ D_rc := by
        have h1 : eta0 * a ≤ (d_min / 2) * a := mul_le_mul_of_nonneg_right hη_half ha_pos.le
        linarith
      have hD_rc_lb_pos : 0 < (d_min / 2) * a := by positivity
      have hlip := wfRate_sub_le hn_pos_nat hlam hD_rc_pos hge
      have hdiff_le : (D_C - D_rc) / (2 * D_rc * Real.log 2) ≤
          (eta0 * a) / (2 * ((d_min / 2) * a) * Real.log 2) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) (by nlinarith)
      have hcancel : (eta0 * a) / (2 * ((d_min / 2) * a) * Real.log 2) =
          eta0 / (d_min * Real.log 2) := by
        field_simp [ha_pos.ne', hd.ne', hlog2.ne']
      have hlip_bd : eta0 / (d_min * Real.log 2) ≤ margin / 3 :=
        (div_le_iff₀ (mul_pos hd hlog2)).mpr (by linarith [hη_lip])
      linarith
  have hcomb : eps0 + margin / 3 ≤ margin := by dsimp [eps0]; linarith only [hmargin]
  dsimp [eps0, margin] at hrate_le hwf_diff hcomb
  linarith only [hrate_le, hgap, hwf_diff, hcomb]

/-- Non-vacuity witness for Theorem 1: instantiating
`exists_universal_codebook_rateGap_le` at $R^\star = 1/2$, $d_{\min} = 5/1000$, and
$\Sigma_X = I_n$ produces a genuinely multi-codeword quantizer ($|\mathbf{C}| \ge 2$) achieving
distortion strictly below $1$ (and at least $d_{\min}$), positive waterfilling rate, and
universal rate overhead strictly at most $0.11$ bits per entry. -/
theorem exists_universal_codebook_rateGap_nonvacuous :
    ∃ (n M : ℕ) (Q : UniversalQuantizer n M),
      0 < n ∧ 2 ≤ Q.codebook.card ∧
      (5 / 1000 : ℝ) ≤ codebookDistortion Q.codebook (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      codebookDistortion Q.codebook (1 : Matrix (Fin n) (Fin n) ℝ) < 1 ∧
      0 < wfRate (symmSpectrum (1 : Matrix (Fin n) (Fin n) ℝ))
        (codebookDistortion Q.codebook (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
      Real.logb 2 (Q.codebook.card : ℝ) / (n : ℝ) ≤
        wfRate (symmSpectrum (1 : Matrix (Fin n) (Fin n) ℝ))
          (codebookDistortion Q.codebook (1 : Matrix (Fin n) (Fin n) ℝ)) + 11 / 100 := by
  set Rstar : ℝ := 1 / 2
  set d_min : ℝ := 5 / 1000
  set eps0 : ℝ := (11 / 100 - 19 / (250 * Real.log 2)) / 3
  obtain ⟨n₀, eta0, hn₀, hη₀, hη_half, hmain⟩ :=
    exists_universal_codebook_rateGap_le (Rstar := Rstar) (d_min := d_min)
      (by norm_num [Rstar]) (by norm_num [d_min])
  obtain ⟨M, Q, hM, hQ_ne, hQ_card_M, hM_ub, hdist_ub, hgap⟩ := hmain n₀ le_rfl
  have hn₀_pos : 0 < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
  have h1_psd : (1 : Matrix (Fin n₀) (Fin n₀) ℝ).PosSemidef := Matrix.PosSemidef.one
  have h1_tr : (1 : Matrix (Fin n₀) (Fin n₀) ℝ).trace = (n₀ : ℝ) := by simp
  have h1_tr_pos : 0 < (1 : Matrix (Fin n₀) (Fin n₀) ℝ).trace := by rw [h1_tr]; exact hn₀_pos
  have hspec1 : symmSpectrum (1 : Matrix (Fin n₀) (Fin n₀) ℝ) = fun _ ↦ 1 := by
    obtain ⟨σ, hσ⟩ := exists_perm_symmSpectrum_orthogonal_diagonal
      (OneMemClass.one_mem (Matrix.orthogonalGroup (Fin n₀) ℝ)) (fun _ : Fin n₀ ↦ (1 : ℝ))
    ext i
    simpa using hσ i
  have hsf1 : IsSemiFlatSpectrum n₀ (symmSpectrum (1 : Matrix (Fin n₀) (Fin n₀) ℝ)) := by
    rw [isSemiFlatSpectrum_iff]
    refine ⟨hn₀, le_rfl, ?_, fun i ↦ ?_⟩
    · simp [hspec1, div_self hn₀_pos.ne']
    · exact Or.inl (by simp [hspec1, div_self hn₀_pos.ne'])
  have hwf1_eq : ∀ {R : ℝ}, 0 < R →
      wfDistortion R (1 : Matrix (Fin n₀) (Fin n₀) ℝ) = (2 : ℝ) ^ (-(2 : ℝ) * R) := by
    intro R hR
    have hlev : wfLevelOfRate (fun _ : Fin n₀ ↦ (1 : ℝ)) R = (2 : ℝ) ^ (-(2 : ℝ) * R) := by
      refine wfLevelOfRate_eq_of_wfRateParam_eq hn₀ (fun _ ↦ zero_le_one)
        (by simp [hn₀_pos]) hR (Real.rpow_pos_of_pos (by norm_num) _) ?_
      rw [wfRateParam_apply]
      have hterm : max (0 : ℝ) (Real.logb 2 ((1 : ℝ) / (2 : ℝ) ^ (-(2 : ℝ) * R))) = 2 * R := by
        rw [one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          show -(-(2 : ℝ) * R) = 2 * R by ring, Real.logb_rpow (by norm_num) (by norm_num)]
        exact max_eq_right (by linarith)
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn₀_pos.ne']
    rw [wfDistortion_def, hspec1, wfDistortionVec_def, hlev, wfDistortionParam_apply]
    have hmin_le : (2 : ℝ) ^ (-(2 : ℝ) * R) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    simp_rw [min_eq_right hmin_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hn₀_pos.ne']
  have hrc1_half :
      rcDistortion (symmSpectrum (1 : Matrix (Fin n₀) (Fin n₀) ℝ)) Rstar = 1 / 2 := by
    rw [rcDistortion_eq_wfDistortionVec_of_isSemiFlat hsf1 (by norm_num [Rstar]),
      ← wfDistortion_def, hwf1_eq (by norm_num [Rstar])]
    norm_num [Rstar]
  have hD_ub : codebookDistortion Q.codebook (1 : Matrix (Fin n₀) (Fin n₀) ℝ) < 1 := by
    have h1 := hdist_ub (1 : Matrix (Fin n₀) (Fin n₀) ℝ) h1_psd
    rw [hrc1_half, h1_tr, div_self hn₀_pos.ne', mul_one] at h1
    linarith [hη_half]
  have hD_lb : d_min ≤ codebookDistortion Q.codebook (1 : Matrix (Fin n₀) (Fin n₀) ℝ) := by
    have hQ_card_ub : (Q.codebook.card : ℝ) ≤ (2 : ℝ) ^ ((n₀ : ℝ) * (Rstar + eps0)) :=
      hQ_card_M.trans hM_ub
    have hlow := codebook_distortion_ge_wfDistortion hn₀ hQ_ne hQ_card_ub h1_psd
    have hwf_ge : (1 / 4 : ℝ) ≤ wfDistortion (Rstar + eps0) (1 : Matrix (Fin n₀) (Fin n₀) ℝ) := by
      have hR_pos : 0 < Rstar + eps0 := by
        have := sub_pos.mpr sharp_const_lt_eleven_hundredths
        dsimp [Rstar, eps0]; linarith
      rw [hwf1_eq hR_pos]
      have hsc_pos : (0 : ℝ) < 19 / (250 * Real.log 2) :=
        div_pos (by norm_num) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
      have hexp : -(2 : ℝ) ≤ -(2 : ℝ) * (Rstar + eps0) := by
        dsimp [Rstar, eps0]; linarith only [hsc_pos]
      have hpow : (2 : ℝ) ^ (-(2 : ℝ)) ≤ (2 : ℝ) ^ (-(2 : ℝ) * (Rstar + eps0)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      exact (by norm_num : (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℝ))) ▸ hpow
    dsimp [d_min]; linarith
  have hQ_ge2 : 2 ≤ Q.codebook.card := by
    by_contra! hlt
    have hcard1 : Q.codebook.card = 1 := by
      have := hQ_ne.card_pos; omega
    have h1_le : (Q.codebook.card : ℝ) ≤ (2 : ℝ) ^ ((n₀ : ℝ) * 0) := by
      rw [hcard1]; norm_num
    have hlow := codebook_distortion_ge_wfDistortion hn₀ hQ_ne h1_le h1_psd
    have hwf0 : wfDistortion 0 (1 : Matrix (Fin n₀) (Fin n₀) ℝ) = 1 := by
      rw [wfDistortion_of_rate_nonpos h1_psd le_rfl, h1_tr]; field_simp [hn₀_pos.ne']
    linarith
  have hwf_pos : 0 < wfRate (symmSpectrum (1 : Matrix (Fin n₀) (Fin n₀) ℝ))
      (codebookDistortion Q.codebook (1 : Matrix (Fin n₀) (Fin n₀) ℝ)) := by
    set D := codebookDistortion Q.codebook (1 : Matrix (Fin n₀) (Fin n₀) ℝ)
    have hD_pos : 0 < D := by dsimp [d_min] at hD_lb; linarith
    have hD_lt_mean : D < (1 / (n₀ : ℝ)) * ∑ i : Fin n₀, (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        one_div_mul_cancel hn₀_pos.ne']
      exact hD_ub
    rw [hspec1]
    set t := wfLevelOfDistortion (fun _ : Fin n₀ ↦ (1 : ℝ)) D
    have ht_pos : 0 < t := wfLevelOfDistortion_pos hn₀ (fun _ ↦ zero_le_one) hD_pos
      (by simpa using hD_lt_mean)
    have hdt := wfDistortionParam_wfLevelOfDistortion hn₀ (fun _ ↦ zero_le_one) hD_pos
      (by simpa using hD_lt_mean)
    have ht_lt1 : t < 1 := by
      by_contra! hle
      rw [wfDistortionParam_apply] at hdt
      have hsum_eq : ∑ _ : Fin n₀, min (1 : ℝ) t = (n₀ : ℝ) := by
        simp_rw [min_eq_left hle, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      rw [hsum_eq] at hdt
      have hD1 : D = 1 := by rw [← hdt]; field_simp [hn₀_pos.ne']
      linarith
    rw [wfRate_def, wfRateParam_apply]
    refine mul_pos (by positivity) (Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hn₀⟩, Finset.mem_univ _⟩)
    rw [lt_max_iff]
    refine Or.inr (div_pos (Real.log_pos ((one_lt_div ht_pos).mpr ht_lt1))
      (Real.log_pos (by norm_num)))
  have hd_cond : d_min * ((1 : Matrix (Fin n₀) (Fin n₀) ℝ).trace / (n₀ : ℝ)) ≤
      codebookDistortion Q.codebook (1 : Matrix (Fin n₀) (Fin n₀) ℝ) := by
    rw [h1_tr, div_self hn₀_pos.ne', mul_one]; exact hD_lb
  exact ⟨n₀, M, Q, hn₀, hQ_ge2, hD_lb, hD_ub, hwf_pos,
    hgap (1 : Matrix (Fin n₀) (Fin n₀) ℝ) h1_psd h1_tr_pos hd_cond⟩

end Papers.arxiv_2602_05790
