module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Millen Kanabar, Michael Gastpar, "Minimax
   bounds for watermarked and masked recursive discrete distribution estimation",
   arXiv:2608.31091 (v1), https://arxiv.org/abs/2608.31091v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_31091.WatermarkUpperBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Theorem 2 Non-Vacuity Witness and Source Proof Counterexamples

Provides the concrete intended-domain non-vacuity witness for Theorem 2
(`exists_watermark_upper_bound_witness`) together with explicit Lean counterexamples documenting
two discrepancies in the source proof of Eq. (8).

## Main declarations

* `Papers.arxiv_2608_31091.exists_watermark_upper_bound_witness`: concrete non-vacuity witness on
  $k = 2, k_W = 2, n_0 = 9, n_1 = 100, \alpha_0 = 1, \alpha_1 = 1/10$ verifying both sample-size
  conditions of Eq. (8) and the Theorem 2 upper bound.
* `Papers.arxiv_2608_31091.watermark_eq8_unprojected_simplex_counterexample`: counterexample
  showing the two-sided Eq. (8) condition does not keep
  the unprojected linear combination in $\Delta_2$.
* `Papers.arxiv_2608_31091.watermark_pre_release_biased_and_correlated_counterexample`:
  counterexample showing the fallback pre-release estimator $\hat{P}_{t,\mathrm{pre}}$ defined
  at lines 435–439 has nonzero conditional bias and strictly positive covariance with
  $\hat{P}_{t-1}^{(\mathrm{w})}$.

## Source correspondence

* `watermarking_arxiv.tex` (`arXiv:2608.31091v1`):
  Eq. (8) (lines 222–228) and Appendix B.2 (lines 434–445).

## Formalization Notes

* On `k = 2, kW = 2, n₀ = 9, n₁ = 100, α₀ = 1, α₁ = 1/10, Q₀ = (9/10, 1/10), Q₁ = (1/10, 9/10)`,
  both inequalities in Eq. (8) hold at stage $t = 1$, yet:
  1. Lines 228 and 444 claim the unprojected linear combination lies in $\Delta_k$ with probability
     $1$; on $X_0 \equiv 0, X_1 \equiv 1$, combining $\hat{P}_0$ with $\hat{P}_{1,\mathrm{int}}$ on
     $W_1 \equiv 1 \in E_1$ (weights $(n_0, S_N) = (9, 25)$) gives coordinate $0$ equal to
     $-8/17 < 0$, and combining $\hat{P}_0$ with the fallback at line 438 on
     $W_1 \equiv 0 \in E_1^c$ using unconditional weights $(n_0, d_1/3)$ or $(n_0, d_1)$ also
     gives coordinate $0 < 0$ (`watermark_eq8_unprojected_simplex_counterexample`).
  2. Line 444 claims the pre-release estimator $\hat{P}_{t,\mathrm{pre}}$ defined at lines
     435–439 is unbiased and component-wise uncorrelated with $\hat{P}_{t-1}^{(\mathrm{w})}$; for
     $p = (3/4, 1/4)$ at stage $t = 1$, the covariance
     $\mathbb{E}[(\hat{P}_{1,\mathrm{pre}}[0] - p[0])(\hat{P}_0[0] - p[0])]$ is strictly
     positive and the conditional expectation given $\hat{P}_0$ (and given $\hat{P}_0, W_1 \in
     E_1^c$) differs from $p$ (`watermark_pre_release_biased_and_correlated_counterexample`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators unitInterval

namespace Papers.arxiv_2608_31091

/-! ### Non-vacuity witness and source discrepancy counterexamples -/

section WitnessAndErrata

private lemma integral_pos_of_nonneg_of_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ)
    (hf_nn : ∀ a, 0 ≤ f a) (a₀ : α) (hμ : 0 < μ.real {a₀}) (ha₀ : 0 < f a₀) :
    0 < ∫ a, f a ∂μ := by
  have := Fintype.ofFinite α
  rw [integral_fintype Integrable.of_finite]
  have h1 : 0 < μ.real {a₀} • f a₀ := by simpa only [smul_eq_mul] using mul_pos hμ ha₀
  exact lt_of_lt_of_le h1 (Finset.single_le_sum (fun a _ ↦ smul_nonneg measureReal_nonneg (hf_nn a))
    (Finset.mem_univ a₀))

private noncomputable def ceQ₀ : Simplex 2 :=
  ⟨binaryPrior (9 / 10 : ℝ), isProbDist_binaryPrior (by norm_num) (by norm_num)⟩

private noncomputable def ceQ₁ : Simplex 2 :=
  ⟨binaryPrior (1 / 10 : ℝ), isProbDist_binaryPrior (by norm_num) (by norm_num)⟩

private noncomputable def ceP : Simplex 2 :=
  ⟨binaryPrior (3 / 4 : ℝ), isProbDist_binaryPrior (by norm_num) (by norm_num)⟩

private noncomputable def ceAlpha : ℕ → unitInterval :=
  fun i ↦ if i = 0 then 1 else ⟨1 / 10, by norm_num, by norm_num⟩

private def ceN : ℕ → ℕ :=
  fun i ↦ if i = 0 then 9 else 100

private lemma ceQbar_apply :
    (watermarkMarginal (ceAlpha 1) ceQ₀ ceQ₁).1 0 = 41 / 50 ∧
      (watermarkMarginal (ceAlpha 1) ceQ₀ ceQ₁).1 1 = 9 / 50 := by
  simp only [ceAlpha, ceQ₀, ceQ₁, watermarkMarginal_apply, binaryPrior_zero, binaryPrior_one]
  norm_num

private lemma ceTildeAlpha_apply :
    tildeAlpha (ceAlpha 1) ceQ₀ ceQ₁ 0 = 1 / 82 ∧
      tildeAlpha (ceAlpha 1) ceQ₀ ceQ₁ 1 = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [tildeAlpha_def, ceQbar_apply.1]; simp only [ceAlpha, ceQ₁, binaryPrior_zero]; norm_num
  · rw [tildeAlpha_def, ceQbar_apply.2]; simp only [ceAlpha, ceQ₁, binaryPrior_one]; norm_num

private lemma ceOneAddChiSq :
    1 + (chiSqSimplex ceQ₁ (watermarkMarginal (ceAlpha 1) ceQ₀ ceQ₁)).toReal = 185 / 41 := by
  have hpos : ∀ w : Fin 2, 0 < (watermarkMarginal (ceAlpha 1) ceQ₀ ceQ₁).1 w := fun w ↦ by
    fin_cases w <;> dsimp <;> linarith [ceQbar_apply.1, ceQbar_apply.2]
  have hac : ceQ₁.toMeasure ≪ (watermarkMarginal (ceAlpha 1) ceQ₀ ceQ₁).toMeasure := by
    rw [simplex_toMeasure_ac_iff]; intro w hw; linarith [hpos w]
  rw [one_add_toReal_chiSqSimplex_eq hac, Fin.sum_univ_two, ceQbar_apply.1, ceQbar_apply.2]
  simp only [ceQ₁, Fin.isValue, binaryPrior_zero, binaryPrior_one]; norm_num

private lemma ceInfQbar :
    Finset.univ.inf' Finset.univ_nonempty
      (fun w : Fin 2 ↦ (watermarkMarginal (ceAlpha 1) ceQ₀ ceQ₁).1 w) = 9 / 50 := by
  refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq ceQbar_apply.2) ?_
  refine Finset.le_inf' _ _ fun w _ ↦ ?_
  fin_cases w <;> dsimp <;> linarith [ceQbar_apply.1, ceQbar_apply.2]

private lemma ceEq8Conditions :
    (∀ w : Fin 2, 0 < (watermarkMarginal (ceAlpha 1) ceQ₀ ceQ₁).1 w) ∧
      8 * Real.log ((2 : ℝ) * (1 + (chiSqSimplex ceQ₁
          (watermarkMarginal (ceAlpha 1) ceQ₀ ceQ₁)).toReal)) /
        (Finset.univ.inf' Finset.univ_nonempty
          fun w ↦ (watermarkMarginal (ceAlpha 1) ceQ₀ ceQ₁).1 w) < 98 ∧
      (98 : ℝ) ≤ (ceN 1 : ℝ) ∧
      (ceN 1 : ℝ) ≤ (1 / (ceAlpha 1 : ℝ)) *
        ∑ j ∈ Finset.range (1 + 1), (ceN j : ℝ) * (ceAlpha j : ℝ) ^ 2 := by
  have hpos : ∀ w : Fin 2, 0 < (watermarkMarginal (ceAlpha 1) ceQ₀ ceQ₁).1 w := fun w ↦ by
    fin_cases w <;> dsimp <;> linarith [ceQbar_apply.1, ceQbar_apply.2]
  have hlog_lt : Real.log ((370 : ℝ) / 41) < 441 / 200 := by
    have hexp_split : Real.exp (441 / 200 : ℝ) =
        (Real.exp 1) ^ 2 * (Real.exp (41 / 1600 : ℝ)) ^ 8 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
    have hlow1 : (2.7182818283 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
      pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    have hlow2 : (1 + 41 / 1600 : ℝ) ^ 8 ≤ (Real.exp (41 / 1600 : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (41 / 1600 : ℝ)]) 8
    have hexp_gt : (370 : ℝ) / 41 < Real.exp (441 / 200 : ℝ) := by
      calc
        (370 : ℝ) / 41 < (2.7182818283 : ℝ) ^ 2 * (1 + 41 / 1600 : ℝ) ^ 8 := by norm_num
        _ < (Real.exp 1) ^ 2 * (1 + 41 / 1600 : ℝ) ^ 8 :=
            mul_lt_mul_of_pos_right hlow1 (by norm_num)
        _ ≤ (Real.exp 1) ^ 2 * (Real.exp (41 / 1600 : ℝ)) ^ 8 :=
            mul_le_mul_of_nonneg_left hlow2 (by positivity)
        _ = Real.exp (441 / 200 : ℝ) := hexp_split.symm
    exact (Real.log_lt_log (by norm_num) hexp_gt).trans_eq (Real.log_exp _)
  refine ⟨hpos, ?_, by simp [ceN]; norm_num, ?_⟩
  · rw [ceOneAddChiSq, ceInfQbar]; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [ceN, ceAlpha]; norm_num

/-- Non-vacuity witness on `k = 2`, `kW = 2`, `n₀ = 9`, `n₁ = 100`, `α₀ = 1`, `α₁ = 1/10`,
`Q₀ = (9/10, 1/10)`, `Q₁ = (1/10, 9/10)` at stage `t = 1`: verifies both sample-size
conditions and the strictly positive risk upper bound. -/
theorem exists_watermark_upper_bound_witness :
    let Q₀ : Simplex 2 :=
      ⟨binaryPrior (9 / 10 : ℝ), isProbDist_binaryPrior (by norm_num) (by norm_num)⟩
    let Q₁ : Simplex 2 :=
      ⟨binaryPrior (1 / 10 : ℝ), isProbDist_binaryPrior (by norm_num) (by norm_num)⟩
    let α : ℕ → unitInterval := fun i ↦ if i = 0 then 1 else ⟨1 / 10, by norm_num, by norm_num⟩
    let n : ℕ → ℕ := fun i ↦ if i = 0 then 9 else 100
    let hn0 : 0 < n 0 := by simp [n]
    let μU : Measure (∀ _ : ℕ, Bool) :=
      Measure.infinitePi fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let est : ∀ i, ((j : Fin (i + 1)) → Bool) → WDataHist n 2 2 i → Simplex 2 :=
      fun i _ h ↦ watermarkDetEst n α Q₀ Q₁ hn0 i h
    let hest : ∀ i h, Measurable (fun u ↦ est i u h) := fun _ _ ↦ measurable_const
    (∀ i ∈ Finset.Icc 1 1, 0 < (α i : ℝ) →
      (∀ w : Fin 2, 0 < (watermarkMarginal (α i) Q₀ Q₁).1 w) ∧
        8 * Real.log ((2 : ℝ) *
          (1 + (chiSqSimplex Q₁ (watermarkMarginal (α i) Q₀ Q₁)).toReal)) /
          (Finset.univ.inf' Finset.univ_nonempty fun w ↦ (watermarkMarginal (α i) Q₀ Q₁).1 w) ≤
          (n i : ℝ) ∧
        (n i : ℝ) ≤
          (1 / (α i : ℝ)) * ∑ j ∈ Finset.range (i + 1), (n j : ℝ) * (α j : ℝ) ^ 2) ∧
      0 < 3 / watermarkCumWeight n α Q₀ Q₁ 1 ∧
      (∀ p : Simplex 2,
        ∫ uh, l2Sq (est 1 uh.1 uh.2).1 p.1
            ∂(watermarkKernel n α Q₀ Q₁ μU est hest 1 p) ≤
          3 / watermarkCumWeight n α Q₀ Q₁ 1) ∧
      watermarkMinimaxRisk n α Q₀ Q₁ μU est hest 1 ≤
        ENNReal.ofReal (3 / watermarkCumWeight n α Q₀ Q₁ 1) := by
  intro Q₀ Q₁ α n hn0 μU est hest
  change (∀ i ∈ Finset.Icc 1 1, 0 < (ceAlpha i : ℝ) → _) ∧ _
  have hcond : ∀ i ∈ Finset.Icc 1 1, 0 < (ceAlpha i : ℝ) →
      (∀ w : Fin 2, 0 < (watermarkMarginal (ceAlpha i) ceQ₀ ceQ₁).1 w) ∧
        8 * Real.log ((2 : ℝ) *
          (1 + (chiSqSimplex ceQ₁ (watermarkMarginal (ceAlpha i) ceQ₀ ceQ₁)).toReal)) /
          (Finset.univ.inf' Finset.univ_nonempty fun w ↦
            (watermarkMarginal (ceAlpha i) ceQ₀ ceQ₁).1 w) ≤ (ceN i : ℝ) ∧
        (ceN i : ℝ) ≤ (1 / (ceAlpha i : ℝ)) *
          ∑ j ∈ Finset.range (i + 1), (ceN j : ℝ) * (ceAlpha j : ℝ) ^ 2 := fun i hi _ ↦ by
    have hi1 : i = 1 := by have hm := Finset.mem_Icc.mp hi; omega
    subst hi1; obtain ⟨h1, h2, h3, h4⟩ := ceEq8Conditions; exact ⟨h1, le_trans h2.le h3, h4⟩
  have hα0 : (ceAlpha 0 : ℝ) = 1 := by simp [ceAlpha]
  have hμU : IsProbabilityMeasure μU := by dsimp [μU]; infer_instance
  have hub := watermarkDetEst_minimaxRisk_le_of_prob (k := 2) μU ceN ceAlpha ceQ₀ ceQ₁ hn0 hα0 1
    fun i hi hαi ↦ ⟨(hcond i hi hαi).1, (hcond i hi hαi).2.1⟩
  have hcw_pos : 0 < watermarkCumWeight ceN ceAlpha ceQ₀ ceQ₁ 1 :=
    lt_of_lt_of_le zero_lt_one (one_le_watermarkCumWeight ceN ceAlpha ceQ₀ ceQ₁ hn0 hα0 1)
  exact ⟨hcond, div_pos (by norm_num) hcw_pos, hub.1, hub.2⟩

/-- Explicit counterexample showing that the two-sided stage-`1` sample-size condition does not
keep the unprojected inverse-variance linear combination in `Simplex 2`: on `k = 2, kW = 2,
n₀ = 9, n₁ = 100, α₀ = 1, α₁ = 1/10, Q₀ = (9/10, 1/10), Q₁ = (1/10, 9/10)` and `X₀ ≡ 0, X₁ ≡ 1`,
combining `P̂₀` with `watermarkIntVec` on `W₁ ≡ 1` (weights `(9, 25)`) gives `-8 / 17 < 0`, and
combining `P̂₀` with `intermediateEst` on `W₁ ≡ 0` using `(9, d₁ / 3)` or `(9, d₁)` also gives
a negative coordinate. -/
theorem watermark_eq8_unprojected_simplex_counterexample :
    let Q₀ : Simplex 2 :=
      ⟨binaryPrior (9 / 10 : ℝ), isProbDist_binaryPrior (by norm_num) (by norm_num)⟩
    let Q₁ : Simplex 2 :=
      ⟨binaryPrior (1 / 10 : ℝ), isProbDist_binaryPrior (by norm_num) (by norm_num)⟩
    let α : ℕ → unitInterval := fun i ↦ if i = 0 then 1 else ⟨1 / 10, by norm_num, by norm_num⟩
    let n : ℕ → ℕ := fun i ↦ if i = 0 then 9 else 100
    let hn0 : 0 < n 0 := by simp [n]
    let hn1 : 0 < n 1 := by simp [n]
    let d₁ : ℝ := watermarkStageWeight n α Q₀ Q₁ 1
    let X₀ : Fin (n 0) → Fin 2 := fun _ ↦ 0
    let X₁ : Fin (n 1) → Fin 2 := fun _ ↦ 1
    let p0Hat : Simplex 2 := empiricalDist hn0 X₀
    let W₁_good : Fin (n 1) → Fin 2 := fun _ ↦ 1
    let W₁_bad : Fin (n 1) → Fin 2 := fun _ ↦ 0
    let S_good : ℝ := ∑ r : Fin (n 1), tildeAlpha (α 1) Q₀ Q₁ (W₁_good r) ^ 2
    let S_bad : ℝ := ∑ r : Fin (n 1), tildeAlpha (α 1) Q₀ Q₁ (W₁_bad r) ^ 2
    let p_int : Fin 2 → ℝ := watermarkIntVec (α 1) Q₀ Q₁ p0Hat X₁ W₁_good
    let p_fb : Fin 2 → ℝ := intermediateEst hn1 (α 1) p0Hat X₁
    (8 * Real.log ((2 : ℝ) *
        (1 + (chiSqSimplex Q₁ (watermarkMarginal (α 1) Q₀ Q₁)).toReal)) /
        (Finset.univ.inf' Finset.univ_nonempty fun w ↦ (watermarkMarginal (α 1) Q₀ Q₁).1 w) < 98 ∧
      (n 1 : ℝ) ≤ (1 / (α 1 : ℝ)) *
        ∑ j ∈ Finset.range (1 + 1), (n j : ℝ) * (α j : ℝ) ^ 2) ∧
      ((1 / 2 : ℝ) * d₁ < S_good ∧
        linearCombine (1 / (n 0 : ℝ)) (1 / S_good) (p0Hat.1 0) (p_int 0) = -8 / 17 ∧
        ¬ IsProbDist (fun j ↦ linearCombine (1 / (n 0 : ℝ)) (1 / S_good) (p0Hat.1 j) (p_int j))) ∧
      (S_bad ≤ (1 / 2 : ℝ) * d₁ ∧
        linearCombine (1 / (n 0 : ℝ)) (3 / d₁) (p0Hat.1 0) (p_fb 0) < 0 ∧
        ¬ IsProbDist (fun j ↦ linearCombine (1 / (n 0 : ℝ)) (3 / d₁) (p0Hat.1 j) (p_fb j)) ∧
        linearCombine (1 / (n 0 : ℝ)) (1 / d₁) (p0Hat.1 0) (p_fb 0) < 0 ∧
        ¬ IsProbDist (fun j ↦ linearCombine (1 / (n 0 : ℝ)) (1 / d₁) (p0Hat.1 j) (p_fb j))) := by
  intro Q₀ Q₁ α n hn0 hn1 d₁ X₀ X₁ p0Hat W₁_good W₁_bad S_good S_bad p_int p_fb
  obtain ⟨_, h2, _, h4⟩ := ceEq8Conditions
  have hn0_val : (n 0 : ℝ) = 9 := by simp [n]
  have hα1_val : (α 1 : ℝ) = 1 / 10 := by simp [α]
  have hp0_0 : p0Hat.1 0 = 1 := by simp [p0Hat, empiricalDist_apply, X₀, hn0_val]
  have hd1_val : d₁ = 185 / 41 := by
    dsimp [d₁]; rw [watermarkStageWeight_def]
    change (ceN 1 : ℝ) * (ceAlpha 1 : ℝ) ^ 2 *
      (1 + (chiSqSimplex ceQ₁ (watermarkMarginal (ceAlpha 1) ceQ₀ ceQ₁)).toReal) = 185 / 41
    rw [ceOneAddChiSq]; simp [ceN, ceAlpha]; norm_num
  have hS_good : S_good = 25 := by
    dsimp [S_good]; change ∑ _r : Fin (ceN 1), tildeAlpha (ceAlpha 1) ceQ₀ ceQ₁ 1 ^ 2 = 25
    rw [ceTildeAlpha_apply.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp [ceN]; norm_num
  have hS_bad : S_bad = 25 / 1681 := by
    dsimp [S_bad]; change ∑ _r : Fin (ceN 1), tildeAlpha (ceAlpha 1) ceQ₀ ceQ₁ 0 ^ 2 = 25 / 1681
    rw [ceTildeAlpha_apply.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp [ceN]; norm_num
  have hpint_0 : p_int 0 = -1 := by
    dsimp [p_int]; rw [watermarkIntVec_apply]
    change (1 / S_good) * ∑ _r : Fin (ceN 1), tildeAlpha (ceAlpha 1) ceQ₀ ceQ₁ 1 *
      (indicatorVec (1 : Fin 2) 0 - (1 - tildeAlpha (ceAlpha 1) ceQ₀ ceQ₁ 1) * p0Hat.1 0) = -1
    rw [hS_good, ceTildeAlpha_apply.2, hp0_0, indicatorVec_ne (by decide), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; simp [ceN]; norm_num
  have hpfb_0 : p_fb 0 = -9 := by
    dsimp [p_fb]; rw [intermediateEst_apply]
    have hemp1 : (empiricalDist hn1 X₁).1 0 = 0 := by simp [empiricalDist_apply, X₁]
    rw [hemp1, hp0_0, hα1_val]; norm_num
  have hc1 : linearCombine (1 / (n 0 : ℝ)) (1 / S_good) (p0Hat.1 0) (p_int 0) = -8 / 17 := by
    rw [linearCombine_of_add_ne_zero (by rw [hn0_val, hS_good]; norm_num), hn0_val, hS_good,
      hp0_0, hpint_0]; norm_num
  have hc2 : linearCombine (1 / (n 0 : ℝ)) (3 / d₁) (p0Hat.1 0) (p_fb 0) < 0 := by
    rw [linearCombine_of_add_ne_zero (by rw [hn0_val, hd1_val]; norm_num), hn0_val, hd1_val,
      hp0_0, hpfb_0]; norm_num
  have hc3 : linearCombine (1 / (n 0 : ℝ)) (1 / d₁) (p0Hat.1 0) (p_fb 0) < 0 := by
    rw [linearCombine_of_add_ne_zero (by rw [hn0_val, hd1_val]; norm_num), hn0_val, hd1_val,
      hp0_0, hpfb_0]; norm_num
  refine ⟨⟨h2, h4⟩, ⟨by rw [hd1_val, hS_good]; norm_num, hc1, fun hp ↦ by linarith [hp.nonneg 0]⟩,
    ⟨by rw [hd1_val, hS_bad]; norm_num, hc2, fun hp ↦ by linarith [hp.nonneg 0],
      hc3, fun hp ↦ by linarith [hp.nonneg 0]⟩⟩

private def ceHist0 (x₀ : Fin (ceN 0) → Fin 2) : WDataHist ceN 2 2 0 := (x₀, fun _ ↦ 0)

private def ceHist1 (x₀ : Fin (ceN 0) → Fin 2)
    (xw : (Fin (ceN 1) → Fin 2) × (Fin (ceN 1) → Fin 2)) : WDataHist ceN 2 2 1 :=
  (ceHist0 x₀, xw)

private noncomputable def ceSN (w : Fin (ceN 1) → Fin 2) : ℝ :=
  ∑ r : Fin (ceN 1), tildeAlpha (ceAlpha 1) ceQ₀ ceQ₁ (w r) ^ 2

private noncomputable def ceThresh : ℝ :=
  (1 / 2 : ℝ) * watermarkStageWeight ceN ceAlpha ceQ₀ ceQ₁ 1

private noncomputable def paperPreReleaseEst₁ (hn0 : 0 < ceN 0) (hn1 : 0 < ceN 1) :
    WDataHist ceN 2 2 1 → Fin 2 → ℝ := fun h ↦
  let prev := empiricalDist hn0 h.1.1
  if ceThresh < ceSN h.2.2 then watermarkIntVec (ceAlpha 1) ceQ₀ ceQ₁ prev h.2.1 h.2.2
  else intermediateEst hn1 (ceAlpha 1) prev h.2.1

private noncomputable def ceGapW (w : Fin (ceN 1) → Fin 2) : ℝ :=
  if ceThresh < ceSN w then 0
  else 1 - ((∑ r : Fin (ceN 1), tildeAlpha (ceAlpha 1) ceQ₀ ceQ₁ (w r)) / (ceN 1 : ℝ)) /
    (ceAlpha 1 : ℝ)

private lemma ceThresh_val : ceThresh = 185 / 82 := by
  dsimp [ceThresh]; rw [watermarkStageWeight_def, ceOneAddChiSq]; simp [ceN, ceAlpha]; norm_num

private lemma ceAvgTildeAlpha_lt_of_bad {w : Fin (ceN 1) → Fin 2} (hbad : ceSN w ≤ ceThresh) :
    (20 / 41 : ℝ) ≤
      1 - ((∑ r : Fin (ceN 1), tildeAlpha (ceAlpha 1) ceQ₀ ceQ₁ (w r)) / (ceN 1 : ℝ)) /
        (ceAlpha 1 : ℝ) := by
  let S₁ := Finset.univ.filter fun r : Fin (ceN 1) ↦ w r = 1
  let S₀ := Finset.univ.filter fun r : Fin (ceN 1) ↦ ¬ w r = 1
  have hw0 : ∀ r ∈ S₀, w r = 0 := fun r hr ↦ by
    have hy : ∀ y : Fin 2, y = 0 ∨ y = 1 := fun y ↦ by fin_cases y <;> simp
    exact (hy (w r)).resolve_right (Finset.mem_filter.mp hr).2
  have hcard : S₁.card + S₀.card = 100 := by
    have h := Finset.card_filter_add_card_filter_not
      (fun r : Fin (ceN 1) ↦ w r = 1) (s := Finset.univ)
    rw [Finset.card_univ, Fintype.card_fin] at h
    simpa [S₁, S₀, ceN] using h
  have hsum_split : ∀ f : Fin 2 → ℝ,
      ∑ r : Fin (ceN 1), f (w r) = (S₁.card : ℝ) * f 1 + (S₀.card : ℝ) * f 0 := fun f ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r ↦ w r = 1)]
    exact congrArg₂ (· + ·)
      (by rw [Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2],
        Finset.sum_const, nsmul_eq_mul])
      (by rw [Finset.sum_congr rfl fun r hr ↦ by rw [hw0 r hr], Finset.sum_const, nsmul_eq_mul])
  have hSN_eq : ceSN w = (S₁.card : ℝ) * (1 / 2 : ℝ) ^ 2 + (S₀.card : ℝ) * (1 / 82 : ℝ) ^ 2 := by
    dsimp [ceSN]; rw [hsum_split (fun v ↦ tildeAlpha (ceAlpha 1) ceQ₀ ceQ₁ v ^ 2),
      ceTildeAlpha_apply.1, ceTildeAlpha_apply.2]
  have hc0 : (S₀.card : ℝ) = 100 - (S₁.card : ℝ) := by
    have : (S₁.card : ℝ) + (S₀.card : ℝ) = 100 := by exact_mod_cast hcard
    linarith
  have hcard_le8 : S₁.card ≤ 8 := by
    by_contra! hge9
    have hc1 : (9 : ℝ) ≤ (S₁.card : ℝ) := by exact_mod_cast hge9
    rw [hSN_eq, ceThresh_val, hc0] at hbad; linarith
  have hsum_ta := hsum_split (fun v ↦ tildeAlpha (ceAlpha 1) ceQ₀ ceQ₁ v)
  rw [ceTildeAlpha_apply.1, ceTildeAlpha_apply.2] at hsum_ta
  have hc1_le : (S₁.card : ℝ) ≤ 8 := by exact_mod_cast hcard_le8
  have hn1 : (ceN 1 : ℝ) = 100 := by simp [ceN]
  have hα1 : (ceAlpha 1 : ℝ) = 1 / 10 := by simp [ceAlpha]
  rw [hsum_ta, hc0, hn1, hα1]; linarith

private lemma ceCondMean_sub (p : Simplex 2) (hn0 : 0 < ceN 0) (hn1 : 0 < ceN 1)
    (x₀ : Fin (ceN 0) → Fin 2) (w : Fin (ceN 1) → Fin 2) :
    ∫ x, (paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀ (x, w)) 0 - p.1 0)
      ∂(Measure.pi fun r ↦ (watermarkPosteriorX p (ceAlpha 1) ceQ₀ ceQ₁
        (empiricalDist hn0 x₀) (w r)).toMeasure) =
      ceGapW w * ((empiricalDist hn0 x₀).1 0 - p.1 0) := by
  let prev := empiricalDist hn0 x₀
  have hthresh_pos : 0 < ceThresh := by rw [ceThresh_val]; norm_num
  by_cases hgood : ceThresh < ceSN w
  · have hSne : ∑ r : Fin (ceN 1), tildeAlpha (ceAlpha 1) ceQ₀ ceQ₁ (w r) ^ 2 ≠ 0 := by
      change ceSN w ≠ 0; linarith
    have heq : ∀ x, paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀ (x, w)) 0 =
        watermarkIntVec (ceAlpha 1) ceQ₀ ceQ₁ prev x w 0 := fun x ↦ by
      simp only [paperPreReleaseEst₁, ceHist1, ceHist0]; simp only [hgood, ↓reduceIte]; rfl
    simp_rw [heq]
    rw [integral_sub Integrable.of_finite (integrable_const _),
      integral_watermarkIntVec_apply p (ceAlpha 1) ceQ₀ ceQ₁ prev w hSne 0,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
    dsimp [ceGapW]; simp only [hgood, ↓reduceIte, zero_mul]
  · have heq : ∀ x, paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀ (x, w)) 0 =
        intermediateEst hn1 (ceAlpha 1) prev x 0 := fun x ↦ by
      simp only [paperPreReleaseEst₁, ceHist1, ceHist0]; simp only [hgood, ↓reduceIte]; rfl
    simp_rw [heq]
    have hα1_pos : (0 : ℝ) < (ceAlpha 1 : ℝ) := by simp [ceAlpha]
    have hn1_ne : (ceN 1 : ℝ) ≠ 0 := by simp [ceN]
    have hint_rew : ∀ x, intermediateEst hn1 (ceAlpha 1) prev x 0 =
        (1 / (ceAlpha 1 : ℝ)) * ((∑ r : Fin (ceN 1), (1 / (ceN 1 : ℝ)) * indicatorVec (x r) 0) -
          (1 - (ceAlpha 1 : ℝ)) * prev.1 0) := fun x ↦ by
      rw [intermediateEst_apply, empiricalDist_apply_eq_sum_indicatorVec]
      congr 1; rw [div_eq_mul_one_div, Finset.sum_mul]
      exact congrArg (· - _) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    simp_rw [integral_sub Integrable.of_finite (integrable_const _), hint_rew,
      integral_const_mul, integral_sub Integrable.of_finite (integrable_const _),
      integral_weighted_indicatorVec_apply, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hsum_post : ∑ r : Fin (ceN 1), (1 / (ceN 1 : ℝ)) *
          (watermarkPosteriorX p (ceAlpha 1) ceQ₀ ceQ₁ prev (w r)).1 0 =
        ((∑ r : Fin (ceN 1), tildeAlpha (ceAlpha 1) ceQ₀ ceQ₁ (w r)) / (ceN 1 : ℝ)) * p.1 0 +
          (1 - (∑ r : Fin (ceN 1), tildeAlpha (ceAlpha 1) ceQ₀ ceQ₁ (w r)) / (ceN 1 : ℝ)) *
            prev.1 0 := by
      simp_rw [watermarkPosteriorX_apply, mul_add, Finset.sum_add_distrib]
      have h1 : ∑ r : Fin (ceN 1), (1 / (ceN 1 : ℝ)) *
            (tildeAlpha (ceAlpha 1) ceQ₀ ceQ₁ (w r) * p.1 0) =
          ((∑ r : Fin (ceN 1), tildeAlpha (ceAlpha 1) ceQ₀ ceQ₁ (w r)) / (ceN 1 : ℝ)) *
            p.1 0 := by
        simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      have h2 : ∑ r : Fin (ceN 1), (1 / (ceN 1 : ℝ)) *
            ((1 - tildeAlpha (ceAlpha 1) ceQ₀ ceQ₁ (w r)) * prev.1 0) =
          (1 - (∑ r : Fin (ceN 1), tildeAlpha (ceAlpha 1) ceQ₀ ceQ₁ (w r)) / (ceN 1 : ℝ)) *
            prev.1 0 := by
        simp_rw [sub_mul, one_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← Finset.sum_mul,
          ← Finset.mul_sum]
        field_simp [hn1_ne]
      exact congrArg₂ (· + ·) h1 h2
    rw [hsum_post]; dsimp [ceGapW]; simp only [hgood, ↓reduceIte]; field_simp [hα1_pos.ne']; ring

private lemma cePreRelease_counterexample_aux (hn0 : 0 < ceN 0) (hn1 : 0 < ceN 1) :
    let est : ∀ i, ((j : Fin (i + 1)) → Unit) → WDataHist ceN 2 2 i → Simplex 2 :=
      fun i _ h ↦ watermarkDetEst ceN ceAlpha ceQ₀ ceQ₁ hn0 i h
    let hest : ∀ i h, Measurable (fun u ↦ est i u h) := fun _ _ ↦ measurable_const
    let μ₁ := watermarkDataKernel (U := fun _ ↦ Unit) ceN ceAlpha ceQ₀ ceQ₁ est hest 1
      (ceP, fun _ ↦ ())
    let x₀_zero : Fin (ceN 0) → Fin 2 := fun _ ↦ 0
    let μ_batch₀ := watermarkBatchMeasure (ceN 1) ceP (ceAlpha 1) ceQ₀ ceQ₁
      (empiricalDist hn0 x₀_zero)
    let badEvent : Set ((Fin (ceN 1) → Fin 2) × (Fin (ceN 1) → Fin 2)) :=
      {xw | ceSN xw.2 ≤ ceThresh}
    0 < ∫ h, (paperPreReleaseEst₁ hn0 hn1 h 0 - ceP.1 0) *
        ((empiricalDist hn0 h.1.1).1 0 - ceP.1 0) ∂μ₁ ∧
      (∀ x₀ : Fin (ceN 0) → Fin 2,
        ∫ xw, paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀ xw) 0
          ∂(watermarkBatchMeasure (ceN 1) ceP (ceAlpha 1) ceQ₀ ceQ₁ (empiricalDist hn0 x₀)) ≠
          ceP.1 0) ∧
      0 < μ_batch₀.real badEvent ∧
      ceP.1 0 < (μ_batch₀.real badEvent)⁻¹ *
        ∫ xw in badEvent, paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀_zero xw) 0 ∂μ_batch₀ ∧
      (∀ w : Fin (ceN 1) → Fin 2, ceSN w ≤ ceThresh →
        ceP.1 0 < ∫ x, paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀_zero (x, w)) 0
          ∂(Measure.pi fun r ↦ (watermarkPosteriorX ceP (ceAlpha 1) ceQ₀ ceQ₁
            (empiricalDist hn0 x₀_zero) (w r)).toMeasure)) := by
  intro est hest μ₁ x₀_zero μ_batch₀ badEvent
  let μW := Measure.pi fun _ : Fin (ceN 1) ↦ (watermarkMarginal (ceAlpha 1) ceQ₀ ceQ₁).toMeasure
  let μX₀ := Measure.pi fun _ : Fin (ceN 0) ↦ ceP.toMeasure
  have hgap_nn : ∀ w : Fin (ceN 1) → Fin 2, 0 ≤ ceGapW w := fun w ↦ by
    dsimp [ceGapW]; split_ifs with hgood
    · exact le_rfl
    · linarith [ceAvgTildeAlpha_lt_of_bad (not_lt.mp hgood)]
  have hw0_bad : ¬ ceThresh < ceSN (fun _ ↦ 0) := by
    have hS0 : ceSN (fun _ ↦ 0) = 25 / 1681 := by
      dsimp [ceSN]; rw [ceTildeAlpha_apply.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; simp [ceN]; norm_num
    rw [hS0, ceThresh_val]; norm_num
  have hw0_prob_pos : 0 < μW.real {fun _ ↦ 0} := by
    dsimp [μW]; rw [measureReal_pi_singleton]
    simp only [Simplex.toMeasure_real_singleton, ceQbar_apply.1, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]; positivity
  have hw0_gap_pos : 0 < ceGapW (fun _ ↦ 0) := by
    dsimp [ceGapW]; simp only [hw0_bad, ↓reduceIte]
    linarith [ceAvgTildeAlpha_lt_of_bad (not_lt.mp hw0_bad)]
  have hgapW_int_pos : 0 < ∫ w, ceGapW w ∂μW :=
    integral_pos_of_nonneg_of_singleton μW ceGapW hgap_nn (fun _ ↦ 0) hw0_prob_pos hw0_gap_pos
  have hcond_batch : ∀ x₀ : Fin (ceN 0) → Fin 2,
      ∫ xw, (paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀ xw) 0 - ceP.1 0)
        ∂(watermarkBatchMeasure (ceN 1) ceP (ceAlpha 1) ceQ₀ ceQ₁ (empiricalDist hn0 x₀)) =
      (∫ w, ceGapW w ∂μW) * ((empiricalDist hn0 x₀).1 0 - ceP.1 0) := fun x₀ ↦ by
    rw [integral_watermarkBatchMeasure_eq_pi (f := fun x w ↦
      paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀ (x, w)) 0 - ceP.1 0)]
    simp_rw [ceCondMean_sub ceP hn0 hn1 x₀]; exact integral_mul_const _ _
  have hp0_val : ceP.1 0 = 3 / 4 := by simp [ceP]
  have hx0_val : (empiricalDist hn0 x₀_zero).1 0 = 1 := by
    rw [empiricalDist_apply, Finset.filter_true_of_mem (fun _ _ ↦ rfl),
      Finset.card_univ, Fintype.card_fin]
    simp [ceN]
  have hcov_pos : 0 < ∫ h, (paperPreReleaseEst₁ hn0 hn1 h 0 - ceP.1 0) *
      ((empiricalDist hn0 h.1.1).1 0 - ceP.1 0) ∂μ₁ := by
    have hμ₁_eq : ∫ h, (paperPreReleaseEst₁ hn0 hn1 h 0 - ceP.1 0) *
          ((empiricalDist hn0 h.1.1).1 0 - ceP.1 0) ∂μ₁ =
        ∫ x₀, ((empiricalDist hn0 x₀).1 0 - ceP.1 0) *
          (∫ xw, (paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀ xw) 0 - ceP.1 0)
            ∂(watermarkBatchMeasure (ceN 1) ceP (ceAlpha 1) ceQ₀ ceQ₁
              (empiricalDist hn0 x₀))) ∂μX₀ := by
      dsimp [μ₁]; rw [watermarkDataKernel_succ]
      let ν₀ := watermarkDataKernel (U := fun _ ↦ Unit) ceN ceAlpha ceQ₀ ceQ₁ est hest 0
        (ceP, fun _ ↦ ())
      let κ₁ : Kernel (WDataHist ceN 2 2 0) ((Fin (ceN 1) → Fin 2) × (Fin (ceN 1) → Fin 2)) :=
        Kernel.mk (fun h₀ ↦ watermarkBatchMeasure (ceN 1) ceP (ceAlpha 1) ceQ₀ ceQ₁
          (est 0 (fun _ ↦ ()) h₀)) (measurable_of_countable _)
      have hκ₁ : IsMarkovKernel κ₁ := ⟨fun _ ↦ by simp only [κ₁, Kernel.coe_mk]; infer_instance⟩
      change ∫ h, _ ∂((ν₀ ⊗ₘ κ₁).map (wHistSuccEquiv ceN 2 2 0)) = _
      rw [integral_map (wHistSuccEquiv ceN 2 2 0).measurable.aemeasurable
        Integrable.of_finite.aestronglyMeasurable, Measure.integral_compProd Integrable.of_finite]
      have hν₀ : ν₀ = (watermarkStage0Measure (kW := 2) (ceN 0) ceP).map
          (wHistZeroEquiv ceN 2 2) := by
        dsimp [ν₀]; rw [watermarkDataKernel_zero]
      rw [hν₀, integral_map (wHistZeroEquiv ceN 2 2).measurable.aemeasurable
        Integrable.of_finite.aestronglyMeasurable, watermarkStage0Measure_def,
        integral_prod _ Integrable.of_finite]
      simp_rw [integral_dirac]
      refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
      simp only [κ₁, Kernel.coe_mk, est, watermarkDetEst_zero]
      have hpull : ∀ xw, (paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀ xw) 0 - ceP.1 0) *
            ((empiricalDist hn0 x₀).1 0 - ceP.1 0) =
          ((empiricalDist hn0 x₀).1 0 - ceP.1 0) *
            (paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀ xw) 0 - ceP.1 0) := fun _ ↦ by ring
      change ∫ xw, (paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀ xw) 0 - ceP.1 0) *
            ((empiricalDist hn0 x₀).1 0 - ceP.1 0)
          ∂(watermarkBatchMeasure (ceN 1) ceP (ceAlpha 1) ceQ₀ ceQ₁ (empiricalDist hn0 x₀)) = _
      simp_rw [hpull, integral_const_mul]
    rw [hμ₁_eq]; simp_rw [hcond_batch]
    have hsq_rew : ∀ x₀ : Fin (ceN 0) → Fin 2,
        ((empiricalDist hn0 x₀).1 0 - ceP.1 0) *
            ((∫ w, ceGapW w ∂μW) * ((empiricalDist hn0 x₀).1 0 - ceP.1 0)) =
          (∫ w, ceGapW w ∂μW) * ((empiricalDist hn0 x₀).1 0 - ceP.1 0) ^ 2 := fun _ ↦ by ring
    simp_rw [hsq_rew, integral_const_mul]
    dsimp only [μX₀]; rw [integral_sq_sub_empiricalDist_apply hn0 ceP 0, hp0_val,
      show (ceN 0 : ℝ) = 9 by simp [ceN]]
    exact mul_pos hgapW_int_pos (by norm_num)
  have hbias_all : ∀ x₀ : Fin (ceN 0) → Fin 2,
      ∫ xw, paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀ xw) 0
        ∂(watermarkBatchMeasure (ceN 1) ceP (ceAlpha 1) ceQ₀ ceQ₁ (empiricalDist hn0 x₀)) ≠
        ceP.1 0 := fun x₀ heq ↦ by
    have hdiff0 : ∫ xw, (paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀ xw) 0 - ceP.1 0)
        ∂(watermarkBatchMeasure (ceN 1) ceP (ceAlpha 1) ceQ₀ ceQ₁ (empiricalDist hn0 x₀)) = 0 := by
      rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
        smul_eq_mul, one_mul, heq, sub_self]
    rw [hcond_batch x₀] at hdiff0
    rcases mul_eq_zero.mp hdiff0 with hg0 | hpdiff0
    · linarith
    · have hp_eq : (empiricalDist hn0 x₀).1 0 = ceP.1 0 := sub_eq_zero.mp hpdiff0
      rw [empiricalDist_apply, hp0_val, show (ceN 0 : ℝ) = 9 by simp [ceN]] at hp_eq
      set m0 := (Finset.univ.filter fun r : Fin (ceN 0) ↦ x₀ r = 0).card
      have hm_nat : 4 * m0 = 27 := by exact_mod_cast (by linarith : (4 * m0 : ℝ) = 27)
      omega
  have hbad_prob : 0 < μ_batch₀.real badEvent := by
    have hsing_pos : 0 < μ_batch₀.real
        {(fun _ : Fin (ceN 1) ↦ (0 : Fin 2), fun _ : Fin (ceN 1) ↦ (0 : Fin 2))} := by
      dsimp [μ_batch₀]; rw [measureReal_watermarkBatchMeasure_singleton]
      exact Finset.prod_pos fun _ _ ↦ by
        rw [hx0_val, hp0_val]; simp [ceAlpha, ceQ₀, ceQ₁]; norm_num
    exact lt_of_lt_of_le hsing_pos
      (measureReal_mono (Set.singleton_subset_iff.mpr (not_lt.mp hw0_bad)))
  have hbad_cond : ceP.1 0 < (μ_batch₀.real badEvent)⁻¹ *
      ∫ xw in badEvent, paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀_zero xw) 0 ∂μ_batch₀ := by
    have hsplit_bad : 0 < ∫ xw in badEvent,
        (paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀_zero xw) 0 - ceP.1 0) ∂μ_batch₀ := by
      rw [← integral_indicator (MeasurableSet.of_discrete)]
      have hind_eq : (fun xw ↦ Set.indicator badEvent (fun xw ↦
            paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀_zero xw) 0 - ceP.1 0) xw) =
          fun xw ↦ if xw ∈ badEvent then
            paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀_zero xw) 0 - ceP.1 0 else 0 := by
        ext xw; simp [Set.indicator]
      rw [hind_eq]; dsimp [μ_batch₀]
      rw [integral_watermarkBatchMeasure_eq_pi (f := fun x w ↦
        if (x, w) ∈ badEvent then paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀_zero (x, w)) 0 - ceP.1 0
        else 0)]
      have hinner_b : ∀ w : Fin (ceN 1) → Fin 2,
          ∫ x, (if (x, w) ∈ badEvent then
              paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀_zero (x, w)) 0 - ceP.1 0 else 0)
            ∂(Measure.pi fun r ↦ (watermarkPosteriorX ceP (ceAlpha 1) ceQ₀ ceQ₁
              (empiricalDist hn0 x₀_zero) (w r)).toMeasure) =
            (if ceSN w ≤ ceThresh then ceGapW w * ((empiricalDist hn0 x₀_zero).1 0 - ceP.1 0)
              else 0) :=
        fun w ↦ by
          by_cases hw : ceSN w ≤ ceThresh
          · have hmem : ∀ x, (x, w) ∈ badEvent := fun _ ↦ hw
            simp only [hmem, hw, ↓reduceIte]; exact ceCondMean_sub ceP hn0 hn1 x₀_zero w
          · have hnmem : ∀ x, (x, w) ∉ badEvent := fun _ ↦ hw
            simp only [hnmem, hw, ↓reduceIte, integral_zero]
      simp_rw [hinner_b]
      refine integral_pos_of_nonneg_of_singleton μW
        (fun w ↦ if ceSN w ≤ ceThresh then ceGapW w * ((empiricalDist hn0 x₀_zero).1 0 - ceP.1 0)
          else 0)
        (fun w ↦ by
          split_ifs
          · rw [hx0_val, hp0_val]; exact mul_nonneg (hgap_nn w) (by norm_num)
          · exact le_rfl)
        (fun _ ↦ 0) hw0_prob_pos ?_
      simp only [show ceSN (fun _ ↦ 0) ≤ ceThresh from not_lt.mp hw0_bad, ↓reduceIte,
        hx0_val, hp0_val]
      exact mul_pos hw0_gap_pos (by norm_num)
    have hdiff_set : ∫ xw in badEvent,
          (paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀_zero xw) 0 - ceP.1 0) ∂μ_batch₀ =
        (∫ xw in badEvent, paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀_zero xw) 0 ∂μ_batch₀) -
          ceP.1 0 * μ_batch₀.real badEvent := by
      rw [integral_sub Integrable.of_finite (integrable_const _), setIntegral_const,
        smul_eq_mul, mul_comm]
    have hgt_mul : ceP.1 0 * μ_batch₀.real badEvent <
        ∫ xw in badEvent, paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀_zero xw) 0 ∂μ_batch₀ := by
      linarith
    calc
      ceP.1 0 = (μ_batch₀.real badEvent)⁻¹ * (ceP.1 0 * μ_batch₀.real badEvent) := by
          field_simp [hbad_prob.ne']
      _ < _ := mul_lt_mul_of_pos_left hgt_mul (inv_pos.mpr hbad_prob)
  have hbad_pt : ∀ w : Fin (ceN 1) → Fin 2, ceSN w ≤ ceThresh →
      ceP.1 0 < ∫ x, paperPreReleaseEst₁ hn0 hn1 (ceHist1 x₀_zero (x, w)) 0
        ∂(Measure.pi fun r ↦ (watermarkPosteriorX ceP (ceAlpha 1) ceQ₀ ceQ₁
          (empiricalDist hn0 x₀_zero) (w r)).toMeasure) := fun w hw ↦ by
    have h1 := ceCondMean_sub ceP hn0 hn1 x₀_zero w
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul] at h1
    have hgap_pos : (20 / 41 : ℝ) ≤ ceGapW w := by
      dsimp [ceGapW]; simp only [not_lt.mpr hw, ↓reduceIte]; exact ceAvgTildeAlpha_lt_of_bad hw
    have hdiff_pos : 0 < ceGapW w * ((empiricalDist hn0 x₀_zero).1 0 - ceP.1 0) := by
      rw [hx0_val, hp0_val]; exact mul_pos (by linarith) (by norm_num)
    linarith
  exact ⟨hcov_pos, hbias_all, hbad_prob, hbad_cond, hbad_pt⟩

/-- Explicit counterexample to the unbiasedness and uncorrelatedness claims for `P̂_{1,pre}`: on
`k = 2, kW = 2, n₀ = 9, n₁ = 100, α₀ = 1, α₁ = 1/10, Q₀ = (9/10, 1/10), Q₁ = (1/10, 9/10)` and
`p = (3/4, 1/4)`, the pre-release estimator has strictly positive covariance with `P̂₀`, nonzero
conditional bias given any `x₀`, and strictly positive conditional bias on the fallback event
`W₁ ∈ E₁^c` given `x₀ ≡ 0`. -/
theorem watermark_pre_release_biased_and_correlated_counterexample :
    let Q₀ : Simplex 2 :=
      ⟨binaryPrior (9 / 10 : ℝ), isProbDist_binaryPrior (by norm_num) (by norm_num)⟩
    let Q₁ : Simplex 2 :=
      ⟨binaryPrior (1 / 10 : ℝ), isProbDist_binaryPrior (by norm_num) (by norm_num)⟩
    let p : Simplex 2 :=
      ⟨binaryPrior (3 / 4 : ℝ), isProbDist_binaryPrior (by norm_num) (by norm_num)⟩
    let α : ℕ → unitInterval := fun i ↦ if i = 0 then 1 else ⟨1 / 10, by norm_num, by norm_num⟩
    let n : ℕ → ℕ := fun i ↦ if i = 0 then 9 else 100
    let hn0 : 0 < n 0 := by simp [n]
    let hn1 : 0 < n 1 := by simp [n]
    let thresh : ℝ := (1 / 2 : ℝ) * watermarkStageWeight n α Q₀ Q₁ 1
    let S_N : (Fin (n 1) → Fin 2) → ℝ := fun w ↦
      ∑ r : Fin (n 1), tildeAlpha (α 1) Q₀ Q₁ (w r) ^ 2
    let preEst₁ : WDataHist n 2 2 1 → Fin 2 → ℝ := fun h ↦
      let prev := empiricalDist hn0 h.1.1
      let x := h.2.1
      let w := h.2.2
      if thresh < S_N w then watermarkIntVec (α 1) Q₀ Q₁ prev x w
      else intermediateEst hn1 (α 1) prev x
    let est : ∀ i, ((j : Fin (i + 1)) → Unit) → WDataHist n 2 2 i → Simplex 2 :=
      fun i _ h ↦ watermarkDetEst n α Q₀ Q₁ hn0 i h
    let hest : ∀ i h, Measurable (fun u ↦ est i u h) := fun _ _ ↦ measurable_const
    let μ₁ := watermarkDataKernel (U := fun _ ↦ Unit) n α Q₀ Q₁ est hest 1 (p, fun _ ↦ ())
    let x₀_zero : Fin (n 0) → Fin 2 := fun _ ↦ 0
    let μ_batch₀ := watermarkBatchMeasure (n 1) p (α 1) Q₀ Q₁ (empiricalDist hn0 x₀_zero)
    let badEvent : Set ((Fin (n 1) → Fin 2) × (Fin (n 1) → Fin 2)) := {xw | S_N xw.2 ≤ thresh}
    0 < ∫ h, (preEst₁ h 0 - p.1 0) * ((empiricalDist hn0 h.1.1).1 0 - p.1 0) ∂μ₁ ∧
      (∀ x₀ : Fin (n 0) → Fin 2,
        ∫ xw, preEst₁ ((x₀, fun _ ↦ 0), xw) 0
          ∂(watermarkBatchMeasure (n 1) p (α 1) Q₀ Q₁ (empiricalDist hn0 x₀)) ≠ p.1 0) ∧
      0 < μ_batch₀.real badEvent ∧
      p.1 0 < (μ_batch₀.real badEvent)⁻¹ *
        ∫ xw in badEvent, preEst₁ ((x₀_zero, fun _ ↦ 0), xw) 0 ∂μ_batch₀ ∧
      (∀ w : Fin (n 1) → Fin 2, S_N w ≤ thresh →
        p.1 0 < ∫ x, preEst₁ ((x₀_zero, fun _ ↦ 0), (x, w)) 0
          ∂(Measure.pi fun r ↦ (watermarkPosteriorX p (α 1) Q₀ Q₁
            (empiricalDist hn0 x₀_zero) (w r)).toMeasure)) :=
  cePreRelease_counterexample_aux (by simp [ceN]) (by simp [ceN])

end WitnessAndErrata

end Papers.arxiv_2608_31091
